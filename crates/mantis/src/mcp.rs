//! The MCP server: the checker as tools for an agent, over standard input and output.
//!
//! An agent can ask as often as it likes and learns what a person would learn. It cannot approve, change
//! or replace the specification here: there is no tool for it, and every answer is about the task that was
//! approved when it was asked.

use std::io::{BufRead, Read, Write};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use mantis_core::{Backend, Candidate, Limits, Verdict};
use mantis_lemmas::Store;
use serde::Deserialize;
use serde_json::{Value, json};

use crate::cli::{Spot, Tools};
use crate::project::{Pinned, Project};
use crate::prove::State;
use crate::report::{Report, short_evidence};
use crate::util::{Files, iso, now_ms, read_tree, write_new};
use crate::verify::{self, Room};

const VERSIONS: [&str; 3] = ["2025-11-25", "2025-06-18", "2024-11-05"];
const MAX_LINE: u64 = 32 * 1024 * 1024;
/// Calls that are being worked on or wait for their turn.
const MAX_CALLS: usize = 32;

const INSTRUCTIONS: &str = "Mantis checks code against a specification that a person has approved, with a proof kernel or \
solver. Begin with get_task. Write a candidate, send it to verify_file, and work on what it says until the verdict is \
`proved`; nothing else counts as a proof. The specification is fixed: a candidate that changes it or brings in an axiom is \
`forbidden`. If the specification itself is wrong, say so with propose_spec_change, and a person decides.";

fn object(properties: Value, required: &[&str]) -> Value {
    json!({"type": "object", "properties": properties, "required": required, "additionalProperties": false})
}

/// The tools with their schemas, also printed by `mantis schema mcp`.
pub fn tools(goals: bool) -> Value {
    let files = json!({
        "type": "object",
        "description": "The candidate: path to the whole text of each file. Give this or `folder`. If get_task names `given_code`, \
                        {} asks what the checker says of that code alone.",
        "additionalProperties": {"type": "string"}
    });
    let folder = json!({
        "type": "string",
        "description": "A folder of the project with the files of the candidate, such as \"candidate\". Give this or `files`."
    });
    let line = json!({"type": "integer", "minimum": 1, "description": "The line of the proof, counted from 1."});
    let read = json!({"readOnlyHint": true, "openWorldHint": false});
    let mut all = vec![
        json!({
            "name": "get_task",
            "title": "The task",
            "description": "The approved specification, the rules for a candidate, and what else you have to know. Read this first.",
            "inputSchema": object(json!({}), &[]),
            "annotations": read
        }),
        json!({
            "name": "verify_file",
            "title": "Verify a candidate",
            "description": "Has the kernel or solver decide whether a candidate meets the approved specification. The verdict is \
                            `proved`, `rejected` (with the open goal, the error or a counterexample), or `forbidden`.",
            "inputSchema": object(json!({"files": files, "folder": folder}), &[]),
            "annotations": read
        }),
        json!({
            "name": "run_counterexample_fuzz",
            "title": "Look for a counterexample",
            "description": "Runs the implementation on many inputs and looks for one that breaks the specification. Fast, and a \
                            found one is certain. That none was found proves nothing.",
            "inputSchema": object(json!({
                "files": files,
                "folder": folder,
                "runs": {"type": "integer", "minimum": 1, "maximum": 1_000_000, "default": 10_000},
                "seed": {"type": "integer", "minimum": 0, "default": 0}
            }), &[]),
            "annotations": read
        }),
        json!({
            "name": "query_lemma_db",
            "title": "Search lemmas",
            "description": "Finds lemmas from earlier proofs, and idioms, by name, statement or words of a goal. Copy what you use \
                            into your candidate: it is checked there again.",
            "inputSchema": object(json!({
                "query": {"type": "string", "minLength": 1},
                "limit": {"type": "integer", "minimum": 1, "maximum": 50, "default": 10}
            }), &["query"]),
            "annotations": read
        }),
        json!({
            "name": "propose_spec_change",
            "title": "Propose a change of the specification",
            "description": "Records for a person why the specification is wrong and what it should say. It changes nothing: until a \
                            person has approved another specification, the old one counts.",
            "inputSchema": object(json!({
                "reason": {"type": "string", "minLength": 1, "maxLength": 20000},
                "files": {
                    "type": "object",
                    "description": "Optional: the files of the specification as they should be.",
                    "additionalProperties": {"type": "string"}
                }
            }), &["reason"]),
            "annotations": {"readOnlyHint": false, "destructiveHint": false, "openWorldHint": false}
        }),
        json!({
            "name": "get_run_report",
            "title": "Report of a run",
            "description": "What the last run of `mantis prove` in this project has tried and found, or the run with this id.",
            "inputSchema": object(json!({"id": {"type": "string"}}), &[]),
            "annotations": read
        }),
    ];
    if goals {
        all.push(json!({
            "name": "get_goal_state",
            "title": "The open goal",
            "description": "The hypotheses and the goal at a line of a proof, or at the first place where it is open, cut down to what \
                            matters there.",
            "inputSchema": object(json!({"files": files, "folder": folder, "line": line}), &[]),
            "annotations": read
        }));
        all.push(json!({
            "name": "check_tactic",
            "title": "Try a tactic",
            "description": "Tries a tactic in the place of a `sorry` and says which goals are left. Give `line`, or `hole` for the \
                            n-th `sorry`. This is for finding a proof; only verify_file decides.",
            "inputSchema": object(json!({
                "files": files,
                "folder": folder,
                "line": line,
                "hole": {"type": "integer", "minimum": 1, "description": "Which `sorry`, counted from 1."},
                "tactic": {"type": "string", "minLength": 1, "maxLength": 20000}
            }), &["tactic"]),
            "annotations": read
        }));
    }
    Value::Array(all)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Nothing {}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Source {
    files: Option<Files>,
    folder: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Fuzz {
    files: Option<Files>,
    folder: Option<String>,
    #[serde(default = "ten_thousand")]
    runs: u64,
    #[serde(default)]
    seed: u64,
}

fn ten_thousand() -> u64 {
    10_000
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Query {
    query: String,
    #[serde(default = "ten")]
    limit: usize,
}

fn ten() -> usize {
    10
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Proposal {
    reason: String,
    #[serde(default)]
    files: Files,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RunId {
    id: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Goal {
    files: Option<Files>,
    folder: Option<String>,
    line: Option<u32>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Tactic {
    files: Option<Files>,
    folder: Option<String>,
    line: Option<u32>,
    hole: Option<u32>,
    tactic: String,
}

/// Arguments that do not fit the schema are the caller's mistake and named as that.
fn parse<T: for<'de> Deserialize<'de>>(v: Value) -> Result<T, String> {
    serde_json::from_value(v).map_err(|e| format!("wrong arguments: {e}"))
}

struct Server {
    root: PathBuf,
    tools: Tools,
    /// One check at a time unless the project allows more.
    turns: Mutex<()>,
}

impl Server {
    fn project(&self) -> Result<Project, String> {
        Project::open(&self.root)
    }

    fn backend<'a>(&'a self, name: &str) -> Result<&'a dyn Backend, String> {
        self.tools.backend(name)
    }

    fn candidate(&self, p: &Project, files: Option<Files>, folder: Option<String>) -> Result<Candidate, String> {
        let files = match (files, folder) {
            (Some(f), None) => f,
            (None, Some(f)) if mantis_core::safe_path(&f) => read_tree(&p.root.join(f), true)?,
            (None, Some(f)) => return Err(format!("{f:?} is no folder in the project")),
            _ => return Err("give either `files` or `folder`".into()),
        };
        Ok(Candidate { files })
    }

    fn call(&self, name: &str, args: Value) -> Result<Value, String> {
        match name {
            "get_task" => {
                let _: Nothing = parse(args)?;
                let p = self.project()?;
                let pinned = p.approved_task()?;
                let b = self.backend(&pinned.task.backend)?;
                Ok(json!({
                    "name": pinned.task.name,
                    "backend": pinned.task.backend,
                    "task_hash": pinned.hash(),
                    "specification": pinned.task.spec,
                    "notes": pinned.task.notes,
                    "allowed_axioms": pinned.axioms,
                    // The file of the specification that has the code, if a candidate brings only the proof.
                    "given_code": verify::given(b, &pinned.task),
                    "how_to": b.brief(&pinned.task),
                }))
            }
            "verify_file" => {
                let a: Source = parse(args)?;
                let (p, pinned, c) = self.ready(a.files, a.folder)?;
                let l = &p.config.limits;
                let room = Room { time: l.check_time, memory_mb: l.check_memory_mb };
                let backend = self.backend(&pinned.task.backend)?;
                let v = {
                    let _turn = self.turns.lock().unwrap_or_else(|p| p.into_inner());
                    verify::check(backend, &pinned, &c, room).map_err(|f| f.0)?
                };
                let mut out = short_evidence(&v);
                out["task_hash"] = pinned.hash().into();
                out["candidate_hash"] = mantis_core::hash_files(&c.files).into();
                if let Verdict::Rejected { obligations, .. } = &v
                    && let Some((n, x)) = crate::judge::first_refuted(obligations)
                {
                    out["judgement"] = serde_json::to_value(crate::judge::judge(n, x, "", &[])).expect("plain data");
                }
                Ok(out)
            }
            "run_counterexample_fuzz" => {
                let a: Fuzz = parse(args)?;
                if a.runs == 0 || a.runs > 1_000_000 {
                    return Err("wrong arguments: runs must be 1 to 1000000".into());
                }
                let (p, pinned, c) = self.ready(a.files, a.folder)?;
                let given = verify::given(self.backend(&pinned.task.backend)?, &pinned.task);
                let c = match verify::clean(&pinned, &c, given.is_some()) {
                    Ok(c) => c,
                    Err(v) => return Ok(short_evidence(&v)),
                };
                let backend = self.backend(&pinned.task.backend)?;
                let _turn = self.turns.lock().unwrap_or_else(|p| p.into_inner());
                let found = with_limits(&p, |l| {
                    verify::guarded(backend, || backend.fuzz(&pinned.task, &c, a.runs, a.seed, l))
                })?;
                Ok(match found {
                    Some(x) => json!({"found": true, "counterexample": x}),
                    None => json!({
                        "found": false,
                        "note": format!("{} runs found none. This proves nothing.", a.runs)
                    }),
                })
            }
            "query_lemma_db" => {
                let a: Query = parse(args)?;
                if a.limit == 0 || a.limit > 50 {
                    return Err("wrong arguments: limit must be 1 to 50".into());
                }
                let p = self.project()?;
                let Some(path) = p.lemma_store().filter(|s| s.exists()) else { return Ok(json!({"lemmas": []})) };
                let store = Store::open(&path).map_err(|e| e.to_string())?;
                let found = store.search(&a.query, Some(&p.config.task.backend), a.limit).map_err(|e| e.to_string())?;
                Ok(json!({"lemmas": found}))
            }
            "propose_spec_change" => {
                let a: Proposal = parse(args)?;
                if a.reason.trim().is_empty() || a.reason.chars().count() > 20_000 {
                    return Err("wrong arguments: reason must have 1 to 20000 characters".into());
                }
                let p = self.project()?;
                let at = now_ms();
                let text = serde_json::to_string_pretty(&json!({
                    "at": iso(at),
                    "task_hash": p.read_task()?.hash(),
                    "reason": a.reason,
                    "files": a.files
                }))
                .expect("plain data");
                let folder = p.state().join("proposals");
                // Several can come at the same moment, and a person has to see each of them.
                let mut name = at;
                while !write_new(&folder.join(format!("{name}.json")), text.as_bytes())? {
                    name += 1;
                }
                Ok(json!({"recorded": true, "note": "A person decides. Until then the approved specification counts."}))
            }
            "get_run_report" => {
                let a: RunId = parse(args)?;
                let p = self.project()?;
                let (id, state, blobs) = crate::cli::load_run(&p, a.id.as_deref())?;
                let _: &State = &state;
                Ok(serde_json::to_value(Report::of_run(&id, &state, &blobs)?).expect("plain data"))
            }
            "get_goal_state" | "check_tactic" => {
                let (files, folder, line, tactic) = if name == "check_tactic" {
                    let a: Tactic = parse(args)?;
                    let at = match (a.line, a.hole) {
                        (Some(l), None) => Spot::Line(l),
                        (None, Some(h)) => Spot::Hole(h),
                        _ => return Err("wrong arguments: give either `line` or `hole`".into()),
                    };
                    (a.files, a.folder, a.line.or(a.hole), Some((at, a.tactic)))
                } else {
                    let a: Goal = parse(args)?;
                    (a.files, a.folder, a.line, None)
                };
                if line == Some(0) {
                    return Err("wrong arguments: lines and holes are counted from 1".into());
                }
                let (p, pinned, c) = self.ready(files, folder)?;
                let goals = self.tools.goals.iter().find(|g| g.backends().contains(&pinned.task.backend.as_str()));
                let goals = goals.ok_or_else(|| {
                    format!(
                        "the backend {} has no goals to look at; verify_file says what is open",
                        pinned.task.backend
                    )
                })?;
                let given = verify::given(self.backend(&pinned.task.backend)?, &pinned.task);
                let c = match verify::clean(&pinned, &c, given.is_some()) {
                    Ok(c) => c,
                    Err(v) => return Ok(short_evidence(&v)),
                };
                let _turn = self.turns.lock().unwrap_or_else(|p| p.into_inner());
                with_limits(&p, |l| match &tactic {
                    Some((at, t)) => goals.check_tactic(&pinned.task, &c, *at, t, l),
                    None => goals.goal_state(&pinned.task, &c, line, l).map(Ok),
                })?
            }
            _ => Err(format!("there is no tool {name:?}")),
        }
    }

    fn ready(&self, files: Option<Files>, folder: Option<String>) -> Result<(Project, Pinned, Candidate), String> {
        let p = self.project()?;
        let pinned = p.approved_task()?;
        let c = self.candidate(&p, files, folder)?;
        Ok((p, pinned, c))
    }
}

fn with_limits<T>(p: &Project, f: impl FnOnce(&Limits) -> Result<T, mantis_core::Failure>) -> Result<T, String> {
    let l = &p.config.limits;
    let work = verify::folder().map_err(|f| f.0)?;
    f(&Limits { time: l.check_time, memory_mb: l.check_memory_mb, work: work.path().into() }).map_err(|f| f.0)
}

fn say(out: &Mutex<std::io::Stdout>, v: &Value) {
    let mut o = out.lock().unwrap_or_else(|p| p.into_inner());
    // A client that is gone is noticed when its input ends.
    let _ = writeln!(o, "{v}").and_then(|()| o.flush());
}

fn error(id: &Value, code: i32, message: &str) -> Value {
    json!({"jsonrpc": "2.0", "id": id, "error": {"code": code, "message": message}})
}

/// Serves until the input ends.
pub fn serve(tools_: Tools, root: PathBuf) -> Result<(), String> {
    let server = Arc::new(Server { root, tools: tools_, turns: Mutex::new(()) });
    let out = Arc::new(Mutex::new(std::io::stdout()));
    let busy = Arc::new(AtomicUsize::new(0));
    let mut input = std::io::stdin().lock();
    loop {
        let mut line = Vec::new();
        let n = (&mut input).take(MAX_LINE).read_until(b'\n', &mut line).map_err(|e| format!("standard input: {e}"))?;
        if n == 0 {
            // Nobody waits for the checks that still run.
            crate::proc::kill_own_children();
            return Ok(());
        }
        if n as u64 == MAX_LINE && line.last() != Some(&b'\n') {
            return Err(format!("a message is longer than {MAX_LINE} bytes"));
        }
        if line.iter().all(u8::is_ascii_whitespace) {
            continue;
        }
        let Ok(m) = serde_json::from_slice::<Value>(&line) else {
            say(&out, &error(&Value::Null, -32700, "this is no JSON"));
            continue;
        };
        let (Some(method), true) = (m["method"].as_str(), m["jsonrpc"] == "2.0") else {
            // An answer to a question we never ask, or no message at all.
            if m.get("result").is_none() && m.get("error").is_none() {
                say(&out, &error(&m["id"], -32600, "this is no request of JSON-RPC 2.0"));
            }
            continue;
        };
        let Some(id) = m.get("id").filter(|i| i.is_string() || i.is_number()).cloned() else {
            // Notifications need no answer.
            continue;
        };
        let ok = |result: Value| json!({"jsonrpc": "2.0", "id": id, "result": result});
        match method {
            "initialize" => {
                let asked = m["params"]["protocolVersion"].as_str().unwrap_or_default();
                let version = VERSIONS.iter().find(|v| **v == asked).unwrap_or(&VERSIONS[0]);
                let r = json!({
                    "protocolVersion": version,
                    "capabilities": {"tools": {}},
                    "serverInfo": {"name": "mantis", "title": "Mantis", "version": env!("CARGO_PKG_VERSION")},
                    "instructions": INSTRUCTIONS
                });
                say(&out, &ok(r));
            }
            "ping" => say(&out, &ok(json!({}))),
            "tools/list" => say(&out, &ok(json!({"tools": tools(!server.tools.goals.is_empty())}))),
            "tools/call" => {
                let Some(name) = m["params"]["name"].as_str().map(String::from) else {
                    say(&out, &error(&id, -32602, "the call names no tool"));
                    continue;
                };
                let all = tools(!server.tools.goals.is_empty());
                if !all.as_array().is_some_and(|a| a.iter().any(|t| t["name"] == name.as_str())) {
                    say(&out, &error(&id, -32602, &format!("there is no tool {name:?}")));
                    continue;
                }
                if busy.fetch_add(1, Ordering::SeqCst) >= MAX_CALLS {
                    busy.fetch_sub(1, Ordering::SeqCst);
                    say(&out, &error(&id, -32000, "too many calls at once: wait for the answers to the others"));
                    continue;
                }
                let args = m["params"].get("arguments").cloned().unwrap_or_else(|| json!({}));
                let (server, out, busy) = (server.clone(), out.clone(), busy.clone());
                std::thread::spawn(move || {
                    let call = std::panic::AssertUnwindSafe(|| server.call(&name, args));
                    let r = std::panic::catch_unwind(call).unwrap_or_else(|_| Err("the tool broke down".into()));
                    let result = match r {
                        Ok(v) => json!({
                            "content": [{"type": "text", "text": serde_json::to_string_pretty(&v).expect("plain data")}],
                            "structuredContent": v,
                            "isError": false
                        }),
                        Err(e) => json!({"content": [{"type": "text", "text": e}], "isError": true}),
                    };
                    say(&out, &json!({"jsonrpc": "2.0", "id": id, "result": result}));
                    busy.fetch_sub(1, Ordering::SeqCst);
                });
            }
            _ => say(&out, &error(&id, -32601, &format!("there is no method {method:?}"))),
        }
    }
}
