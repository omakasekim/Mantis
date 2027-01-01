//! The MCP server, as a client sees it.

mod common;

use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdout, Stdio};

use common::{Project, SPEC};
use serde_json::{Value, json};

struct Client {
    child: Child,
    out: BufReader<ChildStdout>,
    n: i64,
}

impl Client {
    fn new(p: &Project) -> Client {
        let mut child = p.command(&["mcp"]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        let out = BufReader::new(child.stdout.take().unwrap());
        Client { child, out, n: 0 }
    }
    fn send(&mut self, text: &str) {
        writeln!(self.child.stdin.as_mut().unwrap(), "{text}").unwrap();
    }
    fn read(&mut self) -> Value {
        let mut l = String::new();
        self.out.read_line(&mut l).unwrap();
        serde_json::from_str(&l).unwrap_or_else(|e| panic!("{e}: {l:?}"))
    }
    fn ask(&mut self, method: &str, params: Value) -> Value {
        self.n += 1;
        self.send(&json!({"jsonrpc": "2.0", "id": self.n, "method": method, "params": params}).to_string());
        let a = self.read();
        assert_eq!((&a["jsonrpc"], &a["id"]), (&json!("2.0"), &json!(self.n)));
        a
    }
    /// The structured content, or the text of the error.
    fn call(&mut self, name: &str, args: Value) -> Result<Value, String> {
        let a = self.ask("tools/call", json!({"name": name, "arguments": args}));
        let text = a["result"]["content"][0]["text"].as_str().unwrap_or_else(|| panic!("{a}")).to_string();
        if a["result"]["isError"] == true {
            return Err(text);
        }
        assert_eq!(serde_json::from_str::<Value>(&text).unwrap(), a["result"]["structuredContent"]);
        Ok(a["result"]["structuredContent"].clone())
    }
}

impl Drop for Client {
    fn drop(&mut self) {
        drop(self.child.stdin.take());
        self.child.wait().unwrap();
    }
}

fn file(text: &str) -> Value {
    json!({"files": {"f.toy": text}})
}

#[test]
fn a_session() {
    let p = Project::new("");
    let mut c = Client::new(&p);
    let a = c.ask("initialize", json!({"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {}}));
    assert_eq!(a["result"]["protocolVersion"], "2025-06-18");
    assert_eq!(a["result"]["serverInfo"]["name"], "mantis");
    let a = c.ask("initialize", json!({"protocolVersion": "1999-01-01"}));
    assert_eq!(a["result"]["protocolVersion"], "2025-11-25");
    c.send(r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#);
    assert_eq!(c.ask("ping", json!({}))["result"], json!({}));

    let t = c.call("get_task", json!({})).unwrap();
    assert_eq!(t["specification"]["spec.toy"], SPEC);
    assert_eq!(t["task_hash"], p.hash());
    let v = c.call("verify_file", file("f = x + y")).unwrap();
    assert_eq!((&v["verdict"], &v["judgement"]["side"]), (&json!("rejected"), &json!("implementation")));
    let v = c.call("verify_file", file("f = (x + y) % 256")).unwrap();
    assert_eq!((&v["verdict"], &v["task_hash"]), (&json!("proved"), &json!(p.hash())));
    let v = c.call("verify_file", json!({"files": {"spec.toy": "ensures 1 == 1", "f.toy": "f = 0"}})).unwrap();
    assert_eq!(v["verdict"], "forbidden");
    let v = c.call("run_counterexample_fuzz", file("f = x + y")).unwrap();
    assert_eq!(v["found"], true);
    let v = c.call("run_counterexample_fuzz", json!({"files": {"f.toy": "f = (x + y) % 256"}, "runs": 10})).unwrap();
    assert_eq!(v["found"], false);
    assert_eq!(c.call("query_lemma_db", json!({"query": "add"})).unwrap(), json!({"lemmas": []}));
    p.candidate("mine", "f = (x + y) % 256");
    assert_eq!(c.call("verify_file", json!({"folder": "mine"})).unwrap()["verdict"], "proved");
    let nothing = json!({"files": {}});
    assert_eq!(t["given_code"], Value::Null);
    assert_eq!(c.call("verify_file", nothing.clone()).unwrap()["verdict"], "rejected");

    std::fs::write(p.path("p/spec/code.toy"), "f = (x + y) % 256\n").unwrap();
    p.approve();
    assert_eq!(c.call("get_task", json!({})).unwrap()["given_code"], "code.toy");
    assert_eq!(c.call("verify_file", nothing).unwrap()["verdict"], "proved");
    assert_eq!(c.call("verify_file", file("f = 0")).unwrap()["verdict"], "rejected");
}

#[test]
fn wrong_arguments_are_named() {
    let p = Project::new("");
    let mut c = Client::new(&p);
    for (tool, args, says) in [
        ("verify_file", json!({}), "either"),
        ("verify_file", json!({"files": {}, "folder": "x"}), "either"),
        ("verify_file", json!({"file": "x"}), "unknown field"),
        ("verify_file", json!({"folder": "../.."}), "no folder in the project"),
        ("verify_file", json!({"folder": "/etc"}), "no folder in the project"),
        ("verify_file", json!(7), "wrong arguments"),
        ("run_counterexample_fuzz", json!({"files": {"f.toy": "f = x"}, "runs": 0}), "runs must be"),
        ("query_lemma_db", json!({"query": "x", "limit": 1000}), "limit must be"),
        ("propose_spec_change", json!({"reason": " "}), "reason must have"),
        ("get_run_report", json!({}), "no run yet"),
        ("get_run_report", json!({"id": "../../x"}), "there is no run"),
    ] {
        let e = c.call(tool, args.clone()).unwrap_err();
        assert!(e.contains(says), "{tool} {args}: {e}");
    }
    // Mistakes of the protocol itself.
    assert_eq!(c.ask("tools/call", json!({"name": "approve"}))["error"]["code"], -32602);
    assert_eq!(c.ask("no/such", json!({}))["error"]["code"], -32601);
    for (text, code) in [("{", -32700), ("[]", -32600), ("{\"id\":1}", -32600), ("\"x\"", -32600)] {
        c.send(text);
        assert_eq!(c.read()["error"]["code"], code, "{text}");
    }
    assert_eq!(c.ask("ping", json!({}))["result"], json!({}));
}

#[test]
fn the_specification_cannot_be_changed_here() {
    let p = Project::new("");
    let mut c = Client::new(&p);
    let hash = p.hash();
    let new = json!({"reason": "too strict", "files": {"spec.toy": "ensures 1 == 1"}});
    assert_eq!(c.call("propose_spec_change", new).unwrap()["recorded"], true);
    assert_eq!(p.hash(), hash);
    let v = c.call("verify_file", file("f = 0")).unwrap();
    assert_eq!(v["verdict"], "rejected");
    let kept = std::fs::read_dir(p.path("p/.mantis/proposals")).unwrap().next().unwrap().unwrap().path();
    assert!(std::fs::read_to_string(kept).unwrap().contains("too strict"));
    // Changed behind its back, it is approved by nobody, and nothing is proved against it.
    std::fs::write(p.path("p/spec/spec.toy"), "param x 0 1\nparam y 0 1\nensures 1 == 1\n").unwrap();
    assert!(c.call("verify_file", file("f = 0")).unwrap_err().contains("not the one that was approved"));
    assert!(c.call("get_task", json!({})).unwrap_err().contains("not the one that was approved"));
}

/// Whoever proposes is told that it is recorded, so a person has to find each one.
#[test]
fn proposals_at_the_same_moment_are_all_kept() {
    let p = Project::new("");
    let mut c = Client::new(&p);
    // As long as the schema allows, which counts characters and not bytes.
    let reason = |id: usize| format!("{id:05}{}", "가".repeat(19_995));
    let calls: Vec<String> = (0..24)
        .map(|id| {
            let params = json!({"name": "propose_spec_change", "arguments": {"reason": reason(id)}});
            json!({"jsonrpc": "2.0", "id": id, "method": "tools/call", "params": params}).to_string()
        })
        .collect();
    c.send(&calls.join("\n"));
    for _ in &calls {
        let a = c.read();
        assert_eq!(a["result"]["structuredContent"]["recorded"], true, "{a}");
    }
    let kept: std::collections::BTreeSet<String> = std::fs::read_dir(p.path("p/.mantis/proposals"))
        .unwrap()
        .map(|f| serde_json::from_slice::<Value>(&std::fs::read(f.unwrap().path()).unwrap()).unwrap())
        .map(|v| v["reason"].as_str().unwrap().to_string())
        .collect();
    assert_eq!(kept, (0..24).map(reason).collect());
    let e = c.call("propose_spec_change", json!({"reason": "x".repeat(20_001)})).unwrap_err();
    assert!(e.contains("reason must have"), "{e}");
}

#[test]
fn many_calls_at_once_are_all_answered() {
    let p = Project::new("");
    let mut c = Client::new(&p);
    for id in 0..100 {
        let params = json!({"name": "verify_file", "arguments": file("f = (x + y) % 256")});
        c.send(&json!({"jsonrpc": "2.0", "id": id, "method": "tools/call", "params": params}).to_string());
    }
    let mut seen = std::collections::BTreeSet::new();
    let mut proved = 0;
    for _ in 0..100 {
        let a = c.read();
        assert!(seen.insert(a["id"].as_i64().unwrap()));
        if a["result"]["structuredContent"]["verdict"] == "proved" {
            proved += 1;
        } else {
            assert_eq!(a["error"]["code"], -32000, "{a}");
        }
    }
    assert!(proved >= 32, "{proved}");
}

/// The names in the schemas are those that the tools take, and the other way round.
#[test]
fn schemas_fit() {
    let p = Project::new("");
    let mut c = Client::new(&p);
    let all = c.ask("tools/list", json!({}))["result"]["tools"].clone();
    let printed = p.run(&["schema", "mcp"]).is(0).json();
    for t in all.as_array().unwrap() {
        let name = t["name"].as_str().unwrap();
        let s = &t["inputSchema"];
        assert_eq!(s["additionalProperties"], false, "{name}");
        assert!(printed.as_array().unwrap().contains(t), "{name}");
        // A field of the schema that the tool does not know gives "unknown field".
        for field in s["properties"].as_object().unwrap().keys() {
            let e = c.call(name, json!({field: null})).err().unwrap_or_default();
            assert!(!e.contains("unknown field"), "{name}.{field}: {e}");
        }
        let e = c.call(name, json!({"surely_not_there": 1})).unwrap_err();
        assert!(e.contains("unknown field"), "{name}: {e}");
    }
    for what in ["request", "answer"] {
        let s = p.run(&["schema", what]).is(0).json();
        assert_eq!(s["additionalProperties"], false);
    }
}
