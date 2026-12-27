//! The transcript of a run: a file of events that only grows, and the texts they speak of beside it.
//!
//! An event is on the disk before anything is done that depends on it, and a text before the event that names
//! it. So whenever Mantis is killed, the file tells how far it was; at worst its last line is incomplete.
//! Each line has the hash of the one before it. That shows damage. It does not stop somebody who writes the
//! whole file anew, and nothing in Mantis believes a proof because the transcript says so.

use std::fs::{File, OpenOptions};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

use mantis_core::{Counterexample, sha256};
use serde::{Deserialize, Serialize};

use crate::answer::Fault;
use crate::judge::Judgement;
use crate::util::{MAX_FILE, now_ms, read_text, write_atomic};

/// The hash of a text in `blobs`.
pub type Blob = String;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "event", rename_all = "snake_case")]
pub enum Event {
    Started {
        mantis: String,
        /// `Pinned::hash`, as approved.
        task: String,
        /// The `Pinned` itself.
        pinned: Blob,
        branches: Vec<String>,
        /// How the project is protected from the agents.
        protection: String,
    },
    /// Mantis was started again for this run.
    Resumed {
        acknowledged: bool,
    },
    Asked {
        branch: usize,
        attempt: u32,
        prompt: Blob,
        tokens: u64,
    },
    /// The process of the agent: whoever resumes ends it if it is still there.
    Working {
        branch: usize,
        pid: u32,
        start: String,
    },
    Answered {
        branch: usize,
        attempt: u32,
        answer: Blob,
        tokens: u64,
        millis: u64,
    },
    /// The command failed: no answer.
    AgentFailed {
        branch: usize,
        attempt: u32,
        why: String,
        tokens: u64,
        millis: u64,
    },
    /// An answer that is not in the agreed form.
    Unusable {
        branch: usize,
        attempt: u32,
        why: String,
    },
    Checked {
        branch: usize,
        attempt: u32,
        /// JSON of the `Candidate`.
        candidate: Blob,
        candidate_hash: String,
        /// JSON of the `Verdict`.
        verdict: Blob,
        proved: bool,
        /// The obligations that are not proved.
        failed: Vec<String>,
        total: usize,
        /// The beginning of what the checker says, if nothing else tells what is wrong.
        #[serde(default, skip_serializing_if = "String::is_empty")]
        said: String,
        millis: u64,
        /// What the candidate tried that no candidate may. Calls a person and ends the branch.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        forbidden: Option<String>,
        /// The code is a part of the specification, and `refuted` is a run in which it breaks the rest of it. So no
        /// proof can exist.
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        given_is_wrong: bool,
        /// The first obligation that is false, and for what.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        refuted: Option<(String, Counterexample)>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        judgement: Option<Judgement>,
        /// Who is wrong in the last attempt, as the agent sees it.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        fault: Option<Fault>,
    },
    /// A person has to look at it, and the branch ends.
    Alarm {
        branch: usize,
        kind: Alarm,
        what: String,
    },
    BranchEnded {
        branch: usize,
        why: Why,
        what: String,
    },
    Ended {
        outcome: Outcome,
        what: String,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Alarm {
    /// The candidate tried what no candidate may.
    Forbidden,
    /// The agent says that the specification is wrong, or the code that is a part of it.
    Specification,
    /// The code that is a part of the specification was run and breaks the rest of it.
    GivenCode,
    /// The specification or its approval was changed on the disk during the run.
    Tampering,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Why {
    Proved,
    Retries,
    Attempts,
    Tokens,
    Repeats,
    GaveUp,
    AgentFailed,
    Alarm,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Outcome {
    Proved,
    NotProved,
    NeedsPerson,
}

#[derive(Serialize, Deserialize)]
struct Line {
    n: u64,
    at: u64,
    /// SHA-256 of the line before, without its end.
    prev: String,
    #[serde(flatten)]
    event: Event,
}

pub struct Log {
    folder: PathBuf,
    file: File,
    n: u64,
    prev: String,
}

pub const EVENTS: &str = "events.jsonl";
const FIRST: &str = "";
/// Of a transcript that is read again.
const MAX_LOG: u64 = 256 * 1024 * 1024;

pub struct Transcript {
    /// With their times.
    pub events: Vec<(u64, Event)>,
    /// Bytes that are whole lines.
    whole: usize,
    /// The hash of the last line.
    pub head: String,
}

pub fn read_events(text: &[u8]) -> Result<Transcript, String> {
    let mut out = Vec::new();
    let (mut from, mut prev) = (0, FIRST.to_string());
    while let Some(len) = text[from..].iter().position(|b| *b == b'\n') {
        let raw = &text[from..from + len];
        let n = out.len() as u64;
        let l: Line = serde_json::from_slice(raw).map_err(|e| format!("line {} of the transcript: {e}", n + 1))?;
        if l.n != n || l.prev != prev {
            return Err(format!("line {} of the transcript does not follow the one before it: it was changed", n + 1));
        }
        prev = sha256(raw);
        out.push((l.at, l.event));
        from += len + 1;
    }
    Ok(Transcript { events: out, whole: from, head: prev })
}

impl Log {
    /// Opens the transcript in `folder`, or begins one. It stays locked until this value is dropped or the
    /// process ends, however it ends.
    pub fn open(folder: &Path) -> Result<(Log, Vec<(u64, Event)>), String> {
        let say = |e: std::io::Error| format!("{}: {e}", folder.display());
        std::fs::create_dir_all(folder.join("blobs")).map_err(say)?;
        let path = folder.join(EVENTS);
        let mut file = OpenOptions::new().read(true).append(true).create(true).open(&path).map_err(say)?;
        // A process that is just being started holds the lock for a moment, too: hence more than one try.
        let mut tries = 0;
        while let Err(e) = file.try_lock() {
            match e {
                std::fs::TryLockError::WouldBlock if tries < 20 => {
                    tries += 1;
                    std::thread::sleep(std::time::Duration::from_millis(25));
                }
                std::fs::TryLockError::WouldBlock => return Err("another Mantis is working on this run".into()),
                std::fs::TryLockError::Error(e) => return Err(say(e)),
            }
        }
        let mut text = Vec::new();
        (&file).take(MAX_LOG).read_to_end(&mut text).map_err(say)?;
        if text.len() as u64 == MAX_LOG {
            // What follows would be taken for a torn line and cut off.
            return Err(format!("{}: too long for a transcript", path.display()));
        }
        let Transcript { events, whole, head: prev } =
            read_events(&text).map_err(|e| format!("{}: {e}", path.display()))?;
        if whole < text.len() {
            // The line that was being written when Mantis was killed.
            file.set_len(whole as u64).map_err(say)?;
        }
        file.flush().map_err(say)?;
        Ok((Log { folder: folder.to_path_buf(), file, n: events.len() as u64, prev }, events))
    }

    pub fn write(&mut self, event: &Event) -> Result<u64, String> {
        let at = now_ms();
        let line = Line { n: self.n, at, prev: self.prev.clone(), event: event.clone() };
        let mut bytes = serde_json::to_vec(&line).expect("plain data");
        self.prev = sha256(&bytes);
        self.n += 1;
        bytes.push(b'\n');
        self.file
            .write_all(&bytes)
            .and_then(|()| self.file.sync_data())
            .map_err(|e| format!("cannot write the transcript: {e}"))?;
        crash_point();
        Ok(at)
    }

    pub fn blobs(&self) -> Blobs {
        Blobs(self.folder.join("blobs"))
    }
}

/// For the tests of resuming: ends the process, as hard as a loss of power, after so many events.
fn crash_point() {
    #[cfg(debug_assertions)]
    {
        use std::sync::atomic::{AtomicU64, Ordering};
        static SEEN: AtomicU64 = AtomicU64::new(0);
        if let Some(n) = std::env::var("MANTIS_TEST_CRASH_AFTER").ok().and_then(|v| v.parse::<u64>().ok())
            && SEEN.fetch_add(1, Ordering::SeqCst) + 1 == n
        {
            let _ = rustix::process::kill_process(rustix::process::getpid(), rustix::process::Signal::KILL);
        }
    }
}

/// Texts by their hash.
#[derive(Clone, Debug)]
pub struct Blobs(pub PathBuf);

impl Blobs {
    pub fn put(&self, text: &str) -> Result<Blob, String> {
        let hash = sha256(text.as_bytes());
        let path = self.0.join(&hash);
        if !path.exists() {
            write_atomic(&path, text.as_bytes())?;
        }
        Ok(hash)
    }

    pub fn put_json<T: Serialize>(&self, v: &T) -> Result<Blob, String> {
        self.put(&serde_json::to_string(v).expect("plain data"))
    }

    pub fn get(&self, hash: &str) -> Result<String, String> {
        if hash.len() != 64 || !hash.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!("{hash:?} is no hash"));
        }
        let text = read_text(&self.0.join(hash), 64 * MAX_FILE)?;
        if sha256(text.as_bytes()) != hash {
            return Err(format!("the text {hash} of the transcript was changed"));
        }
        Ok(text)
    }

    pub fn get_json<T: for<'de> Deserialize<'de>>(&self, hash: &str) -> Result<T, String> {
        serde_json::from_str(&self.get(hash)?).map_err(|e| format!("the text {hash} of the transcript: {e}"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ev(n: u32) -> Event {
        Event::Unusable { branch: 0, attempt: n, why: "x".into() }
    }

    #[test]
    fn goes_on_after_a_torn_line_and_finds_changes() {
        let d = tempfile::tempdir().unwrap();
        let path = d.path().join(EVENTS);
        {
            let (mut l, e) = Log::open(d.path()).unwrap();
            assert!(e.is_empty());
            l.write(&ev(1)).unwrap();
            l.write(&ev(2)).unwrap();
            assert!(Log::open(d.path()).err().unwrap().contains("another Mantis"));
        }
        let whole = std::fs::read(&path).unwrap();
        for cut in 1..60 {
            std::fs::write(&path, &whole[..whole.len() - cut]).unwrap();
            let (mut l, e) = Log::open(d.path()).unwrap();
            assert_eq!(e.len(), 1);
            l.write(&ev(3)).unwrap();
            drop(l);
            assert_eq!(Log::open(d.path()).unwrap().1.len(), 2);
        }
        let changed = String::from_utf8(whole).unwrap().replacen("\"attempt\":1", "\"attempt\":7", 1);
        std::fs::write(&path, changed).unwrap();
        assert!(Log::open(d.path()).err().unwrap().contains("changed"));
    }

    #[test]
    fn blobs_are_what_they_were() {
        let d = tempfile::tempdir().unwrap();
        let b = Blobs(d.path().to_path_buf());
        let h = b.put("text").unwrap();
        assert_eq!(b.get(&h).unwrap(), "text");
        std::fs::write(d.path().join(&h), "Text").unwrap();
        assert!(b.get(&h).unwrap_err().contains("changed"));
        assert!(b.get("../../etc/passwd").is_err());
    }
}
