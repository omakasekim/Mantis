#![allow(dead_code)]

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::Duration;

use mantis_aeneas::AeneasBackend;
use mantis_core::{Candidate, Limits, Task};

/// One for all tests of a file: it compiles its programs once.
pub fn aeneas() -> &'static AeneasBackend {
    static B: OnceLock<AeneasBackend> = OnceLock::new();
    B.get_or_init(AeneasBackend::new)
}

/// Without the tool there is nothing to test. With `MANTIS_REQUIRE_AENEAS` that is an error,
/// and what does not work is one always.
pub fn missing() -> bool {
    use mantis_core::Backend;
    match aeneas().available() {
        Err(e) if e.0.contains(mantis_aeneas::HOW_TO_GET) && std::env::var_os("MANTIS_REQUIRE_AENEAS").is_none() => {
            eprintln!("not tested: {e}");
            true
        }
        _ => false,
    }
}

pub struct Work {
    _dir: tempfile::TempDir,
    pub limits: Limits,
}

pub fn work() -> Work {
    let dir = tempfile::tempdir().unwrap();
    let limits = Limits { time: Duration::from_secs(300), memory_mb: 8000, work: dir.path().to_path_buf() };
    Work { _dir: dir, limits }
}

pub fn files(root: &Path) -> BTreeMap<String, String> {
    let mut all = BTreeMap::new();
    let mut todo = vec![root.to_path_buf()];
    while let Some(d) = todo.pop() {
        for e in std::fs::read_dir(&d).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() {
                todo.push(p);
            } else {
                let name = p.strip_prefix(root).unwrap().to_str().unwrap().to_string();
                all.insert(name, std::fs::read_to_string(&p).unwrap());
            }
        }
    }
    all
}

pub fn examples() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/aeneas")
}

pub fn task(spec: BTreeMap<String, String>) -> Task {
    Task { name: "test".into(), backend: "aeneas".into(), spec, notes: String::new() }
}

pub fn spec(text: &str) -> Task {
    task([("Spec.lean".to_string(), text.to_string())].into())
}

pub fn solution(text: &str) -> Candidate {
    Candidate { files: [("Solution.lean".to_string(), text.to_string())].into() }
}
