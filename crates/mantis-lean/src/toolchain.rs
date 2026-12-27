//! Finds Lean on this machine, without elan, which would download what is missing.

use std::path::{Path, PathBuf};

use mantis_core::{Failure, Trusted, named_in, sha256};

/// Earlier kernels have accepted proofs of `False` (lean4#14806, #14807 and #14838 were the last to be repaired).
pub const OLDEST: (u32, u32, u32) = (4, 33, 1);

pub const HOW_TO_GET: &str = "install elan (https://github.com/leanprover/elan) and run \
     `elan toolchain install leanprover/lean4:v4.33.1`, or set MANTIS_LEAN_TOOLCHAIN to the folder of a toolchain";

const NANODA: &str = "MANTIS_NANODA";

#[derive(Clone, Debug)]
pub struct Toolchain {
    pub root: PathBuf,
    pub version: (u32, u32, u32),
    /// What `lean --version` prints.
    pub text: String,
}

impl Toolchain {
    pub fn lean(&self) -> PathBuf {
        self.root.join("bin/lean")
    }

    pub fn version(&self) -> String {
        let (a, b, c) = self.version;
        format!("{a}.{b}.{c}")
    }

    /// What is trusted, with hashes. It reads the whole library, so it is asked for once.
    pub fn trusted(&self) -> Result<Vec<Trusted>, String> {
        let mut trusted = vec![hash_of("Lean, its kernel and elaborator", &self.text, &self.root.join("bin/lean"))?];
        // The program is a small shell around these.
        for dir in ["lib/lean", "lib"] {
            let Ok(d) = std::fs::read_dir(self.root.join(dir)) else { continue };
            let mut libs: Vec<PathBuf> = d.filter_map(|e| Some(e.ok()?.path())).collect();
            libs.sort();
            for l in libs {
                let name = l.file_name().and_then(|n| n.to_str()).unwrap_or_default();
                let shared = name.ends_with(".dylib") || name.ends_with(".so") || name.contains(".so.");
                if shared && ["libleanshared", "libInit_shared", "libgmp", "libuv"].iter().any(|p| name.starts_with(p))
                {
                    trusted.push(hash_of(&format!("Lean, {name}"), &self.text, &l)?);
                }
            }
        }
        let base = self.root.join("lib/lean");
        trusted.push(library("Lean, the library Init and Std", &self.text, &base, &["Init", "Std"])?);
        Ok(trusted)
    }
}

/// `v4.33.1` out of a folder name such as `leanprover--lean4---v4.33.1`. Release candidates have no number here:
/// they are used only when somebody names them.
fn release(folder: &str) -> Option<(u32, u32, u32)> {
    let mut n = folder.strip_prefix("leanprover--lean4---v")?.split('.').map(|p| p.parse().ok());
    let v = (n.next()??, n.next()??, n.next()??);
    n.next().is_none().then_some(v)
}

fn elan_toolchains() -> Result<Vec<PathBuf>, Failure> {
    let home = named_in("ELAN_HOME")?.or(named_in("HOME")?.map(|h| h.join(".elan")));
    let Some(dir) = home.and_then(|h| std::fs::read_dir(h.join("toolchains")).ok()) else { return Ok(Vec::new()) };
    let mut all: Vec<PathBuf> = dir.filter_map(|e| Some(e.ok()?.path())).collect();
    all.sort();
    Ok(all)
}

/// The version as the program itself says it.
fn asked(root: &Path) -> Result<((u32, u32, u32), String), String> {
    let mut job = mantis_run::Job::new(root.join("bin/lean"), root).arg("--version");
    job.read = vec![root.to_path_buf()];
    job.time = std::time::Duration::from_secs(60);
    let done = mantis_run::run(&job)?;
    let text = String::from_utf8_lossy(&done.stdout).trim().to_string();
    let v = text.split("version ").nth(1).and_then(|r| r.split([',', '-', ' ']).next()).unwrap_or_default();
    let n: Vec<u32> = v.split('.').filter_map(|p| p.parse().ok()).collect();
    match n[..] {
        [a, b, c] if done.ok() => Ok(((a, b, c), text)),
        _ => Err(format!("{} does not say its version: {text}", root.display())),
    }
}

fn hash_of(what: &str, version: &str, path: &Path) -> Result<Trusted, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(Trusted { what: what.into(), version: version.into(), sha256: Some(sha256(&bytes)) })
}

/// The toolchain in this folder, or the one of `MANTIS_LEAN_TOOLCHAIN`, or the newest release of elan.
pub fn find(named: Option<&Path>) -> Result<Toolchain, Failure> {
    // `second` looks at these as well, and has no words for what is wrong with them.
    let (elan, _) = (elan_toolchains()?, named_in(NANODA)?);
    let root = match named.map(|p| Ok(Some(p.to_path_buf()))).unwrap_or_else(|| named_in("MANTIS_LEAN_TOOLCHAIN"))? {
        Some(r) => r,
        None => elan
            .into_iter()
            .filter_map(|p| Some((release(p.file_name()?.to_str()?)?, p)))
            .filter(|(v, p)| *v >= OLDEST && p.join("bin/lean").exists())
            .max()
            .map(|(_, p)| p)
            .ok_or_else(|| Failure(format!("there is no Lean of at least version 4.33.1 here: {HOW_TO_GET}")))?,
    };
    open(&root).map_err(Failure)
}

fn open(root: &Path) -> Result<Toolchain, String> {
    let root = root.canonicalize().map_err(|e| format!("{}: {e}", root.display()))?;
    if !root.join("bin/lean").is_file() {
        return Err(format!("{} is not a Lean toolchain (bin/lean is missing): {HOW_TO_GET}", root.display()));
    }
    let (version, text) = asked(&root)?;
    if version < OLDEST {
        return Err(format!(
            "Lean {}.{}.{} is too old: kernels before 4.33.1 have accepted false proofs; {HOW_TO_GET}",
            version.0, version.1, version.2
        ));
    }
    Ok(Toolchain { root, version, text })
}

/// The compiled library that proofs build on. One hash over the names and hashes of the files of these modules.
pub fn library(what: &str, version: &str, base: &Path, tops: &[&str]) -> Result<Trusted, String> {
    let mut todo: Vec<PathBuf> = tops.iter().map(|t| base.join(t)).filter(|p| p.is_dir()).collect();
    let mut files = Vec::new();
    for top in tops {
        for end in ["olean", "olean.private", "olean.server"] {
            files.push(base.join(format!("{top}.{end}")));
        }
    }
    files.retain(|f| f.is_file());
    while let Some(d) = todo.pop() {
        for e in std::fs::read_dir(&d).map_err(|e| format!("{}: {e}", d.display()))? {
            let p = e.map_err(|e| e.to_string())?.path();
            if p.is_dir() {
                todo.push(p);
            } else if p
                .to_str()
                .is_some_and(|s| [".olean", ".olean.private", ".olean.server"].iter().any(|e| s.ends_with(e)))
            {
                files.push(p);
            }
        }
    }
    files.sort();
    // About 700 MB: worth four threads.
    let next = std::sync::atomic::AtomicUsize::new(0);
    let hashes = std::sync::Mutex::new(vec![Err(String::new()); files.len()]);
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(f) = files.get(i) else { break };
                    let h = std::fs::read(f).map(|b| sha256(&b)).map_err(|e| format!("{}: {e}", f.display()));
                    if let Ok(mut all) = hashes.lock() {
                        all[i] = h;
                    }
                }
            });
        }
    });
    let mut list = String::new();
    for (f, h) in files.iter().zip(hashes.into_inner().map_err(|e| e.to_string())?) {
        list += &format!("{}  {}\n", h?, f.strip_prefix(base).unwrap_or(f).display());
    }
    Ok(Trusted {
        what: format!("{what} ({} files, hash of their hashes)", files.len()),
        version: version.into(),
        sha256: Some(sha256(list.as_bytes())),
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Nanoda,
    /// It has no option that says its version; its hash and the toolchain it came with stand for it.
    ConRon,
}

/// A kernel written in another language by other people.
#[derive(Clone, Debug)]
pub struct Second {
    pub kind: Kind,
    pub program: PathBuf,
    pub trusted: Trusted,
}

impl Second {
    pub fn name(&self) -> &'static str {
        match self.kind {
            Kind::Nanoda => "nanoda",
            Kind::ConRon => "con-ron",
        }
    }
}

/// nanoda from `MANTIS_NANODA`, or what the toolchain brings itself. Toolchains before 4.35 bring none, and any later
/// nanoda can read what they write. `format` is the version of the text.
pub fn second(lean: &Toolchain, format: &str) -> Option<Second> {
    if std::env::var_os(NANODA).is_some() {
        return nanoda(&named_in(NANODA).ok()??);
    }
    let own = lean.root.join("bin");
    if let Some(s) = nanoda(&own.join("nanoda_bin")).or_else(|| con_ron(&own.join("con-ron"), lean)) {
        return Some(s);
    }
    if format != "3.1.0" {
        return None;
    }
    elan_toolchains().ok()?.into_iter().rev().find_map(|t| nanoda(&t.join("bin/nanoda_bin")))
}

fn help(program: &Path) -> Option<String> {
    let mut job = mantis_run::Job::new(program, program.parent()?).arg("--help");
    job.time = std::time::Duration::from_secs(20);
    Some(String::from_utf8_lossy(&mantis_run::run(&job).ok()?.stdout).into_owned())
}

fn nanoda(program: &Path) -> Option<Second> {
    let program = program.canonicalize().ok()?;
    let version = help(&program)?.lines().next().filter(|l| l.starts_with("nanoda"))?.trim().to_string();
    let trusted = hash_of("nanoda, a second kernel in Rust, asked beside the first", &version, &program).ok()?;
    Some(Second { kind: Kind::Nanoda, program, trusted })
}

fn con_ron(program: &Path, lean: &Toolchain) -> Option<Second> {
    let program = program.canonicalize().ok()?;
    if !help(&program)?.contains("FILE.ndjson") {
        return None;
    }
    let version = format!("as it came with Lean {}", lean.version());
    let trusted = hash_of("con-ron, a second kernel, asked beside the first", &version, &program).ok()?;
    Some(Second { kind: Kind::ConRon, program, trusted })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn release_names() {
        assert_eq!(release("leanprover--lean4---v4.33.1"), Some((4, 33, 1)));
        for other in ["leanprover--lean4---v4.36.0-rc1", "leanprover--lean4---nightly", "x", "leanprover--lean4---v4.1"]
        {
            assert_eq!(release(other), None);
        }
    }
}
