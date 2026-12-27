//! Finds Aeneas and what belongs to it. Nothing is downloaded.

use std::path::{Path, PathBuf};
use std::time::Duration;

use mantis_core::{Failure, Trusted, sha256};
use mantis_run::Job;

/// The release that the tests of Mantis run with.
pub const TESTED: &str = "nightly-2026.12.27-fc4a884";

/// What of Aeneas's library gave the same as Rust's own, below a line that names the release. See compare/README.md.
const COMPARED: &str = include_str!("../compare/compared.txt");

/// The release that has been compared, and the names in Lean of what a program may use, one in each line.
pub fn compared() -> (&'static str, &'static str) {
    let (head, names) = COMPARED.split_once('\n').unwrap_or_default();
    (head.rsplit_once(". ").unwrap_or_default().1, names)
}

fn has_been_compared(version: &str) -> Result<(), String> {
    let (release, _) = compared();
    if version == release {
        return Ok(());
    }
    Err(format!(
        "MANTIS_AENEAS has {version}, which has not been compared with Rust. What Aeneas says about Rust's library is not \
         right in every place, so Mantis works only with {release}, for which it has a list of what is. docs/aeneas.md has \
         the commands to get it, and crates/mantis-aeneas/compare/README.md says how a release is compared."
    ))
}

pub const HOW_TO_GET: &str = "four things that belong together are needed, about 1.3 GB to download and 7 GB on disk: \
     (1) the release nightly-2026.12.27-fc4a884 of Aeneas (https://github.com/AeneasVerif/aeneas/releases) with its \
     `lean-build-aeneas-...` archive unpacked into backends/lean/.lake/build, its folder in MANTIS_AENEAS; \
     (2) the Rust toolchain that its file `rust-toolchain` names, with the component rustc-dev, its folder in \
     MANTIS_AENEAS_RUST; \
     (3) the Lean that backends/lean/lean-toolchain names, its folder in MANTIS_AENEAS_LEAN; \
     (4) Mathlib at the revision of backends/lean/lake-manifest.json with its compiled files (`lake exe cache get`), its \
     folder in MANTIS_AENEAS_MATHLIB. docs/aeneas.md has the versions and the commands";

#[derive(Debug)]
pub struct Aeneas {
    pub root: PathBuf,
    pub rust: PathBuf,
    pub lean: PathBuf,
    /// Folders with compiled Lean modules.
    pub libraries: Vec<PathBuf>,
    pub version: String,
    pub trusted: Vec<Trusted>,
}

fn hash(what: &str, version: &str, path: &Path) -> Result<Trusted, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(Trusted { what: what.into(), version: version.into(), sha256: Some(sha256(&bytes)) })
}

fn folder(variable: &str, what: &str) -> Result<PathBuf, String> {
    let p = std::env::var_os(variable)
        .filter(|p| !p.is_empty())
        .ok_or_else(|| format!("{what} is not here ({variable} is not set): {HOW_TO_GET}"))?;
    PathBuf::from(&p).canonicalize().map_err(|e| format!("{variable} names {}: {e}", Path::new(&p).display()))
}

/// The first line that a program prints about itself.
fn says(job: &Job) -> Result<String, String> {
    let done = mantis_run::run(job)?;
    let text = String::from_utf8_lossy(&done.stdout).lines().next().unwrap_or_default().trim().to_string();
    if done.ok() && !text.is_empty() {
        return Ok(text);
    }
    let why = done.stopped(job).unwrap_or_else(|| String::from_utf8_lossy(&done.stderr).chars().take(500).collect());
    Err(format!("{} does not run: {why}", job.program.display()))
}

pub fn find() -> Result<Aeneas, Failure> {
    open().map_err(Failure)
}

fn open() -> Result<Aeneas, String> {
    let root = folder("MANTIS_AENEAS", "Aeneas")?;
    let base = root.join("backends/lean");
    let library = base.join(".lake/build/lib/lean");
    for f in ["aeneas", "charon", "charon-driver", "rust-toolchain", "backends/lean/lean-toolchain"] {
        if !root.join(f).is_file() {
            return Err(format!("{} is not a release of Aeneas ({f} is missing): {HOW_TO_GET}", root.display()));
        }
    }
    if !library.join("Aeneas.olean").is_file() {
        return Err(format!("{} is missing: unpack lean-build-aeneas-... there", library.display()));
    }
    let rust = folder("MANTIS_AENEAS_RUST", "the Rust toolchain of Aeneas")?;
    let lean = folder("MANTIS_AENEAS_LEAN", "the Lean of Aeneas")?;
    let mathlib = folder("MANTIS_AENEAS_MATHLIB", "Mathlib")?;

    let read = |p: PathBuf| std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()));
    // `leanprover/lean4:v4.38.0-rc2`
    let wanted = read(base.join("lean-toolchain"))?;
    let wanted = wanted.trim().rsplit(":v").next().unwrap_or_default().to_string();
    let mut job = Job::new(lean.join("bin/lean"), &lean).arg("--version");
    job.read = vec![lean.clone()];
    let have = says(&job)?;
    if wanted.is_empty() || !have.contains(&format!("version {wanted},")) {
        return Err(format!("this Aeneas needs Lean {wanted}, but MANTIS_AENEAS_LEAN is {have}"));
    }
    // `nightly-2026-11-25` stands in the file; the compiler gives the day of its last commit, one day before.
    if !rust.join("bin/rustc").is_file() {
        return Err(format!("{} is not a Rust toolchain (bin/rustc is missing)", rust.display()));
    }
    let channel = read(root.join("rust-toolchain"))?;
    let channel = channel.split('"').nth(1).unwrap_or("a nightly").to_string();

    let mut libraries = vec![library, mathlib.join(".lake/build/lib/lean")];
    let mut packages: Vec<PathBuf> = std::fs::read_dir(mathlib.join(".lake/packages"))
        .map_err(|e| format!("{}: the packages of Mathlib are missing: {e}", mathlib.display()))?
        .filter_map(|e| Some(e.ok()?.path().join(".lake/build/lib/lean")))
        .filter(|p| p.is_dir())
        .collect();
    packages.sort();
    libraries.extend(packages);
    if !libraries[1].is_dir() {
        return Err(format!("{} has no compiled files: run `lake exe cache get` there", mathlib.display()));
    }

    let mut found =
        Aeneas { root: root.clone(), rust: rust.clone(), lean, libraries, version: String::new(), trusted: Vec::new() };
    let mut job = found.job("aeneas", &root);
    job.args = vec!["-version".into()];
    found.version = says(&job)?;
    has_been_compared(&found.version)?;
    let mut job = found.job("charon", &root);
    job.args = vec!["version".into()];
    let charon = says(&job)?;
    let mut trusted = vec![
        hash("Aeneas, which translates the program to Lean", &found.version, &root.join("aeneas"))?,
        hash("Charon, which reads Rust for Aeneas", &charon, &root.join("charon"))?,
        hash("Charon, the part in the Rust compiler", &charon, &root.join("charon-driver"))?,
    ];
    let lib = rust.join("lib");
    let mut drivers: Vec<PathBuf> = std::fs::read_dir(&lib)
        .map_err(|e| format!("{}: {e}", lib.display()))?
        .filter_map(|e| Some(e.ok()?.path()))
        .filter(|p| p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with("librustc_driver")))
        .collect();
    drivers.sort();
    if drivers.is_empty() {
        return Err(format!("{} has no librustc_driver: the component rustc-dev is needed", rust.display()));
    }
    for d in drivers {
        trusted.push(hash("the Rust compiler, whose front end Charon uses", &channel, &d)?);
    }
    found.trusted = trusted;
    Ok(found)
}

impl Aeneas {
    /// A run of a program of the release. Charon is told that the toolchain is there, or it would call rustup.
    pub fn job(&self, program: &str, cwd: &Path) -> Job {
        let mut job = Job::new(self.root.join(program), cwd);
        let mut path = self.rust.join("bin").into_os_string();
        path.push(":/usr/bin:/bin");
        job.env.push(("PATH".into(), path));
        job.env.push(("CHARON_TOOLCHAIN_IS_IN_PATH".into(), "1".into()));
        for k in ["DYLD_FALLBACK_LIBRARY_PATH", "LD_LIBRARY_PATH"] {
            job.env.push((k.into(), self.rust.join("lib").into()));
        }
        job.env.push(("TMPDIR".into(), cwd.into()));
        job.env.push(("HOME".into(), cwd.into()));
        job.read = vec![self.root.clone(), self.rust.clone(), cwd.to_path_buf()];
        job.time = Duration::from_secs(60);
        job.fork = true;
        job
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_list_is_for_the_tested_release() {
        let (release, names) = compared();
        assert_eq!(release, format!("aeneas {TESTED}"));
        assert!(HOW_TO_GET.contains(TESTED));
        assert_eq!(has_been_compared(release), Ok(()));
        let why = has_been_compared("aeneas nightly-2027.01.03-0123abc").unwrap_err();
        assert!(why.contains("has not been compared") && why.contains(TESTED), "{why}");
        assert!(names.lines().count() > 800 && names.lines().all(|n| n.starts_with("Aeneas.Std.")));
        for n in ["Aeneas.Std.core.slice.Slice.len", "Aeneas.Std.instHAddUScalarResult"] {
            assert_eq!(names.lines().any(|l| l == n), n.contains("inst"), "{n}");
        }
    }
}
