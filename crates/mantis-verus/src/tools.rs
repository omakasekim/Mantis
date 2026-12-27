//! Finds Verus and the Rust toolchain it was built for. Nothing is downloaded.

use std::path::{Path, PathBuf};
use std::time::Duration;

use mantis_core::{Failure, Trusted, sha256};
use mantis_run::{Done, Job};
use serde::Deserialize;

/// The release that the tests of Mantis run with.
pub const TESTED: &str = "0.2026.12.20.7c69201";

pub const HOW_TO_GET: &str = "download a release of Verus (https://github.com/verus-lang/verus/releases), unpack it, set \
     MANTIS_VERUS to its folder, and run `rustup toolchain install VERSION --profile minimal` with the version its \
     version.json names; MANTIS_VERUS_RUST can name the folder of that toolchain, if it is not where rustup puts it";

#[derive(Clone, Debug)]
pub struct Verus {
    pub root: PathBuf,
    /// The Rust toolchain.
    pub rust: PathBuf,
    pub trusted: Vec<Trusted>,
}

#[derive(Deserialize)]
struct About {
    verus: AboutVerus,
}

#[derive(Deserialize)]
struct AboutVerus {
    version: String,
    toolchain: String,
}

fn hash(what: &str, version: &str, path: &Path) -> Result<Trusted, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(Trusted { what: what.into(), version: version.into(), sha256: Some(sha256(&bytes)) })
}

fn on_path(name: &str) -> Option<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH")?).map(|d| d.join(name)).find(|p| p.is_file())
}

pub fn find() -> Result<Verus, Failure> {
    let root = match std::env::var_os("MANTIS_VERUS") {
        Some(r) => PathBuf::from(r),
        None => on_path("verus")
            .and_then(|p| Some(p.canonicalize().ok()?.parent()?.to_path_buf()))
            .ok_or_else(|| Failure(format!("Verus is not here: {HOW_TO_GET}")))?,
    };
    open(&root).map_err(Failure)
}

fn open(root: &Path) -> Result<Verus, String> {
    let root = root.canonicalize().map_err(|e| format!("{}: {e}; {HOW_TO_GET}", root.display()))?;
    for f in ["rust_verify", "z3", "vstd.vir", "libvstd.rlib", "version.json"] {
        if !root.join(f).is_file() {
            return Err(format!("{} is not a release of Verus ({f} is missing): {HOW_TO_GET}", root.display()));
        }
    }
    let about = std::fs::read_to_string(root.join("version.json")).map_err(|e| e.to_string())?;
    let about: About = serde_json::from_str(&about).map_err(|e| format!("version.json of Verus: {e}"))?;
    let version = about.verus.version;
    let toolchain = about.verus.toolchain.split_whitespace().next().unwrap_or_default().to_string();
    let rust = match std::env::var_os("MANTIS_VERUS_RUST") {
        Some(p) => PathBuf::from(p),
        None => std::env::var_os("RUSTUP_HOME")
            .map(PathBuf::from)
            .or_else(|| std::env::var_os("HOME").map(|h| Path::new(&h).join(".rustup")))
            .map(|h| h.join("toolchains").join(&toolchain))
            .ok_or("neither RUSTUP_HOME nor HOME is set")?,
    };
    let rust = rust.canonicalize().map_err(|_| {
        format!(
            "Verus {version} needs the Rust toolchain {toolchain}, which is not here. Get it with `rustup toolchain install \
             {toolchain} --profile minimal`, or name its folder in MANTIS_VERUS_RUST"
        )
    })?;
    let mut trusted = vec![
        hash(
            "Verus, which turns Rust with its annotations into questions for a solver",
            &version,
            &root.join("rust_verify"),
        )?,
        hash("z3, the solver of Verus", &version, &root.join("z3"))?,
        hash("vstd, the library of Verus, with the axioms it is built on", &version, &root.join("vstd.vir"))?,
        hash("vstd, compiled", &version, &root.join("libvstd.rlib"))?,
    ];
    let lib = rust.join("lib");
    let mut drivers: Vec<PathBuf> = std::fs::read_dir(&lib)
        .map_err(|e| format!("{}: {e}", lib.display()))?
        .filter_map(|e| Some(e.ok()?.path()))
        .filter(|p| p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with("librustc_driver")))
        .collect();
    drivers.sort();
    if drivers.is_empty() {
        return Err(format!("{} is not a complete Rust toolchain", rust.display()));
    }
    for d in drivers {
        trusted.push(hash("the Rust compiler, whose front end Verus uses", &toolchain, &d)?);
    }
    Ok(Verus { root, rust, trusted })
}

impl Verus {
    pub fn job(&self, cwd: &Path, args: &[&str], time: Duration, memory_mb: u64) -> Job {
        // `verus` itself only starts this program, through rustup, which wants a home folder and the network.
        let mut job = Job::new(self.root.join("rust_verify"), cwd);
        job.args =
            ["--sysroot".into(), self.rust.clone().into()].into_iter().chain(args.iter().map(Into::into)).collect();
        let lib = self.rust.join("lib");
        for k in ["DYLD_FALLBACK_LIBRARY_PATH", "LD_LIBRARY_PATH"] {
            job.env.push((k.into(), lib.clone().into()));
        }
        job.env.push(("VERUS_Z3_PATH".into(), self.root.join("z3").into()));
        job.env.push(("TMPDIR".into(), cwd.into()));
        job.read = vec![self.root.clone(), self.rust.clone()];
        job.write = vec![cwd.to_path_buf()];
        job.time = time;
        job.memory_mb = memory_mb;
        // It starts z3.
        job.fork = true;
        job
    }

    pub fn start(&self, job: &Job) -> Result<Done, Failure> {
        mantis_run::run(job).map_err(Failure)
    }
}
