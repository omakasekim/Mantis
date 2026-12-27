//! Keeps an agent from writing to the project while it works.
//!
//! A run does not depend on it: the task is in memory, and Mantis looks after every answer whether the
//! specification on the disk is still the same. This is for what comes after the run.

use std::path::Path;

/// How the project is protected on this system, or why it is not.
pub fn kind() -> Result<&'static str, String> {
    match mantis_run::containment() {
        mantis_run::Containment::Seatbelt => Ok("sandbox-exec"),
        mantis_run::Containment::Bubblewrap => Ok("bwrap"),
        mantis_run::Containment::None(why) => Err(why.clone()),
    }
}

pub fn on_path(program: &str) -> bool {
    if program.contains('/') { Path::new(program).is_file() } else { mantis_core::on_path(program).is_some() }
}

/// The command, started so that it can read but not change what is below `root`.
pub fn read_only(root: &Path, argv: Vec<String>) -> Result<Vec<String>, String> {
    let how = kind()?;
    let path = root.to_str().ok_or("the path of the project is not UTF-8")?;
    let mut out: Vec<String> = if how == "bwrap" {
        let bwrap = mantis_run::bubblewrap().ok_or("bubblewrap is gone")?;
        let args = ["--die-with-parent", "--dev-bind", "/", "/", "--ro-bind", path, path, "--"].map(String::from);
        std::iter::once(bwrap.to_string_lossy().into_owned()).chain(args).collect()
    } else {
        if path.contains(['"', '\\']) {
            return Err("the path of the project has a quote or a backslash in it".into());
        }
        let rules = format!("(version 1)(allow default)(deny file-write* (subpath \"{path}\"))");
        vec!["/usr/bin/sandbox-exec".into(), "-p".into(), rules]
    };
    out.extend(argv);
    Ok(out)
}
