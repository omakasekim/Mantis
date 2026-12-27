//! A folder for temporary files that does not stay behind.

use std::fs::File;
use std::io;
use std::path::Path;

/// Its name in the folder. The process that made the folder holds a lock on it.
const IN_USE: &str = "in-use";

/// A folder for temporary files. It goes when this value does. If the process ends before, by ctrl+c or in a crash,
/// the next one that makes a folder with the same prefix removes it.
#[derive(Debug)]
pub struct Folder {
    // Fields go in this order, so the lock is held until the folder is gone.
    dir: tempfile::TempDir,
    _lock: Option<File>,
}

impl Folder {
    /// In the system's folder for temporary files, with a name that begins with `prefix`.
    pub fn new(prefix: &str) -> io::Result<Folder> {
        Folder::within(&std::env::temp_dir(), prefix)
    }

    fn within(parent: &Path, prefix: &str) -> io::Result<Folder> {
        let dir = tempfile::Builder::new().prefix(prefix).tempdir_in(parent)?;
        let lock = hold(dir.path());
        sweep(parent, prefix, dir.path());
        Ok(Folder { dir, _lock: lock })
    }

    pub fn path(&self) -> &Path {
        self.dir.path()
    }
}

/// The system gives a lock back when its process ends, however it ends. Not every disk has locks; without one the folder
/// is never taken for a forgotten one.
fn hold(dir: &Path) -> Option<File> {
    // The name comes after the lock: nobody may see the file while it is still free.
    let early = dir.join("in-use.new");
    let file = File::create(&early).ok()?;
    file.try_lock().ok()?;
    std::fs::rename(&early, dir.join(IN_USE)).ok()?;
    Some(file)
}

/// Removes the folders of processes that are gone. What cannot be told or removed stays where it is.
#[cfg(unix)]
fn sweep(parent: &Path, prefix: &str, own: &Path) {
    use rustix::fs::{Mode, OFlags};
    use std::os::unix::fs::MetadataExt;

    let Ok(me) = std::fs::symlink_metadata(own).map(|m| m.uid()) else { return };
    let Ok(all) = std::fs::read_dir(parent) else { return };
    for entry in all.flatten() {
        if !entry.file_name().as_encoded_bytes().starts_with(prefix.as_bytes()) {
            continue;
        }
        // On some systems everybody writes to this place, so a name says little: it has to be a real folder of ours.
        let path = entry.path();
        if !std::fs::symlink_metadata(&path).is_ok_and(|m| m.is_dir() && m.uid() == me) {
            continue;
        }
        // Neither a link nor a pipe that nobody writes to may lead this astray.
        let how = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC;
        let Ok(file) = rustix::fs::open(path.join(IN_USE), how, Mode::empty()).map(File::from) else { continue };
        if file.metadata().is_ok_and(|m| m.is_file()) && file.try_lock().is_ok() {
            // `file` is held until the folder is gone, so no second process does the same.
            let _ = std::fs::remove_dir_all(&path);
        }
    }
}

/// Here nobody can tell whose a folder is.
#[cfg(not(unix))]
fn sweep(_: &Path, _: &str, _: &Path) {}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::process::{Command, Stdio};
    use std::time::Duration;

    fn names(parent: &Path) -> Vec<String> {
        let mut n: Vec<String> =
            std::fs::read_dir(parent).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).collect();
        n.sort();
        n
    }

    #[test]
    fn it_goes_with_its_value() {
        let parent = tempfile::tempdir().unwrap();
        let (a, b) = (Folder::within(parent.path(), "x-").unwrap(), Folder::within(parent.path(), "x-").unwrap());
        std::fs::create_dir(a.path().join("more")).unwrap();
        std::fs::write(a.path().join("more/file"), "text").unwrap();
        assert_eq!(names(parent.path()).len(), 2);
        drop(b);
        assert!(a.path().join("more/file").exists());
        drop(a);
        assert!(names(parent.path()).is_empty());
    }

    #[test]
    fn only_forgotten_folders_of_ours_go() {
        let parent = tempfile::tempdir().unwrap();
        let p = parent.path();
        for forgotten in ["x-forgotten", "x-also/deep/er", "y-other"] {
            std::fs::create_dir_all(p.join(forgotten)).unwrap();
        }
        for name in ["x-forgotten", "x-also", "y-other"] {
            std::fs::write(p.join(name).join(IN_USE), "").unwrap();
        }
        // Without the file nobody knows whose it is.
        std::fs::create_dir(p.join("x-unknown")).unwrap();
        std::fs::write(p.join("x-file"), "").unwrap();
        // A link to a folder that looks forgotten, a link and a pipe in the place of the file.
        std::os::unix::fs::symlink(p.join("y-other"), p.join("x-link")).unwrap();
        std::fs::create_dir(p.join("x-linked-file")).unwrap();
        std::os::unix::fs::symlink(p.join("y-other").join(IN_USE), p.join("x-linked-file").join(IN_USE)).unwrap();
        std::fs::create_dir(p.join("x-pipe")).unwrap();
        let made = Command::new("mkfifo").arg(p.join("x-pipe").join(IN_USE)).status().unwrap();
        assert!(made.success());

        let f = Folder::within(p, "x-").unwrap();
        let own = f.path().file_name().unwrap().to_str().unwrap().to_string();
        let mut left = names(p);
        left.retain(|n| *n != own);
        assert_eq!(left, ["x-file", "x-link", "x-linked-file", "x-pipe", "x-unknown", "y-other"]);
        assert!(p.join("y-other").join(IN_USE).exists());
    }

    const PARENT: &str = "MANTIS_RUN_TEST_PARENT";

    /// The other process of the next test. On its own it does nothing.
    #[test]
    fn holds_a_folder_until_it_is_killed() {
        let Some(parent) = std::env::var_os(PARENT) else { return };
        let _f = Folder::within(Path::new(&parent), "x-").unwrap();
        std::fs::write(Path::new(&parent).join("ready"), "").unwrap();
        std::thread::sleep(Duration::from_secs(60));
    }

    #[test]
    fn a_killed_process_leaves_nothing_for_long() {
        let parent = tempfile::tempdir().unwrap();
        let p = parent.path();
        let mut other = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "folder::tests::holds_a_folder_until_it_is_killed"])
            .env(PARENT, p)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        for _ in 0..400 {
            if p.join("ready").exists() {
                break;
            }
            std::thread::sleep(Duration::from_millis(50));
        }
        let before = names(p);
        // While it lives, its folder stays.
        drop(Folder::within(p, "x-").unwrap());
        let while_it_lives = names(p);
        other.kill().unwrap();
        other.wait().unwrap();
        let after_its_end = names(p);
        drop(Folder::within(p, "x-").unwrap());
        assert_eq!(before.len(), 2, "{before:?}");
        assert_eq!((&while_it_lives, &after_its_end), (&before, &before));
        assert_eq!(names(p), ["ready"]);
    }
}
