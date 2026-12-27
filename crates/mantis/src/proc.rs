//! Runs the command of an agent: with a time limit, an output limit, and an end for all it has started.

use std::io::{Read, Write};
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, mpsc};
use std::time::{Duration, Instant};

use rustix::process::{Pid, Signal, WaitId, WaitIdOptions, kill_process, kill_process_group, waitid};

pub struct Job<'a> {
    pub argv: &'a [String],
    pub stdin: Vec<u8>,
    pub folder: &'a Path,
    pub env: Vec<(String, String)>,
    pub time: Duration,
    pub max_out: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum End {
    Code(i32),
    Signal(i32),
    TimeOut,
    Flood,
    Stopped,
}

#[derive(Debug)]
pub struct Ended {
    pub how: End,
    pub out: Vec<u8>,
    /// The last part of it.
    pub err: String,
    pub millis: u64,
}

const ERR_KEPT: usize = 8 * 1024;

/// `stop` ends the job early. `started` learns the number of the process.
pub fn run(job: Job, stop: &AtomicBool, started: impl FnOnce(u32)) -> Result<Ended, String> {
    let begun = Instant::now();
    let mut cmd = Command::new(&job.argv[0]);
    cmd.args(&job.argv[1..]).current_dir(job.folder);
    for (name, _) in std::env::vars_os() {
        if name.to_string_lossy().starts_with("MANTIS_") {
            cmd.env_remove(name);
        }
    }
    cmd.envs(job.env);
    cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    // Nobody waits for an answer when Mantis is gone, and it would still be paid for.
    let guard = mantis_run::Guard::start();
    let group = guard.as_ref().and_then(|g| i32::try_from(g.group()).ok());
    std::os::unix::process::CommandExt::process_group(&mut cmd, group.unwrap_or(0));
    let mut child = cmd.spawn().map_err(|e| match e.kind() {
        std::io::ErrorKind::NotFound => format!("the program {:?} is not there", job.argv[0]),
        std::io::ErrorKind::ArgumentListTooLong => "the command line is too long for this system: give the prompt on \
             standard input (leave {prompt} out) or as a file ({file})"
            .to_string(),
        _ => format!("cannot start {:?}: {e}", job.argv[0]),
    })?;
    started(child.id());

    let mut stdin = child.stdin.take().expect("piped");
    // A program that does not read, or is gone, must not hold us up.
    std::thread::spawn(move || {
        let _ = stdin.write_all(&job.stdin);
    });
    let flood = Arc::new(AtomicBool::new(false));
    let out = reader(child.stdout.take().expect("piped"), job.max_out, false, flood.clone());
    let err = reader(child.stderr.take().expect("piped"), ERR_KEPT, true, flood.clone());

    let how = loop {
        if exited(&child) {
            break None;
        }
        if flood.load(Ordering::Relaxed) {
            break Some(End::Flood);
        }
        if stop.load(Ordering::Relaxed) {
            break Some(End::Stopped);
        }
        if begun.elapsed() > job.time {
            break Some(End::TimeOut);
        }
        std::thread::sleep(Duration::from_millis(15));
    };
    let millis = begun.elapsed().as_millis() as u64;
    // Not yet waited for, so its number cannot belong to another process.
    if how.is_some() {
        kill_tree(child.id());
    }
    if let Some(g) = group.and_then(Pid::from_raw).or_else(|| pid(child.id())) {
        let _ = kill_process_group(g, Signal::KILL);
    }
    let status = child.wait().map_err(|e| format!("cannot wait for {:?}: {e}", job.argv[0]))?;
    // Somebody who left the group may still hold the pipe.
    let out = out.recv_timeout(Duration::from_secs(2)).unwrap_or_default();
    let err = err.recv_timeout(Duration::from_secs(1)).unwrap_or_default();
    let how = match how {
        Some(h) => h,
        // It may have written too much in its last moment.
        None if flood.load(Ordering::Relaxed) => End::Flood,
        None => {
            use std::os::unix::process::ExitStatusExt;
            status.code().map(End::Code).or(status.signal().map(End::Signal)).unwrap_or(End::Code(-1))
        }
    };
    Ok(Ended { how, out, err: String::from_utf8_lossy(&err).into_owned(), millis })
}

/// Reads up to `max` bytes. After that it says so in `flood`, or if `tail` it forgets the beginning.
fn reader(
    mut from: impl Read + Send + 'static,
    max: usize,
    tail: bool,
    flood: Arc<AtomicBool>,
) -> mpsc::Receiver<Vec<u8>> {
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let mut kept = Vec::new();
        let mut buf = [0; 16 * 1024];
        while let Ok(n) = from.read(&mut buf) {
            if n == 0 {
                break;
            }
            kept.extend_from_slice(&buf[..n]);
            if kept.len() > max {
                if !tail {
                    kept.truncate(max);
                    flood.store(true, Ordering::Relaxed);
                    break;
                }
                kept.drain(..kept.len() - max);
            }
        }
        let _ = tx.send(kept);
    });
    rx
}

fn exited(child: &Child) -> bool {
    let Some(p) = pid(child.id()) else { return true };
    let look = WaitIdOptions::EXITED | WaitIdOptions::NOHANG | WaitIdOptions::NOWAIT;
    match waitid(WaitId::Pid(p), look) {
        Ok(None) => false,
        Ok(Some(_)) => true,
        Err(rustix::io::Errno::INTR) => false,
        Err(_) => true,
    }
}

fn pid(n: u32) -> Option<Pid> {
    i32::try_from(n).ok().and_then(Pid::from_raw)
}

/// Every process with its parent and its start, as `ps` tells it on macOS and Linux.
fn table() -> Vec<(u32, u32, String)> {
    let Ok(o) =
        Command::new("/bin/ps").args(["-axo", "pid=,ppid=,lstart="]).env("LC_ALL", "C").stdin(Stdio::null()).output()
    else {
        return Vec::new();
    };
    String::from_utf8_lossy(&o.stdout)
        .lines()
        .filter_map(|l| {
            let mut w = l.split_whitespace();
            Some((w.next()?.parse().ok()?, w.next()?.parse().ok()?, w.collect::<Vec<_>>().join(" ")))
        })
        .collect()
}

/// Kills what `root` has started, and that in turn, but not `root` itself.
fn kill_below(root: u32) {
    let all = table();
    let mut found = vec![root];
    let mut i = 0;
    while i < found.len() && i <= all.len() {
        let at = found[i];
        found.extend(all.iter().filter(|p| p.1 == at && p.0 != p.1).map(|p| p.0));
        i += 1;
    }
    for p in found.into_iter().skip(1).filter_map(pid) {
        let _ = kill_process(p, Signal::KILL);
    }
}

fn kill_tree(root: u32) {
    kill_below(root);
    if let Some(p) = pid(root) {
        let _ = kill_process(p, Signal::KILL);
    }
}

/// Before Mantis ends while a checker is at work: the solver would run on without anybody who waits for it.
pub fn kill_own_children() {
    kill_below(std::process::id());
}

/// When a process began, which together with its number names it for good.
pub fn start_of(p: u32) -> Option<String> {
    table().into_iter().find(|x| x.0 == p).map(|x| x.2)
}

/// Ends an agent that a killed Mantis has left behind. Only if it is that very process.
pub fn kill_left_over(p: u32, start: &str) -> bool {
    if start.is_empty() || start_of(p).as_deref() != Some(start) {
        return false;
    }
    kill_below(p);
    if let Some(p) = pid(p) {
        let _ = kill_process_group(p, Signal::KILL);
        let _ = kill_process(p, Signal::KILL);
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sh(script: &str, time_ms: u64, max_out: usize) -> Ended {
        let argv = ["/bin/sh", "-c", script].map(String::from);
        let job = Job {
            argv: &argv,
            stdin: b"hello".to_vec(),
            folder: Path::new("/"),
            env: vec![("MANTIS_X".into(), "y".into())],
            time: Duration::from_millis(time_ms),
            max_out,
        };
        run(job, &AtomicBool::new(false), |_| {}).unwrap()
    }

    #[test]
    fn gives_input_and_takes_output() {
        let e = sh("cat; echo \" $MANTIS_X\"; echo no >&2; exit 3", 10_000, 100);
        assert_eq!((e.how, e.out.as_slice(), e.err.as_str()), (End::Code(3), b"hello y\n".as_slice(), "no\n"));
    }

    #[test]
    fn a_flood_ends() {
        let e = sh("yes", 20_000, 5000);
        assert_eq!((e.how, e.out.len()), (End::Flood, 5000));
        assert!(e.millis < 10_000);
    }

    fn gone(p: u32) -> bool {
        // Killed, it stays in the table until its new parent has looked.
        (0..50).any(|_| {
            std::thread::sleep(Duration::from_millis(100));
            start_of(p).is_none()
        })
    }

    #[test]
    fn a_stall_ends_with_its_children() {
        let e = sh("sleep 987 & echo $!; sleep 987", 400, 100);
        assert_eq!(e.how, End::TimeOut);
        assert!(gone(String::from_utf8(e.out).unwrap().trim().parse().unwrap()));
    }

    #[test]
    fn what_is_left_in_the_background_ends_too() {
        let e = sh("sleep 986 & echo $!", 20_000, 100);
        assert_eq!(e.how, End::Code(0));
        assert!(e.millis < 10_000);
        assert!(gone(String::from_utf8(e.out).unwrap().trim().parse().unwrap()));
    }

    #[test]
    fn only_the_same_process_is_a_left_over() {
        let mut c = Command::new("sleep").arg("985").spawn().unwrap();
        let start = start_of(c.id()).unwrap();
        assert!(!kill_left_over(c.id(), "Mon Jan 1 00:00:00 2001"));
        assert!(!kill_left_over(c.id(), ""));
        assert!(c.try_wait().unwrap().is_none());
        assert!(kill_left_over(c.id(), &start));
        c.wait().unwrap();
    }
}
