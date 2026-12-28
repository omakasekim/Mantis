//! Starts a checker with limits and, where the system can, in a sandbox.
//!
//! What an agent writes for Lean or Verus is code that runs while it is checked. So a [`Job`] gets no network,
//! no environment of ours, no other program to start, and writes only where it is told. On macOS that is
//! `sandbox-exec`, on Linux bubblewrap. Where neither works, [`containment`] says why, and the caller has to
//! say so in its result.

use std::collections::BTreeSet;
use std::ffi::OsString;
use std::fs::File;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
mod filter;
mod folder;
pub use folder::Folder;

#[derive(Clone, Debug)]
pub struct Job {
    pub program: PathBuf,
    pub args: Vec<OsString>,
    /// All of the environment: nothing is inherited.
    pub env: Vec<(OsString, OsString)>,
    pub cwd: PathBuf,
    pub stdin: Vec<u8>,
    pub time: Duration,
    pub memory_mb: u64,
    /// For stdout and stderr, each.
    pub output_bytes: usize,
    /// Files and folders it may read, beside the libraries of the system.
    pub read: Vec<PathBuf>,
    /// Folders it may write to.
    pub write: Vec<PathBuf>,
    /// Whether it may start other programs. They have the same limits.
    pub fork: bool,
}

impl Job {
    pub fn new(program: impl Into<PathBuf>, cwd: impl Into<PathBuf>) -> Job {
        Job {
            program: program.into(),
            args: Vec::new(),
            env: Vec::new(),
            cwd: cwd.into(),
            stdin: Vec::new(),
            time: Duration::from_secs(60),
            memory_mb: 4096,
            output_bytes: 16 << 20,
            read: Vec::new(),
            write: Vec::new(),
            fork: false,
        }
    }

    pub fn arg(mut self, a: impl Into<OsString>) -> Job {
        self.args.push(a.into());
        self
    }

    pub fn env(mut self, k: impl Into<OsString>, v: impl Into<OsString>) -> Job {
        self.env.push((k.into(), v.into()));
        self
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ended {
    Exit(i32),
    Signal(i32),
    Time,
    Memory,
    Output,
}

#[derive(Clone, Debug)]
pub struct Done {
    pub ended: Ended,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub millis: u64,
}

impl Done {
    pub fn ok(&self) -> bool {
        self.ended == Ended::Exit(0)
    }

    /// Why it did not run to its own end, in words for a person or an agent.
    pub fn stopped(&self, job: &Job) -> Option<String> {
        match self.ended {
            Ended::Exit(_) => None,
            Ended::Signal(n) => Some(format!("it was ended by signal {n}")),
            Ended::Time => Some(format!("it ran longer than {} s", job.time.as_secs_f32())),
            Ended::Memory => Some(format!("it took more than {} MB of memory", job.memory_mb)),
            Ended::Output => Some(format!("it wrote more than {} bytes", job.output_bytes)),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Containment {
    Seatbelt,
    Bubblewrap,
    /// There is none, and why.
    None(String),
}

const SEATBELT: &str = "/usr/bin/sandbox-exec";

/// What holds a process here. Tried once by running something harmless in it.
pub fn containment() -> &'static Containment {
    static FOUND: OnceLock<Containment> = OnceLock::new();
    FOUND.get_or_init(|| {
        let works = |mut c: Command| {
            c.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null());
            c.status().is_ok_and(|s| s.success())
        };
        if cfg!(target_os = "macos") {
            let mut c = Command::new(SEATBELT);
            c.args(["-p", "(version 1)(allow default)", "/usr/bin/true"]);
            if works(c) {
                return Containment::Seatbelt;
            }
            return Containment::None(
                "sandbox-exec does not work here, perhaps because Mantis runs in a sandbox".into(),
            );
        }
        if cfg!(target_os = "linux") {
            let Some(bwrap) = bubblewrap() else {
                return Containment::None("bubblewrap (bwrap) is not installed".into());
            };
            let mut c = Command::new(bwrap);
            let filter = no_processes(&mut c);
            c.args(["--unshare-all", "--die-with-parent", "--ro-bind", "/", "/", "--", "/bin/true"]);
            if filter.is_ok() && works(c) {
                return Containment::Bubblewrap;
            }
            return Containment::None(
                "bubblewrap is installed, but the system does not let it make namespaces or filter system calls".into(),
            );
        }
        Containment::None("there is no sandbox that Mantis knows on this system".into())
    })
}

/// Where bubblewrap is, if it is installed.
pub fn bubblewrap() -> Option<PathBuf> {
    ["/usr/bin/bwrap", "/usr/local/bin/bwrap", "/bin/bwrap"].into_iter().map(PathBuf::from).find(|p| p.exists())
}

/// Has bubblewrap start a program that can start no others. The file has to live until bubblewrap runs.
#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
fn no_processes(bwrap: &mut Command) -> Result<Option<File>, String> {
    let f = filter::no_processes().map_err(|e| format!("the filter for system calls: {e}"))?;
    bwrap.arg("--seccomp").arg(std::os::fd::AsRawFd::as_raw_fd(&f).to_string());
    Ok(Some(f))
}

/// Linux on other processors has no filter here: a program could start others there, inside of its sandbox.
#[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64"))))]
fn no_processes(_: &mut Command) -> Result<Option<File>, String> {
    Ok(None)
}

/// A path as a string of the profile language. `None` for what could end the string or is not text.
fn quoted(p: &Path) -> Option<String> {
    let s = p.to_str()?;
    (!s.contains(['"', '\\', '\n', '\0'])).then(|| format!("\"{s}\""))
}

fn seatbelt_profile(job: &Job) -> Result<String, String> {
    let q =
        |p: &Path| quoted(p).ok_or_else(|| format!("the path {} cannot be put into a sandbox profile", p.display()));
    let mut s = String::from(
        "(version 1)\n(deny default)\n(allow sysctl-read)\n(allow signal (target self))\n\
         (allow file-read-metadata)\n(allow file-read* (literal \"/\") (literal \"/dev/null\") (literal \"/dev/zero\")\n\
         (literal \"/dev/random\") (literal \"/dev/urandom\") (literal \"/dev/dtracehelper\") (subpath \"/usr/lib\")\n\
         (subpath \"/System/Library\") (subpath \"/System/Volumes/Preboot/Cryptexes\") (subpath \"/usr/share/zoneinfo\")\n\
         (subpath \"/usr/share/icu\"))\n(allow file-write-data (literal \"/dev/null\") (literal \"/dev/dtracehelper\"))\n\
         (allow file-map-executable)\n",
    );
    let program = q(&job.program)?;
    s += &format!("(allow file-read* (literal {}))\n", q(&job.cwd)?);
    s += &format!("(allow file-read* (literal {program}))\n");
    if job.env.iter().any(|(k, _)| k.to_string_lossy().starts_with("DYLD_")) {
        s += "(allow process-exec* file-read* (literal \"/usr/bin/env\"))\n";
    }
    if job.fork {
        s += "(allow process-fork)\n(allow process-exec*)\n(allow file-read* (subpath \"/bin\") (subpath \"/usr/bin\"))\n";
    } else {
        s += &format!("(allow process-exec* (literal {program}))\n");
    }
    for p in &job.read {
        s += &format!("(allow file-read* (subpath {}))\n", q(p)?);
    }
    for p in &job.write {
        s += &format!("(allow file-read* file-write* (subpath {}))\n", q(p)?);
    }
    Ok(s)
}

/// The command, and a file that has to live until it runs.
fn command(job: &Job) -> Result<(Command, Option<File>), String> {
    let mut filter = None;
    let mut c = match containment() {
        Containment::Seatbelt => {
            let mut c = Command::new(SEATBELT);
            c.arg("-p").arg(seatbelt_profile(job)?);
            // Programs of the system lose these variables when they start, `sandbox-exec` too. `env` sets them again.
            let mut lost = job.env.iter().filter(|(k, _)| k.to_string_lossy().starts_with("DYLD_")).peekable();
            if lost.peek().is_some() {
                c.arg("/usr/bin/env");
                for (k, v) in lost {
                    let mut set = k.clone();
                    set.push("=");
                    set.push(v);
                    c.arg(set);
                }
            }
            c.arg(&job.program);
            c
        }
        Containment::Bubblewrap => {
            let mut c = Command::new(bubblewrap().ok_or("bubblewrap is gone")?);
            c.args(["--unshare-all", "--die-with-parent", "--new-session", "--cap-drop", "ALL"]);
            if !job.fork {
                filter = no_processes(&mut c)?;
            }
            // One that starts no others needs the libraries of the system, but not its programs.
            let system: &[&str] =
                if job.fork { &["/usr", "/bin"] } else { &["/usr/lib", "/usr/lib64", "/usr/local/lib"] };
            for p in system.iter().chain(&["/lib", "/lib64", "/etc/ld.so.cache", "/nix/store"]) {
                c.args(["--ro-bind-try", p, p]);
            }
            c.args(["--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp"]);
            for p in job.read.iter().chain([&job.program]) {
                c.arg("--ro-bind").arg(p).arg(p);
            }
            for p in &job.write {
                c.arg("--bind").arg(p).arg(p);
            }
            // Where it is, it can be, also if it may not read what lies there.
            c.arg("--dir").arg(&job.cwd).arg("--chdir").arg(&job.cwd).arg("--").arg(&job.program);
            c
        }
        Containment::None(_) => Command::new(&job.program),
    };
    c.args(&job.args).current_dir(&job.cwd).env_clear();
    for (k, v) in &job.env {
        c.env(k, v);
    }
    Ok((c, filter))
}

/// Ends a job when Mantis is gone. It is this process that keeps the limits, so after `kill -9` or a crash nobody would,
/// and Lean can go on for ever.
///
/// The guard is `xargs`: it waits for the end of its input, which comes when this process ends, however it ends, and
/// then starts `kill` for its own process group. The job runs in that group. Dropped, it ends the group as well.
pub struct Guard(Child);

impl Guard {
    /// Nothing where the system has no `xargs`.
    pub fn start() -> Option<Guard> {
        let mut c = Command::new("/usr/bin/xargs");
        c.args(["/bin/kill", "-KILL", "--"]).env_clear().current_dir("/");
        c.stdin(Stdio::piped()).stdout(Stdio::null()).stderr(Stdio::null());
        #[cfg(unix)]
        std::os::unix::process::CommandExt::process_group(&mut c, 0);
        let mut guard = Guard(c.spawn().ok()?);
        let group = guard.0.id();
        writeln!(guard.0.stdin.as_mut()?, "-{group}").ok()?;
        Some(guard)
    }

    /// The process group in which a job has to be started.
    pub fn group(&self) -> u32 {
        self.0.id()
    }
}

impl Drop for Guard {
    fn drop(&mut self) {
        // The whole group: if the function that started the job is left by a panic, nothing else ends it.
        kill_group(self.0.id(), &mut self.0);
        let _ = self.0.wait();
    }
}

/// Runs a job to its end or to its first limit. All of its process group is gone afterwards. An error means it
/// did not start.
pub fn run(job: &Job) -> Result<Done, String> {
    // Paths in a sandbox profile are compared after links are resolved: /tmp is /private/tmp on macOS.
    let real = |p: &PathBuf| p.canonicalize().map_err(|e| format!("{}: {e}", p.display()));
    let job = Job {
        program: real(&job.program)?,
        cwd: real(&job.cwd)?,
        read: job.read.iter().map(real).collect::<Result<_, _>>()?,
        write: job.write.iter().map(real).collect::<Result<_, _>>()?,
        ..job.clone()
    };
    let (mut c, _filter) = command(&job)?;
    c.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    // It lives until the end of this function, and with it the number of the group belongs to nobody else.
    // Bubblewrap needs none, it has `--die-with-parent`.
    let guard = if *containment() == Containment::Bubblewrap { None } else { Guard::start() };
    #[cfg(unix)]
    {
        let leader = guard.as_ref().and_then(|g| i32::try_from(g.group()).ok()).unwrap_or(0);
        std::os::unix::process::CommandExt::process_group(&mut c, leader);
    }
    let start = Instant::now();
    let mut child = c.spawn().map_err(|e| format!("{} did not start: {e}", job.program.display()))?;
    let group = guard.as_ref().map_or(child.id(), Guard::group);

    let input = job.stdin.clone();
    let mut to = child.stdin.take();
    let writer = std::thread::spawn(move || {
        if let Some(mut to) = to.take() {
            // It may end without reading all of it; that is its own business.
            let _ = to.write_all(&input);
        }
    });
    let full = Arc::new(AtomicBool::new(false));
    let out = child.stdout.take().map(|r| reader(r, job.output_bytes, full.clone()));
    let err = child.stderr.take().map(|r| reader(r, job.output_bytes, full.clone()));

    let mut next_look = start + Duration::from_millis(250);
    let mut nap = Duration::from_millis(2);
    let mut limit = None;
    let status = loop {
        match child.try_wait() {
            Ok(Some(s)) => break Some(s),
            Ok(None) => {}
            Err(_) => break None,
        }
        let now = Instant::now();
        if now - start >= job.time {
            limit = Some(Ended::Time);
        } else if full.load(Ordering::Relaxed) {
            limit = Some(Ended::Output);
        } else if now >= next_look {
            if memory_mb(group, child.id()) > job.memory_mb {
                limit = Some(Ended::Memory);
            }
            next_look = Instant::now() + Duration::from_millis(400);
        }
        if limit.is_some() {
            kill_group(group, &mut child);
            break child.wait().ok();
        }
        std::thread::sleep(nap);
        nap = (nap * 2).min(Duration::from_millis(25));
    };
    // What it may have left running still holds the pipes.
    kill_group(group, &mut child);
    let millis = start.elapsed().as_millis() as u64;
    let _ = writer.join();
    let take = |t: Option<std::thread::JoinHandle<Vec<u8>>>| t.and_then(|t| t.join().ok()).unwrap_or_default();
    let (stdout, stderr) = (take(out), take(err));
    let ended = match (limit, status) {
        (Some(l), _) => l,
        _ if full.load(Ordering::Relaxed) => Ended::Output,
        (None, Some(s)) => match (s.code(), signal(&s)) {
            (Some(c), _) => Ended::Exit(c),
            (None, n) => Ended::Signal(n.unwrap_or(0)),
        },
        (None, None) => Ended::Signal(0),
    };
    Ok(Done { ended, stdout, stderr, millis })
}

fn signal(s: &std::process::ExitStatus) -> Option<i32> {
    #[cfg(unix)]
    return std::os::unix::process::ExitStatusExt::signal(s);
    #[cfg(not(unix))]
    return None;
}

fn reader(mut r: impl Read + Send + 'static, limit: usize, full: Arc<AtomicBool>) -> std::thread::JoinHandle<Vec<u8>> {
    std::thread::spawn(move || {
        let mut all = Vec::new();
        let mut part = [0; 1 << 16];
        while let Ok(n) = r.read(&mut part) {
            if n == 0 {
                break;
            }
            let room = limit - all.len();
            all.extend_from_slice(&part[..n.min(room)]);
            if n > room {
                full.store(true, Ordering::Relaxed);
                break;
            }
        }
        all
    })
}

fn kill_group(group: u32, child: &mut Child) {
    #[cfg(unix)]
    if let Some(group) = i32::try_from(group).ok().and_then(rustix::process::Pid::from_raw) {
        let _ = rustix::process::kill_process_group(group, rustix::process::Signal::KILL);
    }
    let _ = child.kill();
}

/// The memory of a job. Zero where the system does not say.
fn memory_mb(group: u32, job: u32) -> u64 {
    let mut ps = Command::new("/bin/ps");
    ps.args(["-ax", "-o", "pid=,ppid=,pgid=,rss="]).stdin(Stdio::null());
    ps.output().map_or(0, |out| memory_kb(&String::from_utf8_lossy(&out.stdout), group, job) / 1024)
}

/// Adds up the group and everything that was started below the job. Bubblewrap gives its program a session of its own and
/// with it another group, and that is the one that needs the memory.
fn memory_kb(table: &str, group: u32, job: u32) -> u64 {
    let (group, job) = (u64::from(group), u64::from(job));
    let rows: Vec<[u64; 4]> = table
        .lines()
        .filter_map(|l| {
            let mut n = l.split_whitespace().map(|w| w.parse().ok());
            Some([n.next()??, n.next()??, n.next()??, n.next()??])
        })
        .collect();
    let mut ours: BTreeSet<u64> = rows.iter().filter(|r| r[0] == job || r[2] == group).map(|r| r[0]).collect();
    loop {
        let below: Vec<u64> =
            rows.iter().filter(|r| ours.contains(&r[1]) && !ours.contains(&r[0])).map(|r| r[0]).collect();
        if below.is_empty() {
            break;
        }
        ours.extend(below);
    }
    rows.iter().filter(|r| ours.contains(&r[0])).map(|r| r[3]).sum()
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    fn folder(name: &str) -> PathBuf {
        // One for all tests. Nobody drops it, so the next run of the tests removes it.
        static ALL: OnceLock<Folder> = OnceLock::new();
        let d = ALL.get_or_init(|| Folder::new("mantis-run-").unwrap()).path().join(name);
        std::fs::create_dir_all(&d).unwrap();
        d.canonicalize().unwrap()
    }

    fn sh(script: &str, name: &str) -> Job {
        let mut j = Job::new("/bin/sh", folder(name)).arg("-c").arg(script);
        // The shell of macOS is a door to another one, and that needs to be readable.
        j.read =
            ["/bin", "/usr/bin", "/private/var/select"].map(PathBuf::from).into_iter().filter(|p| p.exists()).collect();
        j.fork = true;
        j.time = Duration::from_secs(20);
        j
    }

    #[test]
    fn it_gets_input_and_gives_output() {
        let mut j = sh("cat; echo done >&2; exit 3", "io");
        j.stdin = vec![b'x'; 300_000];
        let d = run(&j).unwrap();
        assert_eq!((d.ended, d.stdout.len()), (Ended::Exit(3), 300_000));
        assert!(d.stderr.ends_with(b"done\n"));
    }

    #[test]
    fn nothing_of_our_environment_reaches_it() {
        let d = run(&sh("/usr/bin/env", "env").env("ONE", "1")).unwrap();
        let text = String::from_utf8_lossy(&d.stdout).into_owned();
        assert!(text.contains("ONE=1") && !text.contains("HOME=") && !text.contains("CARGO"), "{text}");
    }

    /// The system takes them from its own programs, so this one must not be one of them.
    #[test]
    fn library_paths_arrive() {
        let me = std::env::current_exe().unwrap();
        let mut j = Job::new(&me, folder("dyld")).arg("--exact").arg("tests::says_its_library_path").arg("--nocapture");
        j.read = vec![me.parent().unwrap().to_path_buf()];
        j.write = vec![j.cwd.clone()];
        j = j.env("DYLD_FALLBACK_LIBRARY_PATH", "/some/where");
        let d = run(&j).unwrap();
        let text = String::from_utf8_lossy(&d.stdout).into_owned();
        assert!(text.contains("path=Some(\"/some/where\")"), "{text} {}", String::from_utf8_lossy(&d.stderr));
    }

    /// In a thread, which it can have although it may not start another program.
    #[test]
    fn says_its_library_path() {
        let say = || println!("path={:?}", std::env::var_os("DYLD_FALLBACK_LIBRARY_PATH"));
        std::thread::spawn(say).join().unwrap();
    }

    #[test]
    fn time_and_output_end() {
        let mut j = sh("sleep 60 & sleep 60", "time");
        j.time = Duration::from_millis(400);
        let d = run(&j).unwrap();
        assert_eq!(d.ended, Ended::Time);
        assert!(d.millis < 5000);
        let mut j = sh("while :; do echo aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa; done", "out");
        j.output_bytes = 10_000;
        let d = run(&j).unwrap();
        assert_eq!((d.ended, d.stdout.len()), (Ended::Output, 10_000));
    }

    /// Takes 256 MB and keeps them.
    #[test]
    fn memory_ends() {
        let script = "a=xxxxxxxxxxxxxxxx; for i in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24; do a=$a$a; done; \
                      sleep 30; echo ${#a}";
        let mut j = sh(script, "mem");
        j.memory_mb = 200;
        assert_eq!(run(&j).unwrap().ended, Ended::Memory);
    }

    #[test]
    fn memory_is_that_of_the_whole_job() {
        // The guard 20 leads the group, 21 is the job. 23 is below it in a group of its own, as under bubblewrap, and 24
        // below that. 25 has lost its parent and stays in the group. The others have nothing to do with it.
        let table = "    1     0     1  9000\n   20    10    20     1\n   24    23    23  1000\n   21    10    20    10\n\
                     \x20  22    10    22  7000\n   23    21    23   100\n   25     1    20 10000\n   10     1    10  5000\nnoise\n";
        assert_eq!(memory_kb(table, 20, 21), 11111);
        // Without a guard the job leads its group itself.
        assert_eq!(memory_kb("7 1 7 5\n8 7 8 50\n9 1 9 500\n", 7, 7), 55);
        assert_eq!(memory_kb("", 7, 7), 0);
        // A table that was read while it changed can go in a circle.
        assert_eq!(memory_kb("7 8 7 5\n8 7 8 50\n", 7, 7), 55);
    }

    /// Whether a process with exactly this command line is there, before the time is up.
    fn there(command: &str, wanted: bool) -> bool {
        for _ in 0..100 {
            let ps = Command::new("/bin/ps").args(["-ax", "-o", "command="]).output().unwrap();
            if String::from_utf8_lossy(&ps.stdout).lines().any(|l| l.trim() == command) == wanted {
                return wanted;
            }
            std::thread::sleep(Duration::from_millis(100));
        }
        !wanted
    }

    #[test]
    fn what_is_left_behind_is_killed() {
        // The number tells it from that of other tests on this computer.
        let sleep = format!("sleep 47.{}", std::process::id());
        let j = sh(&format!("{sleep} >/dev/null 2>&1 & echo started"), "left");
        assert!(run(&j).unwrap().ok());
        assert!(!there(&sleep, false));
    }

    const SLEEP: &str = "MANTIS_RUN_TEST_SLEEP";

    /// The other process of the next test. On its own it does nothing.
    #[test]
    fn runs_a_job_until_it_is_killed() {
        let Ok(sleep) = std::env::var(SLEEP) else { return };
        let _ = run(&sh(&format!("{sleep}; echo done"), "guarded"));
    }

    #[test]
    fn a_job_ends_when_we_are_killed() {
        let sleep = format!("sleep 57.{}", std::process::id());
        let mut other = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "tests::runs_a_job_until_it_is_killed"])
            .env(SLEEP, &sleep)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        let began = there(&sleep, true);
        other.kill().unwrap();
        other.wait().unwrap();
        assert!(began, "it did not start");
        assert!(!there(&sleep, false), "it is still there");
    }

    #[test]
    fn it_writes_only_where_it_may() {
        if let Containment::None(why) = containment() {
            eprintln!("not tested, no sandbox: {why}");
            return;
        }
        let (inside, outside) = (folder("in"), folder("outside"));
        std::fs::write(outside.join("secret"), "s").unwrap();
        let script = format!(
            "echo a > {}/a; echo b > {}/b; cat {}/secret; exit 0",
            inside.display(),
            outside.display(),
            outside.display()
        );
        let mut j = sh(&script, "in");
        j.write = vec![inside.clone()];
        let d = run(&j).unwrap();
        assert!(inside.join("a").exists(), "{}", String::from_utf8_lossy(&d.stderr));
        assert!(!outside.join("b").exists());
        assert!(d.stdout.is_empty());
    }

    #[test]
    fn it_has_no_network_and_starts_nothing_else() {
        if let Containment::None(why) = containment() {
            eprintln!("not tested, no sandbox: {why}");
            return;
        }
        let server = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let port = server.local_addr().unwrap().port();
        if Path::new("/usr/bin/nc").exists() {
            let j = sh(&format!("/usr/bin/nc -z -w 2 127.0.0.1 {port}"), "net");
            assert!(!run(&j).unwrap().ok());
        }
        let mut j = sh("echo here; /usr/bin/id && echo ran", "exec");
        if cfg!(target_os = "macos") {
            // The other shell, without the door.
            j.program = "/bin/bash".into();
        }
        assert!(run(&j).unwrap().stdout.ends_with(b"ran\n"));
        j.fork = false;
        assert_eq!(run(&j).unwrap().stdout, b"here\n");
    }
}
