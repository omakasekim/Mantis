//! Files, times and text.

use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

use mantis_core::safe_path;

pub const MAX_FILE: u64 = 4 * 1024 * 1024;
pub const MAX_FILES: usize = 1000;
pub const MAX_TREE: u64 = 64 * 1024 * 1024;

pub type Files = BTreeMap<String, String>;

pub fn now_ms() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_millis() as u64)
}

/// `2026-12-27T19:04:05Z`.
pub fn iso(ms: u64) -> String {
    let s = ms / 1000;
    let (days, rest) = ((s / 86400) as i64, s % 86400);
    // Howard Hinnant's civil_from_days, for days since 1970.
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let (d, m) = (doy - (153 * mp + 2) / 5 + 1, if mp < 10 { mp + 3 } else { mp - 9 });
    let y = yoe + era * 400 + i64::from(m <= 2);
    format!("{y:04}-{m:02}-{d:02}T{:02}:{:02}:{:02}Z", rest / 3600, rest / 60 % 60, rest % 60)
}

/// Either the old content is there afterwards or the new one, also after a loss of power.
pub fn write_atomic(path: &Path, bytes: &[u8]) -> Result<(), String> {
    put(path, bytes, true).map_err(|e| format!("cannot write {}: {e}", path.display()))
}

/// Writes a file of its own: if one with this name is there, or comes there at the same moment, it stays as it is, and the
/// answer is false.
pub fn write_new(path: &Path, bytes: &[u8]) -> Result<bool, String> {
    match put(path, bytes, false) {
        Ok(()) => Ok(true),
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => Ok(false),
        Err(e) => Err(format!("cannot write {}: {e}", path.display())),
    }
}

fn put(path: &Path, bytes: &[u8], replace: bool) -> std::io::Result<()> {
    let folder = path.parent().ok_or_else(|| std::io::Error::other("no folder"))?;
    fs::create_dir_all(folder)?;
    let mut t = tempfile::Builder::new().prefix(".new-").tempfile_in(folder)?;
    t.write_all(bytes)?;
    t.as_file().sync_all()?;
    // tempfile makes files for the owner alone; these are ordinary files of a project.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        t.as_file().set_permissions(fs::Permissions::from_mode(0o644))?;
    }
    if replace { t.persist(path) } else { t.persist_noclobber(path) }.map_err(|e| e.error)?;
    fs::File::open(folder)?.sync_all()
}

/// The text of a file that may come from anybody: a real file, UTF-8, and no longer than `max`.
pub fn read_text(path: &Path, max: u64) -> Result<String, String> {
    let say = |e: &dyn std::fmt::Display| format!("cannot read {}: {e}", path.display());
    let meta = fs::symlink_metadata(path).map_err(|e| say(&e))?;
    if !meta.is_file() {
        return Err(say(&"it is not an ordinary file (links are not followed)"));
    }
    let mut bytes = Vec::new();
    fs::File::open(path).and_then(|f| f.take(max + 1).read_to_end(&mut bytes)).map_err(|e| say(&e))?;
    if bytes.len() as u64 > max {
        return Err(say(&format!("it is longer than {max} bytes")));
    }
    String::from_utf8(bytes).map_err(|_| say(&"it is not text in UTF-8"))
}

/// All files below a folder. Names that begin with a dot are left out if `skip_hidden`, or else refused like
/// any other name that is not plain.
pub fn read_tree(root: &Path, skip_hidden: bool) -> Result<Files, String> {
    let mut out = Files::new();
    let mut total = 0;
    let mut todo = vec![(root.to_path_buf(), String::new(), 0)];
    while let Some((folder, prefix, depth)) = todo.pop() {
        let say = |e: std::io::Error| format!("cannot read {}: {e}", folder.display());
        for entry in fs::read_dir(&folder).map_err(say)? {
            let entry = entry.map_err(say)?;
            let name = entry.file_name();
            let Some(name) = name.to_str() else {
                return Err(format!("{}: a name in it is not UTF-8", folder.display()));
            };
            if skip_hidden && name.starts_with('.') {
                continue;
            }
            let path = format!("{prefix}{name}");
            if !safe_path(&path) {
                return Err(format!(
                    "{}: this name cannot be used; allowed are A-Z a-z 0-9 . _ - and no dot at the beginning",
                    entry.path().display()
                ));
            }
            // Does not follow links.
            if entry.file_type().map_err(say)?.is_dir() {
                if depth == 16 {
                    return Err(format!("{}: too deep", entry.path().display()));
                }
                todo.push((entry.path(), format!("{path}/"), depth + 1));
                continue;
            }
            let text = read_text(&entry.path(), MAX_FILE)?;
            total += text.len() as u64;
            out.insert(path, text);
            if out.len() > MAX_FILES || total > MAX_TREE {
                return Err(format!("{}: more than {MAX_FILES} files or {MAX_TREE} bytes", root.display()));
            }
        }
    }
    Ok(out)
}

pub fn write_tree(root: &Path, files: &Files) -> Result<(), String> {
    fs::create_dir_all(root).map_err(|e| format!("cannot make {}: {e}", root.display()))?;
    for (path, text) in files {
        if !safe_path(path) {
            return Err(format!("{path:?} is no path that Mantis writes to"));
        }
        write_atomic(&root.join(path), text.as_bytes())?;
    }
    Ok(())
}

/// The beginning of a text, cut between characters.
pub fn clip(s: &str, max: usize) -> String {
    if s.len() <= max {
        return s.to_string();
    }
    let mut end = max;
    while !s.is_char_boundary(end) {
        end -= 1;
    }
    format!("{}\n[{} more bytes left out]", &s[..end], s.len() - end)
}

/// Text of an agent or a checker for a terminal: without what could move the cursor, set colours or turn the
/// direction of writing, and so make one thing look like another.
pub fn clean(s: &str) -> String {
    s.chars()
        .map(|c| match c {
            '\n' | '\t' => c,
            '\u{200e}' | '\u{200f}' | '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}' => '\u{fffd}',
            c if c.is_control() => '\u{fffd}',
            c => c,
        })
        .collect()
}

/// `clean`, and all on one line.
pub fn line(s: &str, max: usize) -> String {
    let s: String = clean(s).split_whitespace().collect::<Vec<_>>().join(" ");
    if s.chars().count() <= max { s } else { s.chars().take(max.saturating_sub(1)).collect::<String>() + "…" }
}

/// What is shown for a text that is nothing but hexadecimal digits, and too many of them for anybody to read.
pub fn bytecode(text: &str) -> Option<String> {
    let code = digits_only(text)?;
    Some(format!("{} bytes of bytecode, SHA-256 {}", code.len(), mantis_core::sha256(&code)))
}

pub fn digits_only(text: &str) -> Option<Vec<u8>> {
    let all: Vec<u8> = text.trim().trim_start_matches("0x").bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    if all.len() < 128 || !all.len().is_multiple_of(2) || !all.iter().all(u8::is_ascii_hexdigit) {
        return None;
    }
    all.chunks(2).map(|d| u8::from_str_radix(std::str::from_utf8(d).ok()?, 16).ok()).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn digits() {
        assert_eq!(digits_only(&format!("0x{}\n{}\n", "0a".repeat(40), "FF".repeat(40))).unwrap()[39..41], [10, 255]);
        assert!(digits_only("0a").is_none());
        assert!(digits_only(&"0a ".repeat(100)).is_some());
        assert!(digits_only(&"+a".repeat(100)).is_none());
        assert!(digits_only(&"contract ".repeat(100)).is_none());
    }

    #[test]
    fn times() {
        assert_eq!(iso(0), "1970-01-01T00:00:00Z");
        assert_eq!(iso(951_827_696_000), "2000-02-29T12:34:56Z");
        assert_eq!(iso(1_798_329_600_000), "2026-12-27T00:00:00Z");
    }

    #[test]
    fn a_tree_comes_back_and_links_do_not() {
        let d = tempfile::tempdir().unwrap();
        let files: Files = [("a.txt".into(), "1".into()), ("b/c.txt".into(), "2".into())].into();
        write_tree(d.path(), &files).unwrap();
        fs::write(d.path().join(".DS_Store"), [0xff]).unwrap();
        assert_eq!(read_tree(d.path(), true).unwrap(), files);
        assert!(read_tree(d.path(), false).is_err());
        std::os::unix::fs::symlink("/etc/hosts", d.path().join("link")).unwrap();
        assert!(read_tree(d.path(), true).unwrap_err().contains("links are not followed"));
        assert!(write_tree(d.path(), &[("../x".to_string(), String::new())].into()).is_err());
    }

    #[test]
    fn a_new_file_replaces_none() {
        let d = tempfile::tempdir().unwrap();
        let path = d.path().join("a/b.txt");
        assert_eq!(write_new(&path, b"1"), Ok(true));
        assert_eq!(write_new(&path, b"2"), Ok(false));
        assert_eq!(fs::read(&path).unwrap(), b"1");
        write_atomic(&path, b"3").unwrap();
        assert_eq!(fs::read(&path).unwrap(), b"3");
        assert_eq!(fs::read_dir(d.path().join("a")).unwrap().count(), 1);
    }

    #[test]
    fn terminal_text_is_harmless() {
        assert_eq!(clean("a\x1b[32mPROVED\u{202e}\r"), "a\u{fffd}[32mPROVED\u{fffd}\u{fffd}");
        assert_eq!(line(" a\n b  c", 4), "a b…");
        assert_eq!(clip("äöü", 3), "ä\n[4 more bytes left out]");
    }
}
