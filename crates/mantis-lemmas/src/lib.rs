//! What earlier proofs have taught: lemmas that a checker has accepted, and idioms a person wrote down.
//!
//! The store is advice for the next attempt and nothing more. Whatever an agent takes from it becomes part of
//! its candidate and is checked there again, so a wrong or forged entry can waste an attempt but never prove
//! anything.

mod extract;

use std::path::Path;
use std::time::Duration;

use rusqlite::{Connection, OptionalExtension, Row, params};
use serde::{Deserialize, Serialize};

pub use extract::lemmas_in;

/// Longer texts are refused: a prompt has to hold several of them.
pub const MAX_TEXT: usize = 64 * 1024;
const MAX_NAME: usize = 200;
/// Written to `user_version`; a store of a newer Mantis is left alone.
const VERSION: i64 = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    /// It was part of a candidate that a checker accepted.
    Proven,
    /// Advice of a person, checked by nobody.
    Idiom,
}

impl Kind {
    pub fn word(self) -> &'static str {
        match self {
            Kind::Proven => "proven",
            Kind::Idiom => "idiom",
        }
    }
}

/// What goes into the store.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Entry {
    pub backend: String,
    pub name: String,
    pub kind: Kind,
    /// What it says, or for an idiom what it is good for.
    pub statement: String,
    /// The text to copy, statement included.
    pub text: String,
    /// Where it comes from: the hash of the specification and of the candidate, or a file.
    #[serde(default)]
    pub origin: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Lemma {
    pub id: i64,
    #[serde(flatten)]
    pub entry: Entry,
}

#[derive(Debug)]
pub enum Error {
    Store(rusqlite::Error),
    Refused(String),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Error::Store(e) => write!(f, "the lemma store: {e}"),
            Error::Refused(s) => f.write_str(s),
        }
    }
}

impl std::error::Error for Error {}

impl From<rusqlite::Error> for Error {
    fn from(e: rusqlite::Error) -> Self {
        Error::Store(e)
    }
}

pub struct Store {
    db: Connection,
}

const SCHEMA: &str = "
CREATE TABLE lemma (
    id INTEGER PRIMARY KEY,
    backend TEXT NOT NULL,
    name TEXT NOT NULL,
    kind TEXT NOT NULL CHECK (kind IN ('proven', 'idiom')),
    statement TEXT NOT NULL,
    text TEXT NOT NULL,
    origin TEXT NOT NULL,
    words TEXT NOT NULL,
    hash TEXT NOT NULL UNIQUE
);
CREATE VIRTUAL TABLE lemma_text USING fts5(
    name, statement, text, words, content = 'lemma', content_rowid = 'id', tokenize = 'porter unicode61'
);
CREATE TRIGGER lemma_new AFTER INSERT ON lemma BEGIN
    INSERT INTO lemma_text(rowid, name, statement, text, words)
    VALUES (new.id, new.name, new.statement, new.text, new.words);
END;
CREATE TRIGGER lemma_gone AFTER DELETE ON lemma BEGIN
    INSERT INTO lemma_text(lemma_text, rowid, name, statement, text, words)
    VALUES ('delete', old.id, old.name, old.statement, old.text, old.words);
END;
";

const COLUMNS: &str = "lemma.id, lemma.backend, lemma.name, lemma.kind, lemma.statement, lemma.text, lemma.origin";

impl Store {
    /// Opens the store and makes it if there is none. Several programs may have it open at once.
    pub fn open(path: &Path) -> Result<Store, Error> {
        if let Some(folder) = path.parent() {
            std::fs::create_dir_all(folder)
                .map_err(|e| Error::Refused(format!("the lemma store: cannot make {}: {e}", folder.display())))?;
        }
        Self::set_up(Connection::open(path)?)
    }

    pub fn in_memory() -> Result<Store, Error> {
        Self::set_up(Connection::open_in_memory()?)
    }

    fn set_up(mut db: Connection) -> Result<Store, Error> {
        db.busy_timeout(Duration::from_secs(10))?;
        // A store may be a file from somebody else: its schema must not run what we did not write.
        db.pragma_update(None, "trusted_schema", false)?;
        // Immediate, so that of two programs that find an empty store only one makes the tables.
        let tx = db.transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)?;
        match tx.pragma_query_value(None, "user_version", |r| r.get::<_, i64>(0))? {
            0 => {
                // A project can name the file. What another program has made stays as it is.
                let tables: i64 = tx.query_row("SELECT count(*) FROM sqlite_schema", [], |r| r.get(0))?;
                if tables != 0 {
                    return Err(Error::Refused("the lemma store: this is a database of another program".into()));
                }
                tx.execute_batch(SCHEMA)?;
                tx.pragma_update(None, "user_version", VERSION)?;
            }
            VERSION => {}
            v => {
                return Err(Error::Refused(format!(
                    "the lemma store has format {v}, and this Mantis knows {VERSION}: use a newer Mantis, or another \
                     store"
                )));
            }
        }
        tx.commit()?;
        Ok(Store { db })
    }

    /// Adds an entry. `None` if the same text is there already for this backend.
    pub fn add(&mut self, e: &Entry) -> Result<Option<i64>, Error> {
        for (what, text, max) in [
            ("backend", &e.backend, MAX_NAME),
            ("name", &e.name, MAX_NAME),
            ("statement", &e.statement, MAX_TEXT),
            ("text", &e.text, MAX_TEXT),
        ] {
            if text.trim().is_empty() {
                return Err(Error::Refused(format!("a lemma needs a {what}")));
            }
            if text.len() > max {
                return Err(Error::Refused(format!("the {what} of a lemma may have {max} bytes, not {}", text.len())));
            }
        }
        let hash = mantis_core::sha256(format!("{}\0{}\0{}", e.backend, e.kind.word(), e.text.trim()).as_bytes());
        let words = split_names(&format!("{} {} {}", e.name, e.statement, e.text));
        let id = self
            .db
            .query_row(
                "INSERT INTO lemma (backend, name, kind, statement, text, origin, words, hash)
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8) ON CONFLICT (hash) DO NOTHING RETURNING id",
                params![e.backend, e.name, e.kind.word(), e.statement, e.text, e.origin, words, hash],
                |r| r.get(0),
            )
            .optional()?;
        Ok(id)
    }

    /// The best matches for any text: words of a goal, a name, an error. Every character is allowed.
    pub fn search(&self, query: &str, backend: Option<&str>, limit: usize) -> Result<Vec<Lemma>, Error> {
        let q = fts_query(query);
        if q.is_empty() {
            return Ok(Vec::new());
        }
        let sql = format!(
            "SELECT {COLUMNS} FROM lemma_text JOIN lemma ON lemma.id = lemma_text.rowid
             WHERE lemma_text MATCH ?1 AND (?2 IS NULL OR lemma.backend = ?2)
             ORDER BY bm25(lemma_text, 8.0, 4.0, 1.0, 2.0), lemma.id LIMIT ?3"
        );
        let mut s = self.db.prepare(&sql)?;
        let rows = s.query_map(params![q, backend, limit.min(1000) as i64], lemma)?;
        Ok(rows.collect::<Result<_, _>>()?)
    }

    pub fn list(&self, backend: Option<&str>, limit: usize) -> Result<Vec<Lemma>, Error> {
        let sql = format!("SELECT {COLUMNS} FROM lemma WHERE ?1 IS NULL OR backend = ?1 ORDER BY id LIMIT ?2");
        let mut s = self.db.prepare(&sql)?;
        let rows = s.query_map(params![backend, i64::try_from(limit).unwrap_or(i64::MAX)], lemma)?;
        Ok(rows.collect::<Result<_, _>>()?)
    }

    pub fn get(&self, id: i64) -> Result<Option<Lemma>, Error> {
        let sql = format!("SELECT {COLUMNS} FROM lemma WHERE id = ?1");
        Ok(self.db.query_row(&sql, [id], lemma).optional()?)
    }

    pub fn remove(&mut self, id: i64) -> Result<bool, Error> {
        Ok(self.db.execute("DELETE FROM lemma WHERE id = ?1", [id])? > 0)
    }

    pub fn len(&self) -> Result<usize, Error> {
        Ok(self.db.query_row("SELECT count(*) FROM lemma", [], |r| r.get::<_, i64>(0))? as usize)
    }

    pub fn is_empty(&self) -> Result<bool, Error> {
        Ok(self.len()? == 0)
    }
}

fn lemma(r: &Row) -> rusqlite::Result<Lemma> {
    let kind: String = r.get(3)?;
    Ok(Lemma {
        id: r.get(0)?,
        entry: Entry {
            backend: r.get(1)?,
            name: r.get(2)?,
            // Anything but this exact word counts as unchecked.
            kind: if kind == "proven" { Kind::Proven } else { Kind::Idiom },
            statement: r.get(4)?,
            text: r.get(5)?,
            origin: r.get(6)?,
        },
    })
}

/// The parts of names in snake and camel case, which the tokenizer of SQLite leaves in one piece.
fn split_names(text: &str) -> String {
    let mut out = String::new();
    for name in text.split(|c: char| !c.is_alphanumeric() && c != '_') {
        let mut part = String::new();
        let mut parts = Vec::new();
        let mut before = ' ';
        for c in name.chars() {
            if c == '_' || (c.is_uppercase() && before.is_lowercase()) {
                parts.push(std::mem::take(&mut part));
            }
            if c != '_' {
                part.push(c);
            }
            before = c;
        }
        parts.push(part);
        parts.retain(|p| p.len() > 1);
        if parts.len() > 1 {
            for p in parts {
                out.push_str(&p);
                out.push(' ');
            }
        }
    }
    out
}

/// Every word in quotes, so that nothing in it is an operator of FTS5. Few words: a query of a whole file
/// would match everything and take long.
fn fts_query(text: &str) -> String {
    let mut end = text.len().min(8192);
    while !text.is_char_boundary(end) {
        end -= 1;
    }
    let text = &text[..end];
    let whole = text.split(|c: char| !c.is_alphanumeric() && c != '_');
    let split = split_names(text);
    let mut words: Vec<String> = Vec::new();
    for w in whole.chain(split.split(' ')) {
        let w: String = w.trim_matches('_').chars().take(64).collect::<String>().to_lowercase();
        if w.chars().count() > 1 && !words.contains(&w) {
            words.push(w);
        }
        if words.len() == 48 {
            break;
        }
    }
    words.iter().map(|w| format!("\"{w}\"")).collect::<Vec<_>>().join(" OR ")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry(name: &str, statement: &str, text: &str) -> Entry {
        Entry {
            backend: "lean".into(),
            name: name.into(),
            kind: Kind::Proven,
            statement: statement.into(),
            text: text.into(),
            origin: String::new(),
        }
    }

    #[test]
    fn finds_by_name_part_statement_and_stem() {
        let mut s = Store::in_memory().unwrap();
        let a = s.add(&entry("addMod_comm", "addMod a b = addMod b a", "theorem addMod_comm := by omega")).unwrap();
        let b = s.add(&entry("shift_bound", "x >>> 1 is bounded by x", "theorem shift_bound := by simp")).unwrap();
        let ids = |q: &str| s.search(q, None, 10).unwrap().iter().map(|l| Some(l.id)).collect::<Vec<_>>();
        assert_eq!(ids("comm"), [a]);
        assert_eq!(ids("addMod"), [a]);
        assert_eq!(ids("bounds of shifts"), [b]);
        assert_eq!(ids("nothing here fits").len(), 0);
        assert_eq!(s.search("comm", Some("verus"), 10).unwrap().len(), 0);
    }

    #[test]
    fn a_query_is_never_syntax() {
        let mut s = Store::in_memory().unwrap();
        s.add(&entry("x_y", "NEAR things", "body")).unwrap();
        for q in [
            "\"",
            "a\" OR name:",
            "NEAR(",
            "*",
            "-",
            "^x",
            "{a b}:c",
            "AND OR NOT",
            "",
            "\0",
            "x\0y",
            "'; DROP TABLE lemma",
        ] {
            s.search(q, None, 5).unwrap_or_else(|e| panic!("{q:?}: {e}"));
        }
        assert_eq!(s.search("NEAR", None, 5).unwrap().len(), 1);
        assert_eq!(s.search(&"wörd ".repeat(200_000), None, 5).unwrap().len(), 0);
    }

    #[test]
    fn the_same_text_is_kept_once_and_can_go() {
        let mut s = Store::in_memory().unwrap();
        let id = s.add(&entry("a", "s", "text")).unwrap().unwrap();
        assert_eq!(s.add(&entry("b", "other", " text\n")).unwrap(), None);
        // An idiom does not become proven because the text is known.
        assert!(s.add(&Entry { kind: Kind::Idiom, ..entry("a", "s", "text") }).unwrap().is_some());
        assert!(s.remove(id).unwrap());
        assert!(!s.remove(id).unwrap());
        assert_eq!(s.search("text", None, 5).unwrap().len(), 1);
        assert_eq!(s.len().unwrap(), 1);
    }

    #[test]
    fn refuses_what_is_empty_or_huge() {
        let mut s = Store::in_memory().unwrap();
        assert!(s.add(&entry(" ", "s", "t")).is_err());
        assert!(s.add(&entry("n", "s", &"x".repeat(MAX_TEXT + 1))).is_err());
        assert!(s.is_empty().unwrap());
    }

    #[test]
    fn stays_on_disk_and_several_may_write() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("deep/lemmas.db");
        std::thread::scope(|t| {
            for n in 0..4 {
                let path = &path;
                t.spawn(move || {
                    let mut s = Store::open(path).unwrap();
                    for i in 0..10 {
                        s.add(&entry(&format!("l{n}_{i}"), "s", &format!("text {n} {i}"))).unwrap().unwrap();
                    }
                });
            }
        });
        assert_eq!(Store::open(&path).unwrap().len().unwrap(), 40);
    }

    #[test]
    fn a_newer_or_broken_store_is_an_error() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("l.db");
        Store::open(&path).unwrap().db.pragma_update(None, "user_version", 99).unwrap();
        assert!(Store::open(&path).err().unwrap().to_string().contains("newer Mantis"));
        std::fs::write(&path, "this is no database, but it is long enough to look at. ".repeat(20)).unwrap();
        assert!(Store::open(&path).is_err());
    }

    #[test]
    fn a_database_of_another_program_stays_as_it_is() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("theirs.db");
        Connection::open(&path).unwrap().execute_batch("CREATE TABLE note (text TEXT)").unwrap();
        let before = std::fs::read(&path).unwrap();
        assert!(Store::open(&path).err().unwrap().to_string().contains("another program"));
        assert_eq!(std::fs::read(&path).unwrap(), before);
    }

    #[test]
    fn names_are_split() {
        assert_eq!(split_names("addMod_comm x plain"), "add Mod comm ");
    }
}
