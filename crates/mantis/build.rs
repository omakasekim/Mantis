//! Puts the examples into the program, so that `mantis init` works wherever it is installed.

use std::fmt::Write;
use std::path::{Path, PathBuf};

fn below(folder: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(folder) else { return };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for p in paths {
        if p.file_name().is_some_and(|n| n.to_string_lossy().starts_with('.')) {
            continue;
        }
        if p.is_dir() {
            below(&p, out);
        } else {
            out.push(p);
        }
    }
}

fn main() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    println!("cargo::rerun-if-changed={}", root.display());
    println!("cargo::rerun-if-changed=build.rs");
    let mut files = Vec::new();
    below(&root, &mut files);
    let mut text = String::from("pub static FILES: &[(&str, &str)] = &[\n");
    for f in files {
        println!("cargo::rerun-if-changed={}", f.display());
        let name = f.strip_prefix(&root).expect("below the root").to_str().expect("UTF-8").to_string();
        // Only text can be part of a task.
        if let Ok(t) = std::fs::read_to_string(&f) {
            writeln!(text, "    ({name:?}, {t:?}),").expect("a string");
        }
    }
    text.push_str("];\n");
    let out = PathBuf::from(std::env::var_os("OUT_DIR").expect("cargo sets it")).join("examples.rs");
    std::fs::write(out, text).expect("the build folder can be written");
}
