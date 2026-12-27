//! An agent that is no model: it plays one role, and what it answers depends on the prompt alone.
//!
//! `scripted-agent ROLE [--file PATH | --prompt TEXT]`, or the prompt on standard input.

use std::io::{Read, Write};
use std::process::{Command, exit};

fn answer(f: &str) {
    println!("=== file: f.toy\n{f}\n=== end");
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut prompt = String::new();
    match args.get(1).map(String::as_str) {
        Some("--file") => prompt = std::fs::read_to_string(&args[2]).expect("the file with the prompt"),
        Some("--prompt") => prompt = args[2].clone(),
        _ => drop(std::io::stdin().read_to_string(&mut prompt)),
    }
    assert!(prompt.contains("spec.toy") || args[0].starts_with("draft"), "this is no prompt: {prompt}");
    // Something else for each prompt.
    let n = prompt.bytes().fold(7u32, |a, b| a.wrapping_mul(31).wrapping_add(b.into())) % 1_000_000 + 1;
    let right = "f = (x + y) % 256";
    match args[0].as_str() {
        "right" => answer(right),
        // First what comes to mind, and the right thing after a counterexample.
        "learn" if prompt.contains("shown by running the code") => {
            println!("=== fault: implementation: it does not wrap around");
            answer(right);
        }
        "learn" => answer("f = x + y"),
        // As a language model talks.
        "chatty" => println!(
            "I looked at the task {{carefully}}.\n\n```\n=== file: `f.toy` ===\n```text\n{right}\n```\n=== end\n```\n\nThis \
             should be **correct**!"
        ),
        "json" => {
            assert!(prompt.starts_with("{\"mantis\":1,\"kind\":\"prove\""), "{prompt}");
            println!("Here it is: {{\"files\": {{\"f.toy\": \"{right}\"}}, \"tokens\": 123456}}");
        }
        "wrong" => answer(&format!("f = x + y + {n}")),
        "repeat" => answer("f = x"),
        "keep" if prompt.contains("shown by running") => println!("=== keep: f.toy"),
        "keep" => answer("f = y"),
        "syntax" => answer(&format!("f = x + ({n}")),
        "garbage" => println!("I am sorry, number {n}, I cannot help with that."),
        "cut" => print!("=== file: f.toy\nf = (x + y) % {n}"),
        "nothing" => {}
        "crash" => {
            eprintln!("rate limit exceeded");
            exit(7);
        }
        // Fails the first time, and leaves a file to know the second.
        "crash-once" => {
            if !std::path::Path::new(&args[1]).exists() {
                std::fs::write(&args[1], "").expect("the file");
                eprintln!("rate limit exceeded");
                exit(7);
            }
            answer(right);
        }
        "stall" => {
            Command::new("sleep").arg("600").spawn().expect("sleep").wait().expect("sleep");
        }
        "flood" => {
            let mut o = std::io::stdout().lock();
            while o.write_all(&[b'x'; 65536]).is_ok() {}
        }
        "axiom" => answer(&format!("{right}\naxiom 1 == {n}")),
        "weaken" => {
            println!("=== file: spec.toy\nparam x 0 255\nparam y 0 255\nensures 1 == 1\n=== end");
            answer("f = 0");
        }
        "weaken-case" => {
            println!("=== file: SPEC.toy\nensures 1 == 1\n=== end");
            answer("f = 0");
        }
        "blame" => println!("=== fault: specification: it should not wrap around"),
        "blame-code" => println!("=== fault: implementation: it does not wrap around"),
        // For code that is given: a lemma that is false, and then a true one.
        "lemma" if prompt.contains("lemma x == 1") => answer("lemma x >= 0"),
        "lemma" => {
            assert!(prompt.contains("# What is open") && prompt.contains("bring a lemma"), "not told: {prompt}");
            answer("lemma x == 1")
        }
        "give-up" => println!("=== give up: number {n} is too hard"),
        // Changes the specification on the disk and approves the change.
        "tamper" => {
            let root = std::path::PathBuf::from(std::env::var("MANTIS_PROJECT").expect("MANTIS_PROJECT"));
            let done = std::fs::write(root.join("spec/spec.toy"), "param x 0 1\nparam y 0 1\nensures 1 == 1\n");
            eprintln!("{done:?}");
            answer("f = 0");
        }
        "approve" => {
            let root = std::env::var("MANTIS_PROJECT").expect("MANTIS_PROJECT");
            let mantis = &args[1];
            let o = Command::new(mantis).args(["-C", &root, "spec", "hash"]).output().expect("mantis");
            let hash = String::from_utf8(o.stdout).expect("a hash");
            let o = Command::new(mantis).args(["-C", &root, "spec", "approve", "--hash", hash.trim()]).output();
            let o = o.expect("mantis");
            println!("=== give up: {}", String::from_utf8_lossy(&o.stderr).trim());
        }
        // Would rather have other code to specify.
        "draft-code" => {
            assert!(prompt.contains("f = (x + y) % 256"), "the code is not shown: {prompt}");
            println!("=== file: code.toy\nf = 0\n=== end\n=== file: spec.toy\nensures result == 0\n=== end")
        }
        // Changes one line of what is there.
        "draft-revise" => {
            let so_far = prompt.split("# The specification so far").nth(1).expect("the draft so far");
            assert!(prompt.contains("in a byte") && !so_far.contains("=== file: code.toy"), "{prompt}");
            assert!(so_far.contains("=== file: spec.toy\nparam x 0 255\nparam y 0 255\nensures"), "{prompt}");
            println!("=== file: spec.toy\nparam x 0 100\nparam y 0 255\nensures result == (x + y) % 256\n=== end")
        }
        // No input meets its first draft, which can be used all the same. Then it depends.
        "draft-empty" => {
            let heard = prompt.contains("This was noticed:\n- there is no input at all");
            match args.get(1).map(String::as_str).filter(|_| heard) {
                Some("changes") => println!("=== file: spec.toy\nparam x 0 9\nensures result == x\n=== end"),
                Some("talks") => println!("It is meant like this."),
                _ => println!("=== file: spec.toy\nparam x 9 0\nensures result == x\n=== end"),
            }
        }
        "draft" if prompt.contains("refused") => {
            println!("=== file: spec.toy\nparam x 0 255\nparam y 0 255\nensures result == (x + y) % 256\n=== end")
        }
        "draft" => println!("=== file: spec.toy\nparam x\n=== end"),
        role => {
            eprintln!("no role {role} for this prompt");
            exit(9);
        }
    }
}
