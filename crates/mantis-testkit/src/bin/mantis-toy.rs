//! The whole program with the backend `toy` in place of the real ones.

use std::process::ExitCode;

fn main() -> ExitCode {
    mantis::cli::main(mantis::cli::Tools { backends: vec![std::sync::Arc::new(mantis_testkit::Toy)], goals: vec![] })
}
