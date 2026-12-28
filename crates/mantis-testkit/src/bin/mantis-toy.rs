//! The whole program with the backend `toy` in place of the real ones.

use std::process::ExitCode;
use std::sync::Arc;

use mantis::cli::{Tools, main as mantis, user};

fn main() -> ExitCode {
    // A test cannot make files of another user, so it says that it is another user.
    let user = std::env::var("TOY_USER").map_or_else(|_| user(), |u| u.parse().expect("the number of a user"));
    mantis(Tools { backends: vec![Arc::new(mantis_testkit::Toy)], goals: vec![], user })
}
