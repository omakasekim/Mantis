use std::process::ExitCode;

fn main() -> ExitCode {
    mantis::cli::main(mantis::cli::Tools { backends: vec![], goals: vec![] })
}
