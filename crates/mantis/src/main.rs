use std::process::ExitCode;

fn main() -> ExitCode {
    mantis::cli::main(mantis::backends::all())
}
