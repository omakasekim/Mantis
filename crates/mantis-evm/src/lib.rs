//! Proves statements about EVM bytecode.
//!
//! A person writes a specification ([`lang`]), an agent writes assembly with invariants ([`asm`]). What is
//! checked is the bytecode: all its runs are followed with terms in place of values ([`exec`]), and what has to
//! hold is put to z3 ([`facts`], [`smt`]). Counterexamples are run in revm ([`run`]) before they are called
//! confirmed. `docs/evm.md` says why this is sound and what is assumed.

mod about;
pub mod asm;
mod backend;
pub mod block;
pub mod eval;
pub mod exec;
pub mod facts;
mod fuzz;
pub mod lang;
pub mod op;
#[cfg(test)]
mod readings;
#[cfg(test)]
mod real_runs;
pub mod rng;
pub mod run;
pub mod smt;
pub mod spec;
pub mod term;
pub mod verify;

pub use backend::Evm;
