//! Mantis: agents write code together with proofs, and a kernel or solver decides.
//!
//! This crate is everything around the backends: the project and its approved specification, the search with
//! agents, the bundle and its recheck, reports, and the MCP server. docs/ARCHITECTURE.md has the overview.

pub mod answer;
pub mod backends;
pub mod bundle;
pub mod cli;
pub mod doctor;
pub mod draft;
pub mod guard;
pub mod init;
pub mod judge;
pub mod log;
pub mod mcp;
pub mod proc;
pub mod project;
pub mod prompt;
pub mod prove;
pub mod report;
pub mod util;
pub mod verify;
