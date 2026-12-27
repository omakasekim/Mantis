//! The instructions of the machine: numbers, names, and how many values each takes and gives.

use crate::lang::Fork;

pub struct Info {
    pub code: u8,
    pub name: &'static str,
    pub takes: usize,
    pub gives: usize,
    pub since: Fork,
}

const fn i(code: u8, name: &'static str, takes: usize, gives: usize) -> Info {
    Info { code, name, takes, gives, since: Fork::Shanghai }
}

const fn n(code: u8, name: &'static str, takes: usize, gives: usize, since: Fork) -> Info {
    Info { code, name, takes, gives, since }
}

/// All but PUSH1 to PUSH32, DUP, SWAP and LOG, which come in rows.
pub const TABLE: &[Info] = &[
    i(0x00, "STOP", 0, 0),
    i(0x01, "ADD", 2, 1),
    i(0x02, "MUL", 2, 1),
    i(0x03, "SUB", 2, 1),
    i(0x04, "DIV", 2, 1),
    i(0x05, "SDIV", 2, 1),
    i(0x06, "MOD", 2, 1),
    i(0x07, "SMOD", 2, 1),
    i(0x08, "ADDMOD", 3, 1),
    i(0x09, "MULMOD", 3, 1),
    i(0x0a, "EXP", 2, 1),
    i(0x0b, "SIGNEXTEND", 2, 1),
    i(0x10, "LT", 2, 1),
    i(0x11, "GT", 2, 1),
    i(0x12, "SLT", 2, 1),
    i(0x13, "SGT", 2, 1),
    i(0x14, "EQ", 2, 1),
    i(0x15, "ISZERO", 1, 1),
    i(0x16, "AND", 2, 1),
    i(0x17, "OR", 2, 1),
    i(0x18, "XOR", 2, 1),
    i(0x19, "NOT", 1, 1),
    i(0x1a, "BYTE", 2, 1),
    i(0x1b, "SHL", 2, 1),
    i(0x1c, "SHR", 2, 1),
    i(0x1d, "SAR", 2, 1),
    n(0x1e, "CLZ", 1, 1, Fork::Osaka),
    i(0x20, "KECCAK256", 2, 1),
    i(0x30, "ADDRESS", 0, 1),
    i(0x31, "BALANCE", 1, 1),
    i(0x32, "ORIGIN", 0, 1),
    i(0x33, "CALLER", 0, 1),
    i(0x34, "CALLVALUE", 0, 1),
    i(0x35, "CALLDATALOAD", 1, 1),
    i(0x36, "CALLDATASIZE", 0, 1),
    i(0x37, "CALLDATACOPY", 3, 0),
    i(0x38, "CODESIZE", 0, 1),
    i(0x39, "CODECOPY", 3, 0),
    i(0x3a, "GASPRICE", 0, 1),
    i(0x3b, "EXTCODESIZE", 1, 1),
    i(0x3c, "EXTCODECOPY", 4, 0),
    i(0x3d, "RETURNDATASIZE", 0, 1),
    i(0x3e, "RETURNDATACOPY", 3, 0),
    i(0x3f, "EXTCODEHASH", 1, 1),
    i(0x40, "BLOCKHASH", 1, 1),
    i(0x41, "COINBASE", 0, 1),
    i(0x42, "TIMESTAMP", 0, 1),
    i(0x43, "NUMBER", 0, 1),
    i(0x44, "PREVRANDAO", 0, 1),
    i(0x45, "GASLIMIT", 0, 1),
    i(0x46, "CHAINID", 0, 1),
    i(0x47, "SELFBALANCE", 0, 1),
    i(0x48, "BASEFEE", 0, 1),
    n(0x49, "BLOBHASH", 1, 1, Fork::Cancun),
    n(0x4a, "BLOBBASEFEE", 0, 1, Fork::Cancun),
    i(0x50, "POP", 1, 0),
    i(0x51, "MLOAD", 1, 1),
    i(0x52, "MSTORE", 2, 0),
    i(0x53, "MSTORE8", 2, 0),
    i(0x54, "SLOAD", 1, 1),
    i(0x55, "SSTORE", 2, 0),
    i(0x56, "JUMP", 1, 0),
    i(0x57, "JUMPI", 2, 0),
    i(0x58, "PC", 0, 1),
    i(0x59, "MSIZE", 0, 1),
    i(0x5a, "GAS", 0, 1),
    i(0x5b, "JUMPDEST", 0, 0),
    n(0x5c, "TLOAD", 1, 1, Fork::Cancun),
    n(0x5d, "TSTORE", 2, 0, Fork::Cancun),
    n(0x5e, "MCOPY", 3, 0, Fork::Cancun),
    i(0x5f, "PUSH0", 0, 1),
    i(0xf0, "CREATE", 3, 1),
    i(0xf1, "CALL", 7, 1),
    i(0xf2, "CALLCODE", 7, 1),
    i(0xf3, "RETURN", 2, 0),
    i(0xf4, "DELEGATECALL", 6, 1),
    i(0xf5, "CREATE2", 4, 1),
    i(0xfa, "STATICCALL", 6, 1),
    i(0xfd, "REVERT", 2, 0),
    i(0xfe, "INVALID", 0, 0),
    i(0xff, "SELFDESTRUCT", 1, 0),
];

/// Other names in use.
const ALIAS: [(&str, &str); 3] = [("SHA3", "KECCAK256"), ("DIFFICULTY", "PREVRANDAO"), ("KECCAK", "KECCAK256")];

/// The instruction with this number in the fork, if there is one: its name, what it takes and gives.
pub fn info(code: u8, fork: Fork) -> Option<(String, usize, usize)> {
    match code {
        0x60..=0x7f => Some((format!("PUSH{}", code - 0x5f), 0, 1)),
        0x80..=0x8f => {
            let k = usize::from(code - 0x7f);
            Some((format!("DUP{k}"), k, k + 1))
        }
        0x90..=0x9f => {
            let k = usize::from(code - 0x8f);
            Some((format!("SWAP{k}"), k + 1, k + 1))
        }
        0xa0..=0xa4 => {
            let k = usize::from(code - 0xa0);
            Some((format!("LOG{k}"), k + 2, 0))
        }
        _ => TABLE.iter().find(|x| x.code == code && x.since <= fork).map(|x| (x.name.into(), x.takes, x.gives)),
    }
}

/// The number of an instruction by name, whatever the fork.
pub fn by_name(name: &str) -> Option<u8> {
    let n = name.to_ascii_uppercase();
    let n = ALIAS.iter().find(|x| x.0 == n).map_or(n.as_str(), |x| x.1);
    let row = |p: &str, from: u8, lo: u8, hi: u8| {
        let k = n.strip_prefix(p)?;
        if k.starts_with('0') && k != "0" {
            return None;
        }
        k.parse::<u8>().ok().filter(|k| *k >= lo && *k <= hi).map(|k| from + (k - lo))
    };
    TABLE
        .iter()
        .find(|x| x.name == n)
        .map(|x| x.code)
        .or_else(|| row("PUSH", 0x60, 1, 32))
        .or_else(|| row("DUP", 0x80, 1, 16))
        .or_else(|| row("SWAP", 0x90, 1, 16))
        .or_else(|| row("LOG", 0xa0, 0, 4))
}

/// Bytes that follow a PUSH.
pub fn push_len(code: u8) -> usize {
    if (0x60..=0x7f).contains(&code) { usize::from(code - 0x5f) } else { 0 }
}

/// Every place a jump may go to: a JUMPDEST that is not part of a number.
pub fn jump_targets(code: &[u8]) -> Vec<bool> {
    let mut out = vec![false; code.len()];
    let mut pc = 0;
    while pc < code.len() {
        out[pc] = code[pc] == 0x5b;
        pc += 1 + push_len(code[pc]);
    }
    out
}
