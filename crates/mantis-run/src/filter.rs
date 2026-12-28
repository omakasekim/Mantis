//! What bubblewrap does not do on its own: a program that was not allowed to start others cannot. The kernel asks a filter
//! about each system call, and this one lets a program make threads, but no processes.

use std::fs::File;
use std::io::{Seek, Write};

/// A step of the filter, as the kernel reads it: what to do, how many steps to leave out if yes and if no, and a number.
type Step = (u16, u8, u8, u32);

const LOAD: u16 = 0x20;
const IS: u16 = 0x15;
const IS_AT_LEAST: u16 = 0x35;
const HAS: u16 = 0x45;
const ANSWER: u16 = 0x06;

/// Where in the description of a call its number is, the kind of the processor, and the lower half of its first argument.
const NUMBER: u32 = 0;
const PROCESSOR: u32 = 4;
const FIRST: u32 = 16;

const LET: u32 = 0x7fff_0000;
const END: u32 = 0x8000_0000;
const NOT_ALLOWED: u32 = 0x0005_0001;
const NO_SUCH_CALL: u32 = 0x0005_0026;

/// Calls with another layout of numbers and addresses, which x86-64 has beside its own.
const X32: u32 = 0x4000_0000;
const CLONE_THREAD: u32 = 0x0001_0000;
/// Its flags are in memory, where a filter cannot look. Without it, libraries make their threads with `clone`.
const CLONE3: u32 = 435;

#[cfg(target_arch = "x86_64")]
mod here {
    pub const PROCESSOR: u32 = 0xc000_003e;
    pub const CLONE: u32 = 56;
    pub const FORK: u32 = 57;
    pub const VFORK: u32 = 58;
}

#[cfg(target_arch = "aarch64")]
mod here {
    pub const PROCESSOR: u32 = 0xc000_00b7;
    pub const CLONE: u32 = 220;
    /// It has neither, only `clone`.
    pub const FORK: u32 = u32::MAX;
    pub const VFORK: u32 = u32::MAX;
}

const STEPS: [Step; 14] = [
    (LOAD, 0, 0, PROCESSOR),
    (IS, 1, 0, here::PROCESSOR),
    (ANSWER, 0, 0, END),
    (LOAD, 0, 0, NUMBER),
    (IS_AT_LEAST, 8, 0, X32),
    (IS, 7, 0, CLONE3),
    (IS, 5, 0, here::FORK),
    (IS, 4, 0, here::VFORK),
    (IS, 0, 2, here::CLONE),
    (LOAD, 0, 0, FIRST),
    (HAS, 0, 1, CLONE_THREAD),
    (ANSWER, 0, 0, LET),
    (ANSWER, 0, 0, NOT_ALLOWED),
    (ANSWER, 0, 0, NO_SUCH_CALL),
];

/// The filter in a file that is only in memory, for `bwrap --seccomp`. What is started while it is open inherits it.
pub fn no_processes() -> std::io::Result<File> {
    let mut f = File::from(rustix::fs::memfd_create("mantis-filter", rustix::fs::MemfdFlags::empty())?);
    for (what, yes, no, number) in STEPS {
        f.write_all(&what.to_ne_bytes())?;
        f.write_all(&[yes, no])?;
        f.write_all(&number.to_ne_bytes())?;
    }
    f.rewind()?;
    Ok(f)
}
