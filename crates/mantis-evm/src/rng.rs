//! Numbers for tests that can be repeated: the same seed gives the same runs on every system.

use num_bigint::BigUint;

use crate::term::{mask, pow2};

pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Rng(seed)
    }

    /// SplitMix64.
    pub fn draw(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, n: u64) -> u64 {
        if n == 0 { 0 } else { self.draw() % n }
    }

    pub fn pick<'a, X>(&mut self, v: &'a [X]) -> &'a X {
        &v[self.below(v.len() as u64) as usize]
    }

    pub fn bits(&mut self, n: u32) -> BigUint {
        let mut v = BigUint::default();
        for _ in 0..n.div_ceil(64) {
            v = (v << 64u8) | BigUint::from(self.draw());
        }
        v & mask(n)
    }

    /// A word of the kind programs trip over: small, near a power of two, near the end, or anything.
    pub fn word(&mut self) -> BigUint {
        match self.below(8) {
            0 => BigUint::from(self.below(4)),
            1 => BigUint::from(self.below(300)),
            2 => mask(256) - self.below(4),
            3 => pow2(255) + self.below(3) - 1u8,
            4 => {
                let n = self.below(256) as u32;
                pow2(n) + self.below(2) - self.below(2)
            }
            5 => self.bits(160),
            6 => self.bits(128),
            _ => self.bits(256),
        }
    }
}
