//! Runs bytecode in revm, which knows nothing of our terms: it tells whether a counterexample is a real one,
//! looks for others, and is what our own reading of the instructions is tested against.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigUint;
use revm_bytecode::Bytecode;
use revm_context_interface::context::{SStoreResult, SelfDestructResult, StateLoad};
use revm_context_interface::host::LoadError;
use revm_context_interface::journaled_state::AccountInfoLoad;
use revm_interpreter::instructions::instruction_table;
use revm_interpreter::interpreter::{EthInterpreter, ExtBytecode, InputsImpl};
use revm_interpreter::interpreter_types::{Jumps, LoopControl, MemoryTr};
use revm_interpreter::{CallInput, Host, InstructionResult, Interpreter, InterpreterAction, SharedMemory};
use revm_primitives::hardfork::SpecId;
use revm_primitives::{Address, B256, Bytes, Log, U256};

use crate::lang::Fork;
use crate::term::{keccak, to_bytes};

/// Everything a run depends on.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Input {
    /// By the name a specification has for it: caller, callvalue and so on. Zero if not named.
    pub env: BTreeMap<String, BigUint>,
    pub calldata: Vec<u8>,
    pub storage: BTreeMap<BigUint, BigUint>,
    pub transient: BTreeMap<BigUint, BigUint>,
    pub balances: BTreeMap<BigUint, BigUint>,
    pub gas: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ending {
    Success,
    Revert,
    Halt(String),
    /// Nothing is claimed about such runs.
    OutOfGas,
    /// It called or created another contract, which is not run here.
    Outside,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub ending: Ending,
    pub output: Vec<u8>,
    pub storage: BTreeMap<BigUint, BigUint>,
    pub transient: BTreeMap<BigUint, BigUint>,
    /// Topics and data.
    pub logs: Vec<(Vec<BigUint>, Vec<u8>)>,
    /// What was hashed on the way, by hash.
    pub preimages: BTreeMap<BigUint, Vec<u8>>,
    pub slots_read: BTreeSet<BigUint>,
}

pub fn to_u256(v: &BigUint) -> U256 {
    U256::from_be_slice(&to_bytes(v, 32))
}

fn from_u256(v: U256) -> BigUint {
    BigUint::from_bytes_be(&v.to_be_bytes::<32>())
}

fn to_address(v: &BigUint) -> Address {
    Address::from_slice(&to_bytes(v, 20))
}

struct World<'a> {
    input: &'a Input,
    storage: BTreeMap<BigUint, BigUint>,
    transient: BTreeMap<BigUint, BigUint>,
    logs: Vec<(Vec<BigUint>, Vec<u8>)>,
    slots_read: BTreeSet<BigUint>,
}

impl World<'_> {
    fn env(&self, n: &str) -> U256 {
        self.input.env.get(n).map(to_u256).unwrap_or_default()
    }

    fn env_address(&self, n: &str) -> Address {
        self.input.env.get(n).map(to_address).unwrap_or_default()
    }
}

fn put(m: &mut BTreeMap<BigUint, BigUint>, k: BigUint, v: BigUint) {
    if v.bits() == 0 {
        m.remove(&k);
    } else {
        m.insert(k, v);
    }
}

impl Host for World<'_> {
    fn basefee(&self) -> U256 {
        self.env("basefee")
    }
    fn blob_gasprice(&self) -> U256 {
        self.env("blobbasefee")
    }
    fn gas_limit(&self) -> U256 {
        self.env("gaslimit")
    }
    fn difficulty(&self) -> U256 {
        self.env("prevrandao")
    }
    fn prevrandao(&self) -> Option<U256> {
        Some(self.env("prevrandao"))
    }
    fn block_number(&self) -> U256 {
        self.env("blocknumber")
    }
    fn timestamp(&self) -> U256 {
        self.env("timestamp")
    }
    fn beneficiary(&self) -> Address {
        self.env_address("coinbase")
    }
    fn chain_id(&self) -> U256 {
        self.env("chainid")
    }
    fn effective_gas_price(&self) -> U256 {
        self.env("gasprice")
    }
    fn caller(&self) -> Address {
        self.env_address("origin")
    }
    fn blob_hash(&self, _: usize) -> Option<U256> {
        None
    }
    fn max_initcode_size(&self) -> usize {
        49_152
    }
    fn block_hash(&mut self, _: u64) -> Option<B256> {
        Some(B256::ZERO)
    }
    fn selfdestruct(&mut self, _: Address, _: Address, _: bool) -> Result<StateLoad<SelfDestructResult>, LoadError> {
        Err(LoadError::DBError)
    }
    fn log(&mut self, log: Log) {
        let topics = log.topics().iter().map(|t| BigUint::from_bytes_be(t.as_slice())).collect();
        self.logs.push((topics, log.data.data.to_vec()));
    }
    fn sstore_skip_cold_load(
        &mut self,
        _: Address,
        key: U256,
        value: U256,
        _: bool,
    ) -> Result<StateLoad<SStoreResult>, LoadError> {
        let k = from_u256(key);
        let of = |m: &BTreeMap<BigUint, BigUint>| m.get(&k).map(to_u256).unwrap_or_default();
        let r = SStoreResult {
            original_value: of(&self.input.storage),
            present_value: of(&self.storage),
            new_value: value,
        };
        put(&mut self.storage, k, from_u256(value));
        Ok(StateLoad::new(r, false))
    }
    fn sload_skip_cold_load(&mut self, _: Address, key: U256, _: bool) -> Result<StateLoad<U256>, LoadError> {
        let k = from_u256(key);
        let v = self.storage.get(&k).map(to_u256).unwrap_or_default();
        self.slots_read.insert(k);
        Ok(StateLoad::new(v, false))
    }
    fn tstore(&mut self, _: Address, key: U256, value: U256) {
        put(&mut self.transient, from_u256(key), from_u256(value));
    }
    fn tload(&mut self, _: Address, key: U256) -> U256 {
        self.transient.get(&from_u256(key)).map(to_u256).unwrap_or_default()
    }
    fn load_account_info_skip_cold_load(
        &mut self,
        address: Address,
        _: bool,
        _: bool,
    ) -> Result<AccountInfoLoad<'_>, LoadError> {
        let balance = self.input.balances.get(&BigUint::from_bytes_be(address.as_slice())).map(to_u256);
        // No code, and empty accounts have no hash of it either.
        let mut load = AccountInfoLoad { account: Cow::Owned(Default::default()), is_cold: false, is_empty: true };
        load.account.to_mut().balance = balance.unwrap_or_default();
        Ok(load)
    }
}

pub fn spec_id(f: Fork) -> SpecId {
    match f {
        Fork::Shanghai => SpecId::SHANGHAI,
        Fork::Cancun => SpecId::CANCUN,
        Fork::Prague => SpecId::PRAGUE,
        Fork::Osaka => SpecId::OSAKA,
    }
}

/// One run from the first byte to its end.
pub fn run(code: &[u8], input: &Input, fork: Fork) -> Outcome {
    let mut world = World {
        input,
        storage: input.storage.clone(),
        transient: input.transient.clone(),
        logs: vec![],
        slots_read: BTreeSet::new(),
    };
    let address = |n: &str| input.env.get(n).map(to_address).unwrap_or_default();
    let inputs = InputsImpl {
        target_address: address("self"),
        bytecode_address: None,
        caller_address: address("caller"),
        input: CallInput::Bytes(Bytes::from(input.calldata.clone())),
        call_value: input.env.get("callvalue").map(to_u256).unwrap_or_default(),
    };
    let bytecode = ExtBytecode::new(Bytecode::new_legacy(Bytes::from(code.to_vec())));
    let mut vm: Interpreter<EthInterpreter> =
        Interpreter::new(SharedMemory::new(), bytecode, inputs, false, spec_id(fork), input.gas);
    let table = instruction_table::<EthInterpreter, World>();
    let mut preimages = BTreeMap::new();
    while vm.bytecode.is_not_end() {
        let hashing = vm.bytecode.opcode() == 0x20;
        let top = if hashing { (vm.stack.peek(0).ok(), vm.stack.peek(1).ok()) } else { (None, None) };
        vm.step(&table, &mut world);
        if let (Some(off), Some(len)) = top
            && let (Ok(off), Ok(len)) = (usize::try_from(off), usize::try_from(len))
            && let Some(end) = off.checked_add(len)
            && len > 0
            && len <= 4096
            && end <= vm.memory.size()
        {
            let bytes = vm.memory.slice_len(off, len).to_vec();
            preimages.insert(keccak(&bytes), bytes);
        }
    }
    let (ending, output) = match vm.take_next_action() {
        InterpreterAction::Return(r) => {
            let ending = match r.result {
                InstructionResult::Stop | InstructionResult::Return => Ending::Success,
                InstructionResult::Revert => Ending::Revert,
                InstructionResult::OutOfGas
                | InstructionResult::MemoryOOG
                | InstructionResult::MemoryLimitOOG
                | InstructionResult::ReentrancySentryOOG => Ending::OutOfGas,
                InstructionResult::FatalExternalError | InstructionResult::SelfDestruct => Ending::Outside,
                other => Ending::Halt(format!("{other:?}")),
            };
            (ending, r.output.to_vec())
        }
        InterpreterAction::NewFrame(_) => (Ending::Outside, vec![]),
    };
    let ok = ending == Ending::Success;
    Outcome {
        output: if ok || ending == Ending::Revert { output } else { vec![] },
        ending,
        // What fails has changed nothing.
        storage: if ok { world.storage } else { input.storage.clone() },
        transient: if ok { world.transient } else { input.transient.clone() },
        logs: if ok { world.logs } else { vec![] },
        preimages,
        slots_read: world.slots_read,
    }
}
