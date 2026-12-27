// SPDX-License-Identifier: MIT
pragma solidity ^0.9.0;

// `solc --optimize --no-cbor-metadata --bin-runtime Coin.sol`, version 0.9.0, makes candidate/code.hex of this. The comments
// say what is different in the wrong versions.
contract Coin {
    address public owner;
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    constructor() {
        owner = msg.sender;
    }

    function transfer(address to, uint256 value) external returns (bool) {
        _move(msg.sender, to, value);
        return true;
    }

    function approve(address spender, uint256 value) external returns (bool) {
        allowance[msg.sender][spender] = value;
        emit Approval(msg.sender, spender, value);
        return true;
    }

    function transferFrom(address from, address to, uint256 value) external returns (bool) {
        uint256 allowed = allowance[from][msg.sender];
        if (allowed != type(uint256).max) {
            require(allowed >= value, "allowance");
            // wrong-allowance-kept: this line is missing.
            unchecked { allowance[from][msg.sender] = allowed - value; }
        }
        _move(from, to, value);
        return true;
    }

    function mint(address to, uint256 value) external {
        require(msg.sender == owner, "owner");
        require(to != address(0), "to");
        totalSupply += value;
        unchecked { balanceOf[to] += value; }
        emit Transfer(address(0), to, value);
    }

    function burn(uint256 value) external {
        uint256 balance = balanceOf[msg.sender];
        require(balance >= value, "balance");
        unchecked { balanceOf[msg.sender] = balance - value; }
        unchecked { totalSupply -= value; }
        emit Transfer(msg.sender, address(0), value);
    }

    // wrong-backdoor: there is one more function, with which the owner takes what somebody else has.

    function _move(address from, address to, uint256 value) private {
        require(to != address(0), "to");
        uint256 balance = balanceOf[from];
        require(balance >= value, "balance");
        // wrong-self-transfer: these two lines are the other way round.
        unchecked { balanceOf[from] = balance - value; }
        unchecked { balanceOf[to] += value; }
        emit Transfer(from, to, value);
    }
}
