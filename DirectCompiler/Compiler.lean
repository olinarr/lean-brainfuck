import Brainfuck.Syntax
import Bytecode.Syntax
import Brainfuck.Semantics
import Bytecode.Semantics

open Brainfuck renaming Program → BFProgram
open Bytecode renaming Program → BCProgram

-- conventions: x0 is always 0, x1 is the tape pointer
-- x10, x11, x12, x17 are used by ecall for I/O

-- Directly compiles to Bytecode
def direct_compile (bf : BFProgram) : BCProgram :=
  match bf with 
  | .inc => [.lbu 2 1 0, .addi 2 2 1, .sb 2 1 0]
  | .dec => [.lbu 2 1 0, .addi 2 2 (-1), .sb 2 1 0]
  | .left => [.addi 1 1 (-1)]
  | .right => [.addi 1 1 1]
  | .out => [
      .addi 11 1 0,  -- Buffer address (tape pointer)
      .addi 10 0 1,  -- File descriptor (stdout)
      .addi 12 0 1,  -- Number of bytes (1)
      .addi 17 0 64, -- Linux write syscall
      .ecall
    ]
  | .in => [
      .addi 11 1 0,  -- Buffer address (tape pointer)
      .addi 10 0 0,  -- File descriptor (stdin)
      .addi 12 0 1,  -- Number of bytes (1)
      .addi 17 0 63, -- Linux read syscall
      .ecall
    ] 
  | .seq a b => direct_compile a ++ direct_compile b
  | .loop a =>
    let body := direct_compile a
    -- Both jumps span the body plus two instructions, at two halfwords per instruction.
    let offset := BitVec.ofNat 12 (2 * (body.length + 2))
    [.lbu 2 1 0, .beq 2 0 offset] ++
    body ++
    [.beq 0 0 (-offset)]
  | .nop => []
