import Brainfuck.Syntax
import Bytecode.Syntax
import Bytecode.Semantics

open Brainfuck renaming Program → BFProgram
open Bytecode renaming Program → BCProgram

-- conventions: x0 is always 0, x1 is the tape pointer, x2 is where I do maths

def compile (bf : BFProgram) : BCProgram :=
  match bf with 
  | .inc => [.lbu 2 1 0, .addi 2 2 1, .sb 2 1 0]
  | .dec => [.lbu 2 1 0, .addi 2 2 (-1), .sb 2 1 0]
  | .left => [.addi 1 1 (-1)]
  | .right => [.addi 1 1 1]
  | .out => [.out 1] -- recall: this is a simplified output statement, not real RISC-V
  | .in => [] -- to implement
  | .seq a b => compile a ++ compile b
  | .loop a =>
    let body := compile a
    -- Both jumps span the body plus two instructions, at two halfwords per instruction.
    let offset := BitVec.ofNat 12 (2 * (body.length + 2))
    [.lbu 2 1 0, .beq 2 0 offset] ++
    body ++
    [.beq 0 0 (-offset)]
  | .nop => []


#eval (Brainfuck.parse "+>++[+].").map compile
