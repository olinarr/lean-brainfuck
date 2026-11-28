import Brainfuck.Syntax
import Bytecode.Syntax

open Brainfuck renaming Program → BFProgram
open Bytecode renaming Program → BCProgram

-- conventions: x0 is always 0, x1 is the tape pointer, x2 is where I do maths

def compile (bf : BFProgram) : BCProgram :=
  match bf with 
  | .seq a b => (compile a) ++ (compile b)
  | .inc => [.lbu 2 1 0] -- TODO: addi x2, x2, 1; sb x2, 0(x1) 
  | _ => sorry
