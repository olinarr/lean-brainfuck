import Brainfuck.Syntax
import Bytecode.Syntax
import Brainfuck.Semantics
import Bytecode.Semantics

open Brainfuck renaming Program → BFProgram
open Bytecode renaming Program → BCProgram

-- conventions: x0 is always 0, x1 is the tape pointer
-- x10, x11, x12, x17 are used by ecall for I/O

-- Compiles in an intermediate language that optimises arithmetic, and THEN to bytecode

-- INTERMEDIATE LANGUAGE: basically Brainfuck, but supports magnitudes of sums and movements, and formatted as a list instead of a syntax tree.
namespace OptimisedCompiler

inductive Op where
  | add (n : UInt8) -- Since brainfuck cells are modulo 256, there is no use in storing values greater than 255
  | move (n : Int) -- Movement of the tape pointer. Note: No size restriction here, because brainfuck doesn't have any inherent tape restrictions.  
  |  «in» | out
  | loop (body : List Op)

def brainfuckToIntermediate (bf : BFProgram) : List Op :=
  match bf with
  | .inc => [.add 1]
  | .dec => [.add 255] -- -1 modulo 256 is 255
  | .in => [.in]
  | .out => [.out]
  | .left => [.move (-1)]
  | .right => [.move 1]
  | .seq p q => brainfuckToIntermediate p ++ brainfuckToIntermediate q
  | .loop p => [.loop (brainfuckToIntermediate p)]
  | .nop => []

def countOperators (list : List Op) : Nat :=
  match list with
  | .loop p :: rest => 1 + countOperators p + countOperators rest
  | other :: rest => 1 + countOperators rest
  | [] => 0

def compressIntermediate (list : List Op) : List Op :=
  match list with
  -- Cell values wrap at 256, so the count can wrap too
  | .add m :: .add n :: rest => compressIntermediate (.add (m+n) :: rest)
  | .move m :: .move n :: rest => compressIntermediate (.move (m+n) :: rest)
  | .loop p :: rest => .loop (compressIntermediate p) :: compressIntermediate rest
  | head :: rest => head :: compressIntermediate rest 
  | [] => []
  termination_by countOperators list
  decreasing_by
    all_goals first | (simp only [countOperators]; omega) | (cases head <;> simp [countOperators] <;> omega) -- proof by Codex

def intermediateToBytecode (list : List Op) : BCProgram :=
  match list with 
  | .add 0 :: rest => intermediateToBytecode rest
  -- convert a value from 0 to 255 to the type that .addi accepts (a bitvec of 12)
  | .add n :: rest => [.lbu 2 1 0, .addi 2 2 (n.toBitVec.signExtend 12), .sb 2 1 0] ++ intermediateToBytecode rest
  | .move 0 :: rest => intermediateToBytecode rest
  -- since in "addi _ _ imm" imm is a signed 12-bit integer, it must be a value in -2048 .. 2047. Thus, we need to split large movements in chunks.
  | .move n :: rest => if h : n > 2047
    then .addi 1 1 2047 :: intermediateToBytecode (.move (n-2047) :: rest)
    else if h : n < -2048
      then .addi 1 1 (-2048) :: intermediateToBytecode (.move (n+2048) :: rest)
      else .addi 1 1 n :: intermediateToBytecode rest
  | .out :: rest => [
      .addi 11 1 0,  -- Buffer address (tape pointer)
      .addi 10 0 1,  -- File descriptor (stdout)
      .addi 12 0 1,  -- Number of bytes (1)
      .addi 17 0 64, -- Linux write syscall
      .ecall
    ] ++ intermediateToBytecode rest
  | .in :: rest => [
      .addi 11 1 0,  -- Buffer address (tape pointer)
      .addi 10 0 0,  -- File descriptor (stdin)
      .addi 12 0 1,  -- Number of bytes (1)
      .addi 17 0 63, -- Linux read syscall
      .ecall
    ]  ++ intermediateToBytecode rest
  | .loop p :: rest => 
      let body := intermediateToBytecode p
      -- Both jumps span the body plus two instructions, at two halfwords per instruction.
      let offset := BitVec.ofNat 12 (2 * (body.length + 2))
      [.lbu 2 1 0, .beq 2 0 offset] ++
      body ++
      [.beq 0 0 (-offset)] ++ intermediateToBytecode rest
  | [] => []
  -- proof and termination_by codex
  termination_by (countOperators list, match list with | .move n :: _ => n.natAbs | _ => 0)
  decreasing_by
    all_goals simp_wf
    all_goals simp only [countOperators]
    all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

end OptimisedCompiler

open OptimisedCompiler in
def compile (bf : BFProgram) : BCProgram :=
  intermediateToBytecode (compressIntermediate (brainfuckToIntermediate bf))
