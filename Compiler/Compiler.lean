import Brainfuck.Syntax
import Bytecode.Syntax
import Brainfuck.Semantics
import Bytecode.Semantics

open Brainfuck renaming Program → BFProgram
open Bytecode renaming Program → BCProgram

-- conventions: x0 is always 0, x1 is the tape pointer
-- x10, x11, x12, x17 are used by ecall for I/O

-- Compiles in an intermediate language that optimises arithmetic, and THEN to bytecode

-- INTERMEDIATE LANGUAGE: basically Brainfuck, but supports magnitudes
namespace OptimizedCompiler

inductive Op where
  | add (n : UInt8) -- anyway, changes greater than that are lost in Brainfuck.
  | left | right | «in» | out
  | loop (body : List Op)

def brainfuckToIntermediate (bf : BFProgram) : List Op :=
  match bf with
  | .inc => [.add 1]
  | .dec => [.add 255] -- recall: modulo 256 arithmetic
  | .in => [.in]
  | .out => [.out]
  | .left => [.left]
  | .right => [.right]
  | .seq p q => brainfuckToIntermediate p ++ brainfuckToIntermediate q
  | .loop p => [.loop (brainfuckToIntermediate p)]
  | .nop => []

def compressIntermediate (list : List Op) : List Op :=
  match list with
  | .add m :: .add n :: rest => compressIntermediate (.add (m+n) :: rest)
  | .loop p :: rest => .loop (compressIntermediate p) :: compressIntermediate rest
  | head :: rest => head :: compressIntermediate rest 
  | [] => []

def deltaToImm12 (n : UInt8) : Bytecode.Imm12 :=
  n.toBitVec.signExtend 12

def intermediateToBytecode (list : List Op) : BCProgram :=
  match list with 
  | .add 0 :: rest => intermediateToBytecode rest
  | .add n :: rest => [.lbu 2 1 0, .addi 2 2 (deltaToImm12 n), .sb 2 1 0] ++ intermediateToBytecode rest
  | .left :: rest => [.addi 1 1 (-1)] ++ intermediateToBytecode rest
  | .right :: rest => [.addi 1 1 1] ++ intermediateToBytecode rest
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

end OptimizedCompiler

open OptimizedCompiler in
def compile (bf : BFProgram) : BCProgram :=
  intermediateToBytecode (compressIntermediate (brainfuckToIntermediate bf))
