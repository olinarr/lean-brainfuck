import Brainfuck.Semantics
import Compiler

namespace Bytecode

def outputsMatchUpToConversion (a : List UInt8) (b : List Byte) : Prop :=
  a.map UInt8.toBitVec = b

def sameOutput (p : Program) (bf : Brainfuck.Program) : Prop :=
  ∃ bft pt,
    terminatesNormally p initialState pt ∧
    Brainfuck.Eval bf Brainfuck.initialState bft ∧
    outputsMatchUpToConversion bft.stdout pt.stdout

theorem compiledDotMatchesOutput :
    ∃ bf, Brainfuck.parse "." = some bf ∧ sameOutput (compile bf) bf := by
  let buffer := State.addi 11 1 0 initialState
  let fd := State.addi 10 0 1 buffer
  let count := State.addi 12 0 1 fd
  let finalState := (State.addi 17 0 64 count).writeByte
  refine ⟨.out, by cbv, Brainfuck.initialState.out, finalState, ?_, .out, rfl⟩
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · repeat' apply Eval.step (Step.addi rfl)
    exact .step (.ecallWrite rfl rfl rfl rfl) .noStep
  · have atExit : fetch (compile .out) finalState = none := by decide +revert
    rintro ⟨_, next⟩
    cases next <;> simp_all

end Bytecode
