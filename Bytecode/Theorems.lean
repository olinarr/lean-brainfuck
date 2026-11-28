import Brainfuck.Semantics
import Bytecode.Semantics

namespace Bytecode

def outputsMatchUpToConversion (a : List UInt8) (b : List Byte) : Prop :=
  a.map UInt8.toBitVec = b

def sameOutput (p : Program) (bf : Brainfuck.Program) : Prop :=
  ∃ bft pt,
    terminatesNormally p initialState pt ∧
    Brainfuck.Eval bf Brainfuck.initialState bft ∧
    outputsMatchUpToConversion bft.stdout pt.stdout

theorem dotMatchesOutZero :
    ∃ bf, Brainfuck.parse "." = some bf ∧ sameOutput [.out 0] bf := by
  refine ⟨.output, by cbv, Brainfuck.initialState.output, State.out 0 initialState,
    ?_, .output, rfl⟩
  refine ⟨⟨.step (.out rfl) .noStep, ?_⟩, rfl⟩
  have atExit : fetch [.out 0] (State.out 0 initialState) = none := rfl
  rintro ⟨_, next⟩
  cases next <;> simp_all

end Bytecode
