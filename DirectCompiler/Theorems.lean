import DirectCompiler.Compiler
import OptimisedCompiler.Proof

open Brainfuck renaming Program → BFProgram
open Bytecode renaming Program → BCProgram

open CompilerProof

private theorem storeDecrement {s : Brainfuck.State} {b : Bytecode.State}
    (rel : Related s b) (safe : Brainfuck.SafeState s)
    (scratch : b.readRegister 2 = s.read.toBitVec.zeroExtend 64 + 18446744073709551615#64) :
    Related s.dec (b.sb 2 1 0) := by
  refine ⟨rel.pointer, ?_, rel.input, rel.output⟩
  intro x
  simp only [Bytecode.State.sb, show (0 : Bytecode.Imm12).signExtend 64 = 0 by decide]
  rw [rel.pointer, rel.tape, scratch]
  simp [Brainfuck.State.dec, addrEq safe, UInt8.toBitVec_sub]
  split
  · rename_i eq
    rw [eq]
    change ((BitVec.setWidth 64 _ + 18446744073709551615#64).setWidth 8) = _
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_eq]
    have lit : (18446744073709551615#64).setWidth 8 = -(1 : BitVec 8) := by decide
    rw [lit, ← BitVec.sub_eq_add_neg]
    rfl
  · simp

-- Keep the enclosing bytecode fixed so fragments can compose inside sequences and loops.
private theorem direct_compile_runFragment {bf : BFProgram} {s u : Brainfuck.State}
    (run : Brainfuck.SafeEval bf s u) :
    ∀ (pre post : BCProgram) (t : Bytecode.State),
      pre.length + (direct_compile bf).length ≤ 1023 →
      t.counter = pc pre.length → Related s t →
      ∃ v, Bytecode.Eval (pre ++ direct_compile bf ++ post) t v ∧
        v.counter = pc (pre.length + (direct_compile bf).length) ∧ Related u v := by
  induction run with
  | nop _ => exact fragmentNil _
  | seq _ _ _ _ ihp ihq => exact fragmentAppend ihp ihq
  | left _ _ => exact fragmentLeft
  | right _ _ => exact fragmentRight
  | inc safe =>
    intro pre post t bound atStart rel
    let a := Bytecode.State.lbu 2 1 0 t
    let b := Bytecode.State.addi 2 2 1 a
    let v := Bytecode.State.sb 2 1 0 b
    simp only [direct_compile, List.length_cons, List.length_nil] at bound ⊢
    have f (j : Nat) (z : Bytecode.State) (c : Bytecode.Command) (hj : j < 3)
        (hz : z.counter = pc (pre.length + j))
        (hc : ([.lbu 2 1 0, .addi 2 2 1, .sb 2 1 0] : BCProgram)[j]? = some c) :=
      fetchAt (by omega) hz (getFragment (pre := pre) (post := post) hc)
    have ca : a.counter = pc (pre.length + 1) := by
      simpa [a, atStart] using pcAdd pre.length
    have cb : b.counter = pc (pre.length + 2) := by
      simpa [b, ca, Nat.add_assoc] using pcAdd (pre.length + 1)
    refine ⟨v, .step (.lbu (f 0 t _ (by decide) atStart rfl))
      (.step (.addi (f 1 a _ (by decide) ca rfl))
        (.step (.sb (f 2 b _ (by decide) cb rfl)) .noStep)), ?_, ?_⟩
    · simpa [v, Bytecode.State.sb, cb, Nat.add_assoc] using pcAdd (pre.length + 2)
    · refine ⟨?_, ?_, ?_, ?_⟩
      · change b.readRegister 1 = _
        simpa [b, a, Brainfuck.State.inc] using rel.pointer
      · intro x
        simp [v, b, a, Bytecode.State.sb, 
          Brainfuck.State.inc,
          rel.pointer, addrEq safe, rel.tape, addrInt safe, UInt8.toBitVec_add]
        split
        · rename_i eq
          rw [eq]
          rw [BitVec.setWidth_add (i := 8) _ _ (by decide)]
          simp
        · simp
      · simp [v, b, a, Bytecode.State.sb, 
          Brainfuck.State.inc, rel.input]
      · simp [v, b, a, Bytecode.State.sb, 
          Brainfuck.State.inc, rel.output]
  | dec safe =>
    intro pre post t bound atStart rel
    let a := Bytecode.State.lbu 2 1 0 t
    let b := Bytecode.State.addi 2 2 (-1) a
    let v := Bytecode.State.sb 2 1 0 b
    simp only [direct_compile, List.length_cons, List.length_nil] at bound ⊢
    have f (j : Nat) (z : Bytecode.State) (c : Bytecode.Command) (hj : j < 3)
        (hz : z.counter = pc (pre.length + j))
        (hc : ([.lbu 2 1 0, .addi 2 2 (-1), .sb 2 1 0] : BCProgram)[j]? = some c) :=
      fetchAt (by omega) hz (getFragment (pre := pre) (post := post) hc)
    have ca : a.counter = pc (pre.length + 1) := by
      simpa [a, atStart] using pcAdd pre.length
    have cb : b.counter = pc (pre.length + 2) := by
      simpa [b, ca, Nat.add_assoc] using pcAdd (pre.length + 1)
    refine ⟨v, .step (.lbu (f 0 t _ (by decide) atStart rfl))
      (.step (.addi (f 1 a _ (by decide) ca rfl))
        (.step (.sb (f 2 b _ (by decide) cb rfl)) .noStep)), ?_, ?_⟩
    · simpa [v, Bytecode.State.sb, cb, Nat.add_assoc] using pcAdd (pre.length + 2)
    · have aRel : Related _ a := loopHeadRelated rel a.counter
      have bRel : Related _ b := addiRelated aRel (rd := 2) (rs := 2) (by decide) (-1)
      have scratch : b.readRegister 2 = (t.memory (t.readRegister 1)).zeroExtend 64 + 18446744073709551615#64 := by
        simp [b, a]
      rw [readCell rel safe] at scratch
      exact storeDecrement bRel safe scratch
  | loopExit p safe zero => exact fragmentLoopExit _ safe zero
  | loopEnter p zero rp _ ihp ihl => exact fragmentLoopEnter _ (safeStart rp) zero ihp ihl
  | out safe => exact fragmentOut safe
  | «in» safe => exact fragmentIn safe

-- The statement of the main theorem was written by hand; its proof was generated by Codex.
-- Given a program that never overflows or underflows the pointer, and that is short enough so that beq can safely jump, this program preserves output from every input (assuming we start from the initial state)
theorem direct_compile_restrictedCorrectness (t : Brainfuck.State) (bf : BFProgram) (short : (direct_compile bf).length ≤ 1023) (input : List UInt8) :
    Brainfuck.SafeEval bf (Brainfuck.getInputInitialState input) t →
    ∃ t' : Bytecode.State, Bytecode.terminatesNormally (direct_compile bf) (Bytecode.getInputInitialState (input.map UInt8.toBitVec)) t' ∧  
    t.stdout.map UInt8.toBitVec = t'.stdout := by
  intro run
  exact fragmentTerminates short (direct_compile_runFragment run)
