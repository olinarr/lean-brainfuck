import OptimisedCompiler.Compiler
import OptimisedCompiler.Proof

open Brainfuck renaming Program → BFProgram
open Bytecode renaming Program → BCProgram

open CompilerProof OptimisedCompiler Brainfuck

private abbrev Relation := Brainfuck.State → Brainfuck.State → Prop

private def addCell (s : Brainfuck.State) (n : UInt8) : Brainfuck.State :=
  { s with tape := fun i => s.tape i + (if i = s.pointer then n else 0) }

private def moveBy (s : Brainfuck.State) (n : Int) : Brainfuck.State :=
  { s with pointer := s.pointer + n }

private inductive LoopRun (body : Relation) : Relation where
  | exit (safe : SafeState s) (zero : s.read = 0) : LoopRun body s s
  | enter (safe : SafeState s) (nonzero : s.read ≠ 0) (step : body s m)
      (rest : LoopRun body m u) : LoopRun body s u

private theorem LoopRun.map {p q : Relation} (h : ∀ {s u}, p s u → q s u)
    (run : LoopRun p s u) : LoopRun q s u := by
  induction run with
  | exit safe zero => exact .exit safe zero
  | enter safe nz step _ ih => exact .enter safe nz (h step) ih

mutual
  private def opRun : Op → Relation
    | .add n => fun s u => SafeState s ∧ u = addCell s n
    | .move n => fun s u => u = moveBy s n
    | .in => fun s u => SafeState s ∧ u = s.in
    | .out => fun s u => SafeState s ∧ u = s.out
    | .loop body => LoopRun (blockRun body)

  private def blockRun : List Op → Relation
    | [] => fun s u => s = u
    | op :: rest => fun s u => ∃ m, opRun op s m ∧ blockRun rest m u
end

private theorem runAppend {a b : List Op} {s m u}
    (ha : blockRun a s m) (hb : blockRun b m u) : blockRun (a ++ b) s u := by
  induction a generalizing s with
  | nil => exact (show s = m from ha) ▸ hb
  | cons op rest ih =>
    obtain ⟨v, step, tail⟩ := ha
    exact ⟨v, step, ih tail⟩

private theorem lowerRun (run : SafeEval bf s u) : blockRun (brainfuckToIntermediate bf) s u := by
  induction run with
  | nop => rfl
  | inc safe => exact ⟨_, ⟨safe, rfl⟩, rfl⟩
  | dec safe =>
    refine ⟨_, ⟨safe, ?_⟩, rfl⟩
    unfold State.dec addCell
    congr 1
    funext i
    split <;> bv_decide
  | left _ _ | right _ _ => exact ⟨_, rfl, rfl⟩
  | «in» safe | out safe => exact ⟨_, ⟨safe, rfl⟩, rfl⟩
  | seq _ _ _ _ hp hq => exact runAppend hp hq
  | loopExit _ safe zero => exact ⟨_, LoopRun.exit safe zero, rfl⟩
  | loopEnter _ nz step _ hp hl =>
    obtain ⟨_, body, rfl⟩ := hl
    exact ⟨_, LoopRun.enter (safeStart step) nz hp body, rfl⟩

private theorem addCell_add (s : Brainfuck.State) (m n : UInt8) :
    addCell (addCell s m) n = addCell s (m+n) := by
  unfold addCell
  congr 1
  funext i
  by_cases h : i = s.pointer <;> simp [h, UInt8.add_assoc]

private theorem compressRun (ops : List Op) {s u} (run : blockRun ops s u) :
    blockRun (compressIntermediate ops) s u := by
  fun_induction compressIntermediate ops generalizing s u with
  | case1 m n rest ih =>
    obtain ⟨_, ⟨safe, rfl⟩, _, ⟨_, rfl⟩, tail⟩ := run
    exact ih ⟨_, ⟨safe, rfl⟩, addCell_add s m n ▸ tail⟩
  | case2 m n rest ih =>
    obtain ⟨_, rfl, _, rfl, tail⟩ := run
    exact ih ⟨_, rfl, by simpa [moveBy, Int.add_assoc] using tail⟩
  | case3 body rest ihBody ihRest =>
    obtain ⟨m, loop, tail⟩ := run
    exact ⟨m, LoopRun.map (fun h => ihBody h) loop, ihRest tail⟩
  | case4 =>
    obtain ⟨m, step, tail⟩ := run
    exact ⟨m, step, by solve_by_elim⟩
  | case5 => exact run

private theorem fragmentAdd (s : Brainfuck.State) (safe : SafeState s) (n : UInt8) :
    Fragment [.lbu 2 1 0, .addi 2 2 (n.toBitVec.signExtend 12), .sb 2 1 0] s (addCell s n) := by
    intro pre post t bound atStart rel
    let a := Bytecode.State.lbu 2 1 0 t
    let b := Bytecode.State.addi 2 2 (n.toBitVec.signExtend 12) a
    let v := Bytecode.State.sb 2 1 0 b
    simp only [List.length_cons, List.length_nil] at bound ⊢
    have f (j : Nat) (z : Bytecode.State) (c : Bytecode.Command) (hj : j < 3)
        (hz : z.counter = pc (pre.length + j))
        (hc : ([.lbu 2 1 0, .addi 2 2 (n.toBitVec.signExtend 12), .sb 2 1 0] : BCProgram)[j]? = some c) :=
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
        simpa [b, a, addCell] using rel.pointer
      · intro x
        simp [v, b, a, Bytecode.State.sb, 
          addCell,
          rel.pointer, addrEq safe, rel.tape, addrInt safe, UInt8.toBitVec_add]
        split
        · rename_i eq
          rw [eq]
          rw [BitVec.setWidth_add (i := 8) _ _ (by decide)]
          simp
          bv_decide
        · simp
      · simp [v, b, a, Bytecode.State.sb, 
          addCell, rel.input]
      · simp [v, b, a, Bytecode.State.sb, 
          addCell, rel.output]

private theorem fragmentMove (s : Brainfuck.State) (n : Int) (lo : -2048 ≤ n) (hi : n < 2048) :
    Fragment [.addi 1 1 (BitVec.ofInt 12 n)] s (moveBy s n) := by
  intro pre post t bound atStart rel
  refine ⟨t.addi 1 1 (BitVec.ofInt 12 n), .step (.addi ?_) .noStep, ?_, ?_⟩
  · exact fetchAt (by simp at bound; omega) (by simpa using atStart) (getFragment (i := 0) rfl)
  · simpa [atStart] using pcAdd pre.length
  · refine ⟨?_, rel.tape, rel.input, rel.output⟩
    simp [moveBy, rel.pointer, extendOffset lo hi, BitVec.ofInt_add]

private theorem emitRun (ops : List Op) {s u} (run : blockRun ops s u) :
    Fragment (intermediateToBytecode ops) s u := by
  fun_induction intermediateToBytecode ops generalizing s u with
  | case1 rest ih =>
    obtain ⟨_, ⟨_, rfl⟩, tail⟩ := run
    have unchanged : addCell s 0 = s := by simp [addCell]
    exact unchanged ▸ ih tail
  | case2 n rest _ ih =>
    obtain ⟨_, ⟨safe, rfl⟩, tail⟩ := run
    exact fragmentAppend (fragmentAdd s safe n) (ih tail)
  | case3 rest ih =>
    obtain ⟨_, rfl, tail⟩ := run
    exact ih (by simpa [moveBy] using tail)
  | case4 n rest _ _ ih =>
    obtain ⟨_, rfl, tail⟩ := run
    apply fragmentAppend (fragmentMove s 2047 (by decide) (by decide))
    apply ih
    exact ⟨_, rfl, by simpa [moveBy, Int.add_assoc, show 2047 + (n - 2047) = n by omega] using tail⟩
  | case5 n rest _ _ _ ih =>
    obtain ⟨_, rfl, tail⟩ := run
    apply fragmentAppend (fragmentMove s (-2048) (by decide) (by decide))
    apply ih
    exact ⟨_, rfl, by simpa [moveBy, Int.add_assoc, show -2048 + (n + 2048) = n by omega] using tail⟩
  | case6 n rest _ _ _ ih =>
    obtain ⟨_, rfl, tail⟩ := run
    exact fragmentAppend (fragmentMove s n (by omega) (by omega)) (ih tail)
  | case7 rest ih =>
    obtain ⟨_, ⟨safe, rfl⟩, tail⟩ := run
    exact fragmentAppend (fragmentOut safe) (ih tail)
  | case8 rest ih =>
    obtain ⟨_, ⟨safe, rfl⟩, tail⟩ := run
    exact fragmentAppend (fragmentIn safe) (ih tail)
  | case9 body rest _ _ ihBody ihRest =>
    obtain ⟨m, loop, tail⟩ := run
    apply fragmentAppend (p := loopCode (intermediateToBytecode body)) _ (ihRest tail)
    change LoopRun (blockRun body) s m at loop
    clear tail
    induction loop with
    | exit safe zero => exact fragmentLoopExit _ safe zero
    | enter safe nz step _ ih => exact fragmentLoopEnter _ safe nz (ihBody step) ih
  | case10 =>
    obtain rfl : s = u := run
    exact fragmentNil s

theorem restrictedCorrectness (t : Brainfuck.State) (bf : BFProgram) (short : (compile bf).length ≤ 1023) (input : List UInt8) :
    Brainfuck.SafeEval bf (Brainfuck.getInputInitialState input) t →
    ∃ t' : Bytecode.State, Bytecode.terminatesNormally (compile bf) (Bytecode.getInputInitialState (input.map UInt8.toBitVec)) t' ∧  
    t.stdout.map UInt8.toBitVec = t'.stdout := by
  intro run
  exact fragmentTerminates short (emitRun _ (compressRun _ (lowerRun run)))
