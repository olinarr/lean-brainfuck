import Brainfuck.Semantics
import Bytecode.Semantics

open Brainfuck renaming Program → BFProgram
open Bytecode renaming Program → BCProgram

namespace CompilerProof

-- An instruction index corresponds to a four-byte-aligned address.
def pc (i : Nat) : Bytecode.Word := BitVec.ofInt 64 (4 * (i : Int))

theorem pcNat {i : Nat} (h : i ≤ 1023) : (pc i).toNat = 4*i := by
  unfold pc
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt]
  · omega
  · omega
  · change 4 * (i : Int) < 18446744073709551616
    omega

theorem pcAdd (i : Nat) : pc i + 4 = pc (i+1) := by
  unfold pc
  change BitVec.ofInt 64 (4 * (i : Int)) + BitVec.ofInt 64 4 = _
  rw [← BitVec.ofInt_add]
  congr 1

theorem fetchAt {p : BCProgram} {s : Bytecode.State} {i : Nat} {c : Bytecode.Command}
    (hi : i ≤ 1023) (hp : s.counter = pc i) (hc : p[i]? = some c) :
    Bytecode.fetch p s = some c := by
  have hn := pcNat hi
  have aligned : pc i % 4 = 0 := by
    apply BitVec.toNat_inj.mp
    rw [BitVec.toNat_umod, hn]
    simp
  unfold Bytecode.fetch
  rw [hp, ite_eq_left aligned, hn]
  simpa using hc

theorem getFragment {pre code post : BCProgram} {i : Nat} {c : Bytecode.Command}
    (h : code[i]? = some c) :
    (pre ++ code ++ post)[pre.length+i]? = some c := by
  have hi : i < code.length := by
    by_cases hn : i < code.length
    · exact hn
    · exfalso
      simp [List.getElem?_eq_none (by omega : code.length ≤ i)] at h
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
  simpa using h

theorem evalAppend {p : BCProgram} {s t u : Bytecode.State}
    (h : Bytecode.Eval p s t) (k : Bytecode.Eval p t u) : Bytecode.Eval p s u := by
  induction h with
  | noStep => exact k
  | step h _ ih => exact .step h (ih k)

-- Match the tape by interpreting target addresses as signed 64-bit integers.
structure Related (s : Brainfuck.State) (t : Bytecode.State) : Prop where
  pointer : t.readRegister 1 = BitVec.ofInt 64 s.pointer
  tape : ∀ a : Bytecode.Word, t.memory a = (s.tape a.toInt).toBitVec
  input : t.stdin = s.stdin.map UInt8.toBitVec
  output : t.stdout = s.stdout.map UInt8.toBitVec

theorem addrInt {s : Brainfuck.State} (safe : Brainfuck.SafeState s) :
    (BitVec.ofInt 64 s.pointer).toInt = s.pointer := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le safe.1 safe.2

theorem addrEq {s : Brainfuck.State} (safe : Brainfuck.SafeState s) (a : Bytecode.Word) :
    a = BitVec.ofInt 64 s.pointer ↔ a.toInt = s.pointer := by
  constructor
  · intro h
    rw [h, addrInt safe]
  · intro h
    rw [← h, BitVec.ofInt_toInt]

theorem readCell {s : Brainfuck.State} {t : Bytecode.State}
    (h : Related s t) (safe : Brainfuck.SafeState s) :
    t.memory (t.readRegister 1) = s.read.toBitVec := by
  rw [h.pointer, h.tape, addrInt safe]
  rfl

theorem readWritten (t : Bytecode.State) (r q : Bytecode.Register) (w : Bytecode.Word) :
    (t.writeRegister r w).readRegister q =
      (if q = 0 then 0 else if r = q then w else t.readRegister q) := by
  cases r using Fin.cases <;> cases q using Fin.cases <;>
    simp [Bytecode.State.readRegister, Bytecode.State.writeRegister, Fin.succ_ne_zero,
      Ne.symm (Fin.succ_ne_zero _)]

@[scoped simp] theorem writeCounter (t : Bytecode.State) (r : Bytecode.Register)
    (w : Bytecode.Word) : (t.writeRegister r w).counter = t.counter := by
  simp [Bytecode.State.writeRegister]; split <;> rfl

@[scoped simp] theorem addimemory (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.Imm12) :
    (t.addi rd rs imm).memory = t.memory := by
  unfold Bytecode.State.addi Bytecode.State.increaseCounter Bytecode.State.writeRegister
  split <;> rfl

@[scoped simp] theorem addistdin (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.Imm12) :
    (t.addi rd rs imm).stdin = t.stdin := by
  unfold Bytecode.State.addi Bytecode.State.increaseCounter Bytecode.State.writeRegister
  split <;> rfl

@[scoped simp] theorem addistdout (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.Imm12) :
    (t.addi rd rs imm).stdout = t.stdout := by
  unfold Bytecode.State.addi Bytecode.State.increaseCounter Bytecode.State.writeRegister
  split <;> rfl

@[scoped simp] theorem addicounter (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.Imm12) :
    (t.addi rd rs imm).counter = t.counter + 4 := by
  simp [Bytecode.State.addi, Bytecode.State.increaseCounter]

@[scoped simp] theorem addireadRegister (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.Imm12) (q : Bytecode.Register) :
    (t.addi rd rs imm).readRegister q = if q = 0 then 0 else if rd = q then t.readRegister rs + imm.signExtend 64 else t.readRegister q := by
  exact readWritten _ _ _ _

@[scoped simp] theorem lbumemory (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.Imm12) :
    (t.lbu rd rs imm).memory = t.memory := by
  unfold Bytecode.State.lbu Bytecode.State.increaseCounter Bytecode.State.writeRegister
  split <;> rfl

@[scoped simp] theorem lbustdin (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.Imm12) :
    (t.lbu rd rs imm).stdin = t.stdin := by
  unfold Bytecode.State.lbu Bytecode.State.increaseCounter Bytecode.State.writeRegister
  split <;> rfl

@[scoped simp] theorem lbustdout (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.Imm12) :
    (t.lbu rd rs imm).stdout = t.stdout := by
  unfold Bytecode.State.lbu Bytecode.State.increaseCounter Bytecode.State.writeRegister
  split <;> rfl

@[scoped simp] theorem lbucounter (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.Imm12) :
    (t.lbu rd rs imm).counter = t.counter + 4 := by
  simp [Bytecode.State.lbu, Bytecode.State.increaseCounter]

@[scoped simp] theorem lbureadRegister (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.Imm12) (q : Bytecode.Register) :
    (t.lbu rd rs imm).readRegister q = if q = 0 then 0 else if rd = q then (t.memory (t.readRegister rs + imm.signExtend 64)).zeroExtend 64 else t.readRegister q := by
  exact readWritten _ _ _ _

@[scoped simp] theorem readZero (t : Bytecode.State) : t.readRegister 0 = 0 := rfl

@[scoped simp] theorem writememory (t : Bytecode.State) (r : Bytecode.Register)
    (w : Bytecode.Word) : (t.writeRegister r w).memory = t.memory := by
  unfold Bytecode.State.writeRegister
  split <;> rfl

@[scoped simp] theorem writestdin (t : Bytecode.State) (r : Bytecode.Register)
    (w : Bytecode.Word) : (t.writeRegister r w).stdin = t.stdin := by
  unfold Bytecode.State.writeRegister
  split <;> rfl

@[scoped simp] theorem writestdout (t : Bytecode.State) (r : Bytecode.Register)
    (w : Bytecode.Word) : (t.writeRegister r w).stdout = t.stdout := by
  unfold Bytecode.State.writeRegister
  split <;> rfl

theorem pcAligned (i : Nat) (h : i ≤ 1023) : pc i % 4 = 0 := by
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_umod, pcNat h]
  simp

theorem extendOffset {n : Int} (lo : -2048 ≤ n) (hi : n < 2048) :
    (BitVec.ofInt 12 n).signExtend 64 = BitVec.ofInt 64 n := by
  rw [← BitVec.ofInt_toInt (x := (BitVec.ofInt 12 n).signExtend 64),
    BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le lo hi]

theorem loopJump (start len : Nat) (bound : start + len + 3 ≤ 1023) :
    let off := BitVec.ofNat 12 (2 * (len+2))
    pc (start+1) + off.signExtend 64 * 2 = pc (start+len+3) ∧
    pc (start+len+2) + (-off).signExtend 64 * 2 = pc start := by
  dsimp only
  have off : BitVec.ofNat 12 (2 * (len+2)) = BitVec.ofInt 12 (2 * ((len : Int)+2)) := by
    rw [← BitVec.ofInt_natCast]
    simp only [Int.natCast_mul, Int.natCast_add]
    rfl
  rw [off, ← BitVec.ofInt_neg, extendOffset (by omega) (by omega),
    extendOffset (by omega) (by omega)]
  unfold pc
  change BitVec.ofInt 64 _ + BitVec.ofInt 64 _ * BitVec.ofInt 64 2 = _ ∧
    BitVec.ofInt 64 _ + BitVec.ofInt 64 _ * BitVec.ofInt 64 2 = _
  simp only [← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  constructor <;> congr 1 <;> omega

theorem loopHead (body pre post : BCProgram) (t : Bytecode.State)
    (bound : pre.length + body.length + 3 ≤ 1023) (atStart : t.counter = pc pre.length) :
    let off := BitVec.ofNat 12 (2 * (body.length+2))
    let a := Bytecode.State.lbu 2 1 0 t
    let v := { a with counter := pc (if t.memory (t.readRegister 1) = 0
      then pre.length + body.length + 3 else pre.length + 2) }
    Bytecode.Eval (pre ++ ([.lbu 2 1 0, .beq 2 0 off] ++ body ++ [.beq 0 0 (-off)]) ++ post) t v := by
  dsimp only
  let off := BitVec.ofNat 12 (2 * (body.length+2))
  let a := Bytecode.State.lbu 2 1 0 t
  have ca : a.counter = pc (pre.length + 1) := by simpa [a, atStart] using pcAdd pre.length
  refine .step (.lbu (fetchAt (by omega) (by simpa using atStart) (getFragment (i := 0) rfl))) ?_
  refine .step (.beq (fetchAt (by omega) ca (getFragment (i := 1) rfl)) ?_) .noStep
  have hread : a.readRegister 2 = (t.memory (t.readRegister 1)).zeroExtend 64 := by simp [a]
  have hzero : a.readRegister 0 = 0 := by simp [Bytecode.State.readRegister]
  have hz : a.readRegister 2 = 0 ↔ t.memory (t.readRegister 1) = 0 := by
    rw [hread]
    constructor
    · intro h
      have := congrArg (BitVec.setWidth 8) h
      simpa using this
    · intro h
      simp [h]
  unfold Bytecode.State.beq
  rw [hzero]
  by_cases h : t.memory (t.readRegister 1) = 0
  · rw [ite_eq_left (hz.mpr h), ite_eq_left h]
    rw [ca, (loopJump _ _ bound).1]
    exact ite_eq_left (pcAligned _ (by omega))
  · rw [ite_eq_right (fun hh => h (hz.mp hh)), ite_eq_right h]
    have next : a.counter + 4 = pc (pre.length + 2) := by
      simpa [ca, Nat.add_assoc] using pcAdd (pre.length+1)
    change some { a with counter := a.counter + 4 } = _
    rw [next]

theorem loopBack (body pre post : BCProgram) (t : Bytecode.State)
    (bound : pre.length + body.length + 3 ≤ 1023)
    (atBack : t.counter = pc (pre.length + body.length + 2)) :
    let off := BitVec.ofNat 12 (2 * (body.length+2))
    Bytecode.Step (pre ++ ([.lbu 2 1 0, .beq 2 0 off] ++ body ++ [.beq 0 0 (-off)]) ++ post)
      t {t with counter := pc pre.length} := by
  dsimp only
  have hi : pre.length + (body.length + 2) ≤ 1023 := by omega
  refine Bytecode.Step.beq (rs1 := 0) (rs2 := 0) (offset := -BitVec.ofNat 12 (2 * (body.length+2))) (fetchAt hi (by simpa [Nat.add_assoc] using atBack) (getFragment ?_)) ?_
  · rw [List.getElem?_append_right (by simp)]
    have difference : body.length + 2 - ([Bytecode.Command.lbu 2 1 0, .beq 2 0 (BitVec.ofNat 12 (2 * (body.length+2)))] ++ body).length = 0 := by simp
    rw [difference]
    rfl
  · unfold Bytecode.State.beq
    rw [ite_eq_left rfl, atBack, (loopJump _ _ bound).2]
    exact ite_eq_left (pcAligned _ (by omega))

theorem loopHeadRelated {s : Brainfuck.State} {t : Bytecode.State}
    (rel : Related s t) (counter : Bytecode.Word) :
    Related s { Bytecode.State.lbu 2 1 0 t with counter := counter } := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (t.lbu 2 1 0).readRegister 1 = _
    simpa using rel.pointer
  · change ∀ x, (t.lbu 2 1 0).memory x = _
    simpa using rel.tape
  · simpa using rel.input
  · simpa using rel.output

theorem safeStart {p : BFProgram} {s t : Brainfuck.State}
    (run : Brainfuck.SafeEval p s t) : Brainfuck.SafeState s := by
  induction run <;> assumption

theorem writeByteRelated {s : Brainfuck.State} {t : Bytecode.State}
    (rel : Related s t) (safe : Brainfuck.SafeState s) (buffer : t.readRegister 11 = t.readRegister 1) :
    Related s.out t.writeByte := by
  unfold Bytecode.State.writeByte
  let u := { t with stdout := t.stdout ++ [t.memory (t.readRegister 11)] }
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (u.writeRegister 10 1).readRegister 1 = _
    simp only [readWritten]
    change t.readRegister 1 = BitVec.ofInt 64 s.pointer
    exact rel.pointer
  · intro x
    change (u.writeRegister 10 1).memory x = _
    rw [writememory]
    exact rel.tape x
  · change (u.writeRegister 10 1).stdin = _
    rw [writestdin]
    exact rel.input
  · change (u.writeRegister 10 1).stdout = _
    rw [writestdout]
    change t.stdout ++ [_] = (s.stdout ++ [s.read]).map UInt8.toBitVec
    rw [buffer, readCell rel safe, rel.output]
    simp

theorem readByteCounter (t : Bytecode.State) :
    t.readByte.counter = t.counter + 4 := by
  unfold Bytecode.State.readByte
  split <;> simp [Bytecode.State.increaseCounter]

theorem readByteRelated {s : Brainfuck.State} {t : Bytecode.State}
    (rel : Related s t) (safe : Brainfuck.SafeState s) (buffer : t.readRegister 11 = t.readRegister 1) :
    Related s.in t.readByte := by
  cases hs : s.stdin with
  | nil =>
    simp only [Brainfuck.State.in, Bytecode.State.readByte, rel.input, hs, List.map_nil]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (t.writeRegister 10 0).readRegister 1 = _
      simpa [readWritten] using rel.pointer
    · intro x
      change (t.writeRegister 10 0).memory x = _
      simpa using rel.tape x
    · change (t.writeRegister 10 0).stdin = _
      simpa using rel.input
    · change (t.writeRegister 10 0).stdout = _
      simpa using rel.output
  | cons x xs =>
    simp only [Brainfuck.State.in, Bytecode.State.readByte, rel.input, hs, List.map_cons]
    let u := { t with
      memory := fun i => if i = t.readRegister 11 then x.toBitVec else t.memory i
      stdin := xs.map UInt8.toBitVec }
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (u.writeRegister 10 1).readRegister 1 = _
      simp only [readWritten]
      exact rel.pointer
    · intro i
      change (u.writeRegister 10 1).memory i = _
      rw [writememory]
      change (if i = t.readRegister 11 then x.toBitVec else t.memory i) =
        (if i.toInt = s.pointer then x else s.tape i.toInt).toBitVec
      rw [buffer, rel.pointer, rel.tape]
      by_cases h : i.toInt = s.pointer
      · rw [ite_eq_left ((addrEq safe i).mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun he => h ((addrEq safe i).mp he)), ite_eq_right h]
    · change (u.writeRegister 10 1).stdin = _
      rw [writestdin]
    · change (u.writeRegister 10 1).stdout = _
      rw [writestdout]
      exact rel.output

theorem addiRelated {s : Brainfuck.State} {t : Bytecode.State}
    (rel : Related s t) {rd rs : Bytecode.Register} (h : rd ≠ 1) (imm : Bytecode.Imm12) :
    Related s (t.addi rd rs imm) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [h] using rel.pointer
  · simpa using rel.tape
  · simpa using rel.input
  · simpa using rel.output

def Fragment (code : BCProgram) (s u : Brainfuck.State) : Prop :=
    ∀ (pre post : BCProgram) (t : Bytecode.State),
      pre.length + code.length ≤ 1023 →
      t.counter = pc pre.length → Related s t →
      ∃ v, Bytecode.Eval (pre ++ code ++ post) t v ∧
        v.counter = pc (pre.length + code.length) ∧ Related u v

theorem fragmentAppend {p q : BCProgram} {s m u} (ihp : Fragment p s m) (ihq : Fragment q m u) : Fragment (p ++ q) s u := by
    intro pre post t bound atStart rel
    simp only [List.length_append] at bound ⊢
    obtain ⟨mid, e₁, mpc, mrel⟩ :=
      ihp pre (q ++ post) t (by omega) atStart rel
    obtain ⟨v, e₂, vpc, vrel⟩ :=
      ihq (pre ++ p) post mid (by simp; omega) (by simpa using mpc) mrel
    refine ⟨v, evalAppend (t := mid) ?_ ?_, ?_, vrel⟩
    · simpa [List.append_assoc] using e₁
    · simpa [List.append_assoc] using e₂
    · simpa [Nat.add_assoc] using vpc

theorem fragmentNil (s) : Fragment [] s s := by
  intro pre post t _ atStart rel
  exact ⟨t, .noStep, by simpa using atStart, rel⟩

def loopCode (body : BCProgram) : BCProgram :=
  let off := BitVec.ofNat 12 (2 * (body.length + 2))
  [.lbu 2 1 0, .beq 2 0 off] ++ body ++ [.beq 0 0 (-off)]

theorem fragmentLoopExit (body : BCProgram) {s} (safe : Brainfuck.SafeState s) (zero : s.read = 0) : Fragment (loopCode body) s s := by
    intro pre post t bound atStart rel
    let off := BitVec.ofNat 12 (2 * (body.length + 2))
    let head : BCProgram := [.lbu 2 1 0, .beq 2 0 off]
    let tail : BCProgram := [.beq 0 0 (-off)]
    have bodyBound : pre.length + body.length + 3 ≤ 1023 := by
      simpa [loopCode, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using bound
    have cell := readCell rel safe
    have test : t.memory (t.readRegister 1) = 0 := by
      rw [cell]
      simpa [← UInt8.toBitVec_inj] using zero
    let a := Bytecode.State.lbu 2 1 0 t
    let v := { a with counter := pc (pre.length + body.length + 3) }
    have ev : Bytecode.Eval (pre ++ (head ++ body ++ tail) ++ post) t v := by
      simpa only [head, tail, off, v, a, ite_eq_left test] using loopHead body pre post t bodyBound atStart
    have aligned := loopHeadRelated rel v.counter
    refine ⟨v, ?_, ?_, aligned⟩
    · simpa only [loopCode, head, tail, off] using ev
    · simp [v, loopCode, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem fragmentLoopEnter (body : BCProgram) {s m u} (safe : Brainfuck.SafeState s) (zero : s.read ≠ 0) (ihp : Fragment body s m) (ihl : Fragment (loopCode body) m u) : Fragment (loopCode body) s u := by
    intro pre post t bound atStart rel
    let off := BitVec.ofNat 12 (2 * (body.length + 2))
    let head : BCProgram := [.lbu 2 1 0, .beq 2 0 off]
    let tail : BCProgram := [.beq 0 0 (-off)]
    have bodyBound : pre.length + body.length + 3 ≤ 1023 := by
      simpa [loopCode, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using bound
    have cell := readCell rel safe
    have test : t.memory (t.readRegister 1) ≠ 0 := by
      rw [cell]
      simpa [← UInt8.toBitVec_inj] using zero
    let a := Bytecode.State.lbu 2 1 0 t
    let v := { a with counter := pc (pre.length + 2) }
    have ev : Bytecode.Eval (pre ++ (head ++ body ++ tail) ++ post) t v := by
      simpa only [head, tail, off, v, a, ite_eq_right test] using loopHead body pre post t bodyBound atStart
    have aligned := loopHeadRelated rel v.counter
    obtain ⟨mid, bodyEval, midPC, midRel⟩ :=
      ihp (pre ++ head) (tail ++ post) v (by simp [head]; change pre.length + body.length + 3 ≤ 1023 at bodyBound; omega)
        (by simp [v, head]) aligned
    let back := { mid with counter := pc pre.length }
    have backStep : Bytecode.Step (pre ++ (head ++ body ++ tail) ++ post) mid back :=
      loopBack body pre post mid bodyBound (by simpa [head, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using midPC)
    obtain ⟨last, rest, lastPC, lastRel⟩ := ihl pre post back bound rfl ⟨midRel.pointer, midRel.tape, midRel.input, midRel.output⟩
    refine ⟨last, evalAppend (t := v) ?_ (evalAppend (t := mid) ?_ (.step ?_ rest)), lastPC, lastRel⟩
    · simpa only [loopCode, head, tail, off] using ev
    · simpa only [loopCode, head, tail, off, List.append_assoc] using bodyEval
    · simpa only [loopCode, head, tail, off] using backStep

theorem fragmentLeft {s : Brainfuck.State} : Fragment [.addi 1 1 (-1)] s s.left := by
    intro pre post t bound atStart rel
    refine ⟨Bytecode.State.addi 1 1 (-1) t, .step (.addi ?_) .noStep, ?_, ?_⟩
    · exact fetchAt (by simp [List.length_cons, List.length_nil] at bound; omega) (by simpa using atStart)
        (getFragment (i := 0) rfl)
    · simpa [Bytecode.State.addi, Bytecode.State.increaseCounter, Bytecode.State.writeRegister, atStart] using pcAdd pre.length
    · refine ⟨?_, rel.tape, rel.input, rel.output⟩
      simp [Bytecode.State.addi, Bytecode.State.increaseCounter, Bytecode.State.writeRegister,
        Bytecode.State.readRegister, Brainfuck.State.left]
      change t.readRegister 1 + BitVec.ofInt 64 (-1) = _
      rw [rel.pointer, ← BitVec.ofInt_add]
      rfl

theorem fragmentRight {s : Brainfuck.State} : Fragment [.addi 1 1 1] s s.right := by
    intro pre post t bound atStart rel
    refine ⟨Bytecode.State.addi 1 1 1 t, .step (.addi ?_) .noStep, ?_, ?_⟩
    · exact fetchAt (by simp [List.length_cons, List.length_nil] at bound; omega) (by simpa using atStart)
        (getFragment (i := 0) rfl)
    · simpa [Bytecode.State.addi, Bytecode.State.increaseCounter, Bytecode.State.writeRegister, atStart] using pcAdd pre.length
    · refine ⟨?_, rel.tape, rel.input, rel.output⟩
      simp [Bytecode.State.addi, Bytecode.State.increaseCounter, Bytecode.State.writeRegister,
        Bytecode.State.readRegister, Brainfuck.State.right]
      change t.readRegister 1 + BitVec.ofInt 64 1 = _
      rw [rel.pointer, ← BitVec.ofInt_add]

theorem fragmentOut {s : Brainfuck.State} (safe : Brainfuck.SafeState s) : Fragment [.addi 11 1 0, .addi 10 0 1, .addi 12 0 1, .addi 17 0 64, .ecall] s s.out := by
    intro pre post t bound atStart rel
    let a := Bytecode.State.addi 11 1 0 t
    let b := Bytecode.State.addi 10 0 1 a
    let c := Bytecode.State.addi 12 0 1 b
    let d := Bytecode.State.addi 17 0 64 c
    let v := d.writeByte
    simp only [List.length_cons, List.length_nil] at bound ⊢
    have f (j : Nat) (z : Bytecode.State) (cmd : Bytecode.Command) (hj : j < 5)
        (hz : z.counter = pc (pre.length + j))
        (hc : ([.addi 11 1 0, .addi 10 0 1, .addi 12 0 1, .addi 17 0 64, .ecall] : BCProgram)[j]? = some cmd) :=
      fetchAt (by omega) hz (getFragment (pre := pre) (post := post) hc)
    have ca : a.counter = pc (pre.length + 1) := by simpa [a, atStart] using pcAdd pre.length
    have cb : b.counter = pc (pre.length + 2) := by simpa [b, ca, Nat.add_assoc] using pcAdd (pre.length + 1)
    have cc : c.counter = pc (pre.length + 3) := by simpa [c, cb, Nat.add_assoc] using pcAdd (pre.length + 2)
    have cd : d.counter = pc (pre.length + 4) := by simpa [d, cc, Nat.add_assoc] using pcAdd (pre.length + 3)
    refine ⟨v, .step (.addi (f 0 t _ (by decide) atStart rfl))
      (.step (.addi (f 1 a _ (by decide) ca rfl))
        (.step (.addi (f 2 b _ (by decide) cb rfl))
          (.step (.addi (f 3 c _ (by decide) cc rfl))
            (.step (.ecallWrite (f 4 d _ (by decide) cd rfl) ?_ ?_ ?_) .noStep)))), ?_, ?_⟩
    · simp
    · simp
    · simp
    · change (d.writeRegister 10 1).counter + 4 = _
      simpa [cd, Nat.add_assoc] using pcAdd (pre.length+4)
    · have dRel := addiRelated (addiRelated (addiRelated (addiRelated rel
          (rd := 11) (rs := 1) (by decide) 0)
          (rd := 10) (rs := 0) (by decide) 1)
          (rd := 12) (rs := 0) (by decide) 1)
          (rd := 17) (rs := 0) (by decide) 64
      exact writeByteRelated dRel safe (by simp [d, c, b, a])

theorem fragmentIn {s : Brainfuck.State} (safe : Brainfuck.SafeState s) : Fragment [.addi 11 1 0, .addi 10 0 0, .addi 12 0 1, .addi 17 0 63, .ecall] s s.in := by
    intro pre post t bound atStart rel
    let a := Bytecode.State.addi 11 1 0 t
    let b := Bytecode.State.addi 10 0 0 a
    let c := Bytecode.State.addi 12 0 1 b
    let d := Bytecode.State.addi 17 0 63 c
    let v := d.readByte
    simp only [List.length_cons, List.length_nil] at bound ⊢
    have f (j : Nat) (z : Bytecode.State) (cmd : Bytecode.Command) (hj : j < 5)
        (hz : z.counter = pc (pre.length + j))
        (hc : ([.addi 11 1 0, .addi 10 0 0, .addi 12 0 1, .addi 17 0 63, .ecall] : BCProgram)[j]? = some cmd) :=
      fetchAt (by omega) hz (getFragment (pre := pre) (post := post) hc)
    have ca : a.counter = pc (pre.length + 1) := by simpa [a, atStart] using pcAdd pre.length
    have cb : b.counter = pc (pre.length + 2) := by simpa [b, ca, Nat.add_assoc] using pcAdd (pre.length + 1)
    have cc : c.counter = pc (pre.length + 3) := by simpa [c, cb, Nat.add_assoc] using pcAdd (pre.length + 2)
    have cd : d.counter = pc (pre.length + 4) := by simpa [d, cc, Nat.add_assoc] using pcAdd (pre.length + 3)
    refine ⟨v, .step (.addi (f 0 t _ (by decide) atStart rfl))
      (.step (.addi (f 1 a _ (by decide) ca rfl))
        (.step (.addi (f 2 b _ (by decide) cb rfl))
          (.step (.addi (f 3 c _ (by decide) cc rfl))
            (.step (.ecallRead (f 4 d _ (by decide) cd rfl) ?_ ?_ ?_) .noStep)))), ?_, ?_⟩
    · simp
    · simp
    · simp
    · change d.readByte.counter = _
      rw [readByteCounter, cd]
      simpa [Nat.add_assoc] using pcAdd (pre.length + 4)
    · have dRel := addiRelated (addiRelated (addiRelated (addiRelated rel
          (rd := 11) (rs := 1) (by decide) 0)
          (rd := 10) (rs := 0) (by decide) 0)
          (rd := 12) (rs := 0) (by decide) 1)
          (rd := 17) (rs := 0) (by decide) 63
      exact readByteRelated dRel safe (by simp [d, c, b, a])



theorem fragmentTerminates {code : BCProgram} {input u} (short : code.length ≤ 1023) (run : Fragment code (Brainfuck.getInputInitialState input) u) :
    ∃ v, Bytecode.terminatesNormally code (Bytecode.getInputInitialState (input.map UInt8.toBitVec)) v ∧ u.stdout.map UInt8.toBitVec = v.stdout := by
  have initialRelated :
      Related (Brainfuck.getInputInitialState input)
        (Bytecode.getInputInitialState (input.map UInt8.toBitVec)) :=
    ⟨rfl, fun _ => rfl, rfl, rfl⟩
  obtain ⟨v, ev, endPC, related⟩ :=
    run [] [] _ (by simpa using short) rfl initialRelated
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at ev endPC
  have atEnd : Bytecode.isAtEnd (code) v := by
    unfold Bytecode.isAtEnd
    rw [endPC, pcNat short]
  have noFetch : Bytecode.fetch (code) v = none := by
    unfold Bytecode.fetch
    rw [endPC, ite_eq_left (pcAligned _ short), pcNat short]
    simp
  have noStep : ¬ ∃ next, Bytecode.Step (code) v next := by
    rintro ⟨next, step⟩
    cases step <;> simp_all
  exact ⟨v, ⟨⟨ev, noStep⟩, atEnd⟩, related.output.symm⟩

end CompilerProof
