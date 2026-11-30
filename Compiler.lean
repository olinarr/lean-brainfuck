import Brainfuck.Syntax
import Bytecode.Syntax
import Brainfuck.Semantics
import Bytecode.Semantics

open Brainfuck renaming Program → BFProgram
open Bytecode renaming Program → BCProgram

-- conventions: x0 is always 0, x1 is the tape pointer
-- x10, x11, x12, x17 are used by ecall for I/O

def compile (bf : BFProgram) : BCProgram :=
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
  | .seq a b => compile a ++ compile b
  | .loop a =>
    let body := compile a
    -- Both jumps span the body plus two instructions, at two halfwords per instruction.
    let offset := BitVec.ofNat 12 (2 * (body.length + 2))
    [.lbu 2 1 0, .beq 2 0 offset] ++
    body ++
    [.beq 0 0 (-offset)]
  | .nop => []

#eval (Brainfuck.parse ",>,<[->+<]>.").map compile

private def pc (i : Nat) : Bytecode.Word := BitVec.ofInt 64 (4 * (i : Int))

private theorem pcNat {i : Nat} (h : i ≤ 1023) : (pc i).toNat = 4*i := by
  unfold pc
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt]
  · omega
  · omega
  · change 4 * (i : Int) < 18446744073709551616
    omega

private theorem pcAdd (i : Nat) : pc i + 4 = pc (i+1) := by
  unfold pc
  change BitVec.ofInt 64 (4 * (i : Int)) + BitVec.ofInt 64 4 = _
  rw [← BitVec.ofInt_add]
  congr 1

private theorem fetchAt {p : BCProgram} {s : Bytecode.State} {i : Nat} {c : Bytecode.Command}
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

private theorem getFragment {pre code post : BCProgram} {i : Nat} {c : Bytecode.Command}
    (h : code[i]? = some c) :
    (pre ++ code ++ post)[pre.length+i]? = some c := by
  have hi : i < code.length := by
    by_cases hn : i < code.length
    · exact hn
    · exfalso
      simp [List.getElem?_eq_none (by omega : code.length ≤ i)] at h
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
  simpa using h

private theorem evalAppend {p : BCProgram} {s t u : Bytecode.State}
    (h : Bytecode.Eval p s t) (k : Bytecode.Eval p t u) : Bytecode.Eval p s u := by
  induction h with
  | noStep => exact k
  | step h _ ih => exact .step h (ih k)

private structure Related (s : Brainfuck.State) (t : Bytecode.State) : Prop where
  pointer : t.readRegister 1 = BitVec.ofInt 64 s.pointer
  tape : ∀ a : Bytecode.Word, t.memory a = (s.tape a.toInt).toBitVec
  input : t.stdin = s.stdin.map UInt8.toBitVec
  output : t.stdout = s.stdout.map UInt8.toBitVec

private theorem addrInt {s : Brainfuck.State} (safe : Brainfuck.SafeState s) :
    (BitVec.ofInt 64 s.pointer).toInt = s.pointer := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le safe.1 safe.2

private theorem addrEq {s : Brainfuck.State} (safe : Brainfuck.SafeState s) (a : Bytecode.Word) :
    a = BitVec.ofInt 64 s.pointer ↔ a.toInt = s.pointer := by
  constructor
  · intro h
    rw [h, addrInt safe]
  · intro h
    rw [← h, BitVec.ofInt_toInt]

private theorem readCell {s : Brainfuck.State} {t : Bytecode.State}
    (h : Related s t) (safe : Brainfuck.SafeState s) :
    t.memory (t.readRegister 1) = s.read.toBitVec := by
  rw [h.pointer, h.tape, addrInt safe]
  rfl

private theorem readWritten (t : Bytecode.State) (r q : Bytecode.Register) (w : Bytecode.Word) :
    (t.writeRegister r w).readRegister q =
      (if q = 0 then 0 else if r = q then w else t.readRegister q) := by
  cases r using Fin.cases <;> cases q using Fin.cases <;>
    simp [Bytecode.State.readRegister, Bytecode.State.writeRegister, Fin.succ_ne_zero,
      Ne.symm (Fin.succ_ne_zero _)]

@[local simp] private theorem writeCounter (t : Bytecode.State) (r : Bytecode.Register)
    (w : Bytecode.Word) : (t.writeRegister r w).counter = t.counter := by
  simp [Bytecode.State.writeRegister]; split <;> rfl

@[local simp] private theorem addimemory (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.UInt12) :
    (t.addi rd rs imm).memory = t.memory := by
  unfold Bytecode.State.addi Bytecode.State.increaseCounter Bytecode.State.writeRegister
  split <;> rfl

@[local simp] private theorem addistdin (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.UInt12) :
    (t.addi rd rs imm).stdin = t.stdin := by
  unfold Bytecode.State.addi Bytecode.State.increaseCounter Bytecode.State.writeRegister
  split <;> rfl

@[local simp] private theorem addistdout (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.UInt12) :
    (t.addi rd rs imm).stdout = t.stdout := by
  unfold Bytecode.State.addi Bytecode.State.increaseCounter Bytecode.State.writeRegister
  split <;> rfl

@[local simp] private theorem addicounter (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.UInt12) :
    (t.addi rd rs imm).counter = t.counter + 4 := by
  simp [Bytecode.State.addi, Bytecode.State.increaseCounter]

@[local simp] private theorem addireadRegister (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.UInt12) (q : Bytecode.Register) :
    (t.addi rd rs imm).readRegister q = if q = 0 then 0 else if rd = q then t.readRegister rs + imm.signExtend 64 else t.readRegister q := by
  exact readWritten _ _ _ _

@[local simp] private theorem lbumemory (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.UInt12) :
    (t.lbu rd rs imm).memory = t.memory := by
  unfold Bytecode.State.lbu Bytecode.State.increaseCounter Bytecode.State.writeRegister
  split <;> rfl

@[local simp] private theorem lbustdin (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.UInt12) :
    (t.lbu rd rs imm).stdin = t.stdin := by
  unfold Bytecode.State.lbu Bytecode.State.increaseCounter Bytecode.State.writeRegister
  split <;> rfl

@[local simp] private theorem lbustdout (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.UInt12) :
    (t.lbu rd rs imm).stdout = t.stdout := by
  unfold Bytecode.State.lbu Bytecode.State.increaseCounter Bytecode.State.writeRegister
  split <;> rfl

@[local simp] private theorem lbucounter (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.UInt12) :
    (t.lbu rd rs imm).counter = t.counter + 4 := by
  simp [Bytecode.State.lbu, Bytecode.State.increaseCounter]

@[local simp] private theorem lbureadRegister (t : Bytecode.State) (rd rs : Bytecode.Register) (imm : Bytecode.UInt12) (q : Bytecode.Register) :
    (t.lbu rd rs imm).readRegister q = if q = 0 then 0 else if rd = q then (t.memory (t.readRegister rs + imm.signExtend 64)).zeroExtend 64 else t.readRegister q := by
  exact readWritten _ _ _ _

private theorem pcAligned (i : Nat) (h : i ≤ 1023) : pc i % 4 = 0 := by
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_umod, pcNat h]
  simp

private theorem extendOffset {n : Int} (lo : -2048 ≤ n) (hi : n < 2048) :
    (BitVec.ofInt 12 n).signExtend 64 = BitVec.ofInt 64 n := by
  rw [← BitVec.ofInt_toInt (x := (BitVec.ofInt 12 n).signExtend 64),
    BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le lo hi]

private theorem loopJump (start len : Nat) (bound : start + len + 3 ≤ 1023) :
    let off := BitVec.ofNat 12 (2 * (len+2))
    pc (start+1) + off.signExtend 64 * 2 = pc (start+len+3) ∧
    pc (start+len+2) + (-off).signExtend 64 * 2 = pc start := by
  dsimp only
  have off : BitVec.ofNat 12 (2 * (len+2)) = BitVec.ofInt 12 (2 * ((len : Int)+2)) := by
    rw [← BitVec.ofInt_natCast]
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_ofNat]
  rw [off, ← BitVec.ofInt_neg, extendOffset (by omega) (by omega),
    extendOffset (by omega) (by omega)]
  unfold pc
  change BitVec.ofInt 64 _ + BitVec.ofInt 64 _ * BitVec.ofInt 64 2 = _ ∧
    BitVec.ofInt 64 _ + BitVec.ofInt 64 _ * BitVec.ofInt 64 2 = _
  simp only [← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  constructor <;> congr 1 <;> omega

private theorem loopHead (body pre post : BCProgram) (t : Bytecode.State)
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
  rw [hzero, hz]
  split
  · rw [ca, (loopJump _ _ bound).1]
    simp [pcAligned _ (by omega)]
  · have next : a.counter + 4 = pc (pre.length + 2) := by
      simpa [ca, Nat.add_assoc] using pcAdd (pre.length+1)
    simp [Bytecode.State.increaseCounter, next]

private theorem loopBack (body pre post : BCProgram) (t : Bytecode.State)
    (bound : pre.length + body.length + 3 ≤ 1023)
    (atBack : t.counter = pc (pre.length + body.length + 2)) :
    let off := BitVec.ofNat 12 (2 * (body.length+2))
    Bytecode.Step (pre ++ ([.lbu 2 1 0, .beq 2 0 off] ++ body ++ [.beq 0 0 (-off)]) ++ post)
      t {t with counter := pc pre.length} := by
  dsimp only
  have hi : pre.length + (body.length + 2) ≤ 1023 := by omega
  refine .beq (fetchAt hi (by simpa [Nat.add_assoc] using atBack) (getFragment ?_)) ?_
  · rw [List.getElem?_append_right (by simp; omega)]
    simp
  · unfold Bytecode.State.beq
    rw [ite_eq_left rfl, atBack, (loopJump _ _ bound).2]
    simp [pcAligned _ (by omega)]

private theorem runFragment {bf : BFProgram} {s u : Brainfuck.State}
    (run : Brainfuck.SafeEval bf s u) :
    ∀ (pre post : BCProgram) (t : Bytecode.State),
      pre.length + (compile bf).length ≤ 1023 →
      t.counter = pc pre.length → Related s t →
      ∃ v, Bytecode.Eval (pre ++ compile bf ++ post) t v ∧
        v.counter = pc (pre.length + (compile bf).length) ∧ Related u v := by
  induction run with
  | nop safe =>
    intro pre post t bound atStart rel
    exact ⟨t, .noStep, by simpa [compile] using atStart, rel⟩
  | seq p q rp rq ihp ihq =>
    intro pre post t bound atStart rel
    simp only [compile, List.length_append] at bound ⊢
    obtain ⟨mid, e₁, mpc, mrel⟩ :=
      ihp pre (compile q ++ post) t (by omega) atStart rel
    obtain ⟨v, e₂, vpc, vrel⟩ :=
      ihq (pre ++ compile p) post mid (by simp; omega) (by simpa using mpc) mrel
    refine ⟨v, evalAppend (t := mid) ?_ ?_, ?_, vrel⟩
    · simpa [List.append_assoc] using e₁
    · simpa [List.append_assoc] using e₂
    · simpa [Nat.add_assoc] using vpc
  | left safe safe' =>
    intro pre post t bound atStart rel
    refine ⟨Bytecode.State.addi 1 1 (-1) t, .step (.addi ?_) .noStep, ?_, ?_⟩
    · exact fetchAt (by simp [compile] at bound; omega) (by simpa using atStart)
        (getFragment (i := 0) rfl)
    · simpa [Bytecode.State.addi, Bytecode.State.increaseCounter, Bytecode.State.writeRegister, compile, atStart] using pcAdd pre.length
    · refine ⟨?_, rel.tape, rel.input, rel.output⟩
      simp [Bytecode.State.addi, Bytecode.State.increaseCounter, Bytecode.State.writeRegister,
        Bytecode.State.readRegister, Brainfuck.State.left]
      change t.readRegister 1 + BitVec.ofInt 64 (-1) = _
      rw [rel.pointer, ← BitVec.ofInt_add]
      rfl
  | right safe safe' =>
    intro pre post t bound atStart rel
    refine ⟨Bytecode.State.addi 1 1 1 t, .step (.addi ?_) .noStep, ?_, ?_⟩
    · exact fetchAt (by simp [compile] at bound; omega) (by simpa using atStart)
        (getFragment (i := 0) rfl)
    · simpa [Bytecode.State.addi, Bytecode.State.increaseCounter, Bytecode.State.writeRegister, compile, atStart] using pcAdd pre.length
    · refine ⟨?_, rel.tape, rel.input, rel.output⟩
      simp [Bytecode.State.addi, Bytecode.State.increaseCounter, Bytecode.State.writeRegister,
        Bytecode.State.readRegister, Brainfuck.State.right]
      change t.readRegister 1 + BitVec.ofInt 64 1 = _
      rw [rel.pointer, ← BitVec.ofInt_add]
  | inc safe =>
    intro pre post t bound atStart rel
    let a := Bytecode.State.lbu 2 1 0 t
    let b := Bytecode.State.addi 2 2 1 a
    let v := Bytecode.State.sb 2 1 0 b
    simp only [compile, List.length_cons, List.length_nil] at bound ⊢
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
  | dec safe => sorry
  | out safe =>
    intro pre post t bound atStart rel
    let a := Bytecode.State.addi 11 1 0 t
    let b := Bytecode.State.addi 10 0 1 a
    let c := Bytecode.State.addi 12 0 1 b
    let d := Bytecode.State.addi 17 0 64 c
    let v := d.writeByte
    simp only [compile, List.length_cons, List.length_nil] at bound ⊢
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
    · simp [d]
    · simp [d, c, b, a, Bytecode.State.readRegister]
    · simp [d, c]
    · simpa [v, Bytecode.State.writeByte, Bytecode.State.increaseCounter, cd, Nat.add_assoc] using pcAdd (pre.length+4)
    · refine ⟨?_, ?_, ?_, ?_⟩
      · change (({d with stdout := _} : Bytecode.State).writeRegister 10 1).readRegister 1 = _
        simp [readWritten, d, c, b, a, Brainfuck.State.out, rel.pointer]
      · simpa [v, Bytecode.State.writeByte, Bytecode.State.increaseCounter,
          Bytecode.State.writeRegister, d, c, b, a, Brainfuck.State.out] using rel.tape
      · simp [v, Bytecode.State.writeByte, Bytecode.State.increaseCounter,
          Bytecode.State.writeRegister, d, c, b, a, Brainfuck.State.out, rel.input]
      · simp [v, Bytecode.State.writeByte, Bytecode.State.increaseCounter,
          Bytecode.State.writeRegister, d, c, b, a, Brainfuck.State.out, rel.output, readCell rel safe]

  | «in» safe =>
    intro pre post t bound atStart rel
    let a := Bytecode.State.addi 11 1 0 t
    let b := Bytecode.State.addi 10 0 0 a
    let c := Bytecode.State.addi 12 0 1 b
    let d := Bytecode.State.addi 17 0 63 c
    let v := d.readByte
    simp only [compile, List.length_cons, List.length_nil] at bound ⊢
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
    · simp [d]
    · simp [d, c, b, a, Bytecode.State.readRegister]
    · simp [d, c]
    · have setup : d.stdin = _ := by simpa [d, c, b, a] using rel.input
      simp only [v, Bytecode.State.readByte, setup]
      split <;> simpa [Bytecode.State.increaseCounter, cd, Nat.add_assoc] using pcAdd (pre.length + 4)
    · rename_i source
      have setup : d.stdin = source.stdin.map UInt8.toBitVec := by simpa [d, c, b, a] using rel.input
      cases hs : source.stdin with
      | nil =>
        simp only [v, Bytecode.State.readByte, setup, hs, List.map_nil, Brainfuck.State.in]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [Bytecode.State.increaseCounter, Bytecode.State.writeRegister, Bytecode.State.readRegister,
            d, c, b, a, rel.pointer, rel.tape, rel.input, rel.output, hs]
      | cons x xs =>
        simp only [v, Bytecode.State.readByte, setup, hs, List.map_cons, Brainfuck.State.in]
        refine ⟨?_, ?_, rfl, ?_⟩
        · change (({ d with memory := _, stdin := _ } : Bytecode.State).writeRegister 10 1).readRegister 1 = _
          simp [readWritten, d, c, b, a, rel.pointer]
        · intro i
          simp [Bytecode.State.increaseCounter, Bytecode.State.writeRegister, d, c, b, a,
            rel.pointer, addrEq safe, rel.tape]
        · simp [Bytecode.State.increaseCounter, Bytecode.State.writeRegister, d, c, b, a, rel.output]

  | _ => sorry

-- Given a program that never overflows or underflows the pointer, and that is short enough so that beq can safely jump, this program preserves output from every input (assuming we start from the initial state)
-- TODO: prove this
theorem restrictedCorrectness (t : Brainfuck.State) (bf : BFProgram) (short : (compile bf).length ≤ 1023) (input : List UInt8) :
    Brainfuck.SafeEval bf (Brainfuck.getInputInitialState input) t →
    ∃ t' : Bytecode.State, Bytecode.terminatesNormally (compile bf) (Bytecode.getInputInitialState (input.map UInt8.toBitVec)) t' ∧  
    t.stdout.map UInt8.toBitVec = t'.stdout := by
      sorry
