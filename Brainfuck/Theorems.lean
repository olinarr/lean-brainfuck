import Brainfuck.Semantics

namespace Brainfuck

-- Theorems were stated by me, and proved by Codex.

theorem simpleProgramTerminates :
    ∃ p : Program, parse "+[+]" = some p ∧
    ∃ s : State, Eval p initialState s :=
by
  refine ⟨.seq .inc (.loop .inc), ?_, ?_⟩
  · cbv
  have finish (n : Nat) (s : State) (fuel : 256 - s.read.toNat ≤ n) :
      ∃ t, Eval (.loop .inc) s t := by
    induction n generalizing s with
    | zero =>
      have := s.read.toNat_lt
      omega
    | succ n ih =>
      by_cases zero : s.read = 0
      · exact ⟨s, .loopExit _ zero⟩
      by_cases wrap : s.inc.read = 0
      · exact ⟨s.inc, .loopEnter _ zero .inc (.loopExit _ wrap)⟩
      have step : s.inc.read = s.read + 1 := by simp [State.inc, State.read]
      have bound : 256 - s.inc.read.toNat ≤ n := by
        rw [step, UInt8.toNat_add]
        have := s.read.toNat_lt
        rw [step] at wrap
        have small : s.read.toNat ≠ 255 := by
          intro h
          apply wrap
          apply UInt8.toNat_inj.mp
          simp [UInt8.toNat_add, h]
        simp
        omega
      obtain ⟨t, run⟩ := ih s.inc bound
      exact ⟨t, .loopEnter _ zero .inc run⟩
  obtain ⟨t, run⟩ := finish 256 (State.inc initialState) (by omega)
  exact ⟨t, .seq _ _ .inc run⟩

theorem simpleProgramLoops :
    ∃ p : Program, parse "+[]" = some p ∧
    ¬∃ s : State, Eval p initialState s :=
by
  refine ⟨.seq .inc (.loop .nop), ?_, ?_⟩
  · cbv
  have emptyLoop {p s t} (run : Eval p s t) :
      p = .loop .nop → s.read ≠ 0 → False := by
    induction run <;> intro eq nonzero <;> cases eq
    case loopExit h => exact nonzero h
    case loopEnter body _ _ ih =>
      cases body
      exact ih rfl nonzero
  rintro ⟨t, run⟩
  cases run with
  | seq _ _ inc loop =>
    cases inc
    exact emptyLoop loop rfl (by decide)

theorem skipsNestedLoopThenIncrements :
    ∃ p : Program, some p = parse "[+[+]]+" ∧
    ∃ s : State, Eval p initialState s ∧
      ∀ i, s.tape i = if i = 0 then 1 else 0 := by
  let body := Program.seq .inc (.loop .inc)
  refine ⟨.seq (.loop body) .inc, by cbv, initialState.inc,
    .seq _ _ (.loopExit _ rfl) .inc, ?_⟩
  intro i
  by_cases h : i = 0 <;> simp [State.inc, initialState, h]


theorem clearsTape (s : State) :
    ∃ p : Program, some p = parse "[-]" ∧ 
    ∃ s' : State,
    s'.pointer = s.pointer ∧
    State.read s' = 0 ∧
    (∀ i : Int, i ≠ s.pointer → s.tape i = s'.tape i) ∧
    Eval p s s' :=
by
  refine ⟨.loop .dec, by cbv, ?_⟩
  generalize count : s.read.toNat = n
  induction n generalizing s with
  | zero =>
    have zero : s.read = 0 := UInt8.toNat_inj.mp count
    exact ⟨s, rfl, zero, fun _ _ => rfl, .loopExit _ zero⟩
  | succ n ih =>
    have nonzero : s.read ≠ 0 := by
      intro zero
      simp [zero] at count
    have step : s.dec.read = s.read - 1 := by simp [State.dec, State.read]
    have smaller : s.dec.read.toNat = n := by
      rw [step, UInt8.toNat_sub]
      have := s.read.toNat_lt
      simp_all
      omega
    obtain ⟨t, pointer, zero, cells, run⟩ := ih s.dec smaller
    refine ⟨t, pointer, zero, ?_, .loopEnter _ nonzero .dec run⟩
    intro i other
    simpa [State.dec, other] using cells i other

end Brainfuck
