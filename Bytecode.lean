import Std

/-!
A decoded subset of RV64I for the Brainfuck compiler. The program occupies four bytes
per instruction starting at address zero. Stores update a separate data memory, where
every byte address is readable and writable.
-/

namespace Bytecode

abbrev UInt12 := BitVec 12
abbrev Register := Fin 32
abbrev Word := BitVec 64
abbrev Byte := BitVec 8

inductive Command where
  | addi (rd rs1 : Register) (imm : UInt12)
  | lbu (rd rs1 : Register) (offset : UInt12)
  | sb (rs2 rs1 : Register) (offset : UInt12)
  | beq (rs1 rs2 : Register) (offset : UInt12)

abbrev Program := List Command

structure State where
  -- Slot i holds x(i + 1). Reads of x0 return zero and writes to x0 are discarded.
  registers : Fin 31 → Word
  memory : Word → Byte
  counter : Word

def State.readRegister (s : State) (r : Register) : Word :=
  if h : r = 0 then 0 else s.registers (r.pred h)

def State.writeRegister (s : State) (r : Register) (w : Word) : State :=
  if r = 0 then s
  else { s with registers := fun i => if r = i.succ then w else s.registers i }

def State.increaseCounter (s : State) : State :=
  { s with counter := s.counter + 4 }

def State.addi (rd rs1 : Register) (imm : UInt12) (s : State) : State :=
  (s.writeRegister rd (s.readRegister rs1 + imm.signExtend 64)).increaseCounter

def State.lbu (rd rs1 : Register) (offset : UInt12) (s : State) : State :=
  let address := s.readRegister rs1 + offset.signExtend 64
  (s.writeRegister rd ((s.memory address).zeroExtend 64)).increaseCounter

def State.sb (rs2 rs1 : Register) (offset : UInt12) (s : State) : State :=
  { s with
    memory := fun i =>
      if i = s.readRegister rs1 + offset.signExtend 64 then
        (s.readRegister rs2).truncate 8
      else
        s.memory i
    counter := s.counter + 4 }

def State.beq (rs1 rs2 : Register) (offset : UInt12) (s : State) : Option State :=
  if s.readRegister rs1 = s.readRegister rs2 then
    -- The signed displacement counts halfwords from the branch's own address.
    let target := s.counter + offset.signExtend 64 * 2
    -- A misaligned taken branch faults here, so Step.beq has no successor.
    if target % 4 = 0 then some { s with counter := target } else none
  else
    some s.increaseCounter

def fetch (p : Program) (s : State) : Option Command :=
  if s.counter % 4 = 0 then
    p[s.counter.toNat / 4]?
  else
    none

inductive Step : Program → State → State → Prop where
  | addi :
      fetch p s = some (.addi rd rs1 imm) →
      Step p s (State.addi rd rs1 imm s)
  | lbu :
      fetch p s = some (.lbu rd rs1 offset) →
      Step p s (State.lbu rd rs1 offset s)
  | sb :
      fetch p s = some (.sb rs2 rs1 offset) →
      Step p s (State.sb rs2 rs1 offset s)
  | beq :
      fetch p s = some (.beq rs1 rs2 offset) →
      State.beq rs1 rs2 offset s = some t →
      Step p s t

/-- Finite execution between any two program points, including zero steps. -/
inductive Eval : Program → State → State → Prop where
  | noStep : Eval p s s
  | step :
      Step p s t →
      Eval p t r →
      Eval p s r

def halts (p : Program) (s t : State) : Prop :=
  Eval p s t ∧ ¬ ∃ u, Step p t u

/-- By convention the address just past the last instruction is the normal exit. -/
def isAtEnd (p : Program) (s : State) : Prop :=
  s.counter.toNat = 4 * p.length

def terminatesNormally (p : Program) (s t : State) : Prop :=
  halts p s t ∧ isAtEnd p t

def errors (p : Program) (s t : State) : Prop :=
  halts p s t ∧ ¬ isAtEnd p t

-- Each state has at most one successor, so an execution with no reachable halt runs forever.
def diverges (p : Program) (s : State) : Prop :=
  ¬ ∃ t, halts p s t

end Bytecode
