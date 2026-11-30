import Brainfuck.Syntax

namespace Brainfuck

structure State where
  tape        : Int → UInt8 := fun _ => 0
  pointer     : Int := 0
  stdin       : List UInt8 := []
  stdout      : List UInt8 := []

def initialState : State := {}

def getInputInitialState (input : List UInt8) : State := {initialState with stdin := input}

def State.read (state : State) : UInt8 :=
  state.tape state.pointer

def State.inc (state : State) : State :=
  { state with 
      tape := fun i => state.tape i + (if i = state.pointer then 1 else 0)
  }

def State.dec (state : State) : State :=
  { state with 
      tape := fun i => state.tape i - (if i = state.pointer then 1 else 0)
  }

def State.left (state : State) : State :=
  { state with pointer := state.pointer - 1}

def State.right (state : State) : State :=
  { state with pointer := state.pointer + 1}

-- Currently, read on empty input just preserves state: Maybe should have errors?
def State.in (state : State) : State :=
  match state.stdin with
  | []           => state
  | head :: rest => {
      state with 
      tape  := fun i => if i = state.pointer then head else state.tape i
      stdin := rest
    }

def State.out (state : State) : State :=
  {state with stdout := state.stdout ++ [State.read state]}

-- Big step semantics: Eval p s t describes a finite execution of p from state s to state t.
inductive Eval : Program → State → State → Prop where
  | nop : Eval Program.nop s s
  | inc : Eval Program.inc s (State.inc s)
  | dec : Eval Program.dec s (State.dec s)
  | left : Eval Program.left s (State.left s)
  | right : Eval Program.right s (State.right s)
  | «in» : Eval Program.in s (State.in s)
  | out : Eval Program.out s (State.out s)
  | seq (p q : Program) : Eval p s r → Eval q r t → Eval (Program.seq p q) s t
  | loopExit (p : Program) : State.read s = 0 → Eval (Program.loop p) s s
  | loopEnter (p : Program) :
      State.read s ≠ 0 → Eval p s r → Eval (Program.loop p) r t → Eval (Program.loop p) s t

-- this 64 comes from the modelling of Bytecode, where the pointer is stored in a register
-- of 64 bits
def SafeState (s : State) : Prop :=
  -(2^63) ≤ s.pointer ∧ s.pointer < 2^63

-- Big-step semantics restricted to executions in which
-- every intermediate pointer is within the signed 64-bit range.
inductive SafeEval : Program → State → State → Prop where
  | nop : SafeState s → SafeEval Program.nop s s
  | inc : SafeState s → SafeEval Program.inc s (State.inc s)
  | dec : SafeState s → SafeEval Program.dec s (State.dec s)
  | left : SafeState s → SafeState (State.left s) → SafeEval Program.left s (State.left s)
  | right : SafeState s → SafeState (State.right s) → SafeEval Program.right s (State.right s)
  | «in» : SafeState s → SafeEval Program.in s (State.in s)
  | out : SafeState s → SafeEval Program.out s (State.out s)
  | seq (p q : Program) : SafeEval p s r → SafeEval q r t → SafeEval (Program.seq p q) s t -- SafeState s would be redunant here
  | loopExit (p : Program) : SafeState s → State.read s = 0 → SafeEval (Program.loop p) s s
  | loopEnter (p : Program) :
      State.read s ≠ 0 → SafeEval p s r → SafeEval (Program.loop p) r t → SafeEval (Program.loop p) s t -- also here would be redunant

def terminatesSafely (p : Program) := 
  ∃ t : State, SafeEval p initialState t

end Brainfuck
