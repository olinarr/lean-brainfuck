import Brainfuck.Syntax

namespace Brainfuck

structure State where
  tape        : Int → UInt8 := fun _ => 0
  pointer     : Int := 0
  stdin       : List UInt8 := []
  stdout      : List UInt8 := []

def initialState : State := {}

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
def State.input (state : State) : State :=
  match state.stdin with
  | []           => state
  | head :: rest => {
      state with 
      tape  := fun i => if i = state.pointer then head else state.tape i
      stdin := rest
    }

def State.output (state : State) : State :=
  {state with stdout := state.stdout ++ [State.read state]}

-- Eval p s t describes a finite execution of p from state s to state t.
inductive Eval : Program → State → State → Prop where
  | nop  {s : State} : Eval Program.nop  s s
  | inc  {s : State} : Eval Program.inc  s (State.inc s)
  | dec  {s : State} : Eval Program.dec  s (State.dec s)
  | left {s : State} : Eval Program.left s (State.left s)
  | right {s : State} : Eval Program.right s (State.right s)
  | input {s : State} : Eval Program.input s (State.input s)
  | output {s : State} : Eval Program.output s (State.output s)
  | seq {p q : Program} {r s t : State} : Eval p s r → Eval q r t → Eval (Program.seq p q) s t
  | loopExit {p : Program} {s : State} : State.read s = 0 → Eval (Program.loop p) s s
  | loopEnter {p : Program} {r s t : State} :
      State.read s ≠ 0 → Eval p s r → Eval (Program.loop p) r t → Eval (Program.loop p) s t

end Brainfuck
