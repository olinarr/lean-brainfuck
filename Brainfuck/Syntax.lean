import Std

namespace Brainfuck

inductive Program where
  | inc
  | dec
  | left
  | right
  | «in» -- in is a keyword, so we need to declare it as such
  | out
  | seq (p q : Program)
  | loop (p : Program)
  | nop 
  deriving Repr -- makes it printable

-- Starting after an opening bracket, split the loop body from the following commands.
private def eatLoop (list : List Char) (depth : Nat) (sofar : List Char) : Option (List Char × List Char) :=
  match list with
  | '[' :: rest => eatLoop rest (depth + 1) (sofar ++ ['['])
  | ']' :: rest =>
    if depth = 1
    then some (sofar, rest)
    else eatLoop rest (depth - 1) (sofar ++ [']']) 
  | other :: rest => eatLoop rest depth (sofar ++ [other])
  | [] => none

-- Returns none for unrecognised symbols.
-- We could also use "nop", but it would bloat the parsed program uselessly.
def parseCommand (command : Char) : Option Program :=
  match command with 
  | '+' => some Program.inc
  | '-' => some Program.dec
  | '<' => some Program.left
  | '>' => some Program.right
  | ',' => some Program.in
  | '.' => some Program.out
  | _   => none

-- A successful scan consumes one closing bracket in addition to the loop body.
-- Used to prove that recursive parser calls receive shorter lists.
-- This theorem was proven by Codex.
theorem eatLoop_length_eq_of_some (input : List Char) (depth : Nat) (sofar loop remaining : List Char)
    (h : eatLoop input depth sofar = some (loop, remaining)) :
    loop.length + remaining.length + 1 = sofar.length + input.length := by
  fun_induction eatLoop input depth sofar <;> simp_all <;> omega

def auxParse (list : List Char) : Option Program := 
  match list with 
  | '[' :: rest => 
    match _h : eatLoop rest 1 [] with
    | some (loop, []) => match auxParse loop with
      | some loop' => some (Program.loop loop')
      | none => none
    | some (loop, remaining) =>
      match (auxParse loop, auxParse remaining) with
        | (some loop', some remaining') => some (Program.seq (Program.loop loop') remaining')
        | _ => none
    | none => none
  | ']' :: _ => none
  -- If the program terminates with an unrecognised symbol, we end with a nop (we must return something)
  -- Otherwise, we end with the command
  | command :: [] => match parseCommand command with
    | none => some Program.nop
    | other => other
  | command :: rest =>
    -- If the rest fails parsing, we return none (error)
    -- Otherwise, if command is unrecognised, we skip it
    -- Again otherwise, we compose the command with the rest (after parsing)
    match (parseCommand command, auxParse rest) with
      | (_, none) => none
      | (none, other) => other
      | (some command', some rest') => some (Program.seq command' rest')
  | [] => some Program.nop
  termination_by list.length -- This proof is written by Codex.
  decreasing_by
    all_goals simp_wf
    all_goals
      have lengths := eatLoop_length_eq_of_some rest 1 [] loop _ _h
      simp at lengths
      omega

def parse (string : String) : Option Program := 
  auxParse string.toList

end Brainfuck
