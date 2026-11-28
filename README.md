# Brainfuck in Lean

This repository contains a Brainfuck parser and execution semantics written in Lean 4. You can use them to state and prove theorems about Brainfuck programs. For example, `+[]` loops forever from the initial state, and `[-]` clears the current cell while preserving every other cell.

## Build it

With Lean's toolchain manager (elan) installed, run this command from the repository root to check the parser, semantics, and proofs.

```sh
lake build
```

[Syntax.lean](Syntax.lean) defines the syntax tree and parser. `Brainfuck.parse` accepts the eight Brainfuck commands, including nested loops, and returns `none` for unmatched brackets or unrecognized characters, including whitespace.

[Semantics.lean](Semantics.lean) defines the machine state and execution rules. The tape starts at zero, extends in both directions, and stores bytes that wrap modulo 256. The pointer starts at address zero. Input and output are lists of bytes. Reading from empty input leaves the state unchanged.

`Brainfuck.Eval p s t` means that program `p` can finish in state `t` when started in state `s`. Each proof of this relation describes a finite execution.

## Compiler

[Bytecode.lean](Bytecode.lean) defines the compiler target, a subset of RV64I with four decoded instructions: `addi`, `lbu`, `sb`, and `beq`. Its execution rules describe how each instruction updates the registers, byte-addressed memory, and program counter. You can check this file with `lake env lean Bytecode.lean`.

`Compiler.lean` is a work in progress. The goal is to compile Brainfuck programs without I/O to this instruction set and prove that the translation preserves their behavior.

## What the proofs say

| Program | Result proved in [Theorems.lean](Theorems.lean) |
| --- | --- |
| `+[]` | From the initial state, execution never finishes. The first increment sets the cell to one, and the empty loop leaves it there. |
| `+[+]` | From the initial state, execution terminates. The loop increments the cell until it wraps to zero. |
| `[+[+]]+` | From the initial state, execution skips the outer loop. The final tape contains one at address zero and zero everywhere else. |
| `[-]` | From any state, the loop terminates with the current cell at zero, the pointer at its original address, and all other cells unchanged. |

## Authorship

I wrote the parser and execution semantics and formulated the theorem statements. I also wrote the bytecode semantics. Codex wrote the proof scripts and assisted with other minor implementation details, which were the carefully reviewed.
