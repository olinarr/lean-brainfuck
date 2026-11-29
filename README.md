# Brainfuck in Lean

This Lean 4 project defines a Brainfuck parser, execution semantics, and a RISC-V-based bytecode model. A compiler from Brainfuck to this bytecode is in progress. You can use them to state and prove theorems about Brainfuck programs. For example, `+[]` loops forever from the initial state, and `[-]` clears the current cell while preserving every other cell.

## Build it

With Lean's toolchain manager (elan) installed, run this command from the repository root to check all Lean modules, including the bytecode model and the proofs.

```sh
lake build
```

[Brainfuck/Syntax.lean](Brainfuck/Syntax.lean) defines the syntax tree and parser. `Brainfuck.parse` accepts the eight Brainfuck commands, including nested loops, and returns `none` for unmatched brackets or unrecognized characters, including whitespace.

[Brainfuck/Semantics.lean](Brainfuck/Semantics.lean) defines the machine state and execution rules. The tape starts at zero, extends in both directions, and stores bytes that wrap modulo 256. The pointer starts at address zero. Input and output are lists of bytes. Reading from empty input leaves the state unchanged.

`Brainfuck.Eval p s t` means that program `p` can finish in state `t` when started in state `s`. Each proof of this relation describes a finite execution.

## Compiler

[Bytecode/Syntax.lean](Bytecode/Syntax.lean) defines four decoded RV64I instructions (`addi`, `lbu`, `sb`, and `beq`) and a simplified `ecall` instruction for one-byte reads from stdin and writes to stdout. [Bytecode/Semantics.lean](Bytecode/Semantics.lean) defines their execution rules.

[Bytecode/Theorems.lean](Bytecode/Theorems.lean) proves that Brainfuck `.` and the bytecode generated for it both terminate from their respective initial states and emit a single zero byte through the modeled output semantics.

[Compiler.lean](Compiler.lean) is a work in progress. The goal is to translate Brainfuck programs into bytecode and prove that the translation preserves their behavior.

### Current compiler assumptions

- Input is a list of available bytes. Empty stdin represents EOF and leaves the current cell unchanged. The model assumes reads and writes complete without blocking or syscall errors.
- Each compiled loop body contains at most 1,021 bytecode instructions, including any nested loops. Beyond this limit the forward branch displacement overflows and the jump can land at the wrong address.
- Distinct Brainfuck tape positions visited during a run must map to distinct 64-bit addresses. The source pointer is an integer and the target address is its value modulo 2⁶⁴, so positions separated by 2⁶⁴ cells would alias.

## What the proofs say

| Program | Result proved in [Brainfuck/Theorems.lean](Brainfuck/Theorems.lean) |
| --- | --- |
| `+[]` | From the initial state, execution never finishes. The first increment sets the cell to one, and the empty loop leaves it there. |
| `+[+]` | From the initial state, execution terminates. The loop increments the cell until it wraps to zero. |
| `[+[+]]+` | From the initial state, execution skips the outer loop. The final tape contains one at address zero and zero everywhere else. |
| `[-]` | From any state, the loop terminates with the current cell at zero, the pointer at its original address, and all other cells unchanged. |

## TODO

- [ ] Write down the modelling choices, assumptions and trust boundaries.
- [ ] Check that generated loop branches fit the signed 12-bit RISC-V branch displacement, and report when they do not.
- [ ] Prove that successfully compiled programs preserve termination and produce the same output as their Brainfuck source under the stated tape bounds.

## Authorship

I wrote most of the code myself, with occasional guidance from Codex. For the theorems, I formulated the statements independently and asked Codex to develop the corresponding proofs. The Brainfuck formalization and compiler implementation were written almost entirely by hand, with minimal AI assistance for guidance and debugging. I relied more heavily on Codex for the RISC-V formalisation, primarily to understand the intended semantics of the instruction set and double-check the correctness of my implementation. I take responsibility for the code myself.
