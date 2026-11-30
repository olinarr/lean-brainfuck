# Brainfuck in Lean

This Lean 4 project formalizes Brainfuck and a small RV64I bytecode model. It includes a parser, a compiler, and a proof that compilation preserves normal termination and output for a restricted class of Brainfuck executions.

## Build it

With Lean's toolchain manager (elan) installed, run this command from the repository root to build all modules under `Brainfuck/`, `Bytecode/`, and `Compiler/`.

```sh
lake build
```

[Brainfuck/Syntax.lean](Brainfuck/Syntax.lean) defines the syntax tree and parser. `Brainfuck.parse` accepts the eight Brainfuck commands, including nested loops, and returns `none` for unmatched brackets or unrecognized characters, including whitespace.

[Brainfuck/Semantics.lean](Brainfuck/Semantics.lean) defines the machine state and execution rules. The tape starts at zero, extends in both directions, and stores bytes that wrap modulo 256. The pointer starts at address zero. Input and output are lists of bytes. Reading from empty input leaves the state unchanged.

`Brainfuck.Eval p s t` describes a finite execution of program `p` from state `s` to state `t`. `Brainfuck.SafeEval` additionally requires the tape pointer to stay within the signed 64-bit range (−2⁶³ through 2⁶³ − 1) throughout the execution.

## What the proofs say

| Program | Result proved in [Brainfuck/Theorems.lean](Brainfuck/Theorems.lean) |
| --- | --- |
| `+[]` | From the initial state, execution never finishes. The first increment sets the cell to one, and the empty loop leaves it there. |
| `+[+]` | From the initial state, execution terminates. The loop increments the cell until it wraps to zero. |
| `[+[+]]+` | From the initial state, execution skips the outer loop. The final tape contains one at address zero and zero everywhere else. |
| `[-]` | From any state, the loop terminates with the current cell at zero, the pointer at its original address, and all other cells unchanged. |

## Compiler

[Bytecode/Syntax.lean](Bytecode/Syntax.lean) defines four decoded RV64I instructions (`addi`, `lbu`, `sb`, and `beq`) and a simplified `ecall` instruction for one-byte reads from stdin and writes to stdout. [Bytecode/Semantics.lean](Bytecode/Semantics.lean) defines their execution rules.

[Compiler/Compiler.lean](Compiler/Compiler.lean) defines `compile`, which translates a Brainfuck syntax tree into a list of decoded bytecode instructions.

[Compiler/Theorems.lean](Compiler/Theorems.lean) proves `restrictedCorrectness`. For any input byte list, if a Brainfuck program terminates from the corresponding initial state under `SafeEval` and its compiled code has at most 1,023 instructions, the bytecode terminates normally from its corresponding initial state and produces the same output bytes. The same module contains `Bytecode.compiledDotMatchesOutput`, which proves that `.` and its compiled bytecode both terminate with matching output from their respective initial states.

### Current compiler assumptions

- Both initial states start with a zeroed tape and the tape pointer at zero. Input is a list of available bytes. Empty stdin represents EOF and leaves the current cell unchanged. The model assumes reads and writes complete without blocking or syscall errors.
- The theorem's whole-program bound ensures that every loop branch fits the signed 12-bit halfword offset used by the bytecode model. The compiler computes offsets modulo 2¹², so a loop body longer than 1,021 instructions can produce an incorrect forward branch.
- The proof uses the signed interpretation of each 64-bit target address to match it to a Brainfuck tape position. The `SafeEval` bounds ensure this mapping preserves every position visited by the source execution.

## TODO

- [ ] Write down the modelling choices, assumptions and trust boundaries.
- [ ] Check each generated loop branch offset and report out-of-range offsets during compilation.
- [ ] Extend the correctness proof to programs beyond the current whole-program bound whose branch offsets fit.

## Authorship

I wrote most of the code myself, with occasional guidance from Codex. For the theorems, I formulated the statements independently and asked Codex to develop the corresponding proofs. The Brainfuck formalization and compiler implementation were written almost entirely by hand, with minimal AI assistance for guidance and debugging. I relied more heavily on Codex for the RISC-V formalisation, primarily to understand the intended semantics of the instruction set and double-check the correctness of my implementation. I take responsibility for the code myself.
