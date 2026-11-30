# Brainfuck in Lean

This Lean 4 project formalises Brainfuck and a small RV64I bytecode model. It includes a parser, two compilers, and proofs that compilation preserves normal termination and output for a restricted-but-realistic class of Brainfuck programs.

## Build it

With Lean's toolchain manager (elan) installed, run this command from the repository root to build all modules under `Brainfuck/`, `Bytecode/`, `DirectCompiler/`, and `Compiler/`.

```sh
lake build
```

[Brainfuck/Syntax.lean](Brainfuck/Syntax.lean) defines the syntax tree and parser. `Brainfuck.parse` accepts the eight Brainfuck commands, including nested loops, and returns `none` for unmatched bracket. Unrecognised characters (including whitespaces) are ignored.

[Brainfuck/Semantics.lean](Brainfuck/Semantics.lean) defines the machine state and execution rules. The tape starts at zero, extends endlessly in both directions, and stores bytes that wrap modulo 256. The pointer starts at address zero. Input and output are lists of bytes. Reading from empty input leaves the state unchanged.

`Brainfuck.Eval p s t` describes a finite execution of program `p` from state `s` to state `t`. `Brainfuck.SafeEval` additionally requires the tape pointer to stay within the signed 64-bit range (-2^63 through 2^63-1) throughout the execution.

[Brainfuck/Theorems.lean](Brainfuck/Theorems.lean) contains some example theorems one might want to prove about brainfuck programs:

| Program | Result proved in [Brainfuck/Theorems.lean](Brainfuck/Theorems.lean) | Intuition |
| --- | --- | --- |
| `+[]` | From the initial state, execution never finishes. | The first increment sets the cell to one, so we enter the loop, but we never exit from there. |
| `+[+]` | From the initial state, execution terminates. | The loop increments the cell until it wraps to zero. |
| `[+[+]]+` | From the initial state, execution skips the outer loop and terminates. | Since initially the pointed value in the tape is zero, we never enter the loop. (The final tape contains one at address zero and zero everywhere else.) |
| `[-]` | From any state, the loop terminates with the current cell at zero, the pointer at its original address, and all other cells unchanged. | The current cell is decreased until it reaches zero. |

## Compiler

[Bytecode/Syntax.lean](Bytecode/Syntax.lean) defines four decoded RV64I instructions (`addi`, `lbu`, `sb`, and `beq`). It also defines a simplified `ecall` instruction, supporting only one-byte reads and writes from stdin and stdout (respectively). [Bytecode/Semantics.lean](Bytecode/Semantics.lean) defines their execution rules.

[DirectCompiler/Compiler.lean](DirectCompiler/Compiler.lean) defines `direct_compile`, which translates Brainfuck directly to bytecode without optimisations.

[Compiler/Compiler.lean](Compiler/Compiler.lean) defines `compile`, which slightly optimises the resulting bytecode. It merges adjacent `+` and `-` commands (for example, `+++---+++` becomes a single addition of 3), and similarly for adjacent `>` and `<` commands. It then compiles the result to bytecode.

[DirectCompiler/Theorems.lean](DirectCompiler/Theorems.lean) contains `direct_compile_restrictedCorrectness` (for the unoptimised compiler), and [Compiler/Theorems.lean](Compiler/Theorems.lean) contains `restrictedCorrectness` (for the optimised compiler). Both theorems state that, for any input byte list and every "safe" Brainfuck program `p`, the corresponding compiled bytecode produces the same output bytes as `p`. Here, "safe" means that (1) the source program only ever visits tape positions from -2^63 to 2^63-1 (since the bytecode model assumes a tape pointer stored in a 64-bits register) and that (2) the compiled code has at most 1,023 instructions (since forward jumps of more than 1,023 instructions cannot be represented in the bytecode's signed 12-bit branch offset, which counts halfwords).

### Current compiler assumptions

- Both initial states start with a zeroed tape and the tape pointer at zero. Input is a list of available bytes. Empty stdin leaves the current cell unchanged. The model assumes reads and writes complete without blocking or syscall errors.
- The whole-program bound in both theorems ensures that every loop branch fits the signed 12-bit halfword offset used by the bytecode model. Both compilers compute offsets modulo 2^12, so a loop body longer than 1,021 instructions can produce an incorrect forward branch.
- Both proofs use the signed interpretation of each 64-bit target address to match it to a Brainfuck tape position. The `SafeEval` bounds ensure this mapping preserves every position visited by the source execution.

## TODO

- [ ] Write down the modelling choices, assumptions and trust boundaries.
- [ ] Check each generated loop branch offset and report out-of-range offsets during compilation.
- [ ] Extend the correctness proofs to programs beyond the current whole-program bound whose branch offsets fit.

## Authorship

### Code

I wrote most of the code myself, with occasional guidance from Codex. In particular, the Brainfuck formalisation and compilers implementation were written almost essentially by hand, with minimal AI assistance for guidance and debugging. I relied slightly more on Codex for the RISC-V formalisation, primarily to understand the intended semantics of the instruction set and double-check the correctness of my implementation against the low-level memory details. Nonetheless, I take responsibility for the code myself, and have checked everything carefully.

### Theorems

I formulated the statements entirely by hand, but asked Codex to develop the corresponding proofs.
