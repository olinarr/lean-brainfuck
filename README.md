# Brainfuck in Lean

This Lean 4 project formalises Brainfuck and a small RV64I bytecode model. It includes a parser and two compilers.

For each compiler, we have a theorem stating that if a Brainfuck program terminates on a given input and its tape pointer stays always within the signed 64-bit range, and the compiled code has at most 1,023 instructions, then the bytecode terminates normally in the model and produces the same output bytes. (We explain these assumptions below!)

## Build it

With Lean's toolchain manager (elan) installed, run this command from the repository root to build all modules under `Brainfuck/`, `Bytecode/`, `DirectCompiler/`, and `OptimisedCompiler/`.

```sh
lake build
```

For example, the direct compiler translates `+++---+++` into 27 instructions. The optimised compiler needs only three. It loads the current byte, adds 3 and stores the result.

Both compiler correctness proofs depend on three standard Lean axioms (`propext`, `Classical.choice` and `Quot.sound`). After building, you can check the axioms for yourself with this command.

```sh
lake env lean --stdin <<'EOF'
import DirectCompiler.Theorems
import OptimisedCompiler.Theorems

#print axioms direct_compile_restrictedCorrectness
#print axioms restrictedCorrectness
EOF
```

## Brainfuck

[Brainfuck/Syntax.lean](Brainfuck/Syntax.lean) defines the syntax tree and parser. `Brainfuck.parse` accepts the eight Brainfuck commands, including nested loops, and returns an error for an unmatched bracket. Unrecognised characters (including whitespace) are ignored.

[Brainfuck/Semantics.lean](Brainfuck/Semantics.lean) defines the machine state and execution rules. The tape is initialised as zero everywhere, extends endlessly in both directions, and stores bytes that wrap modulo 256. The pointer starts at address zero. Input and output are lists of bytes. Reading from empty input leaves the state unchanged.

`Brainfuck.Eval p s t` describes a finite execution of program `p` from state `s` to state `t`. `Brainfuck.SafeEval` additionally requires the tape pointer to stay within the signed 64-bit range (-2^63 through 2^63-1) throughout the execution.

[Brainfuck/Theorems.lean](Brainfuck/Theorems.lean) contains some example theorems one might want to prove about Brainfuck programs.

| Program | Result proved in [Brainfuck/Theorems.lean](Brainfuck/Theorems.lean) | Intuition |
| --- | --- | --- |
| `+[]` | From the initial state, execution never finishes. | The first increment sets the cell to one, so we enter the loop, but we never exit from there. |
| `+[+]` | From the initial state, execution terminates. | The loop increments the cell until it wraps to zero. |
| `[+[+]]+` | From the initial state, execution skips the outer loop and terminates. | Since initially the pointed value in the tape is zero, we never enter the loop. (The final tape contains one at address zero and zero everywhere else.) |
| `[-]` | From any state, the loop terminates with the current cell at zero, the pointer at its original address, and all other cells unchanged. | The current cell is decreased until it reaches zero. |

## Compilers

[Bytecode/Syntax.lean](Bytecode/Syntax.lean) defines four decoded RV64I instructions (`addi`, `lbu`, `sb`, and `beq`). It also defines a simplified `ecall` instruction, supporting only one-byte reads and writes from stdin and stdout (respectively). [Bytecode/Semantics.lean](Bytecode/Semantics.lean) defines their execution rules.

[DirectCompiler/Compiler.lean](DirectCompiler/Compiler.lean) defines `direct_compile`, which translates Brainfuck directly to bytecode without optimisations.

[OptimisedCompiler/Compiler.lean](OptimisedCompiler/Compiler.lean) defines `compile`, which slightly optimises the resulting bytecode. It merges adjacent `+` and `-` commands, and similarly for adjacent `>` and `<` commands. It then compiles the result to bytecode.

[DirectCompiler/Theorems.lean](DirectCompiler/Theorems.lean) contains `direct_compile_restrictedCorrectness` (for the unoptimised compiler), and [OptimisedCompiler/Theorems.lean](OptimisedCompiler/Theorems.lean) contains `restrictedCorrectness` (for the optimised compiler). Both theorems state that, for any input byte list and every "safe" Brainfuck program `p`, the corresponding compiled bytecode produces the same output bytes as `p`. Here, "safe" means that (1) the source program only ever visits tape positions from -2^63 to 2^63-1 (since the bytecode model assumes a tape pointer stored in a 64-bits register) and that (2) the compiled code has at most 1,023 instructions (since forward jumps of more than 1,023 instructions cannot be represented in the bytecode's signed 12-bit branch offset, which counts halfwords).

### Current compiler assumptions

- In both models (brainfuck and bytecode) the tape pointer starts at zero and every cell contains zero. I assume the input is available from the start as a list of bytes, and that reads and writes never block or fail. If we run out of input, executing `,` leaves the current cell as it is.
- The Brainfuck pointer can move as far left or right as we like. In the bytecode, I use a 64-bit register for the pointer and read its value as a signed integer (so moving left from zero takes us to -1). (This is why the proofs require the Brainfuck pointer to stay between -2^63 and 2^63-1.)
- To skip a loop, we need to jump from its opening test to the instruction after the loop. If the body takes more than 1,021 instructions, that jump is too far. Both compilers still produce bytecode, but the jump goes to the wrong place. The limit of 1,023 instructions in the theorem(s) on the whole program rules this out.

## Future work

- Handle longer programs, or at least have both compilers report an error if a loop needs to jump too far.
- Remove the 1,023-instruction limit from the theorems and check the distance of each loop jump instead. (For example, a long program with no loops needs no jumps at all.)

## Authorship

I wrote the Brainfuck formalisation and both compilers myself, with occasional guidance from Codex (for example, in termination proofs). I relied on it a little more for the RISC-V formalisation, particularly to double-check the memory and bit-vector semantics. I formulated the main theorem statements by hand and asked Codex to develop the corresponding proofs autonomously.
