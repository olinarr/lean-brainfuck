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
  | out (rs : Register) -- custom output command; just for toying around. Not RISC-V. Needs fixing.
  deriving Repr -- makes it printable

abbrev Program := List Command

end Bytecode
