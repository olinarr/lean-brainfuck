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
  | ecall -- only printing supported; assumes that registers 17, 10 and 12 are 64, 1 and 1 respectively. 64 is the system call, 1 is the std output, and 1 says "one byte".
  deriving Repr -- makes it printable

abbrev Program := List Command

end Bytecode
