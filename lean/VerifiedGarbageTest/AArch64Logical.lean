module

import VerifiedGarbage.TCB.AArch64.Print
meta import VerifiedGarbage.TCB.AArch64.Print
import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
import VerifiedGarbage.Proof.Framework.AArch64.Inline
meta import VerifiedGarbage.Proof.Framework.AArch64.Inline

/-!
# AArch64 logical instructions with a rotated second register

Expected results below were produced by the corresponding AND/ORR/EOR/BIC
instruction in a Clang inline-assembly probe on an Apple M5 Max (macOS 27).
Each source has nonzero upper and lower halves, so the 32-bit results check
both truncation of the input and zero-extension of the destination. The
probes covered rotation zero, one, and the largest encodable amount.
These are instruction-semantic checks, not cryptographic known-answer vectors.

For AND (immediate), each case's fields `N`, `immr`, `imms` and its word are
those LLVM 18 gives for the immediate (`llvm-mc -triple=aarch64
-show-encoding` of `and x0, x1, #imm`), so each case checks that `decodeBitMask`
decodes the immediate LLVM encoded, and the result is the source AND that
immediate. The cases cover every element size (2 to 64 bits), rotations, and
the 58-bit mask of P-521's field arithmetic. All 8192 values of the three
fields were also compared with LLVM's disassembly once, by a script outside
the repository: the same 512 are invalid, and the others decode to the same
immediate.
-/

namespace VG.Test.AArch64Logical
open AArch64

def input : State where
  gpr r := if r = .x1 then 0x0123456789abcdef else
    if r = .x2 then 0xfedcba9876543210 else 0xdeadbeefdeadbeef
  sp := 0x1000
  c := true
  mem _ := 0
  rd := []
  wr := []

def run (i : Instr) : Option (BitVec 64) := (exec i input).map (·.gpr .x0)

#guard run (.logicRor .and .x .x0 .x1 .x2 0) == some 0x0000000000000000
#guard run (.logicRor .and .x .x0 .x1 .x2 1) == some 0x01224544092a0908
#guard run (.logicRor .and .x .x0 .x1 .x2 63) == some 0x0121452088a84421
#guard run (.logicRor .and .w .x0 .x1 .x2 0) == some 0x0000000000000000
#guard run (.logicRor .and .w .x0 .x1 .x2 1) == some 0x00000000092a0908
#guard run (.logicRor .and .w .x0 .x1 .x2 31) == some 0x0000000088a84420
#guard run (.logicRor .orr .x .x0 .x1 .x2 0) == some 0xffffffffffffffff
#guard run (.logicRor .orr .x .x0 .x1 .x2 1) == some 0x7f6f5d6fbbabddef
#guard run (.logicRor .orr .x .x0 .x1 .x2 63) == some 0xfdbb7577edabedef
#guard run (.logicRor .orr .w .x0 .x1 .x2 0) == some 0x00000000ffffffff
#guard run (.logicRor .orr .w .x0 .x1 .x2 1) == some 0x00000000bbabddef
#guard run (.logicRor .orr .w .x0 .x1 .x2 31) == some 0x00000000edabedef
#guard run (.logicRor .eor .x .x0 .x1 .x2 0) == some 0xffffffffffffffff
#guard run (.logicRor .eor .x .x0 .x1 .x2 1) == some 0x7e4d182bb281d4e7
#guard run (.logicRor .eor .x .x0 .x1 .x2 63) == some 0xfc9a30576503a9ce
#guard run (.logicRor .eor .w .x0 .x1 .x2 0) == some 0x00000000ffffffff
#guard run (.logicRor .eor .w .x0 .x1 .x2 1) == some 0x00000000b281d4e7
#guard run (.logicRor .eor .w .x0 .x1 .x2 31) == some 0x000000006503a9cf
#guard run (.bicRor .x .x0 .x1 .x2 0) == some 0x0123456789abcdef
#guard run (.bicRor .x .x0 .x1 .x2 1) == some 0x000100238081c4e7
#guard run (.bicRor .x .x0 .x1 .x2 63) == some 0x00020047010389ce
#guard run (.bicRor .w .x0 .x1 .x2 0) == some 0x0000000089abcdef
#guard run (.bicRor .w .x0 .x1 .x2 1) == some 0x000000008081c4e7
#guard run (.bicRor .w .x0 .x1 .x2 31) == some 0x00000000010389cf

-- Encodings outside the operand width are rejected, rather than masked.
#guard run (.logicRor .eor .w .x0 .x1 .x2 32) == none
#guard run (.logicRor .eor .x .x0 .x1 .x2 64) == none
#guard run (.bicRor .w .x0 .x1 .x2 32) == none
#guard run (.bicRor .x .x0 .x1 .x2 64) == none

-- Aliased destinations read the old sources before writing the result.
#guard (exec (.logicRor .eor .x .x1 .x1 .x2 1) input).map (·.gpr .x1) ==
  some 0x7e4d182bb281d4e7
#guard (exec (.bicRor .w .x2 .x1 .x2 31) input).map (·.gpr .x2) ==
  some 0x010389cf
#guard (exec (.bicRor .x .x1 .x1 .x1 0) input).map (·.gpr .x1) == some 0
#guard (exec (.logicRor .eor .x .x1 .x1 .x1 0) input).map (·.gpr .x1) == some 0

-- No flags or optional CPU features, and the framework recognizes writes.
#guard (exec (.logicRor .eor .x .x0 .x1 .x2 63) input).map (·.c) == some true
#guard (exec (.bicRor .x .x0 .x1 .x2 63) input).map (·.c) == some true
#guard Instr.requires (.logicRor .eor .x .x0 .x1 .x2 63) == []
#guard Instr.requires (.bicRor .x .x0 .x1 .x2 63) == []
#guard dstOf (.logicRor .eor .x .x0 .x1 .x2 63) == some .x0
#guard dstOf (.bicRor .x .x0 .x1 .x2 63) == some .x0

#guard Instr.asm (.logicRor .and .w .x0 .x1 .x2 0) == ["and w0, w1, w2, ror #0"]
#guard Instr.asm (.logicRor .orr .x .x0 .x1 .x2 1) == ["orr x0, x1, x2, ror #1"]
#guard Instr.asm (.logicRor .eor .x .x0 .x1 .x2 63) == ["eor x0, x1, x2, ror #63"]
#guard Instr.asm (.bicRor .w .x0 .x1 .x2 31) == ["bic w0, w1, w2, ror #31"]
#guard Instr.asm (.bicRor .x .x0 .x1 .x2 0) == ["bic x0, x1, x2, ror #0"]

-- The result is public exactly when both source operands are public.
#guard ((AArch64.Taint.step (AArch64.Taint.ofRegs [.x1, .x2])
  (.logicRor .eor .x .x0 .x1 .x2 63)).map (AArch64.Taint.pub · .x0)) == some true
#guard ((AArch64.Taint.step (AArch64.Taint.ofRegs [.x1])
  (.logicRor .eor .x .x0 .x1 .x2 63)).map (AArch64.Taint.pub · .x0)) == some false
#guard ((AArch64.Taint.step (AArch64.Taint.ofRegs [.x1, .x2])
  (.bicRor .x .x0 .x1 .x2 63)).map (AArch64.Taint.pub · .x0)) == some true
#guard ((AArch64.Taint.step (AArch64.Taint.ofRegs [.x2])
  (.bicRor .x .x0 .x1 .x2 63)).map (AArch64.Taint.pub · .x0)) == some false

-- AND (immediate), 64-bit: (N, immr, imms) and words from `llvm-mc`.
#guard run (.andImm .x0 .x1 1 0 57) == some 0x0123456789abcdef  -- #0x3ffffffffffffff
#guard run (.andImm .x0 .x1 0 0 60) == some 0x0101454501014545  -- #0x5555555555555555
#guard run (.andImm .x0 .x1 0 0 57) == some 0x0123012301230123  -- #0x3333333333333333
#guard run (.andImm .x0 .x1 0 0 51) == some 0x01030507090b0d0f  -- #0x0f0f0f0f0f0f0f0f
#guard run (.andImm .x0 .x1 0 0 39) == some 0x0023006700ab00ef  -- #0x00ff00ff00ff00ff
#guard run (.andImm .x0 .x1 0 0 15) == some 0x000045670000cdef  -- #0x0000ffff0000ffff
#guard run (.andImm .x0 .x1 1 0 31) == some 0x0000000089abcdef  -- #0xffffffff
#guard run (.andImm .x0 .x1 1 1 1) == some 0x0000000000000001   -- #0x8000000000000001
#guard run (.andImm .x0 .x1 1 63 62) == some 0x0123456789abcdee -- #0xfffffffffffffffe
#guard run (.andImm .x0 .x1 1 0 0) == some 0x0000000000000001   -- #0x1
#guard run (.andImm .x0 .x1 1 63 61) == some 0x0123456789abcdee -- #0x7ffffffffffffffe
#guard run (.andImm .x0 .x2 1 0 57) == some 0x02dcba9876543210
#guard run (.andImm .x0 .x2 0 0 60) == some 0x5454101054541010
#guard run (.andImm .x0 .x2 1 1 1) == some 0x8000000000000000
#guard run (.andImm .x0 .x2 1 63 61) == some 0x7edcba9876543210

#guard Instr.encode (.andImm .x0 .x1 1 0 57) == some [0x9240E420]
#guard Instr.encode (.andImm .x0 .x1 0 0 60) == some [0x9200F020]
#guard Instr.encode (.andImm .x0 .x1 0 0 57) == some [0x9200E420]
#guard Instr.encode (.andImm .x0 .x1 0 0 51) == some [0x9200CC20]
#guard Instr.encode (.andImm .x0 .x1 0 0 39) == some [0x92009C20]
#guard Instr.encode (.andImm .x0 .x1 0 0 15) == some [0x92003C20]
#guard Instr.encode (.andImm .x0 .x1 1 0 31) == some [0x92407C20]
#guard Instr.encode (.andImm .x0 .x1 1 1 1) == some [0x92410420]
#guard Instr.encode (.andImm .x0 .x1 1 63 62) == some [0x927FF820]
#guard Instr.encode (.andImm .x0 .x1 1 0 0) == some [0x92400020]
#guard Instr.encode (.andImm .x0 .x1 1 63 61) == some [0x927FF420]
#guard Instr.encode (.andImm .x9 .x30 1 0 57) == some [0x9240E7C9]
#guard Instr.encode (.andImm .x30 .x9 1 0 57) == some [0x9240E53E]

#guard Instr.asm (.andImm .x0 .x1 1 0 57) == ["and x0, x1, #0x3ffffffffffffff"]
#guard Instr.asm (.andImm .x0 .x1 1 1 1) == ["and x0, x1, #0x8000000000000001"]

-- Encodings `DecodeBitMasks` makes UNDEFINED, and fields out of range, fault
-- and do not encode: all ones (`imms AND levels == levels`), `len < 1`, and
-- `N`, `immr`, `imms` beyond their bits.
#guard run (.andImm .x0 .x1 1 0 63) == none
#guard run (.andImm .x0 .x1 0 0 61) == none
#guard run (.andImm .x0 .x1 0 0 62) == none
#guard run (.andImm .x0 .x1 0 0 63) == none
#guard run (.andImm .x0 .x1 2 0 0) == none
#guard run (.andImm .x0 .x1 1 64 0) == none
#guard run (.andImm .x0 .x1 1 0 64) == none
#guard Instr.encode (.andImm .x0 .x1 1 0 63) == none
#guard Instr.encode (.andImm .x0 .x1 0 0 63) == none
#guard Instr.encode (.andImm .x0 .x1 1 64 0) == none

-- Aliased operands, flags, features, writes.
#guard (exec (.andImm .x1 .x1 0 0 60) input).map (·.gpr .x1) == some 0x0101454501014545
#guard (exec (.andImm .x0 .x1 1 0 57) input).map (·.c) == some true
#guard Instr.requires (.andImm .x0 .x1 1 0 57) == []
#guard dstOf (.andImm .x0 .x1 1 0 57) == some .x0

-- The result is public exactly when the source register is.
#guard ((AArch64.Taint.step (AArch64.Taint.ofRegs [.x1])
  (.andImm .x0 .x1 1 0 57)).map (AArch64.Taint.pub · .x0)) == some true
#guard ((AArch64.Taint.step (AArch64.Taint.ofRegs [.x2])
  (.andImm .x0 .x1 1 0 57)).map (AArch64.Taint.pub · .x0)) == some false

end VG.Test.AArch64Logical
