module

import VerifiedGarbage.TCB.AArch64.Print
meta import VerifiedGarbage.TCB.AArch64.Print
import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
meta import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved

/-!
# AArch64 CMP, SUBS and TST (immediate), MOV, and halfword and unscaled loads

Expected results of the cases that name no other source were produced by the
model's machine code for them on an Arm Neoverse-N1 (r3p1, in a virtual
machine), which ran each instruction with the registers (but `x18` and `sp`),
the flags and a buffer of memory set beforehand and read back after it: NZCV is
written as a nibble (N in bit 3, V in bit 0), and byte `k` of the buffer starts
as the low byte of `37 * k + 11`. LLVM 19's and GNU binutils 2.44's
disassemblers read that machine code as the printed instruction. These are
instruction-semantic checks, not cryptographic known-answer vectors.
-/

namespace VG.Test.AArch64CmpMovHalf
open AArch64

/-- The address of the buffer. -/
def base : BitVec 64 := 0x10000000000

def input (f : Nat) (g : List (Reg × BitVec 64)) : State where
  gpr r := (g.lookup r).getD 0xdeadbeefdeadbeef
  sp := 0x1000
  nf := f.testBit 3
  zf := f.testBit 2
  c := f.testBit 1
  vf := f.testBit 0
  mem a := BitVec.ofNat 8 ((a - base).toNat * 37 + 11)
  rd := []
  wr := [⟨base, 65536⟩]

def nzcv (s : State) : Nat :=
  8 * s.nf.toNat + 4 * s.zf.toNat + 2 * s.c.toNat + s.vf.toNat

/-- The flags after `i`, if it changed no register of `g`. -/
def flags (f : Nat) (g : List (Reg × BitVec 64)) (i : Instr) : Option Nat :=
  (exec i (input f g)).bind fun s => if g.all fun (r, v) => s.gpr r == v then some (nzcv s) else none

def run (f : Nat) (g : List (Reg × BitVec 64)) (i : Instr) (d : Reg) : Option (BitVec 64 × Nat) :=
  (exec i (input f g)).map fun s => (s.gpr d, nzcv s)

/-- `d` after a load whose base register `n` is at offset `off` of the buffer. -/
def load (off : BitVec 64) (n : Reg) (i : Instr) (d : Reg) : Option (BitVec 64) :=
  (exec i (input 0 [(n, base + off)])).map (·.gpr d)

def loadq (off : BitVec 64) (n : Reg) (i : Instr) (d : VReg) : Option (BitVec 128) :=
  (exec i (input 0 [(n, base + off)])).map (·.v d)

/-- The bytes at offsets `e` and `e + 1` of the buffer after a store, and
whether the four bytes on either side of them are as they were. -/
def store (off : BitVec 64) (n : Reg) (t : Reg × BitVec 64) (i : Instr) (e : BitVec 64) :
    Option (BitVec 8 × BitVec 8 × Bool) :=
  let s := input 0 [(n, base + off), t]
  (exec i s).map fun s' => (s'.mem (base + e), s'.mem (base + e + 1),
    [-4, -3, -2, -1, 2, 3, 4, 5].all fun k => s'.mem (base + e + k) == s.mem (base + e + k))

/-! ## `tst xn, #imm`, `cmp xn, xm`, `cmp xn, #imm` -/

#guard flags 0x4 [(.x5, 0xffffffc0ffffffc0)] (.tstImm .x5 0 0 5) == some 0x4
#guard flags 0x0 [(.x5, 0xb0ac4e656581a974)] (.tstImm .x5 0 0 5) == some 0x0
#guard flags 0x9 [(.x17, 0xfffc0000fffc0000)] (.tstImm .x17 0 0 17) == some 0x4
#guard flags 0x8 [(.x20, 0xd33ad130c457734f)] (.tstImm .x20 0 0 19) == some 0x0
#guard flags 0xc [(.x28, 0x9eb29aa9878e3b63)] (.tstImm .x28 0 2 43) == some 0x8
#guard flags 0x9 [(.x11, 0x3333333333333333)] (.tstImm .x11 0 2 57) == some 0x4
#guard flags 0x9 [(.x30, 0xbff9dfbed1bcc4b6)] (.tstImm .x30 0 3 8) == some 0x8
#guard flags 0x7 [(.x21, 0x65b9a474a3ab8395)] (.tstImm .x21 0 3 29) == some 0x0
#guard flags 0x5 [(.x25, 0xcff81ff97316a094)] (.tstImm .x25 0 3 33) == some 0x0
#guard flags 0xc [(.x10, 0xf07ff07ff07ff07f)] (.tstImm .x10 0 4 42) == some 0x8
#guard flags 0x8 [(.x25, 0x3ffff8003ffff80)] (.tstImm .x25 0 6 12) == some 0x4
#guard flags 0x0 [(.x26, 0x3ffff0003ffff00)] (.tstImm .x26 0 6 13) == some 0x4
#guard flags 0x7 [(.x19, 0x7d8351f6f12becfb)] (.tstImm .x19 0 7 29) == some 0x0
#guard flags 0x7 [(.x5, 0x915ed9395b4b32db)] (.tstImm .x5 0 8 9) == some 0x8
#guard flags 0x5 [(.x6, 0x8d09c3207af75f3a)] (.tstImm .x6 0 8 10) == some 0x8
#guard flags 0x6 [(.x0, 0xfffffffffffffffa), (.x2, 0xfffffffffffffffa)] (.cmp .x0 .x2) == some 0x6
#guard flags 0x4 [(.x0, 0x71c7be9072714e42), (.x6, 0x0)] (.cmp .x0 .x6) == some 0x2
#guard flags 0x4 [(.x0, 0x5), (.x6, 0x94bfa5e00e2377ed)] (.cmp .x0 .x6) == some 0x0
#guard flags 0xe [(.x0, 0x7a8b5178a06a6349), (.x7, 0x7fffffffffffffff)] (.cmp .x0 .x7) == some 0x8
#guard flags 0x2 [(.x0, 0xb0abb5b2a5c5a104), (.x10, 0x4)] (.cmp .x0 .x10) == some 0xa
#guard flags 0xc [(.x0, 0xb5c9883102210acb), (.x13, 0xeae3746072dead92)] (.cmp .x0 .x13) == some 0x8
#guard flags 0x3 [(.x0, 0xaf05ff3ce30d6969), (.x14, 0xa2b6c1ad16f01024)] (.cmp .x0 .x14) == some 0x2
#guard flags 0xb [(.x0, 0x6), (.x23, 0xcf19ff20dc20efc2)] (.cmp .x0 .x23) == some 0x0
#guard flags 0xc [(.x1, 0xdc828735de1c7f58), (.x10, 0x706a355fe588bdb1)] (.cmp .x1 .x10) == some 0x3
#guard flags 0xd [(.x2, 0x5), (.x0, 0x8000000000000001)] (.cmp .x2 .x0) == some 0x9
#guard flags 0x6 [(.x2, 0xd5f37b77ee201d7f), (.x6, 0x660776213f3e101d)] (.cmp .x2 .x6) == some 0x3
#guard flags 0xd [(.x3, 0x65393951ce6df936), (.x6, 0xc91a758c2db3f298)] (.cmp .x3 .x6) == some 0x9
#guard flags 0x5 [(.x3, 0x7fffffff), (.x14, 0x7fffffff)] (.cmp .x3 .x14) == some 0x6
#guard flags 0xe [(.x3, 0xd81f52d16db12d60), (.x19, 0x6)] (.cmp .x3 .x19) == some 0xa
#guard flags 0x3 [(.x1, 0xd6dac8a9c2404524)] (.cmpImm .x1 1) == some 0xa
#guard flags 0xc [(.x3, 0x7dadbecbede87d4f)] (.cmpImm .x3 3) == some 0x2
#guard flags 0xc [(.x3, 0xffffffff)] (.cmpImm .x3 3) == some 0x2
#guard flags 0x3 [(.x4, 0x6313ee6128afe449)] (.cmpImm .x4 4) == some 0x2
#guard flags 0x7 [(.x11, 0xd3a42e11b9378931)] (.cmpImm .x11 11) == some 0xa
#guard flags 0x8 [(.x11, 0xd73e873fc0deafe9)] (.cmpImm .x11 11) == some 0xa
#guard flags 0x7 [(.x20, 0xa9)] (.cmpImm .x20 169) == some 0x6
#guard flags 0x0 [(.x15, 0xfe)] (.cmpImm .x15 255) == some 0x8
#guard flags 0xc [(.x4, 0x8000000000000001)] (.cmpImm .x4 364) == some 0x3
#guard flags 0x1 [(.x4, 0x2f2)] (.cmpImm .x4 754) == some 0x6
#guard flags 0x7 [(.x27, 0x326)] (.cmpImm .x27 806) == some 0x6
#guard flags 0x3 [(.x5, 0x34c)] (.cmpImm .x5 845) == some 0x8
#guard flags 0xd [(.x9, 0x4b8)] (.cmpImm .x9 1209) == some 0x8
#guard flags 0xe [(.x24, 0x8000000000000000)] (.cmpImm .x24 1313) == some 0x3
#guard flags 0xa [(.x20, 0x8000000000000001)] (.cmpImm .x20 2899) == some 0x3

/-! ## `subs xd, xn, #imm` -/

#guard run 0xb [(.x0, 0xa9c7444b0190f3c5)] (.subsImm .x0 .x0 0) .x0 == some (0xa9c7444b0190f3c5, 0xa)
#guard run 0xd [(.x14, 0x80000000)] (.subsImm .x0 .x14 2) .x0 == some (0x7ffffffe, 0x2)
#guard run 0xb [(.x29, 0x7353a03e15a17aae)] (.subsImm .x1 .x29 4) .x1 == some (0x7353a03e15a17aaa, 0x2)
#guard run 0xc [(.x5, 0x5)] (.subsImm .x1 .x5 5) .x1 == some (0x0, 0x6)
#guard run 0x3 [(.x27, 0xfac3c0d293d436c0)] (.subsImm .x2 .x27 8) .x2 == some (0xfac3c0d293d436b8, 0xa)
#guard run 0x0 [(.x27, 0xfa08708a5dafe132)] (.subsImm .x2 .x27 8) .x2 == some (0xfa08708a5dafe12a, 0xa)
#guard run 0x1 [(.x15, 0x7fffffffffffffff)] (.subsImm .x5 .x15 15) .x5 == some (0x7ffffffffffffff0, 0x2)
#guard run 0xc [(.x2, 0x1)] (.subsImm .x8 .x2 26) .x8 == some (0xffffffffffffffe7, 0x8)
#guard run 0x3 [(.x0, 0x8000000000000000)] (.subsImm .x10 .x0 30) .x10 == some (0x7fffffffffffffe2, 0x3)
#guard run 0xa [(.x0, 0x1e)] (.subsImm .x10 .x0 30) .x10 == some (0x0, 0x6)
#guard run 0x8 [(.x7, 0x1)] (.subsImm .x10 .x7 31) .x10 == some (0xffffffffffffffe2, 0x8)
#guard run 0xf [(.x14, 0x8000000000000000)] (.subsImm .x10 .x14 32) .x10 == some (0x7fffffffffffffe0, 0x3)
#guard run 0x7 [(.x16, 0x1)] (.subsImm .x9 .x16 208) .x9 == some (0xffffffffffffff31, 0x8)
#guard run 0xe [(.x25, 0x138)] (.subsImm .x14 .x25 312) .x14 == some (0x0, 0x6)
#guard run 0xb [(.x30, 0x8000000000000001)] (.subsImm .x15 .x30 767) .x15 == some (0x7ffffffffffffd02, 0x3)

/-! ## `mov xd, xn`, `mov xd, xzr`, `mov xd, #imm` -/

#guard run 0xf [(.x21, 0xce193e5aefadfa59)] (.mov .x0 .x21) .x0 == some (0xce193e5aefadfa59, 0xf)
#guard run 0x0 [(.x29, 0x7fffffff)] (.mov .x5 .x29) .x5 == some (0x7fffffff, 0x0)
#guard run 0x4 [(.x30, 0xc52ac29434deefea)] (.mov .x19 .x30) .x19 == some (0xc52ac29434deefea, 0x4)
#guard run 0xa [(.x19, 0x4)] (.mov .x23 .x19) .x23 == some (0x4, 0xa)
#guard run 0x2 [(.x14, 0xfffffffffffffffa)] (.mov .x28 .x14) .x28 == some (0xfffffffffffffffa, 0x2)
#guard run 0xb [(.x3, 0x6cb46c195f1e1ef8)] (.movZr .x3) .x3 == some (0x0, 0xb)
#guard run 0xe [(.x10, 0x5)] (.movZr .x10) .x10 == some (0x0, 0xe)
#guard run 0x9 [(.x30, 0x1)] (.movZr .x30) .x30 == some (0x0, 0x9)
#guard run 0x1 [] (.movBitmask .x23 0 0 32) .x23 == some (0x1000100010001, 0x1)
#guard run 0x3 [] (.movBitmask .x19 0 0 48) .x19 == some (0x101010101010101, 0x3)
#guard run 0xd [] (.movBitmask .x27 0 18 28) .x27 == some (0xffffc7ffffffc7ff, 0xd)
#guard run 0xc [] (.movBitmask .x13 0 31 12) .x13 == some (0x3ffe00003ffe, 0xc)
#guard run 0xb [] (.movBitmask .x16 0 33 53) .x16 == some (0x9f9f9f9f9f9f9f9f, 0xb)
#guard run 0xa [] (.movBitmask .x0 0 45 45) .x0 == some (0xfff9fff9fff9fff9, 0xa)
#guard run 0xd [] (.movBitmask .x23 1 8 4) .x23 == some (0x1f00000000000000, 0xd)
#guard run 0x0 [] (.movBitmask .x1 1 15 56) .x1 == some (0xfffe03ffffffffff, 0x0)
#guard run 0x0 [] (.movBitmask .x21 1 21 19) .x21 == some (0x7ffff80000000000, 0x0)
#guard run 0x1 [] (.movBitmask .x24 1 31 2) .x24 == some (0xe00000000, 0x1)
#guard run 0x9 [] (.movBitmask .x6 1 42 24) .x6 == some (0x7fffffc00000, 0x9)
#guard run 0x1 [] (.movBitmask .x13 1 52 21) .x13 == some (0x3fffff000, 0x1)
#guard run 0xd [] (.movBitmask .x5 1 55 20) .x5 == some (0x3ffffe00, 0xd)
#guard run 0xc [] (.movBitmask .x29 1 58 0) .x29 == some (0x40, 0xc)
#guard run 0xc [] (.movBitmask .x30 1 59 0) .x30 == some (0x20, 0xc)

/-! ## `ldrh`, `strh`, `ldurh` and `ldur qt` -/

#guard load 0xd82e .x7 (.ldrh .x17 .x7 1274) .x17 == some 0xf8d3
#guard load 0x849c .x1 (.ldrh .x11 .x1 3302) .x11 == some 0xfad5
#guard load 0xb23c .x28 (.ldrh .x28 .x28 3354) .x28 == some 0x9e79
#guard load 0x215c .x9 (.ldrh .x9 .x9 7098) .x9 == some 0x5e39
#guard load 0xc25d .x15 (.ldrh .x15 .x15 8190) .x15 == some 0x5732
#guard load 0x2946 .x15 (.ldrh .x15 .x15 8190) .x15 == some 0x4df
#guard load 0xa19 .x15 (.ldrh .x15 .x15 8190) .x15 == some 0x835e
#guard load 0x1cc6 .x15 (.ldrh .x15 .x15 8190) .x15 == some 0x845f
#guard store 0x249e .x23 (.x21, 0x5) (.strh .x21 .x23 44) 0x24ca == some (0x5, 0x0, true)
#guard store 0xd02c .x2 (.x10, 0x78194f175d506651) (.strh .x10 .x2 64) 0xd06c == some (0x51, 0x66, true)
#guard store 0x460 .x6 (.x0, 0xe93f1d73a5e4f017) (.strh .x0 .x6 312) 0x598 == some (0x17, 0xf0, true)
#guard store 0x6ac8 .x22 (.x15, 0x90406717cdec5643) (.strh .x15 .x22 702) 0x6d86 == some (0x43, 0x56, true)
#guard store 0x1165 .x16 (.x21, 0x1) (.strh .x21 .x16 3692) 0x1fd1 == some (0x1, 0x0, true)
#guard load 0xd9fd .x26 (.ldurh .x26 .x26 (85)) .x26 == some 0xae5
#guard load 0x2136 .x26 (.ldurh .x26 .x26 (115)) .x26 == some 0x9d78
#guard load 0xd4c6 .x22 (.ldurh .x28 .x22 (201)) .x28 == some 0xdbb6
#guard load 0xba87 .x15 (.ldurh .x15 .x15 (255)) .x15 == some 0x8e69
#guard load 0xb1ce .x16 (.ldurh .x23 .x16 (-256)) .x23 == some 0xf6d1
#guard load 0x76b5 .x13 (.ldurh .x1 .x13 (-229)) .x1 == some 0x401b
#guard load 0x1e37 .x19 (.ldurh .x6 .x19 (-194)) .x6 == some 0x19f4
#guard load 0x74a8 .x4 (.ldurh .x29 .x4 (-178)) .x29 == some 0xbe99
#guard load 0x24c5 .x12 (.ldurh .x25 .x12 (-20)) .x25 == some 0xc5a0
#guard load 0x6695 .x1 (.ldurh .x7 .x1 (-1)) .x7 == some 0x946f
#guard loadq 0x99fb .x24 (.ldurq .v9 .x24 (53)) .v9 == some 0x2601dcb7926d4823fed9b48f6a4520fb
#guard loadq 0xd61f .x14 (.ldurq .v30 .x14 (134)) .v30 == some 0x0feac5a07b56310ce7c29d78532e09e4
#guard loadq 0xbdc0 .x25 (.ldurq .v16 .x25 (144)) .v16 == some 0xc6a17c57320de8c39e79542f0ae5c09b
#guard loadq 0x3a00 .x28 (.ldurq .v31 .x28 (147)) .v31 == some 0x75502b06e1bc97724d2803deb9946f4a
#guard loadq 0x550e .x23 (.ldurq .v28 .x23 (172)) .v28 == some 0x18f3cea9845f3a15f0cba6815c3712ed
#guard loadq 0x280b .x21 (.ldurq .v8 .x21 (200)) .v8 == some 0xb5906b4621fcd7b28d68431ef9d4af8a
#guard loadq 0x47d2 .x15 (.ldurq .v27 .x15 (255)) .v27 == some 0x6b4621fcd7b28d68431ef9d4af8a6540
#guard loadq 0x4aa7 .x16 (.ldurq .v0 .x16 (-256)) .v0 == some 0x59340feac5a07b56310ce7c29d78532e
#guard loadq 0x667c .x20 (.ldurq .v29 .x20 (-103)) .v29 == some 0x3f1af5d0ab86613c17f2cda8835e3914
#guard loadq 0x2db0 .x20 (.ldurq .v9 .x20 (-43)) .v9 == some 0x6f4a2500dbb6916c4722fdd8b38e6944
#guard loadq 0x6d62 .x1 (.ldurq .v27 .x1 (-1)) .v27 == some 0x3b16f1cca7825d3813eec9a47f5a3510

/-! ## Machine code

The words LLVM 19's assembler gives for the printed text. -/

def code (i : Instr) (text : String) (word : Nat) : Bool := i.asm == [text] && i.encode == some [word]

#guard code (.tstImm .x9 1 61 0) "tst x9, #0x8" 0xf27d013f
#guard code (.tstImm .x9 1 0 0) "tst x9, #0x1" 0xf240013f
#guard code (.cmp .x0 .x3) "cmp x0, x3" 0xeb03001f
#guard code (.cmpImm .x2 32) "cmp x2, #32" 0xf100805f
#guard code (.cmpImm .x30 4095) "cmp x30, #4095" 0xf13fffdf
#guard code (.subsImm .x9 .x9 1) "subs x9, x9, #1" 0xf1000529
#guard code (.mov .x0 .x1) "mov x0, x1" 0xaa0103e0
#guard code (.movZr .x3) "mov x3, xzr" 0xaa1f03e3
#guard code (.movBitmask .x12 0 0 48) "orr x12, xzr, #0x101010101010101" 0xb200c3ec
#guard code (.movBitmask .x16 1 59 0) "orr x16, xzr, #0x20" 0xb27b03f0
#guard code (.ldrh .x12 .x11 16) "ldrh w12, [x11, #16]" 0x7940216c
#guard code (.ldrh .x30 .x29 8190) "ldrh w30, [x29, #8190]" 0x797fffbe
#guard code (.strh .x12 .x0 16) "strh w12, [x0, #16]" 0x7900200c
#guard code (.ldurh .x10 .x15 1) "ldurh w10, [x15, #1]" 0x784011ea
#guard code (.ldurh .x1 .x2 (-256)) "ldurh w1, [x2, #-256]" 0x78500041
#guard code (.ldurq .v0 .x5 1) "ldur q0, [x5, #1]" 0x3cc010a0
#guard code (.ldurq .v31 .x30 (-1)) "ldur q31, [x30, #-1]" 0x3cdff3df

/-! ## Faults

Immediates and offsets that have no encoding, and accesses outside the regions. -/

def ok (i : Instr) (s : State) : Bool := (exec i s).isSome

#guard !ok (.cmpImm .x1 4096) (input 0 [])
#guard !ok (.subsImm .x0 .x1 4096) (input 0 [])
#guard (Instr.encode (.cmpImm .x1 4096)).isNone && (Instr.encode (.subsImm .x0 .x1 4096)).isNone
-- All ones, which `DecodeBitMasks` makes UNDEFINED.
#guard !ok (.tstImm .x1 1 0 63) (input 0 [])
#guard !ok (.movBitmask .x1 0 0 63) (input 0 [])
#guard (Instr.encode (.tstImm .x1 1 0 63)).isNone && (Instr.encode (.movBitmask .x1 0 0 63)).isNone

/-- A state with 32 readable bytes and 32 writable ones, `x1` the address `a`. -/
def bounds (a : BitVec 64) : State :=
  { input 0 [(.x1, a)] with rd := [⟨0x1000, 32⟩], wr := [⟨0x2000, 32⟩] }

#guard !ok (.ldrh .x0 .x1 1) (bounds 0x1000)
#guard !ok (.ldrh .x0 .x1 8192) (bounds (0x1000 - 8192))
#guard !ok (.strh .x0 .x1 8192) (bounds (0x2000 - 8192))
#guard ok (.ldrh .x0 .x1 30) (bounds 0x1000) && !ok (.ldrh .x0 .x1 30) (bounds 0x1001)
#guard ok (.ldurh .x0 .x1 (-1)) (bounds 0x1001) && !ok (.ldurh .x0 .x1 (-1)) (bounds 0x1000)
#guard ok (.ldurh .x0 .x1 30) (bounds 0x1000) && !ok (.ldurh .x0 .x1 31) (bounds 0x1000)
#guard ok (.ldurq .v0 .x1 16) (bounds 0x1000) && !ok (.ldurq .v0 .x1 17) (bounds 0x1000)
#guard ok (.strh .x0 .x1 30) (bounds 0x2000) && !ok (.strh .x0 .x1 30) (bounds 0x2001)
#guard !ok (.strh .x0 .x1 0) (bounds 0x1000)

/-! ## The addresses leaked, the features required, and the framework -/

#guard addrs (.ldrh .x0 .x1 30) (bounds 0x1000) == [0x101e]
#guard addrs (.strh .x0 .x1 30) (bounds 0x2000) == [0x201e]
#guard addrs (.ldurh .x0 .x1 (-1)) (bounds 0x1001) == [0x1000]
#guard addrs (.ldurq .v0 .x1 (-256)) (bounds 0x1100) == [0x1000]

def all : List Instr := [.tstImm .x1 1 0 0, .cmp .x1 .x2, .cmpImm .x1 1, .subsImm .x0 .x1 1, .mov .x0 .x1, .movZr .x0,
  .movBitmask .x0 1 0 0, .ldrh .x0 .x1 2, .strh .x0 .x1 2, .ldurh .x0 .x1 1, .ldurq .v0 .x1 1]

#guard all.all (·.requires.isEmpty)
#guard all.map dstOf ==
  [none, none, none, some .x0, some .x0, some .x0, some .x0, some .x0, none, some .x0, none]
#guard all.map vdstOf == [none, none, none, none, none, none, none, none, none, none, some .v0]

/-- Whether `x0` is public after each instruction, if the registers `rs` were
before it; `none` where the analysis refuses the instruction. -/
def pub (rs : List Reg) : List (Option Bool) :=
  all.map fun i => (AArch64.Taint.step (AArch64.Taint.ofRegs rs) i).map (AArch64.Taint.pub · .x0)

-- With a public `x1`, only what is loaded is secret; the flags are not tracked.
#guard pub [.x0, .x1] == [some true, some true, some true, some true, some true, some true, some true, some false,
  some true, some false, some true]
-- With a secret `x1`, `x0` is what the instruction makes it, and no address is public.
#guard pub [.x0] == [some true, some true, some true, some false, some false, some true, some true, none, none, none,
  none]

end VG.Test.AArch64CmpMovHalf
