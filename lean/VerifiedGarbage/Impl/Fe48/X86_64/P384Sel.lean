module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Odd

/-!
# P-384 on x86-64 with AVX512_IFMA: choosing table entries by digits, a lane at a time

The odd tables hold, for each part `j` (lane `j`), the eight entries `(2i + 1) 2^(96 j) P`, `i < 8`, one element per
entry and coordinate (`P384Odd`). A column group needs, in lane `l`, part `j`'s entry for the digit of column `l`:
entry `f l` of lane `j`. Each limb is chosen without branches or addresses that depend on the digits: entry 0's limb
broadcast to every lane, then for each other entry `i` its limb broadcast and blended in (`vpblendmq`) under the mask
`k1` of the lanes whose digit chooses it, a byte of the working space. (A masked broadcast from memory,
`kBroadcastLoad`, would leak its mask.)
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384Sel

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (vreg at_)
open VG.Impl.Fe48.X86_64 (psb)

/-- Lane `j` of entry 0's limbs, broadcast into `zmm0`–`zmm7`, entry `i` an element at `tb + 256 i`. -/
def selFirst (tb j : Nat) : List Instr := (List.range 8).map fun t => .evBroadcastLoad (vreg t) (at_ .rdi (tb + 32 * t + 8 * j))

/-- Lane `j` of entry `i`'s limbs blended into `zmm0`–`zmm7` in the lanes of the mask at byte `mk + i - 1`. -/
def selEntry (tb j mk i : Nat) : List Instr :=
  [.movzx8 .rax (at_ .rdi (mk + i - 1)), .kmovwK .k1 .rax] ++
  (List.range 8).flatMap fun t =>
    [.evBroadcastLoad (vreg 8) (at_ .rdi (tb + 256 * i + 32 * t + 8 * j)), .vpblendmq (vreg t) .k1 (vreg t) (vreg 8)]

/-- In lane `l` of `zmm0`–`zmm7`, lane `j` of entry `f l`, where the mask of entry `i` (`1 ≤ i < 8`) at byte
`mk + i - 1` has bit `l` set when `f l = i`. -/
def selCode (tb j mk : Nat) : List Instr := selFirst tb j ++ (List.range 7).flatMap fun i => selEntry tb j mk (i + 1)

/-- `zmm0`–`zmm7` negated (the bias at `pb` minus them, into `zmm9`–`zmm16`) in the lanes whose bit of the mask at
byte `mk + 7` is clear. -/
def selSign (pb mk : Nat) : List Instr :=
  ((List.range 8).flatMap fun r => [.evLoad (vreg (9 + r)) (at_ .rdi (pb + 32 * r)), psb (9 + r) (9 + r) r]) ++
  [.movzx8 .rax (at_ .rdi (mk + 7)), .kmovwK .k1 .rax] ++
  (List.range 8).map fun r => .vpblendmq (vreg r) .k1 (vreg (9 + r)) (vreg r)

