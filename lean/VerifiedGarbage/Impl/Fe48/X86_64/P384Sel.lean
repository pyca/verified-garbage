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


/-! ## The digits' masks

Column `c < 24` of part `j < 4` has the four bits `w` of `W` at `1 + 96 j + 4 c` (`W = m + 2^384 - 1`, its bits one
byte each in a table at `wb`): its sign is `w`'s top bit (set for a positive digit) and its entry
`(w xor (sign ? 0 : 7)) & 7`. For column group `v < 6` (columns `4 v + l`, `l < 4`) and part `j`, the word at
`mk + 32 v + 8 j` holds in byte `i - 1` (`1 ≤ i < 8`) the mask of the columns whose entry is `i` and in byte 7 that of
the positive ones: lane `l`'s entry `e` sets bit `8 e + l` of a word, which shifted right by a byte leaves the masks. -/

/-- `[rdi + rbx + d]`: a byte of the table of bits, `rbx = 16 v`. -/
def bAt (d : Nat) : MemOp := { base := .rdi, index := some .rbx, disp := d }

/-- Lane `l` of a part, its bits at `d` (`d + 16 v`): bit `8 e + l` into `rax`, the sign at bit `56 + l` of `r11`
(`r10 = 1`). -/
def digLane (d l : Nat) : List Instr :=
  [.movzx8 .rcx (bAt (d + 3)), .movzx8 .rdx (bAt d), .movzx8 .r8 (bAt (d + 1)),
   .lea .rdx { base := .rdx, index := some .r8, scale := 2 }, .movzx8 .r8 (bAt (d + 2)),
   .lea .rdx { base := .rdx, index := some .r8, scale := 4 },
   .lea .r8 { base := .rcx, disp := -1 }, .alu .and .r8 (.imm 7), .alu .xor .rdx (.reg .r8),
   .shift .shl .rdx 3, .alu .or .rdx (.imm (BitVec.ofNat 32 l)),
   .shiftx .shlx .r9 .r10 .rdx, .alu .or .rax (.reg .r9), .shift .shl .rcx (56 + l), .alu .or .r11 (.reg .rcx)]

/-- Part `j`'s word of group `v` (`rbx = 16 v`): its four lanes, then the word to `mk + 32 v + 8 j`. -/
def digPart (wb mk j : Nat) : List Instr :=
  [.alu32 .xor .rax (.reg .rax), .alu32 .xor .r11 (.reg .r11)] ++
  ((List.range 4).flatMap fun l => digLane (wb + 1 + 96 * j + 4 * l) l) ++
  [.shift .shr .rax 8, .alu .or .rax (.reg .r11),
   .store { base := .rdi, index := some .rbx, scale := 2, disp := mk + 8 * j } .rax]

/-- One group: its four parts' words, then `rbx` to the next. -/
def digBody (wb mk : Nat) : List Instr :=
  ((List.range 4).flatMap fun j => digPart wb mk j) ++
  [.alu .add .rbx (.imm 16), .alu .cmp .rbx (.imm 96)]

/-- Every group's masks. -/
def digits (wb mk : Nat) : Prog isa :=
  .seq (.block [.alu32 .xor .rbx (.reg .rbx), .mov32 .r10 (.imm 1)]) (.loop (.block (digBody wb mk)) .ne)
