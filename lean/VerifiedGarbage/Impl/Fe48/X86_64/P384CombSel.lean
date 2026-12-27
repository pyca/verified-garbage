module

public import VerifiedGarbage.Impl.Fe48.X86_64.SlotProg

/-!
# P-384 on x86-64 with AVX512_IFMA: the comb's 64 entries, in the slots of its step

The comb of crypto-notes' note 2 (`P384Tree.lean`) adds, in each of its four lanes, 16 entries of eight tables of
32 points: leaf `i` of lane `k` is an entry of table `i % 8` (`c`), chosen by round `t = i / 8 + 2 k` of the scalar
`B`: the bits `48 c + 8 j + t` of `B` for `j < 6` (`d`). Its top bit says whether the entry is `d mod 32` or the
negation of entry `31 - d mod 32`, and the comb's own sign of the leaf negates it again.

The tables are stored by columns: table `c` at `4096 c` from the table's address, its column `l` (limb `l` of `x`, or
of `y` for `l ≥ 8`, in 48 bits) at `256 l`, entry `e`'s at `8 e`. A pass for each table (`rax` counts them) chooses
the entries of its leaves `c` and `c + 8`, in the eight quadwords of `zmm` registers, lane `k` of leaf `c + 8 j` in
quadword `4 j + k`:

* the digits: the 48 bits of table `c` (`B` from `rbx`, 6 bytes a pass) in every quadword, rotated by `t` (`digits`);
  the entry's index `e` (bits 3:0 of the five low bits, complemented if the top bit is clear) as the doubleword pair
  `(2 e, 2 e + 1)` into `zmm4`, its bit 4 as all ones or zeros into `zmm16`, and whether to negate `y` into `zmm17`;
* each column: its 32 words into `zmm0`–`zmm3`, `vpermt2d` picks word `e` of the first 16 and of the last 16, and
  `vpternlogq` the one `zmm16` chooses; for `y`, `2p - y` where `zmm17` is all ones (`2p`'s limbs from `zmm18`, each
  at least `2^48 - 1`); the low 256 bits to the slot of leaf `c` (`rcx`), the high to that of leaf `c + 8`.

Leaf `i`'s `x` is variable `2 i` of the step, its `y` variable `2 i + 1`, in slots of the same numbers (from place
`pS`). No instruction writes `zmm10`, which the curves' entries keep. Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384.CombSel

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Impl.Fe48.X86_64.SlotProg (poff)

/-- The register `xmm n`, for `n < 16`. -/
def xr : Nat → XReg
  | 0 => .xmm0 | 1 => .xmm1 | 2 => .xmm2 | 3 => .xmm3 | 4 => .xmm4 | 5 => .xmm5 | 6 => .xmm6 | 7 => .xmm7
  | 8 => .xmm8 | 9 => .xmm9 | 10 => .xmm10 | 11 => .xmm11 | 12 => .xmm12 | 13 => .xmm13 | 14 => .xmm14 | _ => .xmm15

/-- The immediate of `vpternlogq` that computes `f dst src1 src2` bit by bit. -/
def tl (f : Bool → Bool → Bool → Bool) : BitVec 8 :=
  BitVec.ofNat 8 ((List.range 8).foldl (fun acc m => if f (m.testBit 2) (m.testBit 1) (m.testBit 0) then acc + 2 ^ m else acc) 0)

/-! ## The constants, after the tables -/

/-- The offsets of the constants from `r8`, each 64 bytes: the rotations, the masks of the bits of the digits, of
bit 0 of the four low bytes, of the index's doubleword pair, bit 32, the comb's signs of the leaves, and `2p`'s
limbs. -/
def ROT : Nat := 0
def K01 : Nat := 64
def K4 : Nat := 128
def CIDX : Nat := 192
def ONE32 : Nat := 256
def SGN : Nat := 320
def TWOP (j : Nat) : Nat := 384 + 64 * j

/-- The size of the tables: eight of 16 columns of 32 words. -/
def tablesSize : Nat := 8 * 4096

/-- The rounds of the quadwords: `t = j + 2 k` for quadword `4 j + k`. -/
def rounds : List Nat := [0, 2, 4, 6, 1, 3, 5, 7]

/-- The comb's signs of the leaves, as all ones where negative: leaf `i` of lane `k` is negative iff `k ≠ 1` and
`i < 8`, or `k = 1` and `8 ≤ i`. -/
def sgnQ : List Bool := [true, false, true, true, false, true, false, false]

/-- `2p` in eight limbs of 48 bits, each in `[2^48 - 1, 2^49)` for `p384`. -/
def twoP (p : Nat) : List Nat :=
  let l := (List.range 8).map fun j => (2 * p) / 2 ^ (48 * j) % 2 ^ 48
  (List.range 8).map fun j =>
    (if j < 7 then 2 ^ 48 else 0) + l.getD j 0 + (if j = 7 then 2 ^ 48 * ((2 * p) / 2 ^ 384) else 0) - (if j = 0 then 0 else 1)

/-- The constants, as quadwords. -/
def consts (p : Nat) : List Nat :=
  rounds.map (fun t => (64 - t) % 64) ++ List.replicate 8 0x0101010101 ++ List.replicate 8 0x01010101 ++
    List.replicate 8 (0x1E + 0x1E * 2 ^ 32) ++ List.replicate 8 (2 ^ 32) ++
    sgnQ.map (fun b => if b then 2 ^ 64 - 1 else 0) ++ (twoP p).flatMap (List.replicate 8)

/-! ## The code -/

/-- The digits of the pass's table: index pairs into `zmm4`, the choice of the last 16 into `zmm16`, the negation into
`zmm17`. -/
def digits : List Instr :=
  [.vmovqLoad .xmm5 (at_ .rbx 0), .zop (.vpbroadcastq .xmm5 .xmm5),
    .e5Load (vreg 6) (at_ .r8 ROT), .zop (.vprolvq .xmm5 .xmm5 .xmm6),
    -- `m`: all ones where the top bit is set
    .e5op (.shift .vpsllq (vreg 7) (vreg 5) 23), .e5op (.vpsraq (vreg 7) (vreg 7) 63),
    -- the five low bits complemented where it is clear
    .e5Load (vreg 8) (at_ .r8 K01), .e5op (.vpternlogq (vreg 5) (vreg 7) (vreg 8) (tl fun a b c => a ^^ (!b && c))),
    -- bit 4 (at 32)
    .e5op (.shift .vpsllq (vreg 16) (vreg 5) 31), .e5op (.vpsraq (vreg 16) (vreg 16) 63),
    -- the negation: the top bit clear, or the leaf negative, but not both
    .e5Load (vreg 17) (at_ .r8 SGN), .e5op (.vpternlogq (vreg 17) (vreg 7) (vreg 17) (tl fun a b _ => !b ^^ a)),
    -- bits 3:0 gathered (and bits above them)
    .e5Load (vreg 9) (at_ .r8 K4), .e5op (.bin .vpandq (vreg 11) (vreg 5) (vreg 9)),
    .e5op (.shift .vpsrlq (vreg 12) (vreg 11) 7), .e5op (.shift .vpsrlq (vreg 13) (vreg 11) 14),
    .e5op (.shift .vpsrlq (vreg 14) (vreg 11) 21),
    .e5op (.vpternlogq (vreg 11) (vreg 12) (vreg 13) (tl fun a b c => a || b || c)),
    .e5op (.bin .vporq (vreg 11) (vreg 11) (vreg 14)),
    -- the doubleword pair (2 e, 2 e + 1)
    .e5op (.shift .vpsllq (vreg 12) (vreg 11) 1), .e5op (.shift .vpsllq (vreg 13) (vreg 11) 33),
    .e5Load (vreg 4) (at_ .r8 CIDX), .e5op (.vpternlogq (vreg 4) (vreg 12) (vreg 13) (tl fun a b c => a && (b || c))),
    .e5Load (vreg 15) (at_ .r8 ONE32), .e5op (.bin .vporq (vreg 4) (vreg 4) (vreg 15))]

/-- The destination of column `l` in the slots of leaf `c`, from `rcx`: limb `l` of variable `2 c`, or limb `l - 8`
of variable `2 c + 1`. -/
def dst (l : Nat) : Nat := if l < 8 then 32 * l else 256 + 32 * (l - 8)

/-- Column `l` of the pass's table, chosen into `zmm0`. -/
def colBody (l : Nat) : List Instr :=
  [.e5Load (vreg 0) (at_ .rdx (256 * l)), .e5Load (vreg 1) (at_ .rdx (256 * l + 64)),
    .e5Load (vreg 2) (at_ .rdx (256 * l + 128)), .e5Load (vreg 3) (at_ .rdx (256 * l + 192)),
    .zop (.vpermt2d .xmm0 .xmm4 .xmm1), .zop (.vpermt2d .xmm2 .xmm4 .xmm3),
    .e5op (.vpternlogq (vreg 0) (vreg 2) (vreg 16) (tl fun a b c => if c then b else a))] ++
  (if l < 8 then [] else
    [.e5op (.bin .vpsubq (vreg 1) (vreg (18 + (l - 8))) (vreg 0)),
      .e5op (.vpternlogq (vreg 0) (vreg 1) (vreg 17) (tl fun a b c => if c then b else a))])

/-- Column `l` of the pass's table, chosen and stored. -/
def column (l : Nat) : List Instr :=
  colBody l ++ [.evStore (at_ .rcx (dst l)) (vreg 0), .e5ExtractStore (at_ .rcx (4096 + dst l)) (vreg 0) 1]

/-- Column `l`, chosen, and the half of leaf `c + 8 h` stored to `rcx + 32 (l % 8)`. -/
def colHalf (h l : Nat) : List Instr :=
  colBody l ++ [if h = 0 then .evStore (at_ .rcx (32 * (l % 8))) (vreg 0) else .e5ExtractStore (at_ .rcx (32 * (l % 8))) (vreg 0) 1]

/-! ## The selection from `VG_P384_HCOMB64` (prototype)

Leaf `i` of lane `k`: comb `i % 8 + 8 (k / 2)`, round `i / 8 + 2 (k % 2)`. Lanes 0 and 1 from table `A` (comb `i % 8`),
lanes 2 and 3 from table `B` (comb `i % 8 + 8`), merged by `k1`. -/

def HROT (h : Nat) : Nat := 64 * h
def HK01 : Nat := 128
def HK4 : Nat := 192
def HCIDX : Nat := 256
def HONE32 : Nat := 320
def HM48 : Nat := 384
def HTWOP (j : Nat) : Nat := 448 + 64 * j

def hconsts (p : Nat) : List Nat :=
  ((List.range 2).flatMap fun h => (List.range 8).map fun k => (64 - (h + 2 * (k % 2))) % 64) ++
    List.replicate 8 0x11111 ++ List.replicate 8 0x1111 ++ List.replicate 8 (0x1E + 0x1E * 2 ^ 32) ++
    List.replicate 8 (2 ^ 32) ++ List.replicate 8 (2 ^ 48 - 1) ++ (twoP p).flatMap (List.replicate 8)

def hdigits (h : Nat) : List Instr :=
  [.mov32 .rax (.imm 12), .kmovwK .k1 .rax,
    .evBroadcastLoad (vreg 5) (at_ .rbx 0), .kBroadcastLoad (vreg 5) .k1 (at_ .rbx 24),
    .e5Load (vreg 6) (at_ .r8 (HROT h)), .e5op (.vprolvq (vreg 5) (vreg 5) (vreg 6)),
    .e5op (.shift .vpsllq (vreg 7) (vreg 5) 43), .e5op (.vpsraq (vreg 7) (vreg 7) 63),
    .e5Load (vreg 8) (at_ .r8 HK01), .e5op (.vpternlogq (vreg 5) (vreg 7) (vreg 8) (tl fun a b c => a ^^ (!b && c))),
    .e5op (.shift .vpsllq (vreg 16) (vreg 5) 47), .e5op (.vpsraq (vreg 16) (vreg 16) 63),
    (if h = 0 then .e5op (.vpternlogq (vreg 17) (vreg 7) (vreg 7) (tl fun _ b _ => !b)) else .e5op (.vmovdqa64 (vreg 17) (vreg 7))),
    .e5Load (vreg 9) (at_ .r8 HK4), .e5op (.bin .vpandq (vreg 11) (vreg 5) (vreg 9)),
    .e5op (.shift .vpsrlq (vreg 12) (vreg 11) 3), .e5op (.shift .vpsrlq (vreg 13) (vreg 11) 6),
    .e5op (.shift .vpsrlq (vreg 14) (vreg 11) 9),
    .e5op (.vpternlogq (vreg 11) (vreg 12) (vreg 13) (tl fun a b c => a || b || c)),
    .e5op (.bin .vporq (vreg 11) (vreg 11) (vreg 14)),
    .e5op (.shift .vpsllq (vreg 12) (vreg 11) 1), .e5op (.shift .vpsllq (vreg 13) (vreg 11) 33),
    .e5Load (vreg 4) (at_ .r8 HCIDX), .e5op (.vpternlogq (vreg 4) (vreg 12) (vreg 13) (tl fun a b c => a && (b || c))),
    .e5Load (vreg 15) (at_ .r8 HONE32), .e5op (.bin .vporq (vreg 4) (vreg 4) (vreg 15))]

/-- Word `l` of the leaf's entries (column `l` of both tables), into `zmm r`. -/
def hcol (l r : Nat) : List Instr :=
  [.e5Load (vreg 0) (at_ .rdx (256 * l)), .e5Load (vreg 1) (at_ .rdx (256 * l + 64)),
    .e5Load (vreg 2) (at_ .rdx (256 * l + 128)), .e5Load (vreg 3) (at_ .rdx (256 * l + 192)),
    .e5Load (vreg 5) (at_ .rdx (24576 + 256 * l)), .e5Load (vreg 6) (at_ .rdx (24576 + 256 * l + 64)),
    .e5Load (vreg 7) (at_ .rdx (24576 + 256 * l + 128)), .e5Load (vreg 8) (at_ .rdx (24576 + 256 * l + 192)),
    .e5op (.vpermt2d (vreg 0) (vreg 4) (vreg 1)), .e5op (.vpermt2d (vreg 2) (vreg 4) (vreg 3)),
    .e5op (.vpternlogq (vreg 0) (vreg 2) (vreg 16) (tl fun a b c => if c then b else a)),
    .e5op (.vpermt2d (vreg 5) (vreg 4) (vreg 6)), .e5op (.vpermt2d (vreg 7) (vreg 4) (vreg 8)),
    .e5op (.vpternlogq (vreg 5) (vreg 7) (vreg 16) (tl fun a b c => if c then b else a)),
    .vpblendmq (vreg r) .k1 (vreg 0) (vreg 5)]

/-- Limb `j` of the six words in `zmm20`–`zmm25` into `zmm26`. -/
def hlimb (j : Nat) : List Instr :=
  let w := 20 + 3 * (j / 4)
  match j % 4 with
  | 0 => [.e5op (.bin .vpandq (vreg 26) (vreg w) (vreg 15))]
  | 1 => [.e5op (.shift .vpsrlq (vreg 26) (vreg w) 48), .e5op (.shift .vpsllq (vreg 27) (vreg (w + 1)) 16),
      .e5op (.vpternlogq (vreg 26) (vreg 27) (vreg 15) (tl fun a b c => a || (b && c)))]
  | 2 => [.e5op (.shift .vpsrlq (vreg 26) (vreg (w + 1)) 32), .e5op (.shift .vpsllq (vreg 27) (vreg (w + 2)) 32),
      .e5op (.vpternlogq (vreg 26) (vreg 27) (vreg 15) (tl fun a b c => a || (b && c)))]
  | _ => [.e5op (.shift .vpsrlq (vreg 26) (vreg (w + 2)) 16)]

/-- The pointers of input `v` (leaf `i = v / 2`, `i' = i % 8`): the constants (`r8`), table `i'` (`rdx`), its three
bytes of the scalar's buffer at `r11` (`rbx`), and the slot (`rcx`). -/
def selPtrs (al pS v s : Nat) : List Instr :=
  let c := v / 2 % 8
  [.leaSym .r8 "VG_P384_HSEL_IFMA", .leaSym .rdx "VG_P384_HCOMB64", .alu .add .rdx (.imm (BitVec.ofNat 32 (3072 * c))),
    .mov .rbx (.reg .r11), .alu .add .rbx (.imm (BitVec.ofNat 32 (3 * c))),
    .mov .rcx (.reg .rdi), .alu .add .rcx (.imm (BitVec.ofNat 32 (poff al (pS + 8 * s))))]

/-- The selection of coordinate `a` of a leaf in row `h`. -/
def selBody (a h : Nat) : List Instr :=
  hdigits h ++ (List.range 6).flatMap (fun w => hcol (6 * a + w) (20 + w)) ++
    [.e5Load (vreg 15) (at_ .r8 HM48)] ++
    (List.range 8).flatMap fun j => hlimb j ++
      (if a = 0 then [] else
        [.e5Load (vreg 27) (at_ .r8 (HTWOP j)), .e5op (.bin .vpsubq (vreg 27) (vreg 27) (vreg 26)),
          .e5op (.vpternlogq (vreg 26) (vreg 27) (vreg 17) (tl fun a b c => if c then b else a))]) ++
      [.evStore (at_ .rcx (32 * j)) (vreg 26)]

/-- Input `v` of the comb step (leaf `i = v / 2`'s `x`, or its `y` for odd `v`: table `i % 8`, leaf half `i / 8`)
selected into slot `s` (place `pS + 8 s`), with the tables at `r9` and the scalar's buffer at `r11`. -/
def selItem (al pS v s : Nat) : List Instr :=
  selPtrs al pS v s ++ selBody (v % 2) (v / 2 / 8)

/-- The name of the function of `selBody a h`. -/
def selName : Nat → Nat → String
  | 0, 0 => "vg_p384_sel_x0_ifma"
  | 0, _ => "vg_p384_sel_x1_ifma"
  | _, 0 => "vg_p384_sel_y0_ifma"
  | _, _ => "vg_p384_sel_y1_ifma"

/-- Input `v`'s selection as a program: its pointers, then `body` of its coordinate and half (`selBody`'s code, or a
call of its function). -/
def selProg (body : Nat → Nat → Prog isa) (al pS v s : Nat) : Prog isa :=
  .seq (.block (selPtrs al pS v s)) (body (v % 2) (v / 2 / 8))

/-- One pass: a table's digits, its 16 columns, and the pointers advanced. -/
def pass : List Instr :=
  digits ++ (List.range 16).flatMap column ++
    [.alu .add .rdx (.imm (BitVec.ofNat 32 4096)), .alu .add .rbx (.imm (BitVec.ofNat 32 6)),
      .alu .add .rcx (.imm (BitVec.ofNat 32 512)), .alu .sub .rax (.imm (BitVec.ofNat 32 1))]

/-- The entries of the comb's 64 leaves into the slots from place `pS` (and the working space from `al`), for the
scalar's 48 bytes at `rdi + bOff` (and two bytes after them that are read), with the tables at `rdx`. -/
def selCode (al pS bOff : Nat) : Prog isa :=
  .seq (.block ([.mov .r8 (.reg .rdx), .alu .add .r8 (.imm (BitVec.ofNat 32 tablesSize))] ++
      (List.range 8).map (fun j => .e5Load (vreg (18 + j)) (at_ .r8 (TWOP j))) ++
      [.mov .rbx (.reg .rdi), .alu .add .rbx (.imm (BitVec.ofNat 32 bOff)),
        .mov .rcx (.reg .rdi), .alu .add .rcx (.imm (BitVec.ofNat 32 (poff al pS))),
        .mov32 .rax (.imm (BitVec.ofNat 32 8))]))
    (.loop (.block pass) .ne)

end VG.Impl.Fe48.X86_64.P384.CombSel
