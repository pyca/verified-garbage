module

public import VerifiedGarbage.Impl.Fe48.X86_64.SlotProg

/-!
# P-384 on x86-64 with AVX512_IFMA: the comb's 64 entries, in the slots of its step

The comb of crypto-notes' note 2 (`P384Tree.lean`) adds, in each of its four lanes, 16 entries of Hamburg's signed comb's
tables (`VG_P384_HCOMB64`: 16 combs of 6 teeth 4 bits apart, 32 entries each, `(x, y)` as they are): leaf `i` of lane
`k` is an entry of comb `c = i % 8 + 8 (k / 2)` in round `t = i / 8 + 2 (k % 2)`, chosen by the bits `24 c + 4 j + t` of
the scalar `B` for `j < 6`. Its top bit says whether the entry is `d mod 32` or the negation of entry `31 - d mod 32`,
and the leaves of the second row (`8 ≤ i`) are negated again.

The tables are stored by columns of words: comb `c` at `3072 c`, its column `l` (word `l` of `x`, or word `l - 6` of `y`)
at `256 l`, entry `e`'s at `8 e`. A selection chooses one coordinate of one leaf, in the quadwords 0 to 3 of `zmm`
registers (lane `k` in quadword `k`; the others are not used): lanes 0 and 1 from comb `i % 8` (at `rdx`), lanes 2 and 3
from comb `i % 8 + 8` (at `rdx + 24576`), blended under the mask `k1`:

* the digits: the 24 bits of comb `i % 8` (from `rbx`) in quadwords 0 and 1 and of comb `i % 8 + 8` (from `rbx + 24`) in
  quadwords 2 and 3, rotated by the round (`k2` the odd lanes); the entry's index `e` (bits 3:0 of the five low teeth,
  complemented if the top tooth is clear) as the doubleword pair `(2 e, 2 e + 1)` into `zmm4`, its tooth 4 as all ones or
  zeros into `zmm16`, and whether to negate `y` into `zmm17`;
* each of the coordinate's six words: its column's 32 words of each comb, `vpermt2d` picks word `e` of the first 16 and
  of the last 16, `vpternlogq` the one `zmm16` chooses, and `vpblendmq` the comb of each lane, into `zmm20`–`zmm25`;
* the coordinate's eight limbs of 48 bits from its six words; for `y`, `2p - y` where `zmm17` is all ones (`2p`'s limbs,
  each at least `2^48 - 1`); each to the slot (`rcx`).

The constants are words of the working space (`consts`, at `r8`), broadcast into the quadwords. Leaf `i`'s `x` is
variable `2 i` of the step, its `y` variable `2 i + 1`, in slots of the same numbers (from place `pS`). No instruction
writes `zmm10`, which the curves' entries keep. Nothing here is trusted or proved.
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

/-! ## The constants, in the working space -/

/-- The offsets of the constants from `r8`, each a word: the rotations of round `2 h + 1`'s lanes, the masks of the
digits' teeth, of their four low teeth, of the index's doubleword pair, bit 32, the mask of 48 bits, and `2p`'s limbs. -/
def ROT (h : Nat) : Nat := 16 * h
def K01 : Nat := 32
def K4 : Nat := 40
def CIDX : Nat := 48
def ONE32 : Nat := 56
def M48 : Nat := 64
def TWOP (j : Nat) : Nat := 72 + 8 * j

/-- `2p` in eight limbs of 48 bits, each in `[2^48 - 1, 2^49)` for `p384`. -/
def twoP (p : Nat) : List Nat :=
  let l := (List.range 8).map fun j => (2 * p) / 2 ^ (48 * j) % 2 ^ 48
  (List.range 8).map fun j =>
    (if j < 7 then 2 ^ 48 else 0) + l.getD j 0 + (if j = 7 then 2 ^ 48 * ((2 * p) / 2 ^ 384) else 0) - (if j = 0 then 0 else 1)

/-- The constants, as words: the rotations left (by `64 - t`) of the rounds `h` and `h + 2`, for `h < 2`. -/
def consts (p : Nat) : List Nat :=
  [0, 62, 63, 61, 0x11111, 0x1111, 0x1E + 0x1E * 2 ^ 32, 2 ^ 32, 2 ^ 48 - 1] ++ twoP p

/-- The constants as one number of 17 words, as `setConst` writes it. -/
def constsNum (p : Nat) : Nat := (List.range 17).foldr (fun j acc => acc + (consts p).getD j 0 * 2 ^ (64 * j)) 0

/-! ## The code -/

/-- The digits of the leaf in row `h`: index pairs into `zmm4`, the choice of the last 16 into `zmm16`, the negation
into `zmm17`; and the masks `k1` (quadwords 2 and 3) and `k2` (quadwords 1 and 3). -/
def digits (h : Nat) : List Instr :=
  [.mov32 .rax (.imm 12), .kmovwK .k1 .rax, .mov32 .rax (.imm 10), .kmovwK .k2 .rax,
    .evBroadcastLoad (vreg 5) (at_ .rbx 0), .evBroadcastLoad (vreg 7) (at_ .rbx 24), .vpblendmq (vreg 5) .k1 (vreg 5) (vreg 7),
    .evBroadcastLoad (vreg 6) (at_ .r8 (ROT h)), .evBroadcastLoad (vreg 8) (at_ .r8 (ROT h + 8)),
    .vpblendmq (vreg 6) .k2 (vreg 6) (vreg 8),
    .zop (.vprolvq .xmm5 .xmm5 .xmm6),
    -- `m`: all ones where the top tooth is set
    .e5op (.shift .vpsllq (vreg 7) (vreg 5) 43), .e5op (.vpsraq (vreg 7) (vreg 7) 63),
    -- the five low teeth complemented where it is clear
    .evBroadcastLoad (vreg 8) (at_ .r8 K01), .e5op (.vpternlogq (vreg 5) (vreg 7) (vreg 8) (tl fun a b c => a ^^ (!b && c))),
    -- tooth 4 (at 16)
    .e5op (.shift .vpsllq (vreg 16) (vreg 5) 47), .e5op (.vpsraq (vreg 16) (vreg 16) 63),
    -- the negation: the top tooth clear, or the leaf in the second row, but not both
    if h = 0 then .e5op (.vpternlogq (vreg 17) (vreg 7) (vreg 7) (tl fun _ b _ => !b)) else .e5op (.vmovdqa64 (vreg 17) (vreg 7)),
    -- teeth 3:0 gathered (and bits above them)
    .evBroadcastLoad (vreg 9) (at_ .r8 K4), .e5op (.bin .vpandq (vreg 11) (vreg 5) (vreg 9)),
    .e5op (.shift .vpsrlq (vreg 12) (vreg 11) 3), .e5op (.shift .vpsrlq (vreg 13) (vreg 11) 6),
    .e5op (.shift .vpsrlq (vreg 14) (vreg 11) 9),
    .e5op (.vpternlogq (vreg 11) (vreg 12) (vreg 13) (tl fun a b c => a || b || c)),
    .e5op (.bin .vporq (vreg 11) (vreg 11) (vreg 14)),
    -- the doubleword pair (2 e, 2 e + 1)
    .e5op (.shift .vpsllq (vreg 12) (vreg 11) 1), .e5op (.shift .vpsllq (vreg 13) (vreg 11) 33),
    .evBroadcastLoad (vreg 4) (at_ .r8 CIDX), .e5op (.vpternlogq (vreg 4) (vreg 12) (vreg 13) (tl fun a b c => a && (b || c))),
    .evBroadcastLoad (vreg 15) (at_ .r8 ONE32), .e5op (.bin .vporq (vreg 4) (vreg 4) (vreg 15))]

/-- Column `l` of both combs, chosen into `zmm r`. -/
def column (l r : Nat) : List Instr :=
  [.e5Load (vreg 0) (at_ .rdx (256 * l)), .e5Load (vreg 1) (at_ .rdx (256 * l + 64)),
    .e5Load (vreg 2) (at_ .rdx (256 * l + 128)), .e5Load (vreg 3) (at_ .rdx (256 * l + 192)),
    .e5Load (vreg 5) (at_ .rdx (24576 + 256 * l)), .e5Load (vreg 6) (at_ .rdx (24576 + 256 * l + 64)),
    .e5Load (vreg 7) (at_ .rdx (24576 + 256 * l + 128)), .e5Load (vreg 8) (at_ .rdx (24576 + 256 * l + 192)),
    .zop (.vpermt2d .xmm0 .xmm4 .xmm1), .zop (.vpermt2d .xmm2 .xmm4 .xmm3),
    .e5op (.vpternlogq (vreg 0) (vreg 2) (vreg 16) (tl fun a b c => if c then b else a)),
    .zop (.vpermt2d .xmm5 .xmm4 .xmm6), .zop (.vpermt2d .xmm7 .xmm4 .xmm8),
    .e5op (.vpternlogq (vreg 5) (vreg 7) (vreg 16) (tl fun a b c => if c then b else a)),
    .vpblendmq (vreg r) .k1 (vreg 0) (vreg 5)]

/-- Limb `j` of the six words in `zmm20`–`zmm25`, with the mask of 48 bits in `zmm15`, into `zmm26`. -/
def limb (j : Nat) : List Instr :=
  let w := 20 + 3 * (j / 4)
  match j % 4 with
  | 0 => [.e5op (.bin .vpandq (vreg 26) (vreg w) (vreg 15))]
  | 1 => [.e5op (.shift .vpsrlq (vreg 26) (vreg w) 48), .e5op (.shift .vpsllq (vreg 27) (vreg (w + 1)) 16),
      .e5op (.vpternlogq (vreg 26) (vreg 27) (vreg 15) (tl fun a b c => a || (b && c)))]
  | 2 => [.e5op (.shift .vpsrlq (vreg 26) (vreg (w + 1)) 32), .e5op (.shift .vpsllq (vreg 27) (vreg (w + 2)) 32),
      .e5op (.vpternlogq (vreg 26) (vreg 27) (vreg 15) (tl fun a b c => a || (b && c)))]
  | _ => [.e5op (.shift .vpsrlq (vreg 26) (vreg (w + 2)) 16)]

/-- Limb `j` of coordinate `a` stored to the slot: `y`'s as `2p - y` where `zmm17` is all ones. -/
def store (a j : Nat) : List Instr :=
  limb j ++ (if a = 0 then [] else
    [.evBroadcastLoad (vreg 27) (at_ .r8 (TWOP j)), .e5op (.bin .vpsubq (vreg 27) (vreg 27) (vreg 26)),
      .e5op (.vpternlogq (vreg 26) (vreg 27) (vreg 17) (tl fun a b c => if c then b else a))]) ++
    [.evStore (at_ .rcx (32 * j)) (vreg 26)]

/-- The selection of coordinate `a` (`x`, or `y` for `a = 1`) of a leaf in row `h`, from the pointers `selPtrs`
sets. -/
def selBody (a h : Nat) : List Instr :=
  digits h ++ (List.range 6).flatMap (fun w => column (6 * a + w) (20 + w)) ++
    [.evBroadcastLoad (vreg 15) (at_ .r8 M48)] ++ (List.range 8).flatMap (store a)

/-- The pointers of input `v` of the comb step (leaf `i = v / 2`, comb `c = i % 8`) selected into slot `s` (place
`pS + 8 s`): the constants (`r8`) after the scalar's buffer at `r11`, comb `c`'s table (`rdx`) of the tables at `r9`,
its three bytes of the scalar's buffer (`rbx`), and the slot (`rcx`). -/
def selPtrs (al pS v s : Nat) : List Instr :=
  let c := v / 2 % 8
  [.mov .r8 (.reg .r11), .alu .add .r8 (.imm (BitVec.ofNat 32 304)),
    .mov .rdx (.reg .r9), .alu .add .rdx (.imm (BitVec.ofNat 32 (3072 * c))),
    .mov .rbx (.reg .r11), .alu .add .rbx (.imm (BitVec.ofNat 32 (3 * c))),
    .mov .rcx (.reg .rdi), .alu .add .rcx (.imm (BitVec.ofNat 32 (poff al (pS + 8 * s))))]

/-- Input `v` of the comb step (leaf `i = v / 2`'s `x`, or its `y` for odd `v`, in row `i / 8`) selected into slot `s`
(place `pS + 8 s`), with the tables at `r9` and the scalar's buffer at `r11`. -/
def selItem (al pS v s : Nat) : List Instr :=
  selPtrs al pS v s ++ selBody (v % 2) (v / 2 / 8)

/-- The name of the function of `selBody a h`. -/
def selName : Nat → Nat → String
  | 0, 0 => "vg_p384_sel_x0_ifma"
  | 0, _ => "vg_p384_sel_x1_ifma"
  | _, 0 => "vg_p384_sel_y0_ifma"
  | _, _ => "vg_p384_sel_y1_ifma"

/-- Input `v`'s selection as a program: its pointers, then `body` of its coordinate and row (`selBody`'s code, or a
call of its function). -/
def selProg (body : Nat → Nat → Prog isa) (al pS v s : Nat) : Prog isa :=
  .seq (.block (selPtrs al pS v s)) (body (v % 2) (v / 2 / 8))

end VG.Impl.Fe48.X86_64.P384.CombSel
