module

public import VerifiedGarbage.Impl.Fe48.X86_64.Lanes

/-!
# P-384 on x86-64 with AVX512_IFMA: the entries of the comb of eight lanes

The comb of `P384Half.lean` adds, in each of its eight lanes, 8 entries of Hamburg's signed comb's tables
(`VG_P384_HCOMB64`: 16 combs of 6 teeth 4 bits apart, 32 entries `(x, y)` each): leaf `i` of lane `4 h + t` is an entry of
comb `i + 8 h` in round `t`, chosen by the bits `24 (i + 8 h) + 4 j + t` of the scalar `B` for `j < 6`. Its top bit says
whether the entry is the negation of entry `d mod 32` or entry `31 - d mod 32`: all entries are negated, which the comb's end
undoes.

The tables are stored by columns of words: comb `c` at `3072 c`, its column `l` (word `l` of `x`, or word `l - 6` of `y`)
at `256 l`, entry `e`'s at `8 e`. A selection chooses one coordinate of one leaf, for four rounds of each of two combs, into
the limbs in `zmm0`-`zmm7`, for `y` negated as `2p - y`. Its constants are words of the working space, from `SC`. No
instruction writes `zmm10`, which the curves' entries keep. Nothing here is trusted: `Proof/Fe48/X86_64/P384HalfComb.lean` has
the proof.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384.CombSel

open VG VG.X86_64

/-- The register `xmm n`, for `n < 16`. -/
def xr : Nat → XReg
  | 0 => .xmm0 | 1 => .xmm1 | 2 => .xmm2 | 3 => .xmm3 | 4 => .xmm4 | 5 => .xmm5 | 6 => .xmm6 | 7 => .xmm7
  | 8 => .xmm8 | 9 => .xmm9 | 10 => .xmm10 | 11 => .xmm11 | 12 => .xmm12 | 13 => .xmm13 | 14 => .xmm14 | _ => .xmm15

/-- The immediate of `vpternlogq` that computes `f dst src1 src2` bit by bit. -/
def tl (f : Bool → Bool → Bool → Bool) : BitVec 8 :=
  BitVec.ofNat 8 ((List.range 8).foldl (fun acc m => if f (m.testBit 2) (m.testBit 1) (m.testBit 0) then acc + 2 ^ m else acc) 0)

/-- `2p` in eight limbs of 48 bits, each in `[2^48 - 1, 2^49)` for `p384`. -/
def twoP (p : Nat) : List Nat :=
  let l := (List.range 8).map fun j => (2 * p) / 2 ^ (48 * j) % 2 ^ 48
  (List.range 8).map fun j =>
    (if j < 7 then 2 ^ 48 else 0) + l.getD j 0 + (if j = 7 then 2 ^ 48 * ((2 * p) / 2 ^ 384) else 0) - (if j = 0 then 0 else 1)

end VG.Impl.Fe48.X86_64.P384.CombSel

namespace VG.Impl.Fe48.X86_64.P384.HalfSel

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Impl.Fe48.X86_64.P384.CombSel (tl twoP)

/-- Where the constants are: the lanes' rotations (a row), then words: the masks of the digits' teeth and of their four low
teeth, of the index's doubleword pair, bit 32, the mask of 48 bits, and `2p`'s limbs. -/
def SC : Nat := 7936
def K01 : Nat := SC + 64
def K4 : Nat := SC + 72
def CIDX : Nat := SC + 80
def ONE32 : Nat := SC + 88
def M48 : Nat := SC + 96
def TWOP (j : Nat) : Nat := SC + 104 + 8 * j

/-- The constants, as words: the rotations left by `64 - t` of the rounds `t`, first. -/
def consts (p : Nat) : List Nat :=
  [0, 63, 62, 61, 0, 63, 62, 61, 0x11111, 0x1111, 0x1E + 0x1E * 2 ^ 32, 2 ^ 32, 2 ^ 48 - 1] ++ twoP p

/-- Where the scalar's bits are. -/
def BOFF : Nat := 1696

def bc (d : Nat) (b : Reg) (o : Nat) : Instr := .emem .vpbroadcastq (vreg d) (at_ b o)

/-- The digits of leaf's lanes: index pairs into `zmm4`, the choice of the last 16 into `zmm16`, the top tooth into `zmm17`;
and the mask `k7` of quadwords 4 to 7. -/
def digits : List Instr :=
  [.mov32 .rax (.imm 240), .kmovwK .k7 .rax, bc 5 .rbx 0, bc 7 .rbx 24, .vpblendmq (vreg 5) .k7 (vreg 5) (vreg 7),
    .e5Load (vreg 6) (at_ .rdi SC), .zop (.vprolvq .xmm5 .xmm5 .xmm6),
    -- `m`: all ones where the top tooth is set
    .e5op (.shift .vpsllq (vreg 17) (vreg 5) 43), .e5op (.vpsraq (vreg 17) (vreg 17) 63),
    -- the five low teeth complemented where it is clear
    bc 8 .rdi K01, .e5op (.vpternlogq (vreg 5) (vreg 17) (vreg 8) (tl fun a b c => a ^^ (!b && c))),
    -- tooth 4 (at 16)
    .e5op (.shift .vpsllq (vreg 16) (vreg 5) 47), .e5op (.vpsraq (vreg 16) (vreg 16) 63),
    -- teeth 3:0 gathered (and bits above them)
    bc 9 .rdi K4, .e5op (.bin .vpandq (vreg 11) (vreg 5) (vreg 9)),
    .e5op (.shift .vpsrlq (vreg 12) (vreg 11) 3), .e5op (.shift .vpsrlq (vreg 13) (vreg 11) 6),
    .e5op (.shift .vpsrlq (vreg 14) (vreg 11) 9),
    .e5op (.vpternlogq (vreg 11) (vreg 12) (vreg 13) (tl fun a b c => a || b || c)),
    .e5op (.bin .vporq (vreg 11) (vreg 11) (vreg 14)),
    -- the doubleword pair (2 e, 2 e + 1)
    .e5op (.shift .vpsllq (vreg 12) (vreg 11) 1), .e5op (.shift .vpsllq (vreg 13) (vreg 11) 33),
    bc 4 .rdi CIDX, .e5op (.vpternlogq (vreg 4) (vreg 12) (vreg 13) (tl fun a b c => a && (b || c))),
    bc 15 .rdi ONE32, .e5op (.bin .vporq (vreg 4) (vreg 4) (vreg 15))]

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
    .vpblendmq (vreg r) .k7 (vreg 0) (vreg 5)]

/-- Limb `j` of the six words in `zmm20`-`zmm25`, with the mask of 48 bits in `zmm15`, into `zmm j`. -/
def limb (j : Nat) : List Instr :=
  let w := 20 + 3 * (j / 4)
  match j % 4 with
  | 0 => [.e5op (.bin .vpandq (vreg j) (vreg w) (vreg 15))]
  | 1 => [.e5op (.shift .vpsrlq (vreg j) (vreg w) 48), .e5op (.shift .vpsllq (vreg 27) (vreg (w + 1)) 16),
      .e5op (.vpternlogq (vreg j) (vreg 27) (vreg 15) (tl fun a b c => a || (b && c)))]
  | 2 => [.e5op (.shift .vpsrlq (vreg j) (vreg (w + 1)) 32), .e5op (.shift .vpsllq (vreg 27) (vreg (w + 2)) 32),
      .e5op (.vpternlogq (vreg j) (vreg 27) (vreg 15) (tl fun a b c => a || (b && c)))]
  | _ => [.e5op (.shift .vpsrlq (vreg j) (vreg (w + 2)) 16)]

/-- Limb `j` of coordinate `y`: `2p - y`'s where `zmm17` is all ones. -/
def limbN (a j : Nat) : List Instr :=
  limb j ++ if a = 0 then [] else
    [bc 27 .rdi (TWOP j), .e5op (.bin .vpsubq (vreg 27) (vreg 27) (vreg j)),
      .e5op (.vpternlogq (vreg j) (vreg 27) (vreg 17) (tl fun a b c => if c then b else a))]

/-- The selection of coordinate `a` (`x`, or `y` for `a = 1`) of a leaf, its bits at `rbx` and its table at `rdx`. -/
def selBody (a : Nat) : List Instr :=
  digits ++ (List.range 6).flatMap (fun w => column (6 * a + w) (20 + w)) ++ [bc 15 .rdi M48] ++ (List.range 8).flatMap (limbN a)

/-- Coordinate `a` of leaf `i` into `zmm0`-`zmm7`, with the tables at `r9`. -/
def sel (a i : Nat) : Prog isa :=
  .seq (.block [.lea .rbx (at_ .rdi (BOFF + 3 * i)), .lea .rdx (at_ .r9 (3072 * i))])
    (.call (if a = 0 then "vg_p384_sel_x8_ifma" else "vg_p384_sel_y8_ifma") (.block (selBody a)))

end VG.Impl.Fe48.X86_64.P384.HalfSel
