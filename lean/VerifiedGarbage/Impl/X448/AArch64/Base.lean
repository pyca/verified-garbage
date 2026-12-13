module

public import VerifiedGarbage.Impl.Mont.AArch64
public import VerifiedGarbage.Impl.X448.AArch64.Field56
public import VerifiedGarbage.Impl.Ed448.HComb52

/-!
# X448 of the base point on AArch64: a fixed-base multiplication on edwards448

`vg_x448_base(out = x0, scalar = x1, scratch = x2)` computes `X448(k, 5)` as
the u-coordinate `y² / x²` of `[k] B` on edwards448 (Ed448's curve), `B` its
base point (RFC 7748 §4.2's 4-isogeny; `Proof/X448/BaseAdd.lean`).

`[k] B` is a signed comb of 2 combs of 5 teeth, 46 bits apart, over `[1/2] B`
(`Proof/Ed448/HComb.lean`), by `vg_ed448_r56_comb_base`
(`Impl/Ed448/AArch64/CombBase.lean`), which Ed448 calls too: its tables are the
static `combSym` (`combWords`, the entries of `Impl/Ed448/HComb52.lean`, 2048
bytes a comb), and each entry is added to the accumulator in slots 3–5 by
`affFn`, which adds the affine point in slots 6–7 to it.

The field operations are those of the ladder (`Impl/Curve448/AArch64/Fast.lean`,
eight 56-bit limbs per 128-byte slot): products take operands whose limbs are
below `Ib` and give limbs below `Mb`; sums and differences take reduced
operands. So an addition computes `x₁y₂ + y₁x₂` with two products (not as
`(x₁ + y₁)(x₂ + y₂) - x₁x₂ - y₁y₂`), and `b ∓ d·c·e` with `small`
(`a + 39081 e`, `d = -39081`) of `c·e` and of its negation: one square and ten
products (`addOps`). Adding an affine entry (`addAffine`), eight of them are
four pairs of AdvSIMD multiplications (`Impl/Curve448/AArch64/Neon.lean`), each
interleaved with independent scalar operations, as the ladder's steps are. The
function saves `v8`–`v15`.

Then `X448(k, 5) = Y² / X²` (`Y` and `X` of `[k] B`): the squares go to the
ladder's `X2` and `Z2`, inverted and multiplied as the ladder's result is
(`Fast.invert`, `finish`).

The output pointer stays in `x20`, which no field operation writes.
-/

@[expose] public section

namespace VG.Impl.X448.AArch64.Base

open VG VG.AArch64
open VG.Impl.X448.AArch64 (ld st slot BITS X2 Z2 T7)
open VG.Impl.X448.AArch64.Fast (codeOf save restore)

/-! ## Layout -/

/-- The sum `[k] B`. -/
def AX : Nat := slot 0
def AY : Nat := slot 1
/-- The selected entry, affine, in slots 6–7. -/
def OX : Nat := slot 6
def OY : Nat := slot 7
/-- The additions' temporaries (slots 10–18), and zero (slot 19): with slots 20–21, every
slot is one of the ladder's 22 (`Proof/X448/AArch64/Weak/Env.lean`). -/
def t (i : Nat) : Nat := slot (10 + i)
def ZERO : Nat := slot 19

/-! ## Point arithmetic -/

/-- `(X₁ : Y₁ : Z₁) + (X₂ : Y₂ : Z₂)` into `(X₁, Y₁, Z₁)`, by RFC 8032 §5.2.4's
complete law (`d = -39081`): `a = Z₁Z₂`, `b = a²`, `c = X₁X₂`, `e = Y₁Y₂`,
`f = b - d·c·e`, `g = b + d·c·e`, `k = X₁Y₂ + Y₁X₂`, and `(a·f·k, a·g·(e - c), f·g)`.
No operation's output is one of its operands, but `small`'s first. -/
def addOps (x1 y1 z1 x2 y2 z2 : Nat) : List Fast.Op :=
  [.mul (t 0) z1 z2, .mul (t 1) (t 0) (t 0), .mul (t 2) x1 x2, .mul (t 3) y1 y2,
   .mul (t 4) (t 2) (t 3), .small (t 5) (t 1) (t 4), .sub (t 6) ZERO (t 4),
   .small (t 1) (t 1) (t 6), .mul (t 4) x1 y2, .mul (t 6) y1 x2,
   .addSub (t 7) (t 8) (t 4) (t 6), .addSub (t 4) (t 6) (t 3) (t 2),
   .mul (t 2) (t 0) (t 5), .mul x1 (t 2) (t 7), .mul (t 3) (t 0) (t 1), .mul y1 (t 3) (t 6),
   .mul z1 (t 5) (t 1)]

/-- `(X : Y : Z) + (x, y)` into `(X, Y, Z)`: `addOps` with `Z₂ = 1`, so `a = Z`, its
pairs of independent products in AdvSIMD (`Neon.mul2`), each interleaved with scalar
operations independent of it, as the ladder's steps are; `Z` is `f·g` through `t 8`. -/
def addAffine (x1 y1 z1 x2 y2 : Nat) : List Instr :=
  Fast.weave (codeOf [.mul (t 0) z1 z1])
    (Curve448.AArch64.Neon.mul2 (t 1) x1 x2 (t 2) y1 y2) ++
  Fast.weave (codeOf [.mul (t 3) (t 1) (t 2), .small (t 4) (t 0) (t 3), .sub (t 5) ZERO (t 3),
      .small (t 0) (t 0) (t 5)])
    (Curve448.AArch64.Neon.mul2 (t 6) x1 y2 (t 7) y1 x2) ++
  codeOf [.addSub (t 3) (t 5) (t 6) (t 7), .addSub (t 6) (t 7) (t 2) (t 1)] ++
  Fast.weave (codeOf [.mul (t 8) (t 4) (t 0)])
    (Curve448.AArch64.Neon.mul2 (t 1) z1 (t 4) (t 2) z1 (t 0)) ++
  Fast.weave (codeOf [.copy z1 (t 8)])
    (Curve448.AArch64.Neon.mul2 x1 (t 1) (t 3) y1 (t 2) (t 7))

/-- `vg_ed448_r56_add_affine`: the affine point in slots 6–7 added to the point in slots 3–5, with
`ws` in `x3` and the mask in `x12`. It keeps nothing but what the field code keeps. -/
def affFn : Prog isa := .block (addAffine (slot 3) (slot 4) (slot 5) (slot 6) (slot 7))

def affCall : Prog isa := .call "vg_ed448_r56_add_affine" affFn

/-! ## Constants -/

/-- Limb `w` of a field element, in radix `2⁵⁶`. -/
def limb (v : Spec.X448.Fe) (w : Nat) : BitVec 64 := BitVec.ofNat 64 ((v.val >>> (56 * w)) % 2 ^ 56)

/-- The slot at `o` := `v`. -/
def constSlot (o : Nat) (v : Spec.X448.Fe) : List Instr :=
  (List.range 8).flatMap fun w => Mont.AArch64.const64 .x4 (limb v w) ++ [st .x4 (o + 8 * w)]

/-! ## The tables -/

/-- The static holding the comb's tables. -/
def combSym : String := "VG_X448_COMB"

/-- Word `i` of the tables: comb `c = i / 256` takes 2048 bytes, the `x` (`r < 128`) then the `y`
of its entries `0 … 15`, eight limbs each. -/
def combWord (i : Nat) : BitVec 64 :=
  let e := Impl.Ed448.HComb52.table (i / 256) (i % 128 / 8)
  limb (if i % 256 < 128 then e.1 else e.2) (i % 8)

/-- The words of the 2 combs' tables, as the static `combSym` holds them. -/
def combWords : List (BitVec 64) := (List.range (2 * 256)).map combWord

/-- The static the comb reads. -/
def combConsts : List (String × List (BitVec 64)) := [(combSym, combWords)]

/-! ## The function -/

/-- Save the registers, keep the output pointer in `x20`, set `x12` to `2²⁸ - 1` and every slot to
zero (44 passes of `zeroPass`, from `x5`, counted by `x6`). -/
def entry : Prog isa :=
  .seq (.block ([.addImm .x .x3 .x2 0, .movz .x .x12 0xffff 0, .movk .x .x12 0x0fff 1,
    st .x19 0, st .x20 8, .addImm .x .x20 .x0 0] ++ save ++ Fast.vsave ++
    [.movz .x .x5 0 0, .addImm .x .x4 .x3 (slot 0)])) (.loop (.block (zeroPass .x5 .x6)) (.nonzero .x .x6))

/-- `entry` and the clamped scalar's bits. -/
def setup : Prog isa :=
  .seq entry AArch64.bits

/-- `Y²` to `X2` and `X²` to `Z2`, as the ladder leaves `x₂` and `z₂`, then `Y² / X²`,
frozen and packed to the output, and the registers restored. -/
def finish : Prog isa :=
  .seq (Fast.opsK [.mul X2 AY AY, .mul Z2 AX AX]) <|
  .seq Fast.invert <| .seq (.block [.addImm .x .x1 .x20 0]) Fast.finish

end VG.Impl.X448.AArch64.Base
