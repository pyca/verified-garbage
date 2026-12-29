module

public import VerifiedGarbage.Impl.Outline.X86_64.Field
public import VerifiedGarbage.Impl.Ecdsa.X86_64

/-!
# The shared functions of P-256's repeated code, on x86-64

P-256's curve code writes out its field products, sums, differences, copies
and masked selections where they stand, 60 to 330 bytes each and several
hundred of them. `Code.shareP256` makes them calls of the functions here
(`Code.outline`), which take the operands' offsets in registers.
-/

@[expose] public section

namespace VG.Impl.P256.X86_64.Shared

open VG.X86_64 VG.Impl.Outline.X86_64 VG.Impl.Mont.X86_64

/-- What the functions depend on of the curve's configuration, `Impl.Ecdsa.X86_64.p256`. -/
def c : Ecdsa.X86_64.Cfg := { n := 4, C := Spec.P256.curve }

/-- The product, without BMI2 and ADX. -/
def mul : Piece := mulPiece c.MP'

/-- The sum. -/
def add : Piece := sumPiece (addR c.MP')

/-- The difference. -/
def sub : Piece := sumPiece (subR c.MP')

/-- The difference as the code for ADX has it. -/
def subX : Piece := sumPiece sub256

/-- The product with BMI2 and ADX, left in registers. -/
def mulX : Piece := mulXPiece c.MP' 32

/-- The square with BMI2 and ADX, left in registers. -/
def sqrX : Piece := sqrXPiece c.MP' 32

/-- The functions. -/
def fns : List X86_64.Shared := [
  indexed "vg_p256_mul_at" mul, indexed "vg_p256_add_at" add, indexed "vg_p256_sub_at" sub,
  indexed "vg_p256_sub_at_adx" subX, indexed "vg_p256_mul_at_adx" mulX, indexed "vg_p256_square_at_adx" sqrX,
  copyShared "vg_p256_copy" .r14 .r15 4, selShared "vg_p256_select" .r13 .r14 .r15 4]

/-- The functions that call none of them: the inversion, which the other curves call too; ECDH's and verification's
doublings, which run for every bit of the scalar; the comb's additions, which are most of a signature; with BMI2 and
ADX the comb itself, as called copies between its additions are slow on some CPUs; the end of verification's additions
without BMI2 and ADX; and the check of a point, a few products in all. -/
def unshared : List String :=
  ["vg_inv4", "vg_p256_double_half", "vg_p256_double_half_adx", "vg_p256_comb_madd", "vg_p256_comb_maddp_adx",
    "vg_p256_mul_base_adx", "vg_p256_jac_add_tail", "vg_p256_check_point", "vg_p256_check_point_adx"]

/-- Those that the function `n` calls. -/
def fnsOf (n : String) : List X86_64.Shared := if n ∈ unshared then [] else fns

end VG.Impl.P256.X86_64.Shared

/-- `c` with P-256's repeated code as calls of shared functions. -/
abbrev VG.Code.shareP256 (c : Prog VG.X86_64.isa) : Prog VG.X86_64.isa :=
  c.outline VG.Impl.P256.X86_64.Shared.fnsOf (fun _ => false) VG.Impl.P256.X86_64.Shared.fns
