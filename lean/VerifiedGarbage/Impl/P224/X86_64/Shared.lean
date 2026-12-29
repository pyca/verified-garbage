module

public import VerifiedGarbage.Impl.Outline.X86_64.Field
public import VerifiedGarbage.Impl.Ecdsa.X86_64

/-!
# The shared functions of P-224's repeated code, on x86-64

P-224's curve code writes out its field products, sums, differences, copies
and masked selections where they stand, 60 to 330 bytes each and several
hundred of them. `Code.shareP224` makes them calls of the functions here
(`Code.outline`), which take the operands' offsets in registers.
-/

@[expose] public section

namespace VG.Impl.P224.X86_64.Shared

open VG.X86_64 VG.Impl.Outline.X86_64 VG.Impl.Mont.X86_64

/-- What the functions depend on of the curve's configuration, `Impl.Ecdsa.X86_64.p224`. -/
def c : Ecdsa.X86_64.Cfg := { n := 4, C := Spec.P224.curve }

/-- The product. -/
def mul : Piece := mulPiece c.MP'

/-- The sum. -/
def add : Piece := sumPiece (addR c.MP')

/-- The difference. -/
def sub : Piece := sumPiece (subR c.MP')

/-- The functions. -/
def fns : List X86_64.Shared := [
  indexed "vg_p224_mul_at" mul, indexed "vg_p224_add_at" add, indexed "vg_p224_sub_at" sub,
  copyShared "vg_p224_copy" .r14 .r15 4, selShared "vg_p224_select" .r13 .r14 .r15 4]

/-- The functions that call none of them: the inversion, which the other curves call too; the doubling, which runs for
every bit of the scalar; the additions of ECDH, of the comb and at the end of verification's; and the check of a
point, a few products in all. -/
def unshared : List String :=
  ["vg_inv4", "vg_p224_jac_double_core", "vg_p224_win_add", "vg_p224_comb_madd", "vg_p224_jac_add_tail",
    "vg_p224_check_point"]

/-- Those that the function `n` calls. -/
def fnsOf (n : String) : List X86_64.Shared := if n ∈ unshared then [] else fns

end VG.Impl.P224.X86_64.Shared

/-- `c` with P-224's repeated code as calls of shared functions, of `fs` where `c` itself has it. -/
abbrev VG.Code.shareP224 (c : Prog VG.X86_64.isa) (fs : List VG.X86_64.Shared := VG.Impl.P224.X86_64.Shared.fns) :
    Prog VG.X86_64.isa :=
  c.outline VG.Impl.P224.X86_64.Shared.fnsOf (fun _ => false) fs
