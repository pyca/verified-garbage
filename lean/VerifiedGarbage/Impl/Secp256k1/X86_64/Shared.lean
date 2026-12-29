module

public import VerifiedGarbage.Impl.Outline.X86_64.Field
public import VerifiedGarbage.Impl.Ecdsa.X86_64

/-!
# The shared functions of secp256k1's repeated code, on x86-64

secp256k1's curve code writes out its field products, sums, differences, copies
and masked selections where they stand, 60 to 330 bytes each and several
hundred of them. `Code.shareSecp256k1` makes them calls of the functions here
(`Code.outline`), which take the operands' offsets in registers.
-/

@[expose] public section

namespace VG.Impl.Secp256k1.X86_64.Shared

open VG.X86_64 VG.Impl.Outline.X86_64 VG.Impl.Mont.X86_64

/-- What the functions depend on of the curve's configuration, `Impl.Ecdsa.X86_64.secp256k1`. -/
def c : Ecdsa.X86_64.Cfg := { n := 4, C := Spec.Secp256k1.curve }

/-- The product. -/
def mul : Piece := mulPiece c.MP'

/-- The sum. -/
def add : Piece := sumPiece (addR c.MP')

/-- The difference. -/
def sub : Piece := sumPiece (subR c.MP')

/-- The functions. -/
def fns : List X86_64.Shared := [
  indexed "vg_secp256k1_mul_at" mul, indexed "vg_secp256k1_add_at" add, indexed "vg_secp256k1_sub_at" sub,
  copyShared "vg_secp256k1_copy" .r14 .r15 4, selShared "vg_secp256k1_select" .r13 .r14 .r15 4]

/-- The functions that call none of them: the inversion, which the other curves call too;
the doublings, which run for every bit of the scalar; the window method's
addition and the end of verification's; the window method itself, whose callee-saved registers the shared functions would change;
and the check of a point, a few products in all. -/
def unshared : List String :=
  ["vg_inv4", "vg_secp256k1_mul", "vg_secp256k1_check_point", "vg_secp256k1_jac_double_core",
    "vg_secp256k1_jac_add_tail", "vg_secp256k1_add0", "vg_secp256k1_dbl0"]

/-- Those that key generation calls: what a copy leaves in its registers would reach the ones that
`vg_secp256k1_mul` saves. -/
def keyFns : List X86_64.Shared := fns.filter (·.name ≠ "vg_secp256k1_copy")

/-- Those that verification calls, whose registers no function that it calls saves. -/
def verifyFns : List X86_64.Shared := [indexed "vg_secp256k1_add_at" add]

/-- Those that the function `n` calls. -/
def fnsOf (n : String) : List X86_64.Shared := if n ∈ unshared then [] else fns

end VG.Impl.Secp256k1.X86_64.Shared

/-- `c` with secp256k1's repeated code as calls of shared functions, of `fs` where `c` itself has it. -/
abbrev VG.Code.shareSecp256k1 (c : Prog VG.X86_64.isa) (fs : List VG.X86_64.Shared := VG.Impl.Secp256k1.X86_64.Shared.fns) :
    Prog VG.X86_64.isa :=
  c.outline VG.Impl.Secp256k1.X86_64.Shared.fnsOf (fun _ => false) fs
