module

public import VerifiedGarbage.Proof.Fe48.X86_64.Pts
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Code
public import VerifiedGarbage.Spec.P521

/-!
# P-521 on x86-64 with AVX512_IFMA: the blocks' checks
-/

-- separate module: the point operations' checks, which do not depend on the window method, for P-521's other functions

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P521
open VG.Spec.P521 (p)

/-- The constants at `r10`. -/
def kwLit : List Nat := [4611686018427355136, 4611686018427355136, 4611686018427355136, 4611686018427355136, 4611686018427371520, 4611686018427371520, 4611686018427371520, 4611686018427371520, 140737488355327, 140737488355327, 140737488355327, 140737488355327, 281474976710655, 281474976710655, 281474976710655, 281474976710655, 18446744073709551615, 18446744073709551615, 0, 0, 0, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 0, 0, 0, 18446744073709551615, 0]

theorem kwLit_eq : kwLit = kwords := by decide +kernel

def base : Nat := 3328

/-- The slots are from `3328` of the working space, the first, which most blocks only read, before `3680`, and the products' own
from `4736`. -/
def par0 : Par := ⟨.r10, kwLit, fun _ => 0, 5280, [(3328, 1952)], 0⟩
def par : Par := { par0 with zs := [(3680, 1600)] }

theorem fld : FldOk par p 11 [(4736, 544)] carI car2I sqrI mulI :=
  ⟨by decide, by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem pts : PtOk par par0 p 11 [(4736, 544)] 136 base (carI ++ sqrI) (car2I ++ mulI) where
  fld := fld.prods
  fld0 := (⟨by decide, by decide, by decide, by decide, fld.car, fld.car2a, fld.car2b, fld.sqr, fld.mul⟩ : FldOk par0 p 11 [(4736, 544)] carI car2I sqrI mulI).prods
  hal := by decide
  dbl := by decide +kernel
  add := by decide +kernel
  load := by decide +kernel
  tdbl := by decide +kernel
  tadd := by decide +kernel
  set := by decide +kernel
  aff := by decide +kernel

end VG.Proof.Fe48.X86_64.P521
