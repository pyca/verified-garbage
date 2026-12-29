module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384HalfOps

-- separate module: the kernel's check of every step's code (tens of seconds), built in parallel with what it is used for

/-!
# P-384 on eight lanes: the check of the comb's steps

`opsF` over all of the comb's steps: every element's limbs stay small enough for the products, and the result's.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Half

open VG.Impl.Fe48.X86_64.P384Half VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.HalfC

/-- The result's limbs, in the low half of slot `RES`. -/
def resOk (K : List EntS) : Bool :=
  (List.range 4).all fun k => K.any fun e => Nat.beq e.b (pS RES) && Nat.beq e.k k && decide (e.hi ≤ 1) && decide (e.lo ≤ 0)

theorem ops_chk : opsF ops resOk K0 = true := by decide +kernel

end VG.Proof.Fe48.X86_64.P384Half
