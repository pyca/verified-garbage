module

public import VerifiedGarbage.Impl.Bignum.Arm.UmaalArithmetic
import VerifiedGarbage.Proof.Bignum.Arm.DownRowUmaal
public import VerifiedGarbage.Impl.Bignum.Arm.DownRowUmaal
public import VerifiedGarbage.Proof.Framework.Arm.CallF
public import VerifiedGarbage.Proof.Framework.Subst
public import VerifiedGarbage.Impl.Bignum.Arm.DownRow

/-! Both row substitutions preserve the exact execution and require no stack. -/

@[expose] public section
namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm

theorem umaalArithmetic_sim (c : Prog isa) : Sim c (umaalArithmetic c) := by
  intro s tr t h
  exact Exec.subst DownRowUmaal.code_sim (Exec.subst row_sim h)

theorem umaalArithmetic_verified {c : Prog isa} {k : Contract isa} (h : Verified target c k) :
    Verified target (umaalArithmetic c) k := h.of_sim (umaalArithmetic_sim c)

end VG.Proof.Bignum.Arm
