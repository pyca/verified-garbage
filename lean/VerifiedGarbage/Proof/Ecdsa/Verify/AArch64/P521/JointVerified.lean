module

public import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.Lit
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Spec.Ecdsa.P521
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
public import VerifiedGarbage.Impl.AArch64Instrs
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.P256Bounds
public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvSpec
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowBase
public import VerifiedGarbage.Proof.Weierstrass.CombW
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.P521Joint
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.P521Limbs
public import VerifiedGarbage.Proof.Fe58.AArch64.P521Joint
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
public import VerifiedGarbage.Impl.P521.GTable9
import VerifiedGarbage.Proof.Ecdsa.AArch64.P521.Verified
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointContract
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.Limbs
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointContract
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.Limbs
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Hash
public import VerifiedGarbage.Impl.Ecdsa.AArch64.VerifyHash
import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
public import VerifiedGarbage.Proof.Framework.AArch64.Taint
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointFixedTable
public import VerifiedGarbage.Spec.Ecdsa.Verify.P521
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Hash
meta import VerifiedGarbage.Impl.Ecdsa.AArch64.VerifyHash
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.AArch64.P521
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdsa.AArch64.P521

theorem verify_ct_with (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.AArch64.InvSounds)
    (hT : Weierstrass.CombOkW Spec.P521.curve 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) {dbl : Prog isa}
    (hD : VG.Proof.Fe58.AArch64.Crv Spec.P521.curve → ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.DblOk Spec.P521.curve b dbl)
    (hdc : VG.Proof.Fe58.AArch64.Joint.CT [.x0] dbl) {madd : Prog isa}
    (hA : VG.Proof.Fe58.AArch64.Crv Spec.P521.curve → ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.MaddOk Spec.P521.curve b madd)
    (hac : VG.Proof.Fe58.AArch64.Joint.CT [.x0] madd) :
    ConstantTime isa
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (AArch64.abi.withConsts P521Joint.consts)).pre
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (AArch64.abi.withConsts P521Joint.consts)).pub (P521Limbs.verify dbl madd) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' pre₁ pre₂ pub e₁ e₂
  have H := VG.Proof.Ecdh.AArch64.P521.crv hL hO (p521_ok hI).am3
  exact Limbs.verify_ct (p521_ok hI) H hT (hD H) hdc (hA H) hac _ _ _ _ _ _
    (pre_of (implies.pre _ pre₁)) (pre_of (implies.pre _ pre₂)) (jacPublic_of_spec pub) e₁ e₂

theorem verify_verified_with (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.AArch64.InvSounds)
    (hT : Weierstrass.CombOkW Spec.P521.curve 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) {dbl : Prog isa}
    (hD : VG.Proof.Fe58.AArch64.Crv Spec.P521.curve → ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.DblOk Spec.P521.curve b dbl)
    (hdc : VG.Proof.Fe58.AArch64.Joint.CT [.x0] dbl) {madd : Prog isa}
    (hA : VG.Proof.Fe58.AArch64.Crv Spec.P521.curve → ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.MaddOk Spec.P521.curve b madd)
    (hac : VG.Proof.Fe58.AArch64.Joint.CT [.x0] madd)
    (hv : ∀ {s s' : State} {t : List Leak}, Exec isa (P521Limbs.verify dbl madd) s t s' →
      ∀ r ∈ preservedV, (s'.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64) :
    Verified AArch64.target (P521Limbs.verify dbl madd)
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (AArch64.abi.withConsts P521Joint.consts)) := by
  refine ⟨fun s hs => ?_, verify_ct_with hL hO hI hT hD hdc hA hac, implies.sat⟩
  obtain ⟨t, s', he, ha, hp⟩ := verify_a64_with hL hO hI hT hD hdc hA hac hv s (implies.pre _ hs)
  exact ⟨t, s', he, ha, implies.post s s' hs hp⟩


/-- `vg_ecdsa_p521_verify`, taking the hash function's output: the
verification above, run on the `len` bytes of the hash
(`Hash.verifyHash_verified_cons`). -/
theorem verifyHash_verified_with (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.AArch64.InvSounds)
    (hT : Weierstrass.CombOkW Spec.P521.curve 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) {dbl : Prog isa}
    (hD : VG.Proof.Fe58.AArch64.Crv Spec.P521.curve → ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.DblOk Spec.P521.curve b dbl)
    (hdc : VG.Proof.Fe58.AArch64.Joint.CT [.x0] dbl) {madd : Prog isa}
    (hA : VG.Proof.Fe58.AArch64.Crv Spec.P521.curve → ∀ b : VG.Proof.Fe58.AArch64.Area, VG.Proof.Fe58.AArch64.MaddOk Spec.P521.curve b madd)
    (hac : VG.Proof.Fe58.AArch64.Joint.CT [.x0] madd)
    (hv : ∀ {s s' : State} {t : List Leak}, Exec isa (P521Limbs.verify dbl madd) s t s' →
      ∀ r ∈ preservedV, (s'.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64) :
    Verified AArch64.target
      (Impl.Ecdsa.AArch64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true (P521Limbs.verify dbl madd))
      (Spec.Ecdsa.P521.inst.verifyHashContract (AArch64.abi.withConsts P521Joint.consts) 80) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p521_len (by decide) (verify_verified_with hL hO hI hT hD hdc hA hac hv)
    (by taint_decide) (Hash.hashSat_cons (by decide) sat_spec (by decide) fun r hr => by
      simp only [satState, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

/-- The scalar doubling's facts, for `verify_a64_with`, `verify_ct_with` and the rest. -/
theorem dbl1_keepsV {s s' : State} {t : List Leak} (he : Exec isa verifyP521 s t s') :
    ∀ r ∈ preservedV, (s'.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64 :=
  Exec.preservedV he (by lit_decide)

theorem verify_ct (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.AArch64.InvSounds)
    (hT : Weierstrass.CombOkW Spec.P521.curve 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) :
    ConstantTime isa
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (AArch64.abi.withConsts P521Joint.consts)).pre
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (AArch64.abi.withConsts P521Joint.consts)).pub verifyP521 :=
  verify_ct_with hL hO hI hT (fun H _ => VG.Proof.Fe58.AArch64.dbl1_dok H) VG.Proof.Fe58.AArch64.Joint.dbl1_ct
    (fun H _ => VG.Proof.Fe58.AArch64.maddF_mok H) VG.Proof.Fe58.AArch64.Joint.maddF_ct

/-- `vg_ecdsa_p521_verify`, taking the hash function's output. -/
theorem verifyHash_verified (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.AArch64.InvSounds)
    (hT : Weierstrass.CombOkW Spec.P521.curve 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start) :
    Verified AArch64.target
      (Impl.Ecdsa.AArch64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true verifyP521)
      (Spec.Ecdsa.P521.inst.verifyHashContract (AArch64.abi.withConsts P521Joint.consts) 80) :=
  verifyHash_verified_with hL hO hI hT (fun H _ => VG.Proof.Fe58.AArch64.dbl1_dok H) VG.Proof.Fe58.AArch64.Joint.dbl1_ct
    (fun H _ => VG.Proof.Fe58.AArch64.maddF_mok H) VG.Proof.Fe58.AArch64.Joint.maddF_ct
    dbl1_keepsV

end VG.Proof.Ecdsa.Verify.AArch64.P521
