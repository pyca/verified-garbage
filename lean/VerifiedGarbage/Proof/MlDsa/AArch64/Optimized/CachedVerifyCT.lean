module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.CachedVerify
public import VerifiedGarbage.Proof.MlDsa.AArch64.Message.VerifyCT
public import VerifiedGarbage.Proof.MlDsa.AArch64.Message.VerifyCall
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.CachedVerifyPre
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlDsa.AArch64.Message.HashMu
import VerifiedGarbage.Proof.MlDsa.AArch64.Message.SignCorrect
import VerifiedGarbage.Proof.MlKem.Mem


/-! ## MlDsa.AArch64.Optimized.CachedVerifyCall -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.CachedVerify
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Message
open VG.Proof.MlDsa.Message
open VG.Proof.MlDsa.AArch64.Message
open VG.Proof.MlKem.AArch64 (Only)
open VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyForm)
open VG.Spec.Sha3 (bytesAt)

section
variable {p : Params} {s : State}

/-- The working space of the verification function on `μ`: after the 1 KiB. -/
abbrev rFnV (p : Params) (key : KeyForm) (s : State) : Region :=
  ⟨(cachedLay p s).X + BitVec.ofNat 64 1024, vScr p key⟩

theorem rFnV_within (p : Params) (key : KeyForm) (s : State) : Within (rFnV p key s) ⟨s.gpr .x6, vScrLen p key⟩ :=
  ⟨1024, by show s.gpr .x6 + BitVec.ofNat 64 0 + _ = _; rw [add_add],
    by simp only [vScr, vScrLen]; omega_using []⟩

/-- The saves are apart from it. -/
theorem sv_sScrV {p : Params} (hp : p ∈ params) (key : KeyForm) (s : State) {d n : Nat} (hd : d + n ≤ 88) :
    Region.Disjoint ⟨(cachedLay p s).X + BitVec.ofNat 64 904 + BitVec.ofNat 64 d, n⟩ (rFnV p key s) := by
  rw [add_add]
  have := vScr_lt hp key
  exact Offset.disjoint _ (.inl (by omega_using [hd])) (by omega_using [hd])
    (by simp only [vScr, vScrLen] at this ⊢; omega_using [this])

theorem mu_sScrV {p : Params} (hp : p ∈ params) (key : KeyForm) (s : State) :
    Region.Disjoint ⟨(cachedLay p s).MU, 64⟩ (rFnV p key s) := by
  have := vScr_lt hp key
  exact Offset.disjoint _ (.inl (by decide)) (by decide) (by simp only [vScr, vScrLen] at this ⊢; omega_using [this])

theorem mu_withinV (p : Params) (key : KeyForm) (s : State) :
    Within ⟨(cachedLay p s).MU, 64⟩ ⟨s.gpr .x6, vScrLen p key⟩ :=
  (within_off (cachedLay p s).X (d := 840) (n := 64) (k := 1024) (by omega_using [])).trans (cachedLay_X p key s)

end

end VG.Proof.MlDsa.AArch64.Optimized.CachedVerify

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.CachedVerify
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Message
open VG.Impl.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.Message
open VG.Proof.MlDsa.AArch64.Message
open VG.Proof.MlKem.AArch64 (Only wp_nil wp_movz)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

theorem cachedSaves_vals {p : Params} {s s1 : State} (o : Only [.x9] s s1) :
    ∀ j (hj : j < cachedVerifySaves.length), s1.gpr (cachedVerifySaves[j]'hj).1 = (cachedLay p s).vals.getD j 0 := by
  intro j hj
  have : j < 8 := hj
  rcases (by omega_using [this] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [cachedVerifySaves, Lay.vals, cachedLay, List.getElem_cons_zero, List.getElem_cons_succ, List.getD_cons_zero,
      List.getD_cons_succ] <;> exact o.get _

end VG.Proof.MlDsa.AArch64.Optimized.CachedVerify

end

/-! ## From `CachedVerifyRel.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.CachedVerify
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Message
open VG.Impl.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.Message
open VG.Proof.MlDsa.AArch64.Message
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
variable {p : Params}

/-- `μ` at `X + 840`. -/
def VMuOk (p : Params) (L : VG.Proof.MlDsa.AArch64.Message.Lay) (m : Mem) (t : State) : Prop :=
  bytesAt t.mem L.MU 64 = H (H (bytesAt m L.key p.pkLen) 64 ++ hdrBytes L ++
    bytesAt m L.ctx L.ctxLen.toNat ++ bytesAt m L.msg L.len.toNat) 64

/-- The public data of the contract, spelled out. -/
structure VPub (p : Params) (s₁ s₂ : State) : Prop where
  sp : s₁.sp = s₂.sp
  leak : leakBytes (bytesAt s₁.mem (s₁.gpr .x0) p.pkLen ++ bytesAt s₁.mem (s₁.gpr .x1) (s₁.gpr .x2).toNat ++
      bytesAt s₁.mem (s₁.gpr .x3) (s₁.gpr .x4).toNat ++ bytesAt s₁.mem (s₁.gpr .x5) p.sigLen) =
    leakBytes (bytesAt s₂.mem (s₂.gpr .x0) p.pkLen ++ bytesAt s₂.mem (s₂.gpr .x1) (s₂.gpr .x2).toNat ++
      bytesAt s₂.mem (s₂.gpr .x3) (s₂.gpr .x4).toNat ++ bytesAt s₂.mem (s₂.gpr .x5) p.sigLen)
  x0 : s₁.gpr .x0 = s₂.gpr .x0
  x1 : s₁.gpr .x1 = s₂.gpr .x1
  x2 : s₁.gpr .x2 = s₂.gpr .x2
  x3 : s₁.gpr .x3 = s₂.gpr .x3
  x4 : s₁.gpr .x4 = s₂.gpr .x4
  x5 : s₁.gpr .x5 = s₂.gpr .x5
  x6 : s₁.gpr .x6 = s₂.gpr .x6
  x7 : s₁.gpr .x7 = s₂.gpr .x7

end VG.Proof.MlDsa.AArch64.Optimized.CachedVerify

end

/-! ## From `CachedVerifyHash.lean` -/

/-! ## From `CachedVerifyCT.lean` -/
