module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedInitialization
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseD
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCalls
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRoots
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.LazyInv
import VerifiedGarbage.Proof.Framework.AArch64.Syms

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg callAt)
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Spec.Sha3 (bytesAt)

/-- `Â`, and the first `a` tables of `s₁ ‖ s₂`. -/
structure LazyID (p : Params) (S : Nat) (σ : State) (a : Nat) (s : State) : Prop where
  im : IM p S σ s
  roots : StaticRoots S s
  tabs : TFam p s a (skB p σ)

theorem LazyID.step {p : Params} {S : Nat} {σ s t : State} {a : Nat}
    (h : LazyID p S σ a s) {ws : List (Ptr × Nat)}
    (hP : PPostB S s t ws) (hy : t.syms=s.syms) (hc : idChk p ws a=true)
    (hw : ∀ w∈ws,inB (sgW p) w.1 w.2=true) : LazyID p S σ a t := by
  simp only [idChk,Bool.and_eq_true] at hc
  obtain ⟨hi,h1⟩ := hc
  exact ⟨h.im.step hP hi,h.roots.step_layout h.im.st.lay hP hy hw,
    h.tabs.keep h.im.st.lay hP h1⟩

section
variable {p : Params} {S : Nat} {σ s : State}

/-- Table `j`. -/
theorem smallTable_step (hc : dChk p=true) {j : Nat} (hj : j<nTab p) (h : LazyID p S σ j s) :
    WP isa (smallTableAt p j) s (LazyID p S σ (j+1)) := by
  obtain ⟨c,ck⟩ := (dChk_spec hc).1 j hj
  simp only [tbChk,Bool.and_eq_true] at c
  have hw := c.1
  simp only [tabChk,Bool.and_eq_true] at hw
  refine WP.mono_syms (smallTableAt_ok h.im.st.lay c.1) fun t ⟨hP,ht⟩ hy => ?_
  have I := h.step hP hy c.2 (by simpa using hw.1.1.1.1.1.1)
  refine ⟨I.im,I.roots,I.tabs.snoc ?_⟩
  show PairTab p.η t.mem (pa t (tabP p j)) _
  rw [hP.pa (pS_bases _)]
  refine ht.ext fun i hi => ?_
  rw [← sLen_eq,sk_slice h.im.st (ck i hi)]

/-- The tables of `s₁ ‖ s₂`. -/
theorem secretTables_ok (hc : dChk p=true) (hs : LazyID p S σ 0 s) :
    WP isa (secretTables p) s (LazyID p S σ (nTab p)) := by
  have h := seqR_ok (I := fun j s => LazyID p S σ j s) (nTab p) 0
    (fun j _ hj s h => smallTable_step hc (by omega_using [hj]) h) s hs
  rw [Nat.zero_add] at h
  exact h

end

end VG.Proof.MlDsa.AArch64.Sign
