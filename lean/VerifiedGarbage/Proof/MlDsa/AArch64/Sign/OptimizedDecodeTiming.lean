module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedDecode
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Rel
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttCallTiming
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.Framework.AArch64.Syms

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg callAt seqR)
open VG.Proof.MlDsa.AArch64.Optimized

/-- Static artifact addresses are public; secret polynomial contents are not. -/
def RootSymbolsEq (x y : State) : Prop :=
  x.syms "VG_MLDSA_NTT_EXPANDED"=y.syms "VG_MLDSA_NTT_EXPANDED" ∧
  x.syms "VG_MLDSA_INV_FOLDED"=y.syms "VG_MLDSA_INV_FOLDED"

def RootRS (p : Params) (S : Nat) (E I : State → State → Prop) (x y : State) : Prop :=
  RS p S E I x y ∧ RootSymbolsEq x y

/-- Functional phase proofs supply the next semantic invariant; the symbol
map is preserved by execution itself, independently of the register frame. -/
theorem liftRootT {p : Params} {S : Nat} {E I J : State → State → Prop} {code : Prog isa}
    (hi : ∀ σ s,I σ s → St p S σ s ∧ StaticRoots S s)
    (hw : ∀ σ s,(signK p S).pre σ → I σ s → WP isa code s (J σ))
    (ht : RelCT isa (fun x y => LRel S (sgR p) (sgW p) x y ∧ StaticRoots S x ∧ StaticRoots S y ∧ RootSymbolsEq x y)
      code fun _ _ => True) : RelCT isa (RootRS p S E I) code (RootRS p S E J) := by
  intro x y tx ty x' y' h ex ey
  obtain ⟨σ,τ,hσ,hτ,hpub,he,hx,hy⟩ := h.1
  have htrace := (ht _ _ _ _ _ _ ⟨lrel_of hpub (hi _ _ hx).1 (hi _ _ hy).1,
    (hi _ _ hx).2,(hi _ _ hy).2,h.2⟩ ex ey).1
  obtain ⟨_,u,eu,hu⟩ := hw σ x hσ hx
  obtain ⟨_,v,ev,hv⟩ := hw τ y hτ hy
  obtain ⟨_,rfl⟩ := Exec.det ex eu
  obtain ⟨_,rfl⟩ := Exec.det ey ev
  exact ⟨htrace,⟨σ,τ,hσ,hτ,hpub,he,hu,hv⟩,by simpa only [RootSymbolsEq,VG.AArch64.Exec.syms ex,VG.AArch64.Exec.syms ey] using h.2⟩

/-- The tables of the secret vectors leak only the public layout. -/
theorem secretTables_tr {S : Nat} {p : Params} (hc : dChk p=true) {E : State → State → Prop} :
    RelCT isa (RootRS p S E (LazyID p S · 0)) (secretTables p) (RootRS p S E (LazyID p S · (nTab p))) := by
  unfold secretTables
  simpa only [Nat.zero_add] using
    seqR_tr (Q := fun j => RootRS p S E (LazyID p S · j)) (nTab p) 0
      (fun j _ hj => liftRootT (fun _ _ h => ⟨h.im.st,h.roots⟩)
        (fun _ _ _ h => smallTable_step hc (by omega_using [hj]) h) (by
          have h := ((dChk_spec hc).1 j (by omega_using [hj])).1
          simp only [tbChk,Bool.and_eq_true] at h
          exact RelCT.mono (smallTableAt_tr h.1) (fun _ _ h => h.1) fun _ _ h => h))

end VG.Proof.MlDsa.AArch64.Sign
