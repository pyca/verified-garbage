module

public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeDec
public import VerifiedGarbage.Proof.MlKem.X86_64.DecMul
import VerifiedGarbage.Proof.MlKem.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PowLit
meta import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.MlKem.X86_64.NttR.ZmLit
meta import VerifiedGarbage.Proof.MlKem.X86_64.NttR.ZmLit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeAcc
public import VerifiedGarbage.Proof.MlKem.Kpke16Contract
meta import VerifiedGarbage.Proof.MlKem.X86_64.DecAvx2
meta import VerifiedGarbage.Proof.MlKem.X86_64.Lit

/-!
# ML-KEM on x86-64: `vg_mlkem768_kpke_decrypt`, verified

The proof of `KpkeDec.lean` for each backend, its constant time, and its
contract implying the shared one of `Proof/MlKem/Kpke16Contract.lean`.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem

theorem kpkeDec_agree (L : Kem) (s₁ s₂ : State) (_ : (kpkeDecK L).pre s₁) (_ : (kpkeDecK L).pre s₂)
    (hp : (kpkeDecK L).pub s₁ s₂) :
    X86_64.Taint.Agree (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .rsp]) s₁ s₂ :=
  X86_64.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]

theorem kpkeDec768_ct (M : KMul) :
    ConstantTime isa (kpkeDecK kem768).pre (kpkeDecK kem768).pub (M.dec kem768) := by
  cases M
  all_goals exact VG.Taint.constantTime (A := taint) _ (kpkeDec_agree kem768) (by taint_decide)

theorem kpkeDec768_ctl : ctlOk (KMul.avx2.dec kem768) = true ∧ ctlOk (KMul.avx512.dec kem768) = true := by lit_decide

theorem kpkeDec768_correct (M : KMul) (s : State) (hs : (kpkeDecK kem768).pre s) :
    ∃ t s', Exec isa (M.dec kem768) s t s' ∧ abiPreserved s s' ∧ (kpkeDecK kem768).post s s' := by
  cases M with
  | avx2 =>
    obtain ⟨t, s', he, hg, hq⟩ := Y.wp_dec hs ⟨.inl ⟨rfl, rfl, rfl⟩, by decide⟩
    exact ⟨t, s', he, abiPreserved_of_ctl kpkeDec768_ctl.1 he hg, hq⟩
  | avx512 =>
    obtain ⟨t, s', he, hg, hq⟩ := Z.wp_dec hs ⟨.inl ⟨rfl, rfl, rfl⟩, by decide⟩
    exact ⟨t, s', he, abiPreserved_of_ctl kpkeDec768_ctl.2 he hg, hq⟩

end VG.Proof.MlKem.X86_64
