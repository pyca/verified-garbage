module

import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.MlKem.X86_64.NttR.ZmLit
meta import VerifiedGarbage.Proof.MlKem.X86_64.NttR.ZmLit
public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeEnc
public import VerifiedGarbage.Proof.MlKem.X86_64.KgMul16
import VerifiedGarbage.Proof.MlKem.X86_64.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeBodiesY
meta import VerifiedGarbage.Proof.MlKem.X86_64.EncAvx2
meta import VerifiedGarbage.Proof.MlKem.X86_64.Lit
public import VerifiedGarbage.Proof.MlKem.X86_64.CompressEncodeAvx2

/-! ### `MlKem.X86_64.CompressMul`, which this module and modules that import it used -/

section

/-!
# ML-KEM on x86-64: what a compression may leak

The public inputs of `vg_mlkem*_compress_encode` as registers (`cm_pub`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64

/-- The public inputs of a compression: its pointers and `len`, and `d`. -/
theorem cm_pub {ws : List Nat} (s₁ s₂ : State) (_ : (compressEncodeWK ws).pre s₁) (_ : (compressEncodeWK ws).pre s₂)
    (hp : (compressEncodeWK ws).pub s₁ s₂) : taint.Agree (regsLo [.rdi, .rdx, .rcx, .rsp] [.rsi]) s₁ s₂ :=
  agree_regsLo (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1])
    fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact hp.2.2.2.2

end VG.Proof.MlKem.X86_64

end

end

/-!
# ML-KEM on x86-64: `vg_mlkem768_kpke_encrypt`, verified

The proofs of `EncAvx2.lean` and `Enc512.lean` for ML-KEM-768, with either
backend, and its constant time.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem

theorem kpkeEnc_agree (L : Kem) (s₁ s₂ : State) (_ : (kpkeEncK L).pre s₁) (_ : (kpkeEncK L).pre s₂)
    (hp : (kpkeEncK L).pub s₁ s₂) :
    X86_64.Taint.Agree (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rsp]) s₁ s₂ :=
  X86_64.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2]

/-- Whatever the size of the working space. -/
theorem kpkeEnc768_ct (z : Nat) (M : KMul) :
    ConstantTime isa (kpkeEncK (kem768.withZl z)).pre (kpkeEncK (kem768.withZl z)).pub (M.enc kem768) := by
  cases M
  all_goals exact VG.Taint.constantTime (A := taint) _ (kpkeEnc_agree (kem768.withZl z)) (by taint_decide)

theorem kpkeEnc768_ctl : ctlOk (KMul.avx2.enc kem768) = true ∧ ctlOk (KMul.avx512.enc kem768) = true := by lit_decide

/-- Whatever the size of the working space, if it is long enough. -/
theorem kpkeEnc768_correct {z : Nat} (hz : 9216 ≤ z) (M : KMul) (s : State) (hs : (kpkeEncK (kem768.withZl z)).pre s) :
    ∃ t s', Exec isa (M.enc kem768) s t s' ∧ abiPreserved s s' ∧ (kpkeEncK (kem768.withZl z)).post s s' := by
  cases M with
  | avx2 =>
    obtain ⟨t, s', he, hg, hq⟩ := Y.wp_enc (KpkeEnc.ep hs) ⟨.inl ⟨rfl, rfl, rfl⟩, hz⟩
    exact ⟨t, s', he, abiPreserved_of_ctl kpkeEnc768_ctl.1 he hg, hq⟩
  | avx512 =>
    obtain ⟨t, s', he, hg, hq⟩ := Z.wp_enc (KpkeEnc.ep hs) ⟨.inl ⟨rfl, rfl, rfl⟩, hz⟩
    exact ⟨t, s', he, abiPreserved_of_ctl kpkeEnc768_ctl.2 he hg, hq⟩

end VG.Proof.MlKem.X86_64
