module

import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.MlKem.X86_64.NttR.ZmLit
meta import VerifiedGarbage.Proof.MlKem.X86_64.NttR.ZmLit
public import VerifiedGarbage.Impl.MlKem1024.X86_64.Kem
public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeEnc
public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeEncV
import VerifiedGarbage.Proof.MlKem.X86_64.Lit
public import VerifiedGarbage.Proof.MlKem.X86_64.EncBase
meta import VerifiedGarbage.Proof.MlKem.X86_64.EncAvx2
meta import VerifiedGarbage.Proof.MlKem.X86_64.Lit

/-! ### `MlKem1024.X86_64.CompressMul`, which only this module used -/

/-!
# ML-KEM-1024 on x86-64: `vg_mlkem1024_kpke_encrypt`, verified

The proof of `Proof/MlKem/X86_64/KpkeEnc.lean` for ML-KEM-1024 with AVX2,
its constant time, and its contract implying the shared one of
`Proof/MlKem/Kpke16Contract.lean`.
-/

@[expose] public section

namespace VG.Proof.MlKem1024.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem1024.X86_64
open VG.Proof.MlKem.X86_64
open VG.Spec.MlKem
open VG.Proof.MlKem

/-- Whatever the size of the working space. -/
theorem kpkeEnc1024_ct (z : Nat) (M : KMul) :
    ConstantTime isa (kpkeEncK (kem1024.withZl z)).pre (kpkeEncK (kem1024.withZl z)).pub (M.enc kem1024) := by
  cases M
  all_goals exact VG.Taint.constantTime (A := taint) _ (kpkeEnc_agree (kem1024.withZl z)) (by taint_decide)

theorem kpkeEnc1024_ctl : ctlOk (KMul.avx2.enc kem1024) = true ∧ ctlOk (KMul.avx512.enc kem1024) = true := by lit_decide

/-- Whatever the size of the working space, if it is long enough. -/
theorem kpkeEnc1024_correct {z : Nat} (hz : 9216 ≤ z) (M : KMul) (s : State) (hs : (kpkeEncK (kem1024.withZl z)).pre s) :
    ∃ t s', Exec isa (M.enc kem1024) s t s' ∧ abiPreserved s s' ∧ (kpkeEncK (kem1024.withZl z)).post s s' := by
  cases M with
  | avx2 =>
    obtain ⟨t, s', he, hg, hq⟩ := Y.wp_enc (KpkeEnc.ep hs) ⟨.inr ⟨rfl, rfl, rfl⟩, hz⟩
    exact ⟨t, s', he, abiPreserved_of_ctl kpkeEnc1024_ctl.1 he hg, hq⟩
  | avx512 =>
    obtain ⟨t, s', he, hg, hq⟩ := Z.wp_enc (KpkeEnc.ep hs) ⟨.inr ⟨rfl, rfl, rfl⟩, hz⟩
    exact ⟨t, s', he, abiPreserved_of_ctl kpkeEnc1024_ctl.2 he hg, hq⟩

end VG.Proof.MlKem1024.X86_64
