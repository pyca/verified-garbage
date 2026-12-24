module

public import VerifiedGarbage.Proof.MlKem.X86_64.DecMul
import VerifiedGarbage.Proof.MlKem.X86_64.Lit
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
public import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.MlKem.X86_64.DecMul
meta import VerifiedGarbage.Proof.MlKem.X86_64.Lit
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
meta import VerifiedGarbage.Proof.Framework.Offset

/-!
# ML-KEM on x86-64: `vg_mlkem768_decrypt_mul` and `vg_mlkem1024_decrypt_mul`, verified

The proof of `DecMul.lean` for each backend and rank, its constant time,
and its contract implying the shared one of `Proof/MlKem/KpkeMulContract.lean`.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem

theorem decMul_correct {B : Bodies} {R : AccRep} {T : TabRep} (hB : BodiesOk B R T) {k : Nat} (hk : k ≤ 4) (hk0 : 0 < k)
    (hctl : ctlOk (decryptMul B) = true) (hfp : noFp (decryptMul B) = true) (s : State) (hs : (decMulRK k).pre s) :
    ∃ t s', Exec isa (decryptMul B) s t s' ∧ abiPreserved s s' ∧ (decMulRK k).post s s' := by
  obtain ⟨t, s', he, hg, hpost⟩ := DecMul.wp_all hs.1 hk hB hk0 hs.2 hfp
  exact ⟨t, s', he, abiPreserved_of_ctl hctl he hg, hpost⟩

/-- Both states have `k` in `r8`, so the rank is public too. -/
theorem decMul_agree {k : Nat} (s₁ s₂ : State) (h₁ : (decMulRK k).pre s₁) (h₂ : (decMulRK k).pre s₂)
    (hp : (decMulRK k).pub s₁ s₂) :
    X86_64.Taint.Agree (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]) s₁ s₂ :=
  X86_64.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, h₁.2.trans h₂.2.symm,
      hp.2.2.2.2]

theorem decMulSse_ct (k : Nat) : ConstantTime isa (decMulRK k).pre (decMulRK k).pub (decryptMul .sse) :=
  VG.Taint.constantTime (A := taint) _ decMul_agree (by taint_decide)

/-! The facts about the code, each checked once (on the literals of `Lit.lean`): the registers
the inlined code writes, which depends only on the backend, and the loads of MXCSR. -/

theorem decMulSse_ctl : ctlOk (decryptMul .sse) = true := by lit_decide

theorem decMulSse_fp : noFp (decryptMul .sse) = true := by lit_decide

theorem decMulSse_correct {k : Nat} (hk : k = 3 ∨ k = 4) : ∀ s, (decMulRK k).pre s →
    ∃ t s', Exec isa (decryptMul .sse) s t s' ∧ abiPreserved s s' ∧ (decMulRK k).post s s' :=
  decMul_correct BodiesOk.sse (by omega) (by omega) decMulSse_ctl decMulSse_fp

end VG.Proof.MlKem.X86_64
