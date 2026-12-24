module

public import VerifiedGarbage.Proof.MlKem.X86_64.EncMul
import VerifiedGarbage.Proof.MlKem.X86_64.DecMulV
import VerifiedGarbage.Proof.MlKem.X86_64.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.MlKem.X86_64.EncMul
meta import VerifiedGarbage.Proof.MlKem.X86_64.DecMulV
meta import VerifiedGarbage.Proof.MlKem.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Proof.Framework.Offset

/-!
# ML-KEM on x86-64: `vg_mlkem_encrypt_mul`, verified

The proof of `EncMul.lean` for each backend and rank, its constant time (one check: the rank is in `r9`),
and its contract implying the shared one of `Proof/MlKem/KpkeMulContract.lean`.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem

theorem encMul_correct {B : Bodies} {R : AccRep} {T : TabRep} (hB : BodiesOk B R T) {k : Nat} (hk : k ≤ 4) (hk0 : 0 < k)
    (hctl : ctlOk (encryptMul B) = true) (hfp : noFp (encryptMul B) = true) (s : State) (hs : (encMulRK k).pre s) :
    ∃ t s', Exec isa (encryptMul B) s t s' ∧ abiPreserved s s' ∧ (encMulRK k).post s s' := by
  obtain ⟨t, s', he, hg, hpost⟩ := EncMul.wp_all hs.1 hk hB hk0 hs.2 hfp
  exact ⟨t, s', he, abiPreserved_of_ctl hctl he hg, hpost⟩

/-- Both states have `k` in `r9`, so the rank is public too. -/
theorem encMul_agree {k : Nat} (s₁ s₂ : State) (h₁ : (encMulRK k).pre s₁) (h₂ : (encMulRK k).pre s₂)
    (hp : (encMulRK k).pub s₁ s₂) :
    X86_64.Taint.Agree (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rsp]) s₁ s₂ :=
  X86_64.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, h₁.2.trans h₂.2.symm, hp.2.2.2.2.2]

/-! The facts about the code, each checked once (on the literals of `Lit.lean`). -/

theorem encMulSse_ctl : ctlOk (encryptMul .sse) = true := by lit_decide

theorem encMulSse_fp : noFp (encryptMul .sse) = true := by lit_decide

theorem encMulSse_ct (k : Nat) : ConstantTime isa (encMulRK k).pre (encMulRK k).pub (encryptMul .sse) :=
  VG.Taint.constantTime (A := taint) _ encMul_agree (by taint_decide)

theorem encMulSse_correct {k : Nat} (hk : k = 3 ∨ k = 4) : ∀ s, (encMulRK k).pre s →
    ∃ t s', Exec isa (encryptMul .sse) s t s' ∧ abiPreserved s s' ∧ (encMulRK k).post s s' :=
  encMul_correct BodiesOk.sse (by omega) (by omega) encMulSse_ctl encMulSse_fp

end VG.Proof.MlKem.X86_64
