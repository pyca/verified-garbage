module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Thash4
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.RISCV64.Lit
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint

-- separate module: it builds in parallel with the proof of correctness (`Thash4Correct`).

/-!
# SLH-DSA on RISC-V: the SHAKE `thash`, constant time

The taint analysis (`VG.RISCV64.taint`) proves every `thash` constant time
from its pointers, `stride` and `len` (`a0`–`a4`), with the permutation's code
in it: the permutation saves and restores `s0` and `s1` through its frame,
which the analysis then takes to be secret, but `thash` keeps nothing in
them.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Thash4

open VG VG.RISCV64

theorem taint (L n : Nat) (hL : L = 1 ∨ L = 4) (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    ∃ h, (taint.check (Taint.ofRegs [.a0, .a1, .a2, .a3, .a4])
      (Impl.SlhDsa.RISCV64.Thash4.thash L n) h).isSome = true := by
  rcases hL with rfl | rfl <;> rcases hn with rfl | rfl | rfl
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩

theorem ct (F : Thash4Fam) (L n : Nat) (hL : L = 1 ∨ L = 4) (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    ConstantTime isa (thash4Contract F L n).pre (thash4Contract F L n).pub
      (Impl.SlhDsa.RISCV64.Thash4.thash L n) := by
  obtain ⟨h, hc⟩ := taint L n hL hn
  refine VG.Taint.constantTime_of_exists (A := VG.RISCV64.taint) (Taint.ofRegs [.a0, .a1, .a2, .a3, .a4])
    (fun s₁ s₂ _ _ ⟨h0, h1, h2, h3, h4, hsp⟩ => ⟨hsp, fun r hr => ?_⟩) ⟨h, hc⟩
  simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  exacts [h0, h1, h2, h3, h4]

end VG.Proof.SlhDsa.RISCV64.Thash4
