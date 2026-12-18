module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Thash4
public import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Vector

-- separate module: it builds in parallel with the proof of correctness (`Thash4Correct`).

/-!
# SLH-DSA on PPC64LE: `thash4`, constant time

The taint analysis with the vector instructions (`vectorTaint`) proves every
`thash4` and `thash2` constant time from its pointers, `stride` and `len` (`r3`–`r7`),
with the permutation's code in it: the code keeps its variables in
registers the permutation never writes (`r21`–`r29`), so they are public
after each call.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Thash4

open VG VG.PPC64LE

theorem taint (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    ∃ h, (vectorTaint.check (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7])
      (Impl.SlhDsa.PPC64LE.Thash4.thash4 n) h).isSome = true := by
  rcases hn with rfl | rfl | rfl
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩

theorem ct (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    ConstantTime isa (thash4Contract shakeFam n).pre (thash4Contract shakeFam n).pub
      (Impl.SlhDsa.PPC64LE.Thash4.thash4 n) :=
  let ⟨_, h⟩ := taint n hn
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7])
    (fun _ _ _ _ h => ⟨h.2.2.2.2.2, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2.1
      · exact h.2.2.2.2.1⟩) h

theorem taint2 (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    ∃ h, (vectorTaint.check (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7])
      (Impl.SlhDsa.PPC64LE.Thash4.thash2 n) h).isSome = true := by
  rcases hn with rfl | rfl | rfl
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩

theorem ct2 (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    ConstantTime isa (thash1Contract shakeFam n).pre (thash1Contract shakeFam n).pub
      (Impl.SlhDsa.PPC64LE.Thash4.thash2 n) :=
  let ⟨_, h⟩ := taint2 n hn
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7])
    (fun _ _ _ _ h => ⟨h.2.2.2.2.2, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2.1
      · exact h.2.2.2.2.1⟩) h

end VG.Proof.SlhDsa.PPC64LE.Thash4
