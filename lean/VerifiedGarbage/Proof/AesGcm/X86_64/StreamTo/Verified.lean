module

public import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.CT
public import VerifiedGarbage.Impl.AesGcm.X86_64
public import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksTo.Verified
public import VerifiedGarbage.Proof.Gcm.OutOfPlaceContract
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.BlkCall
import VerifiedGarbage.Proof.AesGcm.X86_64.VerifiedP
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.Framework.TaintBatch
import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
import VerifiedGarbage.Proof.AesGcm.ScratchP
public import VerifiedGarbage.Spec.Gcm.OutOfPlace
import VerifiedGarbage.Proof.AesGcm.Scratch
import VerifiedGarbage.Proof.Framework.Omega

/-!
# AES-GCM on x86-64: code in a frame of its stack arguments

Untrusted: everything here is checked by Lean. `withStackArgScratch bytes m c`
loads no `mxcsr` if `c` does not (`framed_mx`), and uses at most `bytes`
bytes of stack more than `c` (`framed_xdepth`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.StreamTo

open VG VG.X86_64 VG.Impl.AesGcm.X86_64
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)

theorem framed_mx {bytes m : Nat} {c : Prog isa} (h : c.allInstrs (fun i => !loadsMxcsr i) = true) :
    (Impl.StackScratch.X86_64.withStackArgScratch bytes m c).allInstrs (fun i => !loadsMxcsr i) = true := by
  have hc : ((List.range m).flatMap (Impl.StackScratch.X86_64.copyArg bytes)).all (fun i => !loadsMxcsr i) =
      true :=
    List.all_eq_true.mpr fun i hi => by
      obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hi
      simp only [Impl.StackScratch.X86_64.copyArg, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> rfl
  rw [Code.allInstrs_eq] at h ⊢
  simp only [Impl.StackScratch.X86_64.withStackArgScratch, Impl.StackScratch.X86_64.setArgs, instrs,
    List.all_append, List.all_cons, List.all_nil, h, hc, Bool.and_true, Bool.true_and]
  rfl

theorem framed_fp {bytes m : Nat} {c : Prog isa} (h : c.allInstrs (fun i => !Taint.clobbers i .rbp) = true) :
    (Impl.StackScratch.X86_64.withStackArgScratch bytes m c).allInstrs (fun i => !Taint.clobbers i .rbp) = true := by
  have hc : ((List.range m).flatMap (Impl.StackScratch.X86_64.copyArg bytes)).all (fun i => !Taint.clobbers i .rbp) =
      true :=
    List.all_eq_true.mpr fun i hi => by
      obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hi
      simp only [Impl.StackScratch.X86_64.copyArg, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> rfl
  rw [Code.allInstrs_eq] at h ⊢
  simp only [Impl.StackScratch.X86_64.withStackArgScratch, Impl.StackScratch.X86_64.setArgs, instrs,
    List.all_append, List.all_cons, List.all_nil, h, hc, Bool.and_true, Bool.true_and]
  rfl

theorem framed_xdepth {bytes m d : Nat} {c : Prog isa} (h : c.x86_64Depth ≤ d) :
    (Impl.StackScratch.X86_64.withStackArgScratch bytes m c).x86_64Depth ≤ d + bytes := by
  simp only [Impl.StackScratch.X86_64.withStackArgScratch, Code.x86_64Depth, X86_64.Instr.frameBytes, Nat.max_le]
  omega_using [h]

end VG.Proof.AesGcm.X86_64.StreamTo
