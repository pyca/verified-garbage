module

public import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.CT
public import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksTo.Verified
public import VerifiedGarbage.Proof.Gcm.OutOfPlaceContract
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Impl.AesGcm.X86_64.StreamTo
public import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.BlkCall
public import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.Contract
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

/-! ### `AesGcm.X86_64.StreamTo.Fn`, which only this module used -/

section

/-!
# AES-GCM streaming encryption out of place, x86-64: correctness

Untrusted: everything here is checked by Lean. The entry, the bytes that end
the block the text so far ends inside (if any), the whole blocks (if any),
and the bytes left (`encrypt_wp`).
-/

@[expose] public section

namespace VG.Proof.AesGcm.X86_64.StreamTo

open VG VG.X86_64 VG.Impl.AesGcm.X86_64.StreamTo
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)

theorem encrypt_wp {M : CtxMode} (T : BlkToFn M) (E : EncFn M) {s : State}
    (hpre : Proof.AesGcm.streamToPreM M s) : WP isa (encrypt T.fn E.fn) s (Done s) := by
  have hp := SP'.ofM hpre
  refine WP.seq (WP.mono_mx (by decide) (entry_ok hp) fun s₁ ⟨h11, hg, hk, hf, hrd, hwr⟩ hmx => ?_)
  have M₁ := mid_entry hp (hg _ (by decide) (by decide) (by decide))
    (fun r hr => hg r (by rintro rfl; simp [calleeSaved] at hr) (by rintro rfl; simp [calleeSaved] at hr)
      (by rintro rfl; simp [calleeSaved] at hr)) hk hf hrd hwr hmx
  exact WP.seq (WP.mono (head_ok hp E ⟨M₁, h11, hg _ (by decide) (by decide) (by decide)⟩)
    fun _ ⟨_, M₂⟩ => WP.seq (WP.mono (blocks_ok hp T M₂) fun _ ⟨_, M⟩ => rest_ok hp E M))

end VG.Proof.AesGcm.X86_64.StreamTo

end

end


/-!
# AES-GCM streaming encryption out of place, x86-64: `Verified`

Untrusted: everything here is checked by Lean. Correctness and constant time
of `vg_aes_gcm_stream_encrypt_to` calling any `vg_aes_gcm_encrypt_blocks_to`
`T` and `vg_aes_gcm_stream_encrypt` `E` (`BlkToFn`, `EncFn`), its code's
static facts (no load of `mxcsr`, `rsp` written only in frames, 2624 bytes
of stack), the shared contracts with a `scratch` buffer appended
(`streamEncryptToScratchContract`), and the shared contracts of
`Spec/Gcm/OutOfPlace.lean` in a frame of 2232 bytes holding the working
space (`Verified.stackArgScratch`): its 2192 bytes, a copy of the three
other stack arguments, and 16 more, for 4856 bytes of stack in all; for the
key contexts of `vg_aes_gcm_init` and `vg_aes_gcm_init_precomputed`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.StreamTo

open VG VG.X86_64 VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.StreamTo
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)

/-! ## The callees -/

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

theorem framed_xdepth {bytes m d : Nat} {c : Prog isa} (h : c.x86_64Depth ≤ d) :
    (Impl.StackScratch.X86_64.withStackArgScratch bytes m c).x86_64Depth ≤ d + bytes := by
  simp only [Impl.StackScratch.X86_64.withStackArgScratch, Code.x86_64Depth, X86_64.Instr.frameBytes]
  omega_using [h]

/-! ## The code -/

section
variable {M : CtxMode} (T : BlkToFn M) (E : EncFn M)

theorem encrypt_mx : (encrypt T.fn E.fn).allInstrs (fun i => !loadsMxcsr i) = true := by
  simp only [encrypt, head, blocks, rest, Code.allInstrs, T.mx, E.mx, Bool.true_and, Bool.and_true]
  decide +kernel

theorem encrypt_correct (s : State) (hs : (Proof.AesGcm.streamEncryptToX86_64M M).pre s) :
    ∃ t s', Exec isa (encrypt T.fn E.fn) s t s' ∧ abiPreserved s s' ∧ Proof.AesGcm.streamToPost s s' := by
  obtain ⟨t, s', he, hg, hp⟩ := encrypt_wp T E hs
  exact ⟨t, s', he, abiPreserved_of_exec (encrypt_mx T E) he hg, hp⟩

end

end VG.Proof.AesGcm.X86_64.StreamTo
