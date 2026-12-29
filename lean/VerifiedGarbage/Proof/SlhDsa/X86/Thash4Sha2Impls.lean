module

public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Sha2Verified
public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Impl
public import VerifiedGarbage.Proof.Sha256.X86.Variants.Interface
public import VerifiedGarbage.Proof.Framework.X86.ScrubCall
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: the implementations over SHA-256's variants, which only the registration binds

/-!
# SLH-DSA on x86 (32-bit): the implementations of SHA2's `thash4`

One `thash4` for each implementation of SHA-256's compression function on x86
(`Proof.Variants.Sha256.X86.variants`: the SHA extensions', then the scalar
one): its code calls the backend's compression function (`Thash4Sha2.thash4
b.cmpN b.cmpC`), and meets `thash4Contract sha2Fam 16 36` (`verified`), never
writes `esp` but in its frames and calls (`nosp`), takes 36 bytes of stack
(`stack`), and meets what the cleanup of a function that calls it needs of it
(`side`: `X86.Scrub.calleeSide … 36`); and the same of its `thash1`
(`Thash4Sha2.thash1 b.cmpN b.cmpC`, lane 0 alone: `thash4Contract sha2Fam 16
36 1`). `ofBackend b` is them as a `Thash4Impl`, with the suffix of the
backend.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Thash4Sha2

open VG VG.X86

set_option linter.unusedSimpArgs false in
/-- What the cleanup of a caller needs of `thash4` with the compression
function `c`, from what `c` states of itself. -/
theorem side_of {name : String} {c : Prog isa} (hc : VG.X86.calleeOk c = true) (hs : stackUse c = 0) :
    VG.X86.Scrub.calleeSide (Impl.SlhDsa.X86.Thash4Sha2.thash4 name c) 36 = true := by
  obtain ⟨h₁, h₂, h₃⟩ := (VG.X86.calleeOk_iff c).mp hc
  rw [VG.X86.Scrub.calleeSide_iff, VG.X86.calleeOk_iff]
  refine ⟨by rw [thash4_stack, hs], ?_, ?_, ?_⟩
  · simp only [Impl.SlhDsa.X86.Thash4Sha2.thash4, Impl.MlKem.X86.leaf, Impl.SlhDsa.X86.Thash4Sha2.lane,
      Impl.SlhDsa.X86.Thash4Sha2.build, Impl.MlKem.X86.callWith, noIcall, h₁, Bool.and_true]
  · simp only [Impl.SlhDsa.X86.Thash4Sha2.thash4, Impl.MlKem.X86.leaf, Impl.SlhDsa.X86.Thash4Sha2.lane,
      Impl.SlhDsa.X86.Thash4Sha2.build, Impl.MlKem.X86.callWith, Code.allInstrs, h₂, Bool.and_true, Bool.true_and,
      Bool.and_eq_true]
    decide
  · have hc : fpOk (Impl.MlKem.X86.callWith [.ecx, .edx, .ebx, .eax] name c) = true :=
      fpOk_frame (fpOk_call.trans h₃)
    refine fpOk_frame ?_
    rw [fpOk_seq, fpOk_seq, fpOk_loop, Impl.SlhDsa.X86.Thash4Sha2.lane, fpOk_seq, fpOk_seq, hc]
    decide +kernel

set_option linter.unusedSimpArgs false in
/-- The same of `thash1`. -/
theorem side1_of {name : String} {c : Prog isa} (hc : VG.X86.calleeOk c = true) (hs : stackUse c = 0) :
    VG.X86.Scrub.calleeSide (Impl.SlhDsa.X86.Thash4Sha2.thash1 name c) 36 = true := by
  obtain ⟨h₁, h₂, h₃⟩ := (VG.X86.calleeOk_iff c).mp hc
  rw [VG.X86.Scrub.calleeSide_iff, VG.X86.calleeOk_iff]
  refine ⟨by rw [thash1_stack, hs], ?_, ?_, ?_⟩
  · simp only [Impl.SlhDsa.X86.Thash4Sha2.thash1, Impl.MlKem.X86.leaf, Impl.SlhDsa.X86.Thash4Sha2.lane,
      Impl.SlhDsa.X86.Thash4Sha2.build, Impl.MlKem.X86.callWith, noIcall, h₁, Bool.and_true]
  · simp only [Impl.SlhDsa.X86.Thash4Sha2.thash1, Impl.MlKem.X86.leaf, Impl.SlhDsa.X86.Thash4Sha2.lane,
      Impl.SlhDsa.X86.Thash4Sha2.build, Impl.MlKem.X86.callWith, Code.allInstrs, h₂, Bool.and_true, Bool.true_and,
      Bool.and_eq_true]
    decide
  · have hc : fpOk (Impl.MlKem.X86.callWith [.ecx, .edx, .ebx, .eax] name c) = true :=
      fpOk_frame (fpOk_call.trans h₃)
    refine fpOk_frame ?_
    rw [fpOk_seq, fpOk_seq, Impl.SlhDsa.X86.Thash4Sha2.lane, fpOk_seq, fpOk_seq, hc]
    decide +kernel

section
variable (b : Proof.Sha256.X86.Variants.Backend)

/-- `thash4` with the backend's compression function. -/
abbrev code : Prog isa := Impl.SlhDsa.X86.Thash4Sha2.thash4 b.cmpN b.cmpC

theorem verified : Verified X86.target (code b) (thash4Contract sha2Fam 16 36) := verified_of b.cmp b.cmpSp b.cmpFp b.cmpStack

theorem nosp : NoSp (code b) := thash4_nosp b.cmpSp

theorem stack : stackUse (code b) = 36 := by rw [thash4_stack, b.cmpStack]

theorem side : VG.X86.Scrub.calleeSide (code b) 36 = true := side_of b.cmpScrub b.cmpStack

/-- `thash1` with the backend's compression function. -/
abbrev code1 : Prog isa := Impl.SlhDsa.X86.Thash4Sha2.thash1 b.cmpN b.cmpC

theorem verified1 : Verified X86.target (code1 b) (thash4Contract sha2Fam 16 36 1) :=
  verified1_of b.cmp b.cmpSp b.cmpFp b.cmpStack

theorem nosp1 : NoSp (code1 b) := thash1_nosp b.cmpSp

theorem fp : noFp (code b) = true := thash4_fp b.cmpFp

theorem fp1 : noFp (code1 b) = true := thash1_fp b.cmpFp

theorem side1 : VG.X86.Scrub.calleeSide (code1 b) 36 = true := side1_of b.cmpScrub b.cmpStack

end

/-- SHA2's `thash4` over the backend `b`, with the suffix of the names of
the functions emitted with it: the registration emits a SHA2 function for
each of SHA-256's variants (`Proof.Variants.Sha256.X86.variants`), best
first. -/
def ofBackend (b : Proof.Sha256.X86.Variants.Backend) : Thash4Impl .sha2 16 :=
  ⟨b.suffix, code b, 36, verified b, nosp b, Nat.le_refl _, side b, code1 b, verified1 b, nosp1 b, side1 b, fp b, fp1 b⟩

end VG.Proof.SlhDsa.X86.Thash4Sha2
