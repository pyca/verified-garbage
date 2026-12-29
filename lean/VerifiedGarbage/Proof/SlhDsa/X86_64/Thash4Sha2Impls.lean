module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Impl
public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Verified
public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Seq
public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2One
public import VerifiedGarbage.Proof.Variants.Sha256Compress.X86_64
import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Lit
public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Impls
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Lit
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Verified
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

-- separate module: the variant list (`Proof/Variants/SlhDsaSha2/X86_64.lean`) only names the implementations; their records and the facts they are built from are the algorithm's proofs.

/-!
# SLH-DSA on x86-64: the implementations of SHA2's `thash4`

The baseline (`base16`): the scalar SHA-256 compression function, called once
for each lane (`Thash4Sha2.seqStep`), whose calls take 8 bytes of stack; its
proof (`Thash4Sha2.seq_ok`, `Thash4Sha2.verified_of`), constant time by the
taint analysis, and the facts a call of it needs. The same with the
compression function of the SHA extensions (`shani16`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Thash4Sha2

open VG VG.X86_64
open VG.Impl.SlhDsa.X86_64.Thash4Sha2 (thash4 seqStep thash1 oneStep)
open VG.Impl.Sha256.X86_64.Stream (Callee)
open VG.Proof.SlhDsa.X86_64 (sha2Fam thash4Contract Thash4Impl Thash1Impl nosp_of)
open VG.Proof.SlhDsa.X86_64.Thash4Avx (τ₀)

theorem seqScalar_ct : ConstantTime isa (thash4Contract sha2Fam 16 8).pre (thash4Contract sha2Fam 16 8).pub
    (thash4 (seqStep Callee.scalar.name Callee.scalar.code)) :=
  VG.Taint.constantTime (A := taint) τ₀ (fun _ _ h₁ h₂ hp => agree₀ h₁ h₂ hp) (by taint_decide)

theorem seqScalar_mx : (thash4 (seqStep Callee.scalar.name Callee.scalar.code)).allInstrs
    (fun i => !loadsMxcsr i) = true := by
  change Thash4Sha2Lit.seqScalar.allInstrs _ = true; lit_decide

theorem seqScalar_keeps : ((instrs (thash4 (seqStep Callee.scalar.name Callee.scalar.code))).all
    fun i => !Taint.clobbers i .rsp) = true := by
  rw [← Code.allInstrs_eq]; change Thash4Sha2Lit.seqScalar.allInstrs _ = true; lit_decide

theorem seqScalar_depth : (thash4 (seqStep Callee.scalar.name Callee.scalar.code)).depth = 1 := by
  change Thash4Sha2Lit.seqScalar.depth = 1; lit_decide

/-- The baseline: the scalar compression function, once for each lane. -/
def base16 : Thash4Impl .sha2 16 :=
  ⟨"", thash4 (seqStep Callee.scalar.name Callee.scalar.code), 8,
    verified_of (fun _ hp => seq_ok hp (Nat.le_refl _) (so := 112) (by decide)
      Proof.Variants.Sha256Compress.X86_64.scalar.okS) seqScalar_mx seqScalar_ct,
    nosp_of seqScalar_keeps, by rw [seqScalar_depth], by decide, seqScalar_mx, .sse,
    by exact (show X86_64.Scrub.calleeSide Thash4Sha2Lit.seqScalar
      (Impl.Scrub.X86_64.VecLevel.sse).level 16 = true by lit_decide), by decide⟩

theorem seqShaNi_ct : ConstantTime isa (thash4Contract sha2Fam 16 8).pre (thash4Contract sha2Fam 16 8).pub
    (thash4 (seqStep Callee.shani.name Callee.shani.code)) :=
  VG.Taint.constantTime (A := taint) τ₀ (fun _ _ h₁ h₂ hp => agree₀ h₁ h₂ hp) (by taint_decide)

theorem seqShaNi_mx : (thash4 (seqStep Callee.shani.name Callee.shani.code)).allInstrs
    (fun i => !loadsMxcsr i) = true := by
  change Thash4Sha2Lit.seqShaNi.allInstrs _ = true; lit_decide

theorem seqShaNi_keeps : ((instrs (thash4 (seqStep Callee.shani.name Callee.shani.code))).all
    fun i => !Taint.clobbers i .rsp) = true := by
  rw [← Code.allInstrs_eq]; change Thash4Sha2Lit.seqShaNi.allInstrs _ = true; lit_decide

theorem seqShaNi_depth : (thash4 (seqStep Callee.shani.name Callee.shani.code)).depth = 1 := by
  change Thash4Sha2Lit.seqShaNi.depth = 1; lit_decide

/-- The compression function of the SHA extensions, once for each lane. -/
def shani16 : Thash4Impl .sha2 16 :=
  ⟨"_shani", thash4 (seqStep Callee.shani.name Callee.shani.code), 8,
    verified_of (fun _ hp => seq_ok hp (Nat.le_refl _) (so := 0) (by decide)
      Proof.Variants.Sha256Compress.X86_64.shaNi.okS) seqShaNi_mx seqShaNi_ct,
    nosp_of seqShaNi_keeps, by rw [seqShaNi_depth], by decide, seqShaNi_mx, .sse,
    by exact (show X86_64.Scrub.calleeSide Thash4Sha2Lit.seqShaNi
      (Impl.Scrub.X86_64.VecLevel.sse).level 16 = true by lit_decide), by decide⟩

theorem oneScalar_ct : ConstantTime isa (thash4Contract sha2Fam 16 8).pre (thash4Contract sha2Fam 16 8).pub
    (thash1 (oneStep Callee.scalar.name Callee.scalar.code)) :=
  VG.Taint.constantTime (A := taint) τ₀ (fun _ _ h₁ h₂ hp => agree₀ h₁ h₂ hp) (by taint_decide)

theorem oneScalar_mx : (thash1 (oneStep Callee.scalar.name Callee.scalar.code)).allInstrs
    (fun i => !loadsMxcsr i) = true := by
  change Thash4Sha2Lit.oneScalar.allInstrs _ = true; lit_decide

theorem oneScalar_keeps : ((instrs (thash1 (oneStep Callee.scalar.name Callee.scalar.code))).all
    fun i => !Taint.clobbers i .rsp) = true := by
  rw [← Code.allInstrs_eq]; change Thash4Sha2Lit.oneScalar.allInstrs _ = true; lit_decide

theorem oneScalar_depth : (thash1 (oneStep Callee.scalar.name Callee.scalar.code)).depth = 1 := by
  change Thash4Sha2Lit.oneScalar.depth = 1; lit_decide

/-- `thash1` with the scalar compression function. -/
def one16 : Thash1Impl .sha2 16 :=
  ⟨"", thash1 (oneStep Callee.scalar.name Callee.scalar.code), 8,
    one_verified (so := 112) (by decide) Proof.Variants.Sha256Compress.X86_64.scalar.okS oneScalar_mx oneScalar_ct,
    nosp_of oneScalar_keeps, by rw [oneScalar_depth], by decide, oneScalar_mx, .sse,
    by exact (show X86_64.Scrub.calleeSide Thash4Sha2Lit.oneScalar
      (Impl.Scrub.X86_64.VecLevel.sse).level 16 = true by lit_decide), by decide⟩

theorem oneShaNi_ct : ConstantTime isa (thash4Contract sha2Fam 16 8).pre (thash4Contract sha2Fam 16 8).pub
    (thash1 (oneStep Callee.shani.name Callee.shani.code)) :=
  VG.Taint.constantTime (A := taint) τ₀ (fun _ _ h₁ h₂ hp => agree₀ h₁ h₂ hp) (by taint_decide)

theorem oneShaNi_mx : (thash1 (oneStep Callee.shani.name Callee.shani.code)).allInstrs
    (fun i => !loadsMxcsr i) = true := by
  change Thash4Sha2Lit.oneShaNi.allInstrs _ = true; lit_decide

theorem oneShaNi_keeps : ((instrs (thash1 (oneStep Callee.shani.name Callee.shani.code))).all
    fun i => !Taint.clobbers i .rsp) = true := by
  rw [← Code.allInstrs_eq]; change Thash4Sha2Lit.oneShaNi.allInstrs _ = true; lit_decide

theorem oneShaNi_depth : (thash1 (oneStep Callee.shani.name Callee.shani.code)).depth = 1 := by
  change Thash4Sha2Lit.oneShaNi.depth = 1; lit_decide

/-- `thash1` with the compression function of the SHA extensions. -/
def oneShani16 : Thash1Impl .sha2 16 :=
  ⟨"_shani", thash1 (oneStep Callee.shani.name Callee.shani.code), 8,
    one_verified (so := 0) (by decide) Proof.Variants.Sha256Compress.X86_64.shaNi.okS oneShaNi_mx oneShaNi_ct,
    nosp_of oneShaNi_keeps, by rw [oneShaNi_depth], by decide, oneShaNi_mx, .sse,
    by exact (show X86_64.Scrub.calleeSide Thash4Sha2Lit.oneShaNi
      (Impl.Scrub.X86_64.VecLevel.sse).level 16 = true by lit_decide), by decide⟩

end VG.Proof.SlhDsa.X86_64.Thash4Sha2
