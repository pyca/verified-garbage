module

public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Impl
public import VerifiedGarbage.Proof.SlhDsa.X86.Contracts
public import VerifiedGarbage.Impl.SlhDsa.X86.Shake
public import VerifiedGarbage.Impl.SlhDsa.X86.Verify
public import VerifiedGarbage.Impl.SlhDsa.X86.Sha2
import VerifiedGarbage.Proof.SlhDsa.X86.WotsCT
import VerifiedGarbage.Proof.SlhDsa.X86.LevelsMain
import VerifiedGarbage.Proof.SlhDsa.X86.XmssTVerified
import VerifiedGarbage.Proof.SlhDsa.X86.ForsSFinal
import VerifiedGarbage.Proof.SlhDsa.X86.VerifyPkXmssV
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on x86 (32-bit): the internal functions over any `thash4`

The internal functions of a parameter set `p` (SLH-DSA-SHAKE-128s, -128f or
-256s) over an implementation `T` of `thash4` (`fnsOf p T set`, the names
ending with `T`'s suffix), each with its contract at the stack its frames
and calls take: `wotsLeaves4` and `levels` with `T.stack + 36` bytes,
`xmssTree` and `forsSign` with `T.stack + 72`, `forsPk` and `xmssPk` with
`T.stack + 36`, each `NoSp` and within that stack. The functions above them
(key generation, signing, verification) are proven from these for any `T`.
The same for SLH-DSA-SHA2-128s over an implementation of SHA2's `thash4`
(`InstSha2`), whose functions are named `vg_slhdsa_sha2_…`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Inst

open VG VG.X86
open VG.Spec.SlhDsa (Params Family shake_128s shake_128f shake_256s sha2_128s)
open VG.Impl.SlhDsa.X86

/-- The functions of the parameter set `p` named `set` (`"128s"`, …) over
the implementation `T` of `thash4`. -/
abbrev fnsOf {φ : Family} {n : Nat} (p : Params) (T : Thash4Impl φ n) (set : String) : Shake.Fns :=
  Shake.Fns.ofVariant p T.sfx T.code set

section
variable {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s) (T : Thash4Impl p.family p.n)
  (set : String)
include hp

theorem stack_le : T.stack ≤ 28 := by
  rcases hp with rfl | rfl | rfl <;> exact T.stack_le

/-! ## `wotsLeaves4` and `levels` -/

theorem wots_verified (t4name : String) :
    Verified X86.target (Wots.wotsLeaves4 (Shake.layout p) t4name T.code) (wots4Contract p (T.stack + 36)) := by
  have := stack_le hp T
  obtain ⟨hn, hlen, hw, hf⟩ : (p.n = 16 ∨ p.n = 32) ∧ p.len = 2 * p.n + 3 ∧ p.lgw = 4 ∧ p.family = .shake := by
    rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, rfl, rfl, rfl⟩
  exact Wots4.wots4_verified hn hlen hw (.inl hf) (by omega) t4name T.verified T.nosp T.fp T.stackUse_le

theorem wots_nosp (t4name : String) : NoSp (Wots.wotsLeaves4 (Shake.layout p) t4name T.code) := by
  obtain ⟨hn, hlen⟩ : (p.n = 16 ∨ p.n = 32) ∧ p.len = 2 * p.n + 3 := by
    rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩
  exact Wots4.wotsLeaves4_nosp hn hlen t4name T.nosp

theorem wots_fp (t4name : String) : noFp (Wots.wotsLeaves4 (Shake.layout p) t4name T.code) = true := by
  obtain ⟨hn, hlen⟩ : (p.n = 16 ∨ p.n = 32) ∧ p.len = 2 * p.n + 3 := by
    rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩
  exact Wots4.wotsLeaves4_fp hn hlen t4name T.fp

omit hp in
theorem wots_stackUse (t4name : String) :
    stackUse (Wots.wotsLeaves4 (Shake.layout p) t4name T.code) ≤ T.stack + 36 :=
  Wots4.wotsLeaves4_stackUse t4name T.stackUse_le

theorem levels_verified (t4name : String) :
    Verified X86.target (Tree.levels (Shake.layout p) t4name T.code) (levelsContract p (T.stack + 36)) := by
  have := stack_le hp T
  obtain ⟨hn, hf⟩ : (p.n = 16 ∨ p.n = 32) ∧ p.family = .shake := by
    rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩
  exact Levels.levels_verified hn (.inl hf) (Nat.le_refl _) (by omega) T.verified T.nosp T.fp T.stackUse_le

omit hp in
theorem levels_nosp (t4name : String) : NoSp (Tree.levels (Shake.layout p) t4name T.code) :=
  Levels.levelsShake_nosp T.nosp

omit hp in
theorem levels_fp (t4name : String) : noFp (Tree.levels (Shake.layout p) t4name T.code) = true :=
  Levels.levelsShake_fp T.fp

omit hp in
theorem levels_stackUse (t4name : String) :
    stackUse (Tree.levels (Shake.layout p) t4name T.code) ≤ T.stack + 36 :=
  Levels.levelsShake_stackUse T.stackUse_le

/-! ## `xmssTree` and `forsSign` -/

theorem xmss_verified :
    Verified X86.target (Shake.xmssCode p (fnsOf p T set)) (xmssContract p (T.stack + 72)) := by
  have := stack_le hp T
  have h := XmssT.xmss_verified (XmssT.PS.of hp) (fnsOf p T set) (wots_verified hp T _) (wots_nosp hp T _)
    (wots_stackUse T _) (levels_verified hp T _) (levels_nosp T _) (levels_stackUse T _)
    (wots_fp hp T _) (levels_fp T _) (by omega) (by omega)
  rwa [show max (T.stack + 36 + 32) (T.stack + 36 + 36) = T.stack + 72 by omega] at h

theorem xmss_nosp : NoSp (Shake.xmssCode p (fnsOf p T set)) :=
  XmssT.xmssCode_nosp (fnsOf p T set) (wots_nosp hp T _) (levels_nosp T _)

theorem xmss_fp : noFp (Shake.xmssCode p (fnsOf p T set)) = true :=
  XmssT.xmssCode_fp (fnsOf p T set) (wots_fp hp T _) (levels_fp T _)

omit hp in
theorem xmss_stackUse : stackUse (Shake.xmssCode p (fnsOf p T set)) ≤ T.stack + 72 := by
  have := XmssT.xmssCode_stackUse (fnsOf p T set) (wots_stackUse T _) (levels_stackUse T _)
  omega

theorem fors_verified :
    Verified X86.target (Shake.forsCode p (fnsOf p T set)) (forsContract p (T.stack + 72)) := by
  have := stack_le hp T
  exact ForsS.forsSign_verified (ForsS.PSet.shake hp) (by omega) (Nat.le_refl _) (by omega) T.verified T.nosp T.stackUse_le
    (levels_verified hp T _) (levels_nosp T _) (levels_stackUse T _) T.fp (levels_fp T _)

theorem fors_nosp : NoSp (Shake.forsCode p (fnsOf p T set)) :=
  ForsS.forsSign_nosp (ForsS.PSet.shake hp) T.nosp (levels_nosp T _)

theorem fors_fp : noFp (Shake.forsCode p (fnsOf p T set)) = true :=
  ForsS.forsSign_fp (ForsS.PSet.shake hp) T.fp (levels_fp T _)

omit hp in
theorem fors_stackUse : stackUse (Shake.forsCode p (fnsOf p T set)) ≤ T.stack + 72 := by
  have := ForsS.forsSign_stackUse (f := fnsOf p T set) T.stackUse_le (levels_stackUse T _)
  omega

/-! ## `forsPk` and `xmssPk` -/

theorem forsPk_verified :
    Verified X86.target (Verify.forsPk p (fnsOf p T set)) (forsPkContract p (T.stack + 36)) := by
  have := stack_le hp T
  exact VerifyPk.forsPk_verified_sets hp (by omega) T.verified T.nosp T.stackUse_le (verified_thash1 T.verified)
    T.nosp T.stackUse_le T.fp T.fp

omit hp in
theorem forsPk_nosp : NoSp (Verify.forsPk p (fnsOf p T set)) := VerifyPk.forsPk_nosp p _ T.nosp T.nosp

omit hp in
theorem forsPk_fp : noFp (Verify.forsPk p (fnsOf p T set)) = true := VerifyPk.forsPk_fp p _ T.fp T.fp

omit hp in
theorem forsPk_stackUse : stackUse (Verify.forsPk p (fnsOf p T set)) ≤ T.stack + 36 := by
  rw [VerifyPk.forsPk_stackUse]; exact Nat.add_le_add_right (Nat.max_le.mpr ⟨T.stackUse_le, T.stackUse_le⟩) _

theorem xmssPk_verified :
    Verified X86.target (Verify.xmssPk p (fnsOf p T set)) (xmssPkContract p (T.stack + 36)) := by
  have := stack_le hp T
  exact VerifyPk.xmssPk_verified_sets hp (by omega) T.verified T.nosp T.stackUse_le (verified_thash1 T.verified)
    T.nosp T.stackUse_le T.fp T.fp

omit hp in
theorem xmssPk_nosp : NoSp (Verify.xmssPk p (fnsOf p T set)) := VerifyPk.xmssPk_nosp p _ T.nosp T.nosp

omit hp in
theorem xmssPk_fp : noFp (Verify.xmssPk p (fnsOf p T set)) = true := VerifyPk.xmssPk_fp p _ T.fp T.fp

omit hp in
theorem xmssPk_stackUse : stackUse (Verify.xmssPk p (fnsOf p T set)) ≤ T.stack + 36 := by
  rw [VerifyPk.xmssPk_stackUse]; exact Nat.add_le_add_right (Nat.max_le.mpr ⟨T.stackUse_le, T.stackUse_le⟩) _

end

end VG.Proof.SlhDsa.X86.Inst

/-! ## SLH-DSA-SHA2-128s

The same functions of SLH-DSA-SHA2-128s over an implementation `T` of SHA2's
`thash4` (`fnsOf T set`, named as `Sha2.Fns.ofVariant` names them: the SHAKE
code's functions, `vg_slhdsa_sha2_…`), with the same stacks: `forsPk` and
`xmssPk` call its `thash1` (`T.code1`) where they need lane 0 alone. -/

namespace VG.Proof.SlhDsa.X86.InstSha2

open VG VG.X86
open VG.Spec.SlhDsa (sha2_128s)
open VG.Impl.SlhDsa.X86

/-- The SHAKE code's functions of SLH-DSA-SHA2-128s named `set` (`"128s"`)
over the implementation `T` of `thash4`. -/
abbrev fnsOf (T : Thash4Impl .sha2 16) (set : String) : Shake.Fns :=
  Sha2.shakeFnsOf sha2_128s T.sfx T.code T.code1 set

/-- They are those of SHA2's functions (`Sha2.Fns.ofVariant`). -/
theorem fnsOf_eq (T : Thash4Impl .sha2 16) (set cName : String) (cCode : Prog isa)
    (hs : Impl.Pbkdf2.Stream.X86.Hash) :
    (Sha2.Fns.ofVariant sha2_128s T.sfx T.code T.code1 set cName cCode hs).toFns = fnsOf T set :=
  rfl

section
variable (T : Thash4Impl .sha2 16) (set : String)

theorem stack_le : T.stack ≤ 36 := T.stack_le

/-! ## `wotsLeaves4` and `levels` -/

theorem wots_verified (t4name : String) :
    Verified X86.target (Wots.wotsLeaves4 (Shake.layout sha2_128s) t4name T.code)
      (wots4Contract sha2_128s (T.stack + 36)) := by
  have := stack_le T
  exact Wots4.wots4_verified (.inl rfl) rfl rfl (.inr rfl) (by omega) t4name T.verified T.nosp T.fp T.stackUse_le

theorem wots_nosp (t4name : String) : NoSp (Wots.wotsLeaves4 (Shake.layout sha2_128s) t4name T.code) :=
  Wots4.wotsLeaves4_nosp (.inl rfl) rfl t4name T.nosp

theorem wots_fp (t4name : String) : noFp (Wots.wotsLeaves4 (Shake.layout sha2_128s) t4name T.code) = true :=
  Wots4.wotsLeaves4_fp (.inl rfl) rfl t4name T.fp

theorem wots_stackUse (t4name : String) :
    stackUse (Wots.wotsLeaves4 (Shake.layout sha2_128s) t4name T.code) ≤ T.stack + 36 :=
  Wots4.wotsLeaves4_stackUse t4name T.stackUse_le

theorem levels_verified (t4name : String) :
    Verified X86.target (Tree.levels (Shake.layout sha2_128s) t4name T.code)
      (levelsContract sha2_128s (T.stack + 36)) := by
  have := stack_le T
  exact Levels.levels_verified (.inl rfl) (.inr rfl) (Nat.le_refl _) (by omega) T.verified T.nosp T.fp T.stackUse_le

theorem levels_nosp (t4name : String) : NoSp (Tree.levels (Shake.layout sha2_128s) t4name T.code) :=
  Levels.levelsShake_nosp T.nosp

theorem levels_fp (t4name : String) : noFp (Tree.levels (Shake.layout sha2_128s) t4name T.code) = true :=
  Levels.levelsShake_fp T.fp

theorem levels_stackUse (t4name : String) :
    stackUse (Tree.levels (Shake.layout sha2_128s) t4name T.code) ≤ T.stack + 36 :=
  Levels.levelsShake_stackUse T.stackUse_le

/-! ## `xmssTree` and `forsSign` -/

theorem xmss_verified :
    Verified X86.target (Shake.xmssCode sha2_128s (fnsOf T set)) (xmssContract sha2_128s (T.stack + 72)) := by
  have := stack_le T
  have h := XmssT.xmss_verified XmssT.PS.sha2 (fnsOf T set) (wots_verified T _) (wots_nosp T _)
    (wots_stackUse T _) (levels_verified T _) (levels_nosp T _) (levels_stackUse T _)
    (wots_fp T _) (levels_fp T _) (by omega) (by omega)
  rwa [show max (T.stack + 36 + 32) (T.stack + 36 + 36) = T.stack + 72 by omega] at h

theorem xmss_nosp : NoSp (Shake.xmssCode sha2_128s (fnsOf T set)) :=
  XmssT.xmssCode_nosp (fnsOf T set) (wots_nosp T _) (levels_nosp T _)

theorem xmss_fp : noFp (Shake.xmssCode sha2_128s (fnsOf T set)) = true :=
  XmssT.xmssCode_fp (fnsOf T set) (wots_fp T _) (levels_fp T _)

theorem xmss_stackUse : stackUse (Shake.xmssCode sha2_128s (fnsOf T set)) ≤ T.stack + 72 := by
  have := XmssT.xmssCode_stackUse (fnsOf T set) (wots_stackUse T _) (levels_stackUse T _)
  omega

theorem fors_verified :
    Verified X86.target (Shake.forsCode sha2_128s (fnsOf T set)) (forsContract sha2_128s (T.stack + 72)) := by
  have := stack_le T
  exact ForsS.forsSign_verified (.inr (.inr (.inr rfl))) (by omega) (Nat.le_refl _) (by omega) T.verified T.nosp
    T.stackUse_le (levels_verified T _) (levels_nosp T _) (levels_stackUse T _) T.fp (levels_fp T _)

theorem fors_nosp : NoSp (Shake.forsCode sha2_128s (fnsOf T set)) :=
  ForsS.forsSign_nosp (.inr (.inr (.inr rfl))) T.nosp (levels_nosp T _)

theorem fors_fp : noFp (Shake.forsCode sha2_128s (fnsOf T set)) = true :=
  ForsS.forsSign_fp (.inr (.inr (.inr rfl))) T.fp (levels_fp T _)

theorem fors_stackUse : stackUse (Shake.forsCode sha2_128s (fnsOf T set)) ≤ T.stack + 72 := by
  have := ForsS.forsSign_stackUse (f := fnsOf T set) T.stackUse_le (levels_stackUse T _)
  omega

/-! ## `forsPk` and `xmssPk` -/

theorem forsPk_verified :
    Verified X86.target (Verify.forsPk sha2_128s (fnsOf T set)) (forsPkContract sha2_128s (T.stack + 36)) := by
  have := stack_le T
  exact VerifyPk.forsPk_verified VerifyPk.fp_sha2 (.inr rfl) (by omega) ⟨T.verified, T.nosp, T.stackUse_le, T.fp⟩
    ⟨T.verified1, T.nosp1, T.stackUse1_le, T.fp1⟩

theorem forsPk_nosp : NoSp (Verify.forsPk sha2_128s (fnsOf T set)) :=
  VerifyPk.forsPk_nosp sha2_128s _ T.nosp T.nosp1

theorem forsPk_fp : noFp (Verify.forsPk sha2_128s (fnsOf T set)) = true :=
  VerifyPk.forsPk_fp sha2_128s _ T.fp T.fp1

theorem forsPk_stackUse : stackUse (Verify.forsPk sha2_128s (fnsOf T set)) ≤ T.stack + 36 := by
  rw [VerifyPk.forsPk_stackUse]; exact Nat.add_le_add_right (Nat.max_le.mpr ⟨T.stackUse_le, T.stackUse1_le⟩) _

theorem xmssPk_verified :
    Verified X86.target (Verify.xmssPk sha2_128s (fnsOf T set)) (xmssPkContract sha2_128s (T.stack + 36)) := by
  have := stack_le T
  exact VerifyPk.xmssPk_verified VerifyPk.xp_sha2 (.inr rfl) (by omega) ⟨T.verified, T.nosp, T.stackUse_le, T.fp⟩
    ⟨T.verified1, T.nosp1, T.stackUse1_le, T.fp1⟩

theorem xmssPk_nosp : NoSp (Verify.xmssPk sha2_128s (fnsOf T set)) :=
  VerifyPk.xmssPk_nosp sha2_128s _ T.nosp T.nosp1

theorem xmssPk_fp : noFp (Verify.xmssPk sha2_128s (fnsOf T set)) = true :=
  VerifyPk.xmssPk_fp sha2_128s _ T.fp T.fp1

theorem xmssPk_stackUse : stackUse (Verify.xmssPk sha2_128s (fnsOf T set)) ≤ T.stack + 36 := by
  rw [VerifyPk.xmssPk_stackUse]; exact Nat.add_le_add_right (Nat.max_le.mpr ⟨T.stackUse_le, T.stackUse1_le⟩) _

end

end VG.Proof.SlhDsa.X86.InstSha2
