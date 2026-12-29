module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifySha2
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Impls
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Sha256.RISCV64.Compress
import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Sha2Lit
import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Lit
import VerifiedGarbage.Proof.Sha3.RISCV64.Stream.Lit
import VerifiedGarbage.Proof.Framework.RISCV64.FramedScrub
meta import VerifiedGarbage.Proof.Framework.RISCV64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Sha256.RISCV64.Compress
meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Sha2Lit
meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Lit
meta import VerifiedGarbage.Proof.Sha3.RISCV64.Stream.Lit
meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifySha2
meta import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved

/-!
# SLH-DSA on RISC-V: verification, verified and without secret residue

`verify` meets `verifyContract` in constant time (`verify_verified` for
SHAKE, with the sponge functions' 1168 bytes of stack, `verify2_verified`
for SLH-DSA-SHA2-128s, with `thash`'s 608), from `verify_correct`,
`verify_ct` and `vg_implies1168` (`verify2_correct`, `verify2_ct`,
`vg_implies608`). Its result depends only on the inputs (`verifyOut`), so
it returns without secret residue once `scrubAll` clears the caller-saved
registers but `a0` and those bytes below the stack pointer
(`VerifyTop.verify128s_scrubbed`, …, what the registrations bind).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.VerifyTop

open VG VG.RISCV64
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.RISCV64

/-! ## `Verified` -/

theorem vOk_shake (p : Params) (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s) (set : String) :
    VOk p (Fn.shakeFns p set) := by
  have hf : p.family = .shake := by rcases hp with rfl | rfl | rfl <;> rfl
  have hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32 := by rcases hp with rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Top.prepOk_shake hf set⟩
  · exact X86_64.VerifyTop.S6.par (by rcases hp with rfl | rfl | rfl <;> simp [X86_64.VerifyTop.S6])
  · rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, .inl rfl⟩
  · rcases hp with rfl | rfl | rfl <;> (unfold ForsPk.FA; decide)
  · rcases hp with rfl | rfl | rfl <;> decide
  · show Verified RISCV64.target (Thash4.thash 4 p.n) (thash4Contract (famOf p) 4 p.n)
    rw [famOf_shake hf]; exact thash_verified 4 p.n (.inr rfl) hn
  · show sdepth (Thash4.thash 4 p.n) ≤ 608
    exact Nat.le_of_eq (thash_sdepth 4 p.n (.inr rfl) hn)
  · show Verified RISCV64.target (Thash4.thash 1 p.n) (thash4Contract (famOf p) 1 p.n)
    rw [famOf_shake hf]; exact thash_verified 1 p.n (.inl rfl) hn
  · show sdepth (Thash4.thash 1 p.n) ≤ 608
    exact Nat.le_of_eq (thash_sdepth 1 p.n (.inl rfl) hn)

/-- `vg_slhdsa_shake_*_verify` for the SHAKE parameter set `p` named `set`
meets `verifyContract` in constant time. -/
theorem verify_verified (p : Params) (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s) (set : String) :
    Verified RISCV64.target (Verify.verify p (Fn.shakeFns p set) (Verify.VFns.ofShake set))
      (Spec.SlhDsa.verifyContract p RISCV64.abi 1168) := by
  have hf : p.family = .shake := by rcases hp with rfl | rfl | rfl <;> rfl
  have h := vOk_shake p hp set
  have hV : VSet p := by
    rcases hp with rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl))]
  exact Verified.of_correct (k := vgK p 1168) (verify_correct hf h _)
    (verify_ct hf h hV (Top.prepCT_shake p set) _) (vg_implies1168 h.sz)

/-- `vg_slhdsa_sha2_128s_verify` meets `verifyContract` in constant time. -/
theorem verify2_verified (set : String) :
    Verified RISCV64.target (Sha2.verify sha2_128s (Fn.sha2Fns sha2_128s set) (Verify.VFns.ofSha2 set))
      (Spec.SlhDsa.verifyContract sha2_128s RISCV64.abi 608) :=
  Verified.of_correct (k := vgK sha2_128s 608) (verify2_correct set _) (verify2_ct set _)
    (vg_implies608 (vOk_sha2 set).sz)

/-! ## Without secret residue -/

open VG.RISCV64.Scrub in
theorem verifyOut (p : Params) (stack : Nat) :
    PostOut (verifyContract p RISCV64.abi stack) ((verifySig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

/-! The parameter sets, as their registrations name them. -/

open VG.RISCV64.Scrub in
theorem verify128s_scrubbed :
    VerifiedScrubbed target (Fn.verify shake_128s (Fn.shakeFns shake_128s "128s") (Verify.VFns.ofShake "128s"))
      (verifyShake_128sApi.contract RISCV64.abi (1168 + 16)) 32 :=
  framedScrubbedAll (api := verifyShake_128sApi)
    { code := Verify.verify shake_128s (Fn.shakeFns shake_128s "128s") (Verify.VFns.ofShake "128s")
      contract := verifyShake_128sApi.contract RISCV64.abi 1168
      verified := verify_verified _ (.inl rfl) _ }
    (verifyOut _ 1168) (show scrubSide (Verify.verify shake_128s (Fn.shakeFns shake_128s "128s")
      (Verify.VFns.ofShake "128s")) 1168 32 [] = true by lit_decide)
    (hsat := by frame_sat)

open VG.RISCV64.Scrub in
theorem verify128f_scrubbed :
    VerifiedScrubbed target (Fn.verify shake_128f (Fn.shakeFns shake_128f "128f") (Verify.VFns.ofShake "128f"))
      (verifyShake_128fApi.contract RISCV64.abi (1168 + 16)) 32 :=
  framedScrubbedAll (api := verifyShake_128fApi)
    { code := Verify.verify shake_128f (Fn.shakeFns shake_128f "128f") (Verify.VFns.ofShake "128f")
      contract := verifyShake_128fApi.contract RISCV64.abi 1168
      verified := verify_verified _ (.inr (.inl rfl)) _ }
    (verifyOut _ 1168) (show scrubSide (Verify.verify shake_128f (Fn.shakeFns shake_128f "128f")
      (Verify.VFns.ofShake "128f")) 1168 32 [] = true by lit_decide)
    (hsat := by frame_sat)

open VG.RISCV64.Scrub in
theorem verify256s_scrubbed :
    VerifiedScrubbed target (Fn.verify shake_256s (Fn.shakeFns shake_256s "256s") (Verify.VFns.ofShake "256s"))
      (verifyShake_256sApi.contract RISCV64.abi (1168 + 16)) 32 :=
  framedScrubbedAll (api := verifyShake_256sApi)
    { code := Verify.verify shake_256s (Fn.shakeFns shake_256s "256s") (Verify.VFns.ofShake "256s")
      contract := verifyShake_256sApi.contract RISCV64.abi 1168
      verified := verify_verified _ (.inr (.inr rfl)) _ }
    (verifyOut _ 1168) (show scrubSide (Verify.verify shake_256s (Fn.shakeFns shake_256s "256s")
      (Verify.VFns.ofShake "256s")) 1168 32 [] = true by lit_decide)
    (hsat := by frame_sat)

open VG.RISCV64.Scrub in
theorem verifySha2_128s_scrubbed :
    VerifiedScrubbed target (Fn.verifySha2 sha2_128s (Fn.sha2Fns sha2_128s "128s") (Verify.VFns.ofSha2 "128s"))
      (verifySha2_128sApi.contract RISCV64.abi (608 + 16)) 32 :=
  framedScrubbedAll (api := verifySha2_128sApi)
    { code := Sha2.verify sha2_128s (Fn.sha2Fns sha2_128s "128s") (Verify.VFns.ofSha2 "128s")
      contract := verifySha2_128sApi.contract RISCV64.abi 608
      verified := verify2_verified _ }
    (verifyOut _ 608) (show scrubSide (Sha2.verify sha2_128s (Fn.sha2Fns sha2_128s "128s")
      (Verify.VFns.ofSha2 "128s")) 608 32 [] = true by lit_decide)
    (hsat := by frame_sat)

end VG.Proof.SlhDsa.RISCV64.VerifyTop
