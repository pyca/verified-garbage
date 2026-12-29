module

-- separate module: signing's and deterministic signing's cleanup, which the registration files import

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.ScrubKeyGen
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignCT
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignDet
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.ForsCTFin
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignSha2
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.LevelsCT
import VerifiedGarbage.Proof.Framework.PPC64LE.CallLr
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Lit
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Sha2Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub

/-!
# SLH-DSA on PPC64LE: signing without secret residue

`forsSign` of each parameter set over its `thash4`, with its callee's proof
(`forsV`, `forsN`); signing as emitted (`Impl.SlhDsa.PPC64LE.Fn.sign`): a
call of its code, verified with 48 bytes of stack, in a frame that keeps the
return address (`callLr`, `signCall_verified`: the contract reads the memory
only within the buffers), with every volatile register cleared but the 32
bits of its result, and the 96 bytes below its stack pointer, the frame and
the sponge functions', zeroed; and deterministic signing as emitted (`Fn.signDeterministic`), a call of
signing as emitted in a frame of 48 bytes, with the 96 bytes below its stack
pointer zeroed. What the cleanup needs of the code (`scrubSide`) the kernel
evaluates for each parameter set (`lit_decide`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Scrub

open VG VG.PPC64LE VG.PPC64LE.Scrub
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.PPC64LE
open VG.Impl.Scrub.PPC64LE (Clear)

/-- `forsSign` of `p` over `T`, with `f`'s `thash4` its code. -/
theorem forsV {p : Params} (hz : Sz p) (hA : Fors.As p) (T : Thash4Impl p.family p.n) (f : Shake.Fns)
    (ht : f.t4 = T.code) :
    Verified PPC64LE.target (Shake.forsCode p f) (forsContract p) := by
  have e : Shake.forsCode p f = Impl.SlhDsa.PPC64LE.Fors.forsSign ⟨p.n, p.len⟩ p.a p.k f.t4name f.levelsName
      T.code := by
    rw [← ht]; rfl
  rw [e]
  exact Fors.fors_verified hz hA T _ _ (Levels.levels_verified hz T _)

theorem forsN {p : Params} (T : Thash4Impl p.family p.n) (f : Shake.Fns) (ht : f.t4 = T.code) :
    (Shake.forsCode p f).noFrames = true := by
  have e : Shake.forsCode p f = Impl.SlhDsa.PPC64LE.Fors.forsSign ⟨p.n, p.len⟩ p.a p.k f.t4name f.levelsName
      T.code := by
    rw [← ht]; rfl
  rw [e]
  exact Fors.fors_noFrames _ _ _ _ _ T.noFrames

theorem signPostOut (p : Params) {stack : Nat} : PostOut (signContract p PPC64LE.abi stack) 32 :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = signInternal p M' (Spec.Sha3.bytesAt m sk p.skLen)
            (Spec.Sha3.bytesAt m rnd p.n)
      rw [e]
      exact h

theorem signDetPostOut (p : Params) : PostOut (signDeterministicContract p PPC64LE.abi 96) 32 :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = signInternal p M' (Spec.Sha3.bytesAt m sk p.skLen)
            (skPkSeed p (Spec.Sha3.bytesAt m sk p.skLen))
      rw [e]
      exact h

/-! ## Signing -/

/-- A state of `signContract`'s precondition with 96 bytes of stack. -/
theorem signSat96 {p : Params} (hz : Sz p) (hsl : p.sigLen < 2 ^ 31) :
    ∃ s, (signContract p PPC64LE.abi 96).pre s := by
  have hn := hz.n32
  have hsk : p.skLen ≤ 128 := by simp only [Params.skLen]; omega
  refine ⟨Sign.sgSat p, ?_⟩
  sig_pre [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, PPC64LE.abi, VG.PPC64LE.argRegs, Sign.sgSat]
  sig_and_intros
  all_goals first
    | rfl
    | omega
    | (simp only [BitVec.reduceToNat]; omega)
    | (simp only [scratchWords, BitVec.reduceToNat]; omega)
    | (apply Offset.disjoint_of_le <;> dsimp only <;> simp only [BitVec.reduceToNat, BitVec.reduceSub] <;> omega)
    | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
        simp only [BitVec.reduceToNat, BitVec.reduceSub] <;> omega)
    | (apply Offset.disjoint_of_le <;> dsimp only <;> simp only [scratchWords, BitVec.reduceToNat] <;> omega)
    | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
        simp only [scratchWords, BitVec.reduceToNat, BitVec.reduceSub] <;> omega)
    | (apply Offset.disjoint_of_le <;> dsimp only <;>
        simp only [scratchWords, BitVec.reduceToNat, BitVec.reduceSub] <;> omega)
    | (apply Offset.disjoint_of_le <;> dsimp only <;>
        simp only [scratchWords, BitVec.reduceAdd, BitVec.reduceToNat] <;> omega)
    | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
        simp only [BitVec.reduceAdd, BitVec.reduceToNat] <;> omega)

theorem lenLe (x : BitVec 64) : ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw x).toNat ≤ x.toNat :=
  Nat.le_of_eq (by show (x.setWidth 64).toNat = x.toNat; rw [BitVec.setWidth_eq])

/-- Signing's code, verified with 48 bytes of stack, called in a frame that
keeps the return address (`callLr`): verified with 96. -/
theorem signCall_verified {p : Params} (hz : Sz p) (hsl : p.sigLen < 2 ^ 31) {body : Prog isa}
    (hv : Verified PPC64LE.target body (signContract p PPC64LE.abi 48)) (hd : body.fdepth ≤ 1)
    (hpf : pushFrames body = true) (name : String) :
    Verified PPC64LE.target (Impl.CallLr.PPC64LE.callLr name body) (signContract p PPC64LE.abi 96) :=
  Verified.callLr (stack := 48) hv (Nat.le_of_ble_eq_true rfl) rfl
    (Nat.le_trans (sdepth_le_fdepth body hpf) (by omega)) (by decide)
    (fun vs _ _ hl _ _ => by
      match_len vs, hl with
      | [_, _, _, _, _, _, _, _], _ => trivial)
    (fun vs m₁ m₂ m' r hl hb h => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show match formatMessage (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw cl).toNat)
            (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw ml).toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m₂ sig p.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = signInternal p M' (Spec.Sha3.bytesAt m₂ sk p.skLen)
              (Spec.Sha3.bytesAt m₂ rnd p.n)
        rw [bytesAt_of (Nat.le_refl _) hb.1, bytesAt_of (lenLe ml) hb.2.1, bytesAt_of (lenLe cl) hb.2.2.1,
          bytesAt_of (Nat.le_refl _) hb.2.2.2.1, bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1]
        exact h)
    (fun vs m m₁ m₂ r hl hb h => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
        show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw cl).toNat)
            (Spec.Sha3.bytesAt m msg ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw ml).toNat) with
          | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
          | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = signInternal p M' (Spec.Sha3.bytesAt m sk p.skLen)
              (Spec.Sha3.bytesAt m rnd p.n)
        rw [e]
        exact h)
    (signSat96 hz hsl)
    (fun vs m₁ m₂ hl hb => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen)
            (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw cl).toNat)
            (Spec.Sha3.bytesAt m₁ rnd p.n) =
          signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen)
            (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int PPC64LE.abi.ptrBits).ofRaw cl).toNat)
            (Spec.Sha3.bytesAt m₂ rnd p.n)
        rw [bytesAt_of (Nat.le_refl _) hb.1, bytesAt_of (lenLe ml) hb.2.1, bytesAt_of (lenLe cl) hb.2.2.1,
          bytesAt_of (Nat.le_refl _) hb.2.2.2.1])

theorem signV128s :
    Verified PPC64LE.target (Shake.sign shake_128s fns128s) (signContract shake_128s PPC64LE.abi 48) :=
  Sign.sign_verified6 (.inl rfl) rfl (xmssV (KeyGen.Shake6.sz (.inl rfl)) (by decide) T16 _ rfl) (xmssN T16 _ rfl)
    (forsV (KeyGen.Shake6.sz (.inl rfl)) (by unfold Fors.As; decide) T16 _ rfl) (forsN T16 _ rfl)

theorem signV128f :
    Verified PPC64LE.target (Shake.sign shake_128f fns128f) (signContract shake_128f PPC64LE.abi 48) :=
  Sign.sign_verified6 (.inr (.inl rfl)) rfl (xmssV (KeyGen.Shake6.sz (.inr (.inl rfl))) (by decide) T16 _ rfl) (xmssN T16 _ rfl)
    (forsV (KeyGen.Shake6.sz (.inr (.inl rfl))) (by unfold Fors.As; decide) T16 _ rfl) (forsN T16 _ rfl)

theorem signV256s :
    Verified PPC64LE.target (Shake.sign shake_256s fns256s) (signContract shake_256s PPC64LE.abi 48) :=
  Sign.sign_verified6 (.inr (.inr (.inr (.inr (.inl rfl))))) rfl (xmssV (KeyGen.Shake6.sz (.inr (.inr (.inr (.inr (.inl rfl)))))) (by decide) T32 _ rfl) (xmssN T32 _ rfl)
    (forsV (KeyGen.Shake6.sz (.inr (.inr (.inr (.inr (.inl rfl)))))) (by unfold Fors.As; decide) T32 _ rfl) (forsN T32 _ rfl)

theorem sign128s_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.sign shake_128s fns128s "128s") (signShake_128sApi.contract PPC64LE.abi (96 + 56)) 32 :=
  framedScrubbedAll (api := signShake_128sApi)
    { code := Impl.CallLr.PPC64LE.callLr "vg_slhdsa_shake_128s_sign_body" (Shake.sign shake_128s fns128s)
      contract := signContract shake_128s PPC64LE.abi 96
      verified := signCall_verified (KeyGen.Shake6.sz (.inl rfl)) (by decide) signV128s (by lit_decide)
        (by lit_decide) _ }
    96 Clear.all (signPostOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

theorem sign128f_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.sign shake_128f fns128f "128f") (signShake_128fApi.contract PPC64LE.abi (96 + 56)) 32 :=
  framedScrubbedAll (api := signShake_128fApi)
    { code := Impl.CallLr.PPC64LE.callLr "vg_slhdsa_shake_128f_sign_body" (Shake.sign shake_128f fns128f)
      contract := signContract shake_128f PPC64LE.abi 96
      verified := signCall_verified (KeyGen.Shake6.sz (.inr (.inl rfl))) (by decide) signV128f (by lit_decide)
        (by lit_decide) _ }
    96 Clear.all (signPostOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

theorem sign256s_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.sign shake_256s fns256s "256s") (signShake_256sApi.contract PPC64LE.abi (96 + 56)) 32 :=
  framedScrubbedAll (api := signShake_256sApi)
    { code := Impl.CallLr.PPC64LE.callLr "vg_slhdsa_shake_256s_sign_body" (Shake.sign shake_256s fns256s)
      contract := signContract shake_256s PPC64LE.abi 96
      verified := signCall_verified (KeyGen.Shake6.sz (.inr (.inr (.inr (.inr (.inl rfl)))))) (by decide) signV256s (by lit_decide)
        (by lit_decide) _ }
    96 Clear.all (signPostOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-! ## Deterministic signing -/

theorem signDet128s_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.signDeterministic shake_128s fns128s "128s")
      (signDeterministicShake_128sApi.contract PPC64LE.abi (96 + 56)) 32 :=
  framedScrubbedAll (api := signDeterministicShake_128sApi)
    { code := Fn.signDetBody shake_128s "vg_slhdsa_shake_128s_sign_body" (Shake.sign shake_128s fns128s)
      contract := signDeterministicContract shake_128s PPC64LE.abi 96
      verified := SignDet.signDet_verified (KeyGen.Shake6.sz (.inl rfl)) (by decide) signV128s
        (by lit_decide) (by lit_decide) }
    96 Clear.all (signDetPostOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

theorem signDet128f_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.signDeterministic shake_128f fns128f "128f")
      (signDeterministicShake_128fApi.contract PPC64LE.abi (96 + 56)) 32 :=
  framedScrubbedAll (api := signDeterministicShake_128fApi)
    { code := Fn.signDetBody shake_128f "vg_slhdsa_shake_128f_sign_body" (Shake.sign shake_128f fns128f)
      contract := signDeterministicContract shake_128f PPC64LE.abi 96
      verified := SignDet.signDet_verified (KeyGen.Shake6.sz (.inr (.inl rfl))) (by decide) signV128f
        (by lit_decide) (by lit_decide) }
    96 Clear.all (signDetPostOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

theorem signDet256s_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.signDeterministic shake_256s fns256s "256s")
      (signDeterministicShake_256sApi.contract PPC64LE.abi (96 + 56)) 32 :=
  framedScrubbedAll (api := signDeterministicShake_256sApi)
    { code := Fn.signDetBody shake_256s "vg_slhdsa_shake_256s_sign_body" (Shake.sign shake_256s fns256s)
      contract := signDeterministicContract shake_256s PPC64LE.abi 96
      verified := SignDet.signDet_verified (KeyGen.Shake6.sz (.inr (.inr (.inr (.inr (.inl rfl))))))
        (by decide) signV256s (by lit_decide) (by lit_decide) }
    96 Clear.all (signDetPostOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-! ## SLH-DSA-SHA2-128s -/

theorem sz_sha2 : Sz sha2_128s := ⟨by decide, by decide, by decide, .inr rfl⟩

theorem signVSha2 :
    Verified PPC64LE.target (Sha2.sign sha2_128s fnsSha2) (signContract sha2_128s PPC64LE.abi 48) :=
  Sign.signSha2_verified _ rfl (xmssV sz_sha2 (by decide) Tsha2 _ rfl) (xmssN Tsha2 _ rfl)
    (forsV sz_sha2 (by unfold Fors.As; decide) Tsha2 _ rfl) (forsN Tsha2 _ rfl)

theorem signSha2_128s_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.signSha2 sha2_128s fnsSha2 "128s") (signSha2_128sApi.contract PPC64LE.abi (96 + 56)) 32 :=
  framedScrubbedAll (api := signSha2_128sApi)
    { code := Impl.CallLr.PPC64LE.callLr "vg_slhdsa_sha2_128s_sign_body" (Sha2.sign sha2_128s fnsSha2)
      contract := signContract sha2_128s PPC64LE.abi 96
      verified := signCall_verified sz_sha2 (by decide) signVSha2 (by lit_decide) (by lit_decide) _ }
    96 Clear.all (signPostOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

theorem signDetSha2_128s_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.signDeterministicSha2 sha2_128s fnsSha2 "128s")
      (signDeterministicSha2_128sApi.contract PPC64LE.abi (96 + 56)) 32 :=
  framedScrubbedAll (api := signDeterministicSha2_128sApi)
    { code := Fn.signDetBody sha2_128s "vg_slhdsa_sha2_128s_sign_body" (Sha2.sign sha2_128s fnsSha2)
      contract := signDeterministicContract sha2_128s PPC64LE.abi 96
      verified := SignDet.signDet_verified sz_sha2 (by decide) signVSha2 (by lit_decide) (by lit_decide) }
    96 Clear.all (signDetPostOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

end VG.Proof.SlhDsa.PPC64LE.Scrub
