module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Common
public import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Neon.Ntt
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.AddSub
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Ball
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.KeygenPack
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentMask
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejThree
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.W1
public import VerifiedGarbage.Impl.MlDsa.AArch64.Pack.Hint
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Call
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BallInitial
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentMemory
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.RejNttCT
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Prims
public import VerifiedGarbage.Proof.MlDsa.ResidentMaskContract
import Std.Tactic.BVDecide.Normalize.Prop
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Mul
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Lit
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Ntt
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.AddSubVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BallResident
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.KeygenPackVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentMaskVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.W1
import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.HintPack
import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Lit
import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Unpack
import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Arith
import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Basic
import VerifiedGarbage.Proof.MlDsa.AArch64.Round.NormLt
import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.Depth
import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.ExpandMask
import VerifiedGarbage.Proof.MlDsa.Round.Ones
import VerifiedGarbage.Proof.MlDsa.Sign.Bounds
import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
import VerifiedGarbage.TCB.Axioms

/-! ## MlDsa.AArch64.Optimized.ResidentMaskCall -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentMask
open VG VG.AArch64 VG.Spec.MlDsa

/-- The inline paired sampler uses no stack frame; it may be called from any
of the existing ML-DSA caller stack budgets. -/
theorem pair_callee {S : Nat} (hS : S<2^64) :
    CalleeOk S Impl.MlDsa.AArch64.Optimized.ResidentMask.raw
      (expandMaskPairContract AArch64.abi S) :=
  CalleeOk.of_verified hS pair_verified (by omega_using []) (by
    have h : Impl.MlDsa.AArch64.Optimized.ResidentMask.raw.aarch64Depth=0 := by decide
    rw [h]; omega_using []) (by lit_decide)

end VG.Proof.MlDsa.AArch64.Optimized.ResidentMask

end

/-!
# ML-DSA signing on AArch64: the primitives it calls

The verified AArch64 implementations of the primitives (`primsWith`), and what
the proofs of signing need of them (`prims_okWith`), with 16 bytes of stack for each
call (the samplers' frames): their contracts (`CalleeOk.of_verified`), and, of
the two samplers whose result signing branches on, that it depends only on
their public data and that they succeed only if the algorithm finishes within
`maxBounds` (from what their own proofs say they return, `RejNtt.correct` and
`Ball.correct`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign

variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- The AArch64 implementations of the primitives. -/
def primsWith (c : Impl.Sha3.AArch64.Callee) : Prims where
  suffix := c.suffix
  pairSuffix := c.pairSuffix
  ntt := Impl.MlDsa.AArch64.Arith.Neon.ntt
  rej3 := Impl.MlDsa.AArch64.Optimized.ResidentRej.rejNTT3 c.pairedSha3
  rejNTT := Impl.MlDsa.AArch64.Sample.rejNTTWith c
  expandMask := Impl.MlDsa.AArch64.Sample.expandMaskWith c
  pairedMask := c.pairedSha3
  expandMaskPair := Impl.MlDsa.AArch64.Optimized.ResidentMask.raw
  ball := Impl.MlDsa.AArch64.Optimized.Ball.codeWith c
  highPack := Impl.MlDsa.AArch64.Optimized.W1.highPack
  bitPack := Impl.MlDsa.AArch64.Optimized.KeygenPack.signed
  bitUnpack := Impl.MlDsa.AArch64.Pack.bitUnpack
  hintBitPack := Impl.MlDsa.AArch64.Pack.hintBitPack

/-- The stack signing gives each call. -/
abbrev signStack : Nat := 48

/-! ## The samplers' results -/

section
open VG.Proof.MlDsa.AArch64.Sample VG.Proof.MlDsa.Sample

theorem rn_pre (s : State) (h : (rejNTTContract AArch64.abi 48).pre s) : rnK.pre s := by
  revert s h
  sig_implies_pre [Proof.MlDsa.rejNTTContract, Proof.MlDsa.rejNTTSig, rnK, AArch64.abi, AArch64.argRegs]

theorem rn_pub (s₁ s₂ : State) (h : (rejNTTContract AArch64.abi 48).pub s₁ s₂) :
    bytesAt s₁.mem (s₁.gpr .x0) 34 = bytesAt s₂.mem (s₂.gpr .x0) 34 := by
  sig_pub [Proof.MlDsa.rejNTTContract, Proof.MlDsa.rejNTTSig, rnK, AArch64.abi, AArch64.argRegs] at h
  obtain ⟨_, hb, _⟩ := h
  exact VG.Proof.MlKem.map_toNat_inj hb

theorem rn_ret {s s' : State} {tr : List Leak} (h : (rejNTTContract AArch64.abi 48).pre s)
    (e : Exec isa (Impl.MlDsa.AArch64.Sample.rejNTTWith keccak.callee) s tr s') :
    (s'.gpr .x0).setWidth 32 =
      if (rnFold [] (G (bytesAt s.mem (s.gpr .x0) 34) 1008)).length = 256 then 1 else 0 := by
  obtain ⟨_, _, e', _, hq⟩ := RejNtt.correctWith keccak s (rn_pre s h)
  obtain ⟨-, rfl⟩ := Exec.det e e'
  exact hq.1

theorem sb_pre (s : State) (h : (sampleInBallContract AArch64.abi 48).pre s) : sbK.pre s := by
  revert s h
  sig_implies_pre [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, sbK, AArch64.abi, AArch64.argRegs]

theorem sb_pub (s₁ s₂ : State) (h : (sampleInBallContract AArch64.abi 48).pub s₁ s₂) :
    tauOf s₁ = tauOf s₂ ∧
      bytesAt s₁.mem (s₁.gpr .x0) (s₁.gpr .x1).toNat = bytesAt s₂.mem (s₂.gpr .x0) (s₂.gpr .x1).toNat := by
  sig_pub [Proof.MlDsa.sampleInBallContract, Proof.MlDsa.sampleInBallSig, sbK, AArch64.abi, AArch64.argRegs] at h
  obtain ⟨_, hb, _, _, hx2, _, _⟩ := h
  exact ⟨by rw [tauOf, tauOf, hx2], VG.Proof.MlKem.map_toNat_inj hb⟩

theorem sb_ret {s s' : State} {tr : List Leak} (h : (sampleInBallContract AArch64.abi 48).pre s)
    (e : Exec isa (Impl.MlDsa.AArch64.Optimized.Ball.codeWith keccak.callee) s tr s') :
    (s'.gpr .x0).setWidth 32 =
      if (ballFold (tauOf s) (H (bytesAt s.mem (s.gpr .x0) (s.gpr .x1).toNat) 272)).2 = 256 then 1 else 0 := by
  obtain ⟨_, _, e', _, hq⟩ := Optimized.Ball.correctWith keccak s (sb_pre s h)
  obtain ⟨-, rfl⟩ := Exec.det e e'
  exact hq.1

end

theorem one_ne_zero32 : (1 : BitVec 32) ≠ 0 := by decide

/-- The primitives satisfy what the proofs of signing need of them. -/
theorem prims_okWith : PrimsOk (primsWith keccak.callee) signStack where
  s48 := by decide
  sl := by decide
  ntt := by
    have h := Proof.MlDsa.AArch64.Arith.Neon.ntt_verified
    unfold Proof.MlDsa.nttContract at h ⊢
    exact CalleeOk.of_verified (by decide) h (by decide) (by dsimp only [primsWith]; decide +kernel) (by dsimp only [primsWith]; lit_decide)
  rej3 := CalleeOk.of_verified (S := signStack) (by decide)
    (Optimized.ResidentRej.three_verified keccak.callee.pairedSha3) (by decide)
    (by have := Optimized.ResidentRej.three_depth keccak.callee.pairedSha3; dsimp only [primsWith, signStack]; omega)
    (Optimized.ResidentRej.three_noDit _)
  rej3Ret := Optimized.ResidentRej.three_ret _ (by decide) (by decide)
  rej3Max := fun s t s' h e h1 k hk => by
    obtain ⟨_,u,x,r⟩ := Optimized.ResidentRej.three_ok (sha3 := keccak.callee.pairedSha3)
      (Optimized.ResidentRej.pre_three (by decide) (by decide) h)
    obtain ⟨_,rfl⟩ := Exec.det e x
    exact r.status_max h1 hk
  rejNTT := CalleeOk.of_verified (S := signStack) (by decide) (Proof.MlDsa.AArch64.Sample.rejNTT_verifiedWith keccak) (by decide)
    (by have := Sample.rejNTT_depth keccak; dsimp only [primsWith, signStack]; omega) (VG.Proof.MlDsa.AArch64.Sample.rejNTT_noDit keccak)
  expandMask := CalleeOk.of_verified (S := signStack) (by decide) (Proof.MlDsa.AArch64.Sample.expandMask_verifiedWith keccak) (by decide)
    (by have := Sample.expandMask_depth keccak; dsimp only [primsWith, signStack]; omega) (VG.Proof.MlDsa.AArch64.Sample.expandMask_noDit keccak)
  expandMaskPair := Optimized.ResidentMask.pair_callee (by decide)
  ball := CalleeOk.of_verified (S := signStack) (by decide) (Proof.MlDsa.AArch64.Optimized.Ball.sampleInBall_verifiedWith keccak) (by decide)
    (by have := Optimized.Ball.codeWith_depth keccak; dsimp only [primsWith, signStack]; omega) (VG.Proof.MlDsa.AArch64.Optimized.Ball.codeWith_noDit keccak)
  highPack := by
    intro g hg
    exact CalleeOk.of_verified (S := signStack) (by decide)
      (Optimized.W1.highPack_verified (VG.Proof.MlDsa.AArch64.Round.isG_of_mem hg))
      (by decide) (by dsimp only [primsWith]; rcases VG.Proof.MlDsa.AArch64.Round.isG_of_mem hg with rfl | rfl <;> decide +kernel)
      (by dsimp only [primsWith]; rcases VG.Proof.MlDsa.AArch64.Round.isG_of_mem hg with rfl | rfl <;> lit_decide)
  bitPack := CalleeOk.of_verified (S := signStack) (by decide) Proof.MlDsa.AArch64.Optimized.KeygenPack.signed_verified (by decide)
    (by dsimp only [primsWith]; decide +kernel) (by dsimp only [primsWith]; lit_decide)
  bitUnpack := CalleeOk.of_verified (S := signStack) (by decide) Proof.MlDsa.AArch64.Pack.bitUnpack_verified (by decide)
    (by dsimp only [primsWith]; decide +kernel) (by dsimp only [primsWith]; lit_decide)
  hintBitPack := CalleeOk.of_verified (S := signStack) (by decide) Proof.MlDsa.AArch64.Pack.hintBitPack_verified (by decide)
    (by dsimp only [primsWith]; decide +kernel) (by dsimp only [primsWith]; lit_decide)
  rejRet := RetPub.of_noDit (Sample.rejNTT_noDit keccak) (fun _ d h => pre_withDit d h)
    fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂, hp⟩ e₁ e₂ =>
    ⟨(Proof.MlDsa.AArch64.Sample.rejNTT_verifiedWith keccak).2.1 s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂,
      show _ = _ by rw [rn_ret h₁ e₁, rn_ret h₂ e₂, rn_pub s₁ s₂ hp]⟩
  rejMax := fun s t s' h e h1 => by
    rw [rn_ret h e] at h1
    by_cases hf : (VG.Proof.MlDsa.Sample.rnFold [] (G (bytesAt s.mem (s.gpr .x0) 34) 1008)).length = 256
    · rw [rejNTTPoly_mono (show 1008 ≤ maxBounds.rejNTT by decide) (VG.Proof.MlDsa.Sample.rejNTT_some hf)]; rfl
    · rw [ifn hf] at h1; exact absurd h1.symm one_ne_zero32
  ballRet := RetPub.of_noDit (Optimized.Ball.codeWith_noDit keccak) (fun _ d h => pre_withDit d h)
    fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂, hp⟩ e₁ e₂ =>
    ⟨(Proof.MlDsa.AArch64.Optimized.Ball.sampleInBall_verifiedWith keccak).2.1 s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂,
      show _ = _ by rw [sb_ret h₁ e₁, sb_ret h₂ e₂, (sb_pub s₁ s₂ hp).1, (sb_pub s₁ s₂ hp).2]⟩
  ballMax := fun s t s' h e h1 => by
    rw [sb_ret h e] at h1
    by_cases hf : (VG.Proof.MlDsa.Sample.ballFold (VG.Proof.MlDsa.AArch64.Sample.tauOf s)
      (H (bytesAt s.mem (s.gpr .x0) (s.gpr .x1).toNat) 272)).2 = 256
    · rw [sampleInBall_mono (show 272 ≤ maxBounds.ball by decide)
        (VG.Proof.MlDsa.Sample.sampleInBall_some _ (by decide) hf)]; rfl
    · rw [ifn hf] at h1; exact absurd h1.symm one_ne_zero32

end VG.Proof.MlDsa.AArch64.Sign
