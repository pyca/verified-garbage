module

import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BallResident
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.Depth
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Main
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.Prims
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Lay
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp
public import VerifiedGarbage.Proof.Sha3.AArch64.Variant
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Mul
import VerifiedGarbage.Proof.MlDsa.AArch64.Round.NormLt
import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.RejNttCT
import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Unpack
import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.HintUnpack
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Ntt
import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Neon.Ntt
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Arith
import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Basic
import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.Sponge
import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.Rel
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Lit
import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseLoop
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.HighPackInit
import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.MlDsa.Round.Decompose
import VerifiedGarbage.Proof.MlKem.AArch64.Common
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseLoop
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.HighPackInit
meta import VerifiedGarbage.Proof.MlDsa.Arith.Mem
meta import VerifiedGarbage.Proof.MlDsa.Round.Decompose
meta import VerifiedGarbage.Proof.MlKem.AArch64.Common
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseVec
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseFrame
import VerifiedGarbage.Proof.Framework.AArch64.Simd
meta import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseVec
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseFrame
meta import VerifiedGarbage.Proof.Framework.AArch64.Simd

/-!
# ML-DSA key generation on AArch64, with this library's primitives

The AArch64 implementations of the primitives (`primsWith`), with any
implementation of the Keccak permutation, are verified with at most 16 bytes
of stack, and their frames use at most that (`prims_okWith`), which key
generation (`KeyGen/OptimizedVerified.lean`), signing and verification
with them take.
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen

variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen

theorem prims_okWith : PrimsOk (primsWith keccak.callee) 48 where
  s48 := Nat.le_refl _
  sl := by decide
  ntt := by
    have h := Arith.Neon.ntt_verified
    unfold Proof.MlDsa.nttContract Proof.MlDsa.inPlaceContract at h ⊢
    exact CalleeOk.of_verified (by decide) h (by decide) (by dsimp only [primsWith]; decide) (by dsimp only [primsWith]; lit_decide)
  rejNtt := CalleeOk.of_verified (by decide) (Sample.rejNTT_verifiedWith keccak) (by decide) (by have := Sample.rejNTT_depth keccak; dsimp only [primsWith]; omega) (VG.Proof.MlDsa.AArch64.Sample.rejNTT_noDit keccak)
  rej3 := CalleeOk.of_verified (by decide) (Optimized.ResidentRej.three_verified keccak.callee.pairedSha3) (by decide)
    (by have := Optimized.ResidentRej.three_depth keccak.callee.pairedSha3; dsimp only [primsWith]; omega)
    (Optimized.ResidentRej.three_noDit _)
  rej3Ret := Optimized.ResidentRej.three_ret _ (by decide) (by decide)
  ball := CalleeOk.of_verified (by decide) (Optimized.Ball.sampleInBall_verifiedWith keccak) (by decide) (by have := Optimized.Ball.codeWith_depth keccak; dsimp only [primsWith]; omega) (VG.Proof.MlDsa.AArch64.Optimized.Ball.codeWith_noDit keccak)
  normLt := CalleeOk.of_verified (by decide) Round.normLt_verified (by decide) (by dsimp only [primsWith]; decide) (by dsimp only [primsWith]; lit_decide)
  bitUnpack := CalleeOk.of_verified (by decide) Pack.bitUnpack_verified (by decide) (by dsimp only [primsWith]; decide) (by dsimp only [primsWith]; lit_decide)
  unpackT1 := CalleeOk.of_verified (by decide) Pack.unpackT1_verified (by decide) (by dsimp only [primsWith]; decide) (by dsimp only [primsWith]; lit_decide)
  hintUnpack := CalleeOk.of_verified (by decide) Pack.hintBitUnpack_verified (by decide) (by dsimp only [primsWith]; decide) (by dsimp only [primsWith]; lit_decide)

/-! The primitives that call no permutation, with 16 bytes of stack, for the
functions that call nothing else (preparing a key). -/

theorem ntt_16 : CalleeOk 16 (primsWith keccak.callee).ntt (nttContract AArch64.abi 16) := by
  have h := Arith.Neon.ntt_verified
  unfold Proof.MlDsa.nttContract Proof.MlDsa.inPlaceContract at h ⊢
  exact CalleeOk.of_verified (by decide) h (by decide) (by dsimp only [primsWith]; decide) (by dsimp only [primsWith]; lit_decide)

theorem bitUnpack_16 : CalleeOk 16 (primsWith keccak.callee).bitUnpack (bitUnpackContract AArch64.abi 16) :=
  CalleeOk.of_verified (by decide) Pack.bitUnpack_verified (by decide) (by dsimp only [primsWith]; decide) (by dsimp only [primsWith]; lit_decide)

theorem unpackT1_16 : CalleeOk 16 (primsWith keccak.callee).unpackT1 (unpackT1Contract AArch64.abi 16) :=
  CalleeOk.of_verified (by decide) Pack.unpackT1_verified (by decide) (by dsimp only [primsWith]; decide) (by dsimp only [primsWith]; lit_decide)

end VG.Proof.MlDsa.AArch64.KeyGen
