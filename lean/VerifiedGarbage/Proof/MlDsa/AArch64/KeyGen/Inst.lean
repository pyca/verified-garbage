module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.Prims
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Hash
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Lay
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.RestRow
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.HighPackInit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseVec
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseFrame
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseLoop
public import VerifiedGarbage.Proof.Sha3.AArch64.Variant
import Std.Tactic.BVDecide.Normalize.Prop
import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Neon.Ntt
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.AddSub
import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Common
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Lit
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Ntt
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.OptimizedSecrets
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp3
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BallResident
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejFold
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejTwoVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.HintUnpack
import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Lit
import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Unpack
import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Arith
import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Basic
import VerifiedGarbage.Proof.MlDsa.AArch64.Round.NormLt
import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.RejNttCT
import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.Rel
import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.Sponge
import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.Round.Decompose
import VerifiedGarbage.Proof.MlKem.AArch64.Common
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.TCB.Axioms
meta import Std.Tactic.BVDecide.Normalize.Prop
meta import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.Prims
meta import VerifiedGarbage.Proof.Framework.AArch64.Simd
meta import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
meta import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
meta import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Hash
meta import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.OptimizedSecrets
meta import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.RestRow
meta import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp3
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.HighPackInit
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseVec
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejFold
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseFrame
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseLoop
meta import VerifiedGarbage.Proof.MlDsa.Arith.Mem
meta import VerifiedGarbage.Proof.MlDsa.DecideAt
meta import VerifiedGarbage.Proof.MlDsa.Round.Decompose
meta import VerifiedGarbage.Proof.MlKem.AArch64.Common
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.TCB.Axioms

/-!
# ML-DSA key generation on AArch64: `vg_mldsa44_keygen`, `vg_mldsa65_keygen`, `vg_mldsa87_keygen`

The function's first and last pieces, for any parameter set of Table 1 and
any verified implementations of the primitives: it returns 1 with
`KeyGen_internal(ξ)` in `pk` and `sk` if every sampler succeeded (for some
bounds), and 0 if key generation fails within the least bounds; it leaks only
the pointers, `ρ` and what `RejBoundedPoly` leaks. The function is
`KeyGen/OptimizedVerified.lean`'s (`Optimized.keyGen_verified`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen

variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt bitPack simpleBitPack keyGenInternal)
open VG.Proof.MlDsa (polyAt Reduced PolyIs)
open VG.Proof.MlDsa.KeyGen (dotK tK t1K t0K pkK skK)
open VG.Spec.Sha3 (bytesAt)

/-! ## The keys in memory -/

theorem flatMap_congr_mem {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x (List.mem_cons_self ..),
      flatMap_congr_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem t1Max_eq : Spec.MlDsa.t1Max = 1023 := by decide

theorem pa_zero (s : State) (r : Reg) : pa s (r, 0) = s.gpr r := BitVec.add_zero _

/-! ## `tr = H(pk, 64)` -/

theorem trHash_chk {p : Params} (hF : PFacts p) :
    hashChkAt 0 200 kgR (kgW p) [⟨.x25, 136 * planBlocks p, p.pkLen - 136 * planBlocks p⟩] ⟨.x27, 64, 64⟩ = true := by
  rcases hF.mem with rfl | rfl | rfl <;> decide

theorem trHash_taint {p : Params} (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) :
    ∀ {P : State → State → Prop}, (∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ bases, x.gpr r = y.gpr r) →
      RelCT isa P ((trHashWith keccak.callee) p) fun _ _ => True := by
  intro P hr
  obtain ⟨hint, hh⟩ := keccak.mldsaTrHashTaint p hp
  exact VectorTaint.relRegs bases hr hh

/-! ## The return -/

theorem outcome_of {p : Params} {σ : State} {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64}
    (hl : 0 < p.ℓ) (hG : Good p σ (p.k * p.ℓ) (p.ℓ + p.k) A S R) :
    Spec.MlDsa.Outcome (fun b => keyGenInternal p b (xiOf σ)) (R.setWidth 32)
      (pkK p A S (rhoOf p σ), skK p A S (rhoOf p σ) (kOf p σ)) := by
  rcases hG with ⟨rfl, b, hbA, hbS⟩ | ⟨rfl, hn⟩
  · refine .inl ⟨rfl, b, ?_⟩
    show keyGenInternal p b (xiOf σ) = _
    rw [Proof.MlDsa.KeyGen.keyGenInternal_eq,
      Proof.MlDsa.KeyGen.expandA_some (A := fun r s => A (p.ℓ * r + s)) fun r hr s hs => ?_,
      Option.bind_some, Proof.MlDsa.KeyGen.expandS_some (S := S) hbS, Option.map_some,
      Proof.MlDsa.KeyGen.kgRest_eq]
    have := hbA (p.ℓ * r + s) (idx_lt hr hs)
    rwa [Nat.mul_add_div hl, Nat.div_eq_of_lt hs, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hs] at this
  · exact .inr ⟨rfl, hn⟩

end VG.Proof.MlDsa.AArch64.KeyGen

end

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

theorem prims_okWith : PrimsOk (primsWith keccak.callee) 80 where
  room := by decide
  sl := by decide
  ntt := by
    have h := Arith.Neon.ntt_verified
    unfold Proof.MlDsa.nttContract Proof.MlDsa.inPlaceContract at h ⊢
    exact CalleeOk.of_verified (by decide) h (by decide) (by dsimp only [primsWith]; decide) (by dsimp only [primsWith]; lit_decide)
  rejNtt := CalleeOk.of_verified (by decide) (Sample.rejNTT_verifiedWith keccak) (by decide) (by have := Sample.rejNTT_depth keccak; dsimp only [primsWith]; omega) (VG.Proof.MlDsa.AArch64.Sample.rejNTT_noDit keccak)
  rej3 := CalleeOk.of_verified (by decide) (Optimized.ResidentRej.three_verified keccak.callee.pairedSha3) (by decide)
    (by have := Optimized.ResidentRej.three_depth keccak.callee.pairedSha3; dsimp only [primsWith]; omega)
    (Optimized.ResidentRej.three_noDit _)
  rej3Ret := Optimized.ResidentRej.three_ret _
  rej2 := CalleeOk.of_verified (by decide) (Optimized.ResidentRej.Two.two_verified keccak.callee.pairedSha3) (by decide)
    (by have := Optimized.ResidentRej.Two.two_depth keccak.callee.pairedSha3; dsimp only [primsWith]; omega)
    (Optimized.ResidentRej.Two.two_noDit _)
  rej2Ret := Optimized.ResidentRej.Two.two_ret _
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
