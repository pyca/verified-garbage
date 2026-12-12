module

public import VerifiedGarbage.Impl.Rsa.X86.Fn
public import VerifiedGarbage.Proof.Bignum.X86.CrtRt.TimeTop
public import VerifiedGarbage.Proof.Bignum.X86.PrecomputeVerified
public import VerifiedGarbage.Proof.Bignum.X86.PrivPre.Instance
public import VerifiedGarbage.Proof.Framework.X86.Scrub
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Proof.Rsa.X86.BatchLaw
public import VerifiedGarbage.Proof.Rsa.X86.CvVerified
public import VerifiedGarbage.Proof.Rsa.X86.KcVerified
public import VerifiedGarbage.Proof.Rsa.X86.Rd.GcdW
public import VerifiedGarbage.Proof.Rsa.X86.Rd.TimingW
public import VerifiedGarbage.Proof.Rsa.X86.RtShape
public import VerifiedGarbage.Proof.Rsa.X86.ScrubOut
public import VerifiedGarbage.Spec.Rsa.Contract
public import VerifiedGarbage.Spec.Rsa.PrivatePrecompute
public import VerifiedGarbage.Spec.Rsa.RecoverDet
import VerifiedGarbage.Proof.Divstep.Alg32
import VerifiedGarbage.Proof.Framework.ForallLength
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Rsa.Divstep.OddInput
import VerifiedGarbage.Proof.Rsa.X86.GcdBatchRt.Body
import VerifiedGarbage.Proof.Rsa.X86.InvBatchRt.FBody
meta import VerifiedGarbage.Proof.Framework.X86.Scrub
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Impl.Rsa.X86.Fn
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Rsa.X86.RtShape

/-! # Closed arithmetic proofs supplied at RSA registration -/

@[expose] public section
namespace VG.Proof.Rsa.X86
instance batchLaw : BatchLaw where
  gcd_ok := GcdBatchRt.body_ok
  inv_ok := InvBatchRt.F.body_ok
end VG.Proof.Rsa.X86

end

/-! # The fused GCD's convergence on i686 (`GcdDone`)

After any `steps ≥ 80 (n + 1) + 1` divsteps the run from `(1, p, oddInput p x)` has `g = 0` and
`|f| = gcd(p, x)` (`done_words`), so after `3 (n + 1)` batches of thirty. A separate module, imported by the
registration alone, so that the bound's algebra stays out of the proofs that use it.
-/

@[expose] public section

namespace VG.Proof.Rsa.X86.Recover.G

open VG.Proof.Rsa.Divstep (oddInput)
open VG.Proof.Rsa.X86.InvBatchRt.F (rs)

/-- The run has converged after any `steps ≥ 80 (n + 1) + 1` divsteps, for `p, x < 2^(32 n)`. -/
theorem oddInput_done_ge {m x n steps : Nat} (hm : m % 2 = 1)
    (hmR : m < 2 ^ (32 * n)) (hxR : x < 2 ^ (32 * n)) (hs : 80 * (n + 1) + 1 ≤ steps) :
    (Divstep.divsteps steps (1, m, oddInput m x)).2.2 = 0 ∧
      (Divstep.divsteps steps (1, m, oddInput m x)).2.1.natAbs = Nat.gcd m x := by
  have grow : 2 * 2 ^ (32 * n) ≤ 2 ^ (32 * (n + 1)) := by
    rw [show 32 * (n + 1) = 32 * n + 32 by omega_using [], pow_add]; omega_using []
  have h := VG.Proof.Rsa.Divstep.done_words (w := n + 1) (steps := steps) (by omega_using [])
    (by exact_mod_cast hm) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Or.inr (by exact_mod_cast VG.Proof.Rsa.Divstep.oddInput_odd (x := x) hm))
    (by exact_mod_cast (hmR.le.trans (by omega_using [grow] : 2 ^ (32 * n) ≤ 2 ^ (32 * (n + 1)))))
    (by exact_mod_cast ((VG.Proof.Rsa.Divstep.oddInput_lt hmR hxR).le.trans grow)) hs
  rw [Int.gcd_natCast_natCast, VG.Proof.Rsa.Divstep.oddInput_gcd] at h
  exact h

/-- After `j ≥ 3 (n + 1)` batches, `g = 0` and `|f| = gcd(p, x)`. -/
theorem rs_done' {p iv x n j : Nat} (odd : p % 2 = 1) (pc : p < 2 ^ (32 * n)) (xc : x < 2 ^ (32 * n))
    (hj : 3 * (n + 1) ≤ j) : (rs p iv x j).g = 0 ∧ (rs p iv x j).f.natAbs = Nat.gcd p x := by
  have oddI : (p : Int) % 2 = 1 := by exact_mod_cast odd
  have e := (Divstep.W32.invRun_dfg (N := 30) (m := (iv : Int)) (x := (oddInput p x : Int)) oddI j).1
  have d := oddInput_done_ge (steps := 30 * j) odd pc xc (by omega_using [hj])
  rw [← e] at d
  exact d

instance gcdDone : GcdDone := ⟨fun odd pc xc hj => rs_done' odd pc xc hj⟩

end VG.Proof.Rsa.X86.Recover.G

end

/-!
# RSA's key functions on x86 (32-bit), without secret residue

Each is emitted with its cleanup (`Impl.Rsa.X86.Fn`), and returns without
secret residue (`…_scrubbed`): `vg_rsa_recover_primes_det` and
`vg_rsa_check_key`, which call nothing and have no frame, followed by the
tail that clears the registers (`X86.Scrub.verifiedScrubbed`);
`vg_rsa_crt_values`, `vg_rsa_public_precompute` and
`vg_rsa_private_precompute` also by the zeroing of the stack their contracts
reserve (`X86.Scrub.verifiedScrubbedAll`). Their
postconditions read the memory on return only within their outputs
(`X86.Scrub.PostOut`): the words at `pre`, or the octets at `dp`, `dq` and
`qinv` (`bytesAt_of`, `wordsAt_of`). `vg_rsa_private_precompute` calls the
code of `vg_rsa_public_precompute` as the internal
`vg_rsa_public_precompute_core`, which is not scrubbed.

The lemmas they are built from are RSA's other functions' on x86 too
(`Proof/Rsa/X86/ScrubOut.lean`).
-/

@[expose] public section

namespace VG.Proof.Rsa.X86.Scrub

open VG.X86 VG.X86.Scrub

/-! ## Postconditions -/

theorem publicPrecomputeOut (stack : Nat) :
    PostOut (Spec.Rsa.publicPrecomputeContract abi stack) (Spec.Rsa.publicPrecomputeSig.retBits 32) :=
  postOut_of_local (leak := some _) ScrubAbi.plain fun
    | [pre, preLen, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Rsa.publicPrecomputeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have := toNat_sw_le abi ScrubAbi.plain preLen
      rw [wordsAt_of hb.1 (by omega_using [this])]
      exact h

theorem privatePrecomputeOut (stack : Nat) :
    PostOut (Spec.Rsa.privatePrecomputeContract abi stack) (Spec.Rsa.privatePrecomputeSig.retBits 32) :=
  postOut_of_local (leak := some _) ScrubAbi.plain fun
    | [pre, preLen, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Rsa.privatePrecomputeSig, Sig.bufs, List.mem_cons, forall_eq_or_imp, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have := toNat_sw_le abi ScrubAbi.plain preLen
      have e := wordsAt_of (n := (preLen.setWidth abi.ptrBits).toNat) hb.1 (by omega_using [this])
      revert h
      split
      · exact fun h => ⟨h.1, e.trans h.2⟩
      · exact fun h => ⟨h.1, e.trans h.2⟩

theorem crtValuesOut (stack : Nat) :
    PostOut (Spec.Rsa.crtValuesContract abi stack) (Spec.Rsa.crtValuesSig.retBits 32) :=
  postOut_of_local_pre (leak := some _) ScrubAbi.plain fun vs m m₁ m₂ r hl => by
      revert vs; refine forall_length (n := 16) ?_
      intro dp dpLen dq dqLen qinv qinvLen _ _ _ pLen _ qLen _ _ _ _ hp hb h
      simp only [Spec.Rsa.crtValuesSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
      obtain ⟨-, -, -, -, -, hdp, hqi, hdq, -⟩ := hp
      have ep := bytesAt_of hb.1 (hdp ▸ toNat_sw_le abi ScrubAbi.plain dpLen)
      have eq := bytesAt_of hb.2.1 (hdq ▸ toNat_sw_le abi ScrubAbi.plain dqLen)
      have ei := bytesAt_of hb.2.2.1 (hqi ▸ toNat_sw_le abi ScrubAbi.plain qinvLen)
      revert h
      generalize Option.map _ _ = v
      cases v <;> simp only [Spec.Rsa.writtenAll, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ep, eq, ei] <;> exact id

theorem recoverPrimesDetOut (stack : Nat) :
    PostOut (Spec.Rsa.recoverPrimesDetContract abi stack) (Spec.Rsa.recoverPrimesDetSig.retBits 32) :=
  postOut_of_local_pre (leak := some _) ScrubAbi.plain fun vs m m₁ m₂ r hl => by
      revert vs; refine forall_length (n := 12) ?_
      intro p pLen q qLen _ nLen _ _ _ _ _ _ hp hb h
      simp only [Spec.Rsa.recoverPrimesDetSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
      obtain ⟨-, hpn, hqn, -⟩ := hp
      have ep := bytesAt_of hb.1 (hpn ▸ toNat_sw_le abi ScrubAbi.plain pLen)
      have eq := bytesAt_of hb.2.1 (hqn ▸ toNat_sw_le abi ScrubAbi.plain qLen)
      revert h
      generalize Option.map _ _ = v
      cases v <;> simp only [Spec.Rsa.writtenAll, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ep, eq] <;> exact id

/-! ## The functions, with their cleanup -/

/-- `vg_rsa_recover_primes_det`, with its cleanup, returns without secret residue. -/
theorem recoverPrimesDet_scrubbed :
    VerifiedScrubbed target Impl.Rsa.X86.Fn.recoverPrimesDet (Spec.Rsa.recoverPrimesDetContract abi 96) 32 :=
  verifiedScrubbedAll (api := Spec.Rsa.recoverPrimesDetApi) {
    code := Impl.Rsa.X86.RecoverDetRt.code
    verified := Proof.Rsa.X86.Recover.verifiedD
    spSafe := Proof.Rsa.X86.RtShape.recoverDet_spSafe }
    (recoverPrimesDetOut _)

/-- `vg_rsa_check_key`, with its cleanup, returns without secret residue. -/
theorem checkKey_scrubbed :
    VerifiedScrubbed target Impl.Rsa.X86.Fn.checkKey (Proof.Rsa.X86.KeyCheck.contract true) 32 :=
  verifiedScrubbed (api := Spec.Rsa.checkKeyApi) {
    code := Impl.Rsa.X86.KeyCheckRt.code true
    verified := Proof.Rsa.X86.KeyCheck.verified true
    spSafe := Proof.Rsa.X86.RtShape.check_spSafe true }

/-- `vg_rsa_crt_values`, with its cleanup, returns without secret residue. -/
theorem crtValues_scrubbed :
    VerifiedScrubbed target Impl.Rsa.X86.Fn.crtValues (Spec.Rsa.crtValuesContract abi 52) 32 :=
  verifiedScrubbedAll (api := Spec.Rsa.crtValuesApi)
    { code := Impl.Rsa.X86.CrtValuesRt.code
      verified := Proof.Rsa.X86.CrtValues.verified
      spSafe := Proof.Rsa.X86.RtShape.crtValues_spSafe }
    (crtValuesOut _)

/-- `vg_rsa_public_precompute`, with its cleanup, returns without secret residue. -/
theorem publicPrecompute_scrubbed :
    VerifiedScrubbed target Impl.Rsa.X86.Fn.publicPrecompute (Spec.Rsa.publicPrecomputeContract abi 96) 32 :=
  verifiedScrubbedAll (api := Spec.Rsa.publicPrecomputeApi)
    { code := Impl.Bignum.X86.PrecomputeFn.code
      verified := Proof.Bignum.X86.precompute_verified }
    (publicPrecomputeOut _)

/-- `vg_rsa_private_precompute`, with its cleanup, returns without secret residue. -/
theorem privatePrecompute_scrubbed :
    VerifiedScrubbed target Impl.Rsa.X86.Fn.privatePrecompute
      (Spec.Rsa.privatePrecomputeContract abi Proof.Bignum.X86.PrivPre.stackBytes) 32 :=
  verifiedScrubbedAll (api := Spec.Rsa.privatePrecomputeApi)
    { code := Proof.Bignum.X86.PrivPre.ppCode
      verified := Proof.Bignum.X86.PrivPre.pp_verified
      spSafe := Proof.Bignum.X86.PrivPre.pp_spSafe }
    (privatePrecomputeOut _)

end VG.Proof.Rsa.X86.Scrub
