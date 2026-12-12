module

public import VerifiedGarbage.Impl.Rsa.RISCV64.Fn
public import VerifiedGarbage.Proof.Bignum.RISCV64.PreVerified
public import VerifiedGarbage.Proof.Bignum.RISCV64.PrivPreVerified
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Rsa.RISCV64.CrtValVerified
public import VerifiedGarbage.Proof.Rsa.RISCV64.KeyChkCkV
public import VerifiedGarbage.Proof.Rsa.RISCV64.RdCT
public import VerifiedGarbage.Proof.Rsa.RISCV64.RdCorrect
public import VerifiedGarbage.Proof.Rsa.RISCV64.Scrub

/-!
# `vg_rsa_recover_primes_det` on RISC-V: verified

`rd_verified`: correct (`rd_correct`, `RdCorrect.lean`), constant time
(`code_ct`, `RdCT.lean`), and the contract on the registers and the stack
implied by the shared contract (`rd_implies`, `RdFront.lean`).
-/

@[expose] public section

namespace VG.Proof.Rsa.RISCV64.RecDet

open VG VG.RISCV64

open VG.Proof.Rsa.RISCV64.Keys (wp_seqs_cons wp_seqs_append)
open VG.Impl.Rsa.RISCV64.Keys (seqs)
open VG.Impl.Rsa.RISCV64.RecoverDet (setup loads prod det deMinus twos gcd divA divB minus4n sqrt factors)

/-- For the constant-time proof: a valid modulus's run up to the stores ends
with the body's registers and the working space as on entry (`S7`). -/
theorem pre_ok [InvLaw] : ∀ d s, S5 d s → s.gpr .s0 = 0 → WP isa (seqs [setup, loads, prod, det]) s (S7 d) := by
  rintro d s ⟨s0, c0, c, x0⟩ z
  have h := preC_of c0.1
  have three := (nv_facts (x0.mp z)).2
  have hmv := x0.mp z
  have w : WP isa (seqs [setup, loads, prod, det]) s fun t => ∃ q rem, Det s0 q rem t := by
    rw [wp_seqs_cons (List.cons_ne_nil _ _)]
    refine WP.mono (setup_ok h c) fun t1 ⟨c1, w1, z1⟩ => ?_
    rw [wp_seqs_cons (List.cons_ne_nil _ _)]
    refine WP.mono (loads_ok h c1 w1 z1) fun t2 l2 => ?_
    rw [wp_seqs_cons (List.cons_ne_nil _ _)]
    refine WP.mono (prod_ok h l2) fun t3 p3 => ?_
    show WP isa det t3 _
    unfold det
    rw [wp_seqs_cons (List.cons_ne_nil _ _)]
    refine WP.mono (deMinus_ok h p3) fun t4 d4 => ?_
    rw [show [twos, gcd, divA, divB, minus4n, sqrt, factors] =
      [twos, gcd, divA] ++ [divB, minus4n, sqrt, factors] from rfl, wp_seqs_append (by simp) (by simp)]
    exact WP.mono (stA_ok h three (nv_top hmv (Nat.le_trans (by decide : 1 ≤ 64) h.k1)) d4) fun t5 s5 =>
      stB_ok h three s5
  exact WP.mono w fun t ⟨_, _, dt⟩ => ⟨s0, c0, dt.cb, dt.ws⟩

/-- `vg_rsa_recover_primes_det`. -/
theorem rd_verified [InvLaw] :
    Verified RISCV64.target VG.Impl.Rsa.RISCV64.RecoverDet.code (Spec.Rsa.recoverPrimesDetContract RISCV64.abi) :=
  Verified.of_correct (k := fnContract) rd_correct (code_ct pre_ok) rd_implies

end VG.Proof.Rsa.RISCV64.RecDet

end

/-!
# RSA's key functions on RISC-V, as emitted

`vg_rsa_public_precompute`, `vg_rsa_private_precompute`, `vg_rsa_crt_values`,
`vg_rsa_check_key` and `vg_rsa_recover_primes_det` with their cleanup
(`Impl.Rsa.RISCV64.Fn`): each meets its contract in constant time and returns
without secret residue (`VerifiedScrubbed`, by
`RISCV64.Scrub.verifiedScrubbedAll`), which is what its registration binds. What
the cleanup needs of each function's code (`Scrub.scrubSide`) is evaluated
here, by the kernel.
-/

@[expose] public section

namespace VG.Proof.Rsa.RISCV64.Fn

open VG.RISCV64 VG.RISCV64.Scrub

theorem publicPrecompute :
    VerifiedScrubbed target Impl.Rsa.RISCV64.Fn.publicPrecompute
      (Spec.Rsa.publicPrecomputeContract abi) 32 :=
  verifiedScrubbedAll (api := Spec.Rsa.publicPrecomputeApi) (W := 0)
    { code := Impl.Bignum.RISCV64.Precompute.precompute,
      verified := Proof.Bignum.RISCV64.Pre.precompute_verified }
    (Scrub.publicPrecomputeOut 0) (by lit_decide)

theorem privatePrecompute :
    VerifiedScrubbed target Impl.Rsa.RISCV64.Fn.privatePrecompute
      (Spec.Rsa.privatePrecomputeContract abi) 32 :=
  verifiedScrubbedAll (api := Spec.Rsa.privatePrecomputeApi) (W := 0)
    { code := Impl.Bignum.RISCV64.PrivPre.code,
      verified := Proof.Bignum.RISCV64.PrivPre.pp_verified }
    (Scrub.privatePrecomputeOut 0) (by lit_decide)

/-- What the cleanup needs of `vg_rsa_crt_values`'s code, stated without
the inverse's law its proof takes. -/
theorem crtValues_side : scrubSide Impl.Rsa.RISCV64.CrtValues.code 0 32 [] = true := by lit_decide

theorem crtValues [InvLaw] :
    VerifiedScrubbed target Impl.Rsa.RISCV64.Fn.crtValues (Spec.Rsa.crtValuesContract abi) 32 :=
  verifiedScrubbedAll (api := Spec.Rsa.crtValuesApi) (W := 0)
    { code := Impl.Rsa.RISCV64.CrtValues.code, verified := CrtValues.crtValues_verified }
    (Scrub.crtValuesOut 0) crtValues_side

theorem checkKey :
    VerifiedScrubbed target Impl.Rsa.RISCV64.Fn.checkKey (Spec.Rsa.checkKeyContract abi) 32 :=
  verifiedScrubbedAll (api := Spec.Rsa.checkKeyApi) (W := 0)
    { code := Impl.Rsa.RISCV64.CheckKey.code, verified := KeyCheck.ck_verified }
    (Scrub.checkKeyOut 0) (by lit_decide)

/-- What the cleanup needs of `vg_rsa_recover_primes_det`'s code, stated
without the inverse's law its proof takes. -/
theorem recoverPrimesDet_side : scrubSide Impl.Rsa.RISCV64.RecoverDet.code 0 32 [] = true := by
  lit_decide

theorem recoverPrimesDet [InvLaw] :
    VerifiedScrubbed target Impl.Rsa.RISCV64.Fn.recoverPrimesDet
      (Spec.Rsa.recoverPrimesDetContract abi) 32 :=
  verifiedScrubbedAll (api := Spec.Rsa.recoverPrimesDetApi) (W := 0)
    { code := Impl.Rsa.RISCV64.RecoverDet.code, verified := RecDet.rd_verified }
    (Scrub.recoverPrimesDetOut 0) recoverPrimesDet_side

end VG.Proof.Rsa.RISCV64.Fn
