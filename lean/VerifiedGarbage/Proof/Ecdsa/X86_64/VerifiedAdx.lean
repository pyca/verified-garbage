module

public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.P256.Prime
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Ecdsa.X86_64.LitAdx
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Verified
import VerifiedGarbage.Proof.Framework.LitShare
public import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombTop
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.P256.Prime
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.LitAdx
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Verified
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.CombTop
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.P256.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified

/-!
# ECDSA over P-256 on x86-64 with BMI2 and ADX: `Verified`

`p256x` is `p256` multiplying with BMI2 and ADX (`Mod.adx`), which the proof
of `sign_ok` covers as it covers any multiplication (`Proof/Mont/X86_64/Rounds.lean`):
the same curve, so the same facts (`p256x_ok`, from `p256_ok` but for the
inversions' constants, decided again) and the same precondition.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass

theorem p256x_ok (hI : InvSounds) : CfgOk p256x :=
  have h := p256_ok hI
  { h with
    comb := fun _ h => by cases h
    inv := fun _ => ⟨by decide, @hI _ p256.C.p_ne_zero Proof.P256.p_prime,
      InvOk.ofMod (by decide +kernel) (by decide)⟩
    inv_n := fun _ => ⟨@hI _ p256.C.n_ne_zero Proof.P256.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩ }

/-- `p256_htop`, for `p256x`, the same curve. -/
theorem p256x_htop (hL : Law Spec.P256.curve) :
    HCombTBase p256x p256HComb 2 (Cfg.topTeeth p256HTop.2) p256HTop.2 (ptN Spec.P256.curve Proof.P256.hcomb7P) :=
  have h := p256_htop hL
  ⟨h.hamb, h.top, h.s2, h.wb, h.tb, h.nc, h.N, h.n2, h.nle, h.n8, h.npr⟩

/-- `[k]G` is a call of `vg_p256_mul_base_adx`, which calls its comb's additions and doubling
(`vg_p256_comb_madd_adx`, `vg_p256_comb_maddp_adx` for the pipelined full combs,
`vg_p256_comb_dbl_adx`): the signed comb with a top comb (`mulBaseT_ok`). -/
theorem p256x_mulBase (hL : Law Spec.P256.curve) (hI : InvSounds) : MulBaseOkI p256x :=
  ⟨fun _ => ⟨_, rfl, by decide⟩, fun h => absurd h (by decide), fun _ d hd => by
    cases hd
    intro _ _ hs hmp hz hTM hout htop
    rw [mulBaseBody_top (st := 1) rfl rfl rfl rfl]
    obtain ⟨hT, ho⟩ := htop (n := p256HTop.1) (row := p256HTop.2) rfl
    exact mulBaseT_ok (c := p256x) (d := p256HComb) (st := 2) (top := p256HTop) (p256x_ok hI).toBaseCfgOk hL
      (p256x_htop hL) p256_hN (p256_fix hL) p256_safe hs hmp hz hTM hout hT ho⟩

theorem sign_inlineOk_adx : signP256Adx.InlineOkN 2 = true := by lit_decide

/-- The signature inlined at every depth is the code the proofs run. -/
theorem sign_inlineAll_adx : signP256Adx.inlineAll = signI p256x := by kernel_rfl

theorem sign_x86_adx (hL : Law Spec.P256.curve) (hI : InvSounds) (s : State)
    (hs : signX86_64.pre s) :
    ∃ t s', Exec isa signP256Adx.inlineAll s t s' ∧ abiPreserved s s' ∧ signX86_64.post s s' :=
  sign_x86_of (p256x_ok hI) hL ⟨fun _ h => (by cases h), fun _ h => by cases h⟩ (p256x_mulBase hL hI)
    (fun _ h => { pre_of h with }) (fun _ _ => id) sign_inlineAll_adx sign_inlineOk_adx (by lit_decide)
    (by lit_decide) (by lit_decide) s hs

/-- `signP256Adx` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`). -/
def signP256AdxErased : Prog isa := Code.erase signP256Adx

materialize_shared signP256AdxErased

theorem sign_ct_adx : ConstantTime isa signX86_64.pre signX86_64.pub signP256Adx :=
  VG.Taint.constantTime_mapBlocks (c' := signP256AdxErased) (taintSym_eraseInv ["VG_P256_COMB", "VG_P256_COMB_TOP"])
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]) rfl
    (fun _ _ _ _ ⟨h0, h1, h2, h3, h4, h5, hsy⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h0, fun n hn => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact hsy _ (gtab_mem_consts (c := p256) rfl)
        · exact hsy _ (gtop_mem_consts (c := p256) rfl)⟩)
    rfl (by taint_decide)

theorem signS_inlineOk_adx : signP256AdxS.InlineOkN 3 = true := by lit_decide

/-- The function with its calls, for a caller (RFC 6979's) that keeps its
buffers off the 24 bytes below `rsp`. -/
theorem sign_call_x86_adx (hL : Law Spec.P256.curve)
    (hI : InvSounds) (s : State) (hs : signX86_64.pre s) (hc : Clear (holeN (s.gpr .rsp) 3) s) :
    ∃ t s', Exec isa signP256AdxS s t s' ∧ abiPreserved s s' ∧ signX86_64.post s s' :=
  ok_of_inlineAll (k := signX86_64) signS_inlineOk_adx (by decide)
    (fun s hs => let ⟨t, s', he, h⟩ := sign_x86_adx hL hI s hs;
      ⟨t, s', Proof.P256.X86_64.Shared.same signP256Adx _ _ _ he, h⟩)
    (fun s b hv u hs hc hp => post_patch s b hv u hs hc hp) s ⟨hs, hc⟩

/-- Constant time, as `signP256Adx` is. -/
theorem signS_ct_adx (hL : Law Spec.P256.curve) (hI : InvSounds) :
    ConstantTime isa (signX86_64.clearN 3).pre signX86_64.pub signP256AdxS :=
  ConstantTime.outlined (Code.OkN_succ sign_inlineOk_adx) signS_inlineOk_adx (Proof.P256.X86_64.Shared.same signP256Adx) (by decide)
    (fun s hs => let ⟨t, s', he, _⟩ := sign_x86_adx hL hI s hs.1; ⟨t, s', he⟩) (fun _ h => h.2) (fun _ _ _ _ h => h.1)
    fun _ _ _ _ _ _ h₁ h₂ => sign_ct_adx _ _ _ _ _ _ h₁.1 h₂.1

end VG.Proof.Ecdsa.X86_64
