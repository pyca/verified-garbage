module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.P521.X86_64.Shared
meta import VerifiedGarbage.Proof.P521.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64.Ifma
public import VerifiedGarbage.Proof.Fe48.X86_64.P521Comb8Run
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Verified
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedIfma
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Weierstrass.X86_64.SpillUnch
import VerifiedGarbage.Proof.P521.HComb6
import VerifiedGarbage.Proof.P521.Point
import VerifiedGarbage.Proof.P521.Order
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.P521.X86_64.TaintSumsAdx
import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.P521.Prime
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitIfma
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
meta import VerifiedGarbage.Proof.P521.X86_64.TaintSumsAdx
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInline
meta import VerifiedGarbage.Proof.P521.Prime
meta import VerifiedGarbage.Proof.P521.Point
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitIfma
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase

/-!
# ECDSA over P-521 on x86-64 with AVX512_IFMA: signing

The signature's proof (`sign_okV`) takes any program that computes `[k]G` (`GMul`): here the comb of eight lanes
(`comb8_ok`), between saving and restoring the callee-saved registers (`mulBaseWith_ok`). It uses 24 KiB of working
space, of which the rest of the signature uses the start.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P521

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Fe48.X86_64.P521 (Cv)
open VG.Impl.Ecdsa.X86_64 (p521xs p521s p521h)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p

/-! ## The contract -/

/-- `signX86_64S` with 24 KiB of working space: the contract of `vg_ecdsa_p521_sign_k_ifma`. -/
def signX86_64L : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 132⟩
    let d : Region := ⟨s.gpr .rsi, 66⟩
    let digest : Region := ⟨s.gpr .rdx, 66⟩
    let k : Region := ⟨s.gpr .rcx, 66⟩
    let scratch : Region := ⟨s.gpr .r8, 24576⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, digest, k, ⟨s.syms "VG_P521_HCOMB6", 202752⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧ out.Disjoint digest ∧ out.Disjoint k ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 132 ≤ 2 ^ 64 ∧ (s.gpr .r8).toNat + 24576 ≤ 2 ^ 64 ∧ TblHeldS s [out, scratch, ret]
  post := signX86_64S.post
  pub := signX86_64S.pub

/-- The table's facts, from the contract's. -/
theorem tbls_of {s : State} {wr : List Region} {ret : Region} (h : TblHeldS s (wr ++ [ret])) : TblsHeld p521xs s wr := by
  obtain ⟨held, fit, hdw⟩ := h
  rw [TblsHeld, p521xs_combConsts]
  refine ⟨fun c hc => ?_, fun t ht => ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · simp only [p521s_constRegions, List.mem_singleton] at ht; subst ht
    exact ⟨fit, fun r hr => hdw r (List.mem_append_left _ hr)⟩

theorem preXL_of {s : State} (h : signX86_64L.pre s) : Pre p521xs s 24576 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, ht⟩ := h
  exact ⟨by
    rw [h1, p521xs_combConsts, p521s_constRegions, show p521xs.C.len = 66 from rfl]; rfl, h2, h3, h4, h5, h6, h7, h8,
    h9, h12, h13, h2 ▸ tbls_of (wr := [_, _]) ht⟩

/-! ## `[k]G` for a secret scalar: the comb of eight lanes, in 24 KiB -/

/-- What `vg_p521_mul_base_ifma` writes: the comb's, and where it keeps the callee-saved registers. -/
abbrev mbW24 : List (Nat × Nat) := (2152, 72) :: VG.Proof.Fe48.X86_64.P521Comb8.fW8

theorem fixed_mbW24 : FixedOk p521xs mbW24 := by unfold FixedOk; decide

theorem half_ok (hL : Law Spec.P521.curve) : VG.Proof.Weierstrass.Terms.Half Cv (ptN Cv Proof.P521.hcomb6P) :=
  have hT6 := Proof.P521.hcomb6Ok hL
  ⟨hL, hT6.onP, hT6.dbl, Proof.P521.mul_n_of hL, by decide, Proof.P521.n_cop, by decide +kernel⟩

/-- The table is apart from the working space at each length the arguments give. -/
theorem far24 {s₀ : State} (hp : Pre p521xs s₀ 24576) :
    VG.Proof.Fe48.X86_64.P521.HComb.Far24 (s₀.gpr .r8) (s₀.syms "VG_P521_HCOMB6") 202752 := fun i hi => by
  obtain ⟨-, fit⟩ := hp.tbls
  rw [p521xs_combConsts, p521s_constRegions] at fit
  obtain ⟨hf, hd⟩ := fit _ (List.mem_singleton_self _)
  have := hd ⟨s₀.gpr .r8, 24576⟩ (by rw [hp.wr]; simp) _
    (Offset.contains_base (d := i) (n := 1) (k := 202752) (s₀.syms "VG_P521_HCOMB6") (by omega_using [hi]) (by dsimp only at hf; omega_using [hf, hi]))
  simp only [Region.Contains] at this
  unfold ofs
  omega_using [this]

theorem mulBaseIfma_gMul (hI : InvSounds) (hII : InvSoundsI) (hL : Law Spec.P521.curve) :
    GMul p521xs true mulBaseP521Ifma.inlineAll mbW24 24576 := by
  refine ⟨by decide, fixed_mbW24, by decide, fun {hs s₀} hp {s} hS => ?_⟩
  have hs24 : Scr s (s₀.gpr .r8) 24576 := ⟨hS.scr.rdi, by rw [hS.wr, hp.wr]; exact .of_mem (by simp), hp.sc_fit⟩
  obtain ⟨hTM, hout⟩ := tbl_of_held_mem (S := wide) (gtab_mem_consts (c := p521xs) (d := p521h.d) rfl) hp.tbls
    ⟨24576, by decide, by rw [hp.wr]; simp⟩ (fun r hr => by rw [hS.rd, hp.rd]; simp [hr]) (hS.unch.cover (by decide))
  rw [← hS.syms] at hTM hout
  exact mulBaseWith_ok (cmb := (VG.Impl.Fe48.X86_64.P521Comb8.combCode p521xs.MP').inlineAll) (by decide) hI hII hL
    (hs24.mono (by decide)) hS.fixed hTM hout hS.k fun s₁ hs₁ hw hM hT hent hk =>
      VG.Proof.Fe48.X86_64.P521Comb8.comb8_ok ⟨rfl, rfl, rfl⟩ (by kernel_rfl) hs₁
        (hs24.regrow hs₁ hw) (hS.syms ▸ far24 hp) hM hT (half_ok hL)
        (Proof.P521.hcomb6Ok hL).ord (p521xs_ok hI hII).am3 hent hk

theorem sign_checks_ifma : signP521Ifma.InlineOkNB 3 (bMx + bFp) = true := by lit_decide

/-- `InlineOk`, checked once for every theorem that needs it. -/
theorem sign_inlineOk_ifma : signP521Ifma.InlineOkN 3 = true := Code.inlineOkN_of_B sign_checks_ifma

theorem sign_inlineAll_ifma : (signP521Ifma.joinCallsTo "vg_inv_ifma_pass").inlineAll = signP p521xs mulBaseP521Ifma.inlineAll := by kernel_rfl

private theorem sign_parkP_ifma : parkP (signP521Ifma.joinCallsTo "vg_inv_ifma_pass").inlineAll = true := by lit_decide

private theorem sign_tailXP_ifma : tailXP (signP521Ifma.joinCallsTo "vg_inv_ifma_pass").inlineAll = true := by lit_decide

theorem sign_x86_ifma (hL : Law Spec.P521.curve)
    (hI : InvSounds) (hII : InvSoundsI) (s : State)
    (hs : signX86_64L.pre s) :
    ∃ t s', Exec isa signP521Ifma.inlineAll s t s' ∧ abiPreserved s s' ∧ signX86_64L.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := sign_okV (p521xs_ok hI hII).toBaseCfgOk hL (mulBaseIfma_gMul hI hII hL)
    (by have h := sign_parkP_ifma; rw [sign_inlineAll_ifma] at h; exact h)
    (by have h := sign_tailXP_ifma; rw [sign_inlineAll_ifma] at h; exact h) (preXL_of hs)
  replace he := SameRuns.of_joinCallsTo sign_inlineAll_ifma _ _ _ he
  have hsp := Code.clobbers_rsp_of_inlineOkN sign_inlineOk_ifma
  have hmx : signP521Ifma.inlineAll.allInstrs (fun i => !loadsMxcsr i) = true := by
    exact Code.allInstrs_inlineAll (Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkNB sign_checks_ifma))
  have F := (Exec.regions he (Code.noCalls_inlineAll sign_inlineOk_ifma)).2.2
  obtain ⟨-, hwr, -, -, -, -, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, _, he, abiPreserved_of_exec hmx he
    ⟨fun r hr => ?_, ?_⟩, hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll (Code.noRbp_of_bits rfl (Code.allInstrs_of_inlineOkNB sign_checks_ifma)))) he
    · exact Exec.gpr hsp he
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
  · rw [hwr] at F
    exact F.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl)
      · exact hro
      · exact hrs) (by decide)

theorem sign_ct_ifma : ConstantTime isa signX86_64L.pre signX86_64L.pub signP521Ifma := by
  refine VG.Taint.constantTime (A := taintSym ["VG_P521_HCOMB6"])
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]) ?_ (by taint_decide)
  exact fun _ _ _ _ ⟨h0, h1, h2, h3, h4, h5, hsy⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h0, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩

/-- The output is apart from the calls' return addresses. -/
theorem post_patchL (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : signX86_64L.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 3) s) (hp : signX86_64L.post s b) :
    signX86_64L.post s (b.patch (holeN (s.gpr .rsp) 3) hv u) := by
  have hb := Clear.wr_bytes hc (p := s.gpr .rdi) (n := 132) (by rw [hs.2.1]; simp) (by decide)
  simpa only [signX86_64L, signX86_64S, signX86_64, State.patch_gpr, bytesAt_patch hb] using hp

theorem signS_inlineOk_ifma : signP521IfmaS.InlineOkN 3 = true := by lit_decide

/-- `sign_call_x86` with AVX512_IFMA. -/
theorem sign_call_x86_ifma (hL : Law Spec.P521.curve)
    (hI : InvSounds) (hII : InvSoundsI) (s : State) (hs : signX86_64L.pre s) (hc : Clear (holeN (s.gpr .rsp) 3) s) :
    ∃ t s', Exec isa signP521IfmaS s t s' ∧ abiPreserved s s' ∧ signX86_64L.post s s' :=
  ok_of_inlineAll (k := signX86_64L) signS_inlineOk_ifma (by decide)
    (fun s hs => let ⟨t, s', he, h⟩ := sign_x86_ifma hL hI hII s hs; ⟨t, s', (Proof.P521.X86_64.Shared.same signP521Ifma) _ _ _ he, h⟩)
    (fun s b hv u hs hc hp => post_patchL s b hv u hs hc hp) s ⟨hs, hc⟩

/-- Constant time, as `signP521Ifma` is. -/
theorem signS_ct_ifma (hL : Law Spec.P521.curve)
    (hI : InvSounds) (hII : InvSoundsI) : ConstantTime isa (signX86_64L.clearN 3).pre signX86_64L.pub signP521IfmaS :=
  ConstantTime.outlined sign_inlineOk_ifma signS_inlineOk_ifma (Proof.P521.X86_64.Shared.same signP521Ifma) (by decide)
    (fun s hs => let ⟨t, s', he, _⟩ := sign_x86_ifma hL hI hII s hs.1; ⟨t, s', he⟩) (fun _ h => h.2) (fun _ _ _ _ h => h.1)
    fun _ _ _ _ _ _ h₁ h₂ => sign_ct_ifma _ _ _ _ _ _ h₁.1 h₂.1

end VG.Proof.Ecdsa.X86_64.P521
