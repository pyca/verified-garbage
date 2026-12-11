module

public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedIfma
import VerifiedGarbage.Proof.EcKey.X86_64.P521.VerifiedAdx
import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.P521.X86_64.TaintSumsAdx
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.EcKey.X86_64.P521.LitIfma
public import VerifiedGarbage.Impl.EcKey.P521.X86_64.Ifma
public import VerifiedGarbage.Proof.EcKey.X86_64.P521.Verified
import VerifiedGarbage.Proof.Framework.LitShare
public import VerifiedGarbage.Proof.EcKey.X86_64.Main
import VerifiedGarbage.Proof.EcKey.X86_64.P521.Lit
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitIfma
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.P521.X86_64.TaintSumsAdx
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.EcKey.X86_64.P521.LitIfma
meta import VerifiedGarbage.Proof.EcKey.X86_64.P521.Verified
meta import VerifiedGarbage.Impl.EcKey.P521.X86_64.Ifma
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.EcKey.X86_64.Main
meta import VerifiedGarbage.Proof.EcKey.X86_64.P521.Lit
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitIfma
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase

/-!
# P-521 public keys on x86-64 with AVX512_IFMA: `Verified`

As `VerifiedAdx.lean`, with `[d]G` by the comb in vectors.
-/

@[expose] public section

namespace VG.Proof.EcKey.X86_64.P521

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.EcKey.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P521

/-- `publicKeyP521Ifma` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its checks of every instruction evaluate
(`Proof/Weierstrass/X86_64/CodeErase.lean`). -/
def publicKeyP521IfmaErased : Prog isa := Code.erase publicKeyP521Ifma

materialize_shared publicKeyP521IfmaErased

/-- `pkX86_64` with the signed comb's tables, `VG_P521_HCOMB`, in place of the comb's. -/
def pkX86_64H : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 133⟩
    let d : Region := ⟨s.gpr .rsi, 66⟩
    let scratch : Region := ⟨s.gpr .rdx, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, ⟨s.syms "VG_P521_HCOMB", 350208⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧ d.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 133 ≤ 2 ^ 64 ∧ (s.gpr .rdx).toNat + 8192 ≤ 2 ^ 64 ∧ TblHeldH s [out, scratch, ret]
  post := pkX86_64.post
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.syms "VG_P521_HCOMB" = s₂.syms "VG_P521_HCOMB"

/-- A state satisfying the precondition. -/
def satStateH : State := { satState with mem := satMemH, rd := [⟨0x2000, 66⟩, ⟨0x100000, 350208⟩] }

theorem sat_specH16 :
    (Spec.EcKey.P521.inst.publicKeyContract (X86_64.abi.withConsts p521xh.combConsts) 16).pre satStateH := by
  have held : ∀ i < p521hW.length, satStateH.mem.readW (satStateH.syms "VG_P521_HCOMB" +
      BitVec.ofNat 64 (8 * i)) 64 = p521hW.getD i 0 := satMemH_held
  sig_pre [Spec.EcKey.P521.inst, Spec.EcKey.Instance.publicKeyContract,
    Spec.EcKey.Instance.publicKeySig, Spec.P521.curve, Spec.EcKey.scratchWords, X86_64.abi,
    X86_64.argRegs, p521xh_combConsts, Abi.withConsts, p521h_constRegions, Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals first | exact Region.disjoint_of_sep (by decide) | rfl | exact held | decide

theorem sat_specH :
    (Spec.EcKey.P521.inst.publicKeyContract (X86_64.abi.withConsts p521xh.combConsts)).pre satStateH := by
  have held : ∀ i < p521hW.length, satStateH.mem.readW (satStateH.syms "VG_P521_HCOMB" +
      BitVec.ofNat 64 (8 * i)) 64 = p521hW.getD i 0 := satMemH_held
  sig_pre [Spec.EcKey.P521.inst, Spec.EcKey.Instance.publicKeyContract,
    Spec.EcKey.Instance.publicKeySig, Spec.P521.curve, Spec.EcKey.scratchWords, X86_64.abi,
    X86_64.argRegs, p521xh_combConsts, Abi.withConsts, p521h_constRegions, Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals first | exact Region.disjoint_of_sep (by decide) | rfl | exact held | decide

theorem impliesH :
    pkX86_64H.Implies (Spec.EcKey.P521.inst.publicKeyContract (X86_64.abi.withConsts p521xh.combConsts)) where
  pre s h := by
    sig_pre [Spec.EcKey.P521.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.P521.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, p521xh_combConsts, Abi.withConsts, p521h_constRegions, Abi.constsHeld, stackBelow] at h
    obtain ⟨hd, hheld, hfit, hdw, hdr, -, ht, hw, h1, h2, h3, r1, -, r3, f0, -, f2⟩ := h
    refine ⟨?_, hw, h2, h1, h3, r1, r3, f0, f2, hheld, hfit, fun r hr => ?_⟩
    · rw [← List.take_append_drop (s.rd.length - 1) s.rd, ht, hd]; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hdw _ (by rw [hw]; simp)
      · exact hdw _ (by rw [hw]; simp)
      · exact hdr
  post := by
    intro s s' _ h
    sig_post [Spec.EcKey.P521.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.P521.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, p521xh_combConsts, Abi.withConsts, pkX86_64H, pkX86_64, pk]
    simp only [pkX86_64H, pkX86_64, pk, Spec.P521.curve] at h
    revert h
    generalize Spec.EcKey.publicKey _ _ = q
    rcases q with _ | _ | ⟨x, y⟩ <;> exact id
  pub s₁ s₂ _ _ h := by
    sig_pub [Spec.EcKey.P521.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.P521.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, p521xh_combConsts, Abi.withConsts] at h
    obtain ⟨h0, hs, h1, h2, h3⟩ := h
    exact ⟨h0, h1, h2, h3, hs⟩
  sat := ⟨satStateH, sat_specH⟩

/-- The contract with 16 bytes of stack, for the calls' return addresses (`vg_p521_mul_base_ifma` calls the
products). -/
theorem impliesH16 :
    pkX86_64H.Implies (Spec.EcKey.P521.inst.publicKeyContract (X86_64.abi.withConsts p521xh.combConsts) 16) :=
  impliesH.stack16 ⟨satStateH, sat_specH16⟩

theorem pre_of_xh {s : State} (h : pkX86_64H.pre s) : PkPre p521xh s := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, h8, h9, held, fit, hdw⟩ := h
  refine ⟨by rw [h1, p521xh_combConsts, p521h_constRegions, show p521xh.C.len = 66 from rfl]; simp only [
    List.cons_append, List.nil_append], h2, h3, h4, h5, h8, h9, ?_⟩
  rw [TblsHeld, p521xh_combConsts]
  refine ⟨fun c hc => ?_, fun t ht => ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · simp only [p521h_constRegions, List.mem_singleton] at ht; subst ht
    refine ⟨fit, fun r hr => hdw r ?_⟩
    rw [h2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h <;> simp [h]

theorem post_of_xh {s s' : State} (h : PkPost p521xh s s') : pkX86_64H.post s s' := by
  unfold PkPost at h
  dsimp only [pkX86_64H, pkX86_64]
  revert h
  generalize hq : pk s.mem (s.gpr .rsi) = q
  rw [show Spec.EcKey.publicKey p521xh.C (dk p521xh s) = pk s.mem (s.gpr .rsi) from rfl, hq]
  rcases q with _ | _ | ⟨x, y⟩ <;> exact id

/-- The output is apart from the calls' return addresses. -/
theorem pk_patchH (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Spec.EcKey.P521.inst.publicKeyContract (X86_64.abi.withConsts p521xh.combConsts) 16).pre s)
    (hp : pkX86_64H.post s b) : pkX86_64H.post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  obtain ⟨-, hwr, -⟩ := impliesH16.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre_consts (d := 1) hs) (p := s.gpr .rdi) (n := 133)
    (by rw [hwr]; simp) (by decide)
  simpa only [pkX86_64H, pkX86_64, State.patch_gpr, EcKey.bytesAt_patch hb] using hp

/-- `InlineOkN`, calls nested two deep, checked once for every theorem that
needs it. -/
theorem pk_inlineOk_ifma : publicKeyP521Ifma.InlineOkN 2 = true := by lit_decide

theorem pk_inlineAll_ifma : publicKeyP521Ifma.inlineAll = publicKeyP p521xh mulBaseP521Ifma.inlineAll := by kernel_rfl

theorem pk_x86_ifma (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.X86_64.InvSounds) (s : State)
    (hs : pkX86_64H.pre s) :
    ∃ t s', Exec isa publicKeyP521Ifma.inlineAll s t s' ∧ abiPreserved s s' ∧ pkX86_64H.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := publicKey_okP (p521xh_ok hI).toBaseCfgOk hL (mulBaseIfma_gMul hI hL) (pre_of_xh hs)
  rw [← pk_inlineAll_ifma] at he
  have hsp := Code.clobbers_rsp_of_inlineOkN pk_inlineOk_ifma
  have F := (Exec.regions he (Code.noCalls_inlineAll pk_inlineOk_ifma)).2.2
  obtain ⟨-, hwr, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec (by
    refine Code.allInstrs_inlineAll ?_
    rw [← Code.allInstrs_mapBlocks (f := Instr.erase) fun i => by rw [loadsMxcsr_erase]]
    show publicKeyP521IfmaErased.allInstrs _ = true
    lit_decide) he
    ⟨fun r hr => ?_, ?_⟩, post_of_xh hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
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

theorem pk_ct_ifma : ConstantTime isa pkX86_64H.pre pkX86_64H.pub publicKeyP521Ifma := by
  obtain ⟨_, hc⟩ : ∃ h, ((taintSym ["VG_P521_HCOMB"]).check
      (Taint.ofRegs [.rdi, .rsi, .rdx, .rsp]) publicKeyP521Ifma h).isSome = true := by
    taint_decide_sum [invPXSumH]
  refine VG.Taint.constantTime (A := taintSym ["VG_P521_HCOMB"]) (Taint.ofRegs [.rdi, .rsi, .rdx, .rsp]) ?_ hc
  exact fun _ _ _ _ ⟨h0, h1, h2, h3, hsy⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h0, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩

theorem pk_verified_ifma (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.X86_64.InvSounds) :
    Verified X86_64.target publicKeyP521Ifma
      (Spec.EcKey.P521.inst.publicKeyContract (X86_64.abi.withConsts p521xh.combConsts) 16) :=
  Verified.of_inlineAll_ct pk_inlineOk_ifma (by decide) (pk_x86_ifma hL hI) pk_ct_ifma impliesH16
    (fun _ h => Sig.clearN_of_pre_consts (d := 1) h) pk_patchH

theorem publicKeyIfma_codeSp : (publicKeyP521Ifma).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ec_p521_public_key_ifma` as emitted (`Impl.EcKey.X86_64.Fn.publicKeyP521Ifma`), its cleanup included, meets its contract in
constant time and returns without secret residue. -/
theorem publicKeyIfma_scrubbed (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP521Ifma
      (Spec.EcKey.P521.publicKeyApi.contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p521xh.combConsts) 16) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.P521.publicKeyApi)
    { code := publicKeyP521Ifma
      stack := 16
      verified := pk_verified_ifma hL hI
      spSafe := publicKeyIfma_codeSp } .evex (EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P521.inst 16 Impl.Ecdsa.X86_64.p521xh.combConsts)

theorem publicKeyIfma_spSafe : Impl.EcKey.X86_64.Fn.publicKeyP521Ifma.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe publicKeyIfma_codeSp

end VG.Proof.EcKey.X86_64.P521
