module

public import VerifiedGarbage.Proof.P521.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
meta import VerifiedGarbage.Proof.P521.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedIfma
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.SignIfma
import VerifiedGarbage.Proof.Ecdh.X86_64.P521.ContractC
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

As `VerifiedAdx.lean`, with `[d]G` by the comb of eight lanes in vectors, which uses all 24 KiB of the contract's working
space: the proof is written against `pkX86_64L`, and runs as signing's does (`Proof/Ecdsa/X86_64/P521/SignIfma.lean`).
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

/-! ## The contract, with 24 KiB of working space -/

/-- `pkX86_64S` with 24 KiB of working space. -/
def pkX86_64L : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 133⟩
    let d : Region := ⟨s.gpr .rsi, 66⟩
    let scratch : Region := ⟨s.gpr .rdx, 24576⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, ⟨s.syms "VG_P521_HCOMB6", 202752⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧ d.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 133 ≤ 2 ^ 64 ∧ (s.gpr .rdx).toNat + 24576 ≤ 2 ^ 64 ∧ TblHeldS s [out, scratch, ret]
  post := pkX86_64S.post
  pub := pkX86_64S.pub

/-- The contract of `vg_ec_p521_public_key`, with `stack` bytes of stack. -/
abbrev specL (stack : Nat) : Contract X86_64.isa :=
  Spec.EcKey.P521.inst.publicKeyContract (X86_64.abi.withConsts p521s.combConsts) stack Spec.EcKey.P521.wideScratchWords

theorem sat_specL {stack : Nat} (h : stack ≤ 2 ^ 20) : ∃ s, (specL stack).pre s := by
  exact VG.X86_64.sat_constsOf [] (by decide) h (by decide +kernel) (by decide +kernel)
    (VG.X86_64.tablesOk_one p521sW_length (by decide)) (by first | trivial | (rw [Curry.apply_const]; trivial))

theorem impliesL : pkX86_64L.Implies (specL 0) where
  pre s h := by
    sig_pre [specL, Spec.EcKey.P521.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.P521.curve, Spec.EcKey.P521.wideScratchWords, X86_64.abi,
      X86_64.argRegs, p521s_combConsts, Abi.withConsts, p521s_constRegions, Abi.constsHeld, stackBelow] at h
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
    sig_post [specL, Spec.EcKey.P521.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.P521.curve, Spec.EcKey.P521.wideScratchWords, X86_64.abi,
      X86_64.argRegs, p521s_combConsts, Abi.withConsts, pkX86_64L, pkX86_64S, pkX86_64, pk]
    simp only [pkX86_64L, pkX86_64S, pkX86_64, pk, Spec.P521.curve] at h
    revert h
    generalize Spec.EcKey.publicKey _ _ = q
    rcases q with _ | _ | ⟨x, y⟩ <;> exact id
  pub s₁ s₂ _ _ h := by
    sig_pub [specL, Spec.EcKey.P521.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.P521.curve, Spec.EcKey.P521.wideScratchWords, X86_64.abi,
      X86_64.argRegs, p521s_combConsts, Abi.withConsts] at h
    obtain ⟨h0, hs, h1, h2, h3⟩ := h
    exact ⟨h0, h1, h2, h3, hs⟩
  sat := sat_specL (by decide)

/-- The contract with 24 bytes of stack, for the calls' return addresses. -/
theorem implies24L : pkX86_64L.Implies (specL 24) :=
  Proof.Ecdh.X86_64.P521.implies_stackSC impliesL (sat_specL (by decide))

/-- The output is apart from the calls' return addresses. -/
theorem pk_patchL (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : (specL 24).pre s)
    (hp : pkX86_64L.post s b) : pkX86_64L.post s (b.patch (holeN (s.gpr .rsp) 3) hv u) := by
  obtain ⟨-, hwr, -⟩ := implies24L.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre_consts (d := 2) hs) (p := s.gpr .rdi) (n := 133)
    (by rw [hwr]; simp) (by decide)
  simpa only [pkX86_64L, pkX86_64S, pkX86_64, State.patch_gpr, EcKey.bytesAt_patch hb] using hp

/-! ## The proof -/

/-- `InlineOkN`, calls nested three deep, checked once for every theorem that
needs it. -/
theorem pk_inlineOk_ifma : publicKeyP521Ifma.InlineOkN 3 = true := by lit_decide

theorem pk_inlineAll_ifma : (publicKeyP521Ifma.joinCallsTo "vg_inv_ifma_pass").inlineAll = publicKeyP p521xs mulBaseP521Ifma.inlineAll := by kernel_rfl

private theorem pk_parkP_ifma : pkParkP (publicKeyP521Ifma.joinCallsTo "vg_inv_ifma_pass").inlineAll = true := by lit_decide

private theorem pk_tailXP_ifma : pkTailXP (publicKeyP521Ifma.joinCallsTo "vg_inv_ifma_pass").inlineAll = true := by lit_decide

theorem pre_ofXL {s : State} (h : pkX86_64L.pre s) :
    PkPre p521xs (split ⟨s.gpr .rdi, 133⟩ (s.gpr .rdx) s) [24576] := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, h8, h9, ht⟩ := h
  have hsub : Region.Sub ⟨s.gpr .rdx, 8192⟩ ⟨s.gpr .rdx, 24576⟩ := Region.sub_prefix (by decide)
  exact ⟨by
    show s.rd = _
    rw [h1, p521xs_combConsts, p521s_constRegions, show p521xs.C.len = 66 from rfl]; simp only [
    List.cons_append, List.nil_append, State.withRegions_gpr]; rfl, rfl, h3.sub_right hsub, h4, h5.sub_right hsub,
    h8, h9, tbls_of (s := s) (wr := [_, _]) ht sub_split⟩

theorem post_ofXL {s s' : State} (h : PkPost p521xs s s') : pkX86_64L.post s s' := by
  unfold PkPost at h
  dsimp only [pkX86_64L, pkX86_64S, pkX86_64]
  revert h
  generalize hq : pk s.mem (s.gpr .rsi) = q
  rw [show Spec.EcKey.publicKey p521xs.C (dk p521xs s) = pk s.mem (s.gpr .rsi) from rfl, hq]
  rcases q with _ | _ | ⟨x, y⟩ <;> exact id

theorem pk_x86_ifma (hL : Weierstrass.Law Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) (s : State) (hs : pkX86_64L.pre s) :
    ∃ t s', Exec isa publicKeyP521Ifma.inlineAll s t s' ∧ abiPreserved s s' ∧ pkX86_64L.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := publicKey_okV (p521xs_ok hI hII).toBaseCfgOk hL (mulBaseIfma_gMul hI hII hL)
    (by have h := pk_parkP_ifma; rw [pk_inlineAll_ifma] at h; exact h)
    (by have h := pk_tailXP_ifma; rw [pk_inlineAll_ifma] at h; exact h) (pre_ofXL hs)
  replace he := Exec.of_split hs.2.1 (SameRuns.of_joinCallsTo pk_inlineAll_ifma _ _ _ he)
  have hsp := Code.clobbers_rsp_of_inlineOkN pk_inlineOk_ifma
  have F := (Exec.regions he (Code.noCalls_inlineAll pk_inlineOk_ifma)).2.2
  obtain ⟨-, hwr, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, _, he, abiPreserved_of_exec (by
    refine Code.allInstrs_inlineAll ?_
    rw [← Code.allInstrs_mapBlocks (f := Instr.erase) fun i => by rw [loadsMxcsr_erase]]
    show publicKeyP521IfmaErased.allInstrs _ = true
    lit_decide) he
    ⟨fun r hr => ?_, ?_⟩, post_ofXL (s := s) hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll (by
        rw [← Code.allInstrs_mapBlocks (f := Instr.erase) fun i => by rw [Taint.clobbers_erase]]
        show publicKeyP521IfmaErased.allInstrs _ = true
        lit_decide))) he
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

theorem pk_ct_ifma : ConstantTime isa pkX86_64L.pre pkX86_64L.pub publicKeyP521Ifma := by
  refine VG.Taint.constantTime (A := taintSym ["VG_P521_HCOMB6"]) (Taint.ofRegs [.rdi, .rsi, .rdx, .rsp]) ?_
    (by taint_decide)
  exact fun _ _ _ _ ⟨h0, h1, h2, h3, hsy⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h0, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩

theorem pkS_inlineOk_ifma : publicKeyP521IfmaS.InlineOkN 3 = true := by lit_decide

theorem pk_dead_ifma : Proof.P521.X86_64.Shared.Dead publicKeyP521Ifma := by lit_decide

theorem pk_verified_ifma (hL : Weierstrass.Law Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) :
    Verified X86_64.target publicKeyP521IfmaS
      (specL 24) :=
  Verified.outlined pk_inlineOk_ifma pkS_inlineOk_ifma (Proof.P521.X86_64.Shared.same pk_dead_ifma)
    (by decide) (pk_x86_ifma hL hI hII) pk_ct_ifma implies24L
    (fun _ h => Sig.clearN_of_pre_consts (d := 2) h) pk_patchL
    fun _ _ _ _ h => Sig.rsp_of_pub (pub_consts.mp h).1

theorem publicKeyIfma_codeSp : publicKeyP521IfmaS.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ec_p521_public_key_ifma` as emitted (`Impl.EcKey.X86_64.Fn.publicKeyP521Ifma`), its cleanup included, meets its contract in
constant time and returns without secret residue. -/
theorem publicKeyIfma_scrubbed.body (hL : Weierstrass.Law Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP521Ifma.body ((Spec.EcKey.P521.publicKeyApi Spec.EcKey.P521.wideScratchWords).contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p521s.combConsts) 24) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.P521.publicKeyApi Spec.EcKey.P521.wideScratchWords)
    { code := publicKeyP521IfmaS
      stack := 24
      verified := pk_verified_ifma hL hI hII
      spSafe := publicKeyIfma_codeSp } .evex (EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P521.inst 24 Impl.Ecdsa.X86_64.p521s.combConsts
        Spec.EcKey.P521.wideScratchWords)

/-- `publicKeyIfma_scrubbed.body` in a frame record of Go's shape. -/
theorem publicKeyIfma_scrubbed (hL : Weierstrass.Law Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP521Ifma
      ((Spec.EcKey.P521.publicKeyApi Spec.EcKey.P521.wideScratchWords).contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p521s.combConsts) (24 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := publicKeyP521IfmaS) (n := 24) (publicKeyIfma_scrubbed.body hL hI hII)
    ((EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P521.inst 24 Impl.Ecdsa.X86_64.p521s.combConsts
        Spec.EcKey.P521.wideScratchWords)) (publicKeyIfma_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem publicKeyIfma_spSafe : Impl.EcKey.X86_64.Fn.publicKeyP521Ifma.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.EcKey.X86_64.Fn.publicKeyP521Ifma
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.EcKey.X86_64.Fn.publicKeyP521Ifma.body
  exact X86_64.Scrub.scrubKs_spSafe publicKeyIfma_codeSp

end VG.Proof.EcKey.X86_64.P521
