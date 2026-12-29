module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Framework.X86_64.Parts
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Spec.Ecdh.BrainpoolP320r1
meta import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Spec.Ecdh.BrainpoolP320r1
public import VerifiedGarbage.Proof.Ecdh.X86_64.Main
import VerifiedGarbage.Proof.Ecdh.X86_64.WindowA
import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP320r1.Verified
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Ecdh.X86_64.BrainpoolP320r1.Lit
public import VerifiedGarbage.Impl.Ecdh.BrainpoolP320r1.X86_64
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP320r1.Lit
meta import VerifiedGarbage.Proof.Ecdh.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdh.X86_64.WindowA
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP320r1.Verified
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdh.X86_64.BrainpoolP320r1.Lit
meta import VerifiedGarbage.Impl.Ecdh.BrainpoolP320r1.X86_64
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP320r1.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Spec.EcKey.BrainpoolP320r1
public import VerifiedGarbage.Spec.Ecdh.Generic
import VerifiedGarbage.Proof.Framework.GetElem
meta import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Spec.EcKey.BrainpoolP320r1
meta import VerifiedGarbage.Spec.Ecdh.Generic
meta import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.BrainpoolP320r1.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified

/-! ### `Ecdh.X86_64.BrainpoolP320r1.Contract`, which only this module used -/

section

/-!
# ECDH over brainpoolP320r1 on x86-64: the contract the proof is written against

The facts of `Spec.Ecdh.BrainpoolP320r1.exchangeApi`'s contract for x86-64, by name:
`vg_ecdh_brainpoolp320r1(out = rdi, d = rsi, peer = rdx, scratch = rcx)`, the result
in `eax`.
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64.BrainpoolP320r1

open VG VG.X86_64 Spec.Weierstrass Spec.EcKey

/-- The shared secret of the private key at `d` and the public key at
`peer`, as the specification computes it. -/
abbrev ex (m : Mem) (d peer : Addr) : Option (List Byte) :=
  Spec.Ecdh.exchange Spec.BrainpoolP320r1.curve (ofBytes (bytesAt m d 40)) (bytesAt m peer 81)

def ecdhX86_64 : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 40⟩
    let d : Region := ⟨s.gpr .rsi, 40⟩
    let peer : Region := ⟨s.gpr .rdx, 81⟩
    let scratch : Region := ⟨s.gpr .rcx, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, peer] ∧ s.wr = [out, scratch] ∧ out.Disjoint scratch ∧ out.Disjoint d ∧
      out.Disjoint peer ∧ d.Disjoint scratch ∧ peer.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 40 ≤ 2 ^ 64 ∧ (s.gpr .rcx).toNat + 8192 ≤ 2 ^ 64
  post s s' :=
    match ex s.mem (s.gpr .rsi) (s.gpr .rdx) with
    | some z => (s'.gpr .rax).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .rdi) 40 = z
    | none => (s'.gpr .rax).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .rdi) 40 = List.replicate 40 0
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx

/-- A state satisfying the precondition. -/
def satState : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 0x8000
    | .rsp => 0x20000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x2000, 40⟩, ⟨0x3000, 81⟩]
  wr := [⟨0x1000, 40⟩, ⟨0x8000, 8192⟩]

theorem implies :
    ecdhX86_64.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP320r1.inst X86_64.abi) := by
  exact
    { pre := by
        sig_implies_pre [Spec.EcKey.BrainpoolP320r1.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.BrainpoolP320r1.curve, Spec.EcKey.scratchWords, X86_64.abi,
          X86_64.argRegs, ecdhX86_64, ex]
      post := by
        intro s s' _ h
        sig_post [Spec.EcKey.BrainpoolP320r1.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.BrainpoolP320r1.curve, Spec.EcKey.scratchWords, X86_64.abi,
          X86_64.argRegs, ecdhX86_64, ex]
        simp only [ecdhX86_64, ex, Spec.BrainpoolP320r1.curve] at h
        revert h
        generalize Spec.Ecdh.exchange _ _ _ = q
        rcases q with _ | z <;> exact id
      pub := by
        sig_implies_pub [Spec.EcKey.BrainpoolP320r1.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.BrainpoolP320r1.curve, Spec.EcKey.scratchWords, X86_64.abi,
          X86_64.argRegs, ecdhX86_64, ex]
      sat := by
        sig_implies_sat [Spec.EcKey.BrainpoolP320r1.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.BrainpoolP320r1.curve, Spec.EcKey.scratchWords, X86_64.abi,
          X86_64.argRegs, satState] [satState] using satState }

end VG.Proof.Ecdh.X86_64.BrainpoolP320r1

end

end

/-!
# ECDH over brainpoolP320r1 on x86-64: `Verified`

brainpoolp320r1 is a curve the proof supports (`brainpoolp320r1_ok`, and `Law` for its group law,
which the registration file supplies: `Proof.BrainpoolP320r1.law`), so `exchange_ok`
gives the contract's postcondition; the callee-saved registers are restored,
`rsp` is never written, and every store is to `out` or `scratch`, which the
return address is apart from (`abiPreserved`). Constant time by taint
tracking: the only branches are on loop counters, and every address is an
argument plus a constant or a counter, so not even the peer's key (which the
contract would let leak) affects timing.
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64.BrainpoolP320r1

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdh.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.BrainpoolP320r1

theorem pre_of {s : State} (h : ecdhX86_64.pre s) : EPre brainpoolp320r1 s := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, -, -, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h6, h7, h10, h11⟩

theorem post_of {s s' : State} (h : EPost brainpoolp320r1 s s') : ecdhX86_64.post s s' := by
  unfold EPost at h
  dsimp only [ecdhX86_64]
  revert h
  generalize hq : ex s.mem (s.gpr .rsi) (s.gpr .rdx) = q
  rw [show Spec.Ecdh.exchange brainpoolp320r1.C (dk brainpoolp320r1 s)
      (Spec.Ecdsa.bytesAt s.mem (s.gpr .rdx) (1 + 2 * brainpoolp320r1.C.len)) = ex s.mem (s.gpr .rsi) (s.gpr .rdx) from rfl, hq]
  rcases q with _ | z <;> exact id

theorem ecdh_checks : exchangeBrainpoolP320r1.InlineOkNB 3 (bMx + bFp) = true := by lit_decide

/-- `InlineOkN`, calls nested three deep (`vg_brainpoolp320r1_window` calls `vg_brainpoolp320r1_add_complete`,
which calls `vg_brainpoolp320r1_mul_p`). -/
theorem ecdh_inlineOk : exchangeBrainpoolP320r1.InlineOkN 3 = true := Code.inlineOkN_of_B ecdh_checks

/-- Inlined at every depth, the code the proofs run. -/
private theorem ecdh_inlineAll : (Impl.Ecdh.X86_64.Cfg.exchangeA brainpoolp320r1F).joinCalls.inlineAll =
    (Impl.Ecdh.X86_64.Cfg.exchangeA brainpoolp320r1).inline := by kernel_rfl

/-- The code after the setup keeps `xmm10`, where it keeps `out` (`exchangeTailX`). -/
private theorem ecdh_tailX : exchangeTailX exchangeBrainpoolP320r1.joinCalls.inlineAll = true := by lit_decide

theorem ecdh_x86 (hL : Weierstrass.Law Spec.BrainpoolP320r1.curve) (hI : Weierstrass.X86_64.InvSounds) (s : State) (hs : ecdhX86_64.pre s) :
    ∃ t s', Exec isa exchangeBrainpoolP320r1.inlineAll s t s' ∧ abiPreserved s s' ∧ ecdhX86_64.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := exchangeA_ok (brainpoolp320r1_ok hI) hL (by decide) (by decide) rfl (pre_of hs)
    (ecdh_inlineAll ▸ ecdh_tailX)
  change Exec isa (Impl.Ecdh.X86_64.Cfg.exchangeA brainpoolp320r1).inline s t s' at he
  replace he := SameRuns.of_joinCalls ecdh_inlineAll _ _ _ he
  have hsp := Code.clobbers_rsp_of_inlineOkN ecdh_inlineOk
  have F := (Exec.regions he (Code.noCalls_inlineAll ecdh_inlineOk)).2.2
  obtain ⟨-, hwr, -, -, -, -, -, hro, hrs, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec (Code.allInstrs_inlineAll (Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkNB ecdh_checks))) he
    ⟨fun r hr => ?_, ?_⟩, post_of hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll (Code.noRbp_of_bits rfl (Code.allInstrs_of_inlineOkNB ecdh_checks)))) he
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

/-- `exchangeBrainpoolP320r1` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`). -/
def exchangeBrainpoolP320r1Erased : Prog isa := Code.erase exchangeBrainpoolP320r1

materialize_shared exchangeBrainpoolP320r1Erased

theorem ecdh_ct : ConstantTime isa ecdhX86_64.pre ecdhX86_64.pub exchangeBrainpoolP320r1 := by
  refine VG.Taint.constantTime_mapBlocks (c' := exchangeBrainpoolP320r1Erased) taintS_eraseInv
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .rsp]) rfl ?_ rfl (by taint_decide)
  intro s₁ s₂ _ _ ⟨h0, h1, h2, h3, h4⟩
  refine Taint.agree_ofRegs fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h0

/-- The contract with 24 bytes of stack, for the calls' return addresses. -/
theorem implies24 : ecdhX86_64.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP320r1.inst X86_64.abi 24) :=
  implies.stackS_abi (by
    sig_implies_sat [Spec.EcKey.BrainpoolP320r1.inst, Spec.Ecdh.Instance.exchangeContract,
      Spec.Ecdh.Instance.exchangeSig, Spec.BrainpoolP320r1.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, satState] [satState] using satState)

/-- The output is apart from the calls' return addresses. -/
theorem ecdh_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP320r1.inst X86_64.abi 24).pre s)
    (hp : ecdhX86_64.post s b) : ecdhX86_64.post s (b.patch (holeN (s.gpr .rsp) 3) hv u) := by
  obtain ⟨-, hwr, -⟩ := implies24.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre (d := 2) hs) (p := s.gpr .rdi) (n := 40)
    (by rw [hwr]; simp) (by decide)
  simpa only [ecdhX86_64, State.patch_gpr, EcKey.bytesAt_patch hb] using hp

theorem ecdhS_checks : exchangeBrainpoolP320r1S.InlineOkNB 3 bSp = true := by lit_decide

theorem ecdhS_inlineOk : exchangeBrainpoolP320r1S.InlineOkN 3 = true := Code.inlineOkN_of_B ecdhS_checks

theorem ecdh_verified (hL : Weierstrass.Law Spec.BrainpoolP320r1.curve) (hI : Weierstrass.X86_64.InvSounds) :
    Verified X86_64.target exchangeBrainpoolP320r1S (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP320r1.inst X86_64.abi 24) :=
  Verified.outlined ecdh_inlineOk ecdhS_inlineOk (Proof.BrainpoolP320r1.X86_64.Shared.same exchangeBrainpoolP320r1) (by decide)
    (ecdh_x86 hL hI) ecdh_ct implies24
    (fun _ h => Sig.clearN_of_pre (d := 2) h) ecdh_patch
    fun _ _ _ _ h => Sig.rsp_of_pub h

/-! ## Without secret residue -/

theorem exchange_codeSp : exchangeBrainpoolP320r1S.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.spSafe_of_bits rfl (Code.allInstrs_of_inlineOkNB ecdhS_checks)

/-- `vg_ecdh_brainpoolp320r1` as emitted (`Impl.Ecdh.X86_64.Fn.exchangeBrainpoolP320r1`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem exchange_scrubbed.body (hL : Weierstrass.Law Spec.BrainpoolP320r1.curve) (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeBrainpoolP320r1.body (Spec.Ecdh.BrainpoolP320r1.exchangeApi.contract X86_64.abi 24) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.BrainpoolP320r1.exchangeApi)
    { code := exchangeBrainpoolP320r1S
      stack := 24
      verified := ecdh_verified hL hI
      spSafe := exchange_codeSp } .sse (VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _)

/-- `exchange_scrubbed.body` in a frame with a record. -/
theorem exchange_scrubbed (hL : Weierstrass.Law Spec.BrainpoolP320r1.curve) (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeBrainpoolP320r1 (Spec.Ecdh.BrainpoolP320r1.exchangeApi.contract X86_64.abi (24 + 16)) 32 :=
  X86_64.Scrub.framed_scrubKs (c := exchangeBrainpoolP320r1S) (n := 24) (exchange_scrubbed.body hL hI)
    ((VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _)) (exchange_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem exchange_spSafe :
    Impl.Ecdh.X86_64.Fn.exchangeBrainpoolP320r1.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdh.X86_64.Fn.exchangeBrainpoolP320r1
  refine VG.X86_64.Scrub.framed_spSafe ?_
  unfold Impl.Ecdh.X86_64.Fn.exchangeBrainpoolP320r1.body
  exact X86_64.Scrub.scrubKs_spSafe exchange_codeSp

end VG.Proof.Ecdh.X86_64.BrainpoolP320r1
