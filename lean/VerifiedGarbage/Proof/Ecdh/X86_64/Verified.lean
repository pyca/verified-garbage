module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.Ecdh.X86_64.Check
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Spec.Ecdh.P256
meta import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Spec.Ecdh.P256
public import VerifiedGarbage.Proof.Ecdh.X86_64.Main
import VerifiedGarbage.Proof.Ecdsa.X86_64.Verified
public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJac
import VerifiedGarbage.Proof.P256.X86_64.WinJac
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Ecdh.X86_64.Lit
public import VerifiedGarbage.Impl.Ecdh.P256.X86_64
public import VerifiedGarbage.Impl.P256.X86_64.Shared
import VerifiedGarbage.Proof.P256.X86_64.Shared
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Ecdh.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Verified
meta import VerifiedGarbage.Proof.Ecdh.X86_64.WinJac
meta import VerifiedGarbage.Proof.P256.X86_64.WinJac
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdh.X86_64.Lit
meta import VerifiedGarbage.Impl.Ecdh.P256.X86_64
meta import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd
import VerifiedGarbage.Proof.Weierstrass.X86_64.MxcsrInline
public import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Spec.EcKey.P256
public import VerifiedGarbage.Spec.Ecdh.Generic
import VerifiedGarbage.Proof.Framework.GetElem
meta import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Spec.EcKey.P256
meta import VerifiedGarbage.Spec.Ecdh.Generic
meta import VerifiedGarbage.Proof.Framework.GetElem

/-! ### `Ecdh.X86_64.Contract`, which this module and modules that import it used -/

section

/-!
# ECDH over P-256 on x86-64: the contract the proof is written against

The facts of `Spec.Ecdh.P256.exchangeApi`'s contract for x86-64, by name:
`vg_ecdh_p256(out = rdi, d = rsi, peer = rdx, scratch = rcx)`, the result
in `eax`.
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64

open VG VG.X86_64 Spec.Weierstrass Spec.EcKey

/-- The shared secret of the private key at `d` and the public key at
`peer`, as the specification computes it. -/
abbrev ex (m : Mem) (d peer : Addr) : Option (List Byte) :=
  Spec.Ecdh.exchange Spec.P256.curve (ofBytes (bytesAt m d 32)) (bytesAt m peer 65)

def ecdhX86_64 : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 32⟩
    let d : Region := ⟨s.gpr .rsi, 32⟩
    let peer : Region := ⟨s.gpr .rdx, 65⟩
    let scratch : Region := ⟨s.gpr .rcx, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, peer] ∧ s.wr = [out, scratch] ∧ out.Disjoint scratch ∧ out.Disjoint d ∧
      out.Disjoint peer ∧ d.Disjoint scratch ∧ peer.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 32 ≤ 2 ^ 64 ∧ (s.gpr .rcx).toNat + 8192 ≤ 2 ^ 64
  post s s' :=
    match ex s.mem (s.gpr .rsi) (s.gpr .rdx) with
    | some z => (s'.gpr .rax).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .rdi) 32 = z
    | none => (s'.gpr .rax).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .rdi) 32 = List.replicate 32 0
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
  rd := [⟨0x2000, 32⟩, ⟨0x3000, 65⟩]
  wr := [⟨0x1000, 32⟩, ⟨0x8000, 8192⟩]

theorem implies :
    ecdhX86_64.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P256.inst X86_64.abi) := by
  exact
    { pre := by
        sig_implies_pre [Spec.EcKey.P256.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P256.curve, Spec.EcKey.scratchWords, X86_64.abi,
          X86_64.argRegs, ecdhX86_64, ex]
      post := by
        intro s s' _ h
        sig_post [Spec.EcKey.P256.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P256.curve, Spec.EcKey.scratchWords, X86_64.abi,
          X86_64.argRegs, ecdhX86_64, ex]
        simp only [ecdhX86_64, ex, Spec.P256.curve] at h
        revert h
        generalize Spec.Ecdh.exchange _ _ _ = q
        rcases q with _ | z <;> exact id
      pub := by
        sig_implies_pub [Spec.EcKey.P256.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P256.curve, Spec.EcKey.scratchWords, X86_64.abi,
          X86_64.argRegs, ecdhX86_64, ex]
      sat := by
        sig_implies_sat [Spec.EcKey.P256.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P256.curve, Spec.EcKey.scratchWords, X86_64.abi,
          X86_64.argRegs, satState] [satState] using satState }

end VG.Proof.Ecdh.X86_64

end

end

/-!
# ECDH over P-256 on x86-64: `Verified`

P-256 is a curve the proof supports (`p256_ok`, and `Law` for its group law
and `InvSounds` for its inversions, which the registration file supplies:
`Proof.P256.law` and the variant's `inv`), so `exchangeWith_ok`, given the
`MulOk` of its scalar multiplication (`ecdh_x86_of`), gives the contract's
postcondition: `exchangeP256` multiplies by the odd Jacobian window method
(`mulQJO_ok`), which needs P-256's prime order, with the doubling by halving
(`mulQJP256_ok`); the callee-saved registers are restored,
`rsp` is never written, and every store is to `out` or `scratch`, which the
return address is apart from (`abiPreserved`). Constant time by taint
tracking: the only branches are on loop counters, and every address is an
argument plus a constant or a counter, so not even the peer's key (which the
contract would let leak) affects timing.
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdh.X86_64
open VG.Proof.Ecdsa.X86_64

theorem pre_of {s : State} (h : ecdhX86_64.pre s) : EPre p256 s := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, -, -, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h6, h7, h10, h11⟩

theorem post_of {s s' : State} (h : EPost p256 s s') : ecdhX86_64.post s s' := by
  unfold EPost at h
  dsimp only [ecdhX86_64]
  revert h
  generalize hq : ex s.mem (s.gpr .rsi) (s.gpr .rdx) = q
  rw [show Spec.Ecdh.exchange p256.C (dk p256 s)
      (Spec.Ecdsa.bytesAt s.mem (s.gpr .rdx) (1 + 2 * p256.C.len)) = ex s.mem (s.gpr .rsi) (s.gpr .rdx) from rfl, hq]
  rcases q with _ | z <;> exact id

/-- The exchange `code` of a curve `c` (P-256, with either multiplication)
that the proof supports, with a scalar multiplication `mq` that computes
`[d]P` (`MulOk`, writing only `W`: `MulW`), whose precondition the
contract's gives (`hpre`), never writing `rsp` or `rbp`, restoring MXCSR around every load of it
(`ctlOk`), its calls inlined (which its literal decides), given the exchange's correctness (`hwp`). -/
theorem ecdh_x86_of_wp {c : Cfg} {mq code : Prog isa}
    (hpre : ∀ s, ecdhX86_64.pre s → EPre c s) (hpost : ∀ s s', EPost c s s' → ecdhX86_64.post s s')
    (hcode : Impl.Ecdh.X86_64.Cfg.exchangeWith c mq = code)
    (hsp : code.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp) = true)
    (hnc : code.InlineOk = true) (hctl : ctlOk code = true)
    (hwp : ∀ {s₀ : State}, EPre c s₀ → WP isa (Impl.Ecdh.X86_64.Cfg.exchangeWith c mq).inline s₀ fun s' =>
      (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s₀.gpr r) ∧ EPost c s₀ s') (s : State)
    (hs : ecdhX86_64.pre s) :
    ∃ t s', Exec isa code.inline s t s' ∧ abiPreserved s s' ∧ ecdhX86_64.post s s' := by
  subst hcode
  obtain ⟨t, s', he, hsv, hpost'⟩ := hwp (hpre s hs)
  rw [← Code.allInstrs_inline, Code.allInstrs_eq, List.all_eq_true] at hsp
  have hfp : ∀ i ∈ instrs (Impl.Ecdh.X86_64.Cfg.exchangeWith c mq).inline, Taint.clobbers i .rbp = false :=
    fun i hi => by simpa using (by simpa using hsp i hi : _ ∧ _).2
  replace hsp : ∀ i ∈ instrs (Impl.Ecdh.X86_64.Cfg.exchangeWith c mq).inline, Taint.clobbers i .rsp = false :=
    fun i hi => by simpa using (by simpa using hsp i hi : _ ∧ _).1
  have F := (Exec.regions he (Code.noCalls_inline hnc)).2.2
  obtain ⟨-, hwr, -, -, -, -, -, hro, hrs, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_ctl (ctlOk_inline hctl) he ⟨fun r hr => ?_, ?_⟩,
    hpost _ _ hpost'⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr hfp he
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

/-- The exchange `code` of a curve `c` (P-256, with either multiplication)
that the proof supports, with a scalar multiplication `mq` that computes
`[d]P` (`MulOk`, writing only `W`: `MulW`), whose precondition the
contract's gives (`hpre`), never writing `rsp` or `rbp`, restoring MXCSR around every load of it
(`ctlOk`), its calls inlined (which its literal decides). -/
theorem ecdh_x86_of_ctl {c : Cfg} {mq code : Prog isa} {W : List (Nat × Nat)} (hc : CfgOk c)
    (hL : Weierstrass.Law c.C) (hmq : MulOk c mq W) (hW : MulW c W)
    (hpre : ∀ s, ecdhX86_64.pre s → EPre c s) (hpost : ∀ s s', EPost c s s' → ecdhX86_64.post s s')
    (hcode : Impl.Ecdh.X86_64.Cfg.exchangeWith c mq = code)
    (hsp : code.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp) = true)
    (hnc : code.InlineOk = true) (hctl : ctlOk code = true) (hx : exchangeTailX code.inline = true) (s : State)
    (hs : ecdhX86_64.pre s) (hci : CheckInl c false := by first | rfl | decide | (cases ‹Bool› <;> decide)) :
    ∃ t s', Exec isa code.inline s t s' ∧ abiPreserved s s' ∧ ecdhX86_64.post s s' :=
  ecdh_x86_of_wp hpre hpost hcode hsp hnc hctl
    (fun hp => exchangeWith_ok hc hL hmq hW hp false (hcode ▸ hx) hci) s hs

/-- `ecdh_x86_of_ctl` for a multiplication that copies `out` from `xmm10` to `rsi` and back
(`exchangeParkM`). -/
theorem ecdh_x86_of_ctlV {c : Cfg} {mq code : Prog isa} {W : List (Nat × Nat)} (hc : CfgOk c)
    (hL : Weierstrass.Law c.C) (hmq : MulOk c mq W) (hW : MulW c W)
    (hpre : ∀ s, ecdhX86_64.pre s → EPre c s) (hpost : ∀ s s', EPost c s s' → ecdhX86_64.post s s')
    (hcode : Impl.Ecdh.X86_64.Cfg.exchangeWith c mq = code)
    (hsp : code.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp) = true)
    (hnc : code.InlineOk = true) (hctl : ctlOk code = true) (hk : exchangeParkM code.inline = true)
    (hx : exchangeTailK code.inline = true) (s : State)
    (hs : ecdhX86_64.pre s) (hci : CheckInl c false := by first | rfl | decide | (cases ‹Bool› <;> decide)) :
    ∃ t s', Exec isa code.inline s t s' ∧ abiPreserved s s' ∧ ecdhX86_64.post s s' :=
  ecdh_x86_of_wp hpre hpost hcode hsp hnc hctl
    (fun hp => exchangeWithV_ok hc hL hmq hW hp false (hcode ▸ hk) (hcode ▸ hx) hci) s hs

/-- `ecdh_x86_of_ctl` for code that never loads MXCSR. -/
theorem ecdh_x86_of {c : Cfg} {mq code : Prog isa} {W : List (Nat × Nat)} (hc : CfgOk c)
    (hL : Weierstrass.Law c.C) (hmq : MulOk c mq W) (hW : MulW c W)
    (hpre : ∀ s, ecdhX86_64.pre s → EPre c s) (hpost : ∀ s s', EPost c s s' → ecdhX86_64.post s s')
    (hcode : Impl.Ecdh.X86_64.Cfg.exchangeWith c mq = code)
    (hsp : code.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp) = true)
    (hnc : code.InlineOk = true) (hmx : code.allInstrs (fun i => !loadsMxcsr i) = true)
    (hx : exchangeTailX code.inline = true) (s : State)
    (hs : ecdhX86_64.pre s) (hci : CheckInl c false := by first | rfl | decide | (cases ‹Bool› <;> decide)) :
    ∃ t s', Exec isa code.inline s t s' ∧ abiPreserved s s' ∧ ecdhX86_64.post s s' :=
  ecdh_x86_of_ctl hc hL hmq hW hpre hpost hcode hsp hnc (ctlOk_of_noLoad hmx) hx s hs hci

/-- What `ecdh_x86_of` asks of every instruction, from one walk of the code. -/
theorem noSpFp_of_B {m : Nat} {code : Prog isa} (hs : m.testBit 2 = true) (hf : m.testBit 4 = true)
    (h : code.InlineOkB m = true) :
    code.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp) = true :=
  Code.allInstrs_mono (fun i hi => by rw [noRsp_of_hasBits hs hi, noFp_of_hasBits hf hi]; rfl)
    (Code.allInstrs_of_inlineOkB h)

/-- The Jacobian window method with the doubling by halving computes `[d]P`
on P-256, which has prime order. -/
theorem mulQJP256_ok (hI : Weierstrass.X86_64.InvSounds) (hL : Weierstrass.Law Spec.P256.curve)
    (hO : Weierstrass.PrimeOrder Spec.P256.curve) (hK : Weierstrass.KilledByN Spec.P256.curve) :
    MulOk p256 (Impl.Ecdh.X86_64.Cfg.mulQJO p256 (Impl.P256.X86_64.doubleHalfCall p256.MP' p256.rcbSlots))
      (mulQJW p256) :=
  mulQJO_ok (p256_ok hI) (Or.inl rfl) hL hO hK (Proof.P256.X86_64.doubleHalfCall_dblOk rfl
    (Weierstrass.unitMod_pow_two (p256_ok hI).p_odd _) hL (p256_ok hI).am3 (fun _ => by kernel_rfl)) (by decide) (by decide) (by decide)
    (by decide)

theorem exchangeP256_checks : exchangeP256.InlineOkB (bMx + bNs + bFp) = true := by lit_decide

theorem ecdh_x86 (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P256.curve) (hK : Weierstrass.KilledByN Spec.P256.curve) (s : State) (hs : ecdhX86_64.pre s) :
    ∃ t s', Exec isa exchangeP256.inline s t s' ∧ abiPreserved s s' ∧ ecdhX86_64.post s s' :=
  ecdh_x86_of (p256_ok hI) hL (mulQJP256_ok hI hL hO hK) (mulQJ_w (p256_ok hI))
    (fun _ => pre_of) (fun _ _ => post_of) rfl (noSpFp_of_B rfl rfl exchangeP256_checks)
    (Code.inlineOk_of_B exchangeP256_checks) (Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkB exchangeP256_checks))
    (by lit_decide) s hs

/-- `exchangeP256` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`). -/
def exchangeP256Erased : Prog isa := Code.erase exchangeP256

materialize_shared exchangeP256Erased

theorem ecdh_ct : ConstantTime isa ecdhX86_64.pre ecdhX86_64.pub exchangeP256 := by
  refine VG.Taint.constantTime_mapBlocks (c' := exchangeP256Erased) taintS_eraseInv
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

/-- The contract with 16 bytes of stack, for the calls' return addresses. -/
theorem implies16 :
    ecdhX86_64.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P256.inst X86_64.abi 16) :=
  implies.stack16_abi (by
    sig_implies_sat [Spec.EcKey.P256.inst, Spec.Ecdh.Instance.exchangeContract,
      Spec.Ecdh.Instance.exchangeSig, Spec.P256.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, satState] [satState] using satState)

/-- The output is apart from the calls' return addresses. -/
theorem ecdh_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P256.inst X86_64.abi 16).pre s)
    (hp : ecdhX86_64.post s b) : ecdhX86_64.post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  obtain ⟨-, hwr, -⟩ := implies16.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre (d := 1) hs) (p := s.gpr .rdi) (n := 32)
    (by rw [hwr]; simp) (by decide)
  simpa only [ecdhX86_64, State.patch_gpr, EcKey.bytesAt_patch hb] using hp

/-- `code`, its repeated code shared, is verified if `code` runs as the contract says, in constant time, and makes
no nested calls. -/
theorem ecdhS_verified {code : Prog isa} (hi : code.InlineOk = true) (hiS : code.shareP256.InlineOkN 2 = true)
    (hcor : ∀ s, ecdhX86_64.pre s → ∃ t s', Exec isa code.inline s t s' ∧ abiPreserved s s' ∧ ecdhX86_64.post s s')
    (hct : ConstantTime isa ecdhX86_64.pre ecdhX86_64.pub code) :
    Verified X86_64.target code.shareP256 (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P256.inst X86_64.abi 16) :=
  Verified.outlined_inline hi hiS (Proof.P256.X86_64.Shared.same code) hcor hct implies16
    (fun _ h => Sig.clearN_of_pre (d := 1) h) ecdh_patch fun _ _ _ _ h => Sig.rsp_of_pub h

theorem exchangeP256S_checks : exchangeP256S.InlineOkNB 2 bSp = true := by lit_decide

theorem ecdh_verified (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P256.curve) (hK : Weierstrass.KilledByN Spec.P256.curve) :
    Verified X86_64.target exchangeP256S (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P256.inst X86_64.abi 16) :=
  ecdhS_verified (Code.inlineOk_of_B exchangeP256_checks) (Code.inlineOkN_of_B exchangeP256S_checks) (ecdh_x86 hL hI hO hK) ecdh_ct

/-! ## Without secret residue -/

theorem exchange_codeSp : exchangeP256S.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.spSafe_of_bits rfl (Code.allInstrs_of_inlineOkNB exchangeP256S_checks)

/-- `vg_ecdh_p256` as emitted (`Impl.Ecdh.X86_64.Fn.exchangeP256`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem exchange_scrubbed.body (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P256.curve) (hK : Weierstrass.KilledByN Spec.P256.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP256.body (Spec.Ecdh.P256.exchangeApi.contract X86_64.abi 16) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.P256.exchangeApi)
    { code := exchangeP256S
      stack := 16
      verified := ecdh_verified hL hI hO hK
      spSafe := exchange_codeSp } .sse (VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _)

/-- `exchange_scrubbed.body` in a frame with a record. -/
theorem exchange_scrubbed (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P256.curve) (hK : Weierstrass.KilledByN Spec.P256.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP256 (Spec.Ecdh.P256.exchangeApi.contract X86_64.abi (16 + 16)) 32 :=
  X86_64.Scrub.framed_scrubKs (c := exchangeP256S) (n := 16) (exchange_scrubbed.body hL hI hO hK)
    ((VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _)) (exchange_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem exchange_spSafe :
    Impl.Ecdh.X86_64.Fn.exchangeP256.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdh.X86_64.Fn.exchangeP256
  refine VG.X86_64.Scrub.framed_spSafe ?_
  unfold Impl.Ecdh.X86_64.Fn.exchangeP256.body
  exact X86_64.Scrub.scrubKs_spSafe exchange_codeSp

end VG.Proof.Ecdh.X86_64
