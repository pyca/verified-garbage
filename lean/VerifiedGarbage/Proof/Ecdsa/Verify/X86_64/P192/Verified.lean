module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.P192
meta import VerifiedGarbage.Spec.Ecdsa.Verify.P192
meta import VerifiedGarbage.Impl.Ecdsa.X86_64.VerifyHash
public import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Main
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.PointsWin
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Ecdsa.X86_64.P192.Verified
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Front
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P192.Lit
public import VerifiedGarbage.Impl.Ecdsa.Verify.P192.X86_64
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Ecdsa.X86_64.P192.Lit
import VerifiedGarbage.Proof.Weierstrass.WinLay
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P192.Verified
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Front
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInline
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P192.Lit
meta import VerifiedGarbage.Impl.Ecdsa.Verify.P192.X86_64
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P192.Lit
meta import VerifiedGarbage.Proof.Weierstrass.WinLay
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Hash
import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Hash
meta import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.EraseChecks
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.EraseChecks
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Spec.Ecdsa.P192
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
import VerifiedGarbage.Proof.Framework.GetElem
meta import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Spec.Ecdsa.P192
meta import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
meta import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.P192.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified

/-! ### `Ecdsa.Verify.X86_64.P192.Contract`, which only this module used -/

section

/-!
# ECDSA verification over p192 on x86-64: the contract the proof is written against

The facts of `Proof.Ecdsa.verifyContract Spec.Ecdsa.P192.inst` for x86-64, by name:
`vg_ecdsa_p192_verify(public = rdi, digest = rsi, sig = rdx, scratch = rcx)`,
the result in `eax`. Only the pointers are public here: the proof shows that
nothing else affects timing, although the contract would let the contents of
the three buffers.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P192

open VG VG.X86_64 Spec.Weierstrass Spec.Ecdsa

/-- Whether the signature at `sig` of the hash at `digest` is valid for the
public key at `pk`, as the specification says. -/
abbrev vf (m : Mem) (pk digest sig : Addr) : Bool :=
  verify Spec.P192.curve (bytesAt m pk 49) (hashToInt Spec.P192.curve (bytesAt m digest 24)) (bytesAt m sig 48)

def verifyX86_64 : Contract X86_64.isa where
  pre s :=
    let pk : Region := ⟨s.gpr .rdi, 49⟩
    let digest : Region := ⟨s.gpr .rsi, 24⟩
    let sig : Region := ⟨s.gpr .rdx, 48⟩
    let scratch : Region := ⟨s.gpr .rcx, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [pk, digest, sig] ∧ s.wr = [scratch] ∧ pk.Disjoint scratch ∧ digest.Disjoint scratch ∧
      sig.Disjoint scratch ∧ ret.Disjoint scratch ∧ (s.gpr .rcx).toNat + 8192 ≤ 2 ^ 64
  post s s' := (s'.gpr .rax).setWidth 32 = if vf s.mem (s.gpr .rdi) (s.gpr .rsi) (s.gpr .rdx) then 1 else 0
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
  rd := [⟨0x1000, 49⟩, ⟨0x2000, 24⟩, ⟨0x3000, 48⟩]
  wr := [⟨0x8000, 8192⟩]

theorem implies : verifyX86_64.Implies (Proof.Ecdsa.verifyContract Spec.Ecdsa.P192.inst X86_64.abi) := by
  sig_implies [Spec.Ecdsa.P192.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.P192.curve, Spec.Ecdsa.scratchWords, X86_64.abi, X86_64.argRegs, verifyX86_64, vf]
    [satState] using satState

end VG.Proof.Ecdsa.Verify.X86_64.P192

end

end

/-!
# ECDSA verification over p192 on x86-64: `Verified`

p192 is a curve the proof supports (`p192_ok`, and `Law` for its group law,
which the registration file supplies: `Proof.P192.law`), so `verify_ok` gives
the contract's postcondition; the callee-saved registers are restored, `rsp`
is never written, and every store is to `scratch`, which the return address is
apart from (`abiPreserved`). Constant time by taint tracking: the only
branches are on loop counters, and every address is an argument plus a
constant or a counter, so only the pointers affect timing (the contract would
let the key, the hash and the signature affect it too).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P192

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdsa.Verify.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P192

theorem pre_of {s : State} (h : verifyX86_64.pre s) : VPre p192 s := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := h
  exact ⟨h1, (by rw [h2]; simp), h3, h4, h5, h7, by simp [TblsHeld, Cfg.combConsts, p192, Abi.constsHeld, Abi.constRegions]⟩

/-- `verifyP192` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`), and its checks of every instruction
(`EraseChecks`). -/
def verifyP192Erased : Prog isa := Code.erase verifyP192

materialize_shared verifyP192Erased

theorem verify_checks : verifyP192.InlineOkNB 3 (bMx + bFp) = true := by lit_decide

theorem verify_inlineOk : verifyP192.InlineOkN 3 = true := Code.inlineOkN_of_B verify_checks

/-- The verification inlined at every depth is the code the proofs run: its
points by `vg_p192_mul`'s windows and their sum by `vg_p192_add3`. -/
theorem verify_inlineAll : verifyP192.inlineAll = verifyPts p192 (pointsWP p192).inline := by kernel_rfl

theorem verify_x86 (hL : Weierstrass.Law Spec.P192.curve) (hI : Weierstrass.X86_64.InvSounds) (s : State) (hs : verifyX86_64.pre s) :
    ∃ t s', Exec isa verifyP192.inlineAll s t s' ∧ abiPreserved s s' ∧ verifyX86_64.post s s' := by
  obtain hc := p192_ok hI
  obtain ⟨t, s', he, hsv, hpost⟩ := verifyPts_ok hc hL (pre_of hs) (pts := (pointsWP p192).inline)
    (fun hM _ hPc hQ _ _ h => pointsWP_ok rfl hc hL ⟨by decide, p192_am3⟩ hM hPc hQ h)
  rw [← verify_inlineAll] at he
  have hsp := Code.clobbers_rsp_of_inlineOkN verify_inlineOk
  have hmx : verifyP192.inlineAll.allInstrs (fun i => !loadsMxcsr i) = true :=
    Code.allInstrs_inlineAll (Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkNB verify_checks))
  have F := (Exec.regions he (Code.noCalls_inlineAll verify_inlineOk)).2.2
  obtain ⟨-, hwr, -, -, -, hrs, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec hmx he
    ⟨fun r hr => ?_, ?_⟩, hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll (Code.noRbp_of_bits rfl (Code.allInstrs_of_inlineOkNB verify_checks)))) he
    · exact Exec.gpr hsp he
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
  · rw [hwr] at F
    exact F.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r rfl
      exact hrs) (by decide)

theorem verify_ct : ConstantTime isa verifyX86_64.pre verifyX86_64.pub verifyP192 := by
  refine VG.Taint.constantTime_mapBlocks (c' := verifyP192Erased) taintS_eraseInv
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

/-- The contract with 24 bytes of stack, for the return addresses of the
calls three deep (`vg_p192_mul`, `vg_p192_add3`, `vg_p256_mul_p`). -/
theorem implies24 : verifyX86_64.Implies (Proof.Ecdsa.verifyContract Spec.Ecdsa.P192.inst X86_64.abi 24) :=
  implies.stackS_abi (by
    sig_implies_sat [Spec.Ecdsa.P192.inst, Proof.Ecdsa.verifyContract,
      Proof.Ecdsa.verifySig, Spec.P192.curve, Spec.Ecdsa.scratchWords, X86_64.abi,
      X86_64.argRegs, satState] [satState] using satState)

theorem verifyS_checks : verifyP192S.InlineOkNB 3 bSp = true := by lit_decide

theorem verifyS_inlineOk : verifyP192S.InlineOkN 3 = true := Code.inlineOkN_of_B verifyS_checks

theorem verify_verified (hL : Weierstrass.Law Spec.P192.curve) (hI : Weierstrass.X86_64.InvSounds) :
    Verified X86_64.target verifyP192S (Proof.Ecdsa.verifyContract Spec.Ecdsa.P192.inst X86_64.abi 24) :=
  Verified.outlined verify_inlineOk verifyS_inlineOk (Proof.P192.X86_64.Shared.same verifyP192 (Proof.P192.X86_64.Shared.verifyFns_ok)) (by decide)
    (verify_x86 hL hI) verify_ct implies24
    (fun _ h => Sig.clearN_of_pre (d := 2) h) (fun _ _ _ _ _ hp => hp)
    fun _ _ _ _ h => Sig.rsp_of_pub h

/-- `satState` satisfies the precondition with 24 bytes of stack. -/
theorem verify_pre24 : (Proof.Ecdsa.verifyContract Spec.Ecdsa.P192.inst X86_64.abi 24).pre satState := by
  sig_pre [Spec.Ecdsa.P192.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.P192.curve, Spec.Ecdsa.scratchWords, X86_64.abi, X86_64.argRegs, satState]
  repeat' (first | exact Region.disjoint_of_sep (by decide) | decide | rfl | constructor)

section
open Proof.Ecdsa.Verify.X86_64.Hash

/-- `coreR_nil` for 24 bytes of stack. -/
private theorem coreR_nil24 {I : Spec.Ecdsa.Instance} {W : Nat} {core : Prog isa}
    (h : Verified target core (Proof.Ecdsa.verifyContract I abi 24 W)) :
    (∀ s, (coreR I W [] 24).pre s → ∃ t s', Exec isa core s t s' ∧ abiPreserved s s' ∧ (coreR I W [] 24).post s s') ∧
      ConstantTime isa (coreR I W [] 24).pre (coreR I W [] 24).pub core := by
  obtain ⟨hc, hct, -⟩ := h
  obtain hp : ∀ s, (coreR I W [] 24).pre s → (Proof.Ecdsa.verifyContract I abi 24 W).pre s := fun s hs => by
    have := hs.1; rw [stripConsts_nil] at this; exact core_pre (Or.inr (Or.inr (Or.inl rfl))) this
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ => ?_⟩
  · obtain ⟨t, s', he, ha, hq⟩ := hc s (hp s hs)
    exact ⟨t, s', he, ha, core_post hq⟩
  · obtain ⟨psp, pm, p0, p1, p2, p3, pl, -⟩ := hpub
    exact hct _ _ _ _ _ _ (hp _ h₁) (hp _ h₂) (core_pub ⟨psp, pm, p0, p1, p2, p3, pl⟩) e₁ e₂

/-- `verifyHash_verified_nil` for a verification with 24 bytes of stack. -/
private theorem verifyHash_verified_nil24 {I : Spec.Ecdsa.Instance} {W : Nat} {wide : Bool} {core : Prog isa}
    (hL : 8 * I.curve.len = Spec.Ecdsa.nBits I.curve + if wide then 7 else 0) (h66 : I.curve.len ≤ 66)
    (hcore : Verified target core (Proof.Ecdsa.verifyContract I abi 24 W))
    (hsp : core.all (fun i => !isa.writesSp i) = true) (hd : core.x86_64Depth ≤ 24) {hc : Taint.Hint taint.T}
    (htc : (taint.check (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .r9]) (_root_.VG.Impl.Ecdsa.X86_64.VerifyHash.convert I.curve.len wide) hc).isSome = true)
    (hsat : ∃ s, (I.verifyHashContract abi (24 + _root_.VG.Impl.Ecdsa.X86_64.VerifyHash.bufBytes) W).pre s) :
    Verified target (Impl.Ecdsa.X86_64.VerifyHash.verifyHash I.curve.len wide core)
      (I.verifyHashContract abi (24 + _root_.VG.Impl.Ecdsa.X86_64.VerifyHash.bufBytes) W) := by
  obtain ⟨s₀, h₀⟩ := hsat
  obtain ⟨hcv, hct⟩ := coreR_nil24 hcore
  obtain hin : Verified target (_root_.VG.Impl.Ecdsa.X86_64.VerifyHash.hashed I.curve.len wide core) (innerA (I := I) (W := W) 24) :=
    Verified.of_correct (T := target) (k := hashR I W [] 24) (k' := innerA (I := I) (W := W) 24)
      (hashed_correct I hL h66 hcv) (hashed_ct hL h66 hcv hct htc)
      ⟨fun s hs => ⟨by rw [stripConsts_nil]; exact inner_ipre hs, constsOk_nil 24 s⟩,
        fun s s' _ h => inner_post h, fun s₁ s₂ _ _ h => inner_pub h fun _ h => absurd h List.not_mem_nil,
        ⟨_, narrow_pre (nm := "buf") hashSig_lt frame_bytes (by decide) (pre_leak.mp h₀) rfl⟩⟩
  exact stackScratchL (sig := (I.verifyHashSig W)) (nm := "buf") (e := .u8) (n := 80)
    (pre := Curry.const (fun _ => True) _) (post := hPost I) (wa := true) (stack := 24) (bytes := _root_.VG.Impl.Ecdsa.X86_64.VerifyHash.bufBytes)
    hin hashSig_lt frame_bytes (by decide) (hashed_spSafe hsp) (by rw [hashed_depth]; exact hd) hPost_out
    ⟨s₀, h₀⟩ rfl

end

/-- `vg_ecdsa_p192_verify`, taking the hash function's output: the
verification above, run on the `len` bytes of the hash. -/
theorem verifyHash_verified (hL : Weierstrass.Law Spec.P192.curve) (hI : Weierstrass.X86_64.InvSounds) :
    Verified X86_64.target
      (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P192.inst.curve.len false verifyP192S)
      (Spec.Ecdsa.P192.inst.verifyHashContract X86_64.abi 112) :=
  verifyHash_verified_nil24 Proof.Ecdsa.Verify.p192_len (by decide)
    (verify_verified hL hI) (Code.spSafe_of_bits rfl (Code.allInstrs_of_inlineOkNB verifyS_checks)) (by lit_decide) (by taint_decide)
    ⟨_, Proof.Ecdsa.Verify.X86_64.Hash.hashSat_abi (st := 24) (by decide) (by decide) verify_pre24 (by decide)
      fun r hr => by
        simp only [satState, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)⟩

/-! ## Without secret residue -/

/-- `vg_ecdsa_p192_verify`'s code. -/
abbrev verifyHashCode : Prog X86_64.isa :=
  Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P192.inst.curve.len false verifyP192S

theorem verifyHash_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P192.inst.curve.len false Impl.Ecdsa.Verify.X86_64.verifyP192S).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Hash.verifyHash_codeSp_of (Code.spSafe_of_bits rfl (Code.allInstrs_of_inlineOkNB verifyS_checks))

/-- `vg_ecdsa_p192_verify` as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem verifyHash_scrubbed.body (hL : Weierstrass.Law Spec.P192.curve) (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash.body Spec.Ecdsa.P192.inst.curve.len false Impl.Ecdsa.Verify.X86_64.verifyP192S 112) (Spec.Ecdsa.P192.verifyHashApi.contract X86_64.abi 112) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P192.verifyHashApi)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P192.inst.curve.len false Impl.Ecdsa.Verify.X86_64.verifyP192S
      stack := 112
      verified := verifyHash_verified hL hI
      spSafe := verifyHash_codeSp } .sse (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut 112 _)

/-- `verifyHash_scrubbed.body` in a frame record of Go's shape. -/
theorem verifyHash_scrubbed (hL : Weierstrass.Law Spec.P192.curve) (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash Spec.Ecdsa.P192.inst.curve.len false Impl.Ecdsa.Verify.X86_64.verifyP192S 112)
      (Spec.Ecdsa.P192.verifyHashApi.contract X86_64.abi (112 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P192.inst.curve.len false Impl.Ecdsa.Verify.X86_64.verifyP192S) (n := 112) (verifyHash_scrubbed.body hL hI)
    ((VG.Proof.EcKey.X86_64.Scrub.verifyHashOut 112 _)) (verifyHash_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem verifyHash_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash Spec.Ecdsa.P192.inst.curve.len false Impl.Ecdsa.Verify.X86_64.verifyP192S 112).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash.body
  exact X86_64.Scrub.scrubKs_spSafe verifyHash_codeSp

end VG.Proof.Ecdsa.Verify.X86_64.P192
