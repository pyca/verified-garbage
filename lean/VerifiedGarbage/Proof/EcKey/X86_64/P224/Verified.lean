module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.EcKey.X86_64.Main
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P224.Verified
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
import VerifiedGarbage.Proof.EcKey.X86_64.P224.Lit
public import VerifiedGarbage.Impl.EcKey.P224.X86_64
import VerifiedGarbage.Proof.Framework.LitShare
import Batteries.Data.List.Lemmas
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.EcKey.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P224.Verified
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
meta import VerifiedGarbage.Proof.EcKey.X86_64.P224.Lit
meta import VerifiedGarbage.Impl.EcKey.P224.X86_64
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import Batteries.Data.List.Lemmas
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Spec.EcKey.P224
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Spec.EcKey.P224
meta import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.P224.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified

/-! ### `EcKey.X86_64.P224.Contract`, which only this module used -/

section

/-!
# P-224 public keys on x86-64: the contract the proof is written against

The facts of `Spec.EcKey.P224.inst.publicKeyContract` for x86-64, under the
calling convention with the comb's tables (`Abi.withConsts p224.combConsts`),
by name: `vg_ec_p224_public_key(out = rdi, d = rsi, scratch = rdx)`, the
result in `eax`, and the tables at the addresses of the statics `VG_P224_HCOMB` and
`VG_P224_HCOMB_TOP`.
-/

@[expose] public section

namespace VG.Proof.EcKey.X86_64.P224

open VG VG.X86_64 Spec.Weierstrass Spec.EcKey
open VG.Impl.Ecdsa.X86_64 (p224)

/-- The public key of the private key at `d`, as the specification computes it. -/
abbrev pk (m : Mem) (d : Addr) : Option (Point Spec.P224.curve) :=
  publicKey Spec.P224.curve (ofBytes (bytesAt m d 28))

def pkX86_64 : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 57⟩
    let d : Region := ⟨s.gpr .rsi, 28⟩
    let scratch : Region := ⟨s.gpr .rdx, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d] ++ Abi.constRegions (fun n => s.syms n) p224.combConsts ∧
      s.wr = [out, scratch] ∧ out.Disjoint scratch ∧ out.Disjoint d ∧ d.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 57 ≤ 2 ^ 64 ∧ (s.gpr .rdx).toNat + 8192 ≤ 2 ^ 64 ∧
      Proof.Ecdsa.X86_64.TblsHeld p224 s [out, scratch, ret]
  post s s' :=
    match pk s.mem (s.gpr .rsi) with
    | some (.affine x y) => (s'.gpr .rax).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .rdi) 57 = encodePoint (.affine x y)
    | _ => (s'.gpr .rax).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .rdi) 57 = List.replicate 57 0
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.syms "VG_P224_HCOMB" = s₂.syms "VG_P224_HCOMB" ∧
    s₁.syms "VG_P224_HCOMB_TOP" = s₂.syms "VG_P224_HCOMB_TOP"

end VG.Proof.EcKey.X86_64.P224

end

end

/-!
# P-224 public keys on x86-64: `Verified`

P-224 is a curve the proof supports (`p224_ok`, and `Law` for its group law,
its signed comb's tables and `InvSounds` for its inversions, which the
registration file supplies: `Proof.P224.law` and the variant's `inv`), so `publicKey_ok` gives the
contract's postcondition; the callee-saved registers are restored, `rsp` is
never written, and every store is to `out` or `scratch`, which the return
address is apart from (`abiPreserved`). Constant time by taint tracking with
the address of the comb's static public (`taintSym`): the only branches are
on loop counters, and every address is an argument or the static's address
plus a constant or a counter.
-/

@[expose] public section

namespace VG.Proof.EcKey.X86_64.P224

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.EcKey.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P224

theorem p224_constRegions2 (f : String → BitVec 64) :
    Abi.constRegions f [("VG_P224_HCOMB", p224W), ("VG_P224_HCOMB_TOP", p224TW)] =
      [⟨f "VG_P224_HCOMB", 36864⟩, ⟨f "VG_P224_HCOMB_TOP", 512⟩] := by
  rw [Abi.constRegions_cons, Abi.constRegions_cons, Abi.constRegions_nil, p224W_length, p224TW_length]

theorem pre_of {s : State} (h : pkX86_64.pre s) : PkPre p224 s := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, h8, h9, hT⟩ := h
  obtain ⟨held, fit⟩ := hT
  refine ⟨h1, h2, h3, h4, h5, h8, h9, held, fun r hr => ⟨(fit r hr).1, fun w hw => ?_⟩⟩
  rw [h2] at hw
  exact (fit r hr).2 w (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with h | h <;> simp [h])

theorem post_of {s s' : State} (h : PkPost p224 s s') : pkX86_64.post s s' := by
  unfold PkPost at h
  dsimp only [pkX86_64]
  revert h
  generalize hq : pk s.mem (s.gpr .rsi) = q
  rw [show Spec.EcKey.publicKey p224.C (dk p224 s) = pk s.mem (s.gpr .rsi) from rfl, hq]
  rcases q with _ | _ | ⟨x, y⟩ <;> exact id

/-- `publicKeyP224` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`). -/
def publicKeyP224Erased : Prog isa := Code.erase publicKeyP224

materialize_shared publicKeyP224Erased

theorem pk_checks : publicKeyP224.InlineOkNB 2 (bMx + bFp) = true := by lit_decide

/-- `InlineOkN`, calls nested two deep (`vg_p224_mul_base` calls the comb's
addition). -/
theorem pk_inlineOk : publicKeyP224.InlineOkN 2 = true := Code.inlineOkN_of_B pk_checks

/-- The public key inlined at every depth is the code the proofs run. -/
theorem pk_inlineAll : publicKeyP224.inlineAll = publicKeyI p224 := by kernel_rfl

/-- The code after the setup keeps `xmm10`, where it keeps `out` (`pkTailX`). -/
private theorem pk_tailX : pkTailX publicKeyP224.inlineAll = true := by lit_decide

theorem pk_x86 (hL : Weierstrass.Law Spec.P224.curve)
    (hI : Weierstrass.X86_64.InvSounds)
    (s : State) (hs : pkX86_64.pre s) :
    ∃ t s', Exec isa publicKeyP224.inlineAll s t s' ∧ abiPreserved s s' ∧ pkX86_64.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := publicKey_okI (p224_ok hI).toBaseCfgOk hL p224_tbls (pre_of hs)
    (p224_mulBase hL hI) (pk_inlineAll ▸ pk_tailX)
  rw [← pk_inlineAll] at he
  have hsp := Code.clobbers_rsp_of_inlineOkN pk_inlineOk
  have F := (Exec.regions he (Code.noCalls_inlineAll pk_inlineOk)).2.2
  obtain ⟨-, hwr, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec (Code.allInstrs_inlineAll (by
    rw [← Code.allInstrs_mapBlocks (f := Instr.erase) fun i => by rw [loadsMxcsr_erase]]
    show publicKeyP224Erased.allInstrs _ = true
    lit_decide)) he
    ⟨fun r hr => ?_, ?_⟩, post_of hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll (Code.noRbp_of_bits rfl (Code.allInstrs_of_inlineOkNB pk_checks)))) he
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


theorem pk_ct : ConstantTime isa pkX86_64.pre pkX86_64.pub publicKeyP224 :=
  VG.Taint.constantTime_mapBlocks (c' := publicKeyP224Erased) (taintSym_eraseInv ["VG_P224_HCOMB", "VG_P224_HCOMB_TOP"])
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rsp]) rfl
    (fun _ _ _ _ ⟨h0, h1, h2, h3, hsy, hsyT⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h0, fun n hn => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact hsy
        · exact hsyT⟩)
    rfl (by taint_decide)

/-- A state satisfying the precondition: the tables at `0x100000`. -/
def satState : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x8000
    | .rsp => 0x20000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := satMem
  rd := [⟨0x2000, 28⟩, ⟨0x100000, 36864⟩, ⟨0x200000, 512⟩]
  wr := [⟨0x1000, 57⟩, ⟨0x8000, 8192⟩]
  syms n := if n = "VG_P224_HCOMB_TOP" then 0x200000 else 0x100000

theorem sat_spec :
    (Spec.EcKey.P224.inst.publicKeyContract (X86_64.abi.withConsts p224.combConsts)).pre satState := by
  have held : ∀ i < p224W.length, satState.mem.readW (satState.syms "VG_P224_HCOMB" +
      BitVec.ofNat 64 (8 * i)) 64 = p224W.getD i 0 := satMem_held
  have heldT : ∀ i < p224TW.length, satState.mem.readW (satState.syms "VG_P224_HCOMB_TOP" +
      BitVec.ofNat 64 (8 * i)) 64 = p224TW.getD i 0 := satMem_heldT
  sig_pre [Spec.EcKey.P224.inst, Spec.EcKey.Instance.publicKeyContract,
    Spec.EcKey.Instance.publicKeySig, Spec.P224.curve, Spec.EcKey.scratchWords, X86_64.abi,
    X86_64.argRegs, p224_combConsts, Abi.withConsts, p224_constRegions2, Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals try simp only [String.reduceEq, ↓reduceIte]
  all_goals first
    | with_reducible exact satMem_held
    | with_reducible exact satMem_heldT
    | exact Region.disjoint_of_sep (by decide)
    | rfl
    | decide

theorem sat_spec24 :
    (Spec.EcKey.P224.inst.publicKeyContract (X86_64.abi.withConsts p224.combConsts) 24).pre satState := by
  have held : ∀ i < p224W.length, satState.mem.readW (satState.syms "VG_P224_HCOMB" +
      BitVec.ofNat 64 (8 * i)) 64 = p224W.getD i 0 := satMem_held
  have heldT : ∀ i < p224TW.length, satState.mem.readW (satState.syms "VG_P224_HCOMB_TOP" +
      BitVec.ofNat 64 (8 * i)) 64 = p224TW.getD i 0 := satMem_heldT
  sig_pre [Spec.EcKey.P224.inst, Spec.EcKey.Instance.publicKeyContract,
    Spec.EcKey.Instance.publicKeySig, Spec.P224.curve, Spec.EcKey.scratchWords, X86_64.abi,
    X86_64.argRegs, p224_combConsts, Abi.withConsts, p224_constRegions2, Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals try simp only [String.reduceEq, ↓reduceIte]
  all_goals first
    | with_reducible exact satMem_held
    | with_reducible exact satMem_heldT
    | exact Region.disjoint_of_sep (by decide)
    | rfl
    | decide

theorem implies :
    pkX86_64.Implies (Spec.EcKey.P224.inst.publicKeyContract (X86_64.abi.withConsts p224.combConsts)) where
  pre s h := by
    sig_pre [Spec.EcKey.P224.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.P224.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, p224_combConsts, Abi.withConsts, p224_constRegions2, Abi.constsHeld, stackBelow] at h
    obtain ⟨hd, hheld, hheldT, hfit, hdw, hdr, hfitT, hdwT, hdrT, -, -, ht, hw, h1, h2, h3, r1, -, r3, f0, -, f2⟩ := h
    refine ⟨?_, hw, h2, h1, h3, r1, r3, f0, f2, ⟨?_, ?_⟩⟩
    · rw [← List.take_append_drop (s.rd.length - 2) s.rd, ht, hd, p224_combConsts, p224_constRegions2]
    · rw [p224_combConsts]
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hheld
      · exact hheldT
    · rw [p224_combConsts, p224_constRegions2]
      intro t htm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at htm
      rcases htm with rfl | rfl
      · refine ⟨hfit, fun r hr => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hdw _ (by rw [hw]; simp)
        · exact hdw _ (by rw [hw]; simp)
        · exact hdr
      · refine ⟨hfitT, fun r hr => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hdwT _ (by rw [hw]; simp)
        · exact hdwT _ (by rw [hw]; simp)
        · exact hdrT
  post := by
    intro s s' _ h
    sig_post [Spec.EcKey.P224.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.P224.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, p224_combConsts, Abi.withConsts, pkX86_64, pk]
    simp only [pkX86_64, pk, Spec.P224.curve] at h
    revert h
    generalize Spec.EcKey.publicKey _ _ = q
    rcases q with _ | _ | ⟨x, y⟩ <;> exact id
  pub s₁ s₂ _ _ h := by
    sig_pub [Spec.EcKey.P224.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.P224.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, p224_combConsts, Abi.withConsts] at h
    obtain ⟨h0, hs, hsT, h1, h2, h3⟩ := h
    exact ⟨h0, h1, h2, h3, hs, hsT⟩
  sat := ⟨satState, sat_spec⟩

/-- The contract with 24 bytes of stack, for the calls' return addresses
(`vg_p224_mul_base` calls the comb's addition, which calls its products). -/
theorem implies24 :
    pkX86_64.Implies (Spec.EcKey.P224.inst.publicKeyContract (X86_64.abi.withConsts p224.combConsts) 24) :=
  implies.stackS ⟨satState, sat_spec24⟩

/-- The output is apart from the calls' return addresses. -/
theorem pk_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Spec.EcKey.P224.inst.publicKeyContract (X86_64.abi.withConsts p224.combConsts) 24).pre s)
    (hp : pkX86_64.post s b) : pkX86_64.post s (b.patch (holeN (s.gpr .rsp) 3) hv u) := by
  obtain ⟨-, hwr, -⟩ := implies24.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre_consts (d := 2) hs) (p := s.gpr .rdi) (n := 57)
    (by rw [hwr]; simp) (by decide)
  simpa only [pkX86_64, State.patch_gpr, EcKey.bytesAt_patch hb] using hp

theorem pkS_checks : publicKeyP224S.InlineOkNB 3 bSp = true := by lit_decide

theorem pkS_inlineOk : publicKeyP224S.InlineOkN 3 = true := Code.inlineOkN_of_B pkS_checks

theorem pk_verified (hL : Weierstrass.Law Spec.P224.curve)
    (hI : Weierstrass.X86_64.InvSounds) :
    Verified X86_64.target publicKeyP224S
      (Spec.EcKey.P224.inst.publicKeyContract (X86_64.abi.withConsts p224.combConsts) 24) :=
  Verified.outlined (Code.OkN_succ pk_inlineOk) pkS_inlineOk (Proof.P224.X86_64.Shared.same publicKeyP224 Proof.P224.X86_64.Shared.fns_ok) (by decide)
    (pk_x86 hL hI) pk_ct implies24 (fun _ h => Sig.clearN_of_pre_consts (d := 2) h) pk_patch
    fun s₁ s₂ h₁ h₂ hp => (implies.pub s₁ s₂ (Sig.pre_stack0_le h₁) (Sig.pre_stack0_le h₂) hp).1


theorem publicKey_codeSp : (publicKeyP224S).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.spSafe_of_bits rfl (Code.allInstrs_of_inlineOkNB pkS_checks)

/-- `vg_ec_p224_public_key` as emitted (`Impl.EcKey.X86_64.Fn.publicKeyP224`), its cleanup included, meets its contract in
constant time and returns without secret residue. -/
theorem publicKey_scrubbed.body (hL : Weierstrass.Law Spec.P224.curve)
    (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP224.body
      (Spec.EcKey.P224.publicKeyApi.contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p224.combConsts) 24) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.P224.publicKeyApi)
    { code := publicKeyP224S
      stack := 24
      verified := pk_verified hL hI
      spSafe := publicKey_codeSp } .sse (EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P224.inst 24 Impl.Ecdsa.X86_64.p224.combConsts)

/-- `publicKey_scrubbed.body` in a frame with a record. -/
theorem publicKey_scrubbed (hL : Weierstrass.Law Spec.P224.curve)
    (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP224 (Spec.EcKey.P224.publicKeyApi.contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p224.combConsts) (24 + 16)) 32 :=
  X86_64.Scrub.framed_scrubKs (c := publicKeyP224S) (n := 24) (publicKey_scrubbed.body hL hI)
    ((EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P224.inst 24 Impl.Ecdsa.X86_64.p224.combConsts)) (publicKey_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (VG.X86_64.tablesOk_two (by decide) p224W_length p224TW_length (by decide)) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem publicKey_spSafe : Impl.EcKey.X86_64.Fn.publicKeyP224.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.EcKey.X86_64.Fn.publicKeyP224
  refine VG.X86_64.Scrub.framed_spSafe ?_
  unfold Impl.EcKey.X86_64.Fn.publicKeyP224.body
  exact X86_64.Scrub.scrubKs_spSafe publicKey_codeSp

end VG.Proof.EcKey.X86_64.P224
