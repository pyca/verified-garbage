module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Framework.X86_64.Parts
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Spec.EcKey.BrainpoolP512r1
public import VerifiedGarbage.Proof.EcKey.X86_64.Main
public import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP512r1.Verified
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.EcKey.X86_64.BrainpoolP512r1.Lit
public import VerifiedGarbage.Impl.EcKey.BrainpoolP512r1.X86_64
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP512r1.Lit
meta import VerifiedGarbage.Proof.EcKey.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP512r1.Verified
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.EcKey.X86_64.BrainpoolP512r1.Lit
meta import VerifiedGarbage.Impl.EcKey.BrainpoolP512r1.X86_64
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP512r1.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Spec.EcKey.BrainpoolP512r1
public import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.X86_64
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.X86_64
import VerifiedGarbage.Proof.BrainpoolP512r1.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
import VerifiedGarbage.Proof.Framework.X86_64.StackScratchConsts

/-! ### `EcKey.X86_64.BrainpoolP512r1.Contract`, which only this module used -/

section

/-!
# brainpoolP512r1 public keys on x86-64: the contract the proof is written against

The facts of `Spec.EcKey.BrainpoolP512r1.inst.publicKeyContract` for x86-64, under the
calling convention with the signed comb's tables (`Abi.withConsts brainpoolp512r1S.combConsts`),
by name: `vg_ec_brainpoolp512r1_public_key(out = rdi, d = rsi, scratch = rdx)`, the result in
`eax`, and the tables at the addresses of the statics `VG_BRAINPOOLP512R1_COMB` and `VG_BRAINPOOLP512R1_COMB_TOP`.
-/

@[expose] public section

namespace VG.Proof.EcKey.X86_64.BrainpoolP512r1

open VG VG.X86_64 Spec.Weierstrass Spec.EcKey

/-- The public key of the private key at `d`, as the specification computes it. -/
abbrev pk (m : Mem) (d : Addr) : Option (Point Spec.BrainpoolP512r1.curve) :=
  publicKey Spec.BrainpoolP512r1.curve (ofBytes (bytesAt m d 64))

def pkX86_64 : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 129⟩
    let d : Region := ⟨s.gpr .rsi, 64⟩
    let scratch : Region := ⟨s.gpr .rdx, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d] ++ Abi.constRegions (fun n => s.syms n) Impl.Ecdsa.X86_64.brainpoolp512r1S.combConsts ∧
      s.wr = [out, scratch] ∧ out.Disjoint scratch ∧ out.Disjoint d ∧ d.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 129 ≤ 2 ^ 64 ∧ (s.gpr .rdx).toNat + 8192 ≤ 2 ^ 64 ∧
      Proof.Ecdsa.X86_64.TblsHeld Impl.Ecdsa.X86_64.brainpoolp512r1S s [out, scratch, ret]
  post s s' :=
    match pk s.mem (s.gpr .rsi) with
    | some (.affine x y) => (s'.gpr .rax).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .rdi) 129 = encodePoint (.affine x y)
    | _ => (s'.gpr .rax).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .rdi) 129 = List.replicate 129 0
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.syms "VG_BRAINPOOLP512R1_COMB" = s₂.syms "VG_BRAINPOOLP512R1_COMB" ∧
    s₁.syms "VG_BRAINPOOLP512R1_COMB_TOP" = s₂.syms "VG_BRAINPOOLP512R1_COMB_TOP"

end VG.Proof.EcKey.X86_64.BrainpoolP512r1

end

end


/-!
# brainpoolP512r1 public keys on x86-64: `Verified`

brainpoolp512r1 is a curve the proof supports (`brainpoolp512r1_ok`, and `Law` for its group law,
which the registration file supplies: `Proof.BrainpoolP512r1.law`), so `publicKey_ok`
gives the contract's postcondition; the callee-saved registers are restored,
`rsp` is never written, and every store is to `out` or `scratch`, which the
return address is apart from (`abiPreserved`). Constant time by taint
tracking: the only branches are on loop counters, and every address is an
argument plus a constant or a counter.
-/

@[expose] public section

namespace VG.Proof.EcKey.X86_64.BrainpoolP512r1

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.EcKey.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.BrainpoolP512r1

/-- The words' facts the witness needs. -/
theorem bp512_combConsts :
    brainpoolp512r1S.combConsts = [("VG_BRAINPOOLP512R1_COMB", brainpoolp512r1W), ("VG_BRAINPOOLP512R1_COMB_TOP", brainpoolp512r1TW)] := rfl

theorem bp512_constRegions (f : String → BitVec 64) :
    Abi.constRegions f [("VG_BRAINPOOLP512R1_COMB", brainpoolp512r1W), ("VG_BRAINPOOLP512R1_COMB_TOP", brainpoolp512r1TW)] =
      [⟨f "VG_BRAINPOOLP512R1_COMB", 40960⟩, ⟨f "VG_BRAINPOOLP512R1_COMB_TOP", 16384⟩] := by
  rw [Abi.constRegions_cons, Abi.constRegions_cons, Abi.constRegions_nil, brainpoolp512r1W_length, brainpoolp512r1TW_length]

theorem pre_of {s : State} (h : pkX86_64.pre s) : PkPre brainpoolp512r1S s := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, h8, h9, hT⟩ := h
  obtain ⟨held, fit⟩ := hT
  refine ⟨h1, h2, h3, h4, h5, h8, h9, held, fun r hr => ⟨(fit r hr).1, fun w hw => ?_⟩⟩
  rw [h2] at hw
  exact (fit r hr).2 w (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with h | h <;> simp [h])

theorem post_of {s s' : State} (h : PkPost brainpoolp512r1S s s') : pkX86_64.post s s' := by
  unfold PkPost at h
  dsimp only [pkX86_64]
  revert h
  generalize hq : pk s.mem (s.gpr .rsi) = q
  rw [show Spec.EcKey.publicKey brainpoolp512r1S.C (dk brainpoolp512r1S s) = pk s.mem (s.gpr .rsi) from rfl, hq]
  rcases q with _ | _ | ⟨x, y⟩ <;> exact id

/-- `publicKeyBrainpoolP512r1` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`). -/
def publicKeyBrainpoolP512r1Erased : Prog isa := Code.erase publicKeyBrainpoolP512r1

materialize_shared publicKeyBrainpoolP512r1Erased

theorem pk_checks : publicKeyBrainpoolP512r1.InlineOkNB 2 (bMx + bFp) = true := by lit_decide

/-- `InlineOkN`, calls nested two deep (`vg_brainpoolp512r1_comb_g` calls `vg_brainpoolp512r1_mul_p`). -/
theorem pk_inlineOk : publicKeyBrainpoolP512r1.InlineOkN 2 = true := Code.inlineOkN_of_B pk_checks

/-- Inlined at every depth, the code the proofs run: the signature's `[k]G` by the signed comb. -/
private theorem pk_inlineAll : publicKeyBrainpoolP512r1.joinCalls.inlineAll =
    publicKeyP brainpoolp512r1S (Code.seq (brainpoolp512r1S.hPrepT brainpoolp512r1Comb 12 8 (brainpoolp512r1S.sl K) 1)
      (brainpoolp512r1S.gMulGTL brainpoolp512r1Comb 12 8 brainpoolp512r1Top.1) : Prog isa).inline := by kernel_rfl

/-- The code after the setup keeps `xmm10`, where it keeps `out` (`pkTailX`). -/
private theorem pk_tailX : pkTailX publicKeyBrainpoolP512r1.joinCalls.inlineAll = true := by lit_decide

theorem pk_x86 (hL : Weierstrass.Law Spec.BrainpoolP512r1.curve) (hI : Weierstrass.X86_64.InvSounds) (s : State) (hs : pkX86_64.pre s) :
    ∃ t s', Exec isa publicKeyBrainpoolP512r1.inlineAll s t s' ∧ abiPreserved s s' ∧ pkX86_64.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := publicKey_okP (brainpoolp512r1S_ok hI) hL
    (GMulSrc.gMul (brainpoolp512r1S_src hI hL (by decide) (by decide))) (pk_inlineAll ▸ pk_tailX) (pre_of hs)
  replace he := SameRuns.of_joinCalls pk_inlineAll _ _ _ he
  have hsp := Code.clobbers_rsp_of_inlineOkN pk_inlineOk
  have F := (Exec.regions he (Code.noCalls_inlineAll pk_inlineOk)).2.2
  obtain ⟨-, hwr, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec (Code.allInstrs_inlineAll (by
      rw [← Code.allInstrs_mapBlocks (f := Instr.erase) fun i => by rw [loadsMxcsr_erase]]
      show publicKeyBrainpoolP512r1Erased.allInstrs _ = true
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

theorem pk_ct : ConstantTime isa pkX86_64.pre pkX86_64.pub publicKeyBrainpoolP512r1 :=
  VG.Taint.constantTime_mapBlocks (c' := publicKeyBrainpoolP512r1Erased) (taintSym_eraseInv ["VG_BRAINPOOLP512R1_COMB", "VG_BRAINPOOLP512R1_COMB_TOP"])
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
  mem := brainpoolp512r1SatMem
  rd := [⟨0x2000, 64⟩, ⟨0x100000, 40960⟩, ⟨0x200000, 16384⟩]
  wr := [⟨0x1000, 129⟩, ⟨0x8000, 8192⟩]
  syms n := if n = "VG_BRAINPOOLP512R1_COMB_TOP" then 0x200000 else 0x100000

theorem sat_spec :
    (Spec.EcKey.BrainpoolP512r1.inst.publicKeyContract (X86_64.abi.withConsts brainpoolp512r1S.combConsts)).pre satState := by
  have held : ∀ i < brainpoolp512r1W.length, satState.mem.readW (satState.syms "VG_BRAINPOOLP512R1_COMB" +
      BitVec.ofNat 64 (8 * i)) 64 = brainpoolp512r1W.getD i 0 := brainpoolp512r1SatMem_held
  have heldT : ∀ i < brainpoolp512r1TW.length, satState.mem.readW (satState.syms "VG_BRAINPOOLP512R1_COMB_TOP" +
      BitVec.ofNat 64 (8 * i)) 64 = brainpoolp512r1TW.getD i 0 := brainpoolp512r1SatMem_heldT
  sig_pre [Spec.EcKey.BrainpoolP512r1.inst, Spec.EcKey.Instance.publicKeyContract,
    Spec.EcKey.Instance.publicKeySig, Spec.BrainpoolP512r1.curve, Spec.EcKey.scratchWords, X86_64.abi,
    X86_64.argRegs, bp512_combConsts, Abi.withConsts, bp512_constRegions, Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals try simp only [String.reduceEq, ↓reduceIte]
  all_goals first
    | with_reducible exact brainpoolp512r1SatMem_held
    | with_reducible exact brainpoolp512r1SatMem_heldT
    | exact Region.disjoint_of_sep (by decide)
    | rfl
    | decide

theorem sat_spec16 :
    (Spec.EcKey.BrainpoolP512r1.inst.publicKeyContract (X86_64.abi.withConsts brainpoolp512r1S.combConsts) 16).pre satState := by
  have held : ∀ i < brainpoolp512r1W.length, satState.mem.readW (satState.syms "VG_BRAINPOOLP512R1_COMB" +
      BitVec.ofNat 64 (8 * i)) 64 = brainpoolp512r1W.getD i 0 := brainpoolp512r1SatMem_held
  have heldT : ∀ i < brainpoolp512r1TW.length, satState.mem.readW (satState.syms "VG_BRAINPOOLP512R1_COMB_TOP" +
      BitVec.ofNat 64 (8 * i)) 64 = brainpoolp512r1TW.getD i 0 := brainpoolp512r1SatMem_heldT
  sig_pre [Spec.EcKey.BrainpoolP512r1.inst, Spec.EcKey.Instance.publicKeyContract,
    Spec.EcKey.Instance.publicKeySig, Spec.BrainpoolP512r1.curve, Spec.EcKey.scratchWords, X86_64.abi,
    X86_64.argRegs, bp512_combConsts, Abi.withConsts, bp512_constRegions, Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals try simp only [String.reduceEq, ↓reduceIte]
  all_goals first
    | with_reducible exact brainpoolp512r1SatMem_held
    | with_reducible exact brainpoolp512r1SatMem_heldT
    | exact Region.disjoint_of_sep (by decide)
    | rfl
    | decide

theorem implies :
    pkX86_64.Implies (Spec.EcKey.BrainpoolP512r1.inst.publicKeyContract (X86_64.abi.withConsts brainpoolp512r1S.combConsts)) where
  pre s h := by
    sig_pre [Spec.EcKey.BrainpoolP512r1.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.BrainpoolP512r1.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, bp512_combConsts, Abi.withConsts, bp512_constRegions, Abi.constsHeld, stackBelow] at h
    obtain ⟨hd, hheld, hheldT, hfit, hdw, hdr, hfitT, hdwT, hdrT, -, -, ht, hw, h1, h2, h3, r1, -, r3, f0, -, f2⟩ := h
    refine ⟨?_, hw, h2, h1, h3, r1, r3, f0, f2, ⟨?_, ?_⟩⟩
    · rw [← List.take_append_drop (s.rd.length - 2) s.rd, ht, hd, bp512_combConsts, bp512_constRegions]
    · rw [bp512_combConsts]
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hheld
      · exact hheldT
    · rw [bp512_combConsts, bp512_constRegions]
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
    sig_post [Spec.EcKey.BrainpoolP512r1.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.BrainpoolP512r1.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, bp512_combConsts, Abi.withConsts, pkX86_64, pk]
    simp only [pkX86_64, pk, Spec.BrainpoolP512r1.curve] at h
    revert h
    generalize Spec.EcKey.publicKey _ _ = q
    rcases q with _ | _ | ⟨x, y⟩ <;> exact id
  pub s₁ s₂ _ _ h := by
    sig_pub [Spec.EcKey.BrainpoolP512r1.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.BrainpoolP512r1.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, bp512_combConsts, Abi.withConsts] at h
    obtain ⟨h0, hs, hsT, h1, h2, h3⟩ := h
    exact ⟨h0, h1, h2, h3, hs, hsT⟩
  sat := ⟨satState, sat_spec⟩

/-- The contract with 16 bytes of stack, for the calls' return addresses. -/
theorem implies16 :
    pkX86_64.Implies (Spec.EcKey.BrainpoolP512r1.inst.publicKeyContract (X86_64.abi.withConsts brainpoolp512r1S.combConsts) 16) :=
  implies.stack16 ⟨satState, sat_spec16⟩

/-- The output is apart from the calls' return addresses. -/
theorem pk_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Spec.EcKey.BrainpoolP512r1.inst.publicKeyContract (X86_64.abi.withConsts brainpoolp512r1S.combConsts) 16).pre s)
    (hp : pkX86_64.post s b) : pkX86_64.post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  obtain ⟨-, hwr, -⟩ := implies16.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre_consts (d := 1) hs) (p := s.gpr .rdi) (n := 129)
    (by rw [hwr]; simp) (by decide)
  simpa only [pkX86_64, State.patch_gpr, EcKey.bytesAt_patch hb] using hp

theorem pkS_checks : publicKeyBrainpoolP512r1S.InlineOkNB 2 bSp = true := by lit_decide

theorem pkS_inlineOk : publicKeyBrainpoolP512r1S.InlineOkN 2 = true := Code.inlineOkN_of_B pkS_checks

theorem pk_verified (hL : Weierstrass.Law Spec.BrainpoolP512r1.curve) (hI : Weierstrass.X86_64.InvSounds) :
    Verified X86_64.target publicKeyBrainpoolP512r1S
      (Spec.EcKey.BrainpoolP512r1.inst.publicKeyContract (X86_64.abi.withConsts brainpoolp512r1S.combConsts) 16) :=
  Verified.outlined pk_inlineOk pkS_inlineOk (Proof.BrainpoolP512r1.X86_64.Shared.same publicKeyBrainpoolP512r1) (by decide)
    (pk_x86 hL hI) pk_ct implies16
    (fun _ h => Sig.clearN_of_pre_consts (d := 1) h) pk_patch
    fun _ _ _ _ h => Sig.rsp_of_pub (pub_consts.mp h).1

/-! ## Without secret residue -/



theorem publicKey_codeSp : (publicKeyBrainpoolP512r1S).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.spSafe_of_bits rfl (Code.allInstrs_of_inlineOkNB pkS_checks)

/-- `vg_ec_brainpoolp512r1_public_key` as emitted (`Impl.EcKey.X86_64.Fn.publicKeyBrainpoolP512r1`), its cleanup included, meets its contract in
constant time and returns without secret residue. -/
theorem publicKey_scrubbed.body (hL : Weierstrass.Law Spec.BrainpoolP512r1.curve) (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyBrainpoolP512r1.body
      (Spec.EcKey.BrainpoolP512r1.publicKeyApi.contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.brainpoolp512r1S.combConsts) 16) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.BrainpoolP512r1.publicKeyApi)
    { code := publicKeyBrainpoolP512r1S
      stack := 16
      verified := pk_verified hL hI
      spSafe := publicKey_codeSp } .sse (EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.BrainpoolP512r1.inst 16 Impl.Ecdsa.X86_64.brainpoolp512r1S.combConsts)

/-- `publicKey_scrubbed.body` in a frame with a record. -/
theorem publicKey_scrubbed (hL : Weierstrass.Law Spec.BrainpoolP512r1.curve) (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyBrainpoolP512r1 (Spec.EcKey.BrainpoolP512r1.publicKeyApi.contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.brainpoolp512r1S.combConsts) (16 + 16)) 32 :=
  X86_64.Scrub.framed_scrubKs (c := publicKeyBrainpoolP512r1S) (n := 16) (publicKey_scrubbed.body hL hI)
    ((EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.BrainpoolP512r1.inst 16 Impl.Ecdsa.X86_64.brainpoolp512r1S.combConsts)) (publicKey_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (VG.X86_64.tablesOk_two (by decide) brainpoolp512r1W_length brainpoolp512r1TW_length (by decide)) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem publicKey_spSafe : Impl.EcKey.X86_64.Fn.publicKeyBrainpoolP512r1.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.EcKey.X86_64.Fn.publicKeyBrainpoolP512r1
  refine VG.X86_64.Scrub.framed_spSafe ?_
  unfold Impl.EcKey.X86_64.Fn.publicKeyBrainpoolP512r1.body
  exact X86_64.Scrub.scrubKs_spSafe publicKey_codeSp

end VG.Proof.EcKey.X86_64.BrainpoolP512r1
