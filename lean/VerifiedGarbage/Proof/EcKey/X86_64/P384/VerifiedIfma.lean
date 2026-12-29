module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.P384.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
meta import VerifiedGarbage.Proof.P384.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Ecdh.X86_64.P384.Comb
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedIfma
import VerifiedGarbage.Proof.EcKey.X86_64.P384.VerifiedAdx
import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.EcKey.X86_64.P384.LitIfma
public import VerifiedGarbage.Impl.EcKey.P384.X86_64.Ifma
public import VerifiedGarbage.Proof.EcKey.X86_64.P384.Verified
import VerifiedGarbage.Proof.Framework.LitShare
public import VerifiedGarbage.Proof.EcKey.X86_64.Main
import VerifiedGarbage.Proof.EcKey.X86_64.P384.Lit
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitIfma
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.EcKey.X86_64.P384.LitIfma
meta import VerifiedGarbage.Proof.EcKey.X86_64.P384.Verified
meta import VerifiedGarbage.Impl.EcKey.P384.X86_64.Ifma
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.EcKey.X86_64.Main
meta import VerifiedGarbage.Proof.EcKey.X86_64.P384.Lit
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitIfma
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase

/-!
# P-384 public keys on x86-64 with AVX512_IFMA: `Verified`

As `VerifiedAdx.lean`, with `[d]G` by the comb in vectors.
-/

@[expose] public section

namespace VG.Proof.EcKey.X86_64.P384

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.EcKey.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P384

section
open Spec.Weierstrass Spec.EcKey

/-- The regions of the tables, `8 · 6144` bytes, and of the constants, `8 · 69`, at the statics' addresses. -/
theorem p384xs_constRegions (f : String → BitVec 64) :
    Abi.constRegions f [("VG_P384_HCOMB64", p384x8W), ("VG_P384_COMB_IFMA", p384cW)] =
      [⟨f "VG_P384_HCOMB64", 49152⟩, ⟨f "VG_P384_COMB_IFMA", 552⟩] := by
  simp only [Abi.constRegions_cons, Abi.constRegions_nil, p384x8W_length, p384cW_length]

def pkX86_64S8 : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 97⟩
    let d : Region := ⟨s.gpr .rsi, 48⟩
    let scratch : Region := ⟨s.gpr .rdx, 6784⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, ⟨s.syms "VG_P384_HCOMB64", 8 * p384x8W.length⟩, ⟨s.syms "VG_P384_COMB_IFMA", 8 * p384cW.length⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧ d.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 97 ≤ 2 ^ 64 ∧ (s.gpr .rdx).toNat + 6784 ≤ 2 ^ 64 ∧ TblHeld8 s [out, scratch, ret]
  post s s' :=
    match pk s.mem (s.gpr .rsi) with
    | some (.affine x y) => (s'.gpr .rax).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .rdi) 97 = encodePoint (.affine x y)
    | _ => (s'.gpr .rax).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .rdi) 97 = List.replicate 97 0
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.syms "VG_P384_HCOMB64" = s₂.syms "VG_P384_HCOMB64" ∧
    s₁.syms "VG_P384_COMB_IFMA" = s₂.syms "VG_P384_COMB_IFMA"

/-- A state satisfying the precondition. -/
def satState8 : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x8000
    | .rsp => 0x20000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := satMem8
  rd := [⟨0x2000, 48⟩, ⟨0x100000, 49152⟩, ⟨0x200000, 552⟩]
  wr := [⟨0x1000, 97⟩, ⟨0x8000, 6784⟩]
  syms n := if n = "VG_P384_COMB_IFMA" then 0x200000 else 0x100000

/-- The shared contract's precondition, from its facts. -/
theorem spec_pre8 {s : State}
    (hrd : s.rd = [⟨s.gpr .rsi, 48⟩, ⟨s.syms "VG_P384_HCOMB64", 8 * p384x8W.length⟩,
      ⟨s.syms "VG_P384_COMB_IFMA", 8 * p384cW.length⟩])
    (hw : s.wr = [⟨s.gpr .rdi, 97⟩, ⟨s.gpr .rdx, 6784⟩])
    (h1 : Region.Disjoint ⟨s.gpr .rdi, 97⟩ ⟨s.gpr .rsi, 48⟩)
    (h2 : Region.Disjoint ⟨s.gpr .rdi, 97⟩ ⟨s.gpr .rdx, 6784⟩)
    (h3 : Region.Disjoint ⟨s.gpr .rsi, 48⟩ ⟨s.gpr .rdx, 6784⟩)
    (r1 : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rdi, 97⟩) (r2 : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rsi, 48⟩)
    (r3 : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rdx, 6784⟩)
    (f0 : (s.gpr .rdi).toNat + 97 ≤ 2 ^ 64) (f1 : (s.gpr .rsi).toNat + 48 ≤ 2 ^ 64)
    (f2 : (s.gpr .rdx).toNat + 6784 ≤ 2 ^ 64)
    (ht : TblHeld8 s [⟨s.gpr .rdi, 97⟩, ⟨s.gpr .rdx, 6784⟩, ⟨s.gpr .rsp, 8⟩])
    (hal : (s.syms "VG_P384_HCOMB64").toNat % 64 = 0) (halC : (s.syms "VG_P384_COMB_IFMA").toNat % 64 = 0) :
    (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384xs.combConsts) (words := Spec.EcKey.P384.midScratchWords)).pre s := by
  sig_pre [Spec.EcKey.P384.inst, Spec.EcKey.Instance.publicKeyContract,
    Spec.EcKey.Instance.publicKeySig, Spec.P384.curve, Spec.EcKey.P384.midScratchWords, X86_64.abi,
    X86_64.argRegs, p384xs_combConsts, Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow]
  obtain ⟨⟨held, heldC⟩, ⟨fit, hdw⟩, fitC, hdwC⟩ := ht
  exact ⟨by rw [hrd]; rfl, held, heldC, fit, by rw [hw]; exact fun r hr => hdw r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h]),
    hdw _ (by simp), fitC, by rw [hw]; exact fun r hr => hdwC r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h]),
    hdwC _ (by simp), hal, halC, by rw [hrd]; rfl, hw, h1, h2, h3, r1, r2, r3, f0, f1, f2⟩

theorem sat_spec8 : (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384xs.combConsts) (words := Spec.EcKey.P384.midScratchWords)).pre
    satState8 := by
  have hl := p384x8W_length
  have hlC := p384cW_length
  have heldC : ∀ i < p384cW.length, satState8.mem.readW (satState8.syms "VG_P384_COMB_IFMA" +
      BitVec.ofNat 64 (8 * i)) 64 = p384cW.getD i 0 := satMem8_heldC
  have held : ∀ i < p384x8W.length, satState8.mem.readW (satState8.syms "VG_P384_HCOMB64" +
      BitVec.ofNat 64 (8 * i)) 64 = p384x8W.getD i 0 := satMem8_held
  refine spec_pre8 (by rw [hl, hlC]; rfl) rfl (Region.disjoint_of_sep (by decide))
    (Region.disjoint_of_sep (by decide)) (Region.disjoint_of_sep (by decide))
    (Region.disjoint_of_sep (by decide)) (Region.disjoint_of_sep (by decide))
    (Region.disjoint_of_sep (by decide)) (by decide) (by decide) (by decide) ⟨⟨held, heldC⟩, ⟨?_, ?_⟩, ?_, ?_⟩ (by decide) (by decide)
  all_goals first
    | (rw [hl]; decide)
    | (rw [hlC]; decide)
    | (rw [hl]; simp only [List.mem_cons, List.not_mem_nil, or_false]
       rintro r (rfl | rfl | rfl) <;> exact Region.disjoint_of_sep (by decide))
    | (rw [hlC]; simp only [List.mem_cons, List.not_mem_nil, or_false]
       rintro r (rfl | rfl | rfl) <;> exact Region.disjoint_of_sep (by decide))

theorem implies8 :
    pkX86_64S8.Implies (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384xs.combConsts) (words := Spec.EcKey.P384.midScratchWords)) where
  pre s h := by
    sig_pre [Spec.EcKey.P384.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.P384.curve, Spec.EcKey.P384.midScratchWords, X86_64.abi,
      X86_64.argRegs, p384xs_combConsts, Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow] at h
    obtain ⟨hd, hheld, hheldC, hfit, hdw, hdr, hfitC, hdwC, hdrC, -, -, ht, hw, h1, h2, h3, r1, -, r3, f0, -, f2⟩ := h
    refine ⟨?_, hw, h2, h1, h3, r1, r3, f0, f2, ⟨hheld, hheldC⟩, ⟨hfit, fun r hr => ?_⟩, hfitC, fun r hr => ?_⟩
    · rw [← List.take_append_drop (s.rd.length - 2) s.rd, ht, hd]; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hdw _ (by rw [hw]; simp)
      · exact hdw _ (by rw [hw]; simp)
      · exact hdr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hdwC _ (by rw [hw]; simp)
      · exact hdwC _ (by rw [hw]; simp)
      · exact hdrC
  post := by
    intro s s' _ h
    sig_post [Spec.EcKey.P384.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.P384.curve, Spec.EcKey.P384.midScratchWords, X86_64.abi,
      X86_64.argRegs, p384xs_combConsts, Abi.withConsts, pkX86_64S8, pk]
    simp only [pkX86_64S8, pk, Spec.P384.curve] at h
    revert h
    generalize publicKey _ _ = q
    rcases q with _ | _ | ⟨x, y⟩ <;> exact id
  pub s₁ s₂ _ _ h := by
    sig_pub [Spec.EcKey.P384.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.P384.curve, Spec.EcKey.P384.midScratchWords, X86_64.abi,
      X86_64.argRegs, p384xs_combConsts, Abi.withConsts] at h
    obtain ⟨h0, hs, hsC, h1, h2, h3⟩ := h
    exact ⟨h0, h1, h2, h3, hs, hsC⟩
  sat := ⟨satState8, sat_spec8⟩

theorem sat_spec24_8 :
    (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384xs.combConsts) 24 Spec.EcKey.P384.midScratchWords).pre satState8 := by
  have held : ∀ i < p384x8W.length, satState8.mem.readW (satState8.syms "VG_P384_HCOMB64" +
      BitVec.ofNat 64 (8 * i)) 64 = p384x8W.getD i 0 := satMem8_held
  have heldC : ∀ i < p384cW.length, satState8.mem.readW (satState8.syms "VG_P384_COMB_IFMA" +
      BitVec.ofNat 64 (8 * i)) 64 = p384cW.getD i 0 := satMem8_heldC
  sig_pre [Spec.EcKey.P384.inst, Spec.EcKey.Instance.publicKeyContract,
    Spec.EcKey.Instance.publicKeySig, Spec.P384.curve, Spec.EcKey.P384.midScratchWords, X86_64.abi,
    X86_64.argRegs, p384xs_combConsts, Abi.withConsts, p384xs_constRegions, Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals first | exact Region.disjoint_of_sep (by decide) | rfl | exact held | exact heldC | decide

/-- The contract with 24 bytes of stack, for the calls' return addresses
(nested three deep). -/
theorem implies24_8 :
    pkX86_64S8.Implies (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384xs.combConsts) 24 Spec.EcKey.P384.midScratchWords) :=
  Proof.Ecdh.X86_64.P384.implies_stackSC implies8 ⟨satState8, sat_spec24_8⟩

/-- The output is apart from the calls' return addresses. -/
theorem pk_patch8 (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384xs.combConsts) 24 Spec.EcKey.P384.midScratchWords).pre s)
    (hp : pkX86_64S8.post s b) : pkX86_64S8.post s (b.patch (holeN (s.gpr .rsp) 3) hv u) := by
  obtain ⟨-, hwr, -⟩ := implies24_8.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre_consts (d := 2) hs) (p := s.gpr .rdi) (n := 97)
    (by rw [hwr]; simp) (by decide)
  simpa only [pkX86_64S8, State.patch_gpr, EcKey.bytesAt_patch hb] using hp

end

/-- `publicKeyP384Ifma` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its checks of every instruction evaluate
(`Proof/Weierstrass/X86_64/CodeErase.lean`). -/
def publicKeyP384IfmaErased : Prog isa := Code.erase publicKeyP384Ifma

materialize_shared publicKeyP384IfmaErased

/-- `InlineOkN`, calls nested three deep, checked once for every theorem that
needs it. -/
theorem pk_inlineOk_ifma : publicKeyP384Ifma.InlineOkN 3 = true := by lit_decide

theorem pk_inlineAll_ifma : (publicKeyP384Ifma.joinCallsTo "vg_inv_ifma_pass").inlineAll = publicKeyP p384xs mulBaseP384Ifma.inlineAll := by kernel_rfl

private theorem pk_parkP_ifma : pkParkP (publicKeyP384Ifma.joinCallsTo "vg_inv_ifma_pass").inlineAll = true := by lit_decide

private theorem pk_tailXP_ifma : pkTailXP (publicKeyP384Ifma.joinCallsTo "vg_inv_ifma_pass").inlineAll = true := by lit_decide

theorem pre_of_xs {s : State} (h : pkX86_64S8.pre s) : PkPre p384xs s 6784 := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, h8, h9, ht⟩ := h
  exact ⟨by rw [h1, p384xs_combConsts, show p384xs.C.len = 48 from rfl]; simp only [Abi.constRegions_cons,
    Abi.constRegions_nil, List.cons_append, List.nil_append], h2, h3, h4, h5, h8, h9,
    ht.tbls fun r hr => by rw [h2] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h]⟩

theorem post_of_xs {s s' : State} (h : PkPost p384xs s s') : pkX86_64S8.post s s' := by
  unfold PkPost at h
  dsimp only [pkX86_64S8, pkX86_64]
  revert h
  generalize hq : pk s.mem (s.gpr .rsi) = q
  rw [show Spec.EcKey.publicKey p384xs.C (dk p384xs s) = pk s.mem (s.gpr .rsi) from rfl, hq]
  rcases q with _ | _ | ⟨x, y⟩ <;> exact id

theorem pk_x86_ifma (hL : Weierstrass.Law Spec.P384.curve) (_hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) (s : State) (hs : pkX86_64S8.pre s) :
    ∃ t s', Exec isa publicKeyP384Ifma.inlineAll s t s' ∧ abiPreserved s s' ∧ pkX86_64S8.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := publicKey_okV (p384xs_ok hI hII).toBaseCfgOk hL (mulBaseIfma_gMul hI hII hL)
    (by have h := pk_parkP_ifma; rw [pk_inlineAll_ifma] at h; exact h)
    (by have h := pk_tailXP_ifma; rw [pk_inlineAll_ifma] at h; exact h) (pre_of_xs hs)
  replace he := SameRuns.of_joinCallsTo pk_inlineAll_ifma _ _ _ he
  have hsp := Code.clobbers_rsp_of_inlineOkN pk_inlineOk_ifma
  have F := (Exec.regions he (Code.noCalls_inlineAll pk_inlineOk_ifma)).2.2
  obtain ⟨-, hwr, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec (by
    refine Code.allInstrs_inlineAll ?_
    rw [← Code.allInstrs_mapBlocks (f := Instr.erase) fun i => by rw [loadsMxcsr_erase]]
    show publicKeyP384IfmaErased.allInstrs _ = true
    lit_decide) he
    ⟨fun r hr => ?_, ?_⟩, post_of_xs hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll (by
        rw [← Code.allInstrs_mapBlocks (f := Instr.erase) fun i => by rw [Taint.clobbers_erase]]
        show publicKeyP384IfmaErased.allInstrs _ = true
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

theorem pk_ct_ifma : ConstantTime isa pkX86_64S8.pre pkX86_64S8.pub publicKeyP384Ifma := by
  refine VG.Taint.constantTime (A := taintSym ["VG_P384_HCOMB64", "VG_P384_COMB_IFMA"]) (Taint.ofRegs [.rdi, .rsi, .rdx, .rsp]) ?_ (by taint_decide)
  exact fun _ _ _ _ ⟨h0, h1, h2, h3, hsy, hsyC⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h0, fun n hn => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · exact hsy
      · exact hsyC⟩

theorem pkS_checks_ifma : publicKeyP384IfmaS.InlineOkNB 3 bSp = true := by lit_decide

theorem pkS_inlineOk_ifma : publicKeyP384IfmaS.InlineOkN 3 = true := Code.inlineOkN_of_B pkS_checks_ifma

theorem pk_verified_ifma (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) :
    Verified X86_64.target publicKeyP384IfmaS
      (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384xs.combConsts) 24 Spec.EcKey.P384.midScratchWords) :=
  Verified.outlined pk_inlineOk_ifma pkS_inlineOk_ifma (Proof.P384.X86_64.Shared.same publicKeyP384Ifma)
    (by decide) (pk_x86_ifma hL hO hI hII) pk_ct_ifma implies24_8
    (fun _ h => Sig.clearN_of_pre_consts (d := 2) h) pk_patch8
    fun _ _ _ _ h => Sig.rsp_of_pub (pub_consts.mp h).1


theorem publicKeyIfma_codeSp : publicKeyP384IfmaS.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.spSafe_of_bits rfl (Code.allInstrs_of_inlineOkNB pkS_checks_ifma)

/-- `vg_ec_p384_public_key_ifma` as emitted (`Impl.EcKey.X86_64.Fn.publicKeyP384Ifma`), its cleanup included, meets its contract in
constant time and returns without secret residue. -/
theorem publicKeyIfma_scrubbed.body (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP384Ifma.body ((Spec.EcKey.P384.publicKeyApi Spec.EcKey.P384.midScratchWords).contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p384xs.combConsts) 24) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.P384.publicKeyApi Spec.EcKey.P384.midScratchWords)
    { code := publicKeyP384IfmaS
      stack := 24
      verified := pk_verified_ifma hL hO hI hII
      spSafe := publicKeyIfma_codeSp } .evex (EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P384.inst 24 Impl.Ecdsa.X86_64.p384xs.combConsts
        Spec.EcKey.P384.midScratchWords)

/-- `publicKeyIfma_scrubbed.body` in a frame record of Go's shape. -/
theorem publicKeyIfma_scrubbed (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP384Ifma
      ((Spec.EcKey.P384.publicKeyApi Spec.EcKey.P384.midScratchWords).contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p384xs.combConsts) (24 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := publicKeyP384IfmaS) (n := 24) (publicKeyIfma_scrubbed.body hL hO hI hII)
    ((EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P384.inst 24 Impl.Ecdsa.X86_64.p384xs.combConsts Spec.EcKey.P384.midScratchWords)) (publicKeyIfma_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (VG.X86_64.tablesOk_two (by decide) VG.Proof.Fe48.X86_64.P384.Comb8.words_len VG.Proof.Fe48.X86_64.P384Half.cwords_len (by decide)) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem publicKeyIfma_spSafe : Impl.EcKey.X86_64.Fn.publicKeyP384Ifma.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.EcKey.X86_64.Fn.publicKeyP384Ifma
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.EcKey.X86_64.Fn.publicKeyP384Ifma.body
  exact X86_64.Scrub.scrubKs_spSafe publicKeyIfma_codeSp

end VG.Proof.EcKey.X86_64.P384
