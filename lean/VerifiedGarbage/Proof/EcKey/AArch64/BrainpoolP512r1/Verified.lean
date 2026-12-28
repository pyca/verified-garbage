module

public import VerifiedGarbage.Proof.EcKey.AArch64.Scrub
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.EcKey.AArch64.Main
public import VerifiedGarbage.Proof.Ecdsa.AArch64.BrainpoolP512r1.Comb.Verified
import VerifiedGarbage.Proof.Ecdsa.AArch64.BrainpoolP512r1.Comb.Correct
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.BrainpoolP512r1.Comb.Correct
import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
import VerifiedGarbage.Proof.EcKey.AArch64.BrainpoolP512r1.Lit
public import VerifiedGarbage.Impl.EcKey.BrainpoolP512r1.AArch64
meta import VerifiedGarbage.Proof.EcKey.AArch64.Main
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.BrainpoolP512r1.Comb.Verified
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
meta import VerifiedGarbage.Proof.EcKey.AArch64.BrainpoolP512r1.Lit
meta import VerifiedGarbage.Impl.EcKey.BrainpoolP512r1.AArch64
public import VerifiedGarbage.Spec.EcKey.BrainpoolP512r1
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.EcKey.Local
import VerifiedGarbage.Proof.Framework.GetElem
meta import VerifiedGarbage.Spec.EcKey.BrainpoolP512r1
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce

/-! ### `EcKey.AArch64.BrainpoolP512r1.Contract`, which only this module used -/

section

/-!
# brainpoolP512r1 public keys on AArch64: the contract the proof is written against

The facts of `Spec.EcKey.BrainpoolP512r1.inst.publicKeyContract` for AArch64, under the
calling convention with the comb's tables (`Abi.withConsts combCfg.combConsts`),
by name: `vg_ec_brainpoolp512r1_public_key(out = x0, d = x1, scratch = x2)`, the result
in `w0`, and the tables at the address of the static `combCfg.tsym`.
-/

@[expose] public section

namespace VG.Proof.EcKey.AArch64.BrainpoolP512r1

open VG VG.AArch64 Spec.Weierstrass Spec.EcKey
open VG.Impl.Ecdsa.AArch64.BrainpoolP512r1 (combCfg)
open VG.Proof.Ecdsa.AArch64.BrainpoolP512r1.Comb (TblHeld combCfg_combWords_length satMem satMem_held)

theorem combCfg_combConsts : combCfg.combConsts = [(combCfg.tsym, combCfg.combWords)] := rfl

/-- The public key of the private key at `d`, as the specification computes it. -/
abbrev pk (m : Mem) (d : Addr) : Option (Point Spec.BrainpoolP512r1.curve) :=
  publicKey Spec.BrainpoolP512r1.curve (ofBytes (bytesAt m d 64))

def pkAArch64 : Contract AArch64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .x0, 129⟩
    let d : Region := ⟨s.gpr .x1, 64⟩
    let scratch : Region := ⟨s.gpr .x2, 8192⟩
    s.rd = [d, ⟨s.syms combCfg.tsym, 8 * combCfg.combWords.length⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧ d.Disjoint scratch ∧
      (s.gpr .x0).toNat + 129 ≤ 2 ^ 64 ∧ (s.gpr .x2).toNat + 8192 ≤ 2 ^ 64 ∧ TblHeld s [out, scratch]
  post s s' :=
    match pk s.mem (s.gpr .x1) with
    | some (.affine x y) => (s'.gpr .x0).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .x0) 129 = encodePoint (.affine x y)
    | _ => (s'.gpr .x0).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .x0) 129 = List.replicate 129 0
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧
    s₁.sp = s₂.sp ∧ s₁.syms combCfg.tsym = s₂.syms combCfg.tsym

/-- The shared contract's precondition, from its facts. -/
theorem spec_pre {s : State}
    (hrd : s.rd = [⟨s.gpr .x1, 64⟩, ⟨s.syms combCfg.tsym, 8 * combCfg.combWords.length⟩])
    (hw : s.wr = [⟨s.gpr .x0, 129⟩, ⟨s.gpr .x2, 8192⟩])
    (h1 : Region.Disjoint ⟨s.gpr .x0, 129⟩ ⟨s.gpr .x1, 64⟩)
    (h2 : Region.Disjoint ⟨s.gpr .x0, 129⟩ ⟨s.gpr .x2, 8192⟩)
    (h3 : Region.Disjoint ⟨s.gpr .x1, 64⟩ ⟨s.gpr .x2, 8192⟩)
    (f0 : (s.gpr .x0).toNat + 129 ≤ 2 ^ 64) (f1 : (s.gpr .x1).toNat + 64 ≤ 2 ^ 64)
    (f2 : (s.gpr .x2).toNat + 8192 ≤ 2 ^ 64) (ht : TblHeld s [⟨s.gpr .x0, 129⟩, ⟨s.gpr .x2, 8192⟩])
    (hal : (s.syms combCfg.tsym).toNat % 64 = 0) :
    (Spec.EcKey.BrainpoolP512r1.inst.publicKeyContract (AArch64.abi.withConsts combCfg.combConsts)).pre s := by
  sig_pre [Spec.EcKey.BrainpoolP512r1.inst, Spec.EcKey.Instance.publicKeyContract,
    Spec.EcKey.Instance.publicKeySig, Spec.BrainpoolP512r1.curve, Spec.EcKey.scratchWords, AArch64.abi,
    AArch64.argRegs, combCfg_combConsts, Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow]
  obtain ⟨held, fit, hdw⟩ := ht
  exact ⟨by rw [hrd]; rfl, held, fit, by rw [hw]; exact hdw, hal, by rw [hrd]; rfl, hw, h1, h2, h3, f0, f1, f2⟩

/-- A state satisfying the precondition: the tables at `0x100000`. -/
def satState : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 0x8000 | _ => 0
  sp := 0x20000
  mem := satMem
  rd := [⟨0x2000, 64⟩, ⟨0x100000, 173056⟩]
  wr := [⟨0x1000, 129⟩, ⟨0x8000, 8192⟩]
  syms _ := 0x100000

theorem sat_spec :
    (Spec.EcKey.BrainpoolP512r1.inst.publicKeyContract (AArch64.abi.withConsts combCfg.combConsts)).pre satState := by
  have hl := combCfg_combWords_length
  have held : ∀ i < combCfg.combWords.length, satState.mem.readW (satState.syms combCfg.tsym +
      BitVec.ofNat 64 (8 * i)) 64 = combCfg.combWords.getD i 0 := satMem_held
  refine spec_pre (by rw [hl]; rfl) rfl (Region.disjoint_of_sep (by decide))
    (Region.disjoint_of_sep (by decide)) (Region.disjoint_of_sep (by decide)) (by decide) (by decide)
    (by decide) ⟨held, ?_, ?_⟩ (by decide)
  all_goals rw [hl]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact Region.disjoint_of_sep (by decide)

theorem implies : pkAArch64.Implies
    (Spec.EcKey.BrainpoolP512r1.inst.publicKeyContract (AArch64.abi.withConsts combCfg.combConsts)) where
  pre s h := by
    sig_pre [Spec.EcKey.BrainpoolP512r1.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.BrainpoolP512r1.curve, Spec.EcKey.scratchWords, AArch64.abi,
      AArch64.argRegs, combCfg_combConsts, Abi.withConsts, Abi.constRegions, Abi.constsHeld,
      stackBelow] at h
    obtain ⟨hd, hheld, hfit, hdw, -, ht, hw, h1, h2, h3, h4, -, h5⟩ := h
    refine ⟨?_, hw, h2, h1, h3, h4, h5, hheld, hfit, by rw [hw] at hdw; exact hdw⟩
    rw [← List.take_append_drop (s.rd.length - 1) s.rd, ht, hd]; rfl
  post := by
    intro s s' _ h
    sig_post [Spec.EcKey.BrainpoolP512r1.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.BrainpoolP512r1.curve, Spec.EcKey.scratchWords, AArch64.abi,
      AArch64.argRegs, combCfg_combConsts, Abi.withConsts, pkAArch64, pk]
    simp only [pkAArch64, pk, Spec.BrainpoolP512r1.curve] at h
    revert h
    generalize publicKey _ _ = q
    rcases q with _ | _ | ⟨x, y⟩ <;> exact id
  pub s₁ s₂ _ _ h := by
    sig_pub [Spec.EcKey.BrainpoolP512r1.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.BrainpoolP512r1.curve, Spec.EcKey.scratchWords, AArch64.abi,
      AArch64.argRegs, combCfg_combConsts, Abi.withConsts] at h
    obtain ⟨hsp, hsy, h0, h1, h2⟩ := h
    exact ⟨h0, h1, h2, hsp, hsy⟩
  sat := ⟨satState, sat_spec⟩

end VG.Proof.EcKey.AArch64.BrainpoolP512r1

end

end

/-!
# brainpoolP512r1 public keys on AArch64: `Verified`

brainpoolP512r1 is a curve the proof supports (`cfg_ok`, given the inversions' soundness `InvSounds`, and `Law` for its group
law, which the registration file supplies: `Proof.BrainpoolP512r1.AArch64.hasLaw`), so `publicKey_ok`
gives the contract's postcondition; `x19`–`x25` are restored, and no
instruction writes the other callee-saved registers, `sp` or a SIMD register
(`abiPreserved_of`). Constant time by taint tracking: the only branches are on
loop counters, and every address is an argument plus a constant or a counter.
-/

@[expose] public section

namespace VG.Proof.EcKey.AArch64.BrainpoolP512r1

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.EcKey.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdsa.AArch64.BrainpoolP512r1.Comb
open VG.Impl.Ecdsa.AArch64.BrainpoolP512r1 (combCfg combG)

theorem pre_of {s : State} (h : pkAArch64.pre s) : PkPre combCfg s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, held, fit, hdw⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, ⟨by rw [h1]; simp, held, fit, hdw _ (.tail _ (.head _))⟩⟩

theorem post_of {s s' : State} (h : PkPost combCfg s s') : pkAArch64.post s s' := by
  unfold PkPost at h
  dsimp only [pkAArch64]
  revert h
  generalize hq : pk s.mem (s.gpr .x1) = q
  rw [show Spec.EcKey.publicKey combCfg.C (dk combCfg s) = pk s.mem (s.gpr .x1) from rfl, hq]
  rcases q with _ | _ | ⟨x, y⟩ <;> exact id

theorem pk_a64 (hL : Weierstrass.Law Spec.BrainpoolP512r1.curve) (hI : Weierstrass.AArch64.InvSounds)
    (s : State)
    (hs : pkAArch64.pre s) :
    ∃ t s', Exec isa publicKeyBrainpoolP512r1 s t s' ∧ abiPreserved s s' ∧ pkAArch64.post s s' := by
  -- In steps: elaborated in one term, the unifier would compare brainpoolP512r1's
  -- terms before the literals' facts are known.
  have ha : abiK publicKeyBrainpoolP512r1 = true := by lit_decide
  obtain ⟨t, s', he, hsv, hpost⟩ := publicKeyWith_ok (cfg_ok hI) hL _
    (correctG hL hI) (pre_of hs)
  exact ⟨t, s', he, abiPreserved_ofK he ha hsv, post_of hpost⟩

theorem pk_ct : ConstantTime isa pkAArch64.pre pkAArch64.pub publicKeyBrainpoolP512r1 :=
  VG.Taint.constantTime (A := taintS [combCfg.tsym]) (Taint.ofRegs [.x0, .x1, .x2])
    (fun _ _ _ _ ⟨h0, h1, h2, hsp, hsy⟩ => ⟨⟨hsp, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2⟩, fun n hn => by
      simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩) (by taint_decide)

theorem pk_verified (hL : Weierstrass.Law Spec.BrainpoolP512r1.curve) (hI : Weierstrass.AArch64.InvSounds) :
    Verified AArch64.target publicKeyBrainpoolP512r1
      (Spec.EcKey.BrainpoolP512r1.inst.publicKeyContract (AArch64.abi.withConsts combCfg.combConsts)) :=
  Verified.of_correct (pk_a64 hL hI) pk_ct implies

/-- `pk_scrubbed`, before the function is put in its frame. -/
theorem pk_scrubbed.body (hL : Weierstrass.Law Spec.BrainpoolP512r1.curve) (hI : Weierstrass.AArch64.InvSounds) :
    VerifiedScrubbed AArch64.target Impl.EcKey.AArch64.Fn.publicKeyBrainpoolP512r1.body
      (Spec.EcKey.BrainpoolP512r1.inst.publicKeyContract (AArch64.abi.withConsts combCfg.combConsts)) 32 :=
  AArch64.Scrub.verifiedScrubbedAllC (api := Spec.EcKey.BrainpoolP512r1.publicKeyApi)
    { code := publicKeyBrainpoolP512r1, verified := pk_verified hL hI } _
    (Proof.EcKey.AArch64.Scrub.publicKeyOk_consts _ _ _) (by dsimp only; lit_decide)

/-- `vg_ec_brainpoolp512r1_public_key` as it is emitted, its cleanup included
(`Impl.EcKey.AArch64.Fn.publicKeyBrainpoolP512r1`), meets its contract in constant time and
returns without secret residue. -/
theorem pk_scrubbed (hL : Weierstrass.Law Spec.BrainpoolP512r1.curve) (hI : Weierstrass.AArch64.InvSounds) :
    VerifiedScrubbed AArch64.target Impl.EcKey.AArch64.Fn.publicKeyBrainpoolP512r1
      (Spec.EcKey.BrainpoolP512r1.inst.publicKeyContract (AArch64.abi.withConsts combCfg.combConsts) (16 * 1 + 16)) 32 :=
  AArch64.framed_recorded (d := 1) (K := fun n => Spec.EcKey.BrainpoolP512r1.inst.publicKeyContract (AArch64.abi.withConsts combCfg.combConsts) n)
    (.withConsts .abi _) (.withConsts .abi _) (Proof.EcKey.publicKey_local Spec.EcKey.BrainpoolP512r1.inst _)
    (pk_scrubbed.body hL hI) (by lit_decide) (by decide)
    (AArch64.sat_constsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (AArch64.tablesOk_one combCfg_combWords_length (by decide)) trivial)

end VG.Proof.EcKey.AArch64.BrainpoolP512r1
