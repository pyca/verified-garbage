module

import VerifiedGarbage.Proof.Framework.TaintShare
meta import VerifiedGarbage.Proof.Framework.TaintShare
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.P384.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
meta import VerifiedGarbage.Proof.P384.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.X86_64.TaintBound
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintBound
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.EcKey.X86_64.Main
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.EcKey.X86_64.P384.Lit
public import VerifiedGarbage.Impl.EcKey.P384.X86_64
import Batteries.Data.List.Lemmas
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.EcKey.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.EcKey.X86_64.P384.Lit
meta import VerifiedGarbage.Impl.EcKey.P384.X86_64
meta import Batteries.Data.List.Lemmas
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Spec.EcKey.P384
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Spec.EcKey.P384
meta import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.Proof.Framework.Contract

/-! ### `EcKey.X86_64.P384.Contract`, which this module and modules that import it used -/

section

/-!
# P-384 public keys on x86-64: the contract the proof is written against

The facts of `Spec.EcKey.P384.inst.publicKeyContract` for x86-64, under the
calling convention with the comb's tables (`Abi.withConsts p384.combConsts`),
by name: `vg_ec_p384_public_key(out = rdi, d = rsi, scratch = rdx)`, the
result in `eax`, and the tables at the address of the static
`VG_P384_COMB`.
-/

@[expose] public section

namespace VG.Proof.EcKey.X86_64.P384

open VG VG.X86_64 Spec.Weierstrass Spec.EcKey
open VG.Impl.Ecdsa.X86_64 (p384 p384s)
open VG.Proof.Ecdsa.X86_64.P384 (TblHeld p384W p384W_length p384_combConsts satMem satMem_held
  TblHeldS p384sW p384sW_length p384s_combConsts satMemS satMemS_held)

/-- The public key of the private key at `d`, as the specification computes it. -/
abbrev pk (m : Mem) (d : Addr) : Option (Point Spec.P384.curve) :=
  publicKey Spec.P384.curve (ofBytes (bytesAt m d 48))

def pkX86_64 : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 97⟩
    let d : Region := ⟨s.gpr .rsi, 48⟩
    let scratch : Region := ⟨s.gpr .rdx, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, ⟨s.syms "VG_P384_COMB", 8 * p384W.length⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧ d.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 97 ≤ 2 ^ 64 ∧ (s.gpr .rdx).toNat + 8192 ≤ 2 ^ 64 ∧ TblHeld s [out, scratch, ret]
  post s s' :=
    match pk s.mem (s.gpr .rsi) with
    | some (.affine x y) => (s'.gpr .rax).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .rdi) 97 = encodePoint (.affine x y)
    | _ => (s'.gpr .rax).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .rdi) 97 = List.replicate 97 0
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.syms "VG_P384_COMB" = s₂.syms "VG_P384_COMB"

/-- A state satisfying the precondition. -/
def satState : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x8000
    | .rsp => 0x20000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := satMem
  rd := [⟨0x2000, 48⟩, ⟨0x100000, 337920⟩]
  wr := [⟨0x1000, 97⟩, ⟨0x8000, 8192⟩]
  syms _ := 0x100000

/-- The shared contract's precondition, from its facts. -/
theorem spec_pre {s : State}
    (hrd : s.rd = [⟨s.gpr .rsi, 48⟩, ⟨s.syms "VG_P384_COMB", 8 * p384W.length⟩])
    (hw : s.wr = [⟨s.gpr .rdi, 97⟩, ⟨s.gpr .rdx, 8192⟩])
    (h1 : Region.Disjoint ⟨s.gpr .rdi, 97⟩ ⟨s.gpr .rsi, 48⟩)
    (h2 : Region.Disjoint ⟨s.gpr .rdi, 97⟩ ⟨s.gpr .rdx, 8192⟩)
    (h3 : Region.Disjoint ⟨s.gpr .rsi, 48⟩ ⟨s.gpr .rdx, 8192⟩)
    (r1 : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rdi, 97⟩) (r2 : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rsi, 48⟩)
    (r3 : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rdx, 8192⟩)
    (f0 : (s.gpr .rdi).toNat + 97 ≤ 2 ^ 64) (f1 : (s.gpr .rsi).toNat + 48 ≤ 2 ^ 64)
    (f2 : (s.gpr .rdx).toNat + 8192 ≤ 2 ^ 64)
    (ht : TblHeld s [⟨s.gpr .rdi, 97⟩, ⟨s.gpr .rdx, 8192⟩, ⟨s.gpr .rsp, 8⟩])
    (hal : (s.syms "VG_P384_COMB").toNat % 64 = 0) :
    (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384.combConsts)).pre s := by
  sig_pre [Spec.EcKey.P384.inst, Spec.EcKey.Instance.publicKeyContract,
    Spec.EcKey.Instance.publicKeySig, Spec.P384.curve, Spec.EcKey.scratchWords, X86_64.abi,
    X86_64.argRegs, p384_combConsts, Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow]
  obtain ⟨held, fit, hdw⟩ := ht
  exact ⟨by rw [hrd]; rfl, held, fit, by rw [hw]; exact fun r hr => hdw r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h]),
    hdw _ (by simp), hal, by rw [hrd]; rfl, hw, h1, h2, h3, r1, r2, r3, f0, f1, f2⟩

theorem sat_spec : (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384.combConsts)).pre
    satState := by
  have hl := p384W_length
  have held : ∀ i < p384W.length, satState.mem.readW (satState.syms "VG_P384_COMB" +
      BitVec.ofNat 64 (8 * i)) 64 = p384W.getD i 0 := satMem_held
  refine spec_pre (by rw [hl]; rfl) rfl (Region.disjoint_of_sep (by decide))
    (Region.disjoint_of_sep (by decide)) (Region.disjoint_of_sep (by decide))
    (Region.disjoint_of_sep (by decide)) (Region.disjoint_of_sep (by decide))
    (Region.disjoint_of_sep (by decide)) (by decide) (by decide) (by decide) ⟨held, ?_, ?_⟩ (by decide)
  all_goals rw [hl]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact Region.disjoint_of_sep (by decide)

theorem implies :
    pkX86_64.Implies (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384.combConsts)) where
  pre s h := by
    sig_pre [Spec.EcKey.P384.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.P384.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, p384_combConsts, Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow] at h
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
    sig_post [Spec.EcKey.P384.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.P384.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, p384_combConsts, Abi.withConsts, pkX86_64, pk]
    simp only [pkX86_64, pk, Spec.P384.curve] at h
    revert h
    generalize publicKey _ _ = q
    rcases q with _ | _ | ⟨x, y⟩ <;> exact id
  pub s₁ s₂ _ _ h := by
    sig_pub [Spec.EcKey.P384.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.P384.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, p384_combConsts, Abi.withConsts] at h
    obtain ⟨h0, hs, h1, h2, h3⟩ := h
    exact ⟨h0, h1, h2, h3, hs⟩
  sat := ⟨satState, sat_spec⟩

/-! The contract with the signed comb's table at `VG_P384_HCOMB64` (`p384s`),
which `vg_ec_p384_public_key` runs. -/

def pkX86_64S : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 97⟩
    let d : Region := ⟨s.gpr .rsi, 48⟩
    let scratch : Region := ⟨s.gpr .rdx, 6784⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, ⟨s.syms "VG_P384_HCOMB64", 8 * p384sW.length⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧ d.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 97 ≤ 2 ^ 64 ∧ (s.gpr .rdx).toNat + 6784 ≤ 2 ^ 64 ∧ TblHeldS s [out, scratch, ret]
  post s s' :=
    match pk s.mem (s.gpr .rsi) with
    | some (.affine x y) => (s'.gpr .rax).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .rdi) 97 = encodePoint (.affine x y)
    | _ => (s'.gpr .rax).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .rdi) 97 = List.replicate 97 0
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.syms "VG_P384_HCOMB64" = s₂.syms "VG_P384_HCOMB64"

/-- A state satisfying the precondition. -/
def satStateS : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x8000
    | .rsp => 0x20000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := satMemS
  rd := [⟨0x2000, 48⟩, ⟨0x100000, 49152⟩]
  wr := [⟨0x1000, 97⟩, ⟨0x8000, 6784⟩]
  syms _ := 0x100000

/-- The shared contract's precondition, from its facts. -/
theorem spec_preS {s : State}
    (hrd : s.rd = [⟨s.gpr .rsi, 48⟩, ⟨s.syms "VG_P384_HCOMB64", 8 * p384sW.length⟩])
    (hw : s.wr = [⟨s.gpr .rdi, 97⟩, ⟨s.gpr .rdx, 6784⟩])
    (h1 : Region.Disjoint ⟨s.gpr .rdi, 97⟩ ⟨s.gpr .rsi, 48⟩)
    (h2 : Region.Disjoint ⟨s.gpr .rdi, 97⟩ ⟨s.gpr .rdx, 6784⟩)
    (h3 : Region.Disjoint ⟨s.gpr .rsi, 48⟩ ⟨s.gpr .rdx, 6784⟩)
    (r1 : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rdi, 97⟩) (r2 : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rsi, 48⟩)
    (r3 : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rdx, 6784⟩)
    (f0 : (s.gpr .rdi).toNat + 97 ≤ 2 ^ 64) (f1 : (s.gpr .rsi).toNat + 48 ≤ 2 ^ 64)
    (f2 : (s.gpr .rdx).toNat + 6784 ≤ 2 ^ 64)
    (ht : TblHeldS s [⟨s.gpr .rdi, 97⟩, ⟨s.gpr .rdx, 6784⟩, ⟨s.gpr .rsp, 8⟩])
    (hal : (s.syms "VG_P384_HCOMB64").toNat % 64 = 0) :
    (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384s.combConsts) (words := Spec.EcKey.P384.midScratchWords)).pre s := by
  sig_pre [Spec.EcKey.P384.inst, Spec.EcKey.Instance.publicKeyContract,
    Spec.EcKey.Instance.publicKeySig, Spec.P384.curve, Spec.EcKey.P384.midScratchWords, X86_64.abi,
    X86_64.argRegs, p384s_combConsts, Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow]
  obtain ⟨held, fit, hdw⟩ := ht
  exact ⟨by rw [hrd]; rfl, held, fit, by rw [hw]; exact fun r hr => hdw r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h]),
    hdw _ (by simp), hal, by rw [hrd]; rfl, hw, h1, h2, h3, r1, r2, r3, f0, f1, f2⟩

theorem sat_specS : (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384s.combConsts) (words := Spec.EcKey.P384.midScratchWords)).pre
    satStateS := by
  have hl := p384sW_length
  have held : ∀ i < p384sW.length, satStateS.mem.readW (satStateS.syms "VG_P384_HCOMB64" +
      BitVec.ofNat 64 (8 * i)) 64 = p384sW.getD i 0 := satMemS_held
  refine spec_preS (by rw [hl]; rfl) rfl (Region.disjoint_of_sep (by decide))
    (Region.disjoint_of_sep (by decide)) (Region.disjoint_of_sep (by decide))
    (Region.disjoint_of_sep (by decide)) (Region.disjoint_of_sep (by decide))
    (Region.disjoint_of_sep (by decide)) (by decide) (by decide) (by decide) ⟨held, ?_, ?_⟩ (by decide)
  all_goals rw [hl]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact Region.disjoint_of_sep (by decide)

theorem impliesS :
    pkX86_64S.Implies (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384s.combConsts) (words := Spec.EcKey.P384.midScratchWords)) where
  pre s h := by
    sig_pre [Spec.EcKey.P384.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.P384.curve, Spec.EcKey.P384.midScratchWords, X86_64.abi,
      X86_64.argRegs, p384s_combConsts, Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow] at h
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
    sig_post [Spec.EcKey.P384.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.P384.curve, Spec.EcKey.P384.midScratchWords, X86_64.abi,
      X86_64.argRegs, p384s_combConsts, Abi.withConsts, pkX86_64S, pk]
    simp only [pkX86_64S, pk, Spec.P384.curve] at h
    revert h
    generalize publicKey _ _ = q
    rcases q with _ | _ | ⟨x, y⟩ <;> exact id
  pub s₁ s₂ _ _ h := by
    sig_pub [Spec.EcKey.P384.inst, Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig, Spec.P384.curve, Spec.EcKey.P384.midScratchWords, X86_64.abi,
      X86_64.argRegs, p384s_combConsts, Abi.withConsts] at h
    obtain ⟨h0, hs, h1, h2, h3⟩ := h
    exact ⟨h0, h1, h2, h3, hs⟩
  sat := ⟨satStateS, sat_specS⟩

end VG.Proof.EcKey.X86_64.P384

end

end

/-!
# P-384 public keys on x86-64: `Verified`

P-384 is a curve the proof supports (`p384s_ok`, `[k]G` by the signed comb
of `Impl.P384.hcomb64`), given `Law` for its group law, `PrimeOrder` and
`InvSounds` for its inversions, which the registration file supplies, so
`publicKey_ok` gives the contract (`pkX86_64S`)'s postcondition; the callee-saved registers are restored, `rsp` is
never written, and every store is to `out` or `scratch`, which the return
address is apart from (`abiPreserved`). Constant time by taint tracking with
the address of the comb's static public (`taintSym`): the only branches are
on loop counters, and every address is an argument or the static's address
plus a constant or a counter.
-/

@[expose] public section

namespace VG.Proof.EcKey.X86_64.P384

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.EcKey.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P384

theorem pre_of {s : State} (h : pkX86_64.pre s) : PkPre p384 s := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, h8, h9, held, fit, hdw⟩ := h
  refine ⟨by rw [h1, p384_combConsts, show p384.C.len = 48 from rfl]; simp only [Abi.constRegions_cons,
    Abi.constRegions_nil, List.cons_append, List.nil_append], h2, h3, h4, h5, h8, h9, ?_⟩
  rw [TblsHeld, p384_combConsts, Abi.constRegions_cons, Abi.constRegions_nil, Sig.forall_mem_const_single]
  refine ⟨fun c hc => ?_, fit, fun r hr => hdw r ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · rw [h2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h <;> simp [h]

theorem post_of {s s' : State} (h : PkPost p384 s s') : pkX86_64.post s s' := by
  unfold PkPost at h
  dsimp only [pkX86_64]
  revert h
  generalize hq : pk s.mem (s.gpr .rsi) = q
  rw [show Spec.EcKey.publicKey p384.C (dk p384 s) = pk s.mem (s.gpr .rsi) from rfl, hq]
  rcases q with _ | _ | ⟨x, y⟩ <;> exact id

theorem pre_ofS {s : State} (h : pkX86_64S.pre s) : PkPre p384s s 6784 := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, h8, h9, held, fit, hdw⟩ := h
  refine ⟨by rw [h1, p384s_combConsts, show p384s.C.len = 48 from rfl]; simp only [Abi.constRegions_cons,
    Abi.constRegions_nil, List.cons_append, List.nil_append], h2, h3, h4, h5, h8, h9, ?_⟩
  rw [TblsHeld, p384s_combConsts, Abi.constRegions_cons, Abi.constRegions_nil, Sig.forall_mem_const_single]
  refine ⟨fun c hc => ?_, fit, fun r hr => hdw r ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · rw [h2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h <;> simp [h]

theorem post_ofS {s s' : State} (h : PkPost p384s s s') : pkX86_64S.post s s' := by
  unfold PkPost at h
  dsimp only [pkX86_64S]
  revert h
  generalize hq : pk s.mem (s.gpr .rsi) = q
  rw [show Spec.EcKey.publicKey p384s.C (dk p384s s) = pk s.mem (s.gpr .rsi) from rfl, hq]
  rcases q with _ | _ | ⟨x, y⟩ <;> exact id

/-- `publicKeyP384` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`), and its checks of every
instruction (`Proof/Weierstrass/X86_64/CodeErase.lean`). -/
def publicKeyP384Erased : Prog isa := Code.erase publicKeyP384

materialize_shared publicKeyP384Erased

theorem pk_checks : publicKeyP384.InlineOkNB 3 (bMx + bFp) = true := by lit_decide

/-- `InlineOkN`, calls nested three deep (`vg_p384_mul_base` calls the
products), checked once for every theorem that needs it. -/
theorem pk_inlineOk : publicKeyP384.InlineOkN 3 = true := Code.inlineOkN_of_B pk_checks

/-- The public key inlined at every depth is the code the proofs run. -/
theorem pk_inlineAll : (publicKeyP384.joinCallsTo "vg_divsteps14").inlineAll = publicKeyI p384s := by kernel_rfl

/-- The code after the setup keeps `xmm10`, where it keeps `out` (`pkTailX`). -/
private theorem pk_tailX : pkTailX (publicKeyP384.joinCallsTo "vg_divsteps14").inlineAll = true := by lit_decide

theorem pk_x86 (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds)
    (s : State) (hs : pkX86_64S.pre s) :
    ∃ t s', Exec isa publicKeyP384.inlineAll s t s' ∧ abiPreserved s s' ∧ pkX86_64S.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := publicKey_okI (c := p384s) (p384s_ok hI).toBaseCfgOk hL
    (p384s_tbls hL hO) (pre_ofS hs) (p384s_mulBase hL hO hI) (pk_inlineAll ▸ pk_tailX)
  replace he := SameRuns.of_joinCallsTo pk_inlineAll _ _ _ he
  have hsp := Code.clobbers_rsp_of_inlineOkN pk_inlineOk
  have F := (Exec.regions he (Code.noCalls_inlineAll pk_inlineOk)).2.2
  obtain ⟨-, hwr, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec (by
    refine Code.allInstrs_inlineAll ?_
    rw [← Code.allInstrs_mapBlocks (f := Instr.erase) fun i => by rw [loadsMxcsr_erase]]
    show publicKeyP384Erased.allInstrs _ = true
    lit_decide) he
    ⟨fun r hr => ?_, ?_⟩, post_ofS hpost⟩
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

/-- The base taint of the check: the arguments public, `out` and `scratch` the writable regions at `rdi` and
`rdx`. -/
def pkTB : VG.X86_64.Taint.T :=
  { regs := .ofList [.rdi, .rsi, .rdx, .rsp], flags := false, lens := [97, 6784],
    bases := [(.rdi, 0, 0), (.rdx, 1, 0)] }

theorem pkTB_agree {s₁ s₂ : State} (h₁ : pkX86_64S.pre s₁) (h₂ : pkX86_64S.pre s₂)
    (hp : pkX86_64S.pub s₁ s₂) : VG.X86_64.Taint.Agree pkTB s₁ s₂ := by
  obtain ⟨h0, h1, h2, h3, -⟩ := hp
  have wf : ∀ {s : State}, pkX86_64S.pre s → Taint.Wf pkTB s := fun hs => by
    obtain ⟨-, hw, hd, -, -, -, -, ho, hsc, -⟩ := hs
    refine ⟨fun _ => ⟨?_, ?_, ?_⟩, fun p hp => ?_⟩
    · rw [hw]; exact .cons (Nat.le_refl _) (.cons (Nat.le_refl _) .nil)
    · rw [hw]; exact List.pairwise_pair.mpr hd
    · rw [hw]; intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · show 97 ≤ 2 ^ 64; decide
      · show 6784 ≤ 2 ^ 64; decide
    · simp only [pkTB, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Taint.region, hw, List.getD_cons_succ, List.getD_cons_zero, BitVec.add_zero]
  refine ⟨⟨fun r hr => ?_, fun hf => (by cases hf)⟩, fun _ => ?_, wf h₁, wf h₂, fun _ h => (by cases h),
    fun _ h => (by cases h), Taint.noLo, Taint.noXr, Taint.noKr⟩
  · have hr' := RegSet.mem_ofList.mp hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h0
  · rw [h₁.2.1, h₂.2.1, h1, h3]

/-- Constant time of the public key, inlined (no calls), by `rbound`: the offsets the products keep in slots
bound their stores. -/
theorem pk_ct_inline : ConstantTime isa pkX86_64S.pre pkX86_64S.pub publicKeyP384.inlineAll := by
  refine ConstantTime.of_sharedUnknowns (Code.noCalls_inlineAll pk_inlineOk)
    (fun s u h => by simp only [State.patch, overlay_self]; exact h)
    (fun s₁ s₂ u h => by simp only [State.patch, overlay_self]; exact h) ?_
  refine VG.Taint.constantTime (A := rbound ["VG_P384_HCOMB64"]) (RTaint.startB pkTB 2, [])
    (fun s₁ s₂ h₁ h₂ ⟨hp, hu⟩ => RTaint.startB_agree (pkTB_agree h₁ h₂ hp) (fun n hn => ?_) hp.1 hu
      (by rw [h₁.2.1, h₂.2.1, hp.2.1, hp.2.2.2.1]) (fun h => by cases h)) (by taint_decide_shared)
  simp only [List.mem_singleton] at hn
  subst hn
  exact hp.2.2.2.2

/-- Constant time of the public key, with its calls (`ct_of_inlineAll`), where the 24 bytes below `rsp` are
apart from its buffers. -/
theorem pk_ct (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) :
    ConstantTime isa (pkX86_64S.clearN 3).pre pkX86_64S.pub publicKeyP384 :=
  ct_of_inlineAll pk_inlineOk (by decide) (fun s hs => (pk_x86 hL hO hI s hs).imp fun _ ⟨s', h, _⟩ => ⟨s', h⟩)
    (fun _ _ h => h.1) pk_ct_inline

theorem sat_spec16 :
    (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384.combConsts) 16).pre satState := by
  have held : ∀ i < p384W.length, satState.mem.readW (satState.syms "VG_P384_COMB" +
      BitVec.ofNat 64 (8 * i)) 64 = p384W.getD i 0 := satMem_held
  sig_pre [Spec.EcKey.P384.inst, Spec.EcKey.Instance.publicKeyContract,
    Spec.EcKey.Instance.publicKeySig, Spec.P384.curve, Spec.EcKey.scratchWords, X86_64.abi,
    X86_64.argRegs, p384_combConsts, Abi.withConsts, p384_constRegions, Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals first | exact Region.disjoint_of_sep (by decide) | rfl | exact held | decide

/-- The contract with 16 bytes of stack, for the calls' return addresses
(`vg_p384_mul_base` calls the products). -/
theorem implies16 :
    pkX86_64.Implies (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384.combConsts) 16) :=
  implies.stack16 ⟨satState, sat_spec16⟩

/-- The output is apart from the calls' return address. -/
theorem pk_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384.combConsts) 16).pre s)
    (hp : pkX86_64.post s b) : pkX86_64.post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  obtain ⟨-, hwr, -⟩ := implies16.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre_consts (d := 1) hs) (p := s.gpr .rdi) (n := 97)
    (by rw [hwr]; simp) (by decide)
  simpa only [pkX86_64, State.patch_gpr, EcKey.bytesAt_patch hb] using hp

theorem sat_spec24S :
    (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384s.combConsts) 24 Spec.EcKey.P384.midScratchWords).pre satStateS := by
  have held : ∀ i < p384sW.length, satStateS.mem.readW (satStateS.syms "VG_P384_HCOMB64" +
      BitVec.ofNat 64 (8 * i)) 64 = p384sW.getD i 0 := satMemS_held
  sig_pre [Spec.EcKey.P384.inst, Spec.EcKey.Instance.publicKeyContract,
    Spec.EcKey.Instance.publicKeySig, Spec.P384.curve, Spec.EcKey.P384.midScratchWords, X86_64.abi,
    X86_64.argRegs, p384s_combConsts, Abi.withConsts, p384s_constRegions, Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals first | exact Region.disjoint_of_sep (by decide) | rfl | exact held | decide

/-- The contract with 24 bytes of stack, for the calls' return addresses
(the functions it calls call the copy). -/
theorem implies24S :
    pkX86_64S.Implies (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384s.combConsts) 24 Spec.EcKey.P384.midScratchWords) :=
  Proof.Ecdsa.X86_64.P384.implies_stack impliesS ⟨satStateS, sat_spec24S⟩

/-- The output is apart from the calls' return address. -/
theorem pk_patchS (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384s.combConsts) 24 Spec.EcKey.P384.midScratchWords).pre s)
    (hp : pkX86_64S.post s b) : pkX86_64S.post s (b.patch (holeN (s.gpr .rsp) 3) hv u) := by
  obtain ⟨-, hwr, -⟩ := implies24S.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre_consts (d := 2) hs) (p := s.gpr .rdi) (n := 97)
    (by rw [hwr]; simp) (by decide)
  simpa only [pkX86_64S, State.patch_gpr, EcKey.bytesAt_patch hb] using hp

theorem pkS_checks : publicKeyP384S.InlineOkNB 3 bSp = true := by lit_decide

theorem pkS_inlineOk : publicKeyP384S.InlineOkN 3 = true := Code.inlineOkN_of_B pkS_checks

/-- `implies24S`, where the 24 bytes below `rsp` are apart from the buffers (`pk_ct`). -/
theorem implies24SN :
    (pkX86_64S.clearN 3).Implies (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384s.combConsts) 24 Spec.EcKey.P384.midScratchWords) :=
  ⟨fun s h => ⟨implies24S.pre s h, Sig.clearN_of_pre_consts (d := 2) h⟩, implies24S.post, implies24S.pub, implies24S.sat⟩

theorem pk_verified (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) :
    Verified X86_64.target publicKeyP384S
      (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384s.combConsts) 24 Spec.EcKey.P384.midScratchWords) :=
  Verified.outlined (k₀ := pkX86_64S.clearN 3) pk_inlineOk pkS_inlineOk (Proof.P384.X86_64.Shared.same publicKeyP384 "vg_ec_p384_public_key")
    (by decide) (fun s hs => pk_x86 hL hO hI s hs.1) (pk_ct hL hO hI) implies24SN
    (fun _ h => Sig.clearN_of_pre_consts (d := 2) h) pk_patchS
    fun _ _ _ _ h => Sig.rsp_of_pub (pub_consts.mp h).1


theorem publicKey_codeSp : publicKeyP384S.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.spSafe_of_bits rfl (Code.allInstrs_of_inlineOkNB pkS_checks)

/-- `vg_ec_p384_public_key` as emitted (`Impl.EcKey.X86_64.Fn.publicKeyP384`), its cleanup included, meets its contract in
constant time and returns without secret residue. -/
theorem publicKey_scrubbed.body (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP384.body ((Spec.EcKey.P384.publicKeyApi Spec.EcKey.P384.midScratchWords).contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p384s.combConsts) 24) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.P384.publicKeyApi Spec.EcKey.P384.midScratchWords)
    { code := publicKeyP384S
      stack := 24
      verified := pk_verified hL hO hI
      spSafe := publicKey_codeSp } .sse (EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P384.inst 24 Impl.Ecdsa.X86_64.p384s.combConsts Spec.EcKey.P384.midScratchWords)

/-- `publicKey_scrubbed.body` in a frame record of Go's shape. -/
theorem publicKey_scrubbed (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP384
      ((Spec.EcKey.P384.publicKeyApi Spec.EcKey.P384.midScratchWords).contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p384s.combConsts) (24 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := publicKeyP384S) (n := 24) (publicKey_scrubbed.body hL hO hI)
    ((EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P384.inst 24 Impl.Ecdsa.X86_64.p384s.combConsts Spec.EcKey.P384.midScratchWords)) (publicKey_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (VG.X86_64.tablesOk_one p384sW_length (by decide)) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem publicKey_spSafe : Impl.EcKey.X86_64.Fn.publicKeyP384.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.EcKey.X86_64.Fn.publicKeyP384
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.EcKey.X86_64.Fn.publicKeyP384.body
  exact X86_64.Scrub.scrubKs_spSafe publicKey_codeSp

end VG.Proof.EcKey.X86_64.P384
