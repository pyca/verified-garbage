module

public import VerifiedGarbage.Proof.EcKey.AArch64.Scrub
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
import VerifiedGarbage.Proof.Ecdsa.AArch64.BrainpoolP224r1.Config
import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
import VerifiedGarbage.Proof.EcKey.AArch64.BrainpoolP224r1.Lit
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.BrainpoolP224r1.Config
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
meta import VerifiedGarbage.Proof.EcKey.AArch64.BrainpoolP224r1.Lit
public import VerifiedGarbage.Impl.EcKey.BrainpoolP224r1.AArch64
public import VerifiedGarbage.Proof.EcKey.AArch64.Main
import VerifiedGarbage.Proof.Ecdsa.AArch64.BrainpoolP224r1.Ladder
public import VerifiedGarbage.Proof.EcKey.AArch64.Ladder
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.AArch64
import VerifiedGarbage.Proof.EcKey.PublicKey
import VerifiedGarbage.Proof.Weierstrass.AArch64.Bytes
import VerifiedGarbage.Proof.Framework.AArch64.Syms
meta import VerifiedGarbage.Impl.EcKey.BrainpoolP224r1.AArch64
meta import VerifiedGarbage.Proof.EcKey.AArch64.Main
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.BrainpoolP224r1.Ladder
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.AArch64
meta import VerifiedGarbage.Proof.EcKey.PublicKey
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Bytes
meta import VerifiedGarbage.Proof.Framework.AArch64.Syms
public import VerifiedGarbage.Spec.EcKey.BrainpoolP224r1
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Spec.EcKey.BrainpoolP224r1
meta import VerifiedGarbage.TCB.AArch64.Target
meta import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce

/-! ### `EcKey.AArch64.BrainpoolP224r1.Contract`, which only this module used -/

section

/-!
# brainpoolP224r1 public keys on AArch64: the contract the proof is written against

The facts of `Spec.EcKey.BrainpoolP224r1.inst.publicKeyContract` for AArch64, by name:
`vg_ec_brainpoolp224r1_public_key(out = x0, d = x1, scratch = x2)`, the result in `w0`.
-/

@[expose] public section

namespace VG.Proof.EcKey.AArch64.BrainpoolP224r1

open VG VG.AArch64 Spec.Weierstrass Spec.EcKey

/-- The public key of the private key at `d`, as the specification computes it. -/
abbrev pk (m : Mem) (d : Addr) : Option (Point Spec.BrainpoolP224r1.curve) :=
  publicKey Spec.BrainpoolP224r1.curve (ofBytes (bytesAt m d 28))

def pkAArch64 : Contract AArch64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .x0, 57⟩
    let d : Region := ⟨s.gpr .x1, 28⟩
    let scratch : Region := ⟨s.gpr .x2, 8192⟩
    s.rd = [d] ∧ s.wr = [out, scratch] ∧ out.Disjoint scratch ∧ out.Disjoint d ∧ d.Disjoint scratch ∧
      (s.gpr .x0).toNat + 57 ≤ 2 ^ 64 ∧ (s.gpr .x2).toNat + 8192 ≤ 2 ^ 64
  post s s' :=
    match pk s.mem (s.gpr .x1) with
    | some (.affine x y) => (s'.gpr .x0).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .x0) 57 = encodePoint (.affine x y)
    | _ => (s'.gpr .x0).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .x0) 57 = List.replicate 57 0
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧ s₁.sp = s₂.sp

/-- A state satisfying the precondition. -/
def satState : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 0x8000 | _ => 0
  sp := 0x20000
  mem _ := 0
  rd := [⟨0x2000, 28⟩]
  wr := [⟨0x1000, 57⟩, ⟨0x8000, 8192⟩]

theorem implies : pkAArch64.Implies (Spec.EcKey.BrainpoolP224r1.inst.publicKeyContract AArch64.abi) := by
  exact
    { pre := by
        sig_implies_pre [Spec.EcKey.BrainpoolP224r1.inst, Spec.EcKey.Instance.publicKeyContract,
          Spec.EcKey.Instance.publicKeySig, Spec.BrainpoolP224r1.curve, Spec.EcKey.scratchWords, AArch64.abi,
          AArch64.argRegs, pkAArch64, pk]
      post := by
        intro s s' _ h
        sig_post [Spec.EcKey.BrainpoolP224r1.inst, Spec.EcKey.Instance.publicKeyContract,
          Spec.EcKey.Instance.publicKeySig, Spec.BrainpoolP224r1.curve, Spec.EcKey.scratchWords, AArch64.abi,
          AArch64.argRegs, pkAArch64, pk]
        simp only [pkAArch64, pk, Spec.BrainpoolP224r1.curve] at h
        revert h
        generalize publicKey _ _ = q
        rcases q with _ | _ | ⟨x, y⟩ <;> exact id
      pub := by
        sig_implies_pub [Spec.EcKey.BrainpoolP224r1.inst, Spec.EcKey.Instance.publicKeyContract,
          Spec.EcKey.Instance.publicKeySig, Spec.BrainpoolP224r1.curve, Spec.EcKey.scratchWords, AArch64.abi,
          AArch64.argRegs, pkAArch64, pk]
      sat := by
        sig_implies_sat [Spec.EcKey.BrainpoolP224r1.inst, Spec.EcKey.Instance.publicKeyContract,
          Spec.EcKey.Instance.publicKeySig, Spec.BrainpoolP224r1.curve, Spec.EcKey.scratchWords, AArch64.abi,
          AArch64.argRegs, satState] [satState] using satState }

end VG.Proof.EcKey.AArch64.BrainpoolP224r1

end

end

/-!
# brainpoolP224r1 public keys on AArch64: `Verified`

brainpoolp224r1 is a curve the proof supports (`brainpoolp224r1_ok`, and `Law` for its group law,
which the registration file supplies: `Proof.BrainpoolP224r1.law`), so `Ladder.publicKey_ok`
gives the contract's postcondition; `x19` and `x20` are restored, and no
instruction writes the other callee-saved registers, `sp` or a SIMD register
(`abiPreserved_of`). Constant time by taint tracking: the only branches are on
loop counters, and every address is an argument plus a constant or a counter.
-/

@[expose] public section

namespace VG.Proof.EcKey.AArch64.BrainpoolP224r1

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.EcKey.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdsa.AArch64.BrainpoolP224r1

theorem pre_of {s : State} (h : pkAArch64.pre s) : Ladder.PkPre brainpoolp224r1 s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem post_of {s s' : State} (h : PkPost brainpoolp224r1 s s') : pkAArch64.post s s' := by
  unfold PkPost at h
  dsimp only [pkAArch64]
  revert h
  generalize hq : pk s.mem (s.gpr .x1) = q
  rw [show Spec.EcKey.publicKey brainpoolp224r1.C (dk brainpoolp224r1 s) = pk s.mem (s.gpr .x1) from rfl, hq]
  rcases q with _ | _ | ⟨x, y⟩ <;> exact id

theorem pk_a64 (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve)
    (hI : Weierstrass.AArch64.InvSounds) (s : State) (hs : pkAArch64.pre s) :
    ∃ t s', Exec isa publicKeyBrainpoolP224r1 s t s' ∧ abiPreserved s s' ∧ pkAArch64.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := Ladder.publicKey_ok (brainpoolp224r1_ok hI) kit hL "vg_brainpoolp224r1_mul" (pre_of hs)
  exact ⟨t, s', he, abiPreserved_ofK he (by lit_decide) hsv, post_of hpost⟩

theorem pk_ct : ConstantTime isa pkAArch64.pre pkAArch64.pub publicKeyBrainpoolP224r1 :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0, .x1, .x2])
    (fun _ _ _ _ ⟨h0, h1, h2, hsp⟩ => ⟨hsp, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2⟩) (by taint_decide)

theorem pk_verified (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve)
    (hI : Weierstrass.AArch64.InvSounds) :
    Verified AArch64.target publicKeyBrainpoolP224r1 (Spec.EcKey.BrainpoolP224r1.inst.publicKeyContract AArch64.abi) :=
  Verified.of_correct (pk_a64 hL hI) pk_ct implies

/-- `vg_ec_brainpoolp224r1_public_key` as it is emitted, its cleanup included
(`Impl.EcKey.AArch64.Fn.publicKeyBrainpoolP224r1`), meets its contract in constant time and
returns without secret residue. -/
theorem pk_scrubbed (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve)
    (hI : Weierstrass.AArch64.InvSounds) :
    VerifiedScrubbed AArch64.target Impl.EcKey.AArch64.Fn.publicKeyBrainpoolP224r1
      (Spec.EcKey.BrainpoolP224r1.inst.publicKeyContract AArch64.abi) 32 :=
  AArch64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.BrainpoolP224r1.publicKeyApi)
    { code := publicKeyBrainpoolP224r1, verified := pk_verified hL hI } _
    (Proof.EcKey.AArch64.Scrub.publicKeyOk _) (by dsimp only; lit_decide)

end VG.Proof.EcKey.AArch64.BrainpoolP224r1
