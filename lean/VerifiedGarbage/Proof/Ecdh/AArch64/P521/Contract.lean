module

public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Spec.EcKey.P521
public import VerifiedGarbage.Spec.Ecdh.Generic
import VerifiedGarbage.Proof.Framework.GetElem
public import VerifiedGarbage.Proof.Ecdh.Widen
public import VerifiedGarbage.Proof.Framework.AArch64.Inline
public import VerifiedGarbage.Spec.Ecdh.P521

/-!
# ECDH over P-521 on AArch64: the contract the proof is written against

The facts of `Spec.Ecdh.P521.exchangeApi`'s contract for AArch64, by name:
`vg_ecdh_p521(out = x0, d = x1, peer = x2, scratch = x3)`, the result in
`w0`.
-/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.P521

open VG VG.AArch64 Spec.Weierstrass Spec.EcKey

/-- The shared secret of the private key at `d` and the public key at
`peer`, as the specification computes it. -/
abbrev ex (m : Mem) (d peer : Addr) : Option (List Byte) :=
  Spec.Ecdh.exchange Spec.P521.curve (ofBytes (bytesAt m d 66)) (bytesAt m peer 133)

def ecdhAArch64 : Contract AArch64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .x0, 66⟩
    let d : Region := ⟨s.gpr .x1, 66⟩
    let peer : Region := ⟨s.gpr .x2, 133⟩
    let scratch : Region := ⟨s.gpr .x3, 8192⟩
    s.rd = [d, peer] ∧ s.wr = [out, scratch] ∧ out.Disjoint scratch ∧ out.Disjoint d ∧
      out.Disjoint peer ∧ d.Disjoint scratch ∧ peer.Disjoint scratch ∧
      (s.gpr .x0).toNat + 66 ≤ 2 ^ 64 ∧ (s.gpr .x3).toNat + 8192 ≤ 2 ^ 64
  post s s' :=
    match ex s.mem (s.gpr .x1) (s.gpr .x2) with
    | some z => (s'.gpr .x0).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .x0) 66 = z
    | none => (s'.gpr .x0).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .x0) 66 = List.replicate 66 0
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧
    s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.sp = s₂.sp

/-- A state satisfying the precondition. -/
def satState : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 0x3000 | .x3 => 0x8000 | _ => 0
  sp := 0x20000
  mem _ := 0
  rd := [⟨0x2000, 66⟩, ⟨0x3000, 133⟩]
  wr := [⟨0x1000, 66⟩, ⟨0x8000, 8192⟩]

theorem implies :
    ecdhAArch64.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi) := by
  exact
    { pre := by
        sig_implies_pre [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.EcKey.scratchWords, AArch64.abi,
          AArch64.argRegs, ecdhAArch64, ex]
      post := by
        intro s s' _ h
        sig_post [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.EcKey.scratchWords, AArch64.abi,
          AArch64.argRegs, ecdhAArch64, ex]
        simp only [ecdhAArch64, ex, Spec.P521.curve] at h
        revert h
        generalize Spec.Ecdh.exchange _ _ _ = q
        rcases q with _ | z <;> exact id
      pub := by
        sig_implies_pub [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.EcKey.scratchWords, AArch64.abi,
          AArch64.argRegs, ecdhAArch64, ex]
      sat := by
        sig_implies_sat [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.EcKey.scratchWords, AArch64.abi,
          AArch64.argRegs, satState] [satState] using satState }

/-- AArch64's calling convention reads nothing of the regions a state
permits but the regions themselves. -/
theorem narrows : Proof.Ecdh.Narrows AArch64.abi (fun s r w => s.withRegions r w) (·.rd) where
  rd _ _ := rfl
  wr _ _ _ := rfl
  mem _ _ _ := rfl
  ret _ _ _ := rfl
  args ws f h s r w := by
    simp only [AArch64.abi] at h
    split at h
    · cases h; rfl
    split at h
    · cases h; rfl
    split at h
    · cases h; rfl
    · cases h
  len ws f h s := by
    simp only [AArch64.abi] at h
    split at h
    · cases h
      simp only [List.length_map, List.length_take, AArch64.argRegs, List.length_cons, List.length_nil] at *
      omega
    split at h
    · cases h
      simp only [List.length_map, List.length_append, List.length_range, AArch64.argRegs, List.length_cons,
        List.length_nil] at *
      omega
    split at h
    · cases h
      simp only [List.length_map, List.length_append, List.length_range, AArch64.argRegs, List.length_cons,
        List.length_nil] at *
      omega
    · cases h
  argArea _ _ _ _ := rfl
  reserved _ _ _ _ := rfl
  wf _ _ _ _ _ h := h
  pub _ _ _ _ _ _ h := h
  sym f h s r w := by
    simp only [AArch64.abi, Option.some.injEq] at h
    subst h
    rfl

/-- A state satisfying the precondition with `vg_ecdh_p521`'s working space. -/
def satStateW : State := { satState with wr := [⟨0x1000, 66⟩, ⟨0x8000, 16384⟩] }

theorem satW : ∃ s, (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi 0
    Spec.Ecdh.P521.scratchWords).pre s := by
  sig_implies_sat [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
    Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.Ecdh.P521.scratchWords, AArch64.abi,
    AArch64.argRegs, satStateW, satState] [satStateW, satState] using satStateW

/-- `ecdhAArch64` with `vg_ecdh_p521`'s working space, 16 KiB. -/
def ecdhAArch64W : Contract AArch64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .x0, 66⟩
    let d : Region := ⟨s.gpr .x1, 66⟩
    let peer : Region := ⟨s.gpr .x2, 133⟩
    let scratch : Region := ⟨s.gpr .x3, 16384⟩
    s.rd = [d, peer] ∧ s.wr = [out, scratch] ∧ out.Disjoint scratch ∧ out.Disjoint d ∧
      out.Disjoint peer ∧ d.Disjoint scratch ∧ peer.Disjoint scratch ∧
      (s.gpr .x0).toNat + 66 ≤ 2 ^ 64 ∧ (s.gpr .x3).toNat + 16384 ≤ 2 ^ 64
  post := ecdhAArch64.post
  pub := ecdhAArch64.pub

theorem impliesW : ecdhAArch64W.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi 0
    Spec.Ecdh.P521.scratchWords) := by
  exact
    { pre := by
        sig_implies_pre [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.Ecdh.P521.scratchWords, AArch64.abi,
          AArch64.argRegs, ecdhAArch64W, ecdhAArch64, ex]
      post := by
        intro s s' _ h
        sig_post [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.Ecdh.P521.scratchWords, AArch64.abi,
          AArch64.argRegs, ecdhAArch64W, ecdhAArch64, ex]
        simp only [ecdhAArch64W, ecdhAArch64, ex, Spec.P521.curve] at h
        revert h
        generalize Spec.Ecdh.exchange _ _ _ = q
        rcases q with _ | z <;> exact id
      pub := by
        sig_implies_pub [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.Ecdh.P521.scratchWords, AArch64.abi,
          AArch64.argRegs, ecdhAArch64W, ecdhAArch64, ex]
      sat := satW }

/-- Code proven with 8 KiB of working space, with `vg_ecdh_p521`'s. -/
theorem verified_wide {c : Prog isa}
    (h : Verified AArch64.target c (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi)) :
    Verified AArch64.target c (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi 0
      Spec.Ecdh.P521.scratchWords) :=
  Verified.widen h (fun s => Proof.Ecdh.narrowWr Spec.EcKey.scratchWords s.wr)
    (fun _ hs => (Proof.Ecdh.pre_narrow narrows (by decide) hs).2)
    (fun _ hs => (Proof.Ecdh.pre_narrow narrows (by decide) hs).1)
    (fun _ _ _ h => Proof.Ecdh.post_narrow narrows h)
    (fun _ _ _ _ h => Proof.Ecdh.pub_narrow narrows h) satW

end VG.Proof.Ecdh.AArch64.P521
