module

public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Spec.EcKey.P521
public import VerifiedGarbage.Spec.Ecdh.Generic
import VerifiedGarbage.Proof.Framework.GetElem
public import VerifiedGarbage.Proof.Ecdh.Widen
public import VerifiedGarbage.Proof.Framework.X86_64.Inline
public import VerifiedGarbage.Spec.Ecdh.P521

/-!
# ECDH over P-521 on x86-64: the contract the proof is written against

The facts of `Spec.Ecdh.P521.exchangeApi`'s contract for x86-64, by name:
`vg_ecdh_p521(out = rdi, d = rsi, peer = rdx, scratch = rcx)`, the result
in `eax`.
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64.P521

open VG VG.X86_64 Spec.Weierstrass Spec.EcKey

/-- The shared secret of the private key at `d` and the public key at
`peer`, as the specification computes it. -/
abbrev ex (m : Mem) (d peer : Addr) : Option (List Byte) :=
  Spec.Ecdh.exchange Spec.P521.curve (ofBytes (bytesAt m d 66)) (bytesAt m peer 133)

def ecdhX86_64 : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 66⟩
    let d : Region := ⟨s.gpr .rsi, 66⟩
    let peer : Region := ⟨s.gpr .rdx, 133⟩
    let scratch : Region := ⟨s.gpr .rcx, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, peer] ∧ s.wr = [out, scratch] ∧ out.Disjoint scratch ∧ out.Disjoint d ∧
      out.Disjoint peer ∧ d.Disjoint scratch ∧ peer.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 66 ≤ 2 ^ 64 ∧ (s.gpr .rcx).toNat + 8192 ≤ 2 ^ 64
  post s s' :=
    match ex s.mem (s.gpr .rsi) (s.gpr .rdx) with
    | some z => (s'.gpr .rax).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .rdi) 66 = z
    | none => (s'.gpr .rax).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .rdi) 66 = List.replicate 66 0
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
  rd := [⟨0x2000, 66⟩, ⟨0x3000, 133⟩]
  wr := [⟨0x1000, 66⟩, ⟨0x8000, 8192⟩]

theorem implies :
    ecdhX86_64.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst X86_64.abi) := by
  exact
    { pre := by
        sig_implies_pre [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.EcKey.scratchWords, X86_64.abi,
          X86_64.argRegs, ecdhX86_64, ex]
      post := by
        intro s s' _ h
        sig_post [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.EcKey.scratchWords, X86_64.abi,
          X86_64.argRegs, ecdhX86_64, ex]
        simp only [ecdhX86_64, ex, Spec.P521.curve] at h
        revert h
        generalize Spec.Ecdh.exchange _ _ _ = q
        rcases q with _ | z <;> exact id
      pub := by
        sig_implies_pub [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.EcKey.scratchWords, X86_64.abi,
          X86_64.argRegs, ecdhX86_64, ex]
      sat := by
        sig_implies_sat [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.EcKey.scratchWords, X86_64.abi,
          X86_64.argRegs, satState] [satState] using satState }

/-- The calling convention keeps all but the writable regions of a state
that permits writing other regions. -/
theorem narrows : Proof.Ecdh.Narrows X86_64.abi (fun s r w => s.withRegions r w) (·.rd) where
  rd _ _ := rfl
  wr _ _ _ := rfl
  mem _ _ _ := rfl
  ret _ _ _ := rfl
  args ws f h s r w := by
    simp only [X86_64.abi] at h
    split at h
    · cases h; rfl
    · cases h; rfl
  len ws f h s := by
    simp only [X86_64.abi] at h
    split at h
    · cases h
      simp only [List.length_map, List.length_take, X86_64.argRegs, List.length_cons, List.length_nil] at *
      omega
    · cases h
      simp only [List.length_map, List.length_append, List.length_range, X86_64.argRegs, List.length_cons,
        List.length_nil] at *
      omega
  argArea _ _ _ _ := rfl
  reserved _ _ _ _ := rfl
  wf _ _ _ _ _ h := h
  pub _ _ _ _ _ _ h := h
  sym f h s r w := by
    simp only [X86_64.abi, Option.some.injEq] at h
    subst h
    rfl

/-- A state satisfying the precondition with `vg_ecdh_p521`'s working space. -/
def satStateW : State := { satState with wr := [⟨0x1000, 66⟩, ⟨0x8000, 16384⟩] }

theorem satW8 : ∃ s, (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst X86_64.abi 8
    Spec.Ecdh.P521.scratchWords).pre s := by
  sig_implies_sat [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
    Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.Ecdh.P521.scratchWords, X86_64.abi,
    X86_64.argRegs, satStateW, satState] [satStateW, satState] using satStateW

theorem satW16 : ∃ s, (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst X86_64.abi 16
    Spec.Ecdh.P521.scratchWords).pre s := by
  sig_implies_sat [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
    Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.Ecdh.P521.scratchWords, X86_64.abi,
    X86_64.argRegs, satStateW, satState] [satStateW, satState] using satStateW

/-- `ecdhX86_64` with `vg_ecdh_p521`'s working space, 16 KiB. -/
def ecdhX86_64W : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 66⟩
    let d : Region := ⟨s.gpr .rsi, 66⟩
    let peer : Region := ⟨s.gpr .rdx, 133⟩
    let scratch : Region := ⟨s.gpr .rcx, 16384⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, peer] ∧ s.wr = [out, scratch] ∧ out.Disjoint scratch ∧ out.Disjoint d ∧
      out.Disjoint peer ∧ d.Disjoint scratch ∧ peer.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 66 ≤ 2 ^ 64 ∧ (s.gpr .rcx).toNat + 16384 ≤ 2 ^ 64
  post := ecdhX86_64.post
  pub := ecdhX86_64.pub

theorem impliesW : ecdhX86_64W.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst X86_64.abi 0
    Spec.Ecdh.P521.scratchWords) := by
  exact
    { pre := by
        sig_implies_pre [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.Ecdh.P521.scratchWords, X86_64.abi,
          X86_64.argRegs, ecdhX86_64W, ecdhX86_64, ex]
      post := by
        intro s s' _ h
        sig_post [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.Ecdh.P521.scratchWords, X86_64.abi,
          X86_64.argRegs, ecdhX86_64W, ecdhX86_64, ex]
        simp only [ecdhX86_64W, ecdhX86_64, ex, Spec.P521.curve] at h
        revert h
        generalize Spec.Ecdh.exchange _ _ _ = q
        rcases q with _ | z <;> exact id
      pub := by
        sig_implies_pub [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.Ecdh.P521.scratchWords, X86_64.abi,
          X86_64.argRegs, ecdhX86_64W, ecdhX86_64, ex]
      sat := by
        sig_implies_sat [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.Ecdh.P521.scratchWords, X86_64.abi,
          X86_64.argRegs, satStateW, satState] [satStateW, satState] using satStateW }

/-- Code proven with 8 KiB of working space, with `vg_ecdh_p521`'s. -/
theorem verified_wide {c : Prog isa} {stack : Nat}
    (h : Verified X86_64.target c
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst X86_64.abi stack))
    (hsat : ∃ s, (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst X86_64.abi stack
      Spec.Ecdh.P521.scratchWords).pre s) :
    Verified X86_64.target c (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst X86_64.abi stack
      Spec.Ecdh.P521.scratchWords) :=
  Verified.widen h (fun s => Proof.Ecdh.narrowWr Spec.EcKey.scratchWords s.wr)
    (fun _ hs => (Proof.Ecdh.pre_narrow narrows (by decide) hs).2)
    (fun _ hs => (Proof.Ecdh.pre_narrow narrows (by decide) hs).1)
    (fun _ _ _ h => Proof.Ecdh.post_narrow narrows h)
    (fun _ _ _ _ h => Proof.Ecdh.pub_narrow narrows h) hsat

end VG.Proof.Ecdh.X86_64.P521
