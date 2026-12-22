module

public import VerifiedGarbage.Proof.X25519.Contract
public import VerifiedGarbage.Proof.Xdh.X86_64
public import VerifiedGarbage.Proof.X25519.X86_64.Ifma.Verified
public import VerifiedGarbage.Spec.X25519.Contract
import VerifiedGarbage.Proof.Framework.X86_64.TaintPtr
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintPtr
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Proof.X25519.X86_64.Adx.Verified
public import VerifiedGarbage.Proof.X25519.X86_64.Verified
import VerifiedGarbage.Proof.X25519.X86_64.Lit
import VerifiedGarbage.Proof.X25519.X86_64.Adx.Lit
import VerifiedGarbage.Proof.X25519.X86_64.Ifma.Lit
public import VerifiedGarbage.Impl.X25519.X86_64.InvCall
import VerifiedGarbage.Proof.X25519.X86_64.InvCallLit
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Xdh.X86_64
meta import VerifiedGarbage.Proof.X25519.X86_64.Ifma.Verified
meta import VerifiedGarbage.Spec.X25519.Contract
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.PowLit
meta import VerifiedGarbage.Proof.X25519.X86_64.Adx.Verified
meta import VerifiedGarbage.Proof.X25519.X86_64.Verified
meta import VerifiedGarbage.Proof.X25519.X86_64.Lit
meta import VerifiedGarbage.Proof.X25519.X86_64.Adx.Lit
meta import VerifiedGarbage.Proof.X25519.X86_64.Ifma.Lit
meta import VerifiedGarbage.Impl.X25519.X86_64.InvCall
meta import VerifiedGarbage.Proof.X25519.X86_64.InvCallLit
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.X25519.Contract

/-!
# X25519 exchange, with RFC 7748's check, on x86-64

Untrusted: everything here is checked by Lean. Each implementation of
`vg_x25519` is a callee of `Impl.Xdh.X86_64.exchange` by its shared contract
(`callee`), so `vg_x25519_exchange`, which calls it and checks its result
(`Proof/Xdh/X86_64.lean`), is `Verified` against its shared contract, with
the 32 bytes of stack its frame, its call and its callee's calls use
(`exchange_verified`).

Each implementation is emitted with its inversion's divsteps called
(`Impl/X25519/X86_64/InvCall.lean`): inlined, with the code of those calls
in place, it is the code the proofs of `vg_x25519` run (`x25519C_join` and
the others), so it is verified with 16 bytes of stack, for calls two deep
(`x25519C_verified_of`).
-/

@[expose] public section

namespace VG.Proof.X25519.X86_64.Exchange

open VG VG.X86_64 VG.Proof.Xdh.X86_64

/-! ## The implementations as emitted -/

/-- The contract with 16 bytes of stack, for the return addresses of calls two deep. -/
theorem x25519_implies16 : Proof.X25519.x25519X86_64.Implies (Proof.X25519.x25519Contract X86_64.abi 16) :=
  x25519_implies.stack16_abi (by
    sig_implies_sat [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, X86_64.abi, X86_64.argRegs,
      satState] [satState] using satState)

/-- The output is apart from the calls' return addresses. -/
theorem x25519_patch16 (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Proof.X25519.x25519Contract X86_64.abi 16).pre s) (hp : Proof.X25519.x25519X86_64.post s b) :
    Proof.X25519.x25519X86_64.post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  obtain ⟨-, hwr, -⟩ := x25519_implies16.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre (d := 1) hs) (p := s.gpr .rdi) (n := 32)
    (by rw [hwr]; simp) (by decide)
  show Spec.X25519.bytesAt (b.patch _ hv u).mem (s.gpr .rdi) 32 = _
  rw [show Spec.X25519.bytesAt (b.patch _ hv u).mem (s.gpr .rdi) 32 =
    Spec.X25519.bytesAt b.mem (s.gpr .rdi) 32 from bytes_patch hb]
  exact hp

/-- An implementation of `vg_x25519` as emitted, `c`, is verified with 16 bytes of
stack if, inlined with the code of its calls of `vg_gf25519_divsteps14` in place, it is the
code `old.inline` that the proofs run. -/
theorem x25519C_verified_of {c old : Prog isa}
    (hj : (c.joinCallsTo "vg_gf25519_divsteps14").inlineAll = old.inline) (hc : c.InlineOkN 2 = true)
    (hok : ∀ s, Proof.X25519.x25519X86_64.pre s → ∃ t s', Exec isa old.inline s t s' ∧ abiPreserved s s' ∧
      Proof.X25519.x25519X86_64.post s s')
    (hct : ConstantTime isa Proof.X25519.x25519X86_64.pre Proof.X25519.x25519X86_64.pub c) :
    Verified X86_64.target c (Proof.X25519.x25519Contract X86_64.abi 16) :=
  Verified.of_same_ct (SameRuns.of_joinCallsTo hj) hc (by decide) hok hct x25519_implies16
    (fun _ h => Sig.clearN_of_pre (d := 1) h) x25519_patch16

theorem x25519C_join : (Impl.X25519.X86_64.x25519C.joinCallsTo "vg_gf25519_divsteps14").inlineAll =
    Impl.X25519.X86_64.x25519.inline := by kernel_rfl

theorem x25519AdxC_join : (Impl.X25519.X86_64.x25519AdxC.joinCallsTo "vg_gf25519_divsteps14").inlineAll =
    Impl.X25519.X86_64.x25519Adx.inline := by kernel_rfl

theorem x25519IfmaC_join : (Impl.X25519.X86_64.x25519IfmaC.joinCallsTo "vg_gf25519_divsteps14").inlineAll =
    Impl.X25519.X86_64.x25519Ifma.inline := by kernel_rfl

theorem x25519C_inlineOk : Impl.X25519.X86_64.x25519C.InlineOkN 2 = true := by lit_decide

theorem x25519AdxC_inlineOk : Impl.X25519.X86_64.x25519AdxC.InlineOkN 2 = true := by lit_decide

theorem x25519IfmaC_inlineOk : Impl.X25519.X86_64.x25519IfmaC.InlineOkN 2 = true := by lit_decide

theorem x25519C_ct : ConstantTime isa Proof.X25519.x25519X86_64.pre Proof.X25519.x25519X86_64.pub
    Impl.X25519.X86_64.x25519C :=
  VG.Taint.constantTime (A := taintP) { t := τX }
    (fun _ _ h₁ h₂ hp => (x25519_agree h₁ h₂ hp).toP) (by taint_decide)

theorem x25519AdxC_ct : ConstantTime isa Proof.X25519.x25519X86_64.pre Proof.X25519.x25519X86_64.pub
    Impl.X25519.X86_64.x25519AdxC :=
  VG.Taint.constantTime (A := taintP) { t := τX }
    (fun _ _ h₁ h₂ hp => (x25519_agree h₁ h₂ hp).toP) (by taint_decide)

theorem x25519IfmaC_ct : ConstantTime isa Proof.X25519.x25519X86_64.pre Proof.X25519.x25519X86_64.pub
    Impl.X25519.X86_64.x25519IfmaC :=
  VG.Taint.constantTime (A := taintP) { t := τX }
    (fun _ _ h₁ h₂ hp => (x25519_agree h₁ h₂ hp).toP) (by taint_decide)

section
variable [VG.Proof.X25519.X86_64.DivstepInv]

theorem x25519C_verified : Verified X86_64.target Impl.X25519.X86_64.x25519C (Proof.X25519.x25519Contract X86_64.abi 16) :=
  x25519C_verified_of x25519C_join x25519C_inlineOk x25519_ok x25519C_ct

theorem x25519AdxC_verified :
    Verified X86_64.target Impl.X25519.X86_64.x25519AdxC (Proof.X25519.x25519Contract X86_64.abi 16) :=
  x25519C_verified_of x25519AdxC_join x25519AdxC_inlineOk x25519Adx_ok x25519AdxC_ct

theorem x25519IfmaC_verified :
    Verified X86_64.target Impl.X25519.X86_64.x25519IfmaC (Proof.X25519.x25519Contract X86_64.abi 16) :=
  x25519C_verified_of x25519IfmaC_join x25519IfmaC_inlineOk x25519Ifma_ok x25519IfmaC_ct

end

/-! ## The exchange -/

theorem callee {c : Prog isa} (hv : Verified X86_64.target c (Proof.X25519.x25519Contract X86_64.abi 16))
    (hn : NoSp c) (hd : c.depth ≤ 2) : Callee 32 4096 16 Spec.X25519.x25519 c (Proof.X25519.x25519Contract X86_64.abi 16) where
  hv := hv.1
  hct := hv.2.1
  pre s h := by
    obtain ⟨rd, wr, d1, d2, d3, d4, d5, r1, r2, r3, r4, k1, k2, k3, k4, b0, b1, b2, b3, stk⟩ := h
    sig_pre [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, X86_64.abi, X86_64.argRegs]
    sig_reduce [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, X86_64.abi, X86_64.argRegs, stackBelow, List.getD]
    sig_and_intros
    all_goals first
      | with_reducible assumption
      | trivial
      | omega
      | exact Region.Disjoint.symm ‹_›
  post s s' h := by
    sig_post [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, X86_64.abi, X86_64.argRegs] at h
    exact h
  pub s₁ s₂ h := by
    obtain ⟨qsp, q0, q1, q2, q3, q4⟩ := h
    sig_pub [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, X86_64.abi, X86_64.argRegs]
    sig_reduce [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, X86_64.abi, X86_64.argRegs]
    sig_and_intros
    all_goals first | with_reducible assumption | trivial
  noSp := hn
  depth := by omega_using [hd]
  small := by decide

/-- `vg_x25519_exchange` calling `c`, an implementation of `vg_x25519`, as `name`. -/
theorem exchange_verified {c : Prog isa} (name : String)
    (hv : Verified X86_64.target c (Proof.X25519.x25519Contract X86_64.abi 16)) (hn : NoSp c) (hd : c.depth ≤ 2) :
    Verified X86_64.target (Impl.Xdh.X86_64.exchange name c 32) (Spec.X25519.exchangeContract X86_64.abi 32) :=
  Verified.of_correct (k := exContract 32 4096 16 Spec.X25519.x25519) (exchange_correct (callee hv hn hd) (by decide))
    (exchange_ct (callee hv hn hd) ⟨_, by taint_decide⟩) (by
      contract_implies [Spec.X25519.exchangeContract, Spec.X25519.exchangeSig, Proof.X25519.x25519Sig,
        Proof.Xdh.X86_64.exContract, Proof.Xdh.X86_64.Pre, Proof.Xdh.X86_64.ExPost, Proof.Xdh.X86_64.Pub,
        Proof.Xdh.X86_64.outR, Proof.Xdh.X86_64.scR, Proof.Xdh.X86_64.ptR, Proof.Xdh.X86_64.wsR,
        Proof.Xdh.X86_64.retR, Proof.Xdh.X86_64.stkR, X86_64.abi, X86_64.argRegs, stackBelow]
        [Proof.X25519.X86_64.satState] using Proof.X25519.X86_64.satState)

section
variable [VG.Proof.X25519.X86_64.DivstepInv]

theorem exchange_baseline :
    Verified X86_64.target (Impl.Xdh.X86_64.exchange "vg_x25519" Impl.X25519.X86_64.x25519C 32)
      (Spec.X25519.exchangeContract X86_64.abi 32) :=
  exchange_verified _ x25519C_verified (NoSp.of_all (by lit_decide)) (by lit_decide)

theorem exchange_adx :
    Verified X86_64.target (Impl.Xdh.X86_64.exchange "vg_x25519_adx" Impl.X25519.X86_64.x25519AdxC 32)
      (Spec.X25519.exchangeContract X86_64.abi 32) :=
  exchange_verified _ x25519AdxC_verified (NoSp.of_all (by lit_decide)) (by lit_decide)

theorem exchange_ifma :
    Verified X86_64.target (Impl.Xdh.X86_64.exchange "vg_x25519_ifma" Impl.X25519.X86_64.x25519IfmaC 32)
      (Spec.X25519.exchangeContract X86_64.abi 32) :=
  exchange_verified _ x25519IfmaC_verified (NoSp.of_all (by lit_decide)) (by lit_decide)

end

end VG.Proof.X25519.X86_64.Exchange
