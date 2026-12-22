module

public import VerifiedGarbage.Proof.X25519.Contract
public import VerifiedGarbage.Proof.X25519.X86_64.Main
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.X25519.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.Framework.X86_64.TaintPtr
meta import VerifiedGarbage.Proof.X25519.X86_64.Main
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.X25519.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.TacticTemplate
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintPtr
meta import VerifiedGarbage.Proof.X25519.Contract

/-!
# X25519 on x86-64: `Verified`

Correct as its code with `vg_gf25519_r64_invert`'s inlined, constant time (by
taint tracking, which follows the call: the only branches are on the loop
counters, and every address is an argument plus a constant or a counter),
satisfiability, and the shared contract of `Spec/` with 8 bytes of stack, for
the call's return address (`Verified.of_inline_ct`).
-/

@[expose] public section

namespace VG.Proof.X25519.X86_64

open VG VG.X86_64

/-- A state satisfying the precondition. -/
def satState : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 0x4000 | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x2000, 32⟩, ⟨0x3000, 32⟩]
  wr := [⟨0x1000, 32⟩, ⟨0x4000, 4096⟩]

theorem x25519_implies : Proof.X25519.x25519X86_64.Implies (Proof.X25519.x25519Contract X86_64.abi) := by
  sig_implies [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, X86_64.abi, X86_64.argRegs,
    Proof.X25519.x25519X86_64] [satState] using satState

/-- The contract with 8 bytes of stack, for the call's return address. -/
theorem x25519_implies8 : Proof.X25519.x25519X86_64.Implies (Proof.X25519.x25519Contract X86_64.abi 8) :=
  x25519_implies.stack8_abi (by
    sig_implies_sat [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, X86_64.abi, X86_64.argRegs,
      satState] [satState] using satState)

/-- The output is apart from the call's return address. -/
theorem x25519_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Proof.X25519.x25519Contract X86_64.abi 8).pre s) (hp : Proof.X25519.x25519X86_64.post s b) :
    Proof.X25519.x25519X86_64.post s (b.patch (hole (s.gpr .rsp)) hv u) := by
  obtain ⟨-, hwr, -⟩ := x25519_implies8.pre s hs
  have hb := Clear.wr_bytes (Sig.clear_of_pre hs) (p := s.gpr .rdi) (n := 32)
    (by rw [hwr]; simp) (by decide)
  show Spec.X25519.bytesAt (b.patch _ hv u).mem (s.gpr .rdi) 32 = _
  rw [show Spec.X25519.bytesAt (b.patch _ hv u).mem (s.gpr .rdi) 32 =
    Spec.X25519.bytesAt b.mem (s.gpr .rdi) 32 from bytes_patch hb]
  exact hp

/-- The arguments and `rsp` are public, and `rdi` and `rcx` point at the output and the working
space, where the ladder and the inversion keep `out` (`taintP` follows it). -/
def τX : X86_64.Taint.T :=
  { regs := .ofList [.rdi, .rsi, .rdx, .rcx, .rsp], flags := false, lens := [32, 4096],
    bases := [(.rdi, 0, 0), (.rcx, 1, 0)] }

theorem x25519_agree {s₁ s₂ : State} (h₁ : Proof.X25519.x25519X86_64.pre s₁)
    (h₂ : Proof.X25519.x25519X86_64.pre s₂) (hp : Proof.X25519.x25519X86_64.pub s₁ s₂) :
    X86_64.Taint.Agree τX s₁ s₂ := by
  obtain ⟨p0, p1, p2, p3, p4⟩ := hp
  have wf : ∀ s, Proof.X25519.x25519X86_64.pre s → X86_64.Taint.Wf τX s := by
    intro s hs
    obtain hP := Pre.of s hs
    refine ⟨fun _ => ⟨by simp [hP.wr, τX], by simp [hP.wr, hP.out_sc], by simp [hP.wr]⟩,
      fun p hp => ?_⟩
    simp only [τX, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [X86_64.Taint.region, hP.wr]
  refine ⟨⟨fun r hr => ?_, fun h => by cases h⟩, fun _ => ?_, wf _ h₁, wf _ h₂, ?_, ?_,
    X86_64.Taint.noLo, X86_64.Taint.noXr, X86_64.Taint.noKr⟩
  · simp only [τX, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption
  · rw [(Pre.of _ h₁).wr, (Pre.of _ h₂).wr]
    simp only [outR, scR]
    rw [show s₁.gpr .rdi = s₂.gpr .rdi by with_reducible assumption, show s₁.gpr .rcx = s₂.gpr .rcx by with_reducible assumption]
  · intro sl h; simp [τX] at h
  · intro sl h; simp [τX] at h

theorem x25519_inlineOk : Impl.X25519.X86_64.x25519.InlineOk = true := by lit_decide

theorem x25519_ok [DivstepInv] (s : State) (hs : Proof.X25519.x25519X86_64.pre s) :
    ∃ t s', Exec isa Impl.X25519.X86_64.x25519.inline s t s' ∧ abiPreserved s s' ∧
      Proof.X25519.x25519X86_64.post s s' := by
  obtain ⟨t, s', he, h⟩ := correct baseline_ok (Pre.of s hs)
  exact ⟨t, s', he, abiPreserved_of_exec (by rw [Code.allInstrs_inline]; lit_decide) he h.1, h.2⟩

theorem x25519_ct : ConstantTime isa Proof.X25519.x25519X86_64.pre Proof.X25519.x25519X86_64.pub
    Impl.X25519.X86_64.x25519 :=
  VG.Taint.constantTime (A := taintP) { t := τX }
    (fun _ _ h₁ h₂ hp => (x25519_agree h₁ h₂ hp).toP) (by taint_decide)

theorem x25519_verified [DivstepInv] :
    Verified X86_64.target Impl.X25519.X86_64.x25519 (Proof.X25519.x25519Contract X86_64.abi 8) :=
  Verified.of_inline_ct x25519_inlineOk x25519_ok x25519_ct x25519_implies8
    (fun _ h => Sig.clear_of_pre h) x25519_patch

end VG.Proof.X25519.X86_64
