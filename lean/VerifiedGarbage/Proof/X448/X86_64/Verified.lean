module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.X448.Contract
public import VerifiedGarbage.Proof.X448.X86_64.Main
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Framework.X86_64.Parts
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.X448.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.X448.X86_64.Main
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.X448.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.X448.Contract

/-!
# X448 on x86-64: `Verified`, of `vg_x448` and `vg_x448_base`

Correct as its code with its calls inlined (`correct_flat`),
constant time (by taint tracking, which follows the call: the only branches
are on the loop counters, and every address is an argument plus a constant or
a counter), satisfiability, and the shared contract of `Spec/` with 16 bytes
of stack, for the calls' return addresses (`Verified.of_same_ct`).
-/

@[expose] public section

namespace VG.Proof.X448.X86_64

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
  rd := [⟨0x2000, 56⟩, ⟨0x3000, 56⟩]
  wr := [⟨0x1000, 56⟩, ⟨0x4000, 8192⟩]

theorem baseline_keepsX : SqrKeepsX Impl.X448.X86_64.baseline := by
  unfold SqrKeepsX; lit_decide

theorem x448_checks : Impl.X448.X86_64.x448.InlineOkNB 2 (bMx + bFp) = true := by lit_decide

theorem x448_inlineOk : Impl.X448.X86_64.x448.InlineOkN 2 = true := Code.inlineOkN_of_B x448_checks

theorem x448_ok (s : State) (hs : Proof.X448.x448X86_64.pre s) :
    ∃ t s', Exec isa (Impl.X448.X86_64.x448Flat Impl.X448.X86_64.baseline Impl.X448.X86_64.baselineCall "").inlineAll s t s' ∧ abiPreserved s s' ∧
      Proof.X448.x448X86_64.post s s' := by
  obtain ⟨t, s', he, h⟩ := correct_flat baseline_ok baseline_keepsX baselineCall_ok baselineCall_scal
    (keepField_ok baselineCall_ok baselineCall_scal fun hs _ _ ho ha => baseline_ok.a24 hs ho ha) "" (Pre.of s hs)
  have he' := x448With_same baselineParts_flat _ _ _ _ he
  exact ⟨t, s', he, abiPreserved_of_exec (c := Impl.X448.X86_64.x448.inlineAll)
    (Code.allInstrs_inlineAll (Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkNB x448_checks))) he' h.1, h.2⟩

/-- The code without its displacements: from a taint that knows no region
bases, the analysis does not read them (`Proof/Framework/X86_64/TaintErase.lean`),
and the field arithmetic is then the same few blocks, each a constant
(`materialize_shared`) whose analysis from the same taint the kernel evaluates
once. -/
def x448Erased : Prog isa := Code.erase Impl.X448.X86_64.x448

materialize_shared x448Erased

/-- Constant time by the analysis of the code without its displacements (`x448Erased`). -/
theorem x448_ct : ConstantTime isa Proof.X448.x448X86_64.pre Proof.X448.x448X86_64.pub
    Impl.X448.X86_64.x448 := by
  refine VG.Taint.constantTime_mapBlocks (c' := x448Erased) taintS_eraseInv
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .rsp]) rfl ?_ rfl (by taint_decide)
  intro s₁ s₂ _ _ ⟨h0, h1, h2, h3, h4⟩
  refine Taint.agree_ofRegs fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption

theorem x448_implies : Proof.X448.x448X86_64.Implies (Proof.X448.x448Contract X86_64.abi) := by
  sig_implies [Proof.X448.x448Contract, Proof.X448.x448Sig, X86_64.abi, X86_64.argRegs,
    Proof.X448.x448X86_64] [satState] using satState

/-- The contract with 16 bytes of stack, for the calls' return addresses. -/
theorem x448_implies16 : Proof.X448.x448X86_64.Implies (Proof.X448.x448Contract X86_64.abi 16) :=
  x448_implies.stack16_abi (by
    sig_implies_sat [Proof.X448.x448Contract, Proof.X448.x448Sig, X86_64.abi, X86_64.argRegs, satState]
      [satState] using satState)

/-- The output is apart from the call's return address. -/
theorem x448_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Proof.X448.x448Contract X86_64.abi 16).pre s) (hp : Proof.X448.x448X86_64.post s b) :
    Proof.X448.x448X86_64.post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  obtain ⟨-, hwr, -⟩ := x448_implies16.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre (d := 1) hs) (p := s.gpr .rdi) (n := 56)
    (by rw [hwr]; simp) (by decide)
  show Spec.X448.bytesAt (b.patch _ hv u).mem (s.gpr .rdi) 56 = _
  rw [show Spec.X448.bytesAt (b.patch _ hv u).mem (s.gpr .rdi) 56 = Spec.X448.bytesAt b.mem (s.gpr .rdi) 56
    from bytes_patch hb]
  exact hp

theorem x448_verified :
    Verified X86_64.target Impl.X448.X86_64.x448 (Proof.X448.x448Contract X86_64.abi 16) :=
  Verified.of_same_ct (b := (Impl.X448.X86_64.x448Flat Impl.X448.X86_64.baseline Impl.X448.X86_64.baselineCall "").inlineAll)
    (x448With_same baselineParts_flat _) x448_inlineOk (by decide) x448_ok x448_ct x448_implies16
    (fun _ h => Sig.clearN_of_pre (d := 1) h) x448_patch

/-! ## `vg_x448_base` -/

/-- A state satisfying `vg_x448_base`'s precondition. -/
def satBaseState : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x4000 | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x2000, 56⟩]
  wr := [⟨0x1000, 56⟩, ⟨0x4000, 8192⟩]

theorem x448Base_checks : Impl.X448.X86_64.x448Base.InlineOkNB 2 (bMx + bFp) = true := by lit_decide

theorem x448Base_inlineOk : Impl.X448.X86_64.x448Base.InlineOkN 2 = true := Code.inlineOkN_of_B x448Base_checks

theorem x448Base_ok (s : State) (hs : Proof.X448.x448BaseX86_64.pre s) :
    ∃ t s', Exec isa (Impl.X448.X86_64.x448BaseFlat Impl.X448.X86_64.baseline Impl.X448.X86_64.baselineCall "").inlineAll s t s' ∧ abiPreserved s s' ∧
      Proof.X448.x448BaseX86_64.post s s' := by
  obtain ⟨t, s', he, h⟩ := correctBase_flat baseline_ok baseline_keepsX baselineCall_ok baselineCall_scal
    (keepField_ok baselineCall_ok baselineCall_scal fun hs _ _ ho ha => baseline_ok.a24 hs ho ha) "" (BasePre.of s hs)
  have he' := x448BaseWith_same baselineParts_flat _ _ _ _ he
  exact ⟨t, s', he, abiPreserved_of_exec (c := Impl.X448.X86_64.x448Base.inlineAll)
    (Code.allInstrs_inlineAll (Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkNB x448Base_checks))) he' h.1, h.2⟩

/-- `x448Erased` for `vg_x448_base`. -/
def x448BaseErased : Prog isa := Code.erase Impl.X448.X86_64.x448Base

materialize_shared x448BaseErased

theorem x448Base_ct : ConstantTime isa Proof.X448.x448BaseX86_64.pre Proof.X448.x448BaseX86_64.pub
    Impl.X448.X86_64.x448Base := by
  refine VG.Taint.constantTime_mapBlocks (c' := x448BaseErased) taintS_eraseInv
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rsp]) rfl ?_ rfl (by taint_decide)
  intro s₁ s₂ _ _ ⟨h0, h1, h2, h3⟩
  refine Taint.agree_ofRegs fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> with_reducible assumption

theorem x448Base_implies : Proof.X448.x448BaseX86_64.Implies (Spec.X448.x448BaseContract X86_64.abi) := by
  sig_implies [Spec.X448.x448BaseContract, Spec.X448.x448BaseSig, X86_64.abi, X86_64.argRegs,
    Proof.X448.x448BaseX86_64] [satBaseState] using satBaseState

/-- The contract with 16 bytes of stack, for the calls' return addresses. -/
theorem x448Base_implies16 :
    Proof.X448.x448BaseX86_64.Implies (Spec.X448.x448BaseContract X86_64.abi 16) :=
  x448Base_implies.stack16_abi (by
    sig_implies_sat [Spec.X448.x448BaseContract, Spec.X448.x448BaseSig, X86_64.abi, X86_64.argRegs,
      satBaseState] [satBaseState] using satBaseState)

/-- The output is apart from the call's return address. -/
theorem x448Base_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Spec.X448.x448BaseContract X86_64.abi 16).pre s) (hp : Proof.X448.x448BaseX86_64.post s b) :
    Proof.X448.x448BaseX86_64.post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  obtain ⟨-, hwr, -⟩ := x448Base_implies16.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre (d := 1) hs) (p := s.gpr .rdi) (n := 56)
    (by rw [hwr]; simp) (by decide)
  show Spec.X448.bytesAt (b.patch _ hv u).mem (s.gpr .rdi) 56 = _
  rw [show Spec.X448.bytesAt (b.patch _ hv u).mem (s.gpr .rdi) 56 = Spec.X448.bytesAt b.mem (s.gpr .rdi) 56
    from bytes_patch hb]
  exact hp

theorem x448Base_verified :
    Verified X86_64.target Impl.X448.X86_64.x448Base (Spec.X448.x448BaseContract X86_64.abi 16) :=
  Verified.of_same_ct (b := (Impl.X448.X86_64.x448BaseFlat Impl.X448.X86_64.baseline Impl.X448.X86_64.baselineCall "").inlineAll)
    (x448BaseWith_same baselineParts_flat _) x448Base_inlineOk (by decide) x448Base_ok x448Base_ct x448Base_implies16
    (fun _ h => Sig.clearN_of_pre (d := 1) h) x448Base_patch

end VG.Proof.X448.X86_64
