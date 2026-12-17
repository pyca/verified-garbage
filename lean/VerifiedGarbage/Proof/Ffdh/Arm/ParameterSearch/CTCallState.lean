module

public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.CTState
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.CallGeometry
public import VerifiedGarbage.Proof.Framework.Arm.Call

/-! The two candidate calls share the same public search point and native argument snapshot. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.X25519.Arm
open VG.Proof.Ffdh.Arm.KeySearch (Pins)
open VG.Proof.Ffdh.Arm.ParameterCandidate (TrialAddr)

def ReadyCT (q : SearchPoint) (s : State) : Prop :=
  LiveCT q s ∧ q.used + q.inputs.c.length ≤ q.inputs.c.bytes.length ∧ TrialAddr q.inputs.c s

def AllocatedCT (q : SearchPoint) (s : State) : Prop :=
  ∃ original, ReadyCT q original ∧ s = allocated 24 original

def CallCT (q : SearchPoint) (s : State) : Prop :=
  ∃ original, LiveCT q original ∧ q.used + q.inputs.c.length ≤ q.inputs.c.bytes.length ∧
    ArgumentContext q.inputs q.used s ∧
    s.mem = callMem q.inputs q.used original.mem (original.sp - 24#32) ∧
    Rest [.r0, .r1, .r2, .r3, .r9, .r12] (allocated 24 original) s ∧ TrialAddr q.inputs.c s

theorem allocated_pins : Pins AllocatedCT [.r4] := by
  rintro q s t ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ r hr
  have h12 : r ≠ .r12 := by revert r; decide
  rw [allocated_gpr _ _ h12, allocated_gpr _ _ h12]
  exact live_pins q a b ha.1 hb.1 r hr

end VG.Proof.Ffdh.Arm.ParameterSearch
