module

public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.InlineMatch
public import VerifiedGarbage.Proof.Framework.Arm.Inline

/-!
# Code that leaves the frame pointer to frame records (32-bit ARM)

`FpSafe` asks that code write `r11` only to save, set and restore it in a
frame record. Only the wrapper `framed` has one: the code in it never writes
`r11`, which `fpOk` tests of each instruction, for the kernel.
-/

@[expose] public section

namespace VG.Arm

/-- An instruction that neither writes `r11` nor saves a frame record. -/
def Instr.leavesFp : Instr → Bool
  | .mov d _ | .mvn d _ | .dp _ d _ _ | .adds d _ _ | .adc d _ _ | .subs d _ _ | .movw d _ | .movt d _ | .rev d _
  | .addSp d _ | .mul d _ _ | .mla d _ _ _ | .ldr d _ _ | .ldrb d _ _ | .ldrSp d _ | .pop d _ | .adrSym d _
  | .allocDyn _ d _ | .freeDyn d => match d with
    | .r11 => false
    | _ => true
  | .umaal lo hi _ _ => match lo with
    | .r11 => false
    | _ => match hi with
      | .r11 => false
      | _ => true
  | .push rs => match rs with
    | [.r11, .lr] => false
    | _ => true
  | _ => true

/-- `Instr.leavesFp`, with its cases closed (`inline_match%`). -/
def Instr.leavesFpK : Instr → Bool := inline_match% VG.Arm.Instr.leavesFp

theorem Instr.leavesFpK_clobbers {i : Instr} (h : i.leavesFpK = true) : clobbers i .r11 = false := by
  cases i with
  | umaal lo hi _ _ => cases lo <;> cases hi <;> first | rfl | cases h
  | push | alloc | free | cmp | str | strb | blx | align => rfl
  | dp _ d | allocDyn _ d => cases d <;> first | rfl | cases h
  | mov d | mvn d | adds d | adc d | subs d | movw d | movt d | rev d | addSp d | mul d | mla d | ldr d | ldrb d
  | ldrSp d | pop d | adrSym d | freeDyn d => cases d <;> first | rfl | cases h

theorem Instr.leavesFpK_saves {i : Instr} (h : i.leavesFpK = true) : isa.savesFp i = false := by
  cases hs : isa.savesFp i with
  | false => rfl
  | true =>
    simp only at hs
    split at hs <;> first | cases h | cases hs

/-- `c`, and the functions it calls, neither write `r11` nor save a frame
record. Only the kernel evaluates it. -/
noncomputable def fpOk (c : Prog isa) : Bool := c.allInstrs Instr.leavesFpK

theorem fpOk_seq {a b : Prog isa} : fpOk (.seq a b) = (fpOk a && fpOk b) := rfl

theorem fpOk_frame {i j : Instr} {b : Prog isa} : fpOk (.frame i b j) = (i.leavesFpK && fpOk b && j.leavesFpK) := rfl

/-- A block, from its instructions. -/
theorem fpOk_block {is : List Instr} (h : ∀ i ∈ is, i.leavesFpK = true) : fpOk (.block is) = true := by
  rw [fpOk, Code.allInstrs_eq]; exact List.all_eq_true.mpr h

/-- An instruction that does not write `r11` leaves the frame pointer as it
was, in a block or as the push or pop of a frame. -/
theorem keepsFp_of {i : Instr} (h : i.leavesFpK = true) : isa.KeepsFp i := by
  have hc := Instr.leavesFpK_clobbers h
  have hd := dstOf_ne_of_clobbers hc
  refine ⟨fun _ _ e => congrArg (BitVec.setWidth 64) (exec_gpr hc e), fun _ _ e => ?_,
    fun _ _ _ e => congrArg (BitVec.setWidth 64) ((pop_eq e).2.2.2.1 .r11 hd)⟩
  obtain ⟨_, _, _, hg, _⟩ := push_eq e
  exact congrArg (BitVec.setWidth 64) (hg .r11 hd)

/-- `Code.fpSafe`, from its test. -/
theorem fpSafe_of_fpOk {c : Prog isa} (h : fpOk c = true) : c.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false := by
  rw [fpOk, Code.allInstrs_eq, List.all_eq_true] at h
  exact Code.fpSafe_of_instrs fun i hi => ⟨keepsFp_of (h i hi), Instr.leavesFpK_saves (h i hi)⟩

/-- `FpSafe` of verified code from its instructions alone (`Code.fpSafe`):
it returns with the caller's `r11`, as the calling convention preserves it. -/
theorem fpSafe_of_verified {c : Prog isa} {k : Contract isa} (hv : Verified target c k)
    (hs : c.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false) : FpSafe isa c k where
  sets := hs
  kept s _ _ hp e := by
    obtain ⟨_, _, e', ha, _⟩ := hv.1 s hp
    obtain ⟨-, rfl⟩ := Exec.det e e'
    exact congrArg (BitVec.setWidth 64) (ha.1 .r11 (by decide))

end VG.Arm
