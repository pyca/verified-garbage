module

public import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubChecks
import VerifiedGarbage.Proof.Framework.X86_64.Depth
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.Semantics

/-!
# Code that leaves `rbp` alone

`rbp` is the caller's frame pointer throughout code of which no instruction
writes it (`noFp`), so the invariants of its proof need not say so:
`WP.gprPreserved_fp` adds it to what the proof shows of the other registers
the calling convention preserves.
-/

@[expose] public section

namespace VG.X86_64

/-- No instruction of `c`, or of the functions it calls, writes `rbp`. -/
def noFp (c : Prog isa) : Bool := c.all fun i => !Taint.clobbers i .rbp

theorem Exec.fp {c : Prog isa} (hc : noFp c = true) {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    s'.gpr .rbp = s.gpr .rbp :=
  Exec.gpr (fun i hi => by simpa using Code.all_instrs hc i hi) h

/-- `noFp`, from every instruction. -/
theorem noFp_of_instrs {c : Prog isa} (h : ∀ i ∈ instrs c, Taint.clobbers i .rbp = false) : noFp c = true :=
  Code.all_of_allInstrs (by
    rw [Code.allInstrs_eq, List.all_eq_true]
    exact fun i hi => by rw [h i hi]; rfl)

/-- A test of every instruction that includes `noFp`'s, split. -/
theorem allInstrs_and_fp {c : Prog isa} {p : Instr → Bool}
    (h : c.allInstrs (fun i => p i && !Taint.clobbers i .rbp) = true) : c.allInstrs p = true ∧ noFp c = true := by
  rw [Code.allInstrs_eq, List.all_eq_true] at h
  refine ⟨(Code.allInstrs_eq _ c).trans (List.all_eq_true.mpr fun i hi => ?_), noFp_of_instrs fun i hi => ?_⟩
  · have := h i hi; simp only [Bool.and_eq_true] at this; exact this.1
  · have := h i hi; simp only [Bool.and_eq_true] at this; simpa using this.2

/-- An instruction that does not write `rbp` leaves the frame pointer as it
was, in a block or as the push or pop of a frame. -/
theorem keepsFp_of {i : Instr} (h : Taint.clobbers i .rbp = false) : isa.KeepsFp i where
  exec _ _ e := exec_gpr h e
  push _ _ e := by
    obtain ⟨_, _, _, hg, _⟩ := push_eq e
    exact hg .rbp h
  pop _ _ _ e := (pop_eq e).2.2.2.1 .rbp (by decide) h

/-- An instruction that does not write `rbp` saves no frame record: a push of
`rbp` alone counts as writing it (`Taint.clobbers`), and its pop does write it. -/
theorem savesFp_of {i : Instr} (h : Taint.clobbers i .rbp = false) : isa.savesFp i = false := by
  cases i with
  | push rs =>
    rcases rs with _ | ⟨r, _ | ⟨_, _⟩⟩
    · rfl
    · cases r <;> first | rfl | exact absurd h (by decide)
    · cases r <;> rfl
  | pop d k =>
    cases d <;> first | rfl | exact absurd h (by simp [Taint.clobbers]) | (rcases k with _ | _ | _ <;> rfl)
  | _ => rfl

/-- Code of which no instruction writes `rbp` keeps the frame pointer, the
caller's, at every instruction and on return. -/
theorem fpSafe_of_noFp {c : Prog isa} {k : Contract isa} (h : noFp c = true) : FpSafe isa c k where
  sets := Code.fpSafe_of_instrs fun i hi =>
    have hi : Taint.clobbers i .rbp = false := by simpa using Code.all_instrs h i hi
    ⟨keepsFp_of hi, savesFp_of hi⟩
  kept _ _ _ _ e := Exec.fp h e

/-- `FpSafe` of verified code from its instructions alone (`Code.fpSafe`):
it returns with the caller's `rbp`, as the calling convention preserves it. -/
theorem fpSafe_of_verified {c : Prog isa} {k : Contract isa} (hv : Verified target c k)
    (hs : c.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false) : FpSafe isa c k where
  sets := hs
  kept s _ _ hp e := by
    obtain ⟨_, _, e', ha, _⟩ := hv.1 s hp
    obtain ⟨-, rfl⟩ := Exec.det e e'
    exact ha.1 .rbp (by decide)

/-- What code that never writes `rbp` leaves may be shown from `rbp` being as it was. -/
theorem WP.of_fp {c : Prog isa} (hc : noFp c = true) {s : State} {Q : State → Prop}
    (h : WP isa c s fun s' => s'.gpr .rbp = s.gpr .rbp → Q s') : WP isa c s Q :=
  let ⟨t, s', e, q⟩ := h
  ⟨t, s', e, q (Exec.fp hc e)⟩

/-- `gprPreserved`, but for `rbp`. -/
def gprPreservedButFp (s s' : State) : Prop :=
  (∀ r ∈ calleeSaved, r ≠ .rbp → s'.gpr r = s.gpr r) ∧
    s'.mem.readW (s.gpr .rsp) 64 = s.mem.readW (s.gpr .rsp) 64

theorem gprPreservedButFp.of_fp {s s' : State} (h : gprPreservedButFp s s') (hbp : s'.gpr .rbp = s.gpr .rbp) :
    gprPreserved s s' := by
  refine ⟨fun r hr => ?_, h.2⟩
  by_cases e : r = .rbp
  · rw [e, hbp]
  · exact h.1 r hr e

theorem WP.gprPreserved_fp {c : Prog isa} (hc : noFp c = true) {s : State} {Q : State → Prop}
    (h : WP isa c s fun s' => gprPreservedButFp s s' ∧ Q s') : WP isa c s fun s' => gprPreserved s s' ∧ Q s' := by
  refine WP.of_fp hc (WP.mono h fun s' ⟨⟨hr, hm⟩, q⟩ hbp => ⟨⟨fun r hr' => ?_, hm⟩, q⟩)
  by_cases h : r = .rbp
  · rw [h, hbp]
  · exact hr r hr' h

/-- `abiPreserved_of_exec`, for code that never writes `rbp` either. -/
theorem abiPreserved_of_exec_fp {c : Prog isa} (hc : c.allInstrs (fun i => !loadsMxcsr i) = true)
    (hf : noFp c = true) {s s' : State} {t : List Leak} (he : Exec isa c s t s') (h : gprPreservedButFp s s') :
    abiPreserved s s' := by
  refine abiPreserved_of_exec hc he ⟨fun r hr => ?_, h.2⟩
  by_cases hb : r = .rbp
  · rw [hb, Exec.fp hf he]
  · exact h.1 r hr hb

end VG.X86_64
