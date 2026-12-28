module

public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore

/-!
# Code that writes only the high halves of `v8`–`v15`

A caller keeps only the low halves of `v8`–`v15`, so code may keep a value of its own in a high half, by `ins`.
-/

-- separate module: few functions use a high half, and most code's proofs read `VecPreserved`
@[expose] public section

namespace VG.AArch64

/-- The instruction writes no callee-saved vector (`keepsV`), or only the high half of a vector. -/
def keepsVLow (i : Instr) : Bool :=
  match i with
  | .vop (.ins .d2 _ 1 _) => true
  | i => keepsV i

private theorem keepsVLow_lane {i : Instr} (h : keepsVLow i = true) {r : VReg} (hr : r ∈ AArch64.preservedV) : keepsLane r 0 i = true := by
  unfold keepsVLow at h
  split at h
  · simp [keepsLane]
  · have h := keepsV_ne h hr
    unfold keepsLane
    split
    · simp only [vclobbers, vdstOf, VOp.dst, Option.some_beq_some, beq_eq_false_iff_ne, ne_eq] at h
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]
      exact .inl fun e => h e
    iterate 2
      · simp only [vclobbers, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
        exact ⟨Ne.symm h.1, Ne.symm h.2⟩
    iterate 2
      · simp only [vclobbers, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
        exact ⟨⟨⟨Ne.symm h.1.1.1, Ne.symm h.1.1.2⟩, Ne.symm h.1.2⟩, Ne.symm h.2⟩
    · rename_i hp hp' hq hq'
      unfold vclobbers at h
      split at h
      · exact absurd rfl (hp _ _ _ _)
      · exact absurd rfl (hp' _ _ _ _)
      · exact absurd rfl (hq _ _)
      · exact absurd rfl (hq' _ _)
      · rw [beq_eq_false_iff_ne] at h
        rw [Option.all_eq_true]
        exact fun d hd => bne_iff_ne.mpr fun e => h (e ▸ hd)

/-- Code checked by `keepsVLow` preserves what the calling convention does of `v8`–`v15`: their low halves. -/
theorem Exec.preservedV_low {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s') (hc : c.allInstrs keepsVLow = true) :
    ∀ r ∈ AArch64.preservedV, (s'.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64 := fun _ hr =>
  Exec.lane (by decide) (fun i hi => keepsVLow_lane (List.all_eq_true.mp ((Code.allInstrs_eq keepsVLow c) ▸ hc) i hi) hr) h

end VG.AArch64
