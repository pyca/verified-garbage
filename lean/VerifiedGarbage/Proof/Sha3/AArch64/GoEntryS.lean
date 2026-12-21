module

public import VerifiedGarbage.Proof.Sha3.AArch64.ViaS
public import VerifiedGarbage.Proof.Framework.AArch64.GoFill
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Go's frames in code that calls functions by addresses in its frame (AArch64)

`toGo` knows the frames of `viaSAt`'s code if it does those of the code that
calls the functions by name (`goOk_viaSAt`), and of the entry that puts the
addresses in its frame (`goable_entryS`).
-/

@[expose] public section

namespace VG.Proof.Sha3.AArch64

open VG VG.AArch64 VG.AArch64.Scrub VG.Impl.Frame.AArch64
open VG.Impl.Sha3.AArch64 (viaSAt callS entryS enterS leaveDS putAddrs frameDS saveOff fixedFrame frameBytes)

theorem dataOf_viaSAt {L : List String} {f : Nat → String → String} :
    ∀ (c : Prog isa) (d : Nat), dataOf (viaSAt L d c f) = dataOf c
  | .block _, _ => rfl
  | .seq x y, d | .ite _ x y, d => by simp only [viaSAt, dataOf, dataOf_viaSAt x, dataOf_viaSAt y]
  | .loop x _, d => dataOf_viaSAt x d
  | .call _ _, _ => by unfold viaSAt; split <;> rfl
  | .frame i x _, d => by
    unfold viaSAt
    split
    · cases i <;> simp only [dataOf, dataOf_viaSAt x]
    · rfl
  | .icall .., _ => rfl

theorem viaSAt_of_calls {L : List String} {f : Nat → String → String} :
    ∀ (c : Prog isa) (d : Nat), calls c = false → viaSAt L d c f = c
  | .block _, _, _ => rfl
  | .seq x y, d, h | .ite _ x y, d, h => by
    simp only [calls, Bool.or_eq_false_iff] at h
    simp only [viaSAt, viaSAt_of_calls x _ h.1, viaSAt_of_calls y _ h.2]
  | .loop x _, d, h => by simp only [viaSAt, viaSAt_of_calls x _ h]
  | .frame _ x _, d, h => by
    unfold viaSAt
    split
    · rw [viaSAt_of_calls x _ h]
    · rfl
  | .call .., _, h | .icall .., _, h => by cases h

private theorem room_mono {d a b l M : Nat} (h : a ≤ b) (hb : d + 16 * b + l ≤ M) : d + 16 * a + l ≤ M :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 16 h) d) l) hb

theorem goOk_viaSAt {L : List String} {f : Nat → String → String} : ∀ (c : Prog isa) (k d : Nat), goOk k c = true →
    d + 16 * c.aarch64Depth + 8 * L.length ≤ 16384 → goOk k (viaSAt L d c f) = true
  | .block _, _, _, h, _ => h
  | .seq x y, k, d, h, hd => by
    simp only [goOk, Bool.and_eq_true] at h
    simp only [viaSAt, goOk, dataOf_viaSAt, goOk_viaSAt (L := L) (f := f) x k d h.1.1 (room_mono (Nat.le_max_left _ _) hd),
      goOk_viaSAt (L := L) (f := f) y k d h.1.2 (room_mono (Nat.le_max_right _ _) hd), h.2, Bool.and_true]
  | .ite _ x y, k, d, h, hd => by
    simp only [goOk, Bool.and_eq_true] at h
    simp only [viaSAt, goOk, goOk_viaSAt (L := L) (f := f) x k d h.1.2 (room_mono (Nat.le_max_left _ _) hd),
      goOk_viaSAt (L := L) (f := f) y k d h.2 (room_mono (Nat.le_max_right _ _) hd), h.1.1, Bool.and_true]
  | .loop x _, k, d, h, hd => by
    simp only [goOk, Bool.and_eq_true] at h
    simp only [viaSAt, goOk, dataOf_viaSAt, goOk_viaSAt (L := L) (f := f) x k d h.1.2 hd, h.1.1, h.2, Bool.and_true]
  | .frame i x j, k, d, h, hd => by
    unfold goOk at h
    split at h <;> rename_i e <;> cases e
    · rename_i k _ _ n m
      simp only [Bool.and_eq_true] at h
      have hn := beq_iff_eq.mp h.1.1.2
      simp only [Code.aarch64Depth, Instr.frameUnits] at hd
      have hr := goOk_viaSAt (L := L) (f := f) x (k - n) (d + n) h.2 (by omega_using [hd, hn])
      rw [show viaSAt L d (.frame (.alloc n) x (.free m)) f = .frame (.alloc n) (viaSAt L (d + n) x f) (.free m) from rfl]
      simp only [goOk, hr, h.1, Bool.and_true]
    · cases h
  | .icall .., _, _, h, _ => h
  | .call m b, k, d, h, hd => by
    rw [goOk_call, Bool.and_eq_true] at h
    obtain rfl := beq_iff_eq.mp h.1
    replace h := h.2
    simp only [Code.aarch64Depth] at hd
    unfold viaSAt
    split
    · rename_i hm
      have hm : L.idxOf m < L.length := List.idxOf_lt_length_of_mem (by simpa using hm)
      have hi : goOk 0 (.icall (.blr .x16) m b (.block [])) = true := by rw [goOk_icall, h]; rfl
      have ho : slotI (.ldrSp .x16 (d + 8 * L.idxOf m)) = true := decide_eq_true (by omega_using [hm, hd])
      rw [callS, goOk, hi, goOk, List.all_cons, ho]
      rfl
    · rw [goOk_call]
      cases hcb : calls b
      · rw [viaSAt_of_calls b d hcb, h]; rfl
      have ih : ∀ b' k' d', sizeOf b' < sizeOf b → goOk k' b' = true → d' + 16 * b'.aarch64Depth + 8 * L.length ≤ 16384 →
          goOk k' (viaSAt L d' b' f) = true := fun b' k' d' _ => goOk_viaSAt b' k' d'
      have g := goFnShape h
      generalize goFn b = x at g
      cases g with
      | two h₁ h₂ h₃ =>
        rename_i b
        have hd' : d + 16 * (b.aarch64Depth + 2) + 8 * L.length ≤ 16384 := by
          rwa [depth_framed, depth_framed] at hd
        have h₄ := ih b _ (d + 16 + 16) (by simp only [framed, Code.frame.sizeOf_spec, Code.seq.sizeOf_spec]; omega) h₃ (by omega_using [hd'])
        have h₅ := dataOf_viaSAt (L := L) (f := f) b (d + 16 + 16)
        rw [show viaSAt L d (framed (framed b)) f = framed (framed (viaSAt L (d + 16 + 16) b f)) from rfl,
          goFnOk_two (by rw [h₅]; exact h₁) (by rw [h₅]; exact h₂) (by rw [h₅]; exact h₄)]
        rfl
      | one h₁ h₂ =>
        rename_i b
        have hd' : d + 16 * (b.aarch64Depth + 1) + 8 * L.length ≤ 16384 := by rwa [depth_framed] at hd
        have h₄ := ih b _ (d + 16) (by simp only [framed, Code.frame.sizeOf_spec, Code.seq.sizeOf_spec]; omega) h₂ (by omega_using [hd'])
        rw [show viaSAt L d (framed b) f = framed (viaSAt L (d + 16) b f) from rfl,
          goFnOk_one ((dataOf_viaSAt b _).trans h₁) h₄]
        rfl
      | leaf => cases hcb
      | plain _ h₂ => rw [h₂] at hcb; cases hcb
termination_by c => sizeOf c
decreasing_by all_goals simp_wf; omega

theorem putAddrs_slotI : ∀ (S : List String) (i : Nat), i + S.length ≤ 2048 → (putAddrs i S).all slotI = true
  | [], _, _ => rfl
  | _ :: S, i, h => by
    simp only [List.length_cons] at h
    simp only [putAddrs, List.all_append, List.all_cons, List.all_nil, putAddrs_slotI S (i + 1) (by omega_using [h]), slotI,
      show decide (8 * i < 16384) = true from decide_eq_true (by omega_using [h])]
    rfl

theorem goOk_entryS {S : List String} (hS : S.length ≤ 20) {name : String} {b : Prog isa} (hb : goFnOk b = true) :
    goable (entryS S [] name b) = true := by
  have hD : dataOf (entryS S [] name b) = frameDS S.length 0 := by
    simp only [entryS, dataOf, List.length_nil, Nat.max_self, Nat.add_zero]
  have hF : frameDS S.length 0 % 16 = 0 ∧ frameDS S.length 0 ≤ 208 ∧ saveOff S.length < 16384 := by
    simp only [frameDS, saveOff]; omega_using [hS]
  have hc : goOk 0 (.call name b) = true := by rw [goOk_call, hb]; rfl
  have he : (enterS S []).all slotI = true := by
    rw [enterS, List.all_cons, show slotI (.strSp .x30 (saveOff S.length)) = true from decide_eq_true hF.2.2]
    exact putAddrs_slotI S 0 (by omega_using [hS])
  have hl : (leaveDS [] S.length).all slotI = true := by
    rw [show leaveDS [] S.length = [.ldrSp .x30 (saveOff S.length)] from rfl, List.all_cons,
      show slotI (.ldrSp .x30 (saveOff S.length)) = true from decide_eq_true hF.2.2]
    rfl
  rw [goable, hD]
  simp only [entryS, List.length_nil, goOk, Nat.sub_self, hc, he, hl, hF.1, hF.2.1, Nat.le_refl, dataOf, decide_true,
    beq_self_eq_true, Bool.and_true, Bool.true_or]
end VG.Proof.Sha3.AArch64
