module

public import VerifiedGarbage.Proof.Mont.X86.ExponentShift
public import VerifiedGarbage.Proof.Mont.X86.WordOps
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Mont.X86.ExponentWord

/-! # Shifting a number's words down by a bit, in a loop over its words

`shiftDown` computes what `shiftExponent` does: each word but the top one in
a loop, bringing in the next word's low bit, then the top word.
-/

@[expose] public section
namespace VG.Proof.Mont.X86.Dynamic
open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic VG.Proof.Mont
open VG.Proof.Mont.X86

/-- Words each shifted down by a bit, bringing in the next word's low bit
(zero for the top word), are the number halved. -/
theorem val32_halve (m m' : Mem) (base : Addr) : ∀ (k out : Nat),
    (∀ i < k, w32 m' base (out + 4 * i) = w32 m base (out + 4 * i) / 2 +
      2 ^ 31 * (if i + 1 = k then 0 else w32 m base (out + 4 * (i + 1)) % 2)) →
    val32 m' base out k = val32 m base out k / 2
  | 0, _, _ => by simp only [val32, Nat.zero_div]
  | k + 1, out, h => by
    have ih := val32_halve m m' base k (out + 4) fun i hi => by
      have e := h (i + 1) (by omega_using [hi])
      rw [show out + 4 * (i + 1) = out + 4 + 4 * i by omega_using [],
        show out + 4 * (i + 1 + 1) = out + 4 + 4 * (i + 1) by omega_using []] at e
      rw [e]
      simp only [Nat.add_right_cancel_iff]
    have e := h 0 (by omega_using [])
    rw [Nat.mul_zero, Nat.add_zero, show out + 4 * (0 + 1) = out + 4 by omega_using []] at e
    rw [val32, val32, e, ih]
    cases k with
    | zero =>
      rw [ite_eq_left rfl]
      simp only [val32]
      omega_using []
    | succ k =>
      rw [ite_eq_right (by omega_using []), ← val32_parity m base (out + 4) k]
      omega_using []

private theorem writeW_writeW32 (m : Mem) (a : Addr) (v v' : BitVec 32) :
    (m.writeW a v).writeW a v' = m.writeW a v' := by
  funext x
  simp only [Mem.writeW, Mem.write]
  split <;> rfl

/-- The `k` words at `out` (`2 ≤ k`) halved. -/
theorem shiftDown_ok {s : State} {base : Addr} {size k out : Nat} {dd : Nat} (hs : Scr s base size dd)
    (hk : 2 ≤ k) (ho : out + 4 * k ≤ size) :
    WP isa (shiftDown k out) s fun t =>
      Outside base out (4 * k) s.mem t.mem ∧
      val32 t.mem base out k = val32 s.mem base out k / 2 ∧
      Keeps [.eax, .edx, .ebp] s t := by
  have hn := hs.nowrap
  unfold shiftDown
  refine WP.seq (wordLoop_ok (fun j t => Keeps [.eax, .edx, .ebp] s t ∧
      Outside base out (4 * j) s.mem t.mem ∧
      ∀ i < j, w32 t.mem base (out + 4 * i) =
        w32 s.mem base (out + 4 * i) / 2 + 2 ^ 31 * (w32 s.mem base (out + 4 * (i + 1)) % 2))
    (by decide) (by omega_using [hk]) (by have := hs.size_lt; omega_using [ho, hn])
    (fun j u u' ⟨K, O, W⟩ ⟨hm, hr, hw, hg⟩ =>
      ⟨⟨fun r h => (hg r (by simp_all)).trans (K.1 r h), hr.trans K.2.1, hw.trans K.2.2⟩,
        hm ▸ O, hm ▸ W⟩)
    ⟨Keeps.refl _ _, VG.Proof.Mont.Outside.refl _ _ _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun j hj t ⟨K, O, W⟩ ej => ?_) (fun u ⟨K, O, W⟩ => ?_))
  · have ht := hs.of_keeps K (by decide)
    refine wp_movS (readSrc_w ht ej (d := out) (by omega_using [ho, hj])) fun s₁ u₁ _ => ?_
    refine wp_shr (by decide) fun s₂ u₂ _ => ?_
    have k₂ : Keeps [.eax] t s₂ := (u₁.keeps.mono (by decide)).widen u₂.keeps
    have hs₂ := ht.of_keeps k₂ (by decide)
    have ej₂ : At .edx (k - 1) j s₂ := ej.keep (k₂.1 _ (by decide)) (k₂.1 _ (by decide))
    refine wp_storeS (hs₂.ea_w ej₂ (d := out) (by omega_using [ho, hj]))
      (hs₂.write (d := out + 4 * j) (n := 4) (by omega_using [ho, hj])) fun s₃ m₃ => ?_
    have hs₃ := hs₂.of_keeps (m₃.keeps []) (by decide)
    have ej₃ : At .edx (k - 1) j s₃ := ej₂.keep (by rw [m₃.gpr]) (by rw [m₃.gpr])
    refine wp_movS (readSrc_w hs₃ ej₃ (d := out + 4) (by omega_using [ho, hj])) fun s₄ u₄ _ => ?_
    refine wp_logicS (.inl rfl) rfl fun s₅ u₅ => ?_
    refine wp_ror (by decide) fun s₆ u₆ => ?_
    have k₆ : Keeps [.eax] t s₆ := (((k₂.widen (m₃.keeps [])).widen u₄.keeps).widen u₅.keeps).widen u₆.keeps
    have hs₆ := ht.of_keeps k₆ (by decide)
    have ej₆ : At .edx (k - 1) j s₆ := ej.keep (k₆.1 _ (by decide)) (k₆.1 _ (by decide))
    refine wp_addS (readSrc_w hs₆ ej₆ (d := out) (by omega_using [ho, hj])) fun s₇ u₇ _ => ?_
    have hs₇ := hs₆.of_keeps u₇.keeps (by decide)
    have ej₇ : At .edx (k - 1) j s₇ := ej₆.keep (u₇.other _ (by decide)) (u₇.other _ (by decide))
    have mem₆ : s₆.mem = s₃.mem := by rw [u₆.mem, u₅.mem, u₄.mem]
    have mem₃ : s₃.mem = t.mem.writeW (off base (out + 4 * j)) (s₂.gpr .eax) := by
      rw [m₃.mem, u₂.mem, u₁.mem]
    refine wp_storeS (hs₇.ea_w ej₇ (d := out) (by omega_using [ho, hj]))
      (hs₇.write (d := out + 4 * j) (n := 4) (by omega_using [ho, hj])) fun s₈ m₈ => WP.block_nil ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact K.trans (((k₆.widen u₇.keeps).mono (by decide)).trans (m₈.keeps _))
    · rw [m₈.mem, u₇.mem, mem₆, mem₃, writeW_writeW32]
      exact (O.mono (Nat.le_refl _) (by omega_using [])).trans
        ((writeW32_outside _ _ _ (by omega_using [ho, hn, hj])).mono (by omega_using []) (by omega_using []))
    · intro i hi
      rw [m₈.mem, u₇.mem, mem₆, mem₃, writeW_writeW32]
      by_cases hij : i < j
      · rw [(writeW32_outside t.mem base (d := out + 4 * j) _ (by omega_using [ho, hn, hj])).w32 (by omega_using [hij]) (by omega_using [ho, hn, hj, hi])]
        exact W i hij
      · obtain rfl : i = j := by omega_using [hi, hij]
        have e4 : s₄.gpr .eax = t.mem.readW (off base (out + 4 + 4 * i)) 32 := by
          rw [u₄.gpr, mem₃]
          exact BitVec.eq_of_toNat_eq ((writeW32_outside t.mem base (d := out + 4 * i) (s₂.gpr .eax)
            (by omega_using [ho, hn, hj])).w32 (d := out + 4 + 4 * i) (by omega_using []) (by omega_using [ho, hn, hj]))
        have e7 : s₇.gpr .eax = (t.mem.readW (off base (out + 4 * i)) 32 >>> 1) +
            (t.mem.readW (off base (out + 4 + 4 * i)) 32 &&& 1).rotateRight 1 := by
          rw [u₇.gpr, u₆.gpr, u₅.gpr, e4, mem₆, mem₃, Mem.readW_writeW_self32, u₂.gpr, u₁.gpr, BitVec.add_comm]
          rfl
        rw [w32_write_self, e7, shifted_word, show out + 4 + 4 * i = out + 4 * (i + 1) by omega_using []]
        change w32 t.mem base _ / 2 + 2 ^ 31 * (w32 t.mem base _ % 2) = _
        rw [O.w32 (d := out + 4 * i) (by omega_using []) (by omega_using [ho, hn, hj]), O.w32 (d := out + 4 * (i + 1)) (by omega_using []) (by omega_using [ho, hn, hj])]
    · rw [m₈.gpr, u₇.other _ (by decide), k₆.1 _ (by decide)]
    · rw [m₈.gpr, u₇.other _ (by decide), k₆.1 _ (by decide)]
  · have hu := hs.of_keeps K (by decide)
    refine WP.mono (shiftWord_ok hu true (out := out + 4 * (k - 1)) (by omega_using [hk, ho]) (fun h => nomatch h))
      fun t ⟨O₁, V₁, K₁⟩ => ⟨?_, ?_, K.trans (K₁.mono (by decide))⟩
    · exact (O.mono (Nat.le_refl _) (by omega_using [])).trans (O₁.mono (by omega_using []) (by omega_using [hk]))
    · refine val32_halve s.mem t.mem base k out fun i hi => ?_
      by_cases hik : i + 1 = k
      · obtain rfl : i = k - 1 := by omega_using [hik]
        rw [ite_eq_left hik, V₁, ite_eq_left rfl, O.w32 (d := out + 4 * (k - 1)) (by omega_using []) (by omega_using [ho, hn])]
      · rw [ite_eq_right hik, O₁.w32 (d := out + 4 * i) (by omega_using [hk, hik]) (by omega_using [ho, hn, hi])]
        exact W i (by omega_using [hi, hik])

end VG.Proof.Mont.X86.Dynamic
