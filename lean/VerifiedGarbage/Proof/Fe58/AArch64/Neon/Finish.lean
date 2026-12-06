module

public import VerifiedGarbage.Proof.Fe58.AArch64.Neon.Lanes
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The P-521 kernel's columns into limbs

Untrusted: everything here is checked by Lean. `finish o₁ o₂` carries the eighteen columns in registers `C k` twice in
radix `2²⁹`, packs them into nine limbs of 58 bits, and stores the first operation's into slot `o₁`, the second's into
slot `o₂`.
-/
-- separate module: built in parallel with `Prep` and `Products`, which `Rest` also imports.

@[expose] public section

namespace VG.Proof.Fe58.AArch64.Neon

open VG VG.AArch64 VG.Impl.Fe58.AArch64 VG.Impl.Fe58.AArch64.Neon VG.Proof.Fe58.AArch64

variable {b : Area}

theorem C_lt27 {k : Nat} (hk : k < 18) : C k < 27 := by unfold C; split <;> omega

theorem C_inj : ∀ i < 18, ∀ j < 18, C i = C j → i = j := by decide

theorem carry_ok {m : M} (h31 : ∀ e < 2, lv m 31 e = 2 ^ 29 - 1) :
    T b (.block carry) m fun m' =>
      (∀ k < 18, ∀ e < 2, lv m' (C k) e = cz (fun k => lv m (C k) e) 18 29 k) ∧ Fv (cW C 18 27) (fun _ => False) m m' :=
  cpass_ok (R := C) ⟨by decide, fun k hk => by have := C_lt27 hk; omega, C_inj, by decide, by decide,
    fun k hk => by have := C_lt27 hk; omega, fun k hk => by have := C_lt27 hk; omega, by decide⟩ ⟨by decide, by decide⟩ h31

theorem cW_C {r : Nat} (h : cW C 18 27 r) : r ≤ 27 := by
  rcases h with h | ⟨k, hk, rfl⟩
  · omega
  · have := C_lt27 hk; omega

/-- Columns `2t` and `2t + 1` into limb `t`. -/
theorem pack_ok {m : M} :
    T b (.block pack) m fun m' =>
      (∀ t < 9, ∀ e < 2, lv m' (C (2 * t)) e = (lv m (C (2 * t)) e + lv m (C (2 * t + 1)) e * 2 ^ 29 % 2 ^ 64) % 2 ^ 64) ∧
        Fv (fun r => r < 27) (fun _ => False) m m' := by
  let I (u : Nat) (m' : M) : Prop :=
    (∀ t < u, ∀ e < 2, lv m' (C (2 * t)) e = (lv m (C (2 * t)) e + lv m (C (2 * t + 1)) e * 2 ^ 29 % 2 ^ 64) % 2 ^ 64) ∧
      (∀ k < 18, 2 * u ≤ k → m'.v (V (C k)) = m.v (V (C k))) ∧ Fv (fun r => r < 27) (fun _ => False) m m'
  refine T.mono (T.range (b := b) (I := I) (m := m) (code := fun t =>
      [vo (.shift .shl .d2 (V (C (2 * t + 1))) (V (C (2 * t + 1))) 29), vo (.add .d2 (V (C (2 * t))) (V (C (2 * t))) (V (C (2 * t + 1))))])
    9 ⟨fun _ h => absurd h (by omega), fun _ _ _ => rfl, Fv.refl _ _ _⟩ fun u hu m1 ⟨l1, u1, f1⟩ => ?_) fun m' ⟨l, _, f⟩ => ⟨l, f⟩
  have a := C_lt27 (show 2 * u < 18 by omega)
  have a' := C_lt27 (show 2 * u + 1 < 18 by omega)
  have ne : C (2 * u) ≠ C (2 * u + 1) := fun e => absurd (C_inj _ (by omega) _ (by omega) e) (by omega)
  refine T.ex (ex_shl m1 (C (2 * u + 1)) (C (2 * u + 1)) (sh := 29) (by decide)) fun z1 h1 => ?_
  refine T.ex (ex_add _ (C (2 * u)) (C (2 * u)) (C (2 * u + 1))) fun z2 h2 => T.nil ⟨fun t ht e he => ?_, fun k hk hk' => ?_, ?_⟩
  · by_cases htu : t = u
    · subst htu
      rw [lv_self, h2 e he, lv_ne _ (by omega) (by omega) ne, lv_self, h1 e he, lv_eq (u1 _ (by omega) (by omega)),
        lv_eq (u1 _ (by omega) (by omega))]
    · have n1 : C (2 * t) ≠ C (2 * u) := fun e => absurd (C_inj _ (by omega) _ (by omega) e) (by omega)
      have n2 : C (2 * t) ≠ C (2 * u + 1) := fun e => absurd (C_inj _ (by omega) _ (by omega) e) (by omega)
      have := C_lt27 (show 2 * t < 18 by omega)
      rw [lv_ne _ (by omega) (by omega) n1, lv_ne _ (by omega) (by omega) n2]
      exact l1 t (by omega) e he
  · have n1 : C k ≠ C (2 * u) := fun e => absurd (C_inj _ hk _ (by omega) e) (by omega)
    have n2 : C k ≠ C (2 * u + 1) := fun e => absurd (C_inj _ hk _ (by omega) e) (by omega)
    have := C_lt27 hk
    rw [v_setV_ne _ (by omega) (by omega) n1, v_setV_ne _ (by omega) (by omega) n2]
    exact u1 k hk (by omega)
  · exact (f1.trans (Fv.setV (P := fun r => r < 27) _ (by omega) a' _) (fun _ h => h) fun _ h => h).trans
      (Fv.setV (P := fun r => r < 27) _ (by omega) a _) (fun _ h => h) fun _ h => h

theorem put_w_same {m : M} {i j : Nat} (x : BitVec 64) (h : j = i) : (m.put i x).w j = x := by simp only [put_w, h, ite_true]
theorem put_w_other {m : M} {i j : Nat} (x : BitVec 64) (h : j ≠ i) : (m.put i x).w j = m.w j := by
  simp only [put_w, h, ite_false]

/-- The words a result's store writes: its slot, and the word after it. -/
abbrev stW (o₁ o₂ : Nat) : Nat → Prop := fun i => 9 * o₁ ≤ i ∧ i ≤ 9 * o₁ + 9 ∨ 9 * o₂ ≤ i ∧ i ≤ 9 * o₂ + 9

/-- The limbs, in registers `C (2t)`, into the slots `o₁` (lane 0) and `o₂` (lane 1). -/
theorem store_ok {m : M} (h0 : m.g .x0 = b.base) {o₁ o₂ : Nat} (he₁ : o₁ % 2 = 0) (he₂ : o₂ % 2 = 0) (hne : o₁ ≠ o₂)
    (hn₁ : 9 * o₁ + 10 ≤ b.n) (hn₂ : 9 * o₂ + 10 ≤ b.n) :
    T b (.block (store o₁ o₂)) m fun m' =>
      (∀ i < 9, (m'.w (9 * o₁ + i)).toNat = lv m (C (2 * i)) 0 ∧ (m'.w (9 * o₂ + i)).toNat = lv m (C (2 * i)) 1) ∧
        Fv (fun r => r = 27 ∨ r = 28) (stW o₁ o₂) m m' := by
  let I (u : Nat) (m' : M) : Prop :=
    (∀ i < 9, i < 2 * u → (m'.w (9 * o₁ + i)).toNat = lv m (C (2 * i)) 0 ∧ (m'.w (9 * o₂ + i)).toNat = lv m (C (2 * i)) 1) ∧
      Fv (fun r => r = 27 ∨ r = 28) (stW o₁ o₂) m m'
  refine T.mono (T.range (b := b) (I := I) (m := m) (code := fun u =>
      [vo (.perm .zip1 .d2 (V 27) (V (C (4 * u))) (V (C (if u < 4 then 4 * u + 2 else 4 * u)))),
        vo (.perm .zip2 .d2 (V 28) (V (C (4 * u))) (V (C (if u < 4 then 4 * u + 2 else 4 * u)))),
        stq 27 (72 * o₁ + 16 * u), stq 28 (72 * o₂ + 16 * u)])
    5 ⟨fun _ _ h => absurd h (by omega), Fv.refl _ _ _⟩ fun u hu m1 ⟨l1, f1⟩ => ?_) fun m' ⟨l, f⟩ =>
      ⟨fun i hi => l i hi (by omega), f⟩
  have g1 : m1.g .x0 = b.base := by rw [f1.g]; exact h0
  have a := C_lt27 (show 4 * u < 18 by omega)
  have a' := C_lt27 (show (if u < 4 then 4 * u + 2 else 4 * u) < 18 by split <;> omega)
  have c1 : ∀ k < 18, m1.v (V (C k)) = m.v (V (C k)) := fun k hk => f1.v _ (by have := C_lt27 hk; omega)
    (by have := C_lt27 hk; omega)
  refine T.ex (ex_zip1 m1 27 (C (4 * u)) (C (if u < 4 then 4 * u + 2 else 4 * u))) fun z1 ⟨p0, p1⟩ => ?_
  refine T.ex (ex_zip2 _ 28 (C (4 * u)) (C (if u < 4 then 4 * u + 2 else 4 * u))) fun z2 ⟨q0, q1⟩ => ?_
  refine T.cons (ex_stq (m := (m1.setV (V 27) z1).setV (V 28) z2) g1 27 (o := 72 * o₁ + 16 * u) (w := 9 * o₁ + 2 * u)
    (by omega) (by omega) (by omega)) ?_
  refine T.cons (ex_stq (m := (((m1.setV (V 27) z1).setV (V 28) z2).put (9 * o₁ + 2 * u) _).put (9 * o₁ + 2 * u + 1) _) g1 28
    (o := 72 * o₂ + 16 * u) (w := 9 * o₂ + 2 * u) (by omega) (by omega) (by omega)) (T.nil ⟨?_, ?_⟩)
  · have k27 : ((m1.setV (V 27) z1).setV (V 28) z2).v (V 27) = z1 := by
      rw [v_setV_ne _ (by decide) (by decide) (by decide), v_setV_self]
    have k28 : ((m1.setV (V 27) z1).setV (V 28) z2).v (V 28) = z2 := v_setV_self _ _ _
    have r0 : ∀ e < 2, ((m1.setV (V 27) z1).v (V (C (4 * u)))) = m.v (V (C (2 * (2 * u)))) := fun _ _ => by
      rw [v_setV_ne _ (by decide) (by omega) (by omega), c1 _ (by omega), show 4 * u = 2 * (2 * u) by omega]
    intro i hi hiu
    simp only [put_v, k27, k28]
    rcases (show i < 2 * u ∨ i = 2 * u ∨ i = 2 * u + 1 by omega) with h | rfl | rfl
    · rw [put_w_other _ (by omega), put_w_other _ (by omega), put_w_other _ (by omega), put_w_other _ (by omega),
        put_w_other _ (by omega), put_w_other _ (by omega), put_w_other _ (by omega), put_w_other _ (by omega)]
      exact l1 i hi h
    · rw [put_w_other _ (by omega), put_w_other _ (by omega), put_w_other _ (by omega), put_w_same _ rfl,
        put_w_other _ (by omega), put_w_same _ rfl, p0, q0, r0 0 (by decide), ← v_setV_ne m1 (d := 27) (by decide) (by omega) (by omega) z1,
        r0 1 (by decide)]
      exact ⟨rfl, rfl⟩
    · have hu4 : u < 4 := by omega
      simp only [hu4, ↓reduceIte] at p1 q1
      have a2 := C_lt27 (show 4 * u + 2 < 18 by omega)
      have r2 : (m1.setV (V 27) z1).v (V (C (4 * u + 2))) = m.v (V (C (2 * (2 * u + 1)))) := by
        rw [v_setV_ne _ (by decide) (by omega) (by omega), c1 _ (by omega), show 4 * u + 2 = 2 * (2 * u + 1) by omega]
      rw [put_w_other _ (by omega), put_w_other _ (by omega), put_w_same _ (by omega), put_w_same _ (by omega), p1, q1, r2,
        ← v_setV_ne m1 (d := 27) (by decide) (by omega) (by omega) z1, r2]
      exact ⟨rfl, rfl⟩
  · exact ((((f1.trans (Fv.setV (P := fun r => r = 27 ∨ r = 28) (W := stW o₁ o₂) _ (d := 27) (by decide) (Or.inl rfl) z1)
      (fun _ h => h) fun _ h => h).trans
      (Fv.setV (P := fun r => r = 27 ∨ r = 28) (W := stW o₁ o₂) _ (d := 28) (by decide) (Or.inr rfl) z2) (fun _ h => h) fun _ h => h).trans
      (Fv.put (P := fun r => r = 27 ∨ r = 28) (W := stW o₁ o₂) _ (Or.inl ⟨by omega, by omega⟩) _) (fun _ h => h) fun _ h => h).trans
      (Fv.put (P := fun r => r = 27 ∨ r = 28) (W := stW o₁ o₂) _ (Or.inl ⟨by omega, by omega⟩) _) (fun _ h => h) fun _ h => h).trans
      ((Fv.put (P := fun r => r = 27 ∨ r = 28) (W := stW o₁ o₂) _ (Or.inr ⟨by omega, by omega⟩) _).trans
        (Fv.put (P := fun r => r = 27 ∨ r = 28) (W := stW o₁ o₂) _ (Or.inr ⟨by omega, by omega⟩) _) (fun _ h => h) fun _ h => h)
      (fun _ h => h) fun _ h => h

/-- Limb `i` of a result, from its columns `x`: two carry passes, then columns `2i` and `2i + 1` packed. -/
def fin (x : Nat → Nat) (i : Nat) : Nat :=
  (cz (cz x 18 29) 18 29 (2 * i) + cz (cz x 18 29) 18 29 (2 * i + 1) * 2 ^ 29 % 2 ^ 64) % 2 ^ 64

/-- The columns in registers `C k` into the slots `o₁` (lane 0) and `o₂` (lane 1). -/
theorem finish_ok {m : M} (h0 : m.g .x0 = b.base) (h31 : ∀ e < 2, lv m 31 e = 2 ^ 29 - 1) {o₁ o₂ : Nat}
    (he₁ : o₁ % 2 = 0) (he₂ : o₂ % 2 = 0) (hne : o₁ ≠ o₂) (hn₁ : 9 * o₁ + 10 ≤ b.n) (hn₂ : 9 * o₂ + 10 ≤ b.n) :
    T b (.block (finish o₁ o₂)) m fun m' =>
      (∀ i < 9, (m'.w (9 * o₁ + i)).toNat = fin (fun k => lv m (C k) 0) i ∧
        (m'.w (9 * o₂ + i)).toNat = fin (fun k => lv m (C k) 1) i) ∧
        Fv (fun r => r ≤ 28) (stW o₁ o₂) m m' := by
  rw [finish, List.append_assoc, List.append_assoc]
  refine T.app (T.mono (carry_ok h31) fun m1 ⟨c1, f1⟩ => ?_)
  have h31' : ∀ e < 2, lv m1 31 e = 2 ^ 29 - 1 := fun e he => by
    rw [lv_eq (f1.v 31 (by decide) fun h => absurd (cW_C h) (by decide))]; exact h31 e he
  refine T.app (T.mono (carry_ok h31') fun m2 ⟨c2, f2⟩ => ?_)
  refine T.app (T.mono pack_ok fun m3 ⟨c3, f3⟩ => ?_)
  have g3 : m3.g .x0 = b.base := by rw [f3.g, f2.g, f1.g]; exact h0
  have q : ∀ e < 2, ∀ k < 18, lv m2 (C k) e = cz (cz (fun k => lv m (C k) e) 18 29) 18 29 k := fun e he k hk => by
    rw [c2 k hk e he]; exact cz_congr (fun i hi => c1 i hi e he) hk
  refine T.mono (store_ok g3 he₁ he₂ hne hn₁ hn₂) fun m4 ⟨c4, f4⟩ => ⟨fun i hi => ⟨?_, ?_⟩, ?_⟩
  · rw [(c4 i hi).1, c3 i hi 0 (by decide), q 0 (by decide) _ (by omega), q 0 (by decide) _ (by omega)]; rfl
  · rw [(c4 i hi).2, c3 i hi 1 (by decide), q 1 (by decide) _ (by omega), q 1 (by decide) _ (by omega)]; rfl
  · exact (((f1.mono (P' := fun r => r ≤ 28) (W' := stW o₁ o₂) (fun _ h => by have := cW_C h; omega) fun _ h => h.elim).trans
      f2 (fun _ h => by have := cW_C h; omega) fun _ h => h.elim).trans f3 (fun _ h => by omega) fun _ h => h.elim).trans f4
      (fun _ h => by omega) fun _ h => h

end VG.Proof.Fe58.AArch64.Neon
