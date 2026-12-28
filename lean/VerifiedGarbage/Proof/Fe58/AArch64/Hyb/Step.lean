module

public import VerifiedGarbage.Proof.Fe58.AArch64.Hyb.Words
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.StraightV
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The checker's step is right of the machine

`Rel` relates what the checker knows to a state of the machine, and `step_ok` keeps it.
-/

-- separate module: the machine's side of the checker
@[expose] public section

namespace VG.Proof.Fe58.AArch64.Hyb

open VG VG.AArch64 VG.Proof.Fe58.AArch64

/-! ## Lanes -/

theorem d2_lane (f : (w : Nat) → BitVec w → BitVec w → BitVec w) (x y : BitVec 128) {e : Nat} (he : e < 2) :
    vdword (VArr.d2.map2 f x y) e = f 64 (vdword x e) (vdword y e) := by
  rcases (show e = 0 ∨ e = 1 by omega_using [he]) with rfl | rfl
  · exact vdword_ofVDwords_0 _ _
  · exact vdword_ofVDwords_1 _ _

theorem vdword_ofVDwords {a c : BitVec 64} {e : Nat} (he : e < 2) : vdword (ofVDwords a c) e = if e = 0 then a else c := by
  rcases (show e = 0 ∨ e = 1 by omega_using [he]) with rfl | rfl
  · exact vdword_ofVDwords_0 _ _
  · exact vdword_ofVDwords_1 _ _

theorem ofVDwords_vdword (x : BitVec 128) : ofVDwords (vdword x 0) (vdword x 1) = x :=
  vec64_ext (vdword_ofVDwords_0 _ _) (vdword_ofVDwords_1 _ _)

theorem zip1_0 (x y : BitVec 128) : vdword (VPermOp.eval .zip1 .d2 x y) 0 = vdword x 0 := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, vdword_ofVDwords_0]

theorem zip1_1 (x y : BitVec 128) : vdword (VPermOp.eval .zip1 .d2 x y) 1 = vdword y 0 := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, vdword_ofVDwords_1]

theorem zip2_0 (x y : BitVec 128) : vdword (VPermOp.eval .zip2 .d2 x y) 0 = vdword x 1 := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, vdword_ofVDwords_0]

theorem zip2_1 (x y : BitVec 128) : vdword (VPermOp.eval .zip2 .d2 x y) 1 = vdword y 1 := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, vdword_ofVDwords_1]

/-! ## Words by their numbers -/

theorem vk_eq : ∀ r : VReg, vk r = 4096 + 2 * r.ctorIdx ∧ r.ctorIdx < 32 := by intro r; cases r <;> decide
theorem rk_eq : ∀ r : Reg, rk r ≠ 4299 → rk r = (if r.ctorIdx < 18 then 4200 else 4201) + r.ctorIdx := by intro r; cases r <;> decide
theorem rk_ge : ∀ r : Reg, 4200 ≤ rk r ∧ rk r ≤ 4299 := by intro r; cases r <;> decide

/-- The word with the number `k`. -/
def loc (σ : Nat → Nat) (m : M) (k : Nat) : BitVec 64 :=
  if k < 4096 then m.w (σ (k / 512) + k % 512) else if k < 4160 then vdword (m.v (VReg.ofNat ((k - 4096) / 2))) (k % 2) else m.g (Reg.ofNat (if k < 4218 then k - 4200 else k - 4201))

theorem loc_v (σ : Nat → Nat) (m : M) (r : VReg) {i : Nat} (hi : i < 2) : loc σ m (vk r + i) = vdword (m.v r) i := by
  obtain ⟨h1, h2⟩ := vk_eq r
  unfold loc
  rw [ite_eq_right (show ¬ vk r + i < 4096 by omega_using [h1]), ite_eq_left (show vk r + i < 4160 by omega_using [h1, h2, hi]),
    show (vk r + i - 4096) / 2 = r.ctorIdx by omega_using [h1, hi], show (vk r + i) % 2 = i by omega_using [h1, hi], VReg.ofNat_ctorIdx]

theorem loc_g (σ : Nat → Nat) (m : M) (r : Reg) (h : rk r ≠ 4299) : loc σ m (rk r) = m.g r := by
  have h1 := rk_eq r h
  unfold loc
  have g := rk_ge r
  rw [ite_eq_right (show ¬ rk r < 4096 by omega_using [g]), ite_eq_right (show ¬ rk r < 4160 by omega_using [g])]
  have : (if rk r < 4218 then rk r - 4200 else rk r - 4201) = r.ctorIdx := by
    by_cases c : r.ctorIdx < 18 <;> simp only [c, ite_true, ite_false] at h1
    · rw [ite_eq_left (show rk r < 4218 by omega_using [h1, c])]; omega_using [h1]
    · rw [ite_eq_right (show ¬ rk r < 4218 by omega_using [h1, c])]; omega_using [h1]
  rw [this, Reg.ofNat_ctorIdx]

theorem loc_w (σ : Nat → Nat) (m : M) {k : Nat} (h : k < 4096) : loc σ m k = m.w (σ (k / 512) + k % 512) := by
  unfold loc; rw [ite_eq_left h]

/-- The numbers of words that the checker may know something of. -/
inductive Dom (cf : Cf) : Nat → Prop
  | w {k : Nat} : k < 4096 → (inR cf.rd k || inR cf.wr k) = true → Dom cf k
  | v (r : VReg) {i : Nat} : i < 2 → Dom cf (vk r + i)
  | g (r : Reg) : rk r ≠ 4299 → Dom cf (rk r)

/-- The places are apart where they should be, and in the area. -/
structure Pk (b : Area) (σ : Nat → Nat) (cf : Cf) : Prop where
  lt : ∀ k, inR cf.wr k = true → k < 4299
  n : ∀ k, k < 4096 → (inR cf.rd k || inR cf.wr k) = true → σ (k / 512) + k % 512 < b.n
  inj : ∀ k k', k < 4096 → k' < 4096 → inR cf.wr k = true → (inR cf.rd k' || inR cf.wr k') = true →
    σ (k / 512) + k % 512 = σ (k' / 512) + k' % 512 → k' = k

/-- The words `k` and `k'` become `x` and `x'`, and no others change that the checker may know something of. -/
structure St (σ : Nat → Nat) (cf : Cf) (m m' : M) (k : Nat) (x : BitVec 64) (k' : Nat) (x' : BitVec 64) : Prop where
  l : ∀ j, Dom cf j → loc σ m' j = if j = k' then x' else if j = k then x else loc σ m j

/-- What does not change. -/
structure Kf (σ : Nat → Nat) (cf : Cf) (m m' : M) : Prop where
  g : ∀ r, inR cf.wr (rk r) = false → m'.g r = m.g r
  v : ∀ r, inR cf.wr (vk r) = false → m'.v r = m.v r
  w : ∀ i, (∀ k, k < 4096 → inR cf.wr k = true → σ (k / 512) + k % 512 ≠ i) → m'.w i = m.w i
  e : m'.e = m.e

variable {b : Area} {σ : Nat → Nat} {ρ : Nat → Int} {cf : Cf}

theorem Kf.refl (m : M) : Kf σ cf m m := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
theorem Kf.trans {m m' m'' : M} (h : Kf σ cf m m') (k : Kf σ cf m' m'') : Kf σ cf m m'' :=
  ⟨fun r hr => (k.g r hr).trans (h.g r hr), fun r hr => (k.v r hr).trans (h.v r hr), fun i hi => (k.w i hi).trans (h.w i hi), k.e.trans h.e⟩

theorem st_set (K : Pk b σ cf) (m : M) {d : Reg} (h : inR cf.wr (rk d) = true) (x : BitVec 64) :
    St σ cf m (m.set d x) (rk d) x (rk d) x ∧ Kf σ cf m (m.set d x) := by
  have hd : rk d ≠ 4299 := Nat.ne_of_lt (K.lt _ h)
  refine ⟨⟨fun j hj => ?_⟩, fun r hr => ?_, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  · have g := rk_ge d
    cases hj with
    | @w k h1 h2 =>
      rw [ite_eq_right (show ¬ j = rk d by omega_using [h1, g]), ite_eq_right (show ¬ j = rk d by omega_using [h1, g]), loc_w _ _ h1, loc_w _ _ h1]; rfl
    | @v r i hi =>
      have e := vk_eq r
      rw [ite_eq_right (show ¬ vk r + i = rk d by omega_using [e, hi, g]), ite_eq_right (show ¬ vk r + i = rk d by omega_using [e, hi, g]),
        loc_v _ _ _ hi, loc_v _ _ _ hi]; rfl
    | g r hr =>
      rw [loc_g _ _ _ hr, loc_g _ _ _ hr]
      by_cases e : r = d
      · subst e; simp [M.set]
      · have : rk r ≠ rk d := fun c => e (by
          have a := loc_g (fun _ => 0) ⟨fun r => BitVec.ofNat 64 r.ctorIdx, false, fun _ => 0, fun _ => 0, m.e⟩ r hr
          rw [c, loc_g _ _ d hd] at a
          have a := congrArg BitVec.toNat a
          have l : ∀ r : Reg, r.ctorIdx < 2 ^ 64 := fun r => by cases r <;> decide
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (l _)] at a
          rw [← Reg.ofNat_ctorIdx r, ← Reg.ofNat_ctorIdx d, a])
        simp [M.set, e, this]
  · exact ite_eq_right fun e => by rw [e, h] at hr; cases hr

theorem st_setV (m : M) {d : VReg} (h : inR cf.wr (vk d) = true) (x : BitVec 128) :
    St σ cf m (m.setV d x) (vk d) (vdword x 0) (vk d + 1) (vdword x 1) ∧ Kf σ cf m (m.setV d x) := by
  refine ⟨⟨fun j hj => ?_⟩, fun _ _ => rfl, fun r hr => ?_, fun _ _ => rfl, rfl⟩
  · have e := vk_eq d
    cases hj with
    | @w k h1 h2 =>
      rw [ite_eq_right (show ¬ j = vk d + 1 by omega_using [h1, e]), ite_eq_right (show ¬ j = vk d by omega_using [h1, e]), loc_w _ _ h1, loc_w _ _ h1]; rfl
    | @v r i hi =>
      have e' := vk_eq r
      rw [loc_v _ _ _ hi, loc_v _ _ _ hi]
      by_cases c : r = d
      · subst c
        rcases (show i = 0 ∨ i = 1 by omega_using [hi]) with rfl | rfl <;> simp [M.setV]
      · have : r.ctorIdx ≠ d.ctorIdx := fun h => c (by rw [← VReg.ofNat_ctorIdx r, ← VReg.ofNat_ctorIdx d, h])
        rw [ite_eq_right (show ¬ vk r + i = vk d + 1 by omega_using [e, e', hi, this]), ite_eq_right (show ¬ vk r + i = vk d by omega_using [e, e', hi, this])]
        simp [M.setV, c]
    | g r hr =>
      have g := rk_ge r
      rw [ite_eq_right (show ¬ rk r = vk d + 1 by omega_using [e, g]), ite_eq_right (show ¬ rk r = vk d by omega_using [e, g]), loc_g _ _ _ hr, loc_g _ _ _ hr]; rfl
  · exact ite_eq_right fun e => by rw [e, h] at hr; cases hr

theorem st_put (K : Pk b σ cf) (m : M) {k : Nat} (hk : k < 4096) (h : inR cf.wr k = true) (x : BitVec 64) :
    St σ cf m (m.put (σ (k / 512) + k % 512) x) k x k x ∧ Kf σ cf m (m.put (σ (k / 512) + k % 512) x) := by
  refine ⟨⟨fun j hj => ?_⟩, fun _ _ => rfl, fun _ _ => rfl, fun i hi => ?_, rfl⟩
  · cases hj with
    | @w _ h1 h2 =>
      rw [loc_w _ _ h1, loc_w _ _ h1]
      by_cases e : j = k
      · subst e; simp [M.put]
      · simp only [M.put, e, ite_false]
        exact ite_eq_right fun c => e (K.inj k j hk h1 h h2 c.symm)
    | @v r i hi =>
      have e' := vk_eq r
      rw [ite_eq_right (show ¬ vk r + i = k by omega_using [e', hk]), ite_eq_right (show ¬ vk r + i = k by omega_using [e', hk]),
        loc_v _ _ _ hi, loc_v _ _ _ hi]; rfl
    | g r hr =>
      have g := rk_ge r
      rw [ite_eq_right (show ¬ rk r = k by omega_using [g, hk]), ite_eq_right (show ¬ rk r = k by omega_using [g, hk]), loc_g _ _ _ hr, loc_g _ _ _ hr]; rfl
  · exact ite_eq_right fun e => hi k hk h e.symm

/-- Two in turn. -/
theorem St.two {m m' m'' : M} {k k' : Nat} {x x' : BitVec 64} (h : St σ cf m m' k x k x) (g : St σ cf m' m'' k' x' k' x') : St σ cf m m'' k x k' x' :=
  ⟨fun j hj => by
    rw [g.l j hj, h.l j hj]
    by_cases e : j = k'
    · simp only [e, ite_true]
    · by_cases e' : j = k
      · subst e'; simp only [e, ite_true, ite_false]
      · simp only [e, e', ite_false]⟩

/-! ## The checker's table -/

theorem get_e (k : Nat) : Tr.e.get k = .top := rfl

theorem get_set : ∀ (d : Nat) (t : Tr) (k k' : Nat) (x : V), k + 1 < 2 ^ d → (t.set d k x).get k' = if k' = k then x else t.get k'
  | 0, _, _, _, _, h => absurd h (by simp)
  | d + 1, t, k, k', x, h => by
    rw [Nat.pow_succ] at h
    have key : ∀ v l r, (bif Nat.beq k 0 then Tr.n x l r else bif Nat.beq (k % 2) 0 then .n v l (Tr.set d r (k / 2 - 1) x) else .n v (Tr.set d l (k / 2) x) r).get k'
        = if k' = k then x else (Tr.n v l r).get k' := fun v l r => by
      cases h1 : Nat.beq k 0
      · have h1 := Nat.ne_of_beq_eq_false h1
        simp only [Bool.cond_false]
        cases h2 : Nat.beq (k % 2) 0
        · have h2 := Nat.ne_of_beq_eq_false h2
          simp only [Bool.cond_false, Tr.get]
          cases h3 : Nat.beq k' 0
          · have h3 := Nat.ne_of_beq_eq_false h3
            simp only [Bool.cond_false]
            cases h4 : Nat.beq (k' % 2) 0
            · have h4 := Nat.ne_of_beq_eq_false h4
              rw [Bool.cond_false, Bool.cond_false, get_set d l (k / 2) (k' / 2) x (by omega_using [h, h1, h2])]
              by_cases e : k' = k
              · subst e; simp
              · rw [ite_eq_right e, ite_eq_right (show ¬ k' / 2 = k / 2 by omega_using [e, h2, h4])]
            · have h4 := Nat.eq_of_beq_eq_true h4
              rw [Bool.cond_true, Bool.cond_true, ite_eq_right (show ¬ k' = k by omega_using [h2, h4])]
          · have h3 := Nat.eq_of_beq_eq_true h3
            rw [Bool.cond_true, Bool.cond_true, ite_eq_right (show ¬ k' = k by omega_using [h1, h3])]
        · have h2 := Nat.eq_of_beq_eq_true h2
          simp only [Bool.cond_true, Tr.get]
          cases h3 : Nat.beq k' 0
          · have h3 := Nat.ne_of_beq_eq_false h3
            simp only [Bool.cond_false]
            cases h4 : Nat.beq (k' % 2) 0
            · have h4 := Nat.ne_of_beq_eq_false h4
              rw [Bool.cond_false, Bool.cond_false, ite_eq_right (show ¬ k' = k by omega_using [h2, h4])]
            · have h4 := Nat.eq_of_beq_eq_true h4
              rw [Bool.cond_true, Bool.cond_true, get_set d r (k / 2 - 1) (k' / 2 - 1) x (by omega_using [h, h1, h2])]
              by_cases e : k' = k
              · subst e; simp
              · rw [ite_eq_right e, ite_eq_right (show ¬ k' / 2 - 1 = k / 2 - 1 by omega_using [e, h1, h2, h3, h4])]
          · have h3 := Nat.eq_of_beq_eq_true h3
            rw [Bool.cond_true, Bool.cond_true, ite_eq_right (show ¬ k' = k by omega_using [h1, h3])]
      · have h1 := Nat.eq_of_beq_eq_true h1
        subst h1
        simp only [Bool.cond_true, Tr.get]
        cases h3 : Nat.beq k' 0
        · rw [ite_eq_right (Nat.ne_of_beq_eq_false h3), Bool.cond_false, Bool.cond_false]
        · rw [ite_eq_left (Nat.eq_of_beq_eq_true h3), Bool.cond_true]
    cases t with
    | n v l r => exact key v l r
    | e =>
      have := key .top .e .e
      have g : (Tr.n .top .e .e).get k' = .top := by
        simp only [Tr.get]; cases Nat.beq k' 0 <;> cases Nat.beq (k' % 2) 0 <;> rfl
      rw [g] at this
      exact this

/-! ## What the checker knows is so -/

/-- The table is right of a state. -/
def Tb (b : Area) (σ : Nat → Nat) (ρ : Nat → Int) (cf : Cf) (t : Tr) (m : M) : Prop := ∀ k, Dom cf k → Den b σ ρ (t.get k) (loc σ m k)

def Fl.Ok (ρ : Nat → Int) (c : Bool) : Fl → Prop
  | .no => True
  | .cy k₁ k₂ k s => (c.toNat : Int) = ρ k - ρ k₁ - ρ k₂ ∧ ρ k = s.ev ρ / 2 ^ 64

structure Rel (b : Area) (σ : Nat → Nat) (ρ : Nat → Int) (cf : Cf) (e : En) (m : M) : Prop where
  nm : Nm cf ρ e.d
  t : Tb b σ ρ cf e.t m
  f : e.f.Ok ρ m.c
  last : ∀ k s, e.last = some (k, s) → ρ k = s.ev ρ / 2 ^ 64

theorem Tb.put2 {t : Tr} {m m' : M} (T : Tb b σ ρ cf t m) {k k' : Nat} {w w' : BitVec 64} {x x' : V} (S : St σ cf m m' k w k' w')
    (hk : k < 4299) (hk' : k' < 4299) (h : Den b σ ρ x w) (h' : Den b σ ρ x' w') : Tb b σ ρ cf ((t.set 14 k x).set 14 k' x') m' := fun j hj => by
  rw [S.l j hj, get_set _ _ _ _ _ (Nat.lt_of_lt_of_le (Nat.succ_lt_succ hk') (by decide)), get_set _ _ _ _ _ (Nat.lt_of_lt_of_le (Nat.succ_lt_succ hk) (by decide))]
  by_cases e : j = k'
  · simp only [e, ite_true]; exact h'
  · by_cases e' : j = k
    · subst e'; simp only [e, ite_true, ite_false]; exact h
    · simp only [e, e', ite_false]; exact T j hj

theorem Tb.put1 {t : Tr} {m m' : M} (T : Tb b σ ρ cf t m) {k : Nat} {w : BitVec 64} {x : V} (S : St σ cf m m' k w k w)
    (hk : k < 4299) (h : Den b σ ρ x w) : Tb b σ ρ cf (t.set 14 k x) m' := fun j hj => by
  rw [S.l j hj, get_set _ _ _ _ _ (Nat.lt_of_lt_of_le (Nat.succ_lt_succ hk) (by decide))]
  by_cases e : j = k
  · simp only [e, ite_true]; exact h
  · simp only [e, ite_false]; exact T j hj

theorem Rel.g {e : En} {m : M} (R : Rel b σ ρ cf e m) (r : Reg) : Den b σ ρ (e.g r) (m.g r) := by
  unfold En.g
  cases h : Nat.beq (rk r) 4299
  · have h := Nat.ne_of_beq_eq_false h
    rw [← loc_g σ m r h]; exact R.t _ (.g r h)
  · trivial

theorem Rel.v {e : En} {m : M} (R : Rel b σ ρ cf e m) (r : VReg) {i : Nat} (hi : i < 2) : Den b σ ρ (e.v r i) (vdword (m.v r) i) := by
  rw [← loc_v σ m r hi]; exact R.t _ (.v r hi)

theorem put_some {e e' : En} {k : Nat} {x : V} (h : e.put cf k x = some e') : inR cf.wr k = true ∧ e' = { e with t := e.t.set 14 k x } := by
  obtain ⟨h1, h2⟩ := bif_some h; exact ⟨h1, h2.symm⟩

theorem put2_some {e e' : En} {k k' : Nat} {x y : V} (h : e.put2 cf k k' x y = some e') :
    inR cf.wr k = true ∧ inR cf.wr k' = true ∧ e' = { e with t := (e.t.set 14 k x).set 14 k' y } := by
  obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g1, rfl⟩ := put_some h1
  obtain ⟨g2, g3⟩ := put_some h2
  exact ⟨g1, g2, g3⟩

/-- What a step has to do. -/
def SOk (b : Area) (σ : Nat → Nat) (cf : Cf) (i : Instr) (e e' : En) : Prop :=
  (∀ d ∈ e.d, d ∈ e'.d) ∧ ∀ ρ m, FL ρ e'.d → Rel b σ ρ cf e m → ∃ m', ex b i m = some m' ∧ Rel b σ ρ cf e' m' ∧ Kf σ cf m m'

/-- An instruction that writes a general register. -/
theorem sok_set (K : Pk b σ cf) {i : Instr} {e e' : En} {d : Reg} {x : V} (f : M → BitVec 64)
    (h : e.put cf (rk d) x = some e') (hi : ∀ m, ex b i m = some (m.set d (f m)))
    (hd : ∀ ρ m, Rel b σ ρ cf e m → Den b σ ρ x (f m)) : SOk b σ cf i e e' := by
  obtain ⟨h1, rfl⟩ := put_some h
  refine ⟨fun _ h => h, fun ρ m _ R => ⟨_, hi m, ?_, (st_set K m h1 _).2⟩⟩
  exact ⟨R.nm, R.t.put1 (st_set K m h1 _).1 (K.lt _ h1) (hd ρ m R), R.f, R.last⟩

/-- An instruction that writes the words `k` and `k'`. -/
theorem sok_two {i : Instr} {e e' : En} {k k' : Nat} {x x' : V} (K : Pk b σ cf) (h : e.put2 cf k k' x x' = some e')
    (hi : ∀ ρ m, Rel b σ ρ cf e m → ∃ m' w w', ex b i m = some m' ∧ m'.c = m.c ∧ St σ cf m m' k w k' w' ∧ Kf σ cf m m' ∧ Den b σ ρ x w ∧ Den b σ ρ x' w') :
    SOk b σ cf i e e' := by
  obtain ⟨h1, h2, rfl⟩ := put2_some h
  refine ⟨fun _ h => h, fun ρ m _ R => ?_⟩
  obtain ⟨m', w, w', g1, g2, g3, g4, g5, g6⟩ := hi ρ m R
  exact ⟨m', g1, ⟨R.nm, R.t.put2 g3 (K.lt _ h1) (K.lt _ h2) g5 g6, g2 ▸ R.f, R.last⟩, g4⟩

/-- A vector operation. -/
theorem sok_v (K : Pk b σ cf) {op : VOp} {e e' : En} {d : VReg} {x y : V} (h : e.put2 cf (vk d) (vk d + 1) x y = some e')
    (hi : ∀ ρ m, Rel b σ ρ cf e m → ∃ z, op.eval m.st = some (d, z) ∧ Den b σ ρ x (vdword z 0) ∧ Den b σ ρ y (vdword z 1)) : SOk b σ cf (.vop op) e e' :=
  sok_two K h fun ρ m R => by
    obtain ⟨z, h1, h2, h3⟩ := hi ρ m R
    have := st_setV (σ := σ) m (put2_some h).1 z
    exact ⟨m.setV d z, _, _, by simp only [ex, h1, Option.map_some], rfl, this.1, this.2, h2, h3⟩

/-- A vector operation that may name something. -/
theorem sok_r (K : Pk b σ cf) {op : VOp} {e e' : En} {d : VReg} {f g : Nat → List D → R} (h : e.res2 cf (vk d) f g = some e') (hf : Mono f) (hg : Mono g)
    (hi : ∀ ρ m, Rel b σ ρ cf e m → ∃ z, op.eval m.st = some (d, z) ∧ Rok b σ ρ cf f (vdword z 0) ∧ Rok b σ ρ cf g (vdword z 1)) : SOk b σ cf (.vop op) e e' := by
  unfold En.res2 at h
  dsimp only at h
  obtain ⟨h1, h2, rfl⟩ := put2_some h
  refine ⟨fun d hd => hg _ _ _ (hf _ _ _ hd), fun ρ m F R => ?_⟩
  obtain ⟨z, e1, e2, e3⟩ := hi ρ m R
  obtain ⟨n1, d1⟩ := e2 _ _ R.nm fun d hd => F d (hg _ _ _ hd)
  obtain ⟨n2, d2⟩ := e3 _ _ n1 F
  have := st_setV (σ := σ) m h1 z
  exact ⟨m.setV d z, by simp only [ex, e1, Option.map_some], ⟨n2, R.t.put2 this.1 (K.lt _ h1) (K.lt _ h2) d1 d2, R.f, R.last⟩, this.2⟩

theorem vd0 (x y : BitVec 64) : vdword (ofVDwords x y) 0 = x := by rw [vdword_ofVDwords (by decide)]; rfl
theorem vd1 (x y : BitVec 64) : vdword (ofVDwords x y) 1 = y := by rw [vdword_ofVDwords (by decide)]; rfl

theorem vk_inj {r s : VReg} (h : vk r = vk s) : r = s := by
  rw [(vk_eq r).1, (vk_eq s).1] at h
  rw [← VReg.ofNat_ctorIdx r, ← VReg.ofNat_ctorIdx s, show r.ctorIdx = s.ctorIdx by omega_using [h]]

theorem den_zero : Den b σ ρ (.w .nil (.i 0 0 0 0)) 0 := ⟨rfl, Int.le_refl _, Int.le_refl _⟩

theorem dup_lane (x : BitVec 64) {i : Nat} (hi : i < 2) : vdword (ofVDwords x x) i = x := by
  rcases (show i = 0 ∨ i = 1 by omega_using [hi]) with rfl | rfl
  · exact vd0 _ _
  · exact vd1 _ _

theorem set_lane (x : BitVec 128) (y : BitVec 64) {i j : Nat} (hi : i < 2) (hj : j < 2) : vdword (setLane x 64 i y) j = if i = j then y else vdword x j := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rcases (show i = 0 ∨ i = 1 by omega_using [hi]) with rfl | rfl <;> rcases (show j = 0 ∨ j = 1 by omega_using [hj]) with rfl | rfl <;>
    simp only [vdword, setLane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
      hk, decide_true, Bool.true_and, ite_true, ite_false, Nat.mul_zero, Nat.mul_one, Nat.sub_zero, reduceCtorEq] <;>
    (have h1 : k < 128 := by omega_using [hk]
     have h2 : 64 + k < 128 := by omega_using [hk]
     have h3 : ¬ 64 + k < 64 := by omega_using []
     simp [h1, h2, h3, hk])

theorem bif_some' {α : Type} {c : Bool} {a : Option α} {d : α} (h : (bif c then a else none) = some d) : c = true ∧ a = some d := by
  cases c
  · cases h
  · exact ⟨rfl, h⟩

theorem sh_ok {s : Nat} (h : (Nat.ble 1 s && Nat.blt s 64) = true) : 1 ≤ s ∧ s < 64 := by
  have h := Bool.and_eq_true .. ▸ h
  exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩

theorem shl_ev (s : State) (d n : VReg) {k : Nat} (h : k < 64) :
    (VOp.shift .shl .d2 d n k).eval s = some (d, VArr.d2.map2 (fun _ _ y => y <<< k) (s.v d) (s.v n)) := by
  simp only [reduceVOpEval, VShiftOp.ok, h, decide_true, ite_true]; rfl
theorem ushr_ev (s : State) (d n : VReg) {k : Nat} (h : 1 ≤ k ∧ k < 64) :
    (VOp.shift .ushr .d2 d n k).eval s = some (d, VArr.d2.map2 (fun _ _ y => y >>> k) (s.v d) (s.v n)) := by
  simp only [reduceVOpEval, VShiftOp.ok, h.1, Nat.le_of_lt h.2, decide_true, Bool.and_self, ite_true]; rfl
theorem usra_ev (s : State) (d n : VReg) {k : Nat} (h : 1 ≤ k ∧ k < 64) :
    (VOp.shift .usra .d2 d n k).eval s = some (d, VArr.d2.map2 (fun _ x y => x + y >>> k) (s.v d) (s.v n)) := by
  simp only [reduceVOpEval, VShiftOp.ok, h.1, Nat.le_of_lt h.2, decide_true, Bool.and_self, ite_true]; rfl

theorem stepV_ok (K : Pk b σ cf) {op : VOp} {e e' : En} (h : stepV cf e op = some e') : SOk b σ cf (.vop op) e e' := by
  unfold stepV at h
  split at h
  · exact sok_v K h fun ρ m R => ⟨_, rfl, by rw [show vdword _ 0 = (0 : BitVec 64) from StraightV.vdword_zero 0]; exact den_zero, by rw [show vdword _ 1 = (0 : BitVec 64) from StraightV.vdword_zero 1]; exact den_zero⟩
  · exact sok_v K h fun ρ m R => ⟨_, rfl, by rw [dup_lane _ (by decide)]; exact R.g _, by rw [dup_lane _ (by decide)]; exact R.g _⟩
  · rename_i d i n
    cases h1 : Nat.beq i 0 <;> rw [h1] at h <;> simp only [Bool.cond_true, Bool.cond_false] at h
    · obtain ⟨h2, h⟩ := bif_some' h
      have h2 := Nat.eq_of_beq_eq_true h2
      subst h2
      exact sok_v K h fun ρ m R => ⟨_, rfl, by rw [set_lane _ _ (by decide) (by decide)]; exact R.v _ (by decide), by rw [set_lane _ _ (by decide) (by decide)]; exact R.g _⟩
    · have h1 := Nat.eq_of_beq_eq_true h1
      subst h1
      exact sok_v K h fun ρ m R => ⟨_, rfl, by rw [set_lane _ _ (by decide) (by decide)]; exact R.g _, by rw [set_lane _ _ (by decide) (by decide)]; exact R.v _ (by decide)⟩
  · rename_i d n k
    obtain ⟨h2, h'⟩ := bif_some' h
    have h2 := vk_inj (Nat.eq_of_beq_eq_true h2)
    subst h2
    exact sok_v K h' fun ρ m R => ⟨_, congrArg (fun x => some (d, x)) (BitVec.or_self), R.v _ (by decide), R.v _ (by decide)⟩
  · exact sok_r K h (msk_go_mono _ _ _) (msk_go_mono _ _ _) fun ρ m R => ⟨_, rfl, by rw [StraightV.vdword_and]; exact msk_ok R.nm.z (R.v _ (by decide)) (R.v _ (by decide)), by rw [StraightV.vdword_and]; exact msk_ok R.nm.z (R.v _ (by decide)) (R.v _ (by decide))⟩
  · exact sok_v K h fun ρ m R => ⟨_, rfl, by rw [d2_lane _ _ _ (by decide)]; exact (R.v _ (by decide)).add R.nm.z (R.v _ (by decide)), by rw [d2_lane _ _ _ (by decide)]; exact (R.v _ (by decide)).add R.nm.z (R.v _ (by decide))⟩
  · exact sok_v K h fun ρ m R => ⟨_, rfl, by rw [d2_lane _ _ _ (by decide)]; exact (R.v _ (by decide)).sub R.nm.z (R.v _ (by decide)), by rw [d2_lane _ _ _ (by decide)]; exact (R.v _ (by decide)).sub R.nm.z (R.v _ (by decide))⟩
  · exact sok_v K h fun ρ m R => ⟨_, rfl, by rw [zip1_0]; exact R.v _ (by decide), by rw [zip1_1]; exact R.v _ (by decide)⟩
  · exact sok_v K h fun ρ m R => ⟨_, rfl, by rw [zip2_0]; exact R.v _ (by decide), by rw [zip2_1]; exact R.v _ (by decide)⟩
  · exact sok_v K h fun ρ m R => by
      rename_i d n k
      refine ⟨((m.v k ++ m.v n) >>> (8 * 8)).extractLsb' 0 128, rfl, ?_⟩
      have e : ((m.v k ++ m.v n) >>> (8 * 8)).extractLsb' 0 128 = ofVDwords (vdword (m.v n) 1) (vdword (m.v k) 0) := by
        rw [← ofVDwords_vdword (m.v n), ← ofVDwords_vdword (m.v k), ext8_pair]
        simp only [vd0, vd1]
      rw [e, vd0, vd1]
      exact ⟨R.v _ (by decide), R.v _ (by decide)⟩
  · exact sok_r K h (ush_mono _ _ _) (ush_mono _ _ _) fun ρ m R => ⟨_, rfl, by rw [d2_lane _ _ _ (by decide)]; exact ush_ok R.nm.z (R.v _ (by decide)) (R.v _ (by decide)), by rw [d2_lane _ _ _ (by decide)]; exact ush_ok R.nm.z (R.v _ (by decide)) (R.v _ (by decide))⟩
  · rename_i d n s
    cases h1 : Nat.beq s 3 <;> rw [h1] at h <;> simp only [Bool.cond_true, Bool.cond_false] at h
    · obtain ⟨h2, h⟩ := bif_some' h
      have h2 : s < 64 := Nat.le_of_ble_eq_true h2
      exact sok_v K h fun ρ m R => ⟨_, shl_ev _ _ _ h2, by rw [d2_lane _ _ _ (by decide)]; exact (R.v _ (by decide)).scl R.nm.z _,
        by rw [d2_lane _ _ _ (by decide)]; exact (R.v _ (by decide)).scl R.nm.z _⟩
    · have h1 := Nat.eq_of_beq_eq_true h1
      subst h1
      exact sok_r K h (ren_mono _) (ren_mono _) fun ρ m R => ⟨_, shl_ev _ _ _ (by decide), by rw [d2_lane _ _ _ (by decide)]; exact ren_ok R.nm.z (R.v _ (by decide)),
        by rw [d2_lane _ _ _ (by decide)]; exact ren_ok R.nm.z (R.v _ (by decide))⟩
  · obtain ⟨h2, h⟩ := bif_some' h
    have h2 := sh_ok h2
    exact sok_r K h (shr_mono _ _ _) (shr_mono _ _ _) fun ρ m R => ⟨_, ushr_ev _ _ _ h2, by rw [d2_lane _ _ _ (by decide)]; exact shr_ok R.nm.z h2 (R.v _ (by decide)),
      by rw [d2_lane _ _ _ (by decide)]; exact shr_ok R.nm.z h2 (R.v _ (by decide))⟩
  · obtain ⟨h2, h⟩ := bif_some' h
    have h2 := sh_ok h2
    exact sok_r K h (fun n l d hd => shr_mono _ _ _ n l d hd) (fun n l d hd => shr_mono _ _ _ n l d hd) fun ρ m R => ⟨_, usra_ev _ _ _ h2,
      by rw [d2_lane _ _ _ (by decide)]; exact fun n l H F => have g := shr_ok R.nm.z h2 (R.v _ (by decide)) n l H F; ⟨g.1, (R.v _ (by decide)).add R.nm.z g.2⟩,
      by rw [d2_lane _ _ _ (by decide)]; exact fun n l H F => have g := shr_ok R.nm.z h2 (R.v _ (by decide)) n l H F; ⟨g.1, (R.v _ (by decide)).add R.nm.z g.2⟩⟩
  · cases h

/-! ## Loads and stores -/

theorem at_ok (K : Pk b σ cf) {e : En} {m : M} (R : Rel b σ ρ cf e m) {r : Reg} {o n j : Nat} (h : e.at r o n = some j)
    (hd : ∀ t, t < n → (inR cf.rd (j + t) || inR cf.wr (j + t)) = true) :
    ∀ t, t < n → j + t < 4096 ∧ m.ix b r (o + 8 * t) = some (σ ((j + t) / 512) + (j + t) % 512) := by
  have hr := R.g r
  unfold En.at at h
  split at h
  · rename_i q c hq
    rw [hq] at hr
    obtain ⟨h1, h2⟩ := bif_some h
    simp only [Bool.and_eq_true] at h1
    have a1 := Nat.eq_of_beq_eq_true h1.1.1.1
    have a2 := Nat.eq_of_beq_eq_true h1.1.1.2
    have a3 := Nat.le_of_ble_eq_true h1.1.2
    have a4 : q < 8 := Nat.le_of_ble_eq_true h1.2
    intro t ht
    have lt : j + t < 4096 := by omega_using [h2, a3, a4, ht]
    have e1 : (j + t) / 512 = q := by omega_using [h2, a1, a2, a3, ht]
    have e2 : (j + t) % 512 = c / 8 + (o / 8 + t) := by omega_using [h2, a1, a2, a3, ht]
    have hn := K.n _ lt (hd t ht)
    rw [e1, e2] at hn ⊢
    refine ⟨lt, ?_⟩
    rw [ix_atN (u := σ q + c / 8) (hr.trans ?_) (o / 8 + t) (by omega_using [a2]) (by omega_using [hn])]
    · exact congrArg some (by omega_using [])
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (fun x => b.base + BitVec.ofNat 64 x) (by omega_using [a1])
  · cases h

theorem ld_some {e : En} {k : Nat} {x : V} (h : e.ld cf k = some x) : inR cf.rd k = true ∧ x = e.t.get k := by
  obtain ⟨h1, h2⟩ := bif_some h; exact ⟨h1, h2.symm⟩

theorem Rel.w {e : En} {m : M} (R : Rel b σ ρ cf e m) {k : Nat} (h : k < 4096) (hr : inR cf.rd k = true) :
    Den b σ ρ (e.t.get k) (m.w (σ (k / 512) + k % 512)) := by
  rw [← loc_w σ m h]; exact R.t _ (.w h (by rw [hr]; rfl))

/-! ## Products and carries -/

theorem prod_ok (h0 : ρ 0 = 1) {ok : I → Bool} {x y : V} {s : P} {u w : BitVec 64} (h : prod ok x y = some s) (hx : Den b σ ρ x u) (hy : Den b σ ρ y w) :
    ∃ X Y i j, u = wd X ∧ w = wd Y ∧ s.ev ρ = X * Y ∧ I.has i X ∧ I.has j Y ∧ ok i = true ∧ ok j = true := by
  unfold prod at h
  split at h
  · rename_i p i q j
    obtain ⟨h1, h2⟩ := bif_some h
    simp only [Bool.and_eq_true] at h1
    exact ⟨p.ev ρ, q.ev ρ, i, j, hx.1, hy.1, by rw [← h2, ev_mul h0 p h1.1.2 q h1.2, Int.mul_comm], hx.2, hy.2, h1.1.1.1, h1.1.1.2⟩
  · cases h

theorem mul_wd {u w : BitVec 64} {X Y : Int} (h : u = wd X) (k : w = wd Y) : u * w = wd (X * Y) := by
  rw [h, k, wd, wd, wd, BitVec.ofInt_mul]

theorem umulh_wd {u w : BitVec 64} {X Y : Int} (h : u = wd X) (k : w = wd Y) (hx : 0 ≤ X ∧ X < 2 ^ 64) (hy : 0 ≤ Y ∧ Y < 2 ^ 64) :
    BitVec.ofNat 64 (u.toNat * w.toNat / 2 ^ 64) = wd (X * Y / 2 ^ 64) := by
  rw [← wd_nat h hx, ← wd_nat k hy, ← Int.natCast_mul]
  generalize u.toNat * w.toNat = z
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega_using []

theorem smulh_wd {u w : BitVec 64} {X Y : Int} (h : u = wd X) (k : w = wd Y) (hx : -2 ^ 63 ≤ X ∧ X < 2 ^ 63) (hy : -2 ^ 63 ≤ Y ∧ Y < 2 ^ 63) :
    BitVec.ofInt 64 (u.toInt * w.toInt / 2 ^ 64) = wd (X * Y / 2 ^ 64) := by
  rw [wd_int h hx, wd_int k hy]

theorem adds_wd {u w : BitVec 64} {X Y k l : Int} (h : u = wd X) (g : w = wd Y) (hk : k = X / 2 ^ 64) (hl : l = Y / 2 ^ 64) :
    u + w + BitVec.ofNat 64 false.toNat = wd (X + Y) ∧ ((decide (2 ^ 64 ≤ u.toNat + w.toNat + false.toNat)).toNat : Int) = (X + Y) / 2 ^ 64 - k - l := by
  have a := wd_mod h
  have c := wd_mod g
  constructor
  · apply wd_of
    simp only [Bool.toNat_false, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega_using [a, c]
  · simp only [Bool.toNat_false, Nat.add_zero]
    by_cases hz : 2 ^ 64 ≤ u.toNat + w.toNat
    · rw [decide_eq_true hz]; simp only [Bool.toNat_true]; omega_using [a, c, hk, hl, hz]
    · rw [decide_eq_false hz]; simp only [Bool.toNat_false]; omega_using [a, c, hk, hl, hz]

theorem adc_wd {u w : BitVec 64} {c : Bool} {k l n : Int} (h : u = wd k) (g : w = wd l) (hc : (c.toNat : Int) = n - k - l) :
    u + w + BitVec.ofNat 64 c.toNat = wd n := by
  have a := wd_mod h
  have d := wd_mod g
  have z : c.toNat < 2 := by cases c <;> decide
  apply wd_of
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega_using [a, d, hc, z]

/-! ## A step -/

theorem Den.imm (h0 : ρ 0 = 1) (n : Nat) : Den b σ ρ (.w (.k n) (.i n 0 n 0)) (BitVec.ofNat 64 n) :=
  ⟨by rw [ev_k h0]; exact (BitVec.ofInt_natCast ..).symm, by rw [ev_k h0]; simp only [I.has]; omega_using []⟩

theorem bnd {α : Type} {o : Option Nat} {f : Nat → Option α} {x : α} (h : o.bind f = some x) : ∃ j, o = some j ∧ f j = some x := Option.bind_eq_some_iff.mp h

theorem bif_none' {α : Type} {c : Bool} {a : Option α} {d : α} (h : (bif c then none else a) = some d) : c = false ∧ a = some d := by
  cases c
  · exact ⟨rfl, h⟩
  · cases h

theorem not_blt {a c : Nat} (h : Nat.blt a c = false) : c ≤ a := by
  have : ¬ a < c := fun g => by rw [show Nat.blt a c = true from Nat.ble_eq_true_of_le g] at h; cases h
  omega_using [this]

/-- Two words in a row that may be read. -/
theorem two_ld {j : Nat} (h : inR cf.rd j = true) (h' : inR cf.rd (j + 1) = true) (t : Nat) (ht : t < 2) : (inR cf.rd (j + t) || inR cf.wr (j + t)) = true := by
  rcases (show t = 0 ∨ t = 1 by omega_using [ht]) with rfl | rfl
  · rw [Nat.add_zero, h]; rfl
  · rw [h']; rfl
theorem two_st {j : Nat} (h : inR cf.wr j = true) (h' : inR cf.wr (j + 1) = true) (t : Nat) (ht : t < 2) : (inR cf.rd (j + t) || inR cf.wr (j + t)) = true := by
  rcases (show t = 0 ∨ t = 1 by omega_using [ht]) with rfl | rfl
  · rw [Nat.add_zero, h, Bool.or_true]
  · rw [h', Bool.or_true]
theorem four {p : Nat → Bool} {j : Nat} (h : ∀ t, t < 2 → p (j + t) = true) (h' : ∀ t, t < 2 → p (j + 2 + t) = true) (t : Nat) (ht : t < 4) : p (j + t) = true := by
  by_cases c : t < 2
  · exact h t c
  · have := h' (t - 2) (by omega_using [ht]); rwa [show j + 2 + (t - 2) = j + t by omega_using [c]] at this

theorem st_put2 (K : Pk b σ cf) (m : M) {k k' : Nat} (hk : k < 4096) (hk' : k' < 4096) (h : inR cf.wr k = true) (h' : inR cf.wr k' = true) (x x' : BitVec 64) :
    St σ cf m ((m.put (σ (k / 512) + k % 512) x).put (σ (k' / 512) + k' % 512) x') k x k' x' ∧
      Kf σ cf m ((m.put (σ (k / 512) + k % 512) x).put (σ (k' / 512) + k' % 512) x') :=
  ⟨(st_put K m hk h x).1.two (st_put K _ hk' h' x').1, (st_put K m hk h x).2.trans (st_put K _ hk' h' x').2⟩

theorem step_ok (K : Pk b σ cf) {i : Instr} {e e' : En} (h : step cf e i = some e') : SOk b σ cf i e e' := by
  unfold step at h
  split at h
  · exact stepV_ok K h
  · -- mul
    split at h
    · rename_i s hs
      obtain ⟨h1, rfl⟩ := put_some h
      refine ⟨fun _ h => .tail _ h, fun ρ m F R => ⟨_, rfl, ?_, (st_set K m h1 _).2⟩⟩
      obtain ⟨X, Y, _, _, g1, g2, g3, _⟩ := prod_ok R.nm.z hs (R.g _) (R.g _)
      have hk := F _ (.head _)
      dsimp only at hk
      refine ⟨⟨R.nm.z, R.nm.b, fun d hd => ?_⟩, R.t.put1 (st_set K m h1 _).1 (K.lt _ h1) ⟨by rw [g3]; exact mul_wd g1 g2, hk⟩, R.f, fun k s h => ?_⟩
      · cases hd with
        | head => exact ⟨hk, trivial, fun _ h => absurd rfl h⟩
        | tail _ h => exact R.nm.d _ h
      · cases h; exact hk
    · cases h
  · -- umulh
    split at h
    · rename_i s k s' hs hl
      obtain ⟨h2, h⟩ := bif_some' h
      refine sok_set K _ h (fun _ => rfl) fun ρ m R => ?_
      obtain ⟨X, Y, _, _, g1, g2, g3, i1, i2, i3, i4⟩ := prod_ok R.nm.z hs (R.g _) (R.g _)
      have hk := R.last _ _ hl
      refine ⟨?_, hk⟩
      rw [hk, ← ev_beq ρ _ _ h2, g3]
      exact umulh_wd g1 g2 (i1.word i3) (i2.word i4)
    · cases h
  · -- smulh
    split at h
    · rename_i s k s' hs hl
      obtain ⟨h2, h⟩ := bif_some' h
      refine sok_set K _ h (fun _ => rfl) fun ρ m R => ?_
      obtain ⟨X, Y, _, _, g1, g2, g3, i1, i2, i3, i4⟩ := prod_ok R.nm.z hs (R.g _) (R.g _)
      have hk := R.last _ _ hl
      refine ⟨?_, hk⟩
      rw [hk, ← ev_beq ρ _ _ h2, g3]
      exact smulh_wd g1 g2 (i1.sword i3) (i2.sword i4)
    · cases h
  · -- adds
    rename_i d n k
    split at h
    · rename_i k₁ s₁ k₂ s₂ e1 e2
      obtain ⟨h1, rfl⟩ := put_some h
      refine ⟨fun _ h => .tail _ h, fun ρ m F R => ⟨_, rfl, ?_, ?_⟩⟩
      · have x := R.g n
        have y := R.g k
        rw [e1] at x; rw [e2] at y
        have hk := F _ (.head _)
        dsimp only at hk
        obtain ⟨a1, a2⟩ := adds_wd x.1 y.1 x.2 y.2
        have T := (st_set (σ := σ) K m h1 (m.g n + m.g k + BitVec.ofNat 64 false.toNat)).1
        refine ⟨⟨R.nm.z, R.nm.b, fun d hd => ?_⟩, R.t.put1 (m' := m.awc d (m.g n) (m.g k) false) ⟨T.l⟩ (K.lt _ h1) ⟨by rw [ev_add]; exact a1, hk⟩, ⟨?_, hk⟩, R.last⟩
        · cases hd with
          | head => exact ⟨hk, trivial, fun _ h => absurd rfl h⟩
          | tail _ h => exact R.nm.d _ h
        · rw [hk, ev_add]; exact a2
      · have f := (st_set (σ := σ) K m h1 (m.g n + m.g k + BitVec.ofNat 64 false.toNat)).2
        exact ⟨f.g, f.v, f.w, f.e⟩
    · cases h
  · -- adc
    rename_i d n k
    split at h
    · rename_i k₁ s₁ k₂ s₂ k₁' k₂' q s e1 e2 e3
      obtain ⟨h2, h⟩ := bif_some' h
      have h2 := Bool.and_eq_true .. ▸ h2
      refine sok_set K _ h (fun _ => rfl) fun ρ m R => ?_
      have x := R.g n
      have y := R.g k
      have f := R.f
      rw [e1] at x; rw [e2] at y; rw [e3] at f
      rw [← Nat.eq_of_beq_eq_true h2.1, ← Nat.eq_of_beq_eq_true h2.2] at f
      exact ⟨adc_wd x.1 y.1 f.1, f.2⟩
    · cases h
  · exact sok_set K _ h (fun _ => rfl) fun ρ m R => (R.g _).add R.nm.z (R.g _)
  · exact sok_set K _ h (fun _ => rfl) fun ρ m R => (R.g _).sub R.nm.z (R.g _)
  · -- addImm
    rename_i d n i
    obtain ⟨h2, h⟩ := bif_some' h
    have h2 : i < 4096 := Nat.le_of_ble_eq_true h2
    have ev : ∀ m : M, ex b (.addImm .x d n i) m = some (m.set d (m.g n + BitVec.ofNat 64 i)) := fun m => by simp only [ex, h2, ite_true]
    split at h
    · rename_i r o hg
      refine sok_set K _ h ev fun ρ m R => ?_
      have x := R.g n
      rw [hg] at x
      show m.g n + _ = _
      rw [show m.g n = _ from x, BitVec.add_assoc, ← BitVec.ofNat_add]
    · cases h3 : Nat.beq i 0 <;> rw [h3] at h
      · exact sok_set K _ h ev fun ρ m R => (R.g _).add R.nm.z (.imm R.nm.z _)
      · have h3 := Nat.eq_of_beq_eq_true h3
        subst h3
        exact sok_set K _ h ev fun ρ m R => by rw [show m.g n + BitVec.ofNat 64 0 = m.g n from BitVec.add_zero _]; exact R.g _
  · -- subImm
    rename_i d n i
    obtain ⟨h2, h⟩ := bif_some' h
    have h2 : i < 4096 := Nat.le_of_ble_eq_true h2
    exact sok_set K (fun m => m.g n - BitVec.ofNat 64 i) h (fun m => by simp only [ex, h2, ite_true]) fun ρ m R => (R.g _).sub R.nm.z (.imm R.nm.z _)
  · -- movz
    rename_i d i
    exact sok_set K _ h (fun _ => rfl) fun ρ m R => (show i.setWidth 64 = BitVec.ofNat 64 i.toNat from by apply BitVec.eq_of_toNat_eq; simp) ▸ .imm R.nm.z _
  · -- movn
    rename_i d i
    refine sok_set K _ h (fun _ => rfl) fun ρ m R => ⟨?_, ?_⟩
    · rw [ev_c R.nm.z]
      apply BitVec.eq_of_toNat_eq
      have := i.isLt
      rw [BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
      omega_using [this]
    · rw [ev_c R.nm.z]; simp only [I.has]; omega_using []
  · -- lsl
    rename_i d n s
    obtain ⟨h2, h⟩ := bif_some' h
    have h2 : s < 64 := Nat.le_of_ble_eq_true h2
    exact sok_set K (fun m => m.g n <<< s) h (fun m => by simp only [ex, h2, ite_true]) fun ρ m R => (R.g _).scl R.nm.z _
  · -- lsr
    rename_i d n s
    obtain ⟨h2, h⟩ := bif_some' h
    have h2 := sh_ok h2
    unfold En.res at h
    obtain ⟨h1, rfl⟩ := put_some h
    refine ⟨fun d hd => shr_mono _ _ _ _ _ d hd, fun ρ m F R => ⟨m.set d (m.g n >>> s), by simp only [ex, h2.2, ite_true], ?_, (st_set K m h1 _).2⟩⟩
    obtain ⟨g1, g2⟩ := shr_ok R.nm.z h2 (R.g n) _ _ R.nm F
    exact ⟨g1, R.t.put1 (st_set K m h1 _).1 (K.lt _ h1) g2, R.f, R.last⟩
  · -- ldr
    obtain ⟨j, h1, h⟩ := bnd h
    obtain ⟨x, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g2, rfl⟩ := ld_some h2
    obtain ⟨h3, rfl⟩ := put_some h
    refine ⟨fun _ h => h, fun ρ m F R => ?_⟩
    obtain ⟨l1, l2⟩ := at_ok K R h1 (fun t ht => by rw [Nat.lt_one_iff.mp ht, Nat.add_zero, g2]; rfl) 0 (by decide)
    simp only [Nat.add_zero, Nat.mul_zero] at l1 l2
    exact ⟨m.set _ _, by simp only [ex, l2, Option.map_some], ⟨R.nm, R.t.put1 (st_set K m h3 _).1 (K.lt _ h3) (R.w l1 g2), R.f, R.last⟩, (st_set K m h3 _).2⟩
  · -- str
    obtain ⟨j, h1, h⟩ := bnd h
    obtain ⟨h3, rfl⟩ := put_some h
    refine ⟨fun _ h => h, fun ρ m F R => ?_⟩
    obtain ⟨l1, l2⟩ := at_ok K R h1 (fun t ht => by rw [Nat.lt_one_iff.mp ht, Nat.add_zero, h3, Bool.or_true]) 0 (by decide)
    simp only [Nat.add_zero, Nat.mul_zero] at l1 l2
    exact ⟨m.put _ _, by simp only [ex, l2, Option.map_some], ⟨R.nm, R.t.put1 (st_put K m l1 h3 _).1 (K.lt _ h3) (R.g _), R.f, R.last⟩, (st_put K m l1 h3 _).2⟩
  · -- ldp
    rename_i t t' n o
    obtain ⟨c, h⟩ := bif_none' h
    obtain ⟨c1, c2⟩ := Bool.or_eq_false_iff.mp c
    have c1 : t ≠ t' := fun e => Nat.ne_of_beq_eq_false c1 (congrArg rk e)
    have c2 := not_blt c2
    obtain ⟨j, h1, h⟩ := bnd h
    obtain ⟨x, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g2, rfl⟩ := ld_some h2
    obtain ⟨g3, rfl⟩ := ld_some h3
    refine sok_two K h fun ρ m R => ?_
    obtain ⟨p1, p2, _⟩ := put2_some h
    have l := at_ok K R h1 (two_ld g2 g3)
    obtain ⟨a1, a2⟩ := l 0 (by decide)
    obtain ⟨b1, b2⟩ := l 1 (by decide)
    simp only [Nat.add_zero, Nat.mul_zero, Nat.mul_one] at a1 a2 b2
    exact ⟨(m.set t _).set t' _, _, _, by simp only [ex, c1, c2, a2, b2, ne_eq, not_false_eq_true, and_self, ite_true], rfl,
      (st_set K m p1 _).1.two (st_set K _ p2 _).1, (st_set K m p1 _).2.trans (st_set K _ p2 _).2, R.w a1 g2, R.w b1 g3⟩
  · -- stp
    rename_i t t' n o
    obtain ⟨c, h⟩ := bif_none' h
    have c2 := not_blt c
    obtain ⟨j, h1, h⟩ := bnd h
    refine sok_two K h fun ρ m R => ?_
    obtain ⟨p1, p2, _⟩ := put2_some h
    have l := at_ok K R h1 (two_st p1 p2)
    obtain ⟨a1, a2⟩ := l 0 (by decide)
    obtain ⟨b1, b2⟩ := l 1 (by decide)
    simp only [Nat.add_zero, Nat.mul_zero, Nat.mul_one] at a1 a2 b2
    have s := st_put2 K m a1 b1 p1 p2 (m.g t) (m.g t')
    exact ⟨(m.put _ _).put _ _, _, _, by simp only [ex, c2, a2, b2, ite_true], rfl, s.1, s.2, R.g _, R.g _⟩
  · -- ldrq
    rename_i t n o
    obtain ⟨c, h⟩ := bif_some' h
    have c := Nat.eq_of_beq_eq_true c
    obtain ⟨j, h1, h⟩ := bnd h
    obtain ⟨x, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g2, rfl⟩ := ld_some h2
    obtain ⟨g3, rfl⟩ := ld_some h3
    refine sok_two K h fun ρ m R => ?_
    obtain ⟨p1, p2, _⟩ := put2_some h
    have l := at_ok K R h1 (two_ld g2 g3)
    obtain ⟨a1, a2⟩ := l 0 (by decide)
    obtain ⟨b1, b2⟩ := l 1 (by decide)
    simp only [Nat.add_zero, Nat.mul_zero, Nat.mul_one] at a1 a2 b2
    exact ⟨m.setV t (ofVDwords (m.w (σ (j / 512) + j % 512)) (m.w (σ ((j + 1) / 512) + (j + 1) % 512))), _, _, by simp only [ex, c, a2, b2, ite_true], rfl,
      (st_setV m p1 _).1, (st_setV m p1 _).2,
      by rw [vd0]; exact R.w a1 g2, by rw [vd1]; exact R.w b1 g3⟩
  · -- strq
    rename_i t n o
    obtain ⟨c, h⟩ := bif_some' h
    have c := Nat.eq_of_beq_eq_true c
    obtain ⟨j, h1, h⟩ := bnd h
    refine sok_two K h fun ρ m R => ?_
    obtain ⟨p1, p2, _⟩ := put2_some h
    have l := at_ok K R h1 (two_st p1 p2)
    obtain ⟨a1, a2⟩ := l 0 (by decide)
    obtain ⟨b1, b2⟩ := l 1 (by decide)
    simp only [Nat.add_zero, Nat.mul_zero, Nat.mul_one] at a1 a2 b2
    have s := st_put2 K m a1 b1 p1 p2 (vdword (m.v t) 0) (vdword (m.v t) 1)
    exact ⟨(m.put _ _).put _ _, _, _, by simp only [ex, c, a2, b2, ite_true], rfl, s.1, s.2, R.v _ (by decide), R.v _ (by decide)⟩
  · -- ldpq
    rename_i t t' n o
    obtain ⟨c, h⟩ := bif_none' h
    obtain ⟨c, c3⟩ := Bool.or_eq_false_iff.mp c
    obtain ⟨c1, c2⟩ := Bool.or_eq_false_iff.mp c
    have c1 : t ≠ t' := fun e => Nat.ne_of_beq_eq_false c1 (congrArg vk e)
    have c2 := not_blt c2
    have c3 := Nat.eq_of_beq_eq_true (Bool.not_eq_false' .. ▸ c3)
    obtain ⟨j, h1, h⟩ := bnd h
    obtain ⟨x, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, h5, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e₁, h6, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g2, rfl⟩ := ld_some h2
    obtain ⟨g3, rfl⟩ := ld_some h3
    obtain ⟨g4, rfl⟩ := ld_some h4
    obtain ⟨g5, rfl⟩ := ld_some h5
    obtain ⟨p1, p2, rfl⟩ := put2_some h6
    obtain ⟨p3, p4, rfl⟩ := put2_some h
    refine ⟨fun _ h => h, fun ρ m _ R => ?_⟩
    have l := at_ok K R h1 (four (p := fun k => inR cf.rd k || inR cf.wr k) (two_ld g2 g3) (two_ld g4 g5))
    obtain ⟨a1, a2⟩ := l 0 (by decide)
    obtain ⟨b1, b2⟩ := l 1 (by decide)
    obtain ⟨d1, d2⟩ := l 2 (by decide)
    obtain ⟨f1, f2⟩ := l 3 (by decide)
    simp only [Nat.add_zero, Nat.mul_zero, Nat.mul_one] at a1 a2 b2
    rw [show o + 8 * 2 = o + 16 from rfl] at d2
    rw [show o + 8 * 3 = o + 16 + 8 from rfl] at f2
    have s1 := st_setV (σ := σ) m p1 (ofVDwords (m.w (σ (j / 512) + j % 512)) (m.w (σ ((j + 1) / 512) + (j + 1) % 512)))
    have s2 := st_setV (σ := σ) (m.setV t (ofVDwords (m.w (σ (j / 512) + j % 512)) (m.w (σ ((j + 1) / 512) + (j + 1) % 512)))) p3
      (ofVDwords (m.w (σ ((j + 2) / 512) + (j + 2) % 512)) (m.w (σ ((j + 3) / 512) + (j + 3) % 512)))
    exact ⟨(m.setV t _).setV t' _, by simp only [ex, c1, c2, c3, a2, b2, d2, f2, ne_eq, not_false_eq_true, and_self, ite_true],
      ⟨R.nm, (R.t.put2 s1.1 (K.lt _ p1) (K.lt _ p2) (by rw [vd0]; exact R.w a1 g2) (by rw [vd1]; exact R.w b1 g3)).put2 s2.1 (K.lt _ p3) (K.lt _ p4)
        (by rw [vd0]; exact R.w d1 g4) (by rw [vd1]; exact R.w f1 g5), R.f, R.last⟩, s1.2.trans s2.2⟩
  · -- stpq
    rename_i t t' n o
    obtain ⟨c, h⟩ := bif_none' h
    obtain ⟨c2, c3⟩ := Bool.or_eq_false_iff.mp c
    have c2 := not_blt c2
    have c3 := Nat.eq_of_beq_eq_true (Bool.not_eq_false' .. ▸ c3)
    obtain ⟨j, h1, h⟩ := bnd h
    obtain ⟨e₁, h6, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p1, p2, rfl⟩ := put2_some h6
    obtain ⟨p3, p4, rfl⟩ := put2_some h
    refine ⟨fun _ h => h, fun ρ m _ R => ?_⟩
    have l := at_ok K R h1 (four (p := fun k => inR cf.rd k || inR cf.wr k) (two_st p1 p2) (two_st p3 p4))
    obtain ⟨a1, a2⟩ := l 0 (by decide)
    obtain ⟨b1, b2⟩ := l 1 (by decide)
    obtain ⟨d1, d2⟩ := l 2 (by decide)
    obtain ⟨f1, f2⟩ := l 3 (by decide)
    simp only [Nat.add_zero, Nat.mul_zero, Nat.mul_one] at a1 a2 b2
    rw [show o + 8 * 2 = o + 16 from rfl] at d2
    rw [show o + 8 * 3 = o + 16 + 8 from rfl] at f2
    have s1 := st_put2 K m a1 b1 p1 p2 (vdword (m.v t) 0) (vdword (m.v t) 1)
    have s2 := st_put2 K ((m.put (σ (j / 512) + j % 512) (vdword (m.v t) 0)).put (σ ((j + 1) / 512) + (j + 1) % 512) (vdword (m.v t) 1)) d1 f1 p3 p4
      (vdword (m.v t') 0) (vdword (m.v t') 1)
    exact ⟨(((m.put _ _).put _ _).put _ _).put _ _, by simp only [ex, c2, c3, a2, b2, d2, f2, and_self, ite_true],
      ⟨R.nm, (R.t.put2 s1.1 (K.lt _ p1) (K.lt _ p2) (R.v _ (by decide)) (R.v _ (by decide))).put2 s2.1 (K.lt _ p3) (K.lt _ p4)
        (R.v _ (by decide)) (R.v _ (by decide)), R.f, R.last⟩, s1.2.trans s2.2⟩
  · cases h

/-- Code. -/
theorem runC_ok (K : Pk b σ cf) : ∀ {c : List Instr} {e e' : En}, runC cf c e = some e' →
    (∀ d ∈ e.d, d ∈ e'.d) ∧ ∀ ρ m, FL ρ e'.d → Rel b σ ρ cf e m → ∃ m', run b c m = some m' ∧ Rel b σ ρ cf e' m' ∧ Kf σ cf m m'
  | [], _, _, h => by cases h; exact ⟨fun _ h => h, fun ρ m _ R => ⟨m, rfl, R, .refl m⟩⟩
  | i :: c, e, e', h => by
    unfold runC at h
    split at h
    · rename_i e₁ h1
      obtain ⟨a1, a2⟩ := step_ok K h1
      obtain ⟨b1, b2⟩ := runC_ok K h
      refine ⟨fun d hd => b1 d (a1 d hd), fun ρ m F R => ?_⟩
      obtain ⟨m₁, c1, c2, c3⟩ := a2 ρ m (fun d hd => F d (b1 d hd)) R
      obtain ⟨m₂, d1, d2, d3⟩ := b2 ρ m₁ F c2
      exact ⟨m₂, by simp only [run, c1, Option.bind_some]; exact d1, d2, c3.trans d3⟩
    · cases h

end VG.Proof.Fe58.AArch64.Hyb
