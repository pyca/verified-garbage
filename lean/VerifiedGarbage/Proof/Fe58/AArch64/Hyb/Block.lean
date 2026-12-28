module

public import VerifiedGarbage.Proof.Fe58.AArch64.Hyb.Sound
public import VerifiedGarbage.Spec.Weierstrass
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Checked code, for elements of the field

`Hf C m s x`: in `m`, the layout `s` holds the field's element `x`. `chk_T` is `chk_ok` for such facts, and `Hf.keep` says
which of them code leaves alone.
-/

-- separate module: field elements from the checker's integers
@[expose] public section

namespace VG.Proof.Fe58.AArch64.Hyb

open VG VG.AArch64 VG.Proof.Fe58.AArch64 VG.Spec.Weierstrass Lean.Grind

/-- An integer in a ring. -/
def zc {R : Type} [CommRing R] (x : Int) : R := Ring.intCast.intCast x

theorem zc_add {R : Type} [CommRing R] (x y : Int) : (zc (x + y) : R) = zc x + zc y := Ring.intCast_add x y
theorem zc_mul {R : Type} [CommRing R] (x y : Int) : (zc (x * y) : R) = zc x * zc y := Ring.intCast_mul x y
theorem zc_sub {R : Type} [CommRing R] (x y : Int) : (zc (x - y) : R) = zc x - zc y := Ring.intCast_sub x y
theorem zc_nat {R : Type} [CommRing R] (x : Nat) : (zc (x : Int) : R) = Semiring.natCast.natCast x := Ring.intCast_natCast x

/-- A polynomial's value in a ring. -/
def P.evR {R : Type} [CommRing R] (ρ : Nat → R) : P → R
  | .nil => 0
  | .c k a b t => (Semiring.natCast.natCast a - Semiring.natCast.natCast b) * ρ (k / 1024) * ρ (k % 1024) + t.evR ρ

theorem evR_eq {R : Type} [CommRing R] (ρ : Nat → Int) : ∀ p : P, (zc (p.ev ρ) : R) = p.evR fun i => zc (ρ i)
  | .nil => Ring.intCast_zero
  | .c k a b t => by rw [P.ev, P.evR, zc_add, zc_mul, zc_mul, zc_sub, zc_nat, zc_nat, evR_eq ρ t]

theorem nc_add {R : Type} [CommRing R] (a b : Nat) : (Semiring.natCast.natCast (a + b) : R) = Semiring.natCast.natCast a + Semiring.natCast.natCast b := Semiring.natCast_add a b
theorem nc_mul {R : Type} [CommRing R] (a b : Nat) : (Semiring.natCast.natCast (a * b) : R) = Semiring.natCast.natCast a * Semiring.natCast.natCast b := Semiring.natCast_mul a b

theorem evR_cons {R : Type} [CommRing R] (ρ : Nat → R) (k a b : Nat) (t : P) :
    (P.cons k a b t).evR ρ = (Semiring.natCast.natCast a - Semiring.natCast.natCast b) * ρ (k / 1024) * ρ (k % 1024) + t.evR ρ := by
  unfold P.cons
  cases h : Nat.beq a b
  · rfl
  · rw [Nat.eq_of_beq_eq_true h]; simp only [Bool.cond_true]; grind

theorem evR_addGo {R : Type} [CommRing R] (ρ : Nat → R) {f : P → P} {t : P} (hf : ∀ q, (f q).evR ρ = t.evR ρ + q.evR ρ) (k a b : Nat) :
    ∀ q, (P.addGo f k a b t q).evR ρ = (Semiring.natCast.natCast a - Semiring.natCast.natCast b) * ρ (k / 1024) * ρ (k % 1024) + t.evR ρ + q.evR ρ
  | .nil => by simp only [P.addGo, P.evR]; grind
  | .c k' a' b' t' => by
    unfold P.addGo
    cases h : Nat.blt k k'
    · cases h' : Nat.beq k k'
      · simp only [Bool.cond_false, P.evR, evR_addGo ρ hf k a b t']; grind
      · rw [Nat.eq_of_beq_eq_true h']; simp only [Bool.cond_false, Bool.cond_true, evR_cons, hf, P.evR, nc_add]; grind
    · simp only [Bool.cond_true, P.evR, hf]; grind

theorem evR_add {R : Type} [CommRing R] (ρ : Nat → R) : ∀ p q : P, (p.add q).evR ρ = p.evR ρ + q.evR ρ
  | .nil, q => by simp only [P.add, P.evR]; grind
  | .c k a b t, q => by simp only [P.add, P.evR]; exact evR_addGo ρ (evR_add ρ t) k a b q

theorem evR_neg {R : Type} [CommRing R] (ρ : Nat → R) : ∀ p : P, (p.scl 0 1).evR ρ = - p.evR ρ
  | .nil => by simp only [P.scl, P.evR]; grind
  | .c k a b t => by simp only [P.scl, evR_cons, evR_neg ρ t, P.evR, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero]; grind

theorem evR_sub {R : Type} [CommRing R] (ρ : Nat → R) (p q : P) : (p.sub q).evR ρ = p.evR ρ - q.evR ρ := by
  simp only [P.sub, evR_add, evR_neg]; grind

/-- `1`, and then the elements of a list. -/
def vl {R : Type} [CommRing R] (l : List R) : Nat → R
  | 0 => 1
  | i + 1 => l.getD i 0

/-- The area's words by their numbers. -/
abbrev σ₀ (q : Nat) : Nat := 512 * q

theorem σ₀_ix (k : Nat) : σ₀ (k / 512) + k % 512 = k := Nat.div_add_mod k 512

variable {b : Area} {C : Curve}

/-- The layout `s` holds `x`. -/
def Hf (C : Curve) (m : M) (s : Sp) (x : Fe C) : Prop := ∃ v : Int, Hs σ₀ m s v ∧ zc v = x

/-- What code leaves as it was: all but the words, lanes and registers in `wr`, by their numbers. -/
structure Kw (wr : List (Nat × Nat)) (m m' : M) : Prop where
  g : ∀ r, inR wr (rk r) = false → m'.g r = m.g r
  v : ∀ r, inR wr (vk r) = false → m'.v r = m.v r
  w : ∀ i, 4096 ≤ i ∨ inR wr i = false → m'.w i = m.w i

/-- Whether no word or lane of `s` is in `wr`. -/
def Sp.off (wr : List (Nat × Nat)) (s : Sp) : Bool := s.k.ws.all fun x => bif Nat.blt (s.at_ + x.1) 4096 then !inR wr (s.at_ + x.1) else
  Nat.blt (s.at_ + x.1) 4160 && !inR wr (4096 + 2 * ((s.at_ + x.1 - 4096) / 2))

theorem Kw.refl (wr : List (Nat × Nat)) (m : M) : Kw wr m m := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem inR_app (l l' : List (Nat × Nat)) (k : Nat) : inR (l ++ l') k = (inR l k || inR l' k) := List.any_append

theorem Kw.trans {wr wr' : List (Nat × Nat)} {m m' m'' : M} (h : Kw wr m m') (k : Kw wr' m' m'') : Kw (wr ++ wr') m m'' :=
  ⟨fun r hr => by rw [inR_app, Bool.or_eq_false_iff] at hr; exact (k.g r hr.2).trans (h.g r hr.1),
   fun r hr => by rw [inR_app, Bool.or_eq_false_iff] at hr; exact (k.v r hr.2).trans (h.v r hr.1),
   fun i hi => (k.w i (hi.imp id fun hr => by rw [inR_app, Bool.or_eq_false_iff] at hr; exact hr.2)).trans
     (h.w i (hi.imp id fun hr => by rw [inR_app, Bool.or_eq_false_iff] at hr; exact hr.1))⟩

/-- Whether `wr` is within `wr'`. -/
def sub (wr wr' : List (Nat × Nat)) : Bool := wr.all fun x => wr'.any fun y => Nat.ble y.1 x.1 && Nat.ble x.2 y.2

theorem sub_ok {wr wr' : List (Nat × Nat)} (h : sub wr wr' = true) {k : Nat} (hk : inR wr' k = false) : inR wr k = false := by
  cases e : inR wr k
  · rfl
  · obtain ⟨x, hx, h1⟩ := List.any_eq_true.mp e
    obtain ⟨y, hy, h2⟩ := List.any_eq_true.mp (List.all_eq_true.mp h x hx)
    rw [Bool.and_eq_true] at h1 h2
    have a := Nat.le_of_ble_eq_true h1.1
    have b : k < x.2 := Nat.le_of_ble_eq_true h1.2
    refine absurd (hk.symm.trans (List.any_eq_true.mpr ⟨y, hy, ?_⟩)) Bool.false_ne_true
    rw [Bool.and_eq_true]
    exact ⟨Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true h2.1) a), Nat.ble_eq_true_of_le (Nat.le_trans b (Nat.le_of_ble_eq_true h2.2))⟩

theorem Kw.mono {wr wr' : List (Nat × Nat)} {m m' : M} (h : Kw wr m m') (k : sub wr wr' = true) : Kw wr' m m' :=
  ⟨fun r hr => h.g r (sub_ok k hr), fun r hr => h.v r (sub_ok k hr), fun i hi => h.w i (hi.imp id (sub_ok k))⟩

theorem vk_ofNat : ∀ i < 32, vk (VReg.ofNat i) = 4096 + 2 * i := by decide

theorem Hs.congr {σ σ' : Nat → Nat} {m m' : M} {s s' : Sp} {v : Int} (hk : s'.k = s.k) (hb : s'.bd = s.bd) (h : ∀ x ∈ s.k.ws, loc σ' m' (s'.at_ + x.1) = loc σ m (s.at_ + x.1))
    (H : Hs σ m s v) : Hs σ' m' s' v := by
  obtain ⟨y, h1, h2, h3, h4⟩ := H
  refine ⟨y, h1, by rw [hb]; exact h2, fun x hx => ?_, by rw [hk]; exact h4⟩
  rw [hk] at hx ⊢
  exact (h x hx).trans (h3 x hx)

theorem Hf.keep {wr : List (Nat × Nat)} {m m' : M} {s : Sp} {x : Fe C} (K : Kw wr m m') (o : s.off wr = true) (h : Hf C m s x) : Hf C m' s x := by
  obtain ⟨v, h1, h2⟩ := h
  refine ⟨v, h1.congr rfl rfl fun x hx => ?_, h2⟩
  have o := List.all_eq_true.mp o x hx
  cases e : Nat.blt (s.at_ + x.1) 4096
  · rw [e, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at o
    have h1 : ¬ s.at_ + x.1 < 4096 := fun c => Bool.false_ne_true (e.symm.trans (Nat.ble_eq_true_of_le c))
    have h2 : s.at_ + x.1 < 4160 := Nat.le_of_ble_eq_true o.1
    unfold loc
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, K.v _ (by rw [vk_ofNat _ (by omega_using [h1, h2])]; exact o.2)]
  · rw [e, Bool.cond_true, Bool.not_eq_true'] at o
    have h1 : s.at_ + x.1 < 4096 := Nat.le_of_ble_eq_true e
    rw [loc_w _ _ h1, loc_w _ _ h1, σ₀_ix]
    exact K.w _ (.inr o)

/-- What a list of layouts holds. -/
def Pre (C : Curve) (m : M) : List Sp → List (Fe C) → Prop
  | [], _ => True
  | [s], xs => Hf C m s (xs.headD 0)
  | s :: l, xs => Hf C m s (xs.headD 0) ∧ Pre C m l xs.tail

/-- What a list of results holds. -/
def Pst (C : Curve) (m : M) (ρ : Nat → Fe C) : List Out → Prop
  | [] => True
  | [o] => Hf C m o.s (o.e.evR ρ)
  | o :: l => Hf C m o.s (o.e.evR ρ) ∧ Pst C m ρ l

theorem Pre.get {m : M} : ∀ {l : List Sp} {xs : List (Fe C)}, Pre C m l xs → ∀ i s, l[i]? = some s → Hf C m s (xs.getD i 0)
  | [_], [], h, 0, _, e => by cases e; exact h
  | [_], _ :: _, h, 0, _, e => by cases e; exact h
  | _ :: _ :: _, [], h, 0, _, e => by cases e; exact h.1
  | _ :: _ :: _, _ :: _, h, 0, _, e => by cases e; exact h.1
  | _ :: _ :: _, [], h, i + 1, s, e => Pre.get h.2 i s e
  | _ :: _ :: _, _ :: _, h, i + 1, s, e => Pre.get h.2 i s e

theorem Pst.of {m : M} {ρ : Nat → Fe C} : ∀ {l : List Out}, (∀ o ∈ l, Hf C m o.s (o.e.evR ρ)) → Pst C m ρ l
  | [], _ => trivial
  | [o], h => h o (List.mem_singleton.mpr rfl)
  | o :: _ :: _, h => ⟨h o List.mem_cons_self, Pst.of fun o ho => h o (List.mem_cons_of_mem _ ho)⟩

theorem zc_dvd (H : C.p = Pr) {x y : Int} (h : (Pr : Int) ∣ x - y) : (zc x : Fe C) = zc y := by
  have e : (zc (x - y) : Fe C) = 0 := (IsCharP.intCast_eq_zero_iff (α := Fe C) C.p (x - y)).mpr (Int.emod_eq_zero_of_dvd (by rw [H]; exact h))
  rw [zc_sub] at e
  grind

/-- `chk_ok`, in the field. -/
theorem chk_f {σ : Nat → Nat} {pre : List Sp} {ptr : List (Reg × Nat × Nat)} {rd wr : List (Nat × Nat)} {c : List Instr} {post : List Out}
    (h : chk pre ptr rd wr c post = true) (K : Pk b σ ⟨bdsOf pre, rd, wr⟩) {m : M}
    (hp : ∀ x ∈ ptr, m.g x.1 = b.base + BitVec.ofNat 64 (8 * σ x.2.1) + BitVec.ofNat 64 x.2.2) {xs : List (Fe C)}
    (A : ∀ i s, pre[i]? = some s → ∃ v, Hs σ m s v ∧ zc v = xs.getD i 0) (hl : pre.length = xs.length) :
    ∃ m', run b c m = some m' ∧ Kf σ ⟨bdsOf pre, rd, wr⟩ m m' ∧ ∀ o ∈ post, ∃ v, Hs σ m' o.s v ∧ zc v = o.e.evR (vl xs) := by
  have ⟨v, hv⟩ : ∃ v : Nat → Int, ∀ i, (∀ s, pre[i]? = some s → Hs σ m s (v i)) ∧ zc (v i) = xs.getD i 0 := by
    refine Classical.axiomOfChoice (r := fun i (v : Int) => (∀ s, pre[i]? = some s → Hs σ m s v) ∧ zc v = xs.getD i 0) fun i => ?_
    cases e : pre[i]? with
    | some s => obtain ⟨v, h1, h2⟩ := A i s e; exact ⟨v, fun _ h => by cases h; exact h1, h2⟩
    | none =>
      refine ⟨0, fun _ h => absurd h (Option.some_ne_none _).symm, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [← hl]; exact List.getElem?_eq_none_iff.mp e)]
      exact Ring.intCast_zero
  obtain ⟨m', h1, h2, h3⟩ := chk_ok h K hp fun i s hs => (hv i).1 s hs
  refine ⟨m', h1, h2, fun o ho => ⟨_, h3 o ho, ?_⟩⟩
  rw [evR_eq]
  congr 1
  funext i
  match i with
  | 0 => exact Ring.intCast_one
  | i + 1 => exact (hv i).2

/-- Whether the words in `l` are below `n`. -/
def below (n : Nat) (l : List (Nat × Nat)) : Bool := l.all fun x => Nat.ble x.2 n || Nat.ble 4096 x.1

theorem below_ok {n k : Nat} {l : List (Nat × Nat)} (h : below n l = true) (hk : inR l k = true) (h4 : k < 4096) : k < n := by
  obtain ⟨x, hx, h1⟩ := List.any_eq_true.mp hk
  have := List.all_eq_true.mp h x hx
  rw [Bool.and_eq_true] at h1
  rw [Bool.or_eq_true] at this
  have a := Nat.le_of_ble_eq_true h1.1
  have b : k < x.2 := Nat.le_of_ble_eq_true h1.2
  rcases this with g | g
  · exact Nat.lt_of_lt_of_le b (Nat.le_of_ble_eq_true g)
  · exact absurd (Nat.le_trans (Nat.le_of_ble_eq_true g) a) (Nat.not_le.mpr h4)

theorem pk₀ {bd rd wr : List (Nat × Nat)} (hr : below b.n (rd ++ wr) = true) (hw : wr.all (fun x => Nat.ble x.2 4299) = true) : Pk b σ₀ ⟨bd, rd, wr⟩ :=
  ⟨fun k hk => by
    obtain ⟨x, hx, h1⟩ := List.any_eq_true.mp hk
    rw [Bool.and_eq_true] at h1
    exact Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true h1.2) (Nat.le_of_ble_eq_true (List.all_eq_true.mp hw x hx)),
   fun k hk h => by rw [σ₀_ix]; exact below_ok hr (by rw [inR_app]; exact h) hk,
   fun k k' _ _ _ _ h => by rw [σ₀_ix, σ₀_ix] at h; exact h.symm⟩

theorem below_mono {n n' : Nat} {l : List (Nat × Nat)} (h : below n l = true) (k : n ≤ n') : below n' l = true :=
  List.all_eq_true.mpr fun x hx => by
    have := List.all_eq_true.mp h x hx
    rw [Bool.or_eq_true] at this ⊢
    exact this.imp (fun g => Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true g) k)) id

/-- Checked code whose places are those of the area. -/
theorem chk_T {n : Nat} (hn : n ≤ b.n) {pre : List Sp} {ptr : List (Reg × Nat)} {rd wr : List (Nat × Nat)} {c : List Instr} {post : List Out}
    (h : chk pre (ptr.map fun x => (x.1, 0, x.2)) rd wr c post = true) (hr : (below n (rd ++ wr) && wr.all fun x => Nat.ble x.2 4299) = true) {m : M}
    (hp : ∀ x ∈ ptr, m.g x.1 = b.base + BitVec.ofNat 64 x.2) (xs : List (Fe C)) (hl : pre.length = xs.length) (A : Pre C m pre xs) :
    T b (.block c) m fun m' => Pst C m' (vl xs) post ∧ Kw wr m m' := by
  rw [Bool.and_eq_true] at hr
  obtain ⟨m', h1, h2, h3⟩ := chk_f h (pk₀ (below_mono hr.1 hn) hr.2) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [hp y hy, show 8 * σ₀ 0 = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]) A.get hl
  refine T.run h1 ⟨Pst.of fun o ho => h3 o ho, h2.g, h2.v, fun i hi => h2.w i fun k hk hw => ?_⟩
  rw [σ₀_ix]
  rcases hi with hi | hi
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hk hi)
  · exact fun e => Bool.false_ne_true (hi.symm.trans (e ▸ hw))

/-! ## Places -/

/-- `n` limbs up to `m 2^50`. -/
def bd (n m : Nat) : List (Nat × Nat) := List.replicate n (0, m * 2 ^ 50)
/-- A layout at a byte of the area, for limbs up to `m 2^50`. -/
def El (k : Kind) (a m : Nat) : Sp := ⟨k, a / 8, bd k.n m⟩
/-- A factor or a square that is about reduced. -/
abbrev cc : Nat := 257
/-- A product that is finished but not carried. -/
def Fr (a h : Nat) : Sp := ⟨kF, a / 8, List.replicate 9 (260 * 2 ^ 50, h * 2 ^ 50)⟩
/-- The constants, in their registers and in the area. -/
def cs : Sp := ⟨kK [(1, 0), (0, 0), (0, 6), (0, 0), (0, 57), (0, 58), (2 ^ 58 - 1, 0), (2 ^ 58 - 1, 0), (2 ^ 58 - 1, 0), (2 ^ 57 - 1, 0)], vk .v27, []⟩
def csts : List Sp := [cs, ⟨kC 4, 226, []⟩, ⟨kC 14, 236, []⟩, ⟨kC 22, 246, []⟩]

/-- `c x_i` and `c x_i x_j`, for the elements after the constants. -/
def x1 (i : Nat) (c : Nat := 1) : P := .c (1024 * (4 + i)) c 0 .nil
def x2 (i j : Nat) (c : Nat := 1) : P := .c (mk2 (4 + i) (4 + j)) c 0 .nil

theorem vl_4 {R : Type} [CommRing R] (l : List R) {i : Nat} (hi : 0 < i) : vl (0 :: 0 :: 0 :: 0 :: l) (4 + i) = vl l i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [show 4 + (0 + j + 1) = j + 4 + 1 by omega_using [], show 0 + j + 1 = j + 1 by omega_using []]
  rfl
theorem evR_x1 {R : Type} [CommRing R] (l : List R) {i c : Nat} (h0 : 0 < i) : (x1 i c).evR (vl (0 :: 0 :: 0 :: 0 :: l)) = Semiring.natCast.natCast c * vl l i := by
  rw [x1, P.evR, P.evR, Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod_right, vl_4 l h0, vl]
  grind
theorem evR_x2 {R : Type} [CommRing R] (l : List R) {i j c : Nat} (h0 : 0 < i) (h1 : 0 < j) (hi : i < 1000) (hj : j < 1000) :
    (x2 i j c).evR (vl (0 :: 0 :: 0 :: 0 :: l)) = Semiring.natCast.natCast c * (vl l i * vl l j) := by
  rw [← vl_4 l h0, ← vl_4 l h1, x2, P.evR, P.evR]
  unfold mk2
  cases Nat.ble (4 + i) (4 + j)
  · rw [Bool.cond_false, show (1024 * (4 + i) + (4 + j)) / 1024 = 4 + i by omega_using [hj], show (1024 * (4 + i) + (4 + j)) % 1024 = 4 + j by omega_using [hj]]; grind
  · rw [Bool.cond_true, show (1024 * (4 + j) + (4 + i)) / 1024 = 4 + j by omega_using [hi], show (1024 * (4 + j) + (4 + i)) % 1024 = 4 + i by omega_using [hi]]; grind

theorem Hf.to {m : M} {s : Sp} {x y : Fe C} (h : Hf C m s x) (e : x = y) : Hf C m s y := e ▸ h

/-- Values of a check's results. -/
macro "ev_f" : tactic => `(tactic| (simp (discharger := decide) only [evR_x1, evR_x2, evR_add, evR_sub, evR_neg, vl, List.getD_cons_zero, List.getD_cons_succ]; try grind))

/-- The constants are there. -/
def Cst (C : Curve) (m : M) : Prop := Pre C m csts [0, 0, 0, 0]

theorem Cst.keep {wr : List (Nat × Nat)} {m m' : M} (K : Kw wr m m') (o : csts.all (·.off wr) = true) (h : Cst C m) : Cst C m' := by
  have o := List.all_eq_true.mp o
  exact ⟨h.1.keep K (o _ (.head _)), h.2.1.keep K (o _ (.tail _ (.head _))), h.2.2.1.keep K (o _ (.tail _ (.tail _ (.head _)))),
    h.2.2.2.keep K (o _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩

theorem Cst.pre {m : M} (h : Cst C m) {l : List Sp} {xs : List (Fe C)} (k : Pre C m l xs) (hl : l ≠ []) : Pre C m (csts ++ l) (0 :: 0 :: 0 :: 0 :: xs) := by
  match l, hl with
  | _ :: _, _ => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, k⟩

end VG.Proof.Fe58.AArch64.Hyb
