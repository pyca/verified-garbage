module

public import VerifiedGarbage.Proof.Fe58.AArch64.Hyb.Madd
public import VerifiedGarbage.Proof.Fe58.AArch64.P521
public import VerifiedGarbage.Proof.Weierstrass.JacCoZ
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Fe58.AArch64.Hyb.Lit

/-!
# The functions on the accumulator, and what they are of points

`Jv C s m V Q`: the accumulator is a multiple `Q`, or its negative where `s` is `false`. `dblF_ok` doubles it, `maddF_ok` adds
an affine point to it, and `init_ok` starts it.
-/

-- separate module: points, from the values of the code's checks
@[expose] public section

namespace VG.Proof.Fe58.AArch64.Hyb

open VG VG.AArch64 VG.Impl.Fe58.AArch64 VG.Impl.Fe58.AArch64.Hyb VG.Proof.Fe58.AArch64 VG.Spec.Weierstrass VG.Proof.Weierstrass Lean.Grind

variable {b : Tall} {C : Curve}

/-! ## Slots -/

theorem kL_ev {ρ : Nat → Int} (h0 : ρ 0 = 1) {f : Nat → Nat} (h : ∀ i < 9, ρ (i + 1) = f i) : kL.v.ev ρ = (num f : Int) := by
  have e : kL.v.ev ρ = ρ 1 + 2 ^ 58 * ρ 2 + 2 ^ 116 * ρ 3 + 2 ^ 174 * ρ 4 + 2 ^ 232 * ρ 5 + 2 ^ 290 * ρ 6 + 2 ^ 348 * ρ 7 + 2 ^ 406 * ρ 8 + 2 ^ 464 * ρ 9 := by
    simp only [kL, wt, sumP, List.range, List.range.loop, List.map, List.foldr, ev_add, P.ev]
    grind
  have h1 : ρ 1 = f 0 := h 0 (by decide)
  have h2 : ρ 2 = f 1 := h 1 (by decide)
  have h3 : ρ 3 = f 2 := h 2 (by decide)
  have h4 : ρ 4 = f 3 := h 3 (by decide)
  have h5 : ρ 5 = f 4 := h 4 (by decide)
  have h6 : ρ 6 = f 5 := h 5 (by decide)
  have h7 : ρ 7 = f 6 := h 6 (by decide)
  have h8 : ρ 8 = f 7 := h 7 (by decide)
  have h9 : ρ 9 = f 8 := h 8 (by decide)
  rw [e]
  simp only [num, sumN]
  omega

theorem kL_ws {x : Nat × W} (hx : x ∈ kL.ws) : ∃ i < 9, x = (i, .w (.x (i + 1))) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact ⟨i, List.mem_range.mp hi, rfl⟩

theorem px_ev {ρ : Nat → Int} (h0 : ρ 0 = 1) (i : Nat) : (P.x i).ev ρ = ρ i := by
  have := ev_x h0 i 1 0
  unfold P.x
  rw [this]
  omega

theorem bd_get {n m i : Nat} (hi : i < n) : (bd n m)[i]? = some (0, m * 2 ^ 50) := by
  unfold bd
  rw [List.getElem?_replicate, ite_eq_left hi]

/-- Slot `n`'s limbs, as an element for the checks. -/
theorem slot_to {m : M} {n k : Nat} (hn : 9 * n + 9 ≤ 4096) (h : ∀ i < 9, m.sl n i ≤ k * 2 ^ 50) : Hf C m (Ls n k) (ev C.p m n) := by
  obtain ⟨y, hy⟩ : ∃ y : Nat → Int, y = fun j => if j = 0 then 1 else (m.sl n (j - 1) : Int) := ⟨_, rfl⟩
  have h0 : y 0 = 1 := by rw [hy]; rfl
  have h1 (i : Nat) : y (i + 1) = m.sl n i := by rw [hy]; rfl
  refine ⟨_, ⟨y, h0, fun i x hx => ?_, fun x hx => ?_, by rw [show (Ls n k).k.v = kL.v from rfl, Int.sub_self]; exact Int.dvd_zero _⟩, (congrArg zc (kL_ev h0 fun i _ => h1 i)).trans (zc_nat _)⟩
  · by_cases hi : i < 9
    · have e : (Ls n k).bd[i]? = some (0, k * 2 ^ 50) := bd_get hi
      rw [e] at hx
      cases hx
      have := h i hi
      rw [h1]
      constructor <;> omega
    · exact absurd (List.getElem?_eq_some_iff.mp hx).1 (by simp only [Ls, bd, List.length_replicate]; exact hi)
  · obtain ⟨i, hi, rfl⟩ := kL_ws hx
    show loc σ₀ m (9 * n + i) = wd ((P.x (i + 1)).ev y)
    rw [loc_w _ _ (by omega), σ₀_ix, px_ev h0, h1]
    exact wd_of (by rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have := (m.w (9 * n + i)).isLt; have e : m.sl n i = (m.w (9 * n + i)).toNat := rfl; omega)])

/-- And back. -/
theorem slot_of (H : C.p = Pr) {m : M} {n k : Nat} (hn : 9 * n + 9 ≤ 4096) (hk : k ≤ 1024) {x : Fe C} (h : Hf C m (Ls n k) x) : (∀ i < 9, m.sl n i ≤ k * 2 ^ 50) ∧ ev C.p m n = x := by
  obtain ⟨v, ⟨y, h0, h1, h2, h3⟩, h4⟩ := h
  have a (i : Nat) (hi : i < 9) : y (i + 1) = m.sl n i ∧ m.sl n i ≤ k * 2 ^ 50 := by
    have hb := h1 i _ (bd_get hi)
    have hw : loc σ₀ m (9 * n + i) = wd ((P.x (i + 1)).ev y) := h2 (i, .w (.x (i + 1))) (List.mem_map_of_mem (List.mem_range.mpr hi))
    rw [loc_w _ _ (by omega), σ₀_ix, px_ev h0] at hw
    have := wd_nat hw (by omega)
    have e : m.sl n i = (m.w (9 * n + i)).toNat := rfl
    omega
  refine ⟨fun i hi => (a i hi).2, ?_⟩
  have e : kL.v.ev y = (num (m.sl n) : Int) := kL_ev h0 fun i hi => (a i hi).1
  have h3 : (Pr : Int) ∣ kL.v.ev y - v := h3
  rw [← h4, ← zc_dvd H h3, e]
  exact (zc_nat _).symm

theorem Kw.sm {wr : List (Nat × Nat)} {m m' : M} (K : Kw wr m m') {n : Nat} (h : (List.range 9).all (fun i => !inR wr (9 * n + i)) = true) : Sm m' n m n := fun i hi =>
  K.w _ (.inr (Bool.not_eq_true' _ ▸ List.all_eq_true.mp h i (List.mem_range.mpr hi)))
theorem Kw.sm' {wr : List (Nat × Nat)} {m m' : M} (K : Kw wr m m') (h : below 315 wr = true) {n : Nat} (hn : 35 ≤ n) : Sm m' n m n := fun i hi => by
  by_cases h4 : 4096 ≤ 9 * n + i
  · exact K.w _ (.inl h4)
  · refine K.w _ (.inr (Bool.eq_false_iff.mpr fun e => ?_))
    have := below_ok h e (by omega)
    omega

/-! ## Doublings and additions, of points -/

/-- The accumulator is `Q`, or the negative of `Q` where `s` is `false`. -/
def Jv (C : Curve) (s : Bool) (m : M) (V : Prop) (Q : Point C) : Prop := ∃ x y z, DSt C m x y z ∧ (V → InvJ C x (bif s then y else -y) z Q)

theorem dj_p {p : Nat} [NeZero p] {x y z x' y' z' : Fin p} (hz : z' = 2 * y * z) (hx : x' = (3 * (x * x - z * z * (z * z))) * (3 * (x * x - z * z * (z * z))) - 8 * (x * y * y))
    (hy : y' = -((3 * (x * x - z * z * (z * z))) * (4 * (x * y * y) - x') - 8 * (y * y * (y * y)))) : (x', -y', z') = dblJF x y z := by
  rw [hy, hz]
  subst hx
  simp only [dblJF, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind
theorem dj_m {p : Nat} [NeZero p] {x y z x' y' z' : Fin p} (hz : z' = 2 * y * z) (hx : x' = (3 * (x * x - z * z * (z * z))) * (3 * (x * x - z * z * (z * z))) - 8 * (x * y * y))
    (hy : y' = -((3 * (x * x - z * z * (z * z))) * (4 * (x * y * y) - x') - 8 * (y * y * (y * y)))) : (x', -y', -z') = dblJF x (-y) z := by
  rw [hy, hz]
  subst hx
  simp only [dblJF, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem InvJ.neg2 (hC : Law C) {X Y Z : Fe C} {Q : Point C} (h : InvJ C X (-Y) (-Z) Q) : InvJ C X Y Z Q :=
  h.rescale hC (l := -1) (m := 1) (fun e => hC.one_ne_zero (by grind)) hC.one_ne_zero (by grind) (by grind) (by grind)

theorem dblF_ok (H : Crv C) {P : Point C} (hP : onCurve C P = true) {m : M} (hp : ∀ x ∈ dptr, m.g x.1 = b.base + BitVec.ofNat 64 x.2) (K : Cst C m) {s : Bool} {V : Prop} {k : Nat}
    (J : Jv C s m V (mul k P)) :
    T b dblF m fun m' => Jv C (!s) m' V (mul (2 * k) P) ∧ Kw (cwr ++ dblR) m m' ∧ Cst C m' ∧ ∀ x ∈ dptr, m'.g x.1 = b.base + BitVec.ofNat 64 x.2 := by
  obtain ⟨x, y, z, S, h⟩ := J
  refine callH fun n kn gn => T.mono (dbl_ok (fun a ha => (gn _ ?_ ?_ ?_).trans (hp a ha)) (K.keep kn (by decide)) (S.keep kn (by decide)))
    fun m' ⟨⟨x', y', z', S', hz, hx, hy⟩, k', K', p'⟩ => ⟨k'.g _ (by decide), ⟨x', y', z', S', fun v => ?_⟩, kn.trans k', K', p'⟩
  · exact (by decide : ∀ a ∈ dptr, a.1 ≠ .x30) a ha
  · exact (by decide : ∀ a ∈ dptr, a.1 ≠ .x16) a ha
  · exact (by decide : ∀ a ∈ dptr, a.1 ≠ .x17) a ha
  · have h := h v
    rw [Nat.two_mul, ← H.law.add_mul_mul hP]
    cases s
    · exact InvJ.neg2 H.law ((h : InvJ C x (-y) z _).dbl' H.law H.am3 (H.law.onCurve_mul hP _) (dj_m hz hx hy))
    · exact (h : InvJ C x y z _).dbl' H.law H.am3 (H.law.onCurve_mul hP _) (dj_p hz hx hy)

theorem ne_18 (H : C.p = Pr) : (18 : Fe C) ≠ 0 := fun e => by
  have : 18 % C.p = 0 % C.p := congrArg Fin.val e
  rw [H] at this
  exact absurd this (by decide +kernel)
theorem ne_3 (H : C.p = Pr) : (3 : Fe C) ≠ 0 := fun e => by
  have : 3 % C.p = 0 % C.p := congrArg Fin.val e
  rw [H] at this
  exact absurd this (by decide +kernel)

theorem kw_put (m : M) {i : Nat} (hi : i < 4096) (x : BitVec 64) : Kw [(i, i + 1)] m (m.put i x) := ⟨fun _ _ => rfl, fun _ _ => rfl, fun j hj => ite_eq_right fun e => by
  subst e
  rcases hj with hj | hj
  · exact absurd hi (Nat.not_lt.mpr hj)
  · exact absurd (Bool.false_ne_true (hj.symm.trans (by simp [inR]))) id⟩
theorem kw_set (m : M) (r : Reg) (x : BitVec 64) : Kw [(rk r, rk r + 1)] m (m.set r x) :=
  ⟨fun q hq => ite_eq_right fun e => by subst e; exact absurd (hq.symm.trans (by simp [inR])) Bool.false_ne_true, fun _ _ => rfl, fun _ _ => rfl⟩

theorem put_w (m : M) (i : Nat) (x : BitVec 64) : (m.put i x).w i = x := ite_eq_left rfl
theorem set_g (m : M) (r : Reg) (x : BitVec 64) : (m.set r x).g r = x := ite_eq_left rfl

/-- The addition, as a call: it keeps its return address in the area. -/
theorem maddF_ok {m : M} (p : m.g .x0 = b.base) (K : Cst C m) {x y z x₂ y₂ : Fe C} (S : DSt C m x y z) (h13 : Hf C m (Ls 13 512) x₂) (h14 : Hf C m (Ls 14 1024) y₂) :
    T b Hyb.maddF m fun m' => (∃ x' y' z', DSt C m' x' y' z' ∧ Sm18 C x y z x₂ y₂ x' y' z') ∧ Kw ((59, 60) :: cwr ++ addR) m m' ∧ Cst C m' ∧ m'.g .x0 = b.base := by
  refine callH fun n kn gn => ?_
  have pn := (gn .x0 (by decide) (by decide) (by decide)).trans p
  have e59 {m : M} (h : m.g .x0 = b.base) : m.ix b .x0 pL = some 59 := ix_atA (u := 0) (x0_atA h) 59 rfl (by decide)
  refine T.seq (T.cons (m' := n.put 59 (n.g .x30)) (by simp only [ex, e59 pn, Option.map_some]) (T.nil ?_))
  have k1 := kn.trans (kw_put n (i := 59) (by decide) (n.g .x30))
  have h59 : (n.put 59 (n.g .x30)).w 59 = n.g .x30 := put_w ..
  have p1 : (n.put 59 (n.g .x30)).g .x0 = b.base := pn
  generalize n.put 59 (n.g .x30) = m1 at *
  refine T.seq (T.mono (madd_ok p1 (K.keep k1 (by decide)) (S.hx.keep k1 (by decide)) (S.hn.keep k1 (by decide)) (S.hz.keep k1 (by decide)) (h13.keep k1 (by decide))
    (h14.keep k1 (by decide))) fun m2 ⟨⟨x', y', z', S', q⟩, k2, K2, p2⟩ => ?_)
  refine T.cons (m' := m2.set .x30 (m2.w 59)) (by simp only [ex, e59 p2, Option.map_some]) (T.nil ⟨?_, ?_⟩)
  · exact (set_g ..).trans ((k2.w 59 (.inr (by decide))).trans h59)
  · have k3 := kw_set m2 .x30 (m2.w 59)
    exact ⟨⟨x', y', z', S'.keep k3 (by decide), q⟩, ((k1.trans k2).trans k3).mono (by decide), K2.keep k3 (by decide), (k3.g .x0 (by decide)).trans p2⟩

/-- An addition to the accumulator's negative. -/
theorem Jv.add (H : Crv C) (hp : C.p = Pr) {A W : Point C} (hA : onCurve C A = true) (hW : onCurve C W = true) (n0 : A ≠ .infinity) (n1 : A ≠ W) {x y z x₂ y₂ x' y' z' : Fe C}
    (jA : InvJ C x (-y) z A) (hE : InvJ C x₂ y₂ 1 W) (q : Sm18 C x y z x₂ y₂ x' y' z') : InvJ C x' y' z' (Spec.Weierstrass.add A W) := by
  obtain ⟨q1, q2, q3⟩ := q
  refine (InvJ.maddE H.law H.am3 hA hW n0 n1 jA hE).rescale H.law (l := 18) (m := 1) (ne_18 hp) H.law.one_ne_zero ?_ ?_ ?_
  · rw [q1]; grind
  · rw [q2]; grind
  · rw [q3]; grind

/-! ## The start -/

/-- What the constants' code writes. -/
def cstR : List (Nat × Nat) := [(226, 256), (4150, 4160), (4201, 4208), (4226, 4227)]
theorem csts_chk : chk [] [(.x0, 0, 0)] [(0, 350)] cstR consts (csts.map fun s => ⟨s, .no, .nil⟩) = true := by lit_decide

theorem consts_ok {m : M} (h0 : m.g .x0 = b.base) : T b (.block consts) m fun m' => Cst C m' ∧ Kw cstR m m' := by
  refine T.mono (chk_T (n := 350) (ptr := [(.x0, 0)]) (Nat.le_trans (by decide) b.tall) csts_chk (by decide) (fun x hx => ?_) [] rfl trivial) fun m' ⟨⟨h1, h2, h3, h4⟩, k⟩ => ⟨⟨h1, h2, h3, h4⟩, k⟩
  rw [List.mem_singleton.mp hx]
  exact h0.trans (BitVec.add_zero _).symm

theorem ini_chk : gchk entH [Ls 13 512, Ls 14 1024] [(36, 46), (282, 292)] [⟨El kR e4 cc, .w 8, x1 1⟩, ⟨El kR pG cc, .w 8, x1 2⟩] = true := by lit_decide
theorem init_chk : gchk (cpR e4 pX ++ scale 2 pG pN ++ ones) [El kR e4 cc, El kR pG cc] [(10, 56), (144, 196)]
    [⟨El kR pX cc, .w 8, x1 1⟩, ⟨El kR pN cc, .w 8, x1 2 2⟩, ⟨El kR pV cc, .w 8, .k 1⟩, ⟨El kE pZ cc, .w 8, .k 1⟩] = true := by lit_decide

/-- The accumulator from an affine point. -/
theorem init_ok {m : M} (p : m.g .x0 = b.base) (K : Cst C m) {x y : Fe C} (h13 : Hf C m (Ls 13 512) x) (h14 : Hf C m (Ls 14 1024) y) :
    T b initH m fun m' => DSt C m' x y 1 ∧ Kw ([(10, 56), (144, 196), (282, 292)] ++ greg ++ strR) m m' ∧ Cst C m' ∧ m'.g .x0 = b.base := by
  refine T.seq ?_
  simp only [List.append_assoc]
  refine T.app (T.mono (glue ini_chk (by decide) p K (xs := [_, _]) rfl (by decide) ⟨h13, h14⟩) fun m0 ⟨⟨hx, hy⟩, k0, K0, p0⟩ => ?_)
  rw [← List.append_assoc (cpR e4 pX)]
  refine T.mono (glue init_chk (by decide) p0 K0 (xs := [x, y]) rfl (by decide) ⟨hx.to (by ev_f), hy.to (by ev_f)⟩) fun m1 ⟨⟨hX, hN, hA, hZ⟩, k1, K1, p1⟩ => ?_
  refine T.mono (start_ok p1 K1 (n := 2 * y) (x := x) (a := 1) (hN.to (by ev_f)) (hX.to (by ev_f)) (hA.to ?_)) fun m2 ⟨⟨h1, h2, h3, h4, h5, h6⟩, k2, K2, p2⟩ =>
    ⟨⟨h1, h2, (hZ.keep k2 (by decide)).to ?_, h3, _, _, _, h4, h5, h6, by grind⟩, ((k0.trans k1).trans k2).mono (by decide), K2, p2⟩
  all_goals (show (Semiring.natCast.natCast 1 - Semiring.natCast.natCast 0) * vl _ 0 * vl _ 0 + 0 = (1 : Fe C); simp only [vl]; grind)

/-! ## The end -/

theorem outX_chk : chk [El kE pX cc] [(.x0, 0, 0)] [(0, 350)] [(36, 45), (4216, 4217)] (outH pX 4) [⟨Ls 4 cc, .w 1 0 id, .c 1024 1 0 .nil⟩] = true := by lit_decide
theorem outZ_chk : chk [El kE pZ cc] [(.x0, 0, 0)] [(0, 350)] [(54, 63), (4216, 4217)] (outH pZ 6) [⟨Ls 6 cc, .w 1 0 id, .c 1024 1 0 .nil⟩] = true := by lit_decide

end VG.Proof.Fe58.AArch64.Hyb
