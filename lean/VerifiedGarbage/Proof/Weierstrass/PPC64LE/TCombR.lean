module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombT
public import VerifiedGarbage.Proof.Weierstrass.HambTop
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombZ
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Mont.PPC64LE.Step

/-!
# The rounds of Hamburg's comb with a top comb, on PPC64LE

`TCombCfg.roundsT` (`Impl/Weierstrass/PPC64LE/TCombT.lean`) for any code of its doubling, its load
and its addition, and any predicate for the accumulator, that meet `RoundOps`: from `HSafeT`
(`Proof/Weierstrass/HambTop.lean`) no addition is of equal or opposite points, and the accumulator
ends with `[hHiT 0]P` (`roundsT_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE.TCombR

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE
open VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE
open VG.Proof.Weierstrass.PPC64LE.TCombZ (eval_zero_sub1 countLoop30_ok)
open Spec.Weierstrass

/-- What the rounds need of their parts. `E r` is what every part keeps, with `r30 = r`; `Z z`
says that the accumulator holds `[z]P`, and `Q d` that the entry's slot holds `[d]P`, affine. -/
structure RoundOps (K : TCombCfg) (C : Curve) (P : Point C) (hb w' st B B' q : Nat) (dbl load add : Prog isa)
    (E : Nat → State → Prop) (Z Q : Int → State → Prop) : Prop where
  r30 : ∀ {r s}, E r s → s.gpr .r30 = BitVec.ofNat 64 r
  wrE : ∀ {r s} (g : Reg) (v : BitVec 64), g ∈ [Reg.r6, .r12, .r31] → E r s → E r (s.write g v)
  wr30 : ∀ {a s} (b : Nat), E a s → E b (s.write .r30 (BitVec.ofNat 64 b))
  wrZ : ∀ {z s} (g : Reg) (v : BitVec 64), Z z s → Z z (s.write g v)
  wrQ : ∀ {d s} (g : Reg) (v : BitVec 64), Q d s → Q d (s.write g v)
  entry : ∀ {i c s}, i < st → c < K.J → E (i + 1) s → s.gpr .r31 = BitVec.ofNat 64 c →
    WP isa (K.hentry30 hb st) s fun t => E (i + 1) t ∧ t.gpr .r31 = s.gpr .r31 ∧ Q (hDig B K.w st c i) t ∧
      ∀ z, Z z s → Z z t
  top : ∀ {i s}, i < st → E (i + 1) s → s.gpr .r31 = BitVec.ofNat 64 0 →
    s.gpr .r12 = BitVec.ofNat 64 (K.topRowT w') →
    WP isa ((K.topK w').hentryR30 (hb + K.w * st * K.J) st) s fun t => E (i + 1) t ∧ Q (hTopD B' w' st q i) t ∧
      ∀ z, Z z s → Z z t
  dbl : ∀ {r z s}, E r s → Z z s → WP isa dbl s fun t => E r t ∧ Z (2 * z) t
  load : ∀ {r d s}, E r s → Q d s → WP isa load s fun t => E r t ∧ Z d t
  add : ∀ {r z d s}, E r s → Z z s → Q d s → zmul z P ≠ .infinity → zmul z P ≠ zmul d P →
    WP isa add s fun t => E r t ∧ t.gpr .r31 = s.gpr .r31 ∧ Z (z + d) t

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {hb w' st B B' q : Nat} {dbl load add : Prog isa}
  {E : Nat → State → Prop} {Z Q : Int → State → Prop}

/-- The branch on the first round, `r30 = i + 1 = st`. -/
theorem firstT_ok (O : RoundOps K C P hb w' st B B' q dbl load add E Z Q) (h15 : st < 2 ^ 15) {i : Nat} (hi : i < st)
    {s : State} (e : E (i + 1) s) {a b rest : Prog isa} {R : State → Prop}
    (ha : i + 1 = st → WP isa a (s.write .r6 (s.gpr .r30 - BitVec.ofNat 64 st)) fun t => WP isa rest t R)
    (hb : i + 1 < st → WP isa b (s.write .r6 (s.gpr .r30 - BitVec.ofNat 64 st)) fun t => WP isa rest t R) :
    WP isa (.seq (.block [.subi .r6 .r30 st]) (.seq (.ite (.zero .d .r6) a b) rest)) s R := by
  refine WP.seq (wp_step (exec_subi (by decide) (Nat.le_of_lt h15)) (WP.block_nil ?_))
  refine WP.seq (WP.ite (decide (i + 1 = st)) (eval_zero_sub1 (by simp only [write_gpr, ite_true]; rw [O.r30 e])
    (by omega_using [hi, h15]) (by omega_using [h15])) ?_ ?_)
  · intro h; exact ha (of_decide_eq_true h)
  · intro h; exact hb (by have := of_decide_eq_false h; omega_using [this, hi])

/-- The rounds: `[hHiT 0]P`, for `B` whose additions are safe (`HSafeT`). -/
theorem roundsT_ok (O : RoundOps K C P hb w' st B B' q dbl load add E Z Q) (h1 : 1 ≤ st) (h15 : st < 2 ^ 15)
    (hJ : 1 ≤ K.J) (hJ15 : K.J < 2 ^ 15) (hrow : K.topRowT w' < 2 ^ 15) (hord : ZDvd C P)
    (hS : HSafeT C B B' K.w w' st K.J q True) {s : State} (e : E st (s.write .r30 (BitVec.ofNat 64 st))) :
    WP isa (K.roundsT hb w' st dbl load add) s fun t => E 0 t ∧ Z (hHiT B B' K.w w' st K.J q 0) t := by
  obtain ⟨s1, s2⟩ := hS trivial
  have ne : ∀ {a b : Int}, ¬ (C.n : Int) ∣ a - b → zmul a P ≠ zmul b P := fun h e => h (hord _ _ e)
  have nz : ∀ {a : Int}, ¬ (C.n : Int) ∣ a → zmul a P ≠ .infinity := fun {a} h => by
    rw [show (Point.infinity : Point C) = zmul 0 P by simp [zmul, Spec.Weierstrass.mul]]
    exact ne (by rwa [Int.sub_zero])
  unfold TCombCfg.roundsT
  refine WP.seq (wp_step (exec_li h15) (WP.block_nil ?_))
  refine countLoop30_ok (n := st) (Inv := fun r t => E r t ∧ (r < st → Z (hHiT B B' K.w w' st K.J q r) t))
    (fun r t I => O.r30 I.1) (fun r t r1 r2 I => ?_) (fun t I => ⟨I.1, I.2 (by omega_using [h1])⟩) h1
    (by omega_using [h15]) ⟨e, fun h => absurd h (Nat.lt_irrefl _)⟩
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega_using [r1]⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨Et, Zt⟩ := I
  have hi : i < st := r2
  generalize hz : hHiT B B' K.w w' st K.J q (i + 1) = z at Zt
  obtain ⟨-, s2i⟩ : True ∧ _ := ⟨trivial, s2 i hi⟩
  rw [hz] at s2i
  -- The doubling, then the top comb's entry.
  suffices hrest : ∀ u, E (i + 1) u → (i + 1 < st → Z (2 * z) u) → WP isa _ u fun t =>
      E i t ∧ (i < st → Z (hHiT B B' K.w w' st K.J q i) t) by
    refine firstT_ok O h15 hi Et (fun e' => WP.block_nil (hrest _ (O.wrE _ _ (by decide) Et) fun h => by omega_using [h, e']))
      fun h => WP.mono (O.dbl (O.wrE _ _ (by decide) Et) (O.wrZ _ _ (Zt h))) fun u ⟨a, b⟩ => hrest u a fun _ => b
  intro u Eu Zu
  unfold TCombCfg.entryTopT
  refine WP.seq (WP.seq (wp_step (exec_li (by decide)) (wp_step (exec_li hrow) (WP.block_nil ?_))))
  refine WP.mono (O.top hi (O.wrE _ _ (by decide) (O.wrE _ _ (by decide) Eu))
    (by simp only [write_gpr]; rfl) (by simp only [write_gpr, ite_true])) fun v ⟨Ev, Qv, Zv⟩ => ?_
  -- The top comb's entry loaded or added.
  generalize hd : hTopD B' w' st q i = d at Qv s2i
  suffices hrest : ∀ w, E (i + 1) w → Z (2 * z + d) w → WP isa _ w fun t =>
      E i t ∧ (i < st → Z (hHiT B B' K.w w' st K.J q i) t) by
    refine firstT_ok O h15 hi Ev (fun h => ?_) fun h => ?_
    · refine WP.mono (O.load (O.wrE _ _ (by decide) Ev) (O.wrQ _ _ Qv)) fun w ⟨a, b⟩ => hrest w a ?_
      obtain rfl : z = 0 := by rw [← hz, h]; exact hHiT_top ..
      simpa using b
    · obtain ⟨n1, n2⟩ := s1 i h
      rw [hz] at n1 n2
      rw [hd] at n2
      exact WP.mono (O.add (O.wrE _ _ (by decide) Ev) (O.wrZ _ _ (Zv _ (O.wrZ _ _ (O.wrZ _ _ (Zu h)))))
        (O.wrQ _ _ Qv) (nz n1) (ne n2)) fun w ⟨a, _, b⟩ => hrest w a b
  intro w Ew Zw
  -- The full combs.
  refine WP.seq (wp_step (exec_li hJ15) (WP.block_nil ?_))
  refine WP.seq (WP.mono (countLoop_ok (n := K.J)
    (Q := fun t => E (i + 1) t ∧ Z (2 * z + d + hPartT B K.w st K.J i 0) t)
    (Inv := fun j t => E (i + 1) t ∧ t.gpr .r31 = BitVec.ofNat 64 j ∧ Z (2 * z + d + hPartT B K.w st K.J i j) t)
    (fun j t L => L.2.1) (fun j t j1 j2 L => ?_) (fun t L => ⟨L.1, L.2.2⟩) hJ (by omega_using [hJ15])
    ⟨O.wrE _ _ (by decide) Ew, by simp only [write_gpr, ite_true], by
      rw [hPartT_top, Int.add_zero]; exact O.wrZ _ _ Zw⟩) fun t ⟨Et', Zt'⟩ => ?_)
  · obtain ⟨El, gl, Zl⟩ := L
    obtain ⟨n1, n2⟩ := s2i j j1 j2
    refine WP.seq (wp_decCounter j1 gl (WP.block_nil ?_))
    refine WP.seq (WP.mono (O.entry hi (c := j - 1) (by omega_using [j1, j2]) (O.wrE _ _ (by decide) El)
      (by simp only [write_gpr, ite_true])) fun x ⟨Ex, gx, Qx, Zx⟩ => ?_)
    refine WP.mono (O.add Ex (Zx _ (O.wrZ _ _ Zl)) Qx (nz n1) (ne n2)) fun y ⟨Ey, gy, Zy⟩ => ⟨Ey, ?_, ?_⟩
    · rw [gy, gx]; simp only [write_gpr, ite_true]
    · rwa [hPartT_step j1 j2, show ∀ a b c : Int, a + (b + c) = a + c + b from
        fun a b c => by omega_using []]
  · refine wp_step (exec_subi (by decide) (by decide)) (WP.block_nil ?_)
    rw [O.r30 Et', ofNat_pred64 (Nat.le_add_left 1 i), Nat.add_sub_cancel]
    refine ⟨O.wr30 i Et', fun _ => O.wrZ _ _ ?_⟩
    rw [hHiT_step hi, hz, hd, ← hPartT_zero, show ∀ a b c : Int, a + b + c = c + b + a from
      fun a b c => by omega_using []]
    exact Zt'

end

end VG.Proof.Weierstrass.PPC64LE.TCombR
