module

public import VerifiedGarbage.Proof.P384.AArch64.Steps
public import VerifiedGarbage.Proof.P384.AArch64.Double
public import VerifiedGarbage.Impl.P384.AArch64.Window
public import VerifiedGarbage.Proof.Fe58.AArch64.P521
public import VerifiedGarbage.Proof.Weierstrass.OddWin
public import VerifiedGarbage.Proof.Weierstrass.Tangent
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Weierstrass.Hamburg
import VerifiedGarbage.Proof.Fe58.AArch64.CombTable
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp

/-! # `[k]P` on P-384 on AArch64 -/

-- separate module: the multiplication, which a change to the ECDH around it does not rebuild

@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.P384.AArch64

open VG VG.AArch64 VG.Impl.P384.AArch64
open VG.Impl.Mont.AArch64.P384Field (tl th adds subs shl)
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Mont.AArch64.P384Field
open VG.Proof.Ed25519.AArch64 (Keeps read_x)
open VG.Proof.Fe58.AArch64 (Area T M Ar Fr look Kp Kv ex run ix_atN nW M.set M.setV M.put M.ln)
open Spec.Weierstrass VG.Proof.Weierstrass

/-- What the proofs need of P-384. -/
structure Crv (C : Curve) : Prop where
  law : Law C
  ord : PrimeOrder C
  am3 : AM3 C
  p : C.p = VG.Proof.Mont.AArch64.P384Field.p
  n : 34 ≤ C.n
  n1 : 128 ≤ C.n
  n2 : C.n % 2 = 1
  n3 : C.n % 64 = 51
  n4 : C.n < 2 ^ 384

variable {b : Area} {C : Curve}

/-! ## Points -/

theorem upd_eq {q : Nat} (E : Nat → Fin q) (o : Nat) (x : Fin q) : upd E o x o = x := ite_eq_left rfl
theorem upd_ne {q : Nat} (E : Nat → Fin q) {o n : Nat} (x : Fin q) (h : n ≠ o) : upd E o x n = E n := ite_eq_right h

theorem dblS_ev {h : Fe C} (E : Nat → Fe C) :
    (evs h E dblS 0, evs h E dblS 1, evs h E dblS 2, evs h E dblS 3, evs h E dblS 8) = dblT (E 0) (E 1) (E 2) (E 3) (E 8) ∧ ∀ n, 10 ≤ n → evs h E dblS n = E n := by
  refine ⟨?_, fun n hn => ?_⟩
  · simp only [evs, dblS, upd, evS, dblT, Nat.reduceEqDiff, ite_true, ite_false]
  · have h (k : Nat) (hk : k < 10) : ¬ n = k := by omega
    simp only [evs, dblS, upd, h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 8, Nat.reduceLT, ite_false]

/-- The doubling of the accumulator in tangent coordinates (slots 0 to 3 and 8): its negative's double. -/
theorem dblS_tan (hC : Law C) (ha : AM3 C) {h f : Fe C} (hh : 2 * h = 1) {E : Nat → Fe C} {Q : Point C} (hQ : onCurve C Q = true)
    (t : TanJ C h f (E 0) (E 1) (E 2) (E 3) (E 8) Q) :
    TanJ C h f (evs h E dblS 0) (evs h E dblS 1) (evs h E dblS 2) (evs h E dblS 3) (evs h E dblS 8) (negPt (Spec.Weierstrass.add Q Q)) := by
  have e := (dblS_ev (h := h) E).1
  have e0 : evs h E dblS 0 = (dblT (E 0) (E 1) (E 2) (E 3) (E 8)).1 := congrArg (·.1) e
  have e1 : evs h E dblS 1 = (dblT (E 0) (E 1) (E 2) (E 3) (E 8)).2.1 := congrArg (·.2.1) e
  have e2 : evs h E dblS 2 = (dblT (E 0) (E 1) (E 2) (E 3) (E 8)).2.2.1 := congrArg (·.2.2.1) e
  have e3 : evs h E dblS 3 = (dblT (E 0) (E 1) (E 2) (E 3) (E 8)).2.2.2.1 := congrArg (·.2.2.2.1) e
  have e8 : evs h E dblS 8 = (dblT (E 0) (E 1) (E 2) (E 3) (E 8)).2.2.2.2 := congrArg (·.2.2.2.2) e
  rw [e0, e1, e2, e3, e8]
  exact t.dbl hC ha hh hQ

theorem maddS_ev {h : Fe C} (E : Nat → Fe C) :
    (evs h E (maddS 10 11) 0, evs h E (maddS 10 11) 1, evs h E (maddS 10 11) 2, evs h E (maddS 10 11) 3, evs h E (maddS 10 11) 8) = maddT h (E 0) (E 1) (E 2) (E 10) (E 11) := by
  simp only [evs, maddS, upd, evS, maddT, Nat.reduceEqDiff, ite_true, ite_false]

theorem zadduS_ev {h : Fe C} (E : Nat → Fe C) {i : Nat} (hi : i < 15) :
    ((evs h E (zadduS i) (34 + 2 * i), evs h E (zadduS i) (35 + 2 * i), evs h E (zadduS i) 2), (evs h E (zadduS i) 0, evs h E (zadduS i) 1)) = zadduF (E 0) (E 1) (E (32 + 2 * i)) (E (33 + 2 * i)) (E 2) ∧
      evs h E (zadduS i) (17 + i) = E 0 - E (32 + 2 * i) ∧ (∀ n, 12 ≤ n → n ≠ 17 + i → n ≠ 34 + 2 * i → n ≠ 35 + 2 * i → evs h E (zadduS i) n = E n) := by
  refine ⟨?_, ?_, fun n h1 h2 h3 h4 => ?_⟩
  · simp (disch := omega) only [evs, zadduS, upd_eq, upd_ne, evS, zadduF, Prod.mk.injEq]
    refine ⟨?_, ?_⟩ <;> grind
  · simp (disch := omega) only [evs, zadduS, upd_eq, upd_ne, evS]
  · simp (disch := omega) only [evs, zadduS, upd_ne]

theorem affS_ev {h : Fe C} (E : Nat → Fe C) {i : Nat} (hi : i < 16) : evs h E (affS i) (32 + 2 * i) = E (32 + 2 * i) * (E 12 * E 12) ∧
    evs h E (affS i) (33 + 2 * i) = E (33 + 2 * i) * (E 12 * (E 12 * E 12)) + E (33 + 2 * i) * (E 12 * (E 12 * E 12)) ∧ ∀ n, 10 ≤ n → n ≠ 32 + 2 * i → n ≠ 33 + 2 * i → evs h E (affS i) n = E n := by
  refine ⟨?_, ?_, fun n h1 h2 h3 => ?_⟩
  · simp (disch := omega) only [evs, affS, upd_eq, upd_ne, evS]
  · simp (disch := omega) only [evs, affS, upd_eq, upd_ne, evS]
  · simp (disch := omega) only [evs, affS, upd_ne]

theorem evs_app {q : Nat} [NeZero q] {h : Fin q} : ∀ (ss ts : List Step) {E : Nat → Fin q}, evs h E (ss ++ ts) = evs h (evs h E ss) ts
  | [], _, _ => rfl
  | _ :: ss, ts, _ => evs_app ss ts

/-! ## The table -/

/-- Entries 0 to `i`, the last one's `Z` being `f`. -/
def Chain (P : Point C) (E : Nat → Fe C) : Nat → Fe C → Prop
  | 0, f => InvJ C (E 32) (E 33) f (mul 1 P)
  | i + 1, f => InvJ C (E (34 + 2 * i)) (E (35 + 2 * i)) f (mul (2 * i + 3) P) ∧ ∃ z, f = z * E (17 + i) ∧ Chain P E i z

theorem Chain.congr {P : Point C} {E E' : Nat → Fe C} : ∀ {i : Nat} {f : Fe C}, (∀ n, 17 ≤ n → n < 17 + i ∨ 32 ≤ n ∧ n < 34 + 2 * i → E' n = E n) → Chain P E i f → Chain P E' i f
  | 0, _, h, c => by
    unfold Chain at c ⊢
    rw [h 32 (by decide) (by decide), h 33 (by decide) (by decide)]; exact c
  | i + 1, f, h, ⟨j, z, e, c⟩ => by
    refine ⟨?_, z, ?_, Chain.congr (fun n h1 h2 => h n h1 (by omega)) c⟩
    · rw [h _ (by omega) (by omega), h _ (by omega) (by omega)]; exact j
    · rw [h _ (by omega) (by omega)]; exact e

theorem Chain.last {P : Point C} {E : Nat → Fe C} : ∀ {i : Nat} {f : Fe C}, Chain P E i f → InvJ C (E (32 + 2 * i)) (E (33 + 2 * i)) f (mul (2 * i + 1) P)
  | 0, _, c => c
  | i + 1, _, ⟨j, _⟩ => by
    rw [show 32 + 2 * (i + 1) = 34 + 2 * i by omega, show 33 + 2 * (i + 1) = 35 + 2 * i by omega, show 2 * (i + 1) + 1 = 2 * i + 3 by omega]; exact j

/-- The doubled point in slots 0 to 2, and the entries to the `i`th. -/
structure CoZ (P : Point C) (E : Nat → Fe C) (i : Nat) : Prop where
  two : InvJ C (E 0) (E 1) (E 2) (mul 2 P)
  ch : Chain P E i (E 2)
  nz : E 2 ≠ 0

section
variable (H : Crv C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
include H hP hP0

theorem CoZ.next {h : Fe C} {E : Nat → Fe C} {i : Nat} (hi : i < 15) (c : CoZ P E i) : CoZ P (evs h E (zadduS i)) (i + 1) := by
  have hx := zadduO_x H.law H.ord hP hP0 H.n (m := i + 1) (by omega) (by omega) c.two (by rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega]; exact c.ch.last) c.nz
  obtain ⟨e, eh, en⟩ := zadduS_ev (h := h) E hi
  obtain ⟨js, jd⟩ := InvJ.zaddu H.law H.am3 (H.law.onCurve_mul hP 2) (H.law.onCurve_mul hP _) c.two c.ch.last c.nz hx
  rw [H.law.add_mul_mul hP, ← e] at js
  rw [← e] at jd
  have ez : evs h E (zadduS i) 2 = E 2 * (E 0 - E (32 + 2 * i)) := congrArg (fun x => x.1.2.2) e
  refine ⟨jd, ⟨js, E 2, by rw [eh]; exact ez, c.ch.congr fun n h1 h2 => en n (by omega) (by omega) (by omega) (by omega)⟩, by rw [ez]; exact H.law.mul_ne_zero c.nz hx⟩

theorem CoZ.iter {h : Fe C} {E : Nat → Fe C} (c : CoZ P E 0) : ∀ {i : Nat}, i ≤ 15 → CoZ P (evs h E ((List.range i).flatMap zadduS)) i
  | 0, _ => c
  | i + 1, hi => by
    rw [List.range_succ, List.flatMap_append, evs_app, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact (CoZ.iter c (Nat.le_of_succ_le hi)).next H hP hP0 (by omega)

/-- The steps before the table's doubling: in slot 32 the point's `X`, its `y` doubled, the tangent split from `X` and `Z` (`tanS`),
and the point negated to the double's `Z` in slots 32 and 33. -/
abbrev preS : List Step := ⟨.mul, 32, 14, 13⟩ :: ⟨.add, 1, 1, 1⟩ :: tanS 2 ++ dbluS

/-- The negated point and its double, with the double's `Z`, from the point in Jacobian coordinates in slots 0 to 2. -/
theorem CoZ.first {h : Fe C} (hh : 2 * h = 1) {E : Nat → Fe C} (hj : InvJ C (E 0) (E 1) (E 2) P) (hx : E 14 * E 13 = E 0) :
    CoZ (negPt P) (evs h (evs h (evs h E preS) dblS) [⟨.half, 1, 1, 0⟩]) 0 := by
  obtain hn := onCurve_negPt hP
  obtain hn0 : negPt P ≠ .infinity := fun e => hP0 (by rw [← negPt_negPt P, e]; rfl)
  generalize hF : evs h E preS = F
  obtain f0 : F 0 = E 0 := by rw [← hF]; simp only [evs, preS, tanS, dbluS, List.cons_append, List.nil_append, upd, evS, Nat.reduceEqDiff, ite_false]
  obtain f1 : F 1 = E 1 + E 1 := by rw [← hF]; simp only [evs, preS, tanS, dbluS, List.cons_append, List.nil_append, upd, evS, Nat.reduceEqDiff, ite_true, ite_false]
  obtain f2 : F 2 = E 2 := by rw [← hF]; simp only [evs, preS, tanS, dbluS, List.cons_append, List.nil_append, upd, evS, Nat.reduceEqDiff, ite_false]
  obtain f3 : F 3 = 0 := by rw [← hF]; simp only [evs, preS, tanS, dbluS, List.cons_append, List.nil_append, upd, evS, Nat.reduceEqDiff, ite_true, ite_false]; grind
  obtain f8 : F 8 = 3 * (F 0 * F 0) - 3 * (1 * F 2 * (1 * F 2) * (1 * F 2 * (1 * F 2))) := by
    rw [f0, f2, ← hF]; simp only [evs, preS, tanS, dbluS, List.cons_append, List.nil_append, upd, evS, Nat.reduceEqDiff, ite_true, ite_false]; grind
  obtain f32 : F 32 = E 0 * ((E 1 + E 1) * (E 1 + E 1)) := by
    rw [← hx, ← hF]; simp only [evs, preS, tanS, dbluS, List.cons_append, List.nil_append, upd, evS, Nat.reduceEqDiff, ite_true, ite_false]
  obtain f33 : F 33 = h * -((E 1 + E 1) * (E 1 + E 1) * ((E 1 + E 1) * (E 1 + E 1))) := by
    rw [← hF]; simp only [evs, preS, tanS, dbluS, List.cons_append, List.nil_append, upd, evS, Nat.reduceEqDiff, ite_true, ite_false]
  obtain t : TanJ C h 1 (F 0) (F 1) (F 2) (F 3) (F 8) P := by
    refine ⟨?_, by rw [f3, f8]; grind⟩
    rw [f0, f1, f2, show h * (E 1 + E 1) = E 1 by grind, show (1 : Fe C) * E 2 = E 2 by grind]; exact hj
  obtain ⟨jd, -⟩ := dblS_tan H.law H.am3 hh hP t
  rw [H.law.neg_add hP hP, show negPt P = mul 1 (negPt P) from (mul_one_pt _).symm, H.law.add_mul_mul hn] at jd
  obtain ⟨e, en⟩ := dblS_ev (h := h) F
  obtain e2 : evs h F dblS 2 = F 2 * F 1 := congrArg (·.2.2.1) e
  have u (n : Nat) (hn : n ≠ 1) : evs h (evs h F dblS) [⟨.half, 1, 1, 0⟩] n = evs h F dblS n := upd_ne _ _ hn
  obtain u1 : evs h (evs h F dblS) [⟨.half, 1, 1, 0⟩] 1 = h * evs h F dblS 1 := by simp only [evs, evS, upd, ite_true]
  obtain hz' : evs h F dblS 2 ≠ 0 := fun h0 =>
    Window5.mul_ne_infinity H.ord hn hn0 (m := 2) (by decide) (Nat.lt_of_lt_of_le (by decide) H.n) ((jd.z_zero_iff H.law).mp (by rw [h0]; grind))
  obtain j2 : InvJ C (evs h F dblS 0) (h * evs h F dblS 1) (evs h F dblS 2) (mul 2 (negPt P)) := by
    rw [show evs h F dblS 2 = 1 * evs h F dblS 2 by grind]; exact jd
  refine ⟨by rw [u 0 (by decide), u1, u 2 (by decide)]; exact j2, ?_, by rw [u 2 (by decide)]; exact hz'⟩
  show InvJ C _ _ _ _
  rw [u 2 (by decide), u 32 (by decide), u 33 (by decide), en 32 (by decide), en 33 (by decide), mul_one_pt, f32, f33]
  obtain hN : E 1 + E 1 ≠ 0 := fun h0 => hz' (by rw [e2, f1, h0]; grind)
  refine hj.negY.rescale H.law (l := E 1 + E 1) (m := 1) hN H.law.one_ne_zero ?_ ?_ ?_
  · grind
  · grind
  · rw [e2, f1, f2]; grind

end

/-! ### In affine coordinates -/

/-- The entries after the `k`th up to the `w`th over the common `Z` `F`, their `y` doubled, and what takes the `k`th to `F`. -/
structure Aff (w : Nat) (P : Point C) (h F : Fe C) (E : Nat → Fe C) (k : Nat) : Prop where
  f : ∃ f, E 12 * f = F ∧ Chain P E k f
  e : ∀ i, k < i → i ≤ w → InvJ C (E (32 + 2 * i)) (h * E (33 + 2 * i)) F (mul (2 * i + 1) P)

theorem aff_e (hC : Law C) {h : Fe C} (hh : 2 * h = 1) {P : Point C} {E : Nat → Fe C} {k : Nat} (hk : k < 16) {f F : Fe C} (hF : F ≠ 0) (hf : E 12 * f = F)
    (c : Chain P E k f) : InvJ C (evs h E (affS k) (32 + 2 * k)) (h * evs h E (affS k) (33 + 2 * k)) F (mul (2 * k + 1) P) := by
  obtain ⟨e1, e2, -⟩ := affS_ev (h := h) E hk
  rw [e1, e2]
  have hg : E 12 ≠ 0 := fun h0 => hF (by rw [← hf, h0]; grind)
  refine c.last.rescale hC (l := E 12) (m := 1) hg hC.one_ne_zero (by grind) (by grind) (by rw [← hf]; grind)

theorem Aff.next (hC : Law C) {w : Nat} {h F : Fe C} (hh : 2 * h = 1) (hF : F ≠ 0) {P : Point C} {E : Nat → Fe C} {k : Nat} (hk : k < 15) (a : Aff w P h F E (k + 1)) :
    Aff w P h F (evs h E (affS (k + 1) ++ ([⟨.mul, 12, 12, 17 + k⟩] : List Step))) k := by
  obtain ⟨f, hf, c⟩ := a.f
  have ht := aff_e hC hh (by omega) hF hf c
  obtain ⟨-, -, en⟩ := affS_ev (h := h) E (i := k + 1) (by omega)
  obtain ⟨-, z, ez, c⟩ := c
  rw [evs_app]
  have u : ∀ n, n ≠ 12 → evs h (evs h E (affS (k + 1))) [⟨.mul, 12, 12, 17 + k⟩] n = evs h E (affS (k + 1)) n := fun n hn => upd_ne _ _ hn
  refine ⟨⟨z, ?_, c.congr fun n h1 h2 => (u n (by omega)).trans (en n (by omega) (by omega) (by omega))⟩, fun i h1 h2 => ?_⟩
  · rw [show evs h (evs h E (affS (k + 1))) [⟨.mul, 12, 12, 17 + k⟩] 12 = evs h E (affS (k + 1)) 12 * evs h E (affS (k + 1)) (17 + k) by simp only [evs, evS, upd, ite_true],
      en 12 (by decide) (by omega) (by omega), en (17 + k) (by omega) (by omega) (by omega), ← hf, ez]; grind
  · rw [u _ (by omega), u _ (by omega)]
    by_cases e : i = k + 1
    · rw [e]; exact ht
    · rw [en _ (by omega) (by omega) (by omega), en _ (by omega) (by omega) (by omega)]
      exact a.e i (by omega) h2

theorem Aff.iter (hC : Law C) {w : Nat} (hw : w ≤ 15) {h F : Fe C} (hh : 2 * h = 1) (hF : F ≠ 0) {P : Point C} {E : Nat → Fe C} (a : Aff w P h F E w) : ∀ {i : Nat}, i ≤ w →
    Aff w P h F (evs h E ((List.range i).flatMap fun i => affS (w - i) ++ ([⟨.mul, 12, 12, 16 + w - i⟩] : List Step))) (w - i)
  | 0, _ => a
  | i + 1, hi => by
    rw [List.range_succ, List.flatMap_append, evs_app, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have := Aff.iter hC hw hh hF a (i := i) (by omega)
    obtain ⟨k, hk⟩ : ∃ k, k + i + 1 = w := ⟨w - i - 1, by omega⟩
    rw [show w - i = k + 1 by omega] at this ⊢
    rw [show 16 + w - i = 17 + k by omega, show w - (i + 1) = k by omega]
    exact this.next hC hh hF (by omega)

/-! ## Functions of steps -/

/-- The words below `n`. -/
abbrev blw (n : Nat) : Nat → Prop := fun i => i < n

theorem wrSs_blw {ss : List Step} {n : Nat} (h : ss.all (fun s => s.o + (if s.o = 8 then 2 else 1) ≤ n) = true) : ∀ i, wrSs ss i → blw (6 * n) i := fun i ⟨s, hs, h1, h2⟩ => by
  have := of_decide_eq_true (List.all_eq_true.mp h s hs)
  show i < 6 * n
  split at this <;> rename_i c
  · rw [ite_eq_left c] at h2; omega
  · rw [ite_eq_right c] at h2; omega

/-- Half of one. -/
def hf (C : Curve) : Fe C := Fin.ofNat C.p (2 ^ 383 - 2 ^ 127 - 2 ^ 95 + 2 ^ 31)

theorem half_ok (H : Crv C) : 2 * hf C = 1 := by
  rw [show (2 : Fe C) = Fin.ofNat C.p 2 from rfl, hf, ← fm]
  refine Fin.ext ?_
  show _ % C.p = 1 % C.p
  rw [H.p]
  decide +kernel

theorem sl_congr {m m' : M} {n : Nat} (h : m'.w = m.w) : sl m' n = sl m n := by unfold sl; rw [h]

section
variable (H : Crv C)
include H

theorem steps_fe {B : Nat} (hB : 6 * B ≤ b.n) (ss : List Step) {V : List Nat} {m : M} (h0 : m.g .x0 = b.base) (hV : Bd V m) (hs : (V.all okV && okSs B V ss) = true) :
    T b (steps ss) m fun m' => Bd (outV V ss) m' ∧ (∀ n ∈ outV V ss, ev C.p m' n = evs (hf C) (ev C.p m) ss n) ∧ Kv stepR [OV] (wrSs ss) m m' :=
  steps_ev H.p (half_ok H) hB ss h0 hV hs

end

theorem rv_lt (g : Reg → BitVec 64) : ∀ rs : List Reg, rv g rs < 2 ^ (64 * rs.length)
  | [] => Nat.one_pos
  | r :: rs => by
    have h := rv_lt g rs
    have := (g r).isLt
    rw [rv, List.length_cons, Nat.mul_succ, Nat.add_comm (64 * rs.length), Nat.pow_add]
    omega

theorem rv6 (g : Reg → BitVec 64) (rs : List Reg) (h : rs.length = 6 := by decide) : rv g rs < 2 ^ 384 := by
  have := rv_lt g rs
  rwa [h] at this

theorem wv6 (w : Nat → BitVec 64) (u : Nat) : wv w u 6 < 2 ^ 384 := by
  simp only [wv]
  have := (w u).isLt
  have := (w (u + 1)).isLt
  have := (w (u + 1 + 1)).isLt
  have := (w (u + 1 + 1 + 1)).isLt
  have := (w (u + 1 + 1 + 1 + 1)).isLt
  have := (w (u + 1 + 1 + 1 + 1 + 1)).isLt
  omega

theorem at_ok {s : State} (r : Reg) {n : Nat} (hn : n < 85) : WP isa (.block [at_ r n]) s fun t => t.gpr r = s.gpr .x0 + BitVec.ofNat 64 (48 * n) ∧ Keeps [r] s t := by
  apply WP.of_runBlock
  simp only [at_, runBlock_cons, runStep_some, runBlock_nil, exec, show 48 * n < 4096 by omega, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r' hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr), rfl, rfl, rfl, rfl⟩⟩
  rw [RegUpd.gpr_write_self]; simp only [BitVec.setWidth_eq, read_x]

/-- The first 48 slots are in every area. -/
theorem sl48 {n : Nat} (h : n < 48) : 6 * n + 6 ≤ b.n ∧ n < 85 := by
  have := b.le
  omega

/-- A slot in registers. -/
theorem lods_ok {s : State} (hs : Ar b s) (h0 : s.gpr .x0 = b) (rs : List Reg) {n : Nat} (hn : 6 * n + 6 ≤ b.n ∧ n < 85) (hr : rs.length = 6 ∧ rs.Nodup ∧ PA ∉ rs := by decide) :
    WP isa (.block (lod rs n)) s fun t => regsVal t rs = wv (look b s).w (6 * n) 6 ∧ Keeps (PA :: rs) s t := by
  obtain ⟨hl, hd, hp⟩ := hr
  rw [lod, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (at_ok PA hn.2) fun s1 ⟨e1, k1⟩ => ?_
  have e : b.base + BitVec.ofNat 64 (48 * n) = b.base + BitVec.ofNat 64 (8 * (6 * n)) := by rw [show 48 * n = 8 * (6 * n) by omega]
  have pt := ptr_at (n := 48) (hs.of ⟨k1.rd, k1.wr, k1.sp, k1.mem ▸ VG.Proof.Weierstrass.Unch.refl _ _ _⟩) (r := PA) (u := 6 * n) (by rw [e1, h0, e]) (by omega)
  refine WP.mono (ld2_ok rs (by omega) pt (by omega) rfl (by omega) hd hp) fun t ⟨e2, k2⟩ => ⟨?_, (k1.mono (by simp)).trans (k2.mono fun _ h => List.mem_cons_of_mem _ h)⟩
  rw [e2, hl, k1.mem, words_wv rfl 6 0 rfl (by omega)]
  rfl

/-- Registers to a slot. -/
theorem sto_ok {m : M} (h0 : m.g .x0 = b.base) (rs : List Reg) {n : Nat} (hn : 6 * n + 6 ≤ b.n ∧ n < 85) (hr : rs.length = 6 ∧ PA ∉ rs := by decide) :
    T b (.block (sto rs n)) m fun m' => wv m'.w (6 * n) 6 = rv m.g rs ∧ Kp [PA] (fun i => 6 * n ≤ i ∧ i < 6 * n + 6) m m' := by
  obtain ⟨hl, hp⟩ := hr
  refine T.cons (by simp only [at_, ex, show 48 * n < 4096 by omega, ite_true]; rfl) ?_
  have hg : (m.set PA (m.g .x0 + BitVec.ofNat 64 (48 * n))).g PA = b.base + BitVec.ofNat 64 (8 * (6 * n)) := by
    simp only [M.set, ite_true]; rw [h0, show 48 * n = 8 * (6 * n) by omega]
  refine T.mono (st2_ok rs (k := 0) (by omega) hg rfl (by omega) (by omega)) fun m' ⟨e, k⟩ => ⟨?_, ⟨fun r hr => ?_, k.v, fun i hi => ?_⟩⟩
  · rw [hl] at e; exact e.trans (rv_congr fun r hr => ite_eq_right fun (c : r = PA) => hp (c ▸ hr))
  · rw [k.g r (by simp)]; exact ite_eq_right (by simpa using hr)
  · rw [k.w i (by rw [hl]; exact hi)]; rfl

/-! ## The digits -/

theorem look_keeps {W : List Reg} {s t : State} (h : Keeps W s t) : (look b t).w = (look b s).w := by
  unfold look; rw [h.mem]

theorem ar_keeps {W : List Reg} {s t : State} (h : Keeps W s t) (hs : Ar b s) : Ar b t := hs.of ⟨h.rd, h.wr, h.sp, h.mem ▸ VG.Proof.Weierstrass.Unch.refl _ _ _⟩

theorem one20_ok (s : State) : WP isa (.block [.movz .x .x20 1 0]) s fun t => (t.gpr .x20).toNat = 1 ∧ Keeps [.x20] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits from by decide, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr), rfl, rfl, rfl, rfl⟩⟩
  rw [RegUpd.gpr_write_self]; decide

theorem lt1_ok (s : State) (c : Reg) (hc : c ≠ .x20) : WP isa (.block [.movz .x .x20 1 0, .subs .x c c .x20]) s fun t => t.c = decide (1 ≤ (s.gpr c).toNat) ∧ Keeps [.x20, c] s t := by
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (one20_ok s) fun s1 ⟨e1, k1⟩ => WP.mono (subs_ok true [c] [c] [.x20] (.inr (by simp)) rfl rfl (by simp [P384Field.ChainOk])) fun t ⟨e2, k2⟩ => ⟨?_, (k1.mono (by simp)).trans (k2.mono (by simp))⟩
  rw [regsVal_single, regsVal_single, regsVal_single, e1, k1.gpr c (by simpa using hc)] at e2
  have h1 := (s.gpr c).isLt
  have h2 := (t.gpr c).isLt
  have e2 : (t.gpr c).toNat + 1 = (s.gpr c).toNat + 2 ^ 64 * (!t.c).toNat := e2
  cases ht : t.c
  · rw [ht] at e2
    exact (decide_eq_false (by simp only [Bool.not_false, Bool.toNat_true] at e2; omega)).symm
  · rw [ht] at e2
    exact (decide_eq_true (by simp only [Bool.not_true, Bool.toNat_false] at e2; omega)).symm

theorem par_ok (s : State) : WP isa (.block [.movz .x .x3 1 0, .logic .and .x .x3 .x17 .x3]) s fun t => (t.gpr .x3).toNat = (s.gpr .x17).toNat % 2 ∧ Keeps [.x3] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits from by decide, ite_true, Option.some.injEq, exists_eq_left', read_x]
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.gpr_write, reduceCtorEq, ite_true, ite_false, BitVec.setWidth_eq, BitVec.toNat_and, Nat.mul_zero, BitVec.shiftLeft_zero]
    exact Nat.and_one_is_mod _
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_write, hr, ite_false]

theorem pick_ok {s : State} (c : Reg) (ts hs : List Reg) (h : c ∉ Reg.x20 :: (ts ++ hs) ∧ Reg.x20 ∉ ts ++ hs ∧ hs.length = ts.length ∧ ChainOk ts hs ts := by decide) :
    WP isa (.block (pick c ts hs)) s fun t => regsVal t ts = (if 1 ≤ (s.gpr c).toNat then regsVal s hs else regsVal s ts) ∧ Keeps (.x20 :: c :: ts) s t := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [pick, WP.block_append_iff]
  have q : ∀ r ∈ ts ++ hs, r ∉ [.x20, c] := fun r hr hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h2 hr
    · exact h1 (List.mem_cons_of_mem _ hr)
  refine WP.mono (lt1_ok s c fun e => h1 (e ▸ List.mem_cons_self)) fun s1 ⟨e1, k1⟩ => WP.mono (sel_ok ts hs h3 h4) fun t ⟨e2, k2⟩ => ⟨?_, (k1.mono (by simp)).trans (k2.mono fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))⟩
  rw [e2, e1, regsVal_keep k1 fun r hr => q r (List.mem_append_right _ hr), regsVal_keep k1 fun r hr => q r (List.mem_append_left _ hr)]
  simp only [decide_eq_true_eq]

theorem tl_par (s : State) : regsVal s tl % 2 = (s.gpr .x17).toNat % 2 := by
  rw [tl, regsVal]
  omega

/-- The scalar's bits that are left, the high six words in slot 12 and the low one at `LO`. -/
abbrev sv (m : M) : Nat := wv m.w 72 6 * 2 ^ 64 + (m.w 96).toNat

/-- The words that the digits are in. -/
abbrev dW : Nat → Prop := fun i => 72 ≤ i ∧ i < 78 ∨ i = 96

theorem dig_arith {k n b h c t w : Nat} (hk : k ≤ n) (hn : n < 2 ^ 384) (h1 : h + k = n + 2 ^ 384 * b) (hh : h < 2 ^ 384)
    (h2 : t + 2 ^ 384 * c = (if 1 ≤ k % 2 then h else k) + n) (h3 : w = 2 ^ 62 * (t + 2 ^ 384 * c)) : w = 2 ^ 62 * (n + if k % 2 = 1 then n - k else k) := by
  have hb : b = 0 := by omega
  subst hb
  split at h2 <;> split <;> omega

theorem LO_ix {m : M} (h0 : m.g .x0 = b.base) : m.ix b .x0 LO = some 96 := ix_atN (b := b) (n := .x0) (u := 0) (o := 768) (h0.trans (BitVec.add_zero _).symm) 96 rfl (Nat.lt_of_lt_of_le (by decide) b.le)

theorem digits_ok (hb : 6 * 66 ≤ b.n) {m : M} (h0 : m.g .x0 = b.base) : T b (.block digits) m fun m' =>
    (wv m.w 384 6 ≤ wv m.w 390 6 → sv m' = 2 ^ 62 * (wv m.w 390 6 + if wv m.w 384 6 % 2 = 1 then wv m.w 390 6 - wv m.w 384 6 else wv m.w 384 6)) ∧
      Kp (PA :: oR) dW m m' := by
  rw [digits]
  refine T.app (T.app (T.mono (T.keep (W := PA :: oR) (P := fun g => wv m.w 384 6 ≤ wv m.w 390 6 → rv g ds = 2 ^ 62 * (wv m.w 390 6 + if wv m.w 384 6 % 2 = 1 then wv m.w 390 6 - wv m.w 384 6 else wv m.w 384 6))
    (by decide +kernel) fun s hs hm => ?_) fun m1 ⟨e1, k1⟩ => T.mono (sto_ok ((k1.g _ (by decide)).trans h0) _ (sl48 (by decide))) fun m2 ⟨e2, k2⟩ => ?_))
  · subst hm
    have x0 : s.gpr .x0 = b := h0
    generalize hw : (look b s).w = w
    simp only [List.append_assoc]
    rw [WP.block_append_iff]
    refine WP.mono (z7_ok s) fun s1 ⟨z1, k1⟩ => ?_
    have K1 : Keeps (PA :: oR) s s1 := k1.mono (by decide)
    rw [WP.block_append_iff]
    refine WP.mono (lods_ok (ar_keeps K1 hs) ((K1.gpr _ (by decide)).trans x0) tl (n := 64) ⟨Nat.le_trans (by decide) hb, by decide⟩) fun s2 ⟨e2, k2⟩ => ?_
    have K2 := K1.trans (k2.mono (rs' := PA :: oR) (by decide))
    rw [WP.block_append_iff]
    refine WP.mono (lods_ok (ar_keeps K2 hs) ((K2.gpr _ (by decide)).trans x0) d6 (n := 65) ⟨hb, by decide⟩) fun s3 ⟨e3, k3⟩ => ?_
    have K3 := K2.trans (k3.mono (rs' := PA :: oR) (by decide))
    rw [look_keeps K1, hw] at e2
    rw [look_keeps K2, hw] at e3
    have z3 : s3.gpr .x7 = 0 := by rw [k3.gpr _ (by decide), k2.gpr _ (by decide), z1]
    have t3 : regsVal s3 tl = wv w 384 6 := (regsVal_keep k3 (by decide)).trans e2
    rw [WP.block_append_iff]
    refine WP.mono (sbn 384 th d6 tl) fun s4 ⟨e4, k4⟩ => ?_
    have K4 := K3.trans (k4.mono (rs' := PA :: oR) (by decide))
    rw [WP.block_append_iff]
    refine WP.mono (par_ok s4) fun s5 ⟨e5, k5⟩ => ?_
    have K5 := K4.trans (k5.mono (rs' := PA :: oR) (by decide))
    rw [WP.block_append_iff]
    refine WP.mono (pick_ok .x3 tl th) fun s6 ⟨e6, k6⟩ => ?_
    have K6 := K5.trans (k6.mono (rs' := PA :: oR) (by decide))
    rw [WP.block_append_iff]
    refine WP.mono (adn 384 tl tl d6) fun s7 ⟨e7, k7⟩ => ?_
    have K7 := K6.trans (k7.mono (rs' := PA :: oR) (by decide))
    have z7 : s7.gpr .x7 = 0 := by rw [k7.gpr _ (by decide), k6.gpr _ (by decide), k5.gpr _ (by decide), k4.gpr _ (by decide), z3]
    rw [WP.block_append_iff]
    refine WP.mono (adcz_ok z7 (u := .x7) (d := .x6) (by rw [z7]; decide)) fun s8 ⟨e8, k8⟩ => ?_
    have K8 := K7.trans (k8.mono (rs' := PA :: oR) (by decide))
    have c8 := Bool.toNat_le s7.c
    rw [z7, show (0 : BitVec 64).toNat = 0 from rfl, Nat.zero_add] at e8
    have v8 : regsVal s8 (tl ++ [.x6]) = regsVal s7 tl + 2 ^ 384 * s7.c.toNat := by
      rw [← e8, regsVal_append, regsVal_keep k8 (by decide), regsVal_single]; rfl
    refine WP.mono (shl_ok (k := 62) (d := .x1) (ds := [.x2, .x8, .x9, .x10, .x16, .x24]) (r := .x17) (ss := [.x22, .x23, .x11, .x12, .x13, .x6]) (s := s8) (by decide) (by decide) (by decide) (.inl rfl) ?_) fun s9 ⟨e9, k9⟩ => ?_
    · rw [show ([.x17, .x22, .x23, .x11, .x12, .x13, .x6] : List Reg) = tl ++ [.x6] from rfl, v8]
      have := rlt 384 s7 tl
      show _ < 2 ^ 448
      omega_using [this, c8]
    rw [show ([.x17, .x22, .x23, .x11, .x12, .x13, .x6] : List Reg) = tl ++ [.x6] from rfl, v8] at e9
    refine ⟨fun hk => ?_, K8.trans (k9.mono (by decide))⟩
    rw [← regsVal_rv]
    refine dig_arith hk (lt_of_eq_of_lt e3.symm (rlt 384 s3 d6)) (b := (!s4.c).toNat) ?_ (rlt 384 s4 th) ?_ e9
    · rw [← e3, ← t3]; exact e4
    · have p5 : (s5.gpr .x3).toNat = wv w 384 6 % 2 := by
        rw [e5, k4.gpr _ (by decide), ← t3, tl_par]
      rw [e7, e6, p5, regsVal_keep k5 (rs := th) (by decide), regsVal_keep k5 (rs := tl) (by decide), regsVal_keep k4 (rs := tl) (by decide), t3,
        regsVal_keep k6 (rs := d6) (by decide), regsVal_keep k5 (rs := d6) (by decide), regsVal_keep k4 (rs := d6) (by decide), e3]
  · have x2 : m2.g .x0 = b := (k2.g _ (by decide)).trans ((k1.g _ (by decide)).trans h0)
    refine T.cons (m' := m2.put 96 (m2.g .x1)) (by simp only [ex, LO_ix x2, Option.map_some]) (T.nil ⟨fun hk => ?_, ?_⟩)
    · have w96 : (m2.put 96 (m2.g .x1)).w 96 = m1.g .x1 := (show (if (96 : Nat) = 96 then m2.g .x1 else m2.w 96) = m2.g .x1 from ite_eq_left rfl).trans (k2.g _ (by decide))
      have w72 : wv (m2.put 96 (m2.g .x1)).w 72 6 = wv m2.w 72 6 := wv_congr fun i h1 h2 => ite_eq_right (by omega)
      have e2 : wv m2.w 72 6 = rv m1.g [.x2, .x8, .x9, .x10, .x16, .x24] := e2
      have e1 := e1 hk
      rw [sv, w72, w96, e2, ← e1]
      simp only [rv]
      omega
    · have k3 : Kp [] (fun i => i = 96) m2 (m2.put 96 (m2.g .x1)) := ⟨fun _ _ => rfl, rfl, fun i hi => ite_eq_right hi⟩
      exact (((k1.mono (by decide) fun _ h => h.elim).trans k2 (by decide) fun _ h => .inl h).trans k3 (by simp) fun _ h => .inr h)

abbrev dup2 := VG.Proof.Fe58.AArch64.dup2
/-- The registers that a digit and its entry change. -/
abbrev dgR : List Reg := [PA, .x20, .x1, .x2, .x3, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21, .x22, .x23, .x24]
abbrev dgR5 : List Reg := .x6 :: dgR

theorem sgn_bv : ∀ e < 32, (BitVec.ofNat 64 e >>> 4 - 1#64) >>> 63 = if 16 ≤ e then 0 else 1#64 := by decide
theorem ixd_bv : ∀ e < 32, (BitVec.ofNat 64 e ^^^ (BitVec.ofNat 64 e >>> 4 - 1#64)) &&& 15#64 = BitVec.ofNat 64 (OddWin.ix e) := by decide

theorem sv_lt (m : M) : sv m < 2 ^ 448 := by
  have := wv6 m.w 72
  have := (m.w 96).isLt
  simp only [sv]
  omega

theorem digit_ok {m : M} (h0 : m.g .x0 = b.base) :
    T b (.block digit) m fun m' => m'.g .x3 = (if 16 ≤ sv m / 2 ^ 443 then 0 else 1#64) ∧ m'.v .v24 = dup2 (BitVec.ofNat 64 (OddWin.ix (sv m / 2 ^ 443))) ∧
      sv m' + sv m / 2 ^ 443 * 2 ^ 448 = sv m * 32 ∧ Kv dgR5 [.v24] dW m m' := by
  unfold digit
  refine T.app (T.cons (m' := m.set .x6 (m.w 96)) (by simp only [ex, LO_ix h0, Option.map_some]) ?_)
  refine T.mono (T.keep (W := dgR5) (P := fun g => rv g (.x14 :: ds) = 32 * sv m) (by decide +kernel) fun s hs hm => ?_) fun m1 ⟨e1, k1⟩ => ?_
  · have q := congrArg M.g hm
    have x0 : s.gpr .x0 = b := (congrFun q .x0).trans ((show (if Reg.x0 = Reg.x6 then m.w 96 else m.g .x0) = m.g .x0 from ite_eq_right (by decide)).trans h0)
    have x6 : s.gpr .x6 = m.w 96 := (congrFun q .x6).trans (show (if Reg.x6 = Reg.x6 then m.w 96 else m.g .x6) = m.w 96 from ite_eq_left rfl)
    have qw : (look b s).w = m.w := by rw [hm]; rfl
    rw [WP.block_append_iff]
    refine WP.mono (lods_ok hs x0 tl (n := 12) (sl48 (by decide))) fun s1 ⟨e1, k1⟩ => WP.mono (shl_ok (k := 5) (by decide) (by decide) (by decide) (.inr rfl) ?_) fun s2 ⟨e2, k2⟩ => ⟨?_, (k1.mono (by decide)).trans (k2.mono (by decide))⟩
    · have := rlt 384 s1 tl
      have := (s1.gpr .x6).isLt
      show 2 ^ 5 * ((s1.gpr .x6).toNat + 2 ^ 64 * regsVal s1 tl) < 2 ^ 512
      omega
    · rw [← regsVal_rv, e2]
      have a1 : regsVal s1 tl = wv m.w 72 6 := e1.trans (by rw [qw])
      show 2 ^ 5 * ((s1.gpr .x6).toNat + 2 ^ 64 * regsVal s1 tl) = 32 * (wv m.w 72 6 * 2 ^ 64 + (m.w 96).toNat)
      rw [a1, k1.gpr .x6 (by decide), x6]
      omega
  have x1 : m1.g .x0 = b := (k1.g _ (by decide)).trans h0
  have hl : rv m1.g (.x14 :: d6) < 2 ^ 448 := by
    have := rv_lt m1.g (.x14 :: d6)
    rwa [show (Reg.x14 :: d6).length = 7 from rfl] at this
  have e1' : rv m1.g (.x14 :: d6) + 2 ^ 448 * (m1.g .x24).toNat = 32 * sv m := by
    rw [← e1]
    simp only [rv]
    omega
  have hs := sv_lt m
  refine T.cons (m' := m1.put 96 (m1.g .x14)) (by simp only [ex, LO_ix x1, Option.map_some]) (T.app (T.mono (sto_ok (m := m1.put 96 (m1.g .x14)) x1 d6 (n := 12) (sl48 (by decide))) fun m2 ⟨e2, k2⟩ => ?_))
  have hx : (m1.g .x24).toNat = sv m / 2 ^ 443 := by have := (m1.g .x24).isLt; omega
  have he : m2.g .x24 = BitVec.ofNat 64 (sv m / 2 ^ 443) := by
    rw [k2.g _ (by decide)]
    refine BitVec.eq_of_toNat_eq ?_
    show (m1.g .x24).toNat = _
    rw [BitVec.toNat_ofNat, hx]
    omega
  have hw : sv m / 2 ^ 443 < 32 := by omega
  have k1' : Kp dgR5 nW m m1 := ((VG.Proof.Fe58.AArch64.kp_set m .x6 (m.w 96)).mono (by decide) fun _ h => h).trans k1 (fun _ h => h) fun _ h => h.elim
  refine T.run rfl ⟨?_, ?_, ?_, ?_⟩
  · show (m2.g .x24 >>> 4 - 1#64) >>> 63 = _
    rw [he]; exact sgn_bv _ hw
  · show ofVDwords ((m2.g .x24 ^^^ (m2.g .x24 >>> 4 - 1#64)) &&& 15#64) ((m2.g .x24 ^^^ (m2.g .x24 >>> 4 - 1#64)) &&& 15#64) = _
    rw [he, ixd_bv _ hw]
  · show wv m2.w 72 6 * 2 ^ 64 + (m2.w 96).toNat + _ = _
    have e2 : wv m2.w 72 6 = rv m1.g d6 := e2
    have w96 : m2.w 96 = m1.g .x14 := (k2.w 96 (by omega)).trans (show (if (96 : Nat) = 96 then m1.g .x14 else m1.w 96) = m1.g .x14 from ite_eq_left rfl)
    rw [e2, w96]
    have : rv m1.g (.x14 :: d6) = (m1.g .x14).toNat + 2 ^ 64 * rv m1.g d6 := rfl
    omega
  · have kp : Kp [] (fun i => i = 96) m1 (m1.put 96 (m1.g .x14)) := ⟨fun _ _ => rfl, rfl, fun i hi => ite_eq_right hi⟩
    refine (((k1'.mono (rs' := dgR5) (W' := dW) (fun _ h => h) fun _ h => h.elim).trans kp (by simp) (fun _ h => .inr h)).trans k2 (by decide) (fun _ h => .inl h)).kv [.v24] |>.trans
      (rs' := [.x1, .x2, .x3]) (vs' := [.v24]) (W' := nW) ⟨fun r hr => ?_, fun r hr => ?_, fun _ _ => rfl⟩ (by decide) (fun _ h => h) fun _ h => absurd h id
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [M.setV, M.set, hr.1, hr.2.1, hr.2.2, ite_false]
    · exact ite_eq_right fun e => hr (List.mem_singleton.mpr e)

/-! ## The entry -/

open VG.Proof.Fe58.AArch64 (ln_set run T.each T.eachI cmeq_dup2 bit_mask M.vs M.vn kv_setV kp_set)

abbrev selV : List VReg := [.v16, .v17, .v18, .v19, .v20] ++ (List.range 6).map Q

theorem Q_ne : ∀ i < 6, ∀ j < 6, i ≠ j → Q i ≠ Q j := by decide
theorem Q_mem {i : Nat} (hi : i < 6) : Q i ∈ selV := List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hi))
theorem Q_nq : ∀ i < 6, Q i ∉ [.v16, .v17, .v18, .v19, .v20, .v24, .v30] := by decide

/-- Pair `i` of words of the two slots from slot `n`. -/
def pr (m : M) (n i : Nat) : BitVec 128 := ofVDwords (m.w (6 * n + 2 * i)) (m.w (6 * n + 2 * i + 1))

theorem pr_congr {m m' : M} (h : ∀ i, m'.w i = m.w i) (n i : Nat) : pr m' n i = pr m n i := by unfold pr; rw [h, h]

/-- What a selection has after `j` entries, with `x16` at the entry `j₀` and `x17` as it was. -/
structure SInv (b : Area) (x : Nat) (m₀ : M) (j₀ k j : Nat) (m : M) : Prop where
  t0 : m.g Reg.x16 = b.base + BitVec.ofNat 64 (8 * (6 * (32 + 2 * j₀)))
  n : m.g Reg.x17 = BitVec.ofNat 64 k
  a : m.v .v24 = dup2 (BitVec.ofNat 64 x)
  c : m.v .v19 = dup2 (BitVec.ofNat 64 j)
  o : m.v .v20 = dup2 1
  q : ∀ i < 6, m.v (Q i) = if x < j then pr m₀ (32 + 2 * x) i else 0
  fr : Kv [Reg.x16, Reg.x17] selV nW m₀ m

/-- Two pairs of words of the entry `j`, taken if it is the entry `x`. -/
theorem sel2_ok (hb : 384 ≤ b.n) {x j j₀ e i : Nat} {m : M} (hj : j < 16) (hj0 : j = j₀ + e) (he : e < 2) (hi : i < 3)
    (t0 : m.g Reg.x16 = b.base + BitVec.ofNat 64 (8 * (6 * (32 + 2 * j₀)))) (h18 : m.v .v18 = if j = x then BitVec.allOnes 128 else 0) :
    T b (.block [.ldpq .v16 .v17 .x16 (96 * e + 32 * i), .vop (.bsel .bit (Q (2 * i)) .v16 .v18), .vop (.bsel .bit (Q (2 * i + 1)) .v17 .v18)]) m fun m' =>
      m'.g = m.g ∧ m'.w = m.w ∧ (∀ r, r ≠ .v16 → r ≠ .v17 → r ≠ Q (2 * i) → r ≠ Q (2 * i + 1) → m'.v r = m.v r) ∧
      m'.v (Q (2 * i)) = (if j = x then pr m (32 + 2 * j) (2 * i) else m.v (Q (2 * i))) ∧
      m'.v (Q (2 * i + 1)) = (if j = x then pr m (32 + 2 * j) (2 * i + 1) else m.v (Q (2 * i + 1))) := by
  have h1 := Q_nq (2 * i) (by omega)
  have h2 := Q_nq (2 * i + 1) (by omega)
  have h3 := Q_ne (2 * i) (by omega) (2 * i + 1) (by omega) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 h2
  refine T.ldpq ⟨by decide, by omega, by omega⟩ (T.cons (m' := m.setV .v16 (pr m (32 + 2 * j) (2 * i))) ?_
    (T.cons (m' := (m.setV .v16 (pr m (32 + 2 * j) (2 * i))).setV .v17 (pr m (32 + 2 * j) (2 * i + 1))) ?_ ?_))
  · simp only [ex, show (96 * e + 32 * i) % 16 = 0 by omega, ite_true, ix_atN (o := 96 * e + 32 * i) t0 (12 * e + 4 * i) (by omega) (by omega),
      ix_atN (o := 96 * e + 32 * i + 8) t0 (12 * e + 4 * i + 1) (by omega) (by omega), pr]
    rw [show 6 * (32 + 2 * j₀) + (12 * e + 4 * i) = 6 * (32 + 2 * j) + 2 * (2 * i) by omega,
      show 6 * (32 + 2 * j₀) + (12 * e + 4 * i + 1) = 6 * (32 + 2 * j) + 2 * (2 * i) + 1 by omega]
  · generalize pr m (32 + 2 * j) (2 * i) = y
    have t0' : (m.setV .v16 y).g Reg.x16 = _ := t0
    simp only [ex, show (96 * e + 32 * i + 16) % 16 = 0 by omega, ite_true, ix_atN (o := 96 * e + 32 * i + 16) t0' (12 * e + 4 * i + 2) (by omega) (by omega),
      ix_atN (o := 96 * e + 32 * i + 16 + 8) t0' (12 * e + 4 * i + 3) (by omega) (by omega), pr]
    rw [show 6 * (32 + 2 * j₀) + (12 * e + 4 * i + 2) = 6 * (32 + 2 * j) + 2 * (2 * i + 1) by omega,
      show 6 * (32 + 2 * j₀) + (12 * e + 4 * i + 3) = 6 * (32 + 2 * j) + 2 * (2 * i + 1) + 1 by omega]
    rfl
  obtain ⟨m1, hm⟩ : ∃ m1, (m.setV .v16 (pr m (32 + 2 * j) (2 * i))).setV .v17 (pr m (32 + 2 * j) (2 * i + 1)) = m1 := ⟨_, rfl⟩
  have a16 : m1.v .v16 = pr m (32 + 2 * j) (2 * i) := by rw [← hm]; exact (M.vn _ _ (by decide)).trans (M.vs _ _ _)
  have a17 : m1.v .v17 = pr m (32 + 2 * j) (2 * i + 1) := by rw [← hm]; exact M.vs _ _ _
  have an : ∀ r, r ≠ .v16 → r ≠ .v17 → m1.v r = m.v r := fun r r1 r2 => by rw [← hm]; exact (M.vn _ _ r2).trans (M.vn _ _ r1)
  have ag : m1.g = m.g := by rw [← hm]; rfl
  have aw : m1.w = m.w := by rw [← hm]; rfl
  rw [hm]
  clear hm
  refine T.cons (m' := m1.setV (Q (2 * i)) (if j = x then pr m (32 + 2 * j) (2 * i) else m.v (Q (2 * i)))) ?_
    (T.cons (m' := (m1.setV (Q (2 * i)) (if j = x then pr m (32 + 2 * j) (2 * i) else m.v (Q (2 * i)))).setV (Q (2 * i + 1))
      (if j = x then pr m (32 + 2 * j) (2 * i + 1) else m.v (Q (2 * i + 1)))) ?_ (T.nil ⟨ag, aw, fun r r1 r2 r3 r4 => ?_, ?_, M.vs _ _ _⟩))
  · simp only [ex, VOp.eval, M.st, Option.map_some]
    rw [an .v18 (by decide) (by decide), h18, a16, an _ h1.1 h1.2.1, bit_mask]
  · simp only [ex, VOp.eval, M.st, Option.map_some]
    rw [M.vn _ _ (Ne.symm h1.2.2.1), M.vn _ _ (Ne.symm h1.2.1), M.vn _ _ (Ne.symm h3), an .v18 (by decide) (by decide), h18, a17, an _ h2.1 h2.2.1, bit_mask]
  · exact ((M.vn _ _ r4).trans (M.vn _ _ r3)).trans (an r r1 r2)
  · exact (M.vn _ _ h3).trans (M.vs _ _ _)

theorem sel1_ok (hb : 384 ≤ b.n) {x j j₀ k e : Nat} {m₀ m : M} (hx : x < 16) (hj : j < 16) (hj0 : j = j₀ + e) (he : e < 2) (I : SInv b x m₀ j₀ k j m) :
    T b (.block (sel1 e)) m (SInv b x m₀ j₀ k (j + 1)) := by
  have e18 : VArr.d2.map2 (fun w x y => if x = y then BitVec.allOnes w else 0) (m.v .v19) (m.v .v24) = if j = x then BitVec.allOnes 128 else 0 := by
    rw [I.c, I.a, cmeq_dup2]
    exact ite_congr (propext ((by decide : ∀ j < 16, ∀ x < 16, BitVec.ofNat 64 j = BitVec.ofNat 64 x ↔ j = x) j hj x hx)) (fun _ => rfl) fun _ => rfl
  have e19 : VArr.d2.map2 (fun _ x y => x + y) (m.v .v19) (m.v .v20) = dup2 (BitVec.ofNat 64 (j + 1)) := by
    rw [I.c, I.o]
    simp only [VArr.map2, vdword_ofVDwords_0, vdword_ofVDwords_1, BitVec.ofNat_add]
    rfl
  let m1 := (m.setV .v18 (if j = x then BitVec.allOnes 128 else 0)).setV .v19 (dup2 (BitVec.ofNat 64 (j + 1)))
  refine T.app (T.run (m' := m1) ?_ ?_)
  · simp only [run, ex, VOp.eval, M.st, Option.map_some, Option.bind_some, e18]
    rw [show (m.setV .v18 (if j = x then BitVec.allOnes 128 else 0)).v .v19 = m.v .v19 from rfl, show (m.setV .v18 (if j = x then BitVec.allOnes 128 else 0)).v .v20 = m.v .v20 from rfl, e19]
  have k1 : Kv [Reg.x16, Reg.x17] selV nW m m1 := ⟨fun _ _ => rfl, fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), fun _ _ => rfl⟩
  refine T.mono (T.each (fun i m' => (∀ n < 6, m'.v (Q n) = if x < j + (if n < 2 * i then 1 else 0) then pr m₀ (32 + 2 * x) n else 0) ∧ m'.v .v18 = m1.v .v18 ∧
    m'.v .v19 = m1.v .v19 ∧ m'.v .v20 = m1.v .v20 ∧ m'.v .v24 = m1.v .v24 ∧ m'.g = m.g ∧ Kv [Reg.x16, Reg.x17] selV nW m₀ m') (fun i hi m2 ⟨q2, a2, c2, o2, d2, g2, k2⟩ => ?_)
    ⟨fun n hn => ?_, rfl, rfl, rfl, rfl, rfl, I.fr.trans k1 (fun _ h => h) (fun _ h => h) fun _ h => h⟩) fun m2 ⟨q2, a2, c2, o2, d2, g2, k2⟩ => ?_
  · have hq := Q_nq (2 * i) (by omega)
    have hq' := Q_nq (2 * i + 1) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq hq'
    refine T.mono (sel2_ok hb (x := x) hj hj0 he hi (by rw [g2]; exact I.t0) (a2.trans ((M.vn _ _ (by decide)).trans (M.vs _ _ _)))) fun m3 ⟨g3, w3, v3, l3, h3⟩ => ?_
    have fin : ∀ n < 6, 2 * i ≤ n → n < 2 * (i + 1) → (if j = x then pr m2 (32 + 2 * j) n else m2.v (Q n)) =
        if x < j + (if n < 2 * (i + 1) then 1 else 0) then pr m₀ (32 + 2 * x) n else 0 := fun n hn h1 h2 => by
      rw [q2 n hn, ite_eq_right (show ¬ n < 2 * i by omega), ite_eq_left h2]
      by_cases hx' : j = x
      · rw [ite_eq_left hx', ite_eq_left (by omega), ← hx']
        exact pr_congr (fun i => k2.w i id) _ _
      · rw [ite_eq_right hx']
        exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
    have key : ∀ {r}, r ∉ selV → m3.v r = m2.v r := fun hr => v3 _ (fun e => hr (by rw [e]; decide)) (fun e => hr (by rw [e]; decide))
      (fun e => hr (by rw [e]; exact Q_mem (by omega))) fun e => hr (by rw [e]; exact Q_mem (by omega))
    refine ⟨fun n hn => ?_, (v3 _ (by decide) (by decide) (Ne.symm hq.2.2.1) (Ne.symm hq'.2.2.1)).trans a2, (v3 _ (by decide) (by decide) (Ne.symm hq.2.2.2.1) (Ne.symm hq'.2.2.2.1)).trans c2,
      (v3 _ (by decide) (by decide) (Ne.symm hq.2.2.2.2.1) (Ne.symm hq'.2.2.2.2.1)).trans o2, (v3 _ (by decide) (by decide) (Ne.symm hq.2.2.2.2.2.1) (Ne.symm hq'.2.2.2.2.2.1)).trans d2,
      g3.trans g2, fun r hr => by rw [g3]; exact k2.g r hr, fun r hr => (key hr).trans (k2.v r hr), fun i hi => by rw [w3]; exact k2.w i hi⟩
    by_cases e0 : n = 2 * i
    · subst e0; exact l3.trans (fin _ hn (Nat.le_refl _) (by omega))
    by_cases e1 : n = 2 * i + 1
    · subst e1; exact h3.trans (fin _ hn (by omega) (by omega))
    have hn' := Q_nq n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    rw [v3 _ hn'.1 hn'.2.1 (Q_ne n hn _ (by omega) e0) (Q_ne n hn _ (by omega) e1), q2 n hn]
    exact ite_congr (propext (by split <;> split <;> omega)) (fun _ => rfl) fun _ => rfl
  · have hq := Q_nq n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    exact ((ite_eq_right hq.2.2.2.1).trans (ite_eq_right hq.2.2.1)).trans ((I.q n hn).trans (ite_congr rfl (fun _ => rfl) fun _ => rfl))
  · refine ⟨by rw [g2]; exact I.t0, by rw [g2]; exact I.n, d2.trans ?_, c2.trans ?_, o2.trans ?_, fun i hi => ?_, k2⟩
    · exact ((M.vn _ _ (by decide)).trans (M.vn _ _ (by decide))).trans I.a
    · exact M.vs _ _ _
    · exact ((M.vn _ _ (by decide)).trans (M.vn _ _ (by decide))).trans I.o
    · refine (q2 i hi).trans (ite_congr ?_ (fun _ => rfl) fun _ => rfl)
      rw [ite_eq_left hi]

/-- Two entries. -/
theorem selB_ok (hb : 384 ≤ b.n) {x k : Nat} {m₀ m : M} (hx : x < 16) (hk : k + 1 ≤ 8) (I : SInv b x m₀ (2 * (8 - (k + 1))) (k + 1) (2 * (8 - (k + 1))) m) :
    T b (.block (sel1 0 ++ (sel1 1 ++ ([.addImm .x .x16 .x16 192, .subImm .x .x17 .x17 1] : List Instr)))) m fun m' =>
      SInv b x m₀ (2 * (8 - k)) k (2 * (8 - k)) m' ∧ (m'.g .x17 = 0 ↔ k = 0) := by
  refine T.app (T.mono (sel1_ok hb hx (by omega) rfl (by decide) I) fun m1 I1 => T.app (T.mono (sel1_ok hb hx (by omega) rfl (by decide) I1) fun m2 I2 => T.run rfl ?_))
  rw [show 2 * (8 - (k + 1)) + 1 + 1 = 2 * (8 - k) by omega] at I2
  have n : m2.g Reg.x17 - 1#64 = BitVec.ofNat 64 k := by rw [I2.n, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  refine ⟨⟨?_, n, I2.a, I2.c, I2.o, I2.q, ⟨fun r hr => ?_, I2.fr.v, I2.fr.w⟩⟩, ?_⟩
  · show m2.g Reg.x16 + 192#64 = _
    rw [I2.t0, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (b.base + BitVec.ofNat 64 ·) (by omega)
  · exact ((ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide))).trans (I2.fr.g r hr)
  · show m2.g Reg.x17 - 1#64 = 0 ↔ _
    rw [n]; exact (by decide : ∀ k < 8, BitVec.ofNat 64 k = 0 ↔ k = 0) k (by omega)

abbrev entW : Nat → Prop := fun j => 60 ≤ j ∧ j < 72

/-- The selection: the entry whose number is in both lanes of `v24`. -/
theorem select_ok {m : M} (h0 : m.g .x0 = b.base) (hb : 384 ≤ b.n) {x : Nat} (hx : x < 16) (ha : m.v .v24 = dup2 (BitVec.ofNat 64 x)) :
    T b select m fun m' => (∀ n < 12, m'.w (60 + n) = m.w (6 * (32 + 2 * x) + n)) ∧ Kv [Reg.x16, Reg.x17] selV entW m m' := by
  unfold select
  obtain ⟨m1, hm⟩ : ∃ m1 : M, ((((m.set Reg.x16 (m.g .x0 + 1536#64)).set Reg.x17 1).setV .v20 (dup2 1)).setV .v19 0).set Reg.x17 8 = m1 := ⟨_, rfl⟩
  refine T.seq (T.app (T.run (m' := m1) (by rw [← hm]; rfl) ?_))
  have n1 : m1.g Reg.x17 = 8 := by rw [← hm]; rfl
  have t1 : m1.g Reg.x16 = b.base + BitVec.ofNat 64 (8 * (6 * (32 + 2 * 0))) := by rw [← hm, ← h0]; rfl
  have a1 : m1.v .v24 = dup2 (BitVec.ofNat 64 x) := by rw [← hm]; exact ha
  have c1 : m1.v .v19 = dup2 (BitVec.ofNat 64 0) := by rw [← hm]; exact (show _ = (0 : BitVec 128) from M.vs (((m.set Reg.x16 (m.g .x0 + 1536#64)).set Reg.x17 1).setV .v20 (dup2 1)) .v19 0).trans (by decide)
  have o1 : m1.v .v20 = dup2 1 := by rw [← hm]; exact (M.vn (m := ((m.set Reg.x16 (m.g .x0 + 1536#64)).set Reg.x17 1).setV .v20 (dup2 1)) (r := .v19) (r' := .v20) 0 (by decide)).trans (M.vs _ _ _)
  have k1 : Kv [Reg.x16, Reg.x17] selV nW m m1 := by
    rw [← hm]
    exact ⟨fun r hr => ((ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide))).trans (ite_eq_right fun e => hr (by rw [e]; decide)),
      fun r hr => (M.vn _ _ fun e => hr (by rw [e]; decide)).trans (M.vn _ _ fun e => hr (by rw [e]; decide)), fun _ _ => rfl⟩
  clear hm
  refine T.mono (T.eachI (fun i m' => m'.g = m1.g ∧ (∀ r, (∀ n < 6, r ≠ Q n) → m'.v r = m1.v r) ∧ (∀ n < i, m'.v (Q n) = 0) ∧ m'.w = m1.w ∧ i ≤ 6)
    (fun i hi m' ⟨g, v, q, w, _⟩ => ⟨m'.setV (Q i) 0, rfl, g, fun r hr => (M.vn _ _ (hr i hi)).trans (v r hr), fun n hn => ?_, w, hi⟩) ⟨rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), rfl, by decide⟩) fun m2 ⟨g2, v2, q2, w2, _⟩ => ?_
  · by_cases e : n = i
    · subst e; exact M.vs _ _ _
    · exact (M.vn _ _ (Q_ne n (by omega) i hi e)).trans (q n (by omega))
  have I0 : SInv b x m (2 * (8 - 8)) 8 (2 * (8 - 8)) m2 := ⟨by rw [g2]; exact t1, by rw [g2]; exact n1, (v2 _ (by decide)).trans a1, (v2 _ (by decide)).trans c1, (v2 _ (by decide)).trans o1, q2,
    k1.trans (rs' := []) (vs' := selV) (W' := nW) ⟨fun _ _ => by rw [g2], fun r hr => v2 r fun n hn e => hr (by rw [e]; exact Q_mem hn), fun _ _ => by rw [w2]⟩ (by simp) (fun _ h => h) fun _ h => h⟩
  refine T.seq (T.mono (T.loop (n := 7) (fun k m' => k ≤ 8 ∧ SInv b x m (2 * (8 - k)) k (2 * (8 - k)) m') (fun k m' ⟨hk, I⟩ => T.mono (selB_ok hb hx hk I) fun _ ⟨I, z⟩ => ⟨⟨by omega, I⟩, z⟩)
    (fun _ h => h.2) ⟨Nat.le_refl _, I0⟩) fun m3 I => ?_)
  have x3 : m3.g .x0 = b := (I.fr.g _ (by decide)).trans h0
  obtain ⟨m4, hm⟩ : ∃ m4 : M, m3.set Reg.x16 (m3.g .x0 + 480#64) = m4 := ⟨_, rfl⟩
  refine T.app (T.run (m' := m4) (by rw [← hm]; rfl) ?_)
  have t4 : m4.g Reg.x16 = b.base + BitVec.ofNat 64 (8 * 60) := by rw [← hm, ← x3]; rfl
  have v4 : m4.v = m3.v := by rw [← hm]; rfl
  have w4 : m4.w = m3.w := by rw [← hm]; rfl
  have g4 : ∀ r, r ≠ Reg.x16 → m4.g r = m3.g r := fun r hr => by rw [← hm]; exact ite_eq_right hr
  clear hm
  refine T.mono (T.eachI (fun i m' => m'.g = m4.g ∧ m'.v = m3.v ∧ (∀ j, ¬ (60 ≤ j ∧ j < 72) → m'.w j = m.w j) ∧ (∀ n < 2 * i, m'.w (60 + n) = m.w (6 * (32 + 2 * x) + n)))
    (fun i hi m' ⟨g, v, w, q⟩ => ⟨(m'.put (60 + 2 * i) (vdword (m'.v (Q i)) 0)).put (60 + (2 * i + 1)) (vdword (m'.v (Q i)) 1), ?_, g, v, fun j hj => ?_, fun n hn => ?_⟩)
    ⟨rfl, v4, fun j _ => by rw [w4]; exact I.fr.w _ id, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun m5 ⟨g5, v5, w5, q5⟩ => ?_
  · have t := (congrFun g Reg.x16).trans t4
    simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_atN (o := 16 * i) t (2 * i) (by omega) (by omega), ix_atN (o := 16 * i + 8) t (2 * i + 1) (by omega) (by omega)]
  · exact (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (w j hj))
  · have e : m'.v (Q i) = pr m (32 + 2 * x) i := by rw [v]; exact (I.q i hi).trans (ite_eq_left hx)
    by_cases h1 : n = 2 * i + 1
    · subst h1
      refine (ite_eq_left rfl).trans ?_
      rw [e]; exact vdword_ofVDwords_1 _ _
    · refine (ite_eq_right (by omega)).trans ?_
      by_cases h2 : n = 2 * i
      · subst h2
        refine (ite_eq_left rfl).trans ?_
        rw [e]; exact vdword_ofVDwords_0 _ _
      · exact (ite_eq_right (by omega)).trans (q n (by omega))
  · refine ⟨q5, fun r hr => ?_, fun r hr => by rw [v5]; exact I.fr.v r hr, fun j hj => w5 j hj⟩
    rw [g5, g4 r fun e => hr (by rw [e]; decide)]; exact I.fr.g r hr

/-- The entry's `y`, or its negative. -/
theorem negY_ok {m : M} (h0 : m.g .x0 = b.base) (hy : wv m.w 66 6 ≤ p) :
    T b (.block negY) m fun m' => wv m'.w 66 6 = (if 1 ≤ (m.g .x3).toNat then p - wv m.w 66 6 else wv m.w 66 6) ∧ Kp dgR (fun i => 66 ≤ i ∧ i < 72) m m' := by
  rw [negY]
  refine T.app (T.mono (T.keep (W := dgR) (P := fun g => rv g tl = (if 1 ≤ (m.g .x3).toNat then p - wv m.w 66 6 else wv m.w 66 6)) (by decide +kernel) fun s hs hm => ?_) fun m1 ⟨e1, k1⟩ =>
    T.mono (sto_ok ((k1.g _ (by decide)).trans h0) tl (n := 11) (sl48 (by decide))) fun m2 ⟨e2, k2⟩ => ⟨e2.trans e1, (k1.mono (by decide) fun _ h => h.elim).trans k2 (by decide) fun _ h => h⟩)
  subst hm
  have x0 : s.gpr .x0 = b := h0
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (lods_ok hs x0 tl (n := 11) (sl48 (by decide))) fun s1 ⟨e1, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (m1_ok s1) fun s2 ⟨e2, k2⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (prime_ok (b := true) e2) fun s3 ⟨e3, k3⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sbn 384 d6 ps tl) fun s4 ⟨e4, k4⟩ => ?_
  refine WP.mono (pick_ok .x3 tl d6) fun s5 ⟨e5, k5⟩ => ⟨?_, ?_⟩
  · have a1 : regsVal s1 tl = wv (look b s).w 66 6 := e1
    have a3 : regsVal s3 tl = wv (look b s).w 66 6 := by rw [regsVal_keep k3 (by decide), regsVal_keep k2 (by decide), a1]
    have c4 : (s4.gpr .x3) = s.gpr .x3 := by rw [k4.gpr _ (by decide), k3.gpr _ (by decide), k2.gpr _ (by decide), k1.gpr _ (by decide)]
    have l4 := rlt 384 s4 d6
    have hp : p < 2 ^ 384 := by decide +kernel
    rw [e3, a3] at e4
    rw [← regsVal_rv, e5, c4, regsVal_keep k4 (rs := tl) (by decide), a3]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    have e4 : regsVal s4 d6 + wv (look b s).w 66 6 = p + 2 ^ 384 * (!s4.c).toNat := e4
    generalize (!s4.c).toNat = c at e4
    omega_using [e4, l4, hp, hy]
  · exact ((((k1.mono (by decide)).trans (k2.mono (by decide))).trans (k3.mono (by decide))).trans (k4.mono (by decide))).trans (k5.mono (by decide))

/-! ## No addition is exceptional -/

/-- The even one of `k` and `n - k`. -/
def evK (n k : Nat) : Nat := if k % 2 = 1 then n - k else k

theorem evK_ok {n k : Nat} (hn : n % 2 = 1) (h1 : 1 ≤ k) (h2 : k < n) : evK n k % 2 = 0 ∧ 1 ≤ evK n k ∧ evK n k < n := by
  unfold evK; split <;> omega

theorem mul_evK (hC : Law C) {P : Point C} (hP : onCurve C P = true) (hK : mul C.n P = .infinity) {d : Nat} (hd : d < C.n) :
    mul (C.n + evK C.n d) P = if d % 2 = 1 then negPt (mul d P) else mul d P := by
  rw [← hC.add_mul_mul hP, hK, infinity_add']
  unfold evK
  split
  · have e := hC.add_zmul hP (C.n : Int) (-(d : Int))
    rw [zmul_natCast, hK, infinity_add', show (C.n : Int) + -(d : Int) = ((C.n - d : Nat) : Int) by omega, zmul_natCast] at e
    rw [← e, zmul, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    congr 2; omega
  · rfl

theorem pos_mul {n x : Nat} (h : n ∣ x) (h0 : 0 < x) (h3 : x < 3 * n) : x = n ∨ x = 2 * n := by
  obtain ⟨q, rfl⟩ := h
  have : q < 3 := Nat.lt_of_mul_lt_mul_left (a := n) (by rwa [Nat.mul_comm n 3])
  have : q ≠ 0 := fun e => by simp [e] at h0
  rcases (by omega : q = 1 ∨ q = 2) with rfl | rfl
  · exact .inl (Nat.mul_one n)
  · exact .inr (Nat.mul_comm n 2)

theorem noexc (hC : Law C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hn : C.n % 64 = 51) (hnb : 128 ≤ C.n)
    {J e j : Nat} (he2 : e % 2 = 0) (he1 : 1 ≤ e) (he : e < C.n) (hj : j + 1 < J) :
    mul (32 * OddWin.oS J (C.n + e) (j + 1)) P ≠ .infinity ∧ mul (32 * OddWin.oS J (C.n + e) (j + 1)) P ≠ OddWin.oddPt C P J (C.n + e) j := by
  have hk : (C.n + e) % 2 = 1 := by omega
  have hs := OddWin.oS_step (J := J) (j := j) hk (by omega)
  have h1 := OddWin.oS_pos (J := J) (j := j + 1) hk hj
  have hv := OddWin.oe_lt J (C.n + e) j
  have hl := OddWin.oS_le_32 hk (J := J) (j := j + 1) (by omega) (by omega)
  have hS : 1 ≤ j → 32 * OddWin.oS J (C.n + e) (j + 1) + 31 < C.n := fun h => by
    have := OddWin.oS_le (J := J) (j := j + 1) hk (by omega) (by omega)
    have : (C.n + e) / 32 ^ (j + 1) ≤ (C.n + e) / 1024 := Nat.div_le_div_left (Nat.pow_le_pow_right (n := 32) (i := 2) (by decide) (by omega)) (by decide)
    omega
  generalize hs1 : OddWin.oS J (C.n + e) (j + 1) = s1 at *
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := pos_mul (hO P hP hP0 _ h) (by omega) (by omega)
    omega
  · rw [OddWin.oddPt_zmul, ← zmul_natCast] at h
    have hd := Window5.zmul_dvd hC hO hP hP0 h
    generalize hD : 32 * s1 + 31 - 2 * OddWin.oe J (C.n + e) j = D at *
    have dD : C.n ∣ D := by
      refine Int.natCast_dvd_natCast.mp ?_
      rwa [show ((D : Nat) : Int) = ((32 * s1 : Nat) : Int) - (2 * (OddWin.oe J (C.n + e) j : Int) - 31) by omega]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [OddWin.oS_zero (J := J) hk (by omega)] at hs
      have := pos_mul dD (by omega) (by omega)
      have h2 := OddWin.two_oq (J := J) hk (by omega)
      have hp : 32 ^ J = 64 * (32 ^ (J - 2) * 16) := by
        rw [show J = J - 2 + 2 by omega, Nat.pow_add, Nat.add_sub_cancel]; omega
      have : OddWin.oe J (C.n + e) 0 = OddWin.oq J (C.n + e) % 32 := by simp [OddWin.oe]
      omega
    · have := hS hj1
      have := Nat.le_of_dvd (by omega) dD
      omega

/-! ## The table's code -/

section
variable (H : Crv C)
include H

/-- A product or a square. -/
theorem one_step {s : Step} {V : List Nat} {m : M} (h0 : m.g .x0 = b.base) (hB : Bd V m) (hs : (V.all okV && okSs 48 V [s]) = true) (hk : s.k = .mul ∨ s.k = .sqr) :
    T b (Impl.P384.AArch64.step s) m fun m' => sl m' s.o < p ∧ ev C.p m' s.o = evS (hf C) (ev C.p m) s ∧ Kv stepR [OV] (wrS s.o) m m' := by
  simp only [okSs, Bool.and_eq_true] at hs
  obtain ⟨h1, ⟨h2, h3⟩, -⟩ := hs
  refine T.mono (step_ok H.p (half_ok H) (E := ev C.p m) h0 ⟨okV_ok h1, hB, fun _ _ => rfl⟩ h2.1 (below_n h2.2 b.six48) fun n hn => by simpa using List.all_eq_true.mp h3 n hn) fun m' ⟨q, k, l⟩ => ⟨l hk, ?_, k⟩
  exact (q.el _ List.mem_cons_self).trans (upd_eq ..)

omit H in
theorem sl6 (m : M) {n : Nat} (h : n ≠ 8) : sl m n = wv m.w (6 * n) 6 := by rw [sl, ite_eq_right h]

omit H in
theorem sl_w {m m' : M} {n : Nat} (h8 : n ≠ 8) (h : ∀ i, 6 * n ≤ i → i < 6 * n + 6 → m'.w i = m.w i) : sl m' n = sl m n := by
  rw [sl6 _ h8, sl6 _ h8]; exact wv_congr h

omit H in
theorem ev_w {q : Nat} [NeZero q] {m m' : M} {n k : Nat} (h : sl m' n = sl m k) : ev q m' n = ev q m k := congrArg (Fin.ofNat q) h

omit H in
/-- Slot `n` copied to slot `o`. -/
theorem cp_ok {m : M} (h0 : m.g .x0 = b.base) {n o : Nat} (hn : n < 48) (ho : o < 48) (h8 : n ≠ 8 ∧ o ≠ 8 := by decide) :
    T b (.block (lod tl n ++ sto tl o)) m fun m' => sl m' o = sl m n ∧ Kp stepR (fun i => 6 * o ≤ i ∧ i < 6 * o + 6) m m' := by
  refine T.app (T.mono (T.keep (W := PA :: tl) (P := fun g => rv g tl = wv m.w (6 * n) 6) ?_ fun s hs hm => ?_) fun m1 ⟨e1, k1⟩ =>
    T.mono (sto_ok ((k1.g _ (by decide)).trans h0) tl (sl48 ho)) fun m2 ⟨e2, k2⟩ => ⟨?_, (k1.mono (by decide) fun _ h => h.elim).trans k2 (by decide) fun _ h => h⟩)
  · simp only [lod, ld2, at_, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · subst hm
    exact WP.mono (lods_ok hs h0 tl (sl48 hn)) fun t ⟨e, k⟩ => ⟨(regsVal_rv t tl).symm.trans e, k⟩
  · rw [sl6 _ h8.1, sl6 _ h8.2]; exact e2.trans e1

omit H in
theorem oneS_ok {m : M} (h0 : m.g .x0 = b.base) {n : Nat} (hn : n < 48) (h8 : n ≠ 8) :
    T b (.block (one n)) m fun m' => sl m' n = 1 ∧ Kp [PA, .x1, .x2] (fun j => 6 * n ≤ j ∧ j < 6 * n + 6) m m' := by
  let rs : List Reg := [.x1, .x2, .x2, .x2, .x2, .x2]
  rw [show one n = at_ PA n :: .movz .x .x1 1 0 :: .movz .x .x2 0 0 :: st2 PA rs 0 from rfl]
  let m0 := m.set PA (m.g .x0 + BitVec.ofNat 64 (48 * n))
  let m1 := (m0.set .x1 1#64).set .x2 0#64
  refine T.cons (m' := m0) (by simp only [ex, at_, show 48 * n < 4096 by omega, ite_true]; rfl) (T.cons rfl (T.cons (m' := m1) rfl
    (T.mono (st2_ok (b := b) (u := 6 * n) rs (o := 0) (k := 0) (by decide) ?_ rfl (by have := b.le; show 6 * n + 0 + 6 ≤ b.n; omega) (by decide)) fun m' ⟨e, k⟩ => ?_)))
  · show m.g .x0 + BitVec.ofNat 64 (48 * n) = _
    rw [h0, show 48 * n = 8 * (6 * n) by omega]
  · have e' : wv m'.w (6 * n) 6 = 1 := e.trans (by
      have g1 : m1.g .x1 = 1#64 := rfl
      have g2 : m1.g .x2 = 0#64 := rfl
      simp only [rs, rv, g1, g2]
      decide)
    rw [sl6 _ h8]
    refine ⟨e', fun r hr => ?_, k.v, fun i hi => k.w i hi⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (k.g r (by simp)).trans (by simp only [m1, m0, VG.Proof.Fe58.AArch64.M.set, hr, ite_false])

omit H in
theorem Bd.w {V : List Nat} {m m' : M} (h : Bd V m) (k : ∀ n ∈ V, n ≠ 8 → sl m' n = sl m n) : Bd V m' := fun n hn h8 => k n hn h8 ▸ h n hn h8

/-- The point in Montgomery's form, for the number `r` of slot 13. -/
structure Pt (P : Point C) (m : M) : Prop where
  bd : Bd [13, 14, 15] m
  nz : ev C.p m 13 ≠ 0
  e : ∃ x y, P = .affine x y ∧ ev C.p m 14 = x * ev C.p m 13 ∧ ev C.p m 15 = y * ev C.p m 13

theorem start_ok {P : Point C} {m : M} (h0 : m.g .x0 = b.base) (t : Pt P m) :
    T b start m fun m' => Bd [0, 1, 2, 13, 14] m' ∧ InvJ C (ev C.p m' 0) (ev C.p m' 1) (ev C.p m' 2) P ∧ ev C.p m' 2 = ev C.p m 13 ∧
      ev C.p m' 0 = ev C.p m 14 * ev C.p m 13 ∧ Kv stepR [OV] (blw 18) m m' := by
  refine T.seq (T.mono (cp_ok h0 (n := 13) (o := 2) (by decide) (by decide)) fun m1 ⟨e1, k1⟩ => ?_)
  have s1 (n : Nat) (h : 13 ≤ n) : sl m1 n = sl m n := sl_w (by omega) fun i h1 h2 => k1.w i (by omega)
  have B1 : Bd [2, 13, 14, 15] m1 := fun n hn h8 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | hn
    · rw [e1]; exact t.bd 13 (by simp) (by decide)
    · rw [s1 n (by omega)]; exact t.bd n (by simpa using hn) h8
  refine T.mono (steps_fe H b.six48 [⟨.mul, 0, 14, 13⟩, ⟨.mul, 1, 15, 13⟩, ⟨.mul, 1, 1, 13⟩] ((k1.g _ (by decide)).trans h0) B1 (by decide)) fun m2 ⟨b2, e2, k2⟩ => ?_
  have d2 : ev C.p m1 2 = ev C.p m 13 := ev_w e1
  have q0 := e2 0 (by decide)
  have q1 := e2 1 (by decide)
  have q2 := e2 2 (by decide)
  simp only [evs, evS, upd, Nat.reduceEqDiff, ite_true, ite_false, ev_w (s1 13 (by decide)), ev_w (s1 14 (by decide)), ev_w (s1 15 (by decide)), d2] at q0 q1 q2
  obtain ⟨x, y, hP, hx, hy⟩ := t.e
  refine ⟨fun n hn => b2 n ((by decide : ∀ n ∈ [0, 1, 2, 13, 14], n ∈ outV [2, 13, 14, 15] [⟨.mul, 0, 14, 13⟩, ⟨.mul, 1, 15, 13⟩, ⟨.mul, 1, 1, 13⟩]) n hn), ?_, q2, q0, (k1.mono (fun _ h => h) (fun i h => by show i < 18; omega)).kv [OV] |>.trans k2 (fun _ h => h) (fun _ h => h) fun i h => Nat.lt_of_lt_of_le (wrSs_blw (n := 2) (by decide) i h) (by decide)⟩
  rw [q0, q1, q2, hx, hy, hP]
  exact (InvJ.affine H.law x y).rescale H.law (l := ev C.p m 13) (m := 1) t.nz H.law.one_ne_zero (by grind) (by grind) (by grind)

omit H in
theorem evs_congr {q : Nat} [NeZero q] {h : Fin q} {B : Nat} : ∀ {ss : List Step} {V : List Nat} {E E' : Nat → Fin q}, okSs B V ss = true → (∀ n ∈ V, E' n = E n) → ∀ n ∈ outV V ss, evs h E' ss n = evs h E ss n
  | [], _, _, _, _, hE => hE
  | s :: ss, V, E, E', hs, hE => by
    simp only [okSs, Bool.and_eq_true] at hs
    obtain ⟨⟨-, h3⟩, h4⟩ := hs
    have hr : ∀ n ∈ rdS s, E' n = E n := fun n hn => hE n (by simpa using List.all_eq_true.mp h3 n hn)
    have e : evS h E' s = evS h E s := by
      have ha := hr s.a List.mem_cons_self
      have hb : s.k.two = true → E' s.b = E s.b := fun t => hr _ (by simp [rdS, t])
      have h8 : s.k.more = true → E' 8 = E 8 := fun t => hr _ (by simp [rdS, t])
      unfold evS
      cases k : s.k <;> rw [k] at hb h8 <;> first | simp only [ha, hb rfl, h8 rfl] | simp only [ha, hb rfl] | simp only [ha]
    intro n hn
    show evs h (upd E' s.o (evS h E' s)) ss n = evs h (upd E s.o (evS h E s)) ss n
    rw [e]
    refine evs_congr h4 (fun n hn => ?_) n hn
    unfold upd
    split
    · rfl
    · rename_i c
      exact hE n ((List.mem_cons.mp hn).resolve_left c)

omit H in
theorem evs_keep {q : Nat} [NeZero q] {h : Fin q} {n : Nat} : ∀ {ss : List Step} {E : Nat → Fin q}, ss.all (fun s => s.o != n) = true → evs h E ss n = E n
  | [], _, _ => rfl
  | s :: ss, E, hs => by
    rw [List.all_cons, Bool.and_eq_true] at hs
    exact (evs_keep hs.2).trans (upd_ne _ _ fun e => by simp [e] at hs)

/-- The words that the table's code writes, for entries 0 to `w`. -/
abbrev tfWW (w : Nat) : Nat → Prop := fun i => i < 78 ∨ 102 ≤ i ∧ i < 204 + 12 * w
/-- Those of the table of eight entries. -/
abbrev tfW : Nat → Prop := fun i => i < 78 ∨ 102 ≤ i ∧ i < 288

omit H in
theorem wrSs_tf {w : Nat} {ss : List Step} (h : ss.all (fun s => s.o < 13 || (decide (17 ≤ s.o) && decide (s.o < 34 + 2 * w))) = true) :
    ∀ i, wrSs ss i → tfWW w i := fun i ⟨s, hs, h1, h2⟩ => by
  have := List.all_eq_true.mp h s hs
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  show _ ∨ _
  split at h2 <;> omega

/-- The slots of the table of entries 0 to `w`, and of the differences. -/
def tVW (w : Nat) : List Nat := (List.range w).map (17 + ·) ++ (List.range (2 * w + 2)).map (32 + ·)
/-- Those of the table of eight entries. -/
abbrev tV : List Nat := tVW 7

omit H in
theorem mem_tVW {w n : Nat} : n ∈ tVW w ↔ 17 ≤ n ∧ n < 17 + w ∨ 32 ≤ n ∧ n < 34 + 2 * w := by
  simp only [tVW, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;> omega
  · rintro (h | h)
    · exact .inl ⟨n - 17, by omega, by omega⟩
    · exact .inr ⟨n - 32, by omega, by omega⟩

omit H in
theorem tV_mem : ∀ n < 48, 17 ≤ n → (n < 24 ∨ 32 ≤ n) → n ∈ tV := fun _ h1 h2 h3 => mem_tVW.mpr (by omega)

/-- After the table's sums, of entries 0 to `w`, the last one's `Z` being `f`. -/
structure FwdW (w : Nat) (P : Point C) (f : Fe C) (m : M) : Prop where
  bd : Bd (tVW w) m
  nz : f ≠ 0
  ch : Chain P (ev C.p m) w f

/-- The table, of entries 0 to `w` over the common `Z` `F`, their `y` doubled. -/
structure TbW (w : Nat) (P : Point C) (F : Fe C) (m : M) : Prop where
  bd : Bd (tVW w) m
  e : ∀ i < w + 1, InvJ C (ev C.p m (32 + 2 * i)) (hf C * ev C.p m (33 + 2 * i)) F (mul (2 * i + 1) P)

/-- Those of eight entries, in affine coordinates. -/
abbrev Fwd (P : Point C) (f : Fe C) (m : M) : Prop := FwdW 7 P f m
abbrev Tb (P : Point C) (m : M) : Prop := TbW 7 P 1 m

/-- The table's steps after its doubling, and back. -/
abbrev fwdS (w : Nat) : List Step := ([⟨.half, 1, 1, 0⟩] : List Step) ++ (List.range w).flatMap zadduS ++ ([⟨.mul, 12, 2, 13⟩, ⟨.mul, 12, 12, 13⟩] : List Step)
abbrev bckS (w : Nat) : List Step := (List.range w).flatMap (fun i => affS (w - i) ++ ([⟨.mul, 12, 12, 16 + w - i⟩] : List Step)) ++ affS 0

/-- The slots that the sums read, and those with an element after `preS`. -/
abbrev V0 : List Nat := [0, 1, 2, 13, 32, 33]
abbrev V1 : List Nat := outV [0, 1, 2, 13, 14] preS
omit H in
theorem outV_append : ∀ (ss ts : List Step) (V : List Nat), outV V (ss ++ ts) = outV (outV V ss) ts
  | [], _, _ => rfl
  | _ :: ss, ts, _ => outV_append ss ts _

omit H in
theorem okSs_append (B : Nat) : ∀ (ss ts : List Step) (V : List Nat), okSs B V (ss ++ ts) = (okSs B V ss && okSs B (outV V ss) ts)
  | [], _, _ => by rw [List.nil_append, okSs, outV, Bool.true_and]
  | s :: ss, ts, V => by rw [List.cons_append, okSs, okSs, outV, okSs_append B ss ts]; simp only [Bool.and_assoc]

/-- The slots up to the table's entries 0 to `w`. -/
abbrev tB (w : Nat) : Nat := 34 + 2 * w

/-- What the kernel checks of the table's steps, for entries 0 to `w`. -/
structure TOk (w : Nat) : Prop where
  le : w ≤ 15
  ge : 1 ≤ w
  pok : ([0, 1, 2, 13, 14].all okV && okSs (tB w) [0, 1, 2, 13, 14] preS) = true
  dok : (V1.all okV && okSs 48 V1 dblS) = true
  dv : ∀ n ∈ V0, n ∈ dblV V1
  fok : (V0.all okV && okSs (tB w) V0 (fwdS w)) = true
  k13 : (preS ++ dblS ++ fwdS w).all (fun s => s.o != 13) = true
  fout : ∀ n ∈ 2 :: 12 :: 13 :: tVW w, n ∈ outV V0 (fwdS w)
  fwr : (preS ++ dblS ++ fwdS w).all (fun s => s.o < 13 || (decide (17 ≤ s.o) && decide (s.o < 34 + 2 * w))) = true
  bok : ((12 :: tVW w).all okV && okSs (tB w) (12 :: tVW w) (bckS w)) = true
  bout : ∀ n ∈ tVW w, n ∈ outV (12 :: tVW w) (bckS w)
  bwr : (bckS w).all (fun s => s.o < 13 || (decide (17 ≤ s.o) && decide (s.o < 34 + 2 * w))) = true

omit H in
theorem tOk7 : TOk 7 := ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
omit H in
theorem tOk15 : TOk 15 := ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### The loops' steps -/

omit H in
theorem set_set (m : M) (d : Reg) (x y : BitVec 64) : (m.set d x).set d y = m.set d y := by
  simp only [M.set, M.mk.injEq, and_true]
  funext r
  split <;> rfl

omit H in
/-- A slot's address. -/
theorem ptr_ok {m : M} {i : Nat} (hi : i < 16) (h0 : m.g .x0 = b.base) (h19 : m.g .x19 = b.base + BitVec.ofNat 64 (96 * i)) {d : Reg} (hd : d ≠ .x0) {s : Slot} (hs : s.no i < 85) :
    T b (.block (s.ptr d)) m fun m' => m' = m.set d (b.base + BitVec.ofNat 64 (8 * (6 * s.no i))) := by
  cases s with
  | at0 n =>
    have hn : n < 85 := hs
    refine T.cons (by simp only [ex, show 48 * n < 4096 by omega, ite_true]; rfl) (T.nil ?_)
    rw [h0, show 8 * (6 * Slot.no i (.at0 n)) = 48 * n by show 8 * (6 * n) = _; omega]
  | at2 n =>
    have hn : n + 2 * i < 85 := hs
    refine T.cons (by simp only [ex, show 48 * n < 4096 by omega, ite_true]; rfl) (T.nil ?_)
    rw [h19, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (6 * Slot.no i (.at2 n)) = 96 * i + 48 * n by show 8 * (6 * (n + 2 * i)) = _; omega]
  | at1 n =>
    have hn : n + i < 85 := hs
    have e1 : (m.g .x19 - m.g .x0) >>> 1 = BitVec.ofNat 64 (48 * i) := by
      rw [h0, h19, show b.base + BitVec.ofNat 64 (96 * i) - b = BitVec.ofNat 64 (96 * i) by rw [BitVec.add_comm, BitVec.add_sub_cancel]]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    refine T.cons rfl (T.cons (m' := m.set d (BitVec.ofNat 64 (48 * i))) ?_ (T.cons (m' := m.set d (BitVec.ofNat 64 (48 * i) + b.base)) ?_
      (T.cons (m' := m.set d (BitVec.ofNat 64 (48 * i) + b.base + BitVec.ofNat 64 (48 * n))) ?_ (T.nil ?_))))
    · simp only [ex, show 1 < 64 by decide, ite_true]
      rw [set_set, ← e1]
      simp only [M.set, ite_true]
    · simp only [ex]
      rw [set_set]
      simp only [M.set, ite_true, Ne.symm hd, ite_false, h0]
    · simp only [ex, show 48 * n < 4096 by omega, ite_true]
      rw [set_set]
      simp only [M.set, ite_true]
    · rw [BitVec.add_comm _ b.base, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (6 * Slot.no i (.at1 n)) = 48 * i + 48 * n by show 8 * (6 * (n + i)) = _; omega]

omit H in
/-- A loop's step at entry `i` is `step`'s. -/
theorem lstep_ok {q : Nat} [NeZero q] (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {E : Nat → Fin q} {V : List Nat} {m : M} {i B : Nat} (hB : 6 * B ≤ b.n) (hi : i < 16) (h0 : m.g .x0 = b.base)
    (h19 : m.g .x19 = b.base + BitVec.ofNat 64 (96 * i)) (hV : Sv E V m) {s : LStep} (hs : okS (s.at_ i) = true) (hl : below B (s.at_ i) = true) (hr : ∀ n ∈ rdS (s.at_ i), n ∈ V) :
    T b (lstep s) m fun m' => Sv (upd E (s.at_ i).o (evS h E (s.at_ i))) ((s.at_ i).o :: V) m' ∧ Kv stepR [OV] (wrS (s.at_ i).o) m m' := by
  have hn := below_n hl hB
  obtain ⟨hO, hA, hB⟩ := okS_lt hs
  refine T.seq (T.app (T.mono (Q := fun n => Kv ptR [OV] nW m n ∧
      if s.k.lin then n.g PO = b.base + BitVec.ofNat 64 (8 * (6 * (s.at_ i).o)) else (n.v OV).extractLsb' (64 * 0) 64 = b.base + BitVec.ofNat 64 (8 * (6 * (s.at_ i).o))) ?_ fun m2 ⟨k2, o2⟩ => ?_))
  · split
    · refine T.mono (ptr_ok hi h0 h19 (by decide) (Nat.lt_of_lt_of_le hO (by decide))) fun m1 e1 => ?_
      rw [e1]
      exact ⟨((kp_setR m PO _).kv [OV]).mono' (by decide) fun _ h => h, by simp only [M.set, ite_true]; rfl⟩
    · refine T.app (T.mono (ptr_ok hi h0 h19 (by decide) (Nat.lt_of_lt_of_le hO (by decide))) fun m1 e1 => T.cons (VG.Proof.Fe58.AArch64.ins_ex (by decide)) (T.nil ?_))
      rw [e1]
      refine ⟨(((kp_setPA m _).kv [OV]).mono' (rs' := ptR) (by decide) fun _ h => h).trans (VG.Proof.Fe58.AArch64.kv_setV _ _ _) (by simp) (fun _ h => h) fun _ h => h, ?_⟩
      simp only [M.set, M.setV, ite_true]
      rw [extract_setLane64 _ _ (by decide) (by decide), ite_eq_left rfl]
      rfl
  have a2 : m2.g .x0 = b := (k2.g _ (by decide)).trans h0
  have b2 : m2.g .x19 = b.base + BitVec.ofNat 64 (96 * i) := (k2.g _ (by decide)).trans h19
  refine T.app (T.mono (ptr_ok hi a2 b2 (by decide) (Nat.lt_of_lt_of_le hA (by decide))) fun m3 e3 => ?_)
  refine T.mono (ptr_ok (m := m3) hi (by rw [e3]; exact a2) (by rw [e3]; exact b2) (by decide) (Nat.lt_of_lt_of_le hB (by decide))) fun m4 e4 => T.call fun n g2 v2 w2 => ?_
  rw [e4, e3] at g2 v2 w2
  exact T.mono (step_call hq hh h0 hV hs hn hr k2 o2 g2 v2 w2) fun _ ⟨a, b, c, _⟩ => ⟨a, b, c⟩

omit H in
theorem lsteps_ok {q : Nat} [NeZero q] (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {i B : Nat} (hB : 6 * B ≤ b.n) (hi : i < 16) : ∀ (ss : List LStep) {E : Nat → Fin q} {V : List Nat} {m : M}, m.g .x0 = b →
    m.g .x19 = b.base + BitVec.ofNat 64 (96 * i) → Sv E V m → okSs B V (ss.map (LStep.at_ i)) = true →
    T b (lsteps ss) m fun m' => Sv (evs h E (ss.map (LStep.at_ i))) (outV V (ss.map (LStep.at_ i))) m' ∧ Kv stepR [OV] (wrSs (ss.map (LStep.at_ i))) m m'
  | [], _, _, _, _, _, hV, _ => T.nil ⟨hV, Kv.refl _ _ _ _⟩
  | s :: ss, E, V, m, h0, h19, hV, hs => by
    simp only [List.map_cons, okSs, Bool.and_eq_true] at hs
    obtain ⟨⟨h1, h3⟩, h4⟩ := hs
    have one : T b (lstep s) m fun m' => Sv (upd E (s.at_ i).o (evS h E (s.at_ i))) ((s.at_ i).o :: V) m' ∧ Kv stepR [OV] (wrSs ((s :: ss).map (LStep.at_ i))) m m' :=
      T.mono (lstep_ok hq hh hB hi h0 h19 hV h1.1 h1.2 fun n hn => by simpa using List.all_eq_true.mp h3 n hn) fun m' ⟨q, k⟩ =>
        ⟨q, k.g, k.v, fun j hj => k.w j fun c => hj ⟨s.at_ i, List.mem_cons_self, c⟩⟩
    match ss, h4 with
    | [], _ => exact one
    | s' :: ss, h4 =>
      refine T.seq (T.mono one fun m₁ ⟨q, k⟩ => T.mono (lsteps_ok hq hh hB hi (s' :: ss) ((k.g _ (by decide)).trans h0) ((k.g _ (by decide)).trans h19) q h4) fun m₂ ⟨q', k'⟩ =>
        ⟨q', k.trans k' (fun _ h => h) (fun _ h => h) fun j ⟨x, hx, hj⟩ => ⟨x, List.mem_cons_of_mem _ hx, hj⟩⟩)

/-- The registers that a loop over the entries changes. -/
abbrev lR : List Reg := .x19 :: stepR

omit H in
theorem okSs_at {F : Nat → List Step} {V : List Nat} {B w : Nat} (hs : okSs B V ((List.range w).flatMap F) = true) {k : Nat} (hk : k < w) :
    okSs B (outV V ((List.range k).flatMap F)) (F k) = true := by
  obtain ⟨j, rfl⟩ : ∃ j, w = (k + 1) + j := ⟨w - (k + 1), by omega⟩
  rw [List.range_add, List.flatMap_append, okSs_append, Bool.and_eq_true, List.range_succ, List.flatMap_append, okSs_append, Bool.and_eq_true] at hs
  simpa using hs.1.2

/-- A loop over the entries: its steps at the `k`-th entry, number `ix k`, are `F k`, and `nx` goes to the next. -/
theorem lloop_ok {ss : List LStep} {F : Nat → List Step} {ix : Nat → Nat} {nx : List Instr} {w B : Nat} (hB : 6 * B ≤ b.n) (hw : 1 ≤ w) (hix : ∀ k < w, ix k < 16)
    (hF : ∀ k < w, ss.map (LStep.at_ (ix k)) = F k) {E : Nat → Fe C} {V : List Nat} {W : Nat → Prop} {m : M} (h0 : m.g .x0 = b.base) (h19 : m.g .x19 = b.base + BitVec.ofNat 64 (96 * ix 0))
    (hV : Sv E V m) (hs : okSs B V ((List.range w).flatMap F) = true) (hW : ∀ i, wrSs ((List.range w).flatMap F) i → W i)
    (hnx : ∀ k < w, ∀ m', Kv lR [OV] W m m' → m'.g .x19 = b.base + BitVec.ofNat 64 (96 * ix k) →
      T b (.block nx) m' fun m'' => m''.g .x19 = b.base + BitVec.ofNat 64 (96 * ix (k + 1)) ∧ (m''.g .x16 = 0 ↔ k + 1 = w) ∧ Kv [.x16, .x19] [] nW m' m'') :
    T b (.loop (.seq (lsteps ss) (.block nx)) (.nonzero .x .x16)) m fun m' =>
      Sv (evs (hf C) E ((List.range w).flatMap F)) (outV V ((List.range w).flatMap F)) m' ∧ Kv lR [OV] W m m' := by
  obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  refine T.loop (fun j m' => j ≤ w + 1 ∧ m'.g .x19 = b.base + BitVec.ofNat 64 (96 * ix (w + 1 - j)) ∧
      Sv (evs (hf C) E ((List.range (w + 1 - j)).flatMap F)) (outV V ((List.range (w + 1 - j)).flatMap F)) m' ∧ Kv lR [OV] W m m')
    (fun j m' ⟨hj, x, v, k⟩ => ?_) (fun m' ⟨_, _, v, k⟩ => ⟨v, k⟩) ⟨Nat.le_refl _, by rw [Nat.sub_self]; exact h19, by rw [Nat.sub_self]; exact hV, Kv.refl _ _ _ _⟩
  obtain ⟨r, hr⟩ : ∃ r, w + 1 - (j + 1) = r := ⟨_, rfl⟩
  have hr' : w + 1 - j = r + 1 := by omega
  have hrw : r < w + 1 := by omega
  rw [hr] at x v
  rw [hr']
  have e := hF r hrw
  have ok := okSs_at hs hrw
  rw [← e] at ok
  refine T.seq (T.mono (lsteps_ok H.p (half_ok H) hB (hix r hrw) ss ((k.g _ (by decide)).trans h0) x v ok) fun m1 ⟨v1, k1⟩ => ?_)
  rw [e] at v1 k1
  have K1 : Kv lR [OV] W m m1 := k.trans k1 (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h) fun i ⟨s, h1, h2⟩ =>
    hW i ⟨s, List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hrw, h1⟩, h2⟩
  refine T.mono (hnx r hrw m1 K1 ((k1.g _ (by decide)).trans x)) fun m2 ⟨x2, z2, k2⟩ => ⟨⟨by omega, x2, ?_, ?_⟩, z2.trans (by omega)⟩
  · rw [List.range_succ, List.flatMap_append, evs_app, outV_append]
    have w2 : m2.w = m1.w := funext fun i => k2.w i id
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ⟨v1.ok, fun n hn h8 => by rw [sl_congr w2]; exact v1.le n hn h8, fun n hn => by rw [sl_congr w2]; exact v1.el n hn⟩
  · exact K1.trans k2 (by decide) (by simp) fun _ h => absurd h id

omit H in
/-- Code run as a function that keeps `x30` and `x19` in `v31`, which the code leaves alone. -/
theorem fn31_ok {name : String} {c : Prog isa} {m : M} {Q : M → Prop} {W : Nat → Prop}
    (hQ : ∀ m₁ m₂ : M, m₂.w = m₁.w → Q m₁ → Q m₂)
    (hc : ∀ n : M, n.w = m.w → n.g .x0 = m.g .x0 → n.g .x1 = m.g .x1 → T b c n fun m' => Q m' ∧ Kv lR [.v19, OV] W n m') :
    T b (fn31 name c) m fun m' => Q m' ∧ Kv stepR [.v19, .v31, OV] W m m' := by
  refine T.call fun n gn vn wn => ?_
  refine T.seq (T.cons (VG.Proof.Fe58.AArch64.ins_ex (by decide)) (T.cons (VG.Proof.Fe58.AArch64.ins_ex (by decide)) (T.nil ?_)))
  have k1 := (VG.Proof.Fe58.AArch64.kv_setV n .v31 (setLane (n.v .v31) 64 0 (n.g .x30))).trans
    (VG.Proof.Fe58.AArch64.kv_setV (n.setV .v31 (setLane (n.v .v31) 64 0 (n.g .x30))) .v31 (setLane ((n.setV .v31 (setLane (n.v .v31) 64 0 (n.g .x30))).v .v31) 64 1 (n.g .x19)))
    (by simp) (fun _ h => h) fun _ h => h
  have l0 : ∀ m1, (n.setV .v31 (setLane (n.v .v31) 64 0 (n.g .x30))).setV .v31 (setLane ((n.setV .v31 (setLane (n.v .v31) 64 0 (n.g .x30))).v .v31) 64 1 (n.g .x19)) = m1 →
      (m1.v .v31).extractLsb' (64 * 0) 64 = n.g .x30 ∧ (m1.v .v31).extractLsb' (64 * 1) 64 = n.g .x19 := fun m1 e => by
    rw [← e]
    simp only [M.setV, ite_true]
    rw [extract_setLane64 _ _ (by decide) (by decide), extract_setLane64 _ _ (by decide) (by decide), extract_setLane64 _ _ (by decide) (by decide)]
    exact ⟨rfl, rfl⟩
  generalize hm1 : (n.setV .v31 (setLane (n.v .v31) 64 0 (n.g .x30))).setV .v31 (setLane ((n.setV .v31 (setLane (n.v .v31) 64 0 (n.g .x30))).v .v31) 64 1 (n.g .x19)) = m1 at k1
  obtain ⟨l0, l1⟩ := l0 m1 hm1
  have w1 : m1.w = m.w := (funext fun i => k1.w i id).trans wn
  change T b _ ((n.setV .v31 (setLane (n.v .v31) 64 0 (n.g .x30))).setV .v31 (setLane ((n.setV .v31 (setLane (n.v .v31) 64 0 (n.g .x30))).v .v31) 64 1 (n.g .x19))) _
  rw [hm1]
  refine T.seq (T.mono (hc m1 w1 ((k1.g _ (by simp)).trans (gn _ (by decide) (by decide) (by decide))) ((k1.g _ (by simp)).trans (gn _ (by decide) (by decide) (by decide)))) fun m2 ⟨q2, k2⟩ => ?_)
  refine T.run (m' := (m2.set .x30 ((m2.v .v31).extractLsb' (64 * 0) 64)).set .x19 ((m2.v .v31).extractLsb' (64 * 1) 64)) rfl ⟨?_, hQ m2 _ rfl q2, ?_⟩
  · show (m2.v .v31).extractLsb' (64 * 0) 64 = n.g .x30
    rw [k2.v _ (by decide)]
    exact l0
  · refine ⟨fun r hr => ?_, fun r hr => ?_, fun i hi => (k2.w i hi).trans (congrFun w1 i)⟩
    · have r30 : r ≠ .x30 := fun e => hr (by rw [e]; decide)
      by_cases e : r = .x19
      · subst e
        show (m2.v .v31).extractLsb' (64 * 1) 64 = _
        rw [k2.v _ (by decide), l1]
        exact gn _ (by decide) (by decide) (by decide)
      · simp only [M.set, e, r30, ite_false]
        rw [k2.g r fun c => (List.mem_cons.mp c).elim e hr, k1.g r (by simp)]
        exact gn r r30 (fun e => hr (by rw [e]; decide)) fun e => hr (by rw [e]; decide)
    · show m2.v r = m.v r
      rw [k2.v r fun c => hr ((by decide : ∀ r ∈ [VReg.v19, OV], r ∈ [VReg.v19, .v31, OV]) r c), k1.v r fun c => hr (by rw [List.mem_singleton.mp c]; decide), vn]

/-- What the table's first sums need of the point, before `preS`. -/
structure Hd (P : Point C) (m : M) (E : Nat → Fe C) : Prop where
  j : InvJ C (E 0) (E 1) (E 2) P
  x : E 14 * E 13 = E 0
  r : E 13 = ev C.p m 13

omit H in
theorem Pt.w {P : Point C} {m n : M} (t : Pt P m) (h : n.w = m.w) : Pt P n := by
  obtain ⟨x, y, hP, hx, hy⟩ := t.e
  exact ⟨fun k hk h8 => by rw [sl_congr h]; exact t.bd k hk h8, by rw [ev_w (sl_congr h)]; exact t.nz,
    x, y, hP, by rw [ev_w (sl_congr h), ev_w (sl_congr h)]; exact hx, by rw [ev_w (sl_congr h), ev_w (sl_congr h)]; exact hy⟩

omit H in
/-- The number of bytes to the last entry, in `x1`. -/
theorem wx_ok {w : Nat} (hw : w ≤ 15) {c : Prog isa} {m : M} {Q : M → Prop}
    (h : ∀ m1 : M, Kv [.x1] [] nW m m1 → m1.g .x1 = BitVec.ofNat 64 (96 * w) → T b c m1 Q) :
    T b (.seq (.block [.movz .x .x1 (BitVec.ofNat 16 (96 * w)) 0]) c) m Q := by
  refine T.seq (T.cons rfl (T.nil (h _ ((VG.Proof.Fe58.AArch64.kp_set _ _ _).kv []) ?_)))
  show (BitVec.ofNat 16 (96 * w)).setWidth 64 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit H in
theorem sub_zero_iff {x y : Nat} (hx : x < 2 ^ 12) (hy : y < 2 ^ 12) : (b.base + BitVec.ofNat 64 x) - (b.base + BitVec.ofNat 64 y) = 0 ↔ x = y := by
  constructor
  · intro h
    have e : BitVec.ofNat 64 x = BitVec.ofNat 64 y := (BitVec.add_right_inj b.base).mp (by
      have := congrArg (· + (b.base + BitVec.ofNat 64 y)) h
      simpa [BitVec.sub_add_cancel] using this)
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega
  · rintro rfl
    exact BitVec.sub_self _

/-- The table's sums, `-3 P` to `-(2 w + 1) P`, the last one's `Z` in slot 2 and in slot 12 that times `Z₀²`, for the point's `Z₀` in
slot 13. -/
theorem tfwdW_ok {w : Nat} (hT : TOk w) (hb : 6 * tB w ≤ b.n) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) {m : M} (h0 : m.g .x0 = b.base) (t : Pt P m) :
    T b (tfwdW w) m fun m' => ∃ f, FwdW w (negPt P) f m' ∧ sl m' 12 < p ∧ ev C.p m' 12 = f * ev C.p m 13 * ev C.p m 13 ∧ sl m' 2 ≤ p ∧
      ev C.p m' 2 = f ∧ Kv stepR [.v19, .v31, OV] (tfWW w) m m' := by
  have hle := hT.le
  have hge := hT.ge
  have fw (ss : List Step) (h : ∀ s ∈ ss, s ∈ preS ++ dblS ++ fwdS w) :
      ss.all (fun s => s.o < 13 || (decide (17 ≤ s.o) && decide (s.o < 34 + 2 * w))) = true :=
    List.all_eq_true.mpr fun s hs => List.all_eq_true.mp hT.fwr s (h s hs)
  refine wx_ok hle fun ma ka xa => ?_
  have wa : ma.w = m.w := funext fun i => ka.w i id
  refine T.mono (fn31_ok (W := tfWW w) (Q := fun m' => ∃ f, FwdW w (negPt P) f m' ∧ sl m' 12 < p ∧ ev C.p m' 12 = f * ev C.p m 13 * ev C.p m 13 ∧
      sl m' 2 ≤ p ∧ ev C.p m' 2 = f)
    (fun m₁ m₂ e ⟨f, a, l, q, l2, q2⟩ => ⟨f, ⟨fun n hn h8 => by rw [sl_congr e]; exact a.bd n hn h8, a.nz, a.ch.congr fun n _ _ => ev_w (sl_congr e)⟩,
      by rw [sl_congr e]; exact l, (ev_w (sl_congr e)).trans q, by rw [sl_congr e]; exact l2, (ev_w (sl_congr e)).trans q2⟩)
    fun n wn xn yn => ?_) fun m' ⟨⟨f, a, l, q, l2, q2⟩, k⟩ => ⟨f, a, l, q, l2, q2,
      (ka.mono' (rs' := stepR) (W' := tfWW w) (by decide) fun _ h => absurd h id).mono (vs' := [.v19, .v31, OV]) (by simp) |>.trans k
      (fun _ h => h) (fun _ h => h) fun _ h => h⟩
  have hn0 : n.g .x0 = b := xn.trans ((ka.g _ (by decide)).trans h0)
  have hn1 : n.g .x1 = BitVec.ofNat 64 (96 * w) := yn.trans xa
  -- The last entry's address.
  refine T.seq (T.cons (m' := n.set .x1 (b.base + BitVec.ofNat 64 (96 * w))) (by simp only [ex]; rw [hn0, hn1, BitVec.add_comm]) (T.cons (VG.Proof.Fe58.AArch64.ins_ex (by decide)) (T.nil ?_)))
  generalize hmb : (n.set .x1 (b.base + BitVec.ofNat 64 (96 * w))).setV .v19 (setLane ((n.set .x1 (b.base + BitVec.ofNat 64 (96 * w))).v .v19) 64 0 ((n.set .x1 (b.base + BitVec.ofNat 64 (96 * w))).g .x1)) = mb
  have lb : (mb.v .v19).extractLsb' (64 * 0) 64 = b.base + BitVec.ofNat 64 (96 * w) := by
    rw [← hmb]
    simp only [M.setV, ite_true]
    rw [extract_setLane64 _ _ (by decide) (by decide), ite_eq_left rfl]
    simp only [M.set, ite_true]
  have kb : Kv lR [.v19, OV] (tfWW w) n mb := by
    rw [← hmb]
    exact ((((VG.Proof.Fe58.AArch64.kp_set n .x1 _).kv []).mono' (rs' := lR) (W' := tfWW w) (by decide) fun _ h => absurd h id).mono (vs' := [.v19, OV]) (by simp)).trans
      (VG.Proof.Fe58.AArch64.kv_setV _ _ _) (by simp) (by decide) fun _ h => absurd h id
  have wb : mb.w = m.w := by rw [← hmb]; exact wn.trans wa
  have b0 : mb.g .x0 = b := (kb.g _ (by decide)).trans hn0
  clear hmb
  have tb := t.w wb
  -- The point, the steps before its doubling, the doubling, and the halving of its `2 Y`.
  refine T.seq (T.mono (start_ok H b0 tb) fun m1 ⟨b1, j1, _, x1, k1⟩ => ?_)
  have x1' := (k1.g _ (by decide)).trans b0
  refine T.seq (T.mono (steps_fe H hb preS (V := [0, 1, 2, 13, 14]) x1' b1 hT.pok) fun m2 ⟨b2, e2, k2⟩ => ?_)
  have x2 := (k2.g _ (by decide)).trans x1'
  refine T.seq (T.mono (dbl1_ok H.p (half_ok H) x2 b2 hT.dok) fun m3 ⟨b3, e3, k3⟩ => ?_)
  have x3 := (k3.g _ (by decide)).trans x2
  have s1 (k : Nat) (h : 3 ≤ k) (h8 : k ≠ 8) : sl m1 k = sl mb k := sl_w h8 fun i h1 h2 => k1.w i (by simp only [blw]; omega)
  have a : Hd P m (ev C.p m1) := ⟨j1, by rw [x1, ev_w (s1 14 (by decide) (by decide)), ev_w (s1 13 (by decide) (by decide))],
    (ev_w (s1 13 (by decide) (by decide))).trans (ev_w (sl_congr wb))⟩
  have v3 : Sv (evs (hf C) (evs (hf C) (ev C.p m1) preS) dblS) V0 m3 := by
    refine ⟨by decide, fun k hk => b3 k (hT.dv k hk), fun k hk => ?_⟩
    have hd := hT.dv k hk
    show ev C.p m3 k = _
    rw [e3 k hd]
    exact evs_congr (V := V1) ((Bool.and_eq_true _ _).mp hT.dok).2 e2 k (List.mem_filter.mp hd).1
  have fok := ((Bool.and_eq_true _ _).mp hT.fok).2
  rw [okSs_append, okSs_append, Bool.and_eq_true, Bool.and_eq_true] at fok
  obtain ⟨⟨f1, f2⟩, f3⟩ := fok
  have K3 : Kv lR [.v19, OV] (tfWW w) n m3 := by
    have c1 := kb.trans k1 (fun _ h => List.mem_cons_of_mem _ h) (by decide) (fun i h => by simp only [blw] at h; simp only [tfWW]; omega)
    have c2 := c1.trans k2 (fun _ h => List.mem_cons_of_mem _ h) (by decide)
      (wrSs_tf (fw preS fun s hs => List.mem_append_left _ (List.mem_append_left _ hs)))
    exact c2.trans k3 (fun _ h => List.mem_cons_of_mem _ h) (by decide) (fun i h => by simp only [tfWW]; omega)
  have L3 : (m3.v .v19).extractLsb' (64 * 0) 64 = b.base + BitVec.ofNat 64 (96 * w) := by rw [k3.v _ (by decide), k2.v _ (by decide), k1.v _ (by decide)]; exact lb
  refine T.seq (T.mono (steps_ok H.p (half_ok H) hb ([⟨.half, 1, 1, 0⟩] : List Step) (L := []) x3 v3 (fun _ h => absurd h (by simp)) f1) fun m4 ⟨v4, _, k4⟩ => ?_)
  have K4 := K3.trans k4 (fun _ h => List.mem_cons_of_mem _ h) (by decide)
    (wrSs_tf (fw _ fun s hs => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hs))))
  have h40 := (K4.g .x0 (by decide)).trans hn0
  refine T.seq (T.cons (m' := m4.set .x19 b.base) (by simp only [ex, show 0 < 4096 by decide, ite_true]; rw [h40, BitVec.add_zero]) (T.nil ?_))
  have k5 := (VG.Proof.Fe58.AArch64.kp_set m4 .x19 b.base).kv []
  have x5 : (m4.set .x19 b.base).g .x19 = b.base + BitVec.ofNat 64 (96 * 0) := by
    simp only [M.set, ite_true]; exact (BitVec.add_zero b.base).symm
  have v5 : Sv (evs (hf C) (evs (hf C) (evs (hf C) (ev C.p m1) preS) dblS) ([⟨.half, 1, 1, 0⟩] : List Step)) (outV V0 ([⟨.half, 1, 1, 0⟩] : List Step)) (m4.set .x19 b.base) :=
    ⟨v4.ok, v4.le, v4.el⟩
  generalize m4.set .x19 b = m5 at k5 x5 v5
  have K5 := K4.trans k5 (by decide) (by simp) (fun _ h => absurd h id)
  have L5 : (m5.v .v19).extractLsb' (64 * 0) 64 = b.base + BitVec.ofNat 64 (96 * w) := by rw [k5.v _ (by simp), k4.v _ (by decide)]; exact L3
  -- The sums.
  refine T.seq (T.mono (lloop_ok H hb (ss := zadduL) (F := zadduS) (ix := fun k => k) (W := tfWW w) hge (fun k hk => by omega) (fun _ _ => rfl) ((K5.g _ (by decide)).trans hn0) x5 v5 f2
    (wrSs_tf (fw _ fun s hs => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hs))))
    fun k hk m' k' x' => ?_) fun m6 ⟨v6, k6⟩ => ?_)
  · have l' : (m'.v .v19).extractLsb' (64 * 0) 64 = b.base + BitVec.ofNat 64 (96 * w) := by rw [k'.v _ (by decide)]; exact L5
    refine T.run (m' := ((m'.set .x19 (b.base + BitVec.ofNat 64 (96 * (k + 1)))).set .x16 ((b.base + BitVec.ofNat 64 (96 * w)) - (b.base + BitVec.ofNat 64 (96 * (k + 1)))))) ?_ ⟨rfl, ?_, ?_⟩
    · have e : b.base + BitVec.ofNat 64 (96 * k) + BitVec.ofNat 64 96 = b.base + BitVec.ofNat 64 (96 * (k + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
      simp only [run, ex, show 96 < 4096 by decide, show 0 < 2 by decide, ite_true, Option.bind_some, x', e]
      rw [show (m'.set .x19 (b.base + BitVec.ofNat 64 (96 * (k + 1)))).v .v19 = m'.v .v19 from rfl, l', set_set]
      rfl
    · refine (sub_zero_iff (by omega) (by omega)).trans ⟨fun h => by omega, fun h => by omega⟩
    · exact ((VG.Proof.Fe58.AArch64.kp_set m' .x19 _).kv []).mono' (rs' := [.x16, .x19]) (by decide) (fun _ h => h) |>.trans ((VG.Proof.Fe58.AArch64.kp_set _ .x16 _).kv []) (by decide) (by simp) fun _ h => h
  -- The last `Z`.
  have K6 := K5.trans k6 (fun _ h => h) (by decide) fun _ h => h
  rw [← outV_append] at v6
  refine T.mono (steps_ok H.p (half_ok H) hb [⟨.mul, 12, 2, 13⟩, ⟨.mul, 12, 12, 13⟩] (L := []) ((K6.g _ (by decide)).trans hn0) v6 (fun _ h => absurd h (by simp)) f3) fun m7 ⟨v7, l7, k7⟩ => ?_
  have k13 : (preS ++ dblS ++ ([⟨.half, 1, 1, 0⟩] : List Step) ++ (List.range w).flatMap zadduS).all (fun s => s.o != 13) = true :=
    List.all_eq_true.mpr fun s hs => List.all_eq_true.mp hT.k13 s (by
      rcases List.mem_append.mp hs with hs | hs
      · rcases List.mem_append.mp hs with hs | hs
        · exact List.mem_append_left _ hs
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hs))
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hs)))
  have q1 : evs (hf C) (ev C.p m1) (preS ++ dblS ++ ([⟨.half, 1, 1, 0⟩] : List Step) ++ (List.range w).flatMap zadduS) 13 = ev C.p m 13 := (evs_keep k13).trans a.r
  rw [evs_app, evs_app, evs_app] at q1
  have hn0' : negPt P ≠ .infinity := fun e => hP0 (by rw [← negPt_negPt P, e]; rfl)
  have c := (CoZ.first H hP hP0 (half_ok H) (E := ev C.p m1) a.j a.x).iter H (onCurve_negPt hP) hn0' (h := hf C) (i := w) hle
  generalize evs (hf C) (evs (hf C) (evs (hf C) (evs (hf C) (ev C.p m1) preS) dblS) ([⟨.half, 1, 1, 0⟩] : List Step)) ((List.range w).flatMap zadduS) = E at *
  rw [← outV_append] at v7
  have fo (n : Nat) (h : n ∈ 2 :: 12 :: 13 :: tVW w) := v7.el n (hT.fout n h)
  have e2 : ev C.p m7 2 = E 2 := (fo 2 List.mem_cons_self).trans (by simp only [evs, evS, upd, Nat.reduceEqDiff, ite_false])
  refine ⟨⟨E 2, ⟨fun n hn h8 => v7.le n (hT.fout n (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))) h8, c.nz,
    c.ch.congr fun n h1 h2 => ?_⟩, (l7 12 (by decide)).2, ?_, v7.le 2 (hT.fout 2 List.mem_cons_self) (by decide), e2⟩, K6.trans k7 (fun _ h => List.mem_cons_of_mem _ h) (by decide)
      (wrSs_tf (fw _ fun s hs => List.mem_append_right _ (List.mem_append_right _ hs)))⟩
  · refine (fo n (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_tVW.mpr (by omega)))))).trans ?_
    simp only [evs, evS, upd, show ¬ n = 12 by omega, ite_false]
  · refine (fo 12 (List.mem_cons_of_mem _ List.mem_cons_self)).trans ?_
    rw [← q1]
    simp only [evs, evS, upd, Nat.reduceEqDiff, ite_true, ite_false]

theorem tbackW_ok {w : Nat} (hT : TOk w) (hb : 6 * tB w ≤ b.n) {P : Point C} {f F : Fe C} {m : M} (h0 : m.g .x0 = b.base) (t : FwdW w P f m) (h12 : sl m 12 ≤ p) (hF : F ≠ 0)
    (hf : ev C.p m 12 * f = F) : T b (tbackW w) m fun m' => TbW w P F m' ∧ Kv stepR [.v19, .v31, OV] (tfWW w) m m' := by
  have hle := hT.le
  have hge := hT.ge
  refine wx_ok hle fun ma ka xa => ?_
  have wa : ma.w = m.w := funext fun i => ka.w i id
  refine T.mono (fn31_ok (W := tfWW w) (Q := fun m' => TbW w P F m')
    (fun m₁ m₂ e a => ⟨fun n hn h8 => by rw [sl_congr e]; exact a.bd n hn h8, fun i hi => by rw [ev_w (sl_congr e), ev_w (sl_congr e)]; exact a.e i hi⟩)
    fun n wn xn yn => ?_) fun m' ⟨a, k⟩ => ⟨a, (ka.mono' (rs' := stepR) (W' := tfWW w) (by decide) fun _ h => absurd h id).mono (vs' := [.v19, .v31, OV]) (by simp) |>.trans k
      (fun _ h => h) (fun _ h => h) fun _ h => h⟩
  have hn0 : n.g .x0 = b := xn.trans ((ka.g _ (by decide)).trans h0)
  have hn1 : n.g .x1 = BitVec.ofNat 64 (96 * w) := yn.trans xa
  have wm : n.w = m.w := wn.trans wa
  obtain ⟨bV, bok⟩ := (Bool.and_eq_true _ _).mp hT.bok
  rw [okSs_append, Bool.and_eq_true] at bok
  obtain ⟨f1, f2⟩ := bok
  have bwr := hT.bwr
  rw [List.all_append, Bool.and_eq_true] at bwr
  refine T.seq (T.cons (m' := n.set .x19 (b.base + BitVec.ofNat 64 (96 * w))) (by simp only [ex]; rw [hn0, hn1, BitVec.add_comm]) (T.nil ?_))
  have k1 := (VG.Proof.Fe58.AArch64.kp_set n .x19 (b.base + BitVec.ofNat 64 (96 * w))).kv []
  have x1 : (n.set .x19 (b.base + BitVec.ofNat 64 (96 * w))).g .x19 = b.base + BitVec.ofNat 64 (96 * (w - 0)) := by simp only [M.set, ite_true, Nat.sub_zero]
  have v1 : Sv (ev C.p m) (12 :: tVW w) (n.set .x19 (b.base + BitVec.ofNat 64 (96 * w))) := by
    have e (k : Nat) : sl (n.set .x19 (b.base + BitVec.ofNat 64 (96 * w))) k = sl m k := sl_congr wm
    refine ⟨fun k hk => by have := List.all_eq_true.mp bV k hk; simp only [okV, Bool.or_eq_true, beq_iff_eq] at this; exact this, fun k hk h8 => ?_,
      fun k _ => congrArg _ (e k)⟩
    rw [e]
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h12
    · exact t.bd k hk h8
  generalize n.set .x19 (b.base + BitVec.ofNat 64 (96 * w)) = m1 at k1 x1 v1
  have K1 : Kv lR [.v19, OV] (tfWW w) n m1 := (k1.mono' (by decide) fun _ h => absurd h id).mono (by simp)
  refine T.seq (T.mono (lloop_ok H hb (ss := affL) (F := fun i => affS (w - i) ++ ([⟨.mul, 12, 12, 16 + w - i⟩] : List Step)) (ix := fun k => w - k) (W := tfWW w) hge (fun k hk => by omega)
    (fun k hk => by rw [show 16 + w - k = 16 + (w - k) by omega]; rfl) ((K1.g _ (by decide)).trans hn0) x1 v1 f1 (wrSs_tf bwr.1) fun k hk m' k' x' => ?_) fun m2 ⟨v2, k2⟩ => ?_)
  · have o' : m'.g .x0 = b := (k'.g _ (by decide)).trans ((K1.g _ (by decide)).trans hn0)
    refine T.run (m' := ((m'.set .x19 (b.base + BitVec.ofNat 64 (96 * (w - (k + 1))))).set .x16 ((b.base + BitVec.ofNat 64 (96 * (w - (k + 1)))) - (b.base + BitVec.ofNat 64 0)))) ?_ ⟨rfl, ?_, ?_⟩
    · have e : b.base + BitVec.ofNat 64 (96 * (w - k)) - BitVec.ofNat 64 96 = b.base + BitVec.ofNat 64 (96 * (w - (k + 1))) := by
        rw [show 96 * (w - k) = 96 * (w - (k + 1)) + 96 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
      simp only [run, ex, show 96 < 4096 by decide, ite_true, Option.bind_some, x', e]
      rw [show (m'.set .x19 (b.base + BitVec.ofNat 64 (96 * (w - (k + 1))))).g .x0 = m'.g .x0 from rfl, o', BitVec.add_zero]
      rfl
    · refine (sub_zero_iff (by omega) (by omega)).trans ⟨fun h => by omega, fun h => by omega⟩
    · exact ((VG.Proof.Fe58.AArch64.kp_set m' .x19 _).kv []).mono' (rs' := [.x16, .x19]) (by decide) (fun _ h => h) |>.trans ((VG.Proof.Fe58.AArch64.kp_set _ .x16 _).kv []) (by decide) (by simp) fun _ h => h
  have K2 := K1.trans k2 (fun _ h => h) (by decide) fun _ h => h
  refine T.mono (steps_ok H.p (half_ok H) hb (affS 0) (L := []) ((K2.g _ (by decide)).trans hn0) v2 (fun _ h => absurd h (by simp)) f2) fun m3 ⟨v3, _, k3⟩ => ⟨?_, K2.trans k3 (fun _ h => List.mem_cons_of_mem _ h) (by decide) (wrSs_tf bwr.2)⟩
  rw [← outV_append] at v3
  refine ⟨fun n hn => v3.le n (hT.bout n hn), fun i hi => ?_⟩
  have a := Aff.iter H.law hle (half_ok H) hF (P := P) (E := ev C.p m) ⟨⟨f, hf, t.ch⟩, fun i h1 h2 => absurd h1 (by omega)⟩ (i := w) (Nat.le_refl w)
  rw [Nat.sub_self] at a
  have m1' (n : Nat) (h1 : 32 ≤ n) (h2 : n < 34 + 2 * w) := v3.el n (hT.bout n (mem_tVW.mpr (.inr ⟨h1, h2⟩)))
  rw [show ev C.p m3 (32 + 2 * i) = _ from m1' _ (by omega) (by omega), show ev C.p m3 (33 + 2 * i) = _ from m1' _ (by omega) (by omega)]
  generalize evs (VG.Proof.P384.AArch64.hf C) (ev C.p m) ((List.range w).flatMap (fun i => affS (w - i) ++ ([⟨.mul, 12, 12, 16 + w - i⟩] : List Step))) = E at a
  by_cases h : i = 0
  · subst h
    obtain ⟨f', hf', c⟩ := a.f
    exact aff_e H.law (half_ok H) (by decide) hF hf' c
  · obtain ⟨-, -, en⟩ := affS_ev (h := VG.Proof.P384.AArch64.hf C) E (i := 0) (by decide)
    rw [en _ (by omega) (by omega) (by omega), en _ (by omega) (by omega) (by omega)]
    exact a.e i (by omega) (by omega)

/-- The table of eight entries, back in affine coordinates. -/
theorem tback_ok {P : Point C} {f : Fe C} {m : M} (h0 : m.g .x0 = b.base) (t : Fwd P f m) (h12 : sl m 12 ≤ p) (hf : ev C.p m 12 * f = 1) :
    T b tback m fun m' => Tb P m' ∧ Kv stepR [.v19, .v31, OV] tfW m m' :=
  tbackW_ok H tOk7 b.six48 h0 t h12 H.law.one_ne_zero hf

/-- The words that `tableF` writes. -/
abbrev tFW : Nat → Prop := fun i => i < 84 ∨ 102 ≤ i ∧ i < 384

/-- The table of sixteen entries of `-P` over a common `Z`, which slot 13 gets. -/
theorem tableF_ok (hb : 384 ≤ b.n) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) {m : M} (h0 : m.g .x0 = b.base) (t : Pt P m) :
    T b tableF m fun m' => TbW 15 (negPt P) (ev C.p m' 13) m' ∧ sl m' 13 ≤ p ∧ ev C.p m' 13 ≠ 0 ∧ Kv stepR [.v19, .v31, OV] tFW m m' := by
  refine T.seq (T.mono (tfwdW_ok H tOk15 hb hP hP0 h0 t) fun m1 ⟨f, f1, _, _, l1, e1, k1⟩ => ?_)
  have x1 := (k1.g _ (by decide)).trans h0
  refine T.seq (T.app (T.mono (cp_ok x1 (n := 2) (o := 13) (by decide) (by decide)) fun m2 ⟨e2, k2⟩ =>
    T.mono (oneS_ok ((k2.g _ (by decide)).trans x1) (n := 12) (by decide) (by decide)) fun m3 ⟨e3, k3⟩ => ?_))
  have x3 := (k3.g _ (by decide)).trans ((k2.g _ (by decide)).trans x1)
  have s3 (n : Nat) (h : n ≠ 12) (h' : n ≠ 13) (h8 : n ≠ 8) : sl m3 n = sl m1 n :=
    (sl_w h8 fun i h1 h2 => k3.w i (by omega)).trans (sl_w h8 fun i h1 h2 => k2.w i (by omega))
  have t3 : sl m3 13 = sl m1 2 := (sl_w (by decide) fun i h1 h2 => k3.w i (by omega)).trans e2
  have g3 : ev C.p m3 13 = f := (ev_w t3).trans e1
  have f3 : FwdW 15 (negPt P) (ev C.p m3 13) m3 :=
    ⟨fun n hn h8 => by rw [s3 n (by have := mem_tVW.mp hn; omega) (by have := mem_tVW.mp hn; omega) h8]; exact f1.bd n hn h8, by rw [g3]; exact f1.nz,
      by rw [g3]; exact f1.ch.congr fun n h1 h2 => ev_w (s3 n (by omega) (by omega) (by omega))⟩
  have o12 : ev C.p m3 12 = 1 := by show Fin.ofNat C.p (sl m3 12) = 1; rw [e3]; rfl
  refine T.mono (tbackW_ok H tOk15 hb x3 f3 (by rw [e3]; decide) f3.nz (by rw [o12]; grind)) fun m4 ⟨t4, k4⟩ => ?_
  have s4 : sl m4 13 = sl m3 13 := sl_w (by decide) fun i h1 h2 => k4.w i fun h => by rcases h with h | h <;> omega
  rw [ev_w s4, s4, t3]
  refine ⟨t4, l1, by rw [g3]; exact f1.nz, ?_⟩
  have f1 : Kv stepR [.v19, .v31, OV] tFW m m1 := k1.mono' (fun _ h => h) fun i h => by rcases h with h | h <;> omega
  exact ((f1.trans (k2.kv []) (by decide) (by simp) fun i h => .inl (by omega)).trans (k3.kv []) (by decide) (by simp) fun i h => .inl (by omega)).trans k4
    (fun _ h => h) (fun _ h => h) fun _ h => by rcases h with h | h <;> omega

/-! ## The loop -/

abbrev lpV : List VReg := selV ++ [.v24, .v30, .v31, OV]
abbrev pkW : Nat → Prop := fun i => 60 ≤ i ∧ i < 78 ∨ i = 96
/-- What the loop writes: the slots below 13, and the digits' low word. -/
abbrev lpW : Nat → Prop := fun i => i < 78 ∨ i = 96

omit H in
theorem wv_at {w w' : Nat → BitVec 64} : ∀ {k u u' : Nat}, (∀ i < k, w' (u' + i) = w (u + i)) → wv w' u' k = wv w u k
  | 0, _, _, _ => rfl
  | k + 1, u, u', h => by
    rw [wv, wv, show w' u' = w u from h 0 (by omega), wv_at (w := w) (u := u + 1) fun i hi => by rw [show u' + 1 + i = u' + (i + 1) by omega, show u + 1 + i = u + (i + 1) by omega]; exact h _ (by omega)]

theorem neg_ev {y : Nat} (hy : y ≤ p) : Fin.ofNat C.p (p - y) = - Fin.ofNat C.p y := by
  have e : Fin.ofNat C.p (p - y) + Fin.ofNat C.p y = 0 := by
    rw [← fa, Nat.sub_add_cancel hy]
    refine Fin.ext ?_
    show p % C.p = 0 % C.p
    rw [H.p, Nat.mod_self, Nat.zero_mod]
  grind

/-- The next digit's entry in slots 10 and 11. -/
structure Pick (b : Area) (C : Curve) (m m' : M) : Prop where
  ln0 : m'.ln 0 = m.ln 0
  ln1 : m'.ln 1 = m.ln 1
  bd : Bd [10, 11] m'
  x : ev C.p m' 10 = ev C.p m (32 + 2 * OddWin.ix (sv m / 2 ^ 443))
  y : ev C.p m' 11 = if 16 ≤ sv m / 2 ^ 443 then ev C.p m (33 + 2 * OddWin.ix (sv m / 2 ^ 443)) else - ev C.p m (33 + 2 * OddWin.ix (sv m / 2 ^ 443))
  k : sv m' + sv m / 2 ^ 443 * 2 ^ 448 = sv m * 32
  fr : Kv stepR lpV pkW m m'

theorem entry_ok {m : M} (h0 : m.g .x0 = b.base) (hb : 384 ≤ b.n) (hB : Bd (tVW 15) m) : T b nextEntry m (Pick b C m) := by
  have he : sv m / 2 ^ 443 < 32 := by
    have := sv_lt m
    omega
  have hi : OddWin.ix (sv m / 2 ^ 443) < 16 := by unfold OddWin.ix; split <;> omega
  obtain ⟨m1, hm⟩ : ∃ m1 : M, (m.set .x4 (m.ln 0)).set .x5 (m.ln 1) = m1 := ⟨_, rfl⟩
  refine T.seq (T.app (T.run (m' := m1) (by rw [← hm]; rfl) ?_))
  have k1 : Kv stepR lpV pkW m m1 := by
    rw [← hm]
    exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), fun _ _ => rfl, fun _ _ => rfl⟩
  have w1 : m1.w = m.w := by rw [← hm]; rfl
  have g14 : m1.g .x4 = m.ln 0 := by rw [← hm]; rfl
  have g15 : m1.g .x5 = m.ln 1 := by rw [← hm]; rfl
  clear hm
  have sv1 : sv m1 = sv m := by unfold sv; rw [w1]
  refine T.mono (digit_ok ((k1.g _ (by decide)).trans h0)) fun m2 ⟨b2, d2, q2, k2⟩ => ?_
  rw [sv1] at b2 d2 q2
  generalize hE : sv m / 2 ^ 443 = e at he hi b2 d2
  have x2 : m2.g .x0 = b := by rw [k2.g _ (by decide), k1.g _ (by decide), h0]
  refine T.seq (T.mono (select_ok x2 hb hi d2) fun m3 ⟨a3, k3⟩ => ?_)
  have w2 (i : Nat) (h : 78 ≤ i) (h' : i ≠ 96) : m2.w i = m.w i := by rw [k2.w i (by omega), w1]
  have s10 : wv m3.w 60 6 = sl m (32 + 2 * OddWin.ix e) :=
    (wv_at (u' := 60) (u := 6 * (32 + 2 * OddWin.ix e)) fun i h => (a3 i (by omega)).trans (w2 _ (by omega) (by omega))).trans (sl6 _ (by omega)).symm
  have s11 : wv m3.w 66 6 = sl m (33 + 2 * OddWin.ix e) := (wv_at (u' := 66) (u := 6 * (33 + 2 * OddWin.ix e)) fun i h => by
    rw [show 66 + i = 60 + (6 + i) by omega, a3 _ (by omega), w2 _ (by omega) (by omega)]; congr 1; omega).trans (sl6 _ (by omega)).symm
  have l11 : sl m (33 + 2 * OddWin.ix e) ≤ p := hB _ (mem_tVW.mpr (by omega)) (by omega)
  refine T.app (T.mono (negY_ok ((k3.g _ (by decide)).trans x2) (s11 ▸ l11)) fun m4 ⟨a4, k4⟩ => ?_)
  rw [s11, k3.g _ (by decide), b2] at a4
  have h14 : m4.g .x4 = m.ln 0 := by rw [k4.g _ (by decide), k3.g _ (by decide), k2.g _ (by decide), g14]
  have h15 : m4.g .x5 = m.ln 1 := by rw [k4.g _ (by decide), k3.g _ (by decide), k2.g _ (by decide), g15]
  have k5 := kv_setV m4 .v30 (setLane (m4.v .v30) 64 0 (m4.g .x4))
  refine T.cons (VG.Proof.Fe58.AArch64.ins_ex (by decide)) (T.cons (VG.Proof.Fe58.AArch64.ins_ex (by decide)) (T.nil ?_))
  have l0 : (m4.setV .v30 (setLane (m4.v .v30) 64 0 (m4.g .x4))).ln 0 = m.ln 0 := (ln_set _ (by decide) (by decide) _).trans h14
  generalize m4.setV .v30 (setLane (m4.v .v30) 64 0 (m4.g .x4)) = m5 at *
  have k6 := kv_setV m5 .v30 (setLane (m5.v .v30) 64 1 (m5.g .x5))
  have l1 : (m5.setV .v30 (setLane (m5.v .v30) 64 1 (m5.g .x5))).ln 0 = m.ln 0 ∧ (m5.setV .v30 (setLane (m5.v .v30) 64 1 (m5.g .x5))).ln 1 = m.ln 1 :=
    ⟨(ln_set _ (by decide) (by decide) _).trans l0, (ln_set _ (by decide) (by decide) _).trans ((k5.g _ (by decide)).trans h15)⟩
  generalize m5.setV .v30 (setLane (m5.v .v30) 64 1 (m5.g .x5)) = m6 at *
  have w6 (i : Nat) : m6.w i = m4.w i := (k6.w i id).trans (k5.w i id)
  have fr : Kv stepR lpV pkW m m6 := by
    have f1 := (k1.trans k2 (by decide) (by decide) fun j hj => hj.imp (fun h => ⟨by omega, h.2⟩) id).trans k3 (by decide) (by decide) fun j hj => .inl ⟨hj.1, by omega⟩
    exact ((f1.trans (k4.kv []) (by decide) (by simp) fun j hj => .inl ⟨by omega, by omega⟩).trans k5 (by simp) (by decide) fun _ h => absurd h id).trans k6 (by simp) (by decide) fun _ h => absurd h id
  have t10 : sl m6 10 = sl m (32 + 2 * OddWin.ix e) := (sl6 _ (by decide)).trans ((wv_congr fun i h1 h2 => (w6 i).trans (k4.w i (by omega))).trans s10)
  have t11 : sl m6 11 = if 16 ≤ e then sl m (33 + 2 * OddWin.ix e) else p - sl m (33 + 2 * OddWin.ix e) := by
    rw [sl6 _ (by decide), wv_congr fun i _ _ => w6 i, a4]
    by_cases h : 16 ≤ e
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by decide)]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by decide)]
  have w36 (i : Nat) (h : 72 ≤ i ∧ i < 78 ∨ i = 96) : m6.w i = m2.w i := (w6 i).trans ((k4.w i (by omega)).trans (k3.w i (by omega)))
  refine ⟨l1.1, l1.2, fun n hn h8 => ?_, by rw [hE]; exact ev_w t10, ?_, ?_, fr⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · rw [t10]; exact hB _ (mem_tVW.mpr (by omega)) (by omega)
    · rw [t11]; split <;> omega
  · rw [hE]
    show Fin.ofNat C.p (sl m6 11) = _
    rw [t11]
    split
    · rfl
    · exact neg_ev H l11
  · rw [← q2]
    refine congrArg (· + _) ?_
    unfold sv
    rw [wv_congr fun i h1 h2 => w36 i (.inl ⟨h1, h2⟩), w36 96 (.inr rfl)]

omit H in
/-- A digit's window, on top of the scalar's bits that are left. -/
theorem win_bits {x j : Nat} (hj : 1 ≤ j) (hj' : j ≤ 77) :
    x * 2 ^ 62 * 32 ^ (77 - j) % 2 ^ 448 / 2 ^ 443 = x / 2 / 32 ^ (j - 1) % 32 ∧
      x * 2 ^ 62 * 32 ^ (77 - j) % 2 ^ 448 * 32 % 2 ^ 448 = x * 2 ^ 62 * 32 ^ (77 - (j - 1)) % 2 ^ 448 := by
  have p32 (n : Nat) : (32 : Nat) ^ n = 2 ^ (5 * n) := (Nat.pow_mul 2 5 n).symm
  constructor
  · have hA : 0 < 2 ^ 62 * 32 ^ (77 - j) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have e1 : 2 ^ 443 = 2 ^ 62 * 32 ^ (77 - j) * (2 * 32 ^ (j - 1)) := by
      rw [p32, p32, ← Nat.pow_succ', ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have e : 2 ^ 448 = 2 ^ 62 * 32 ^ (77 - j) * (2 * 32 ^ (j - 1) * 32) :=
      (by decide : (2 : Nat) ^ 448 = 2 ^ 443 * 32).trans (by rw [e1, Nat.mul_assoc (2 ^ 62 * 32 ^ (77 - j)) (2 * 32 ^ (j - 1)) 32])
    rw [e, e1, Nat.mul_assoc x, Nat.mul_comm x, Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ hA, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]
  · rw [Nat.mod_mul_mod, Nat.mul_assoc _ (32 ^ _), ← Nat.pow_succ]; congr 3; omega

/-- With `j` digits left of `K = n + e`, the accumulator in tangent coordinates over the table's `Z`, `F`, in slot 13. -/
structure LInv (b : Area) (P : Point C) (F : Fe C) (K : Nat) (V : Prop) (m₀ : M) (j : Nat) (m : M) : Prop where
  x0 : m.g .x0 = b.base
  t : TbW 15 (negPt P) F m
  z : sl m 13 ≤ p ∧ ev C.p m 13 = F ∧ F ≠ 0
  ln0 : m.ln 0 = BitVec.ofNat 64 j
  ln1 : m.ln 1 = m₀.ln 1
  bd : Bd [0, 1, 2, 3] m
  le : j ≤ 77
  a : V → TanJ C (hf C) F (ev C.p m 0) (ev C.p m 1) (ev C.p m 2) (ev C.p m 3) (ev C.p m 8) (mul (OddWin.oS 78 K j) P)
  d : V → sv m = K * 2 ^ 62 * 32 ^ (77 - j) % 2 ^ 448
  fr : Kv stepR lpV lpW m₀ m

omit H in
theorem TbW.w {w : Nat} {P : Point C} {F : Fe C} {m m' : M} (t : TbW w P F m) (h : ∀ i, 102 ≤ i → m'.w i = m.w i) : TbW w P F m' := by
  have e (n : Nat) (h1 : 17 ≤ n) : sl m' n = sl m n := sl_w (by omega) fun i h2 h3 => h i (by omega)
  refine ⟨t.bd.w fun n hn _ => e n (by have := mem_tVW.mp hn; omega), fun i hi => ?_⟩
  rw [ev_w (e _ (by omega)), ev_w (e _ (by omega))]; exact t.e i hi

omit H in
theorem Tb.w {P : Point C} {m m' : M} (t : Tb P m) (h : ∀ i, 78 ≤ i → m'.w i = m.w i) : Tb P m' := TbW.w t fun i hi => h i (by omega)

/-- One doubling of the accumulator in tangent coordinates: its negative's double. -/
theorem dblT_ok {F : Fe C} {m : M} (h0 : m.g .x0 = b.base) (hB : Bd [0, 1, 2, 3] m) {V : Prop} {Q : Point C} (hQ : onCurve C Q = true)
    (h : V → TanJ C (hf C) F (ev C.p m 0) (ev C.p m 1) (ev C.p m 2) (ev C.p m 3) (ev C.p m 8) Q) :
    T b dbl1 m fun m' => Bd [0, 1, 2, 3] m' ∧ (V → TanJ C (hf C) F (ev C.p m' 0) (ev C.p m' 1) (ev C.p m' 2) (ev C.p m' 3) (ev C.p m' 8) (negPt (Spec.Weierstrass.add Q Q))) ∧
      Kv stepR [.v31, OV] (blw 72) m m' :=
  T.mono (dbl1_ok H.p (half_ok H) (V := [0, 1, 2, 3, 8]) h0 (fun n hn h8 => hB n (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega) h8) (by decide))
    fun m' ⟨b1, e1, k1⟩ => ⟨fun n hn => b1 n ((by decide : ∀ n ∈ [0, 1, 2, 3], n ∈ dblV [0, 1, 2, 3, 8]) n hn), fun hv => by
      rw [e1 0 (by decide), e1 1 (by decide), e1 2 (by decide), e1 3 (by decide), e1 8 (by decide)]
      exact dblS_tan H.law H.am3 (half_ok H) hQ (h hv), (Kv.refl stepR [.v31, OV] (blw 72) m).trans k1 (fun _ h => h) (by decide) fun _ h => h⟩

theorem ndbl_pos {P : Point C} (hP : onCurve C P = true) (k : Nat) : negPt (Spec.Weierstrass.add (mul k P) (mul k P)) = negPt (mul (2 * k) P) := by
  rw [H.law.add_mul_mul hP, Nat.two_mul]

theorem ndbl_neg {P : Point C} (hP : onCurve C P = true) (k : Nat) :
    negPt (Spec.Weierstrass.add (negPt (mul k P)) (negPt (mul k P))) = mul (2 * k) P := by
  rw [← H.law.neg_add (H.law.onCurve_mul hP k) (H.law.onCurve_mul hP k), negPt_negPt, H.law.add_mul_mul hP, Nat.two_mul]

omit H in
/-- The entry of a digit, from the table of `-P` with `y` doubled: the negative of the digit's multiple. -/
theorem ent_neg (hC : Law C) {P : Point C} (hP : onCurve C P = true) {J k j : Nat} {x y y' F : Fe C} (hy : y' = if 16 ≤ OddWin.oe J k j then y else -y)
    (h : InvJ C x (hf C * y) F (mul (2 * OddWin.ix (OddWin.oe J k j) + 1) (negPt P))) : InvJ C x (hf C * y') F (negPt (OddWin.oddPt C P J k j)) := by
  have hlt := OddWin.oe_lt J k j
  rw [hC.mul_negPt hP] at h
  unfold OddWin.oddPt
  unfold OddWin.ix at h
  generalize OddWin.oe J k j = v at *
  by_cases hv : 16 ≤ v
  · rw [ite_eq_left hv] at hy ⊢
    rw [ite_eq_left hv, show 2 * (v - 16) + 1 = 2 * v - 31 by omega] at h
    rw [hy]; exact h
  · rw [ite_eq_right hv] at hy ⊢
    rw [ite_eq_right hv, show 2 * (15 - v) + 1 = 31 - 2 * v by omega] at h
    rw [hy, negPt_negPt, show hf C * -y = -(hf C * y) by grind]
    have := h.negY
    rwa [negPt_negPt] at this

theorem lbody_ok (hb : 384 ≤ b.n) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) {F : Fe C} {e : Nat} {V : Prop} (he : V → e % 2 = 0 ∧ 1 ≤ e ∧ e < C.n) {m₀ m : M} {j : Nat}
    (I : LInv b P F (C.n + e) V m₀ (j + 1) m) : T b body m fun m' => LInv b P F (C.n + e) V m₀ j m' ∧ (m'.g .x16 = 0 ↔ j = 0) := by
  have hj := I.le
  have hM (k : Nat) := H.law.onCurve_mul hP k
  have hN (k : Nat) := onCurve_negPt (hM k)
  obtain ⟨s, hs⟩ : ∃ s, OddWin.oS 78 (C.n + e) (j + 1) = s := ⟨_, rfl⟩
  have a0 : V → TanJ C (hf C) F (ev C.p m 0) (ev C.p m 1) (ev C.p m 2) (ev C.p m 3) (ev C.p m 8) (mul s P) := by rw [← hs]; exact I.a
  refine T.seq (T.mono (dblT_ok H I.x0 I.bd (hM s) a0) fun m1 ⟨b1, a1, k1⟩ => ?_)
  rw [ndbl_pos H hP] at a1
  refine T.seq (T.mono (dblT_ok H ((k1.g _ (by decide)).trans I.x0) b1 (hN _) a1) fun m2 ⟨b2, a2, k2⟩ => ?_)
  rw [ndbl_neg H hP] at a2
  have k2 := k1.trans k2 (fun _ h => h) (fun _ h => h) fun _ h => h
  refine T.seq (T.mono (dblT_ok H ((k2.g _ (by decide)).trans I.x0) b2 (hM _) a2) fun m3 ⟨b3, a3, k3⟩ => ?_)
  rw [ndbl_pos H hP] at a3
  have k3 := k2.trans k3 (fun _ h => h) (fun _ h => h) fun _ h => h
  refine T.seq (T.mono (dblT_ok H ((k3.g _ (by decide)).trans I.x0) b3 (hN _) a3) fun m4 ⟨b4, a4, k4⟩ => ?_)
  rw [ndbl_neg H hP] at a4
  have k4 := k3.trans k4 (fun _ h => h) (fun _ h => h) fun _ h => h
  refine T.seq (T.mono (dblT_ok H ((k4.g _ (by decide)).trans I.x0) b4 (hM _) a4) fun m5 ⟨b5, a5, k5⟩ => ?_)
  rw [ndbl_pos H hP, show 2 * (2 * (2 * (2 * (2 * s)))) = 32 * s by omega] at a5
  have kd := k4.trans k5 (fun _ h => h) (fun _ h => h) fun _ h => h
  have x5 := (kd.g _ (by decide)).trans I.x0
  have sv5 : sv m5 = sv m := by
    unfold sv
    rw [wv_congr fun i h1 h2 => kd.w i (by simp only [blw]; omega), kd.w 96 (by simp only [blw]; omega)]
  have t5 : TbW 15 (negPt P) F m5 := I.t.w fun i hi => kd.w i (by simp only [blw]; omega)
  refine T.seq (T.mono (entry_ok H x5 hb t5.bd) fun m6 q => ?_)
  have s6 (n : Nat) (h : n < 10) (h8 : n ≠ 8) : sl m6 n = sl m5 n := sl_w h8 fun i h1 h2 => q.fr.w i (by omega)
  have e6 : ∀ n, n < 10 → ev C.p m6 n = ev C.p m5 n := fun n h => by
    by_cases h8 : n = 8
    · subst h8
      show Fin.ofNat C.p (wv m6.w 48 12) = Fin.ofNat C.p (wv m5.w 48 12)
      exact congrArg (Fin.ofNat C.p) (wv_congr fun i h1 h2 => q.fr.w i (by simp only [pkW]; omega))
    · exact ev_w (s6 n h h8)
  have x6 := (q.fr.g .x0 (by decide)).trans x5
  have B6 : Bd [0, 1, 2, 10, 11] m6 := fun n hn h8 => by
    by_cases h : n < 10
    · rw [s6 n h h8]; exact b5 n (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega) h8
    · exact q.bd n (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega) h8
  refine T.seq (T.mono (steps_fe H b.six48 (maddS 10 11) x6 B6 (by decide)) fun m7 ⟨b7, e7, k7⟩ => ?_)
  have k7 : Kv stepR [OV] (blw 60) m6 m7 := k7.mono' (fun _ h => h) (wrSs_blw (n := 10) (by decide))
  have l7 : m7.v .v30 = m6.v .v30 := k7.v _ (by decide)
  refine T.mono (VG.Proof.Fe58.AArch64.next_ok m7 (k := j) ?_ (by omega)) fun m8 ⟨n0, n1, n2, k8⟩ => ⟨?_, n2⟩
  · exact (congrArg (BitVec.extractLsb' (64 * 0) 64) l7).trans (q.ln0.trans ((congrArg (BitVec.extractLsb' (64 * 0) 64) (kd.v _ (by decide))).trans I.ln0))
  have e8 (n : Nat) (h : n ∈ [0, 1, 2, 3, 8]) : ev C.p m8 n = evs (hf C) (ev C.p m6) (maddS 10 11) n := by
    refine Eq.trans ?_ (e7 n ((by decide : ∀ n ∈ [0, 1, 2, 3, 8], n ∈ outV [0, 1, 2, 10, 11] (maddS 10 11)) n h))
    exact congrArg (Fin.ofNat C.p) (wv_congr fun i _ _ => k8.w i id)
  have fr : Kv stepR lpV lpW m m8 := by
    have f1 := ((Kv.refl stepR lpV lpW m).trans kd (fun _ h => h) (by decide) fun j hj => .inl (Nat.lt_trans hj (by decide))).trans q.fr (fun _ h => h) (fun _ h => h)
      fun _ h => h.imp And.right id
    exact (f1.trans k7 (fun _ h => h) (by decide) fun j hj => .inl (Nat.lt_trans hj (by decide))).trans k8 (by decide) (by decide) fun _ h => absurd h id
  have hq : sv m6 = sv m * 32 % 2 ^ 448 := by
    have := sv_lt m6
    have := q.k
    rw [sv5] at this
    omega
  have sv8 : sv m8 = sv m6 := by
    unfold sv
    rw [wv_congr fun i h1 h2 => k8.w i id, k8.w 96 id, wv_congr fun i h1 h2 => k7.w i (by simp only [blw]; omega), k7.w 96 (by simp only [blw]; omega)]
  have s13 : sl m8 13 = sl m 13 := sl_w (by decide) fun i h1 h2 => fr.w i (by simp only [lpW]; omega)
  refine ⟨(fr.g _ (by decide)).trans I.x0, I.t.w fun i hi => fr.w i (by simp only [lpW]; omega),
    ⟨by rw [s13]; exact I.z.1, by rw [ev_w s13]; exact I.z.2.1, I.z.2.2⟩, n0,
    n1.trans ((congrArg (BitVec.extractLsb' (64 * 1) 64) l7).trans (q.ln1.trans ((congrArg (BitVec.extractLsb' (64 * 1) 64) (kd.v _ (by decide))).trans I.ln1))),
    fun n hn h8 => ?_, by omega, fun hv => ?_, fun hv => ?_, I.fr.trans fr (fun _ h => h) (fun _ h => h) fun _ h => h⟩
  · rw [sl_w h8 fun i _ _ => k8.w i id]; exact b7 n ((by decide : ∀ n ∈ [0, 1, 2, 3], n ∈ outV [0, 1, 2, 10, 11] (maddS 10 11)) n hn) h8
  · obtain ⟨he0, he1, he2⟩ := he hv
    have hn2 := H.n2
    have hk : (C.n + e) % 2 = 1 := by omega
    have w := win_bits (x := C.n + e) (j := j + 1) (by omega) hj
    have hoe : sv m5 / 2 ^ 443 = OddWin.oe 78 (C.n + e) j := by rw [sv5, I.d hv, w.1, OddWin.oe_bits hk (by omega)]; rfl
    have px := q.x
    have py := q.y
    rw [hoe] at px py
    have hix : OddWin.ix (OddWin.oe 78 (C.n + e) j) < 16 := by have := OddWin.oe_lt 78 (C.n + e) j; unfold OddWin.ix; split <;> omega
    have hE := t5.e _ hix
    rw [← px] at hE
    have hE := ent_neg H.law hP py hE
    obtain ⟨q0, q1⟩ := noexc H.law H.ord hP hP0 H.n3 H.n1 he0 he1 he2 (J := 78) (j := j) (by omega)
    rw [hs] at q0 q1
    have hW := OddWin.onCurve_oddPt H.law hP 78 (C.n + e) j
    have a6 : TanJ C (hf C) F (ev C.p m6 0) (ev C.p m6 1) (ev C.p m6 2) (ev C.p m6 3) (ev C.p m6 8) (negPt (mul (32 * s) P)) := by
      rw [e6 0 (by decide), e6 1 (by decide), e6 2 (by decide), e6 3 (by decide), e6 8 (by decide)]; exact a5 hv
    have tm := a6.madd H.law H.am3 (half_ok H) (hN _) (onCurve_negPt hW) (fun h => q0 (by rw [← negPt_negPt (mul (32 * s) P), h]; rfl))
      (fun h => q1 (by rw [← negPt_negPt (mul (32 * s) P), h, negPt_negPt])) I.z.2.2 hE
    rw [← H.law.neg_add (hM _) hW, negPt_negPt, ← hs, OddWin.win_add H.law hP hk (by omega)] at tm
    have em := maddS_ev (h := hf C) (ev C.p m6)
    have g0 : evs (hf C) (ev C.p m6) (maddS 10 11) 0 = (maddT (hf C) (ev C.p m6 0) (ev C.p m6 1) (ev C.p m6 2) (ev C.p m6 10) (ev C.p m6 11)).1 := congrArg (·.1) em
    have g1 : evs (hf C) (ev C.p m6) (maddS 10 11) 1 = (maddT (hf C) (ev C.p m6 0) (ev C.p m6 1) (ev C.p m6 2) (ev C.p m6 10) (ev C.p m6 11)).2.1 := congrArg (·.2.1) em
    have g2 : evs (hf C) (ev C.p m6) (maddS 10 11) 2 = (maddT (hf C) (ev C.p m6 0) (ev C.p m6 1) (ev C.p m6 2) (ev C.p m6 10) (ev C.p m6 11)).2.2.1 := congrArg (·.2.2.1) em
    have g3 : evs (hf C) (ev C.p m6) (maddS 10 11) 3 = (maddT (hf C) (ev C.p m6 0) (ev C.p m6 1) (ev C.p m6 2) (ev C.p m6 10) (ev C.p m6 11)).2.2.2.1 := congrArg (·.2.2.2.1) em
    have g8 : evs (hf C) (ev C.p m6) (maddS 10 11) 8 = (maddT (hf C) (ev C.p m6 0) (ev C.p m6 1) (ev C.p m6 2) (ev C.p m6 10) (ev C.p m6 11)).2.2.2.2 := congrArg (·.2.2.2.2) em
    rw [e8 0 (by decide), e8 1 (by decide), e8 2 (by decide), e8 3 (by decide), e8 8 (by decide), g0, g1, g2, g3, g8]
    exact tm
  · rw [sv8, hq, I.d hv]
    exact (win_bits (j := j + 1) (by omega) hj).2

/-- What the multiplication leaves: the result's `X`, and its `Z²`. -/
structure Mul (P : Point C) (K : Nat) (m m' : M) : Prop where
  ln1 : m'.ln 1 = m.ln 1
  r : ∃ X Y Z, ev C.p m' 0 = X ∧ ev C.p m' 1 = Z * Z ∧ sl m' 0 ≤ p ∧ sl m' 1 < p ∧ (1 ≤ K → K < C.n → InvJ C X Y Z (mul (C.n + evK C.n K) P))
  fr : Kv stepR lpV lpW m m'

theorem mult_ok (hb : 6 * 66 ≤ b.n) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) {F : Fe C} {m : M} (h0 : m.g .x0 = b.base) (t : TbW 15 (negPt P) F m)
    (hF : sl m 13 ≤ p ∧ ev C.p m 13 = F ∧ F ≠ 0) (hn : sl m 65 = C.n) :
    T b mult m (Mul P (sl m 64) m) := by
  refine T.seq (T.mono (digits_ok hb h0) fun m1 ⟨q1, k1⟩ => ?_)
  rw [← sl6 m (n := 65) (by decide), ← sl6 m (n := 64) (by decide), hn] at q1
  generalize sl m 64 = K at *
  have x1 := (k1.g .x0 (by decide)).trans h0
  have w1 (i : Nat) (h : 78 ≤ i) (h' : i ≠ 96) : m1.w i = m.w i := k1.w i (by simp only [dW]; omega)
  have s1 (n : Nat) (h : 13 ≤ n) (h' : n ≠ 16) : sl m1 n = sl m n := sl_w (by omega) fun i h1 h2 => w1 i (by omega) (by omega)
  have t1 : TbW 15 (negPt P) F m1 := t.w fun i hi => w1 i (by omega) (by omega)
  refine T.seq (T.mono (cp_ok x1 (n := 32) (o := 0) (by decide) (by decide)) fun m2 ⟨e2, k2⟩ => ?_)
  have x2 := (k2.g _ (by decide)).trans x1
  have s2 (n : Nat) (h : n ≠ 0) (h8 : n ≠ 8) : sl m2 n = sl m1 n := sl_w h8 fun i h1 h2 => k2.w i (by omega)
  have B2 : Bd [0, 13, 33] m2 := fun n hn h8 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · rw [e2, s1 32 (by decide) (by decide)]; exact t.bd 32 (mem_tVW.mpr (by omega)) (by decide)
    · rw [s2 13 (by decide) (by decide), s1 13 (by decide) (by decide)]; exact hF.1
    · rw [s2 33 (by decide) (by decide), s1 33 (by decide) (by decide)]; exact t.bd 33 (mem_tVW.mpr (by omega)) (by decide)
  refine T.seq (T.mono (steps_fe H b.six48 (tanS 13 ++ ([⟨.sub, 1, 3, 33⟩] : List Step)) x2 B2 (by decide)) fun m3 ⟨b3, e3, k3⟩ => ?_)
  have x3 := (k3.g _ (by decide)).trans x2
  refine T.seq (T.mono (oneS_ok x3 (n := 2) (by decide) (by decide)) fun m4 ⟨e4, k4⟩ => ?_)
  have x4 := (k4.g _ (by decide)).trans x3
  refine T.seq (T.mono (VG.Proof.Fe58.AArch64.cnt_ok m4 (n := 77) (by decide)) fun m5 ⟨n0, n1, k5⟩ => ?_)
  have f5 : Kv stepR lpV lpW m m5 := by
    have f1 := ((Kv.refl stepR lpV lpW m).trans (k1.kv []) (by decide) (by simp) fun j hj => hj.imp (fun h => by omega) id).trans (k2.kv []) (by decide) (by simp)
      fun j hj => .inl (by omega)
    have f3 := (f1.trans k3 (fun _ h => h) (by decide) fun j hj => .inl (Nat.lt_of_lt_of_le (wrSs_blw (n := 10) (by decide) j hj) (by decide)))
    exact (f3.trans (k4.kv []) (by decide) (by simp) fun j hj => .inl (by omega)).trans k5 (by decide) (by decide) fun _ h => absurd h id
  have w5 (i : Nat) (h : 78 ≤ i) (h' : i ≠ 96) : m5.w i = m.w i := f5.w i (by simp only [lpW]; omega)
  have sv5 : sv m5 = sv m1 := by
    unfold sv
    rw [wv_congr fun i h1 h2 => (k5.w i id).trans ((k4.w i (by omega)).trans ((k3.w i fun h => by have := wrSs_blw (n := 10) (by decide) i h; simp only [blw] at this; omega).trans (k2.w i (by omega)))),
      (k5.w 96 id).trans ((k4.w 96 (by omega)).trans ((k3.w 96 fun h => by have := wrSs_blw (n := 10) (by decide) 96 h; simp only [blw] at this; omega).trans (k2.w 96 (by omega))))]
  have e5 (n : Nat) (h : n ≠ 8) (h2 : n ≠ 2) : ev C.p m5 n = ev C.p m3 n := ev_w (sl_w h fun i h1 h2 => (k5.w i id).trans (k4.w i (by omega)))
  have e58 : ev C.p m5 8 = ev C.p m3 8 := congrArg (Fin.ofNat C.p) (wv_congr fun i _ _ => (k5.w i id).trans (k4.w i (by omega)))
  have hz : sl m5 13 = sl m 13 := sl_w (by decide) fun i h1 h2 => w5 i (by omega) (by omega)
  have I0 : LInv b P F (C.n + evK C.n K) (1 ≤ K ∧ K < C.n) m (76 + 1) m5 := by
    refine ⟨(f5.g _ (by decide)).trans h0, t.w fun i hi => w5 i (by omega) (by omega), ⟨by rw [hz]; exact hF.1, by rw [ev_w hz]; exact hF.2.1, hF.2.2⟩, n0, n1.trans ?_, fun n hn h8 => ?_, by decide, fun hv => ?_, fun hv => ?_, f5⟩
    · exact congrArg (BitVec.extractLsb' (64 * 1) 64) ((congrFun k4.v _).trans ((k3.v _ (by decide)).trans ((congrFun k2.v _).trans (congrFun k1.v _))))
    · have s5 (n : Nat) (h : n ≠ 2) (h8 : n ≠ 8) : sl m5 n = sl m3 n := sl_w h8 fun i h1 h2 => (k5.w i id).trans (k4.w i (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl
      · rw [s5 0 (by decide) h8]; exact b3 0 (by decide) h8
      · rw [s5 1 (by decide) h8]; exact b3 1 (by decide) h8
      · rw [sl_w h8 fun i h1 h2 => k5.w i id, e4]; decide
      · rw [s5 3 (by decide) h8]; exact b3 3 (by decide) h8
    · have e1n (n : Nat) (h : 13 ≤ n) (h' : n ≠ 16) : ev C.p m2 n = ev C.p m n := (ev_w (s2 n (by omega) (by omega))).trans (ev_w (s1 n h h'))
      have r0 : ev C.p m5 0 = ev C.p m 32 := by
        rw [e5 0 (by decide) (by decide), e3 0 (by decide)]
        simp only [evs, tanS, List.cons_append, List.nil_append, upd, evS, Nat.reduceEqDiff, ite_false]
        exact (ev_w e2).trans (ev_w (s1 32 (by decide) (by decide)))
      have r1 : ev C.p m5 1 = - ev C.p m 33 := by
        rw [e5 1 (by decide) (by decide), e3 1 (by decide), ← e1n 33 (by decide) (by decide)]
        simp only [evs, tanS, List.cons_append, List.nil_append, upd, evS, Nat.reduceEqDiff, ite_true, ite_false]
        grind
      have r2 : ev C.p m5 2 = 1 := by
        show Fin.ofNat C.p (sl m5 2) = 1
        rw [sl_w (by decide) fun i h1 h2 => k5.w i id, e4]; rfl
      have r3 : ev C.p m5 3 = 0 := by
        rw [e5 3 (by decide) (by decide), e3 3 (by decide)]
        simp only [evs, tanS, List.cons_append, List.nil_append, upd, evS, Nat.reduceEqDiff, ite_true, ite_false]
        grind
      have r8 : ev C.p m5 8 = 3 * (ev C.p m5 0 * ev C.p m5 0) - 3 * (F * ev C.p m5 2 * (F * ev C.p m5 2) * (F * ev C.p m5 2 * (F * ev C.p m5 2))) := by
        rw [r2, r0, e58, e3 8 (by decide), ← hF.2.1, ← e1n 13 (by decide) (by decide), ← (ev_w e2).trans (ev_w (s1 32 (by decide) (by decide)))]
        simp only [evs, tanS, List.cons_append, List.nil_append, upd, evS, Nat.reduceEqDiff, ite_true, ite_false]
        grind
      obtain ⟨e0, e1, e2⟩ := evK_ok H.n2 hv.1 hv.2
      have hn2 := H.n2
      have hn4 := H.n4
      rw [show (76 + 1 : Nat) = 78 - 1 from rfl, (OddWin.oe_top (J := 78) (by omega) (by decide) (by rw [show (32 : Nat) ^ (78 - 1) = 2 ^ 385 by decide]; omega)).2]
      have j := (t.e 0 (by decide)).negY
      rw [mul_one_pt, negPt_negPt] at j
      refine ⟨?_, by rw [r3, r8]; grind⟩
      rw [mul_one_pt, r0, r1, r2, show hf C * -ev C.p m 33 = -(hf C * ev C.p m 33) by grind, show F * 1 = F by grind]
      exact j
    · rw [sv5, q1 (Nat.le_of_lt hv.2)]
      have := (evK_ok H.n2 hv.1 hv.2).2.2
      have hn4 := H.n4
      show 2 ^ 62 * (C.n + evK C.n K) = (C.n + evK C.n K) * 2 ^ 62 * 32 ^ (77 - (76 + 1)) % 2 ^ 448
      rw [show 77 - (76 + 1) = 0 from rfl, Nat.pow_zero, Nat.mul_one]
      exact ((Nat.mod_eq_of_lt (by omega)).trans (Nat.mul_comm _ _)).symm
  refine T.seq (T.mono (T.loop (LInv b P F (C.n + evK C.n K) (1 ≤ K ∧ K < C.n) m) (fun i m' I => lbody_ok H (Nat.le_trans (by decide) hb) hP hP0 (fun hv => evK_ok H.n2 hv.1 hv.2) I) (fun _ h => h) I0) fun m6 I => ?_)
  refine T.mono (steps_lt H.p (half_ok H) b.six48 [⟨.mul, 2, 2, 13⟩, ⟨.sqr, 1, 2, 0⟩] (V := [0, 1, 2, 13]) I.x0
    (fun n hn h8 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl
      · exact I.bd 0 (by simp) h8
      · exact I.bd 1 (by simp) h8
      · exact I.bd 2 (by simp) h8
      · exact I.z.1) (by decide)) fun m7 ⟨b7, e7, l7, k7⟩ => ?_
  have k7 : Kv stepR [OV] (fun i => 6 ≤ i ∧ i < 18) m6 m7 := k7.mono' (fun _ h => h) fun i ⟨s, hs, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp at h1 h2 ⊢ <;> omega
  have q7 := e7 2 (by decide)
  have q1 := e7 1 (by decide)
  have q0 := e7 0 (by decide)
  simp only [evs, evS, upd, Nat.reduceEqDiff, ite_true, ite_false] at q7 q1 q0
  refine ⟨(congrArg (BitVec.extractLsb' (64 * 1) 64) (k7.v _ (by decide))).trans I.ln1, ⟨_, hf C * ev C.p m6 1, ev C.p m7 2, q0, by rw [q1, q7], b7 0 (by decide) (by decide), l7 1 (by decide), fun h1 h2 => ?_⟩,
    I.fr.trans k7 (fun _ h => h) (by decide) fun j hj => .inl (by omega)⟩
  have r := (I.a ⟨h1, h2⟩).1
  have hn2 := H.n2
  have := (evK_ok H.n2 h1 h2).1
  rw [OddWin.oS_zero (by omega) (by decide), I.z.2.1.symm] at r
  rw [q7, show ev C.p m6 2 * ev C.p m6 13 = ev C.p m6 13 * ev C.p m6 2 from Fin.mul_comm _ _]
  exact r

end

end VG.Proof.P384.AArch64
