module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384HalfVal
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Tree
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Digits

-- separate module: the comb's formulas and exceptional cases, whose checks the kernel makes in parallel with those of its code (`P384HalfChk`)

/-!
# P-384 on eight lanes: the comb's values as points

What the comb's steps leave in the slots, phase by phase, as sums of the leaves' points, and that these meet no exceptional
case and give `[k]G`, whatever the scalar.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Half

/-!
## The comb's steps in phases

What each phase of the comb's steps leaves in the slots, in every lane.
-/

open VG VG.X86_64 VG.Proof.Fe48.X86_64
open VG.Impl.Fe48.X86_64.P384Half

variable {m : Nat} [NeZero m] {V : Nat → Nat → Nat → Fin m} {S : SEnv m} {R : Nat → Fin m}

theorem cm_1 (x : Fin m) : cm 1 x = x := rfl
theorem cm_m1 (x : Fin m) : cm (-1) x = -x := rfl
theorem cm_2 (x : Fin m) : cm 2 x = x + x := rfl
theorem cm_3 (x : Fin m) : cm 3 x = x + x + x := rfl
theorem cm_4 (x : Fin m) : cm 4 x = x + x + x + x := rfl
theorem cm_m3 (x : Fin m) : cm (-3) x = -(x + x + x) := rfl

theorem id_perm : ∀ k < 4, 228 / 4 ^ k % 4 = k ∧ Nat.testBit 15 k = true := by decide

/-- Terms that take every lane as it is. -/
theorem sumT_pt (S : SEnv m) (l s : Nat) (c : Int) (ts : List Tm8) (a : Fin m) :
    sumT S (l / 4) (l % 4) (⟨s, 228, 15, c, false⟩ :: ts) a = sumT S (l / 4) (l % 4) ts (a + cm c (S s l)) := by
  obtain ⟨h1, h2⟩ := id_perm (l % 4) (Nat.mod_lt _ (by decide))
  simp only [sumT, h1, h2, l4, ↓reduceIte, Bool.false_eq_true]

theorem sumS_pt (S : SEnv m) (l d s : Nat) (c : Int) (ts : List Tm8) :
    sumS S ⟨d, false, ⟨s, 228, 15, c, false⟩ :: ts⟩ l = sumT S (l / 4) (l % 4) ts (cm c (S s l)) := by
  obtain ⟨h1, -⟩ := id_perm (l % 4) (Nat.mod_lt _ (by decide))
  simp only [sumS, h1, l4]

theorem sumS_bias (S : SEnv m) (l d : Nat) (ts : List Tm8) : sumS S ⟨d, true, ts⟩ l = sumT S (l / 4) (l % 4) ts 0 := rfl

theorem sumT_nil (S : SEnv m) (h k : Nat) (a : Fin m) : sumT S h k [] a = a := rfl

theorem runS_append : ∀ (a b : List Op) (S : SEnv m) (R : Nat → Fin m), ∃ R', runS V (a ++ b) S R = runS V b (runS V a S R) R'
  | [], _, _, R => ⟨R, rfl⟩
  | op :: a, b, S, R => by cases op <;> exact runS_append a b _ _

open Lean.Parser.Tactic in
/-- The value of a slot after steps that work on each lane alone. -/
macro "slots" : tactic => `(tactic|
  simp only [runS, stpS, linS, sumS_pt, sumS_bias, sumT_pt, sumT_nil, cm_1, cm_m1, cm_2, Nat.reduceEqDiff,
    Nat.succ_ne_self, ↓reduceIte, reduceCtorEq, Fin.zero_add])

theorem ph0_ok (l : Nat) : ∀ i < 4, runS V ph0 S R (2 * i) l = V 0 (2 * i + 1) l - V 0 (2 * i) l ∧
    runS V ph0 S R (2 * i + 1) l = V 0 (2 * i) l + V 0 (2 * i + 1) l
  | 0, _ => ⟨rfl, rfl⟩
  | 1, _ => ⟨rfl, rfl⟩
  | 2, _ => ⟨rfl, rfl⟩
  | 3, _ => ⟨rfl, rfl⟩

theorem ph1_ok (l : Nat) (q : Fin m) (hq : S 4 l * (S 2 l * S 0 l) * S 6 l = q) :
    runS V ph1 S R 6 l = q ∧ runS V ph1 S R 2 l = q * q * q ∧ (∀ i < 4, runS V ph1 S R (2 * i + 1) l = S (2 * i + 1) l * (q * q)) ∧
    runS V ph1 S R 4 l = S 4 l * S 6 l * S 2 l ∧ runS V ph1 S R 0 l = S 4 l * S 6 l * S 0 l ∧
    runS V ph1 S R 8 l = S 6 l * (S 2 l * S 0 l) ∧ runS V ph1 S R 9 l = S 4 l * (S 2 l * S 0 l) := by
  subst hq
  exact ⟨rfl, rfl, fun i hi => match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl, rfl, rfl, rfl, rfl⟩

/-- `x` and `n` of a chord, from the sum `w` of the abscissas times `q2`, the ordinates' `mb - ma`, times `l`, and their sum. -/
def chW (w s m' q3 : Fin m) : Fin m × Fin m := (s * s - w, m' * q3 + s * (2 * (s * s - w) - w))

theorem ph2_ok (l : Nat) :
    let r := runS V ph2 S R
    let c (i w a : Nat) := chW (S w l) ((V 1 (2 * i + 1) l - V 1 (2 * i) l) * S a l) (V 1 (2 * i) l + V 1 (2 * i + 1) l) (S 2 l)
    (r 1 l, r 0 l) = c 0 1 4 ∧ (r 3 l, r 8 l) = c 1 3 0 ∧ (r 5 l, r 9 l) = c 2 5 8 ∧ (r 7 l, r 10 l) = c 3 7 9 ∧ r 6 l = S 6 l :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ph3_ok (l : Nat) :
    let r := runS V ph3 S R
    r 3 l = S 1 l + S 3 l ∧ r 1 l = S 3 l - S 1 l ∧ r 7 l = S 5 l + S 7 l ∧ r 5 l = S 7 l - S 5 l ∧
    r 8 l = S 0 l + S 8 l ∧ r 0 l = S 8 l - S 0 l ∧ r 10 l = S 9 l + S 10 l ∧ r 9 l = S 10 l - S 9 l ∧ r 6 l = S 6 l := by
  unfold ph3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> slots <;> simp only [Lean.Grind.Fin.sub_eq_add_neg]

theorem ph4_ok (l : Nat) (q : Fin m) (hq : S 5 l * S 1 l = q) :
    let r := runS V ph4 S R
    (r 3 l, r 8 l) = chW (S 3 l * ((q + q) * (q + q))) (S 0 l * S 5 l) (S 8 l) ((q + q) * (q + q) * q) ∧
    (r 7 l, r 10 l) = chW (S 7 l * ((q + q) * (q + q))) (S 9 l * S 1 l) (S 10 l) ((q + q) * (q + q) * q) ∧
    r 6 l = S 6 l * (q + q) := by
  subst hq
  unfold ph4
  refine ⟨?_, ?_, ?_⟩ <;> slots <;> rfl

theorem ph5_ok (l : Nat) :
    let r := runS V ph5 S R
    r 7 l = S 3 l + S 7 l ∧ r 3 l = S 7 l - S 3 l ∧ r 10 l = S 8 l + S 10 l ∧ r 8 l = S 10 l - S 8 l ∧ r 6 l = (S 7 l - S 3 l) * S 6 l := by
  unfold ph5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> slots <;> simp only [Lean.Grind.Fin.sub_eq_add_neg]

theorem ph6_ok : let r := runS V ph6 S R
    let P := S 6 0 * S 6 1 * S 6 2 * S 6 3 * S 6 4 * S 6 5 * S 6 6 * S 6 7
    ∀ l < 8, S 6 l * r 1 l = P ∧ ∀ s ∈ [3, 6, 7, 8, 10], r s l = S s l := by
  intro r P l hl
  have h8 : ∀ l < 8, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 := by omega
  refine ⟨?_, fun s hs => ?_⟩
  · show S 6 l * runS V ph6 S R 1 l = _
    unfold ph6
    rcases h8 l hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [runS, stpS, linS, sumS, sumT, cm_1, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow,
        Nat.reduceMul, Nat.reduceAdd, P] <;> grind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem ph7_ok (l : Nat) (q : Fin m) (hq : S 3 l * S 1 l = q) :
    let r := runS V ph7 S R
    (r 7 l, r 10 l) = chW (S 7 l * ((q + q) * (q + q))) (S 8 l * S 1 l) (S 10 l) ((q + q) * (q + q) * q) ∧ r 6 l = S 6 l * S 1 l := by
  subst hq
  unfold ph7
  refine ⟨?_, ?_⟩ <;> slots <;> rfl

end VG.Proof.Fe48.X86_64.P384Half

namespace VG.Proof.Fe48.X86_64.P384Half

/-!
## The comb's joins

What the comb's last steps leave in the slots: the joins of the eight lanes' sums to one point.
-/

open VG VG.X86_64 VG.Proof.Fe48.X86_64 VG.Proof.Weierstrass
open VG.Impl.Fe48.X86_64.P384Half

variable {m : Nat} [NeZero m] {V : Nat → Nat → Nat → Fin m} {S : SEnv m} {R : Nat → Fin m}

open Lean.Parser.Tactic in
/-- The value of a slot in a lane given by its number. -/
macro "lanes8" "[" ls:simpLemma,* "]" : tactic => `(tactic|
  simp only [runS, stpS, linS, sumS, sumT, cm_1, cm_m1, cm_2, cm_3, cm_4, cm_m3, Nat.reduceEqDiff, ↓reduceIte,
    Nat.reduceDiv, Nat.reduceMod,
    Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.testBit, Nat.reduceShiftRight, Nat.reduceAnd, bne_self_eq_false,
      Nat.reduceBNe, Nat.reduceBneDiff, Bool.false_eq_true,
    Fin.zero_add, Lean.Grind.Fin.sub_eq_add_neg, reduceCtorEq, $ls,*])

/-- The joins of the odd lanes `t` across the halves, and what the next ones take: with `x`, `n` of this half and
`x'`, `n'` of the other in lanes `t = 0..3`. -/
theorem pa_ok (h : Nat) (hh : h < 2) (d1 d3 q q2 q3 : Fin m)
    (e1 : S 7 ((4 * h + 5) % 8) - S 7 (4 * h + 1) = d1) (e3 : S 7 ((4 * h + 7) % 8) - S 7 (4 * h + 3) = d3)
    (eq : d1 * d3 = q) (eq2 : (q + q) * (q + q) = q2) (eq3 : q * q2 = q3) :
    let r := runS V pa S R
    let p1 := chordF (S 7 (4 * h + 1)) (S 10 (4 * h + 1)) (S 7 ((4 * h + 5) % 8)) (S 10 ((4 * h + 5) % 8)) d3 q2 q3
    let p3 := chordF (S 7 (4 * h + 3)) (S 10 (4 * h + 3)) (S 7 ((4 * h + 7) % 8)) (S 10 ((4 * h + 7) % 8)) d1 q2 q3
    r 10 (4 * h) = S 7 (4 * h) * q2 - p1.1 ∧ r 10 (4 * h + 1) = S 7 (4 * h + 2) * q2 - p3.1 ∧
    r 10 (4 * h + 2) = -(S 10 (4 * h) * (q3 + q3)) - p1.2 ∧ r 10 (4 * h + 3) = -(S 10 (4 * h + 2) * (q3 + q3)) - p3.2 ∧
    r 8 (4 * h) = p1.1 + S 7 (4 * h) * q2 ∧ r 8 (4 * h + 1) = p3.1 + S 7 (4 * h + 2) * q2 ∧
    r 8 (4 * h + 2) = p1.2 + -(S 10 (4 * h) * (q3 + q3)) ∧ r 8 (4 * h + 3) = p3.2 + -(S 10 (4 * h + 2) * (q3 + q3)) ∧
    r 3 (4 * h + 3) = S 6 (4 * h) * (q + q) := by
  have h2 : h = 0 ∨ h = 1 := by omega
  unfold pa
  rcases h2 with rfl | rfl <;> simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, Lean.Grind.Fin.sub_eq_add_neg]
    at e1 e3
  all_goals
    lanes8 [VG.Proof.Weierstrass.chordF, e1, e3, eq, eq2, eq3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- The joins of the even lanes, over both halves' factor: `D`, `T` as `pa` leaves them. -/
theorem pb_ok (h : Nat) (hh : h < 2) (q q2 q3 : Fin m)
    (eq : S 10 (4 * h) * S 10 (4 * h + 1) * (S 10 ((4 * h + 4) % 8) * S 10 ((4 * h + 5) % 8)) = q) (eq2 : (q + q) * (q +
      q) = q2) (eq3 : q * q2 = q3) :
    let r := runS V pb S R
    let o := S 10 ((4 * h + 4) % 8) * S 10 ((4 * h + 5) % 8)
    let s0 := S 10 (4 * h + 2) * S 10 (4 * h + 1) * o
    let s2 := S 10 (4 * h + 3) * S 10 (4 * h) * o
    r 8 (4 * h) = s0 * s0 - S 8 (4 * h) * q2 ∧ r 8 (4 * h + 1) = s2 * s2 - S 8 (4 * h + 1) * q2 ∧
    r 8 (4 * h + 2) = s0 * (2 * (s0 * s0 - S 8 (4 * h) * q2) - S 8 (4 * h) * q2) + S 8 (4 * h + 2) * q3 ∧
    r 8 (4 * h + 3) = s2 * (2 * (s2 * s2 - S 8 (4 * h + 1) * q2) - S 8 (4 * h + 1) * q2) + S 8 (4 * h + 3) * q3 ∧
    r 7 (4 * h + 3) = S 3 (4 * h + 3) * (q + q) := by
  have h2 : h = 0 ∨ h = 1 := by omega
  unfold pb
  rcases h2 with rfl | rfl <;> simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod] at eq
  all_goals
    lanes8 [eq, eq2, eq3]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind
/-- The joins across the halves, in half 0. -/
theorem pc_ok (d0 d2 q q2 q3 : Fin m) (e0 : S 8 4 - S 8 0 = d0) (e2 : S 8 5 - S 8 1 = d2)
    (eq : d0 * d2 = q) (eq2 : (q + q) * (q + q) = q2) (eq3 : q * q2 = q3) :
    let r := runS V pc S R
    let p0 := chordF (S 8 0) (S 8 2) (S 8 4) (S 8 6) d2 q2 q3
    let p2 := chordF (S 8 1) (S 8 3) (S 8 5) (S 8 7) d0 q2 q3
    let g := S 7 3 * (q + q)
    r 1 0 = p0.1 ∧ r 1 1 = p2.1 ∧ r 1 2 = p0.2 ∧ r 1 3 = p2.2 ∧ r 3 3 = (g + g) * (g + g) ∧ r 8 3 = g := by
  unfold pc
  simp only [Lean.Grind.Fin.sub_eq_add_neg] at e0 e2
  lanes8 [VG.Proof.Weierstrass.chordF, e0, e2, eq, eq2, eq3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

def pd1 : List Op := [.lin [⟨8, true, [⟨1, 109, 8, 1, false⟩, ⟨1, 109, 3, 1, false⟩, ⟨3, 244, 4, 1, false⟩, ⟨3, 231, 1,
  -1, false⟩]⟩, ⟨10, true, [⟨1, 109, 8, 1, false⟩, ⟨1, 109, 3, 1, false⟩, ⟨3, 231, 1, 1, false⟩, ⟨3, 231, 8, 1, false⟩,
    ⟨8, 244, 4, 1, false⟩]⟩], .mul 8 10 10]
def pd2 : List Op := [.lin [⟨8, true, [⟨1, 52, 12, 1, false⟩, ⟨10, 228, 1, 3, false⟩, ⟨1, 228, 2, -1, false⟩]⟩, ⟨7,
  false, [⟨10, 84, 15, 1, false⟩, ⟨10, 228, 1, 3, true⟩]⟩], .mul 8 7 7]
def pd3 : List Op := [.lin [⟨8, true, [⟨10, 228, 1, 3, false⟩, ⟨10, 228, 2, 1, false⟩, ⟨7, 212, 4, 2, false⟩, ⟨7, 196, 4,
  1, false⟩, ⟨7, 164, 8, 1, false⟩, ⟨7, 244, 4, -1, false⟩]⟩, ⟨2, true, [⟨7, 229, 1, 3, false⟩, ⟨7, 228, 1, 1, false⟩,
    ⟨10, 228, 2, 1, false⟩, ⟨7, 212, 4, 2, false⟩, ⟨7, 196, 4, 1, false⟩, ⟨1, 164, 8, 1, false⟩, ⟨7, 244, 4, -1,
      false⟩]⟩], .mul 8 2 2]
def pd4 : List Op := [.lin [⟨8, false, [⟨2, 224, 15, 2, false⟩, ⟨2, 229, 15, 1, false⟩, ⟨7, 84, 12, 2, true⟩, ⟨7, 4, 12,
  1, false⟩, ⟨2, 236, 2, 1, false⟩, ⟨7, 244, 4, -1, false⟩]⟩], .lin [⟨6, true, [⟨8, 229, 1, 1, false⟩, ⟨8, 229, 4, 1,
    false⟩, ⟨10, 228, 2, 1, false⟩, ⟨8, 228, 8, 2, false⟩, ⟨7, 228, 8, 1, false⟩]⟩, ⟨5, false, [⟨8, 229, 15, 1, false⟩,
      ⟨3, 236, 2, 1, true⟩, ⟨8, 196, 4, 2, true⟩, ⟨2, 164, 8, 4, true⟩]⟩], .mul 6 5 5]
def pd5 : List Op := [.lin [⟨3, true, [⟨5, 128, 15, 1, false⟩, ⟨5, 255, 4, -1, false⟩, ⟨5, 255, 3, -1, false⟩]⟩, ⟨6,
  true, [⟨8, 229, 1, 1, false⟩, ⟨5, 224, 2, 1, false⟩, ⟨7, 228, 4, 1, false⟩, ⟨2, 164, 8, 4, false⟩, ⟨5, 236, 2, -1,
    false⟩]⟩], .mul 3 6 6]
def pd6 : List Op := [.lin [⟨2, false, [⟨8, 228, 15, 2, false⟩, ⟨7, 236, 2, 1, true⟩, ⟨6, 228, 4, 1, true⟩, ⟨5, 100, 8,
  1, true⟩]⟩, ⟨3, false, [⟨6, 84, 15, 1, false⟩, ⟨6, 231, 1, 1, false⟩]⟩], .mul 2 3 3]
def pd7 : List Op := [.lin [⟨8, true, [⟨3, 164, 1, 1, false⟩, ⟨3, 164, 12, 1, false⟩, ⟨5, 232, 2, 1, false⟩, ⟨6, 229, 1,
  -1, false⟩]⟩, ⟨7, false, [⟨6, 224, 15, 2, false⟩, ⟨6, 239, 15, 1, false⟩, ⟨1, 228, 4, 1, true⟩, ⟨10, 164, 8, 1,
    true⟩]⟩], .mul 8 7 7]
def pd8 : List Op := [.lin [⟨1, false, [⟨3, 245, 15, 1, false⟩, ⟨7, 225, 1, 1, false⟩, ⟨7, 225, 2, 1, true⟩, ⟨7, 232, 2,
  1, false⟩]⟩, ⟨6, false, [⟨7, 247, 15, 4, false⟩, ⟨3, 236, 2, 1, true⟩]⟩], .mul 1 6 6]

theorem pd_eq : pd = pd1 ++ (pd2 ++ (pd3 ++ (pd4 ++ (pd5 ++ (pd6 ++ (pd7 ++ pd8)))))) := rfl

theorem pd1_ok : let r := runS V pd1 S R
    r 10 0 = (S 1 1 + -S 3 3) * (S 1 1 + S 3 3) ∧
    r 10 1 = S 1 3 * S 1 3 ∧
    r 10 2 = S 3 3 * S 8 3 ∧
    r 1 0 = S 1 0 ∧
    r 1 1 = S 1 1 ∧
    r 1 2 = S 1 2 ∧
    r 1 3 = S 1 3 ∧
    r 3 3 = S 3 3 := by
  unfold pd1
  lanes8 [and_self]

theorem pd2_ok : let r := runS V pd2 S R
    r 7 0 = (S 10 0 + S 10 0 + S 10 0) * (S 10 0 + S 10 0 + S 10 0) ∧
    r 7 1 = -S 1 1 * S 10 1 ∧
    r 7 2 = S 1 3 * S 10 1 ∧
    r 7 3 = S 1 0 * S 10 1 ∧
    r 1 2 = S 1 2 ∧
    r 3 3 = S 3 3 ∧
    r 10 0 = S 10 0 ∧
    r 10 1 = S 10 1 ∧
    r 10 2 = S 10 2 := by
  unfold pd2
  lanes8 [and_self]

theorem pd3_ok : let r := runS V pd3 S R
    r 2 0 = (S 10 0 + S 10 0 + S 10 0) * (S 7 1 + S 7 1 + S 7 1 + S 7 0) ∧
    r 2 1 = S 10 1 * S 10 1 ∧
    r 2 2 = (S 7 1 + S 7 1 + S 7 0 + -S 7 3) * (S 7 1 + S 7 1 + S 7 0 + -S 7 3) ∧
    r 2 3 = S 7 2 * S 1 2 ∧
    r 1 2 = S 1 2 ∧
    r 3 3 = S 3 3 ∧
    r 7 0 = S 7 0 ∧
    r 7 1 = S 7 1 ∧
    r 7 2 = S 7 2 ∧
    r 7 3 = S 7 3 ∧
    r 10 1 = S 10 1 ∧
    r 10 2 = S 10 2 := by
  unfold pd3
  lanes8 [and_self]

theorem pd4_ok : let r := runS V pd4 S R
    r 5 0 = (S 2 0 + S 2 0 + S 2 1 + S 2 3) * (S 2 0 + S 2 0 + S 2 1 + S 2 3) ∧
    r 5 1 = S 10 1 * S 3 3 ∧
    r 5 2 = (S 7 1 + S 7 1 + S 7 0 + -S 7 3) * (S 2 0 + S 2 0 + S 2 1 + (S 2 0 + S 2 0 + S 2 1)) ∧
    r 5 3 = (S 7 1 + S 7 1 + S 7 0 + (S 7 1 + S 7 1 + S 7 0) + S 7 3) * (S 2 2 + S 2 2 + S 2 2 + S 2 2) ∧
    r 8 0 = S 2 0 + S 2 0 + S 2 1 ∧
    r 8 1 = S 2 0 + S 2 0 + S 2 1 + S 2 3 ∧
    r 1 2 = S 1 2 ∧
    r 2 2 = S 2 2 ∧
    r 7 2 = S 7 2 ∧
    r 7 3 = S 7 3 ∧
    r 10 2 = S 10 2 := by
  unfold pd4
  lanes8 [and_self]

theorem pd5_ok : let r := runS V pd5 S R
    r 6 0 = (S 5 0 + -S 5 3) * S 8 1 ∧
    r 6 1 = (S 5 0 + -S 5 3) * (S 5 0 + -S 5 3) ∧
    r 6 2 = (S 5 0 + -S 5 3) * S 7 2 ∧
    r 6 3 = S 5 2 * (S 2 2 + S 2 2 + S 2 2 + S 2 2) ∧
    r 1 2 = S 1 2 ∧
    r 5 1 = S 5 1 ∧
    r 5 2 = S 5 2 ∧
    r 7 3 = S 7 3 ∧
    r 8 0 = S 8 0 ∧
    r 10 2 = S 10 2 := by
  unfold pd5
  lanes8 [and_self]

theorem pd6_ok : let r := runS V pd6 S R
    r 3 0 = (S 8 0 + S 8 0) * (S 6 0 + S 6 3) ∧
    r 3 1 = S 7 3 * S 6 1 ∧
    r 3 2 = S 6 2 * S 6 1 ∧
    r 3 3 = S 5 1 * S 6 1 ∧
    r 1 2 = S 1 2 ∧
    r 5 2 = S 5 2 ∧
    r 6 0 = S 6 0 ∧
    r 6 1 = S 6 1 ∧
    r 6 3 = S 6 3 ∧
    r 10 2 = S 10 2 := by
  unfold pd6
  lanes8 [and_self]

theorem pd7_ok : let r := runS V pd7 S R
    r 7 0 = (S 3 0 + -S 6 1) * (S 6 0 + S 6 0 + S 6 3) ∧
    r 7 1 = S 5 2 * (S 6 0 + S 6 0 + S 6 3) ∧
    r 7 2 = S 3 2 * S 1 2 ∧
    r 7 3 = S 3 2 * S 10 2 ∧
    r 3 1 = S 3 1 ∧
    r 3 3 = S 3 3 := by
  unfold pd7
  lanes8 [and_self]

theorem pd8_ok : let r := runS V pd8 S R
    r 6 0 = (S 3 1 + S 7 1) * (S 7 3 + S 7 3 + S 7 3 + S 7 3) ∧
    r 6 1 = (S 7 0 + S 7 2) * S 3 3 ∧
    r 6 2 = S 3 3 * (S 7 3 + S 7 3 + S 7 3 + S 7 3) := by
  unfold pd8
  lanes8 [and_self]

theorem quad_alg {X N x n C G l g LL b gq U LD gg hh gn ss w v UI H s sE F gqE vI Hj UF e z kk vk en zc r0 r1 r2 : Fin m}
  {cb : Fin m}
    (h1 : l = (X + -C) * (X + C)) (h2 : g = N * N) (h3 : cb = C * G) (h4 : LL = (l + l + l) * (l + l + l)) (h5 : b = -X * g)
    (h6 : gq = N * g) (h7 : U = x * g) (h8 : LD = (l + l + l) * (b + b + b + LL)) (h9 : gg = g * g)
    (h10 : hh = (b + b + LL + -U) * (b + b + LL + -U)) (h11 : gn = gq * n) (h12 : ss = (LD + LD + gg + gn) * (LD + LD +
      gg + gn))
    (h13 : w = g * C) (h14 : v = (b + b + LL + -U) * (LD + LD + gg + (LD + LD + gg)))
    (h15 : UI = (b + b + LL + (b + b + LL) + U) * (hh + hh + hh + hh)) (h16 : H = LD + LD + gg) (h17 : s = LD + LD + gg + gn)
    (h18 : sE = (ss + -UI) * s) (h19 : F = (ss + -UI) * (ss + -UI)) (h20 : gqE = (ss + -UI) * gq) (h21 : vI = v * (hh +
      hh + hh + hh))
    (h22 : Hj = (H + H) * (sE + vI)) (h23 : UF = U * F) (h24 : e = gqE * F) (h25 : z = w * F)
    (h26 : kk = (Hj + -F) * (sE + sE + vI)) (h27 : vk = v * (sE + sE + vI)) (h28 : en = e * n) (h29 : zc = e * cb)
    (h30 : r0 = (UF + vk) * (zc + zc + zc + zc)) (h31 : r1 = (kk + en) * z) (h32 : r2 = z * (zc + zc + zc + zc)) :
    let R := P384Tree.quadV X N 0 0 C x n C (C * G) true true
    r0 = R.1 * P384Tree.icf 4 R.2.2.2.2 ∧ r1 = R.2.1 * R.2.2.1 ∧ r2 = R.2.2.1 * P384Tree.icf 4 R.2.2.2.2 := by
  have hD : b + b + LL + b = b + b + b + LL := by grind
  have hk : sE + vI + sE = sE + sE + vI := by grind
  rw [← h16] at h12 h14 h17
  rw [← h17] at h12
  simp only [P384Tree.quadV, P384Tree.icf_m1, P384Tree.icf_2, P384Tree.icf_3, P384Tree.icf_4, Bool.not_true,
    Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, hD, hk, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9, ← h10, ← h11, ← h12, ← h13, ← h14, ← h15, ←
      h16, ← h17, ← h18, ← h19,
    ← h20, ← h21, ← h22, ← h23, ← h24, ← h25, ← h26, ← h27, ← h28, ← h29]
  exact ⟨h30, h31, h32⟩

/-- The last join, of `R` in lanes 1 and 3 and `T` in lanes 0 and 2. -/
theorem pd_ok : let r := runS V pd S R
    let Q := P384Tree.quadV (S 1 1) (S 1 3) 0 0 (S 3 3) (S 1 0) (S 1 2) (S 3 3) (S 3 3 * S 8 3) true true
    r 6 0 = Q.1 * P384Tree.icf 4 Q.2.2.2.2 ∧ r 6 1 = Q.2.1 * Q.2.2.1 ∧ r 6 2 = Q.2.2.1 * P384Tree.icf 4 Q.2.2.2.2 := by
  dsimp only
  rw [pd_eq]
  obtain ⟨R1, e⟩ := runS_append (V := V) pd1 (pd2 ++ (pd3 ++ (pd4 ++ (pd5 ++ (pd6 ++ (pd7 ++ (pd8))))))) S R; rw [e]; clear e
  have h1 := pd1_ok (V := V) (S := S) (R := R); generalize runS V pd1 S R = S1 at h1 ⊢
  obtain ⟨R2, e⟩ := runS_append (V := V) pd2 (pd3 ++ (pd4 ++ (pd5 ++ (pd6 ++ (pd7 ++ (pd8)))))) S1 R1; rw [e]; clear e
  have h2 := pd2_ok (V := V) (S := S1) (R := R1); generalize runS V pd2 S1 R1 = S2 at h2 ⊢
  obtain ⟨R3, e⟩ := runS_append (V := V) pd3 (pd4 ++ (pd5 ++ (pd6 ++ (pd7 ++ (pd8))))) S2 R2; rw [e]; clear e
  have h3 := pd3_ok (V := V) (S := S2) (R := R2); generalize runS V pd3 S2 R2 = S3 at h3 ⊢
  obtain ⟨R4, e⟩ := runS_append (V := V) pd4 (pd5 ++ (pd6 ++ (pd7 ++ (pd8)))) S3 R3; rw [e]; clear e
  have h4 := pd4_ok (V := V) (S := S3) (R := R3); generalize runS V pd4 S3 R3 = S4 at h4 ⊢
  obtain ⟨R5, e⟩ := runS_append (V := V) pd5 (pd6 ++ (pd7 ++ (pd8))) S4 R4; rw [e]; clear e
  have h5 := pd5_ok (V := V) (S := S4) (R := R4); generalize runS V pd5 S4 R4 = S5 at h5 ⊢
  obtain ⟨R6, e⟩ := runS_append (V := V) pd6 (pd7 ++ (pd8)) S5 R5; rw [e]; clear e
  have h6 := pd6_ok (V := V) (S := S5) (R := R5); generalize runS V pd6 S5 R5 = S6 at h6 ⊢
  obtain ⟨R7, e⟩ := runS_append (V := V) pd7 (pd8) S6 R6; rw [e]; clear e
  have h7 := pd7_ok (V := V) (S := S6) (R := R6); generalize runS V pd7 S6 R6 = S7 at h7 ⊢
  have h8 := pd8_ok (V := V) (S := S7) (R := R7); generalize runS V pd8 S7 R7 = S8 at h8 ⊢
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨c1_10_0, c1_10_1, c1_10_2, f1_1_0, f1_1_1, f1_1_2, f1_1_3, f1_3_3⟩ := h1
  obtain ⟨c2_7_0, c2_7_1, c2_7_2, c2_7_3, f2_1_2, f2_3_3, f2_10_0, f2_10_1, f2_10_2⟩ := h2
  obtain ⟨c3_2_0, c3_2_1, c3_2_2, c3_2_3, f3_1_2, f3_3_3, f3_7_0, f3_7_1, f3_7_2, f3_7_3, f3_10_1, f3_10_2⟩ := h3
  obtain ⟨c4_5_0, c4_5_1, c4_5_2, c4_5_3, c4_8_0, c4_8_1, f4_1_2, f4_2_2, f4_7_2, f4_7_3, f4_10_2⟩ := h4
  obtain ⟨c5_6_0, c5_6_1, c5_6_2, c5_6_3, f5_1_2, f5_5_1, f5_5_2, f5_7_3, f5_8_0, f5_10_2⟩ := h5
  obtain ⟨c6_3_0, c6_3_1, c6_3_2, c6_3_3, f6_1_2, f6_5_2, f6_6_0, f6_6_1, f6_6_3, f6_10_2⟩ := h6
  obtain ⟨c7_7_0, c7_7_1, c7_7_2, c7_7_3, f7_3_1, f7_3_3⟩ := h7
  obtain ⟨c8_6_0, c8_6_1, c8_6_2⟩ := h8
  exact quad_alg (l := S1 10 0) (g := S1 10 1) (cb := S1 10 2) (LL := S2 7 0) (b := S2 7 1) (gq := S2 7 2) (U := S2 7 3)
    (LD := S3 2 0) (gg := S3 2 1) (hh := S3 2 2) (gn := S3 2 3) (ss := S4 5 0) (w := S4 5 1) (v := S4 5 2) (UI := S4 5 3)
      (H := S4 8 0) (s := S4 8 1) (sE := S5 6 0) (F := S5 6 1) (gqE := S5 6 2) (vI := S5 6 3) (Hj := S6 3 0) (UF := S6 3
        1) (e := S6 3 2) (z := S6 3 3) (kk := S7 7 0) (vk := S7 7 1) (en := S7 7 2) (zc := S7 7 3) (r0 := S8 6 0) (r1 :=
          S8 6 1) (r2 := S8 6 2)
    (by rw [c1_10_0])
    (by rw [c1_10_1])
    (by rw [c1_10_2])
    (by rw [c2_7_0])
    (by rw [c2_7_1]; simp only [f1_1_1])
    (by rw [c2_7_2]; simp only [f1_1_3])
    (by rw [c2_7_3]; simp only [f1_1_0])
    (by rw [c3_2_0]; simp only [f2_10_0])
    (by rw [c3_2_1]; simp only [f2_10_1])
    (by rw [c3_2_2])
    (by rw [c3_2_3]; simp only [f1_1_2, f2_1_2])
    (by rw [c4_5_0])
    (by rw [c4_5_1]; simp only [f1_3_3, f2_3_3, f2_10_1, f3_3_3, f3_10_1])
    (by rw [c4_5_2]; simp only [f3_7_0, f3_7_1, f3_7_3])
    (by rw [c4_5_3]; simp only [f3_7_0, f3_7_1, f3_7_3])
    (by rw [c4_8_0])
    (by rw [c4_8_1])
    (by rw [c5_6_0])
    (by rw [c5_6_1])
    (by rw [c5_6_2]; simp only [f3_7_2, f4_7_2])
    (by rw [c5_6_3]; simp only [f4_2_2])
    (by rw [c6_3_0]; simp only [f5_8_0])
    (by rw [c6_3_1]; simp only [f3_7_3, f4_7_3, f5_7_3])
    (by rw [c6_3_2])
    (by rw [c6_3_3]; simp only [f5_5_1])
    (by rw [c7_7_0]; simp only [f6_6_0, f6_6_1, f6_6_3])
    (by rw [c7_7_1]; simp only [f5_5_2, f6_5_2, f6_6_0, f6_6_3])
    (by rw [c7_7_2]; simp only [f1_1_2, f2_1_2, f3_1_2, f4_1_2, f5_1_2, f6_1_2])
    (by rw [c7_7_3]; simp only [f2_10_2, f3_10_2, f4_10_2, f5_10_2, f6_10_2])
    (by rw [c8_6_0]; simp only [f7_3_1])
    (by rw [c8_6_1]; simp only [f7_3_3])
    (by rw [c8_6_2]; simp only [f7_3_3])
end VG.Proof.Fe48.X86_64.P384Half

namespace VG.Proof.Fe48.X86_64.P384Half

/-!
## The comb's values as points

Every lane's leaves are affine points; the comb's steps add them up to minus four times one point and another
(`comb_pt`), unless two points of a chord have the same abscissa (`Ok8`).
-/

open VG VG.X86_64 Spec.Weierstrass VG.Proof.Weierstrass
open VG.Proof.Weierstrass (chordF)
open VG.Proof.Fe48.X86_64.P384Tree (scl_affine two_ne scl_sub_ne joinPt JoinOk join_step)
open VG.Impl.Fe48.X86_64.P384Half

variable {C : Curve}

/-- Minus a sum. -/
def nad (P Q : Point C) : Point C := negPt (Spec.Weierstrass.add P Q)

theorem Scl.neg {x n F : Fe C} {Q : Point C} (h : Scl C x n F Q) : Scl C x (-n) F (negPt Q) := by
  obtain ⟨hF, a, b, rfl, hx, hn⟩ := h
  exact ⟨hF, a, -b, rfl, hx, by rw [hn]; grind⟩

/-- A chord at a common scale, from any `l` whose product with the difference of the abscissas is `Q`. -/
theorem pair_pt (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {xa ma xb mb l Q F q2 q3 : Fe C} {Pa Pb : Point C}
    (ha : Scl C xa ma F Pa) (hb : Scl C xb mb F Pb) (hQ : Q ≠ 0) (hl : l * (xb - xa) = Q)
    (hd : afx Pa ≠ afx Pb) (e2 : q2 = (Q + Q) * (Q + Q)) (e3 : q3 = (Q + Q) * (Q + Q) * Q) :
    Scl C (chordF xa ma xb mb l q2 q3).1 (chordF xa ma xb mb l q2 q3).2 ((Q + Q) * F) (nad Pa Pb) := by
  obtain ⟨ea, hxa, hma⟩ := scl_affine ha
  obtain ⟨eb, hxb, hmb⟩ := scl_affine hb
  have hF := ha.1
  rw [nad, ea, eb]
  rw [hxa, hxb] at hl
  rw [hxa, hma, hxb, hmb, e2, e3]
  refine chordF_scl (μ := 2) hC hd ?_ ?_ ?_ ?_
  · rw [show Q + Q = 2 * Q by grind]; exact hC.mul_ne_zero (hC.mul_ne_zero h2 hQ) hF
  · grind
  · grind
  · rw [← hl]; grind

/-- A chord of two leaves. -/
theorem leaf_pt (hC : Law C) {xa ma xb mb l Q : Fe C} (hQ : Q ≠ 0) (hl : l * (xb - xa) = Q) (hd : xa ≠ xb) :
    Scl C (chordF xa ma xb mb l (Q * Q) (Q * Q * Q)).1 (chordF xa ma xb mb l (Q * Q) (Q * Q * Q)).2 Q
      (nad (.affine xa ma) (.affine xb mb)) := by
  have h := chordF_scl (C := C) (xa := xa) (ya := ma) (xb := xb) (yb := mb) (F := 1) (G := Q) (μ := 1) (l := l)
    (q2 := Q * Q) (q3 := Q * Q * Q) hC hd hQ (by grind) (by grind) (by rw [← hl]; grind)
  have e1 : ∀ x : Fe C, x * (1 * 1) = x := fun x => by grind
  have e2 : ∀ x : Fe C, 1 * x * (1 * 1 * 1) = x := fun x => by grind
  simp only [e1, e2] at h
  exact h

theorem chW_eq (xa ma xb mb l q2 q3 : Fe C) :
    chW ((xa + xb) * q2) ((mb - ma) * l) (ma + mb) q3 = chordF xa ma xb mb l q2 q3 := by
  simp only [chW, VG.Proof.Weierstrass.chordF, Prod.mk.injEq, true_and]; grind

variable {V : Nat → Nat → Nat → Fe C} {S : SEnv C.p} {R : Nat → Fe C}

/-- Leaf `i` of lane `l`. -/
def T8 (V : Nat → Nat → Nat → Fe C) (l i : Nat) : Point C := .affine (V 0 i l) (V 1 i l)
/-- The leaves' pairs, the pairs' pairs, and a lane's sum. -/
def S8 (V : Nat → Nat → Nat → Fe C) (l j : Nat) : Point C := nad (T8 V l (2 * j)) (T8 V l (2 * j + 1))
def A8 (V : Nat → Nat → Nat → Fe C) (l j : Nat) : Point C := nad (S8 V l (2 * j)) (S8 V l (2 * j + 1))
def B8 (V : Nat → Nat → Nat → Fe C) (l : Nat) : Point C := nad (A8 V l 0) (A8 V l 1)

/-- What a lane needs of its points: a chord's two points have distinct abscissas. -/
structure LaneOk8 (V : Nat → Nat → Nat → Fe C) (l : Nat) : Prop where
  t : ∀ j < 4, V 0 (2 * j) l ≠ V 0 (2 * j + 1) l
  s : ∀ j < 2, afx (S8 V l (2 * j)) ≠ afx (S8 V l (2 * j + 1))
  a : afx (A8 V l 0) ≠ afx (A8 V l 1)

/-- What the first phases leave of a lane: the difference `d` and the sum of two points' abscissas, the same of their
ordinates, and `d` times the points' scale. -/
def Lane5 (S : SEnv C.p) (l : Nat) (Pa Pb : Point C) : Prop :=
  ∃ xa na xb nb F, Scl C xa na F Pa ∧ Scl C xb nb F Pb ∧ S 7 l = xa + xb ∧ S 3 l = xb - xa ∧ S 10 l = na + nb ∧
    S 8 l = nb - na ∧ S 6 l = (xb - xa) * F

theorem lane5 (hC : Law C) (h2 : (2 : Fe C) ≠ 0) (S : SEnv C.p) (R R1 R2 R3 R4 R5 : Nat → Fe C) {l : Nat} (h : LaneOk8 V l) :
    Lane5 (runS V ph5 (runS V ph4 (runS V ph3 (runS V ph2 (runS V ph1 (runS V ph0 S R) R1) R2) R3) R4) R5) l
      (A8 V l 0) (A8 V l 1) := by
  have h0 := ph0_ok (V := V) (S := S) (R := R) l
  generalize runS V ph0 S R = S0 at h0 ⊢
  have hd : ∀ j < 4, V 0 (2 * j + 1) l - V 0 (2 * j) l ≠ 0 := fun j hj e => h.t j hj (eq_of_sub_eq_zero' e).symm
  obtain ⟨a0, a1⟩ := h0 0 (by decide); obtain ⟨b0, b1⟩ := h0 1 (by decide)
  obtain ⟨c0, c1⟩ := h0 2 (by decide); obtain ⟨d0, d1⟩ := h0 3 (by decide)
  have k0 := hd 0 (by decide); have k1 := hd 1 (by decide); have k2 := hd 2 (by decide); have k3 := hd 3 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, Nat.zero_add] at a0 a1 b0 b1 c0 c1 d0 d1 k0 k1 k2 k3
  obtain ⟨p6, p2, po, p4, p0, p8, p9⟩ := ph1_ok (V := V) (S := S0) (R := R1) l _ rfl
  generalize hq : S0 4 l * (S0 2 l * S0 0 l) * S0 6 l = q at p6 p2 po
  generalize runS V ph1 S0 R1 = S1 at p6 p2 po p4 p0 p8 p9 ⊢
  have hq0 : q ≠ 0 := by
    rw [← hq, a0, b0, c0, d0]; exact hC.mul_ne_zero (hC.mul_ne_zero k2 (hC.mul_ne_zero k1 k0)) k3
  obtain ⟨r0, r1, r2, r3, r6⟩ := ph2_ok (V := V) (S := S1) (R := R2) l
  generalize runS V ph2 S1 R2 = S2 at r0 r1 r2 r3 r6 ⊢
  have o0 := po 0 (by decide); have o1 := po 1 (by decide); have o2 := po 2 (by decide); have o3 := po 3 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, Nat.zero_add] at o0 o1 o2 o3 r0 r1 r2 r3
  rw [o0, a1, p2, chW_eq] at r0; rw [o1, b1, p2, chW_eq] at r1; rw [o2, c1, p2, chW_eq] at r2
  rw [o3, d1, p2, chW_eq] at r3
  have s0 := leaf_pt hC (l := S1 4 l) (xa := V 0 0 l) (xb := V 0 1 l) (ma := V 1 0 l) (mb := V 1 1 l) hq0 (by rw [p4, ← hq, a0, b0, c0, d0]; grind) (h.t 0 (by decide))
  have s1 := leaf_pt hC (l := S1 0 l) (xa := V 0 2 l) (xb := V 0 3 l) (ma := V 1 2 l) (mb := V 1 3 l) hq0 (by rw [p0, ← hq, a0, b0, c0, d0]; grind) (h.t 1 (by decide))
  have s2 := leaf_pt hC (l := S1 8 l) (xa := V 0 4 l) (xb := V 0 5 l) (ma := V 1 4 l) (mb := V 1 5 l) hq0 (by rw [p8, ← hq, a0, b0, c0, d0]; grind) (h.t 2 (by decide))
  have s3 := leaf_pt hC (l := S1 9 l) (xa := V 0 6 l) (xb := V 0 7 l) (ma := V 1 6 l) (mb := V 1 7 l) hq0 (by rw [p9, ← hq, a0, b0, c0, d0]) (h.t 3 (by decide))
  rw [← r0] at s0; rw [← r1] at s1; rw [← r2] at s2; rw [← r3] at s3
  change Scl C _ _ _ (S8 V l 0) at s0; change Scl C _ _ _ (S8 V l 1) at s1
  change Scl C _ _ _ (S8 V l 2) at s2; change Scl C _ _ _ (S8 V l 3) at s3
  dsimp only at s0 s1 s2 s3
  have g01 := scl_sub_ne hC s0 s1 (h.s 0 (by decide))
  have g23 := scl_sub_ne hC s2 s3 (h.s 1 (by decide))
  obtain ⟨u3, u1, u7, u5, u8, u0, u10, u9, u6⟩ := ph3_ok (V := V) (S := S2) (R := R3) l
  generalize runS V ph3 S2 R3 = S3 at u3 u1 u7 u5 u8 u0 u10 u9 u6 ⊢
  obtain ⟨v0, v1, v6⟩ := ph4_ok (V := V) (S := S3) (R := R4) l _ rfl
  rw [u3, u0, u8, chW_eq] at v0; rw [u7, u9, u10, chW_eq] at v1
  rw [u6, r6, p6] at v6
  generalize runS V ph4 S3 R4 = S4 at v0 v1 v6 ⊢
  have hQ : S3 5 l * S3 1 l ≠ 0 := by rw [u5, u1]; exact hC.mul_ne_zero g23 g01
  have w0 := pair_pt hC h2 (l := S3 5 l) s0 s1 hQ (by rw [u1]) (h.s 0 (by decide)) rfl rfl
  have w1 := pair_pt hC h2 (l := S3 1 l) s2 s3 hQ (by rw [u5]; grind) (h.s 1 (by decide)) rfl rfl
  rw [← v0] at w0; rw [← v1] at w1
  obtain ⟨z7, z3, z10, z8, z6⟩ := ph5_ok (V := V) (S := S4) (R := R5) l
  generalize runS V ph5 S4 R5 = S5 at z7 z3 z10 z8 z6 ⊢
  exact ⟨_, _, _, _, _, w0, w1, z7, z3, z10, z8, by rw [z6, v6]; grind⟩

/-- The odd lanes' sums across the halves, the even lanes' with them, and both halves'. -/
def P8 (V : Nat → Nat → Nat → Fe C) (h t : Nat) : Point C := nad (B8 V (4 * h + t)) (B8 V ((4 * h + t + 4) % 8))
def Q8 (V : Nat → Nat → Nat → Fe C) (h t : Nat) : Point C := nad (P8 V h (t + 1)) (negPt (B8 V (4 * h + t)))
def W8 (V : Nat → Nat → Nat → Fe C) (t : Nat) : Point C := nad (Q8 V 0 t) (Q8 V 1 t)

/-- What the comb needs of its points. -/
structure Ok8 (V : Nat → Nat → Nat → Fe C) : Prop where
  lane : ∀ l < 8, LaneOk8 V l
  p : ∀ h < 2, ∀ t < 2, afx (B8 V (4 * h + (2 * t + 1))) ≠ afx (B8 V ((4 * h + (2 * t + 1) + 4) % 8))
  q : ∀ h < 2, ∀ t < 2, afx (P8 V h (2 * t + 1)) ≠ afx (negPt (B8 V (4 * h + 2 * t)))
  w : ∀ t < 2, afx (Q8 V 0 (2 * t)) ≠ afx (Q8 V 1 (2 * t))
  j : JoinOk (W8 V 2) (W8 V 0)

theorem prod_ne (hC : Law C) {a b c d e f g h : Fe C} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0) : a * b * c * d * e * f * g * h ≠ 0 :=
  hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero
    (hC.mul_ne_zero ha hb) hc) hd) he) hf) hg) hh

/-- Every lane's sum, at the scale `G + G` for the `G` in every lane of slot 6. -/
theorem lanes7 (hC : Law C) (h2 : (2 : Fe C) ≠ 0) (S : SEnv C.p) (R R' : Nat → Fe C)
    (h : ∀ l < 8, Lane5 S l (A8 V l 0) (A8 V l 1)) (ho : ∀ l < 8, LaneOk8 V l) :
    ∃ G : Fe C, G ≠ 0 ∧ ∀ l < 8, runS V ph7 (runS V ph6 S R) R' 6 l = G ∧
      Scl C (runS V ph7 (runS V ph6 S R) R' 7 l) (runS V ph7 (runS V ph6 S R) R' 10 l) (G + G) (B8 V l) := by
  have hs : ∀ l < 8, S 6 l ≠ 0 := fun l hl => by
    obtain ⟨xa, na, xb, nb, F, ha, hb, -, -, -, -, e⟩ := h l hl
    rw [e]; exact hC.mul_ne_zero (scl_sub_ne hC ha hb (ho l hl).a) ha.1
  have h6 := ph6_ok (V := V) (S := S) (R := R)
  have hP := prod_ne hC (hs 0 (by decide)) (hs 1 (by decide)) (hs 2 (by decide)) (hs 3 (by decide)) (hs 4 (by decide))
    (hs 5 (by decide)) (hs 6 (by decide)) (hs 7 (by decide))
  dsimp only at h6
  generalize S 6 0 * S 6 1 * S 6 2 * S 6 3 * S 6 4 * S 6 5 * S 6 6 * S 6 7 = G at h6 hP
  generalize runS V ph6 S R = S6 at h6 ⊢
  refine ⟨G, hP, fun l hl => ?_⟩
  obtain ⟨e1, hf⟩ := h6 l hl
  obtain ⟨xa, na, xb, nb, F, ha, hb, e7, e3, e10, e8, e6⟩ := h l hl
  obtain ⟨p, p6⟩ := ph7_ok (V := V) (S := S6) (R := R') l _ rfl
  have hc := chW_eq xa na xb nb (S6 1 l)
  rw [hf 7 (by decide), hf 8 (by decide), hf 10 (by decide), hf 3 (by decide), e7, e3, e10, e8, hc] at p
  rw [hf 6 (by decide), e1] at p6
  generalize runS V ph7 S6 R' = S7 at p p6 ⊢
  have hQ : (xb - xa) * S6 1 l ≠ 0 := by
    intro e; apply hP; rw [← e1, e6, show (xb - xa) * F * S6 1 l = F * ((xb - xa) * S6 1 l) by grind, e]; grind
  have w := pair_pt hC h2 (l := S6 1 l) ha hb hQ (by grind) (ho l hl).a rfl rfl
  rw [← p] at w
  refine ⟨p6, ?_⟩
  rwa [show ((xb - xa) * S6 1 l + (xb - xa) * S6 1 l) * F = G + G by rw [← e1, e6]; grind] at w

/-- What `pa` leaves of half `h`: the differences and the sums of the two pairs of points `Pa t`, `Pb t` at the scale `F`. -/
def HalfP (S : SEnv C.p) (h : Nat) (F : Fe C) (Pa Pb : Nat → Point C) : Prop :=
  ∀ t < 2, ∃ xa na xb nb, Scl C xa na F (Pa t) ∧ Scl C xb nb F (Pb t) ∧ S 10 (4 * h + t) = xb - xa ∧
    S 10 (4 * h + 2 + t) = nb - na ∧ S 8 (4 * h + t) = xa + xb ∧ S 8 (4 * h + 2 + t) = na + nb

/-- `pa`, in both halves. -/
theorem pa_pt (hC : Law C) (h2 : (2 : Fe C) ≠ 0) (S : SEnv C.p) (R : Nat → Fe C) {G : Fe C} (hG : G ≠ 0)
    (h : ∀ l < 8, S 6 l = G ∧ Scl C (S 7 l) (S 10 l) (G + G) (B8 V l)) (ho : Ok8 V) :
    ∃ G' : Fe C, G' ≠ 0 ∧ ∀ h < 2, runS V pa S R 3 (4 * h + 3) = G' ∧
      HalfP (runS V pa S R) h (G' + G') (fun t => P8 V h (2 * t + 1)) (fun t => negPt (B8 V (4 * h + 2 * t))) := by
  have hd1 := scl_sub_ne hC (h 1 (by decide)).2 (h 5 (by decide)).2 (ho.p 0 (by decide) 0 (by decide))
  have hd3 := scl_sub_ne hC (h 3 (by decide)).2 (h 7 (by decide)).2 (ho.p 0 (by decide) 1 (by decide))
  have hq := hC.mul_ne_zero hd1 hd3
  obtain ⟨q, eq⟩ : ∃ q, (S 7 5 - S 7 1) * (S 7 7 - S 7 3) = q := ⟨_, rfl⟩
  rw [eq] at hq
  refine ⟨G * (q + q), hC.mul_ne_zero hG (two_ne hC h2 hq), fun h' hh => ?_⟩
  have eq' : (S 7 ((4 * h' + 5) % 8) - S 7 (4 * h' + 1)) * (S 7 ((4 * h' + 7) % 8) - S 7 (4 * h' + 3)) = q := by
    have : h' = 0 ∨ h' = 1 := by omega
    rcases this with rfl | rfl
    · exact eq
    · rw [← eq]; simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod]; grind
  have a := pa_ok (V := V) (S := S) (R := R) h' hh _ _ q _ _ rfl rfl eq' rfl rfl
  have p1 := pair_pt hC h2 (l := S 7 ((4 * h' + 7) % 8) - S 7 (4 * h' + 3)) (h (4 * h' + 1) (by omega)).2
    (h ((4 * h' + 5) % 8) (by omega)).2 hq (by rw [← eq']; grind) (ho.p h' hh 0 (by decide)) rfl
    (q3 := q * ((q + q) * (q + q))) (by grind)
  have p3 := pair_pt hC h2 (l := S 7 ((4 * h' + 5) % 8) - S 7 (4 * h' + 1)) (h (4 * h' + 3) (by omega)).2
    (h ((4 * h' + 7) % 8) (by omega)).2 hq (by rw [← eq']) (ho.p h' hh 1 (by decide)) rfl
    (q3 := q * ((q + q) * (q + q))) (by grind)
  have b0 := Scl.neg ((h (4 * h') (by omega)).2.lift hC (two_ne hC h2 hq))
  have b2 := Scl.neg ((h (4 * h' + 2) (by omega)).2.lift hC (two_ne hC h2 hq))
  have eF : (q + q) * (G + G) = G * (q + q) + G * (q + q) := by grind
  have eF' : (G + G) * (q + q) = G * (q + q) + G * (q + q) := by grind
  rw [eF] at p1 p3
  rw [eF'] at b0 b2
  have e3 : ∀ n : Fe C, n * (q * ((q + q) * (q + q)) + q * ((q + q) * (q + q))) = n * ((q + q) * (q + q) * (q + q)) :=
    fun n => by grind
  dsimp only at a
  simp only [e3] at a
  generalize runS V pa S R = Sa at a ⊢
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := a
  refine ⟨by rw [a8, (h (4 * h') (by omega)).1], fun t ht => ?_⟩
  match t, ht with
  | 0, _ => exact ⟨_, _, _, _, p1, b0, a0, a2, a4, a6⟩
  | 1, _ => exact ⟨_, _, _, _, p3, b2, a1, a3, a5, a7⟩

/-- `pb`, in both halves. -/
theorem pb_pt (hC : Law C) (h2 : (2 : Fe C) ≠ 0) (S : SEnv C.p) (R : Nat → Fe C) {G : Fe C} (hG : G ≠ 0)
    {Pa Pb : Nat → Nat → Point C} (h : ∀ h < 2, S 3 (4 * h + 3) = G ∧ HalfP S h (G + G) (Pa h) (Pb h))
    (hd : ∀ h < 2, ∀ t < 2, afx (Pa h t) ≠ afx (Pb h t)) :
    ∃ G' : Fe C, G' ≠ 0 ∧ ∀ h < 2, runS V pb S R 7 (4 * h + 3) = G' ∧ ∀ t < 2,
      Scl C (runS V pb S R 8 (4 * h + t)) (runS V pb S R 8 (4 * h + 2 + t)) (G' + G') (nad (Pa h t) (Pb h t)) := by
  have hn : ∀ h' < 2, ∀ t < 2, S 10 (4 * h' + t) ≠ 0 := fun h' hh t ht => by
    obtain ⟨xa, na, xb, nb, ha, hb, e, -⟩ := (h h' hh).2 t ht
    rw [e]; exact scl_sub_ne hC ha hb (hd h' hh t ht)
  obtain ⟨q, eq⟩ : ∃ q, S 10 0 * S 10 1 * (S 10 4 * S 10 5) = q := ⟨_, rfl⟩
  have hq : q ≠ 0 := eq ▸ hC.mul_ne_zero (hC.mul_ne_zero (hn 0 (by decide) 0 (by decide)) (hn 0 (by decide) 1 (by decide)))
    (hC.mul_ne_zero (hn 1 (by decide) 0 (by decide)) (hn 1 (by decide) 1 (by decide)))
  refine ⟨G * (q + q), hC.mul_ne_zero hG (two_ne hC h2 hq), fun h' hh => ?_⟩
  have eq' : S 10 (4 * h') * S 10 (4 * h' + 1) * (S 10 ((4 * h' + 4) % 8) * S 10 ((4 * h' + 5) % 8)) = q := by
    have : h' = 0 ∨ h' = 1 := by omega
    rcases this with rfl | rfl
    · exact eq
    · rw [← eq]; simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod]; grind
  have b := pb_ok (V := V) (S := S) (R := R) h' hh q _ _ eq' rfl rfl
  dsimp only at b
  obtain ⟨hG', hp⟩ := h h' hh
  obtain ⟨xa, na, xb, nb, ha, hb, e1, e2, e3, e4⟩ := hp 0 (by decide)
  obtain ⟨xa', na', xb', nb', ha', hb', e1', e2', e3', e4'⟩ := hp 1 (by decide)
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at e1 e2 e3 e4 e1' e2' e3' e4'
  generalize S 10 ((4 * h' + 4) % 8) * S 10 ((4 * h' + 5) % 8) = o at b eq'
  have p1 := pair_pt hC h2 (l := S 10 (4 * h' + 1) * o) ha hb hq (by rw [← eq', ← e1]; grind) (hd h' hh 0 (by decide)) rfl
    (q3 := q * ((q + q) * (q + q))) (by grind)
  have p2 := pair_pt hC h2 (l := S 10 (4 * h') * o) ha' hb' hq (by rw [← eq', ← e1']; grind) (hd h' hh 1 (by decide)) rfl
    (q3 := q * ((q + q) * (q + q))) (by grind)
  rw [show (q + q) * (G + G) = G * (q + q) + G * (q + q) by grind] at p1 p2
  generalize runS V pb S R = Sb at b ⊢
  obtain ⟨b0, b1, b2, b3, b4⟩ := b
  refine ⟨by rw [b4, hG'], fun t ht => ?_⟩
  simp only [VG.Proof.Weierstrass.chordF, ← e2, ← e3, ← e4, ← e2', ← e3', ← e4', ← Lean.Grind.Semiring.mul_assoc] at p1 p2
  simp only [← Lean.Grind.Semiring.mul_assoc] at b0 b1 b2 b3
  match t, ht with
  | 0, _ =>
    show Scl C (Sb 8 (4 * h')) (Sb 8 (4 * h' + 2)) _ _
    rw [b0, b2]; exact p1
  | 1, _ =>
    show Scl C (Sb 8 (4 * h' + 1)) (Sb 8 (4 * h' + 3)) _ _
    rw [b1, b3]; exact p2

/-- The result of `pd`, `(x W, y W, W)`, for minus four times `R` and `T`. -/
theorem pd_pt (hC : Law C) (ha : (Fin.ofNat C.p C.a : Fe C) = -3) (h2 : (2 : Fe C) ≠ 0) (S : SEnv C.p) (R' : Nat → Fe C)
    {G : Fe C} {Q T : Point C} (hG : G ≠ 0) (hQ : Scl C (S 1 1) (S 1 3) (G + G) Q) (hT : Scl C (S 1 0) (S 1 2) (G + G) T)
    (hc : S 3 3 = (G + G) * (G + G)) (hg : S 8 3 = G) (hJ : JoinOk Q T) :
    ∃ W : Fe C, W ≠ 0 ∧ runS V pd S R' 6 0 = afx (joinPt Q T) * W ∧ runS V pd S R' 6 1 = afy (joinPt Q T) * W ∧
      runS V pd S R' 6 2 = W ∧ joinPt Q T = .affine (afx (joinPt Q T)) (afy (joinPt Q T)) := by
  have hF := two_ne hC h2 hG
  obtain ⟨r0, r1, r2⟩ := pd_ok (V := V) (S := S) (R := R')
  rw [hg] at r0 r1 r2
  generalize runS V pd S R' = r at r0 r1 r2 ⊢
  have e1 := P384Tree.quadV_last (S 1 1) (S 1 3) 1 1 (S 1 0) (S 1 2) (S 3 3) (S 3 3 * G)
  rw [Fin.mul_one, P384Tree.quadV_ff] at e1
  rw [P384Tree.quadV_unit_last, e1] at r0 r1 r2
  obtain ⟨Z, hZ, hR, hz, he, -⟩ := join_step (Z := 1) (z := 1) (e := 1) (C' := S 3 3) hC ha h2
    hC.one_ne_zero (by rw [Fin.mul_one]; exact hQ) (by grind) (by grind) (by rw [hc]; grind) hc hT hJ
  generalize VG.Proof.Weierstrass.quadF (S 1 1) (S 1 3) 1 1 (S 3 3) (S 1 0) (S 1 2) (S 3 3) = q at hR hz he r0 r1 r2
  obtain ⟨eJ, hx3, hn3⟩ := scl_affine hR
  dsimp only at r0 r1 r2
  have h4 : (4 : Fe C) ≠ 0 := by rw [show (4 : Fe C) = 2 * 2 by grind]; exact hC.mul_ne_zero h2 h2
  refine ⟨r 6 2, ?_, ?_, ?_, rfl, eJ⟩
  · rw [r2, hz, he, hc, P384Tree.icf_4, show ∀ y : Fe C, y + y + y + y = 4 * y from fun y => by grind]
    exact hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero hF hF) (hC.mul_ne_zero hZ hZ))
      (hC.mul_ne_zero h4 (hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero hZ hZ) hZ)
        (hC.mul_ne_zero (hC.mul_ne_zero hF hF) hG)))
  · rw [r0, r2, hz, he, hc, P384Tree.icf_4, hx3]
    generalize afx _ = x
    grind
  · rw [r1, r2, hz, he, hc, P384Tree.icf_4, hn3]
    generalize afy _ = y
    grind

/-- The comb's steps: `(x W, y W, W)` for minus four times `W8 2` and `W8 0`, in lanes 0 to 2 of slot 6. -/
theorem comb_pt (hC : Law C) (ha : (Fin.ofNat C.p C.a : Fe C) = -3) (h2 : (2 : Fe C) ≠ 0) (S : SEnv C.p)
    (R : Nat → Fe C) (ho : Ok8 V) :
    let J := joinPt (W8 V 2) (W8 V 0)
    ∃ W : Fe C, W ≠ 0 ∧ runS V ops S R 6 0 = afx J * W ∧ runS V ops S R 6 1 = afy J * W ∧ runS V ops S R 6 2 = W ∧
      J = .affine (afx J) (afy J) := by
  dsimp only
  unfold ops
  obtain ⟨R1, e⟩ := runS_append (V := V) ph0 _ S R; rw [e]; clear e
  obtain ⟨R2, e⟩ := runS_append (V := V) ph1 _ (runS V ph0 S R) R1; rw [e]; clear e
  obtain ⟨R3, e⟩ := runS_append (V := V) ph2 _ (runS V ph1 (runS V ph0 S R) R1) R2; rw [e]; clear e
  obtain ⟨R4, e⟩ := runS_append (V := V) ph3 _ (runS V ph2 (runS V ph1 (runS V ph0 S R) R1) R2) R3; rw [e]; clear e
  obtain ⟨R5, e⟩ := runS_append (V := V) ph4 _ (runS V ph3 (runS V ph2 (runS V ph1 (runS V ph0 S R) R1) R2) R3) R4
  rw [e]; clear e
  obtain ⟨R6, e⟩ := runS_append (V := V) ph5 _
    (runS V ph4 (runS V ph3 (runS V ph2 (runS V ph1 (runS V ph0 S R) R1) R2) R3) R4) R5
  rw [e]; clear e
  have h5 := fun l hl => lane5 (V := V) hC h2 S R R1 R2 R3 R4 R5 (ho.lane l hl)
  generalize runS V ph5 (runS V ph4 (runS V ph3 (runS V ph2 (runS V ph1 (runS V ph0 S R) R1) R2) R3) R4) R5 = S5 at h5 ⊢
  obtain ⟨R7, e⟩ := runS_append (V := V) ph6 _ S5 R6; rw [e]; clear e
  obtain ⟨R8, e⟩ := runS_append (V := V) ph7 _ (runS V ph6 S5 R6) R7; rw [e]; clear e
  obtain ⟨G, hG, h7⟩ := lanes7 hC h2 S5 R6 R7 h5 ho.lane
  generalize runS V ph7 (runS V ph6 S5 R6) R7 = S7 at h7 ⊢
  obtain ⟨R9, e⟩ := runS_append (V := V) pa _ S7 R8; rw [e]; clear e
  obtain ⟨Ga, hGa, ha7⟩ := pa_pt hC h2 S7 R8 hG h7 ho
  generalize runS V pa S7 R8 = Sa at ha7 ⊢
  obtain ⟨R10, e⟩ := runS_append (V := V) pb _ Sa R9; rw [e]; clear e
  obtain ⟨Gb, hGb, hb⟩ := pb_pt (V := V) hC h2 Sa R9 hGa ha7 ho.q
  generalize runS V pb Sa R9 = Sb at hb ⊢
  obtain ⟨R11, e⟩ := runS_append (V := V) pc pd Sb R10; rw [e]; clear e
  obtain ⟨g0, q0⟩ := hb 0 (by decide)
  obtain ⟨-, q1⟩ := hb 1 (by decide)
  have q00 : Scl C (Sb 8 0) (Sb 8 2) (Gb + Gb) (Q8 V 0 0) := q0 0 (by decide)
  have q02 : Scl C (Sb 8 1) (Sb 8 3) (Gb + Gb) (Q8 V 0 2) := q0 1 (by decide)
  have q10 : Scl C (Sb 8 4) (Sb 8 6) (Gb + Gb) (Q8 V 1 0) := q1 0 (by decide)
  have q12 : Scl C (Sb 8 5) (Sb 8 7) (Gb + Gb) (Q8 V 1 2) := q1 1 (by decide)
  have w0 := ho.w 0 (by decide); have w1 := ho.w 1 (by decide)
  have hq := hC.mul_ne_zero (scl_sub_ne hC q00 q10 w0) (scl_sub_ne hC q02 q12 w1)
  have c := pc_ok (V := V) (S := Sb) (R := R10) _ _ _ _ _ rfl rfl rfl rfl rfl
  dsimp only at c
  have p0 := pair_pt hC h2 (l := Sb 8 5 - Sb 8 1) q00 q10 hq (by grind) w0 rfl
    (q3 := (Sb 8 4 - Sb 8 0) * (Sb 8 5 - Sb 8 1) * (((Sb 8 4 - Sb 8 0) * (Sb 8 5 - Sb 8 1) + (Sb 8 4 - Sb 8 0) * (Sb 8 5 - Sb 8 1)) *
      ((Sb 8 4 - Sb 8 0) * (Sb 8 5 - Sb 8 1) + (Sb 8 4 - Sb 8 0) * (Sb 8 5 - Sb 8 1)))) (Lean.Grind.CommSemiring.mul_comm _ _)
  have p2 := pair_pt hC h2 (l := Sb 8 4 - Sb 8 0) q02 q12 hq (by grind) w1 rfl
    (q3 := (Sb 8 4 - Sb 8 0) * (Sb 8 5 - Sb 8 1) * (((Sb 8 4 - Sb 8 0) * (Sb 8 5 - Sb 8 1) + (Sb 8 4 - Sb 8 0) * (Sb 8 5 - Sb 8 1)) *
      ((Sb 8 4 - Sb 8 0) * (Sb 8 5 - Sb 8 1) + (Sb 8 4 - Sb 8 0) * (Sb 8 5 - Sb 8 1)))) (Lean.Grind.CommSemiring.mul_comm _ _)
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
  rw [← c0, ← c2] at p0; rw [← c1, ← c3] at p2
  rw [show Sb 7 3 = Gb from g0] at c4 c5
  generalize (Sb 8 4 - Sb 8 0) * (Sb 8 5 - Sb 8 1) = q at hq p0 p2 c4 c5
  have eF : (q + q) * (Gb + Gb) = Gb * (q + q) + Gb * (q + q) := by grind
  rw [eF] at p0 p2
  exact pd_pt hC ha h2 _ R11 (hC.mul_ne_zero hGb (two_ne hC h2 hq)) p2 p0 c4 c5 ho.j

end VG.Proof.Fe48.X86_64.P384Half

namespace VG.Proof.Fe48.X86_64.P384Half

/-!
## The comb's points as signed digits

Every point of the comb is a signed sum of the scalar's digits (`P384Digits.lean`), so `pairOk` checks that a chord's two
points have distinct abscissas whatever the scalar.
-/

open VG Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Terms
open VG.Proof.Fe48.X86_64.P384Tree (joinPt JoinOk)
open VG.Proof.Fe48.X86_64.P384Digits (hHi_384)

namespace D

/-- Leaf `i` of lane `l = 4 h + t`: minus the digit of comb `i + 8 h` in round `t`. -/
def leaf (l i : Nat) : List (Nat × Nat × Int) :=
  (List.range 6).map fun j => (((i + 8 * (l / 4)) * 6 + j) * 4 + l % 4, ((i + 8 * (l / 4)) * 6 + j) * 4, -1)

def S (l j : Nat) := nadd (leaf l (2 * j)) (leaf l (2 * j + 1))
def A (l j : Nat) := nadd (S l (2 * j)) (S l (2 * j + 1))
def B (l : Nat) := nadd (A l 0) (A l 1)
def Po (h t : Nat) := nadd (B (4 * h + t)) (B ((4 * h + t + 4) % 8))
def Q (h t : Nat) := nadd (Po h (t + 1)) (wneg (B (4 * h + t)))
def W (t : Nat) := nadd (Q 0 t) (Q 1 t)
def J := P384Digits.W.join (W 2) (W 0)

/-- Every chord of lane `l`. -/
noncomputable def laneOk (n l : Nat) : Bool :=
  (List.range 4).all (fun j => pairOk n (leaf l (2 * j)) (leaf l (2 * j + 1))) &&
  (List.range 2).all (fun j => pairOk n (S l (2 * j)) (S l (2 * j + 1))) && pairOk n (A l 0) (A l 1)

/-- The chords across the lanes of half `h`. -/
noncomputable def halfOk (n h : Nat) : Bool :=
  (List.range 2).all fun t => pairOk n (B (4 * h + (2 * t + 1))) (B ((4 * h + (2 * t + 1) + 4) % 8)) &&
    pairOk n (Po h (2 * t + 1)) (wneg (B (4 * h + 2 * t)))

end D

theorem wsum_leaf8 (B l i : Nat) : wsum B (D.leaf l i) = -1 * hDig B 6 4 (i + 8 * (l / 4)) (l % 4) := by
  rw [D.leaf, wsum_range]; rfl

/-- The comb's terms are every bit's sign, the scalar `2 B + 1 − 2^384`. -/
theorem wsum_J8 (B : Nat) : wsum B D.J = hHi B 6 4 16 0 := by
  simp only [D.J, D.W, D.Q, D.Po, D.B, D.A, D.S, P384Digits.W.join, nadd, wsum_neg, wsum_dbl, wsum_append, wsum_leaf8,
    hHi, hRound, isum, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.zero_add]
  simp only [Int.pow_zero, Int.reducePow]
  omega

theorem lanes8_p384 : (List.range 8).all (D.laneOk Spec.P384.n) = true := by decide +kernel
theorem half8_p384 : (List.range 2).all (D.halfOk Spec.P384.n) = true := by decide +kernel
theorem w8_p384 : ((List.range 2).all fun t => pairOk Spec.P384.n (D.Q 0 (2 * t)) (D.Q 1 (2 * t))) = true := by decide +kernel
theorem j8_p384 : P384Digits.W.joinOk Spec.P384.n (D.W 2) (D.W 0) = true := by decide +kernel

section Points
variable {C : Curve} {P : Point C} (h : Half C P) (B : Nat) {V : Nat → Nat → Nat → Fe C}
  (hT : ∀ l < 8, ∀ i < 8, T8 V l i = zmul (wsum B (D.leaf l i)) P)
include h hT

theorem S8_pt {l : Nat} (hl : l < 8) {j : Nat} (hj : j < 4) : S8 V l j = zmul (wsum B (D.S l j)) P :=
  h.naddW B (hT l hl _ (by omega)) (hT l hl _ (by omega))
theorem A8_pt {l : Nat} (hl : l < 8) {j : Nat} (hj : j < 2) : A8 V l j = zmul (wsum B (D.A l j)) P :=
  h.naddW B (S8_pt h B hT hl (by omega)) (S8_pt h B hT hl (by omega))
theorem B8_pt {l : Nat} (hl : l < 8) : B8 V l = zmul (wsum B (D.B l)) P :=
  h.naddW B (A8_pt h B hT hl (by omega)) (A8_pt h B hT hl (by omega))
theorem B8_neg {l : Nat} (hl : l < 8) : negPt (B8 V l) = zmul (wsum B (wneg (D.B l))) P := by
  rw [B8_pt h B hT hl, wsum_neg, zmul_neg]
theorem P8_pt {i : Nat} (hi : i < 2) {t : Nat} (ht : t < 4) : P8 V i t = zmul (wsum B (D.Po i t)) P :=
  h.naddW B (B8_pt h B hT (by omega)) (B8_pt h B hT (by omega))
theorem Q8_pt {i : Nat} (hi : i < 2) {t : Nat} (ht : t < 3) : Q8 V i t = zmul (wsum B (D.Q i t)) P :=
  h.naddW B (P8_pt h B hT hi (by omega)) (B8_neg h B hT (by omega))
theorem W8_pt {t : Nat} (ht : t < 3) : W8 V t = zmul (wsum B (D.W t)) P :=
  h.naddW B (Q8_pt h B hT (by omega) ht) (Q8_pt h B hT (by omega) ht)

theorem ok8 (c1 : (List.range 8).all (D.laneOk C.n) = true) (c2 : (List.range 2).all (D.halfOk C.n) = true)
    (c3 : ((List.range 2).all fun t => pairOk C.n (D.Q 0 (2 * t)) (D.Q 1 (2 * t))) = true)
    (c4 : P384Digits.W.joinOk C.n (D.W 2) (D.W 0) = true) (hJ : ¬ (C.n : Int) ∣ wsum B D.J) : Ok8 V := by
  simp only [List.all_eq_true, List.mem_range, D.laneOk, D.halfOk, Bool.and_eq_true] at c1 c2 c3
  refine ⟨fun l hl => ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩, fun i hi t ht => ?_, fun i hi t ht => ?_, fun t ht => ?_, ?_⟩
  · show afx (T8 V l (2 * j)) ≠ afx (T8 V l (2 * j + 1))
    rw [hT l hl _ (by omega), hT l hl _ (by omega)]; exact h.pairW ((c1 l hl).1.1 j hj) B
  · rw [S8_pt h B hT hl (by omega), S8_pt h B hT hl (by omega)]; exact h.pairW ((c1 l hl).1.2 j hj) B
  · rw [A8_pt h B hT hl (by omega), A8_pt h B hT hl (by omega)]; exact h.pairW (c1 l hl).2 B
  · rw [B8_pt h B hT (by omega), B8_pt h B hT (by omega)]; exact h.pairW (c2 i hi t ht).1 B
  · rw [P8_pt h B hT hi (by omega), B8_neg h B hT (by omega)]; exact h.pairW (c2 i hi t ht).2 B
  · rw [Q8_pt h B hT (by omega) (by omega), Q8_pt h B hT (by omega) (by omega)]; exact h.pairW (c3 t ht) B
  · exact P384Digits.Half.joinOk h B (W8_pt h B hT (by decide)) (W8_pt h B hT (by decide)) c4 hJ

end Points

/-- The comb's result, from leaves that are minus the signed digits of `B = k + (2^384 − 1 − n) / 2` times `P = G / 2`:
`[k]G` in projective coordinates, for `0 < k < n`. -/
theorem comb_result8 {C : Curve} {P : Point C} (h : Half C P) (hordP : mul C.n P = .infinity)
    (ha : (Fin.ofNat C.p C.a : Fe C) = -3) (h2 : (2 : Fe C) ≠ 0) (hN : C.n ≤ 2 ^ 384)
    (c1 : (List.range 8).all (D.laneOk C.n) = true) (c2 : (List.range 2).all (D.halfOk C.n) = true)
    (c3 : ((List.range 2).all fun t => pairOk C.n (D.Q 0 (2 * t)) (D.Q 1 (2 * t))) = true)
    (c4 : P384Digits.W.joinOk C.n (D.W 2) (D.W 0) = true)
    {k : Nat} (hk0 : 0 < k) (hk : k < C.n) {V : Nat → Nat → Nat → Fe C} (S : SEnv C.p) (R : Nat → Fe C)
    (hT : ∀ l < 8, ∀ i < 8, T8 V l i = zmul (wsum (k + (2 ^ 384 - 1 - C.n) / 2) (D.leaf l i)) P) :
    ∃ W : Fe C, W ≠ 0 ∧ runS V Impl.Fe48.X86_64.P384Half.ops S R 6 0 = afx (mul k (G C)) * W ∧
      runS V Impl.Fe48.X86_64.P384Half.ops S R 6 1 = afy (mul k (G C)) * W ∧
      runS V Impl.Fe48.X86_64.P384Half.ops S R 6 2 = W ∧
      mul k (G C) = .affine (afx (mul k (G C))) (afy (mul k (G C))) := by
  have hfin : zmul (2 * (k : Int) - C.n) P = mul k (G C) := by
    have hf0 := hamb_final (N := 384) h.law h.onP h.dbl hordP hk hN (by decide) h.odd
    have e := hHi_zero (k + (2 ^ 384 - 1 - C.n) / 2) 6 4 16
    rw [hHi_384 hk hN h.odd, show 16 * 6 * 4 = 384 from rfl] at e
    rwa [← e] at hf0
  have hv : wsum (k + (2 ^ 384 - 1 - C.n) / 2) D.J = 2 * (k : Int) - C.n := by rw [wsum_J8, hHi_384 hk hN h.odd]
  generalize k + (2 ^ 384 - 1 - C.n) / 2 = B at hT hv
  have hJ : ¬ (C.n : Int) ∣ wsum B D.J := by
    rw [hv]; exact not_dvd_of_odd (by omega_using [h.odd]) (by omega_using [hk0]) (by omega_using [hk])
  have r := comb_pt h.law ha h2 S R (ok8 h B hT c1 c2 c3 c4 hJ)
  have e : joinPt (W8 V 2) (W8 V 0) = mul k (G C) := by
    rw [P384Digits.Half.joinW h B (W8_pt h B hT (by decide)) (W8_pt h B hT (by decide))]
    show zmul (wsum B D.J) P = _
    rw [hv, hfin]
  dsimp only at r
  rwa [e] at r

end VG.Proof.Fe48.X86_64.P384Half
