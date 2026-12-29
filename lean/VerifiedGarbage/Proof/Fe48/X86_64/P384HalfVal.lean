module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384HalfOps
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Tree

/-!
# P-384 on eight lanes: the values in the comb's slots

What the comb's steps compute as functions of a slot and a lane (`runS`), which is what they do to the elements at the places
(`evalOps_run`), in the form that its formulas are proved from.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Half

open VG VG.X86_64 VG.Proof.Fe48.X86_64
open VG.Proof.Fe48.X86_64.HalfC
open VG.Impl.Fe48.X86_64.P384Half
open VG.Proof.Fe48.X86_64.P384Tree (icf_one icf_m1 icf_2 icf_3 icf_4 icf_neg icf_nat)

variable {m : Nat} [NeZero m]

/-- `c` times `x`. -/
def cm (c : Int) (x : Fin m) : Fin m :=
  if c = 1 then x else if c = -1 then -x else if c = 2 then x + x else if c = 3 then x + x + x else if c = 4 then x + x + x + x
  else if c = -3 then -(x + x + x) else HalfC.icf c x

theorem icf_eq (c : Int) (x : Fin m) : HalfC.icf c x = P384Tree.icf c x := rfl

theorem cm_eq (c : Int) (x : Fin m) : cm c x = HalfC.icf c x := by
  unfold cm
  rw [icf_eq]
  split
  · rename_i h; subst h; exact (icf_one x).symm
  split
  · rename_i h; subst h; exact (icf_m1 x).symm
  split
  · rename_i h; subst h; exact (icf_2 x).symm
  split
  · rename_i h; subst h; exact (icf_3 x).symm
  split
  · rename_i h; subst h; exact (icf_4 x).symm
  split
  · rename_i h; subst h
    have := icf_neg 3 x
    have h3 := icf_nat 3 x
    rw [show ((3 : Nat) : Int) = 3 from rfl] at this h3
    rw [icf_3] at h3
    rw [this, h3]
  · rfl

/-- The values in the slots: of a slot and a lane. -/
abbrev SEnv (m : Nat) := Nat → Nat → Fin m

/-- A sum's terms in lane `k` of half `h`, added to `a`. -/
def sumT (S : SEnv m) (h k : Nat) : List Tm8 → Fin m → Fin m
  | [], a => a
  | t :: l, a => sumT S h k l (if t.m.testBit k then
      (if t.rep then cm t.c (S t.s (4 * h + t.p / 4 ^ k % 4)) else a + cm t.c (S t.s (4 * h + t.p / 4 ^ k % 4))) else a)

def sumS (S : SEnv m) (o : Sum8) (l : Nat) : Fin m :=
  match o.bias, o.ts with
  | true, ts => sumT S (l / 4) (l % 4) ts 0
  | false, t :: ts => sumT S (l / 4) (l % 4) ts (cm t.c (S t.s (4 * (l / 4) + t.p / 4 ^ (l % 4) % 4)))
  | false, [] => 0

def linS (S : SEnv m) : List Sum8 → SEnv m
  | [] => S
  | o :: os => fun s l => if s = o.d then sumS S o l else linS S os s l

/-- A step, from the slots and the registers' first element. -/
def stpS (S : SEnv m) (R : Nat → Fin m) : Op → SEnv m
  | .sel _ _ => S
  | .st o => fun s l => if s = o then R l else S s l
  | .pair a u => fun s l => if s = a then R l - S a l else if s = u then S a l + R l else S s l
  | .rise a b => fun s l => if s = b then (R l - S a l) * S b l else if s = a then S a l + R l else S s l
  | .chord a w n q => fun s l => if s = n then S n l * S q l + S a l * (2 * (S a l * S a l - S w l) - S w l)
      else if s = w then S a l * S a l - S w l else S s l
  | .mul a b o => fun s l => if s = o then S a l * S b l else S s l
  | .sqr a o => fun s l => if s = o then S a l * S a l else S s l
  | .lin os => linS S os
  | .swap a o => fun s l => if s = o then S a ((l + 4) % 8) else S s l

/-- The steps. -/
def runS (V : Nat → Nat → Nat → Fin m) : List Op → SEnv m → (Nat → Fin m) → SEnv m
  | [], S, _ => S
  | .sel a i :: l, S, _ => runS V l S (V a i)
  | op :: l, S, R => runS V l (stpS S R op) R

/-- What the values are of: slots are numbered to 10, and `f`: the registers' element is known. -/
def wfOp (f : Bool) : Op → Bool
  | .sel _ _ => true
  | .st o => f && decide (o ≤ 10)
  | .pair a u => f && decide (a ≤ 10 ∧ u ≤ 10 ∧ a ≠ u)
  | .rise a b => f && decide (a ≤ 10 ∧ b ≤ 10 ∧ a ≠ b)
  | .chord a w n q => decide (a ≤ 10 ∧ w ≤ 10 ∧ n ≤ 10 ∧ q ≤ 10 ∧ a ≠ w ∧ a ≠ n ∧ w ≠ n)
  | .mul a b o => decide (a ≤ 10 ∧ b ≤ 10 ∧ o ≤ 10)
  | .sqr a o => decide (a ≤ 10 ∧ o ≤ 10)
  | .lin os => os.all fun o => decide (o.d ≤ 10) && (o.bias || !o.ts.isEmpty) && o.ts.all fun t => decide (t.s ≤ 10)
  | .swap a o => decide (a ≤ 10 ∧ o ≤ 10)

def isSel : Op → Bool
  | .sel _ _ => true
  | _ => false

def wfOps : Bool → List Op → Bool
  | _, [] => true
  | f, op :: l => wfOp f op && wfOps (isSel op) l

/-- The elements at the places are the slots' values. -/
structure Sees (E : Nat → Nat → Fin m) (S : SEnv m) (R : Nat → Fin m) (f : Bool) : Prop where
  slot : ∀ s ≤ 10, ∀ l < 8, E (pS s) l = S s l
  bias : ∀ l < 8, E pB l = 0
  reg : f = true → ∀ l < 8, E 0 l = R l

theorem quad_get (f : Nat → List (Nat × Nat × Int)) (l : Nat) : (quad f).getD (l % 4) [] = f (l % 4) := by
  have : l % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize l % 4 = k at this
  match k, this with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem trV_cons (E : Nat → Nat → Fin m) (h b k : Nat) (c : Int) (l : List (Nat × Nat × Int)) :
    trV E h ((b, k, c) :: l) = HalfC.icf c (E b (4 * h + k)) + trV E h l := rfl
theorem trV_nil (E : Nat → Nat → Fin m) (h : Nat) : trV E h [] = 0 := rfl

theorem l4 (l : Nat) : 4 * (l / 4) + l % 4 = l := Nat.div_add_mod l 4

theorem pS_inj {a b : Nat} : (pS a = pS b) = (a = b) := by unfold pS; apply propext; omega
theorem pS_ne0 (a : Nat) : (pS a = 0) = False := by unfold pS; apply propext; omega
theorem pS_ne8 (a : Nat) : (pS a = 8) = False := by unfold pS; apply propext; omega
theorem pB_ne (a : Nat) : (pB = pS a) = False := by unfold pS pB; apply propext; omega

section
variable {E : Nat → Nat → Fin m} {S : SEnv m} {R : Nat → Fin m} {f : Bool} (V : Nat → Nat → Nat → Fin m)

theorem icf_neg3 (x : Fin m) : P384Tree.icf (-3) x = -(x + x + x) := by
  have := cm_eq (-3) x; rw [icf_eq] at this; rw [← this]; rfl
theorem e80 : ((8 : Nat) = 0) = False := by decide
theorem e08 : ((0 : Nat) = 8) = False := by decide
theorem eB0 : (pB = 0) = False := by decide
theorem eB8 : (pB = 8) = False := by decide

open Lean.Parser.Tactic in
/-- What a step's parts leave at a place. -/
macro "evals" "[" ls:simpLemma,* "]" : tactic => `(tactic|
  simp only [evalOp, pcsE, pcsOf, funP, withSp, specs, mvSp, List.map_cons, List.map_nil, Option.toList_some, Option.toList_none, List.cons_append, List.nil_append, List.append_nil,
    List.foldl_cons, List.foldl_nil, PC.sem, spE, coreE, stpS, quad_get, trV_cons,
    trV_nil, l4, icf_eq, icf_one, icf_m1, icf_2, icf_neg3, Fin.add_zero, pS_inj, pS_ne0, pS_ne8, pB_ne, e80, e08, eB0, eB8, ↓reduceIte, reduceCtorEq, Bool.false_eq_true, $ls,*])

theorem trV_addT (E : Nat → Nat → Fin m) (h : Nat) {k : Nat} (hh : h < 2) (hE : ∀ s ≤ 10, ∀ l < 8, E (pS s) l = S s l) : ∀ {ts : List Tm8}
    {a : List (Nat × Nat × Int)} {x : Fin m}, (ts.all fun t => decide (t.s ≤ 10)) = true → trV E h a = x → trV E h (addT k ts a) = sumT S h k ts x
  | [], _, _, _, e => e
  | t :: ts, a, x, hs, e => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    unfold addT sumT
    refine trV_addT E h hh hE hs.2 ?_
    have hv : HalfC.icf t.c (E (pS t.s) (4 * h + t.p / 4 ^ k % 4)) = cm t.c (S t.s (4 * h + t.p / 4 ^ k % 4)) := by
      rw [cm_eq, hE _ hs.1 _ (by omega)]
    split
    · split
      · show HalfC.icf _ _ + 0 = _
        rw [← hv, Fin.add_zero]; rfl
      · show HalfC.icf _ _ + trV E h a = _
        rw [e, ← hv]; exact Lean.Grind.Fin.add_comm _ _
    · exact e

theorem trV_sumL (hE : Sees E S R f) {o : Sum8} (hw : ((o.bias || !o.ts.isEmpty) && o.ts.all fun t => decide (t.s ≤ 10)) = true) {l : Nat} (hl : l < 8) :
    trV E (l / 4) (sumL o (l % 4)) = sumS S o l := by
  obtain ⟨d, b, ts⟩ := o
  simp only [Bool.and_eq_true] at hw
  obtain ⟨h1, h2⟩ := hw
  cases b with
  | true =>
    refine trV_addT E _ (by omega) hE.slot h2 ?_
    show HalfC.icf 1 (E pB (4 * (l / 4) + l % 4)) + 0 = 0
    rw [l4, hE.bias l hl, icf_eq, icf_one]; exact Fin.add_zero _
  | false =>
    cases ts with
    | nil => cases h1
    | cons t ts =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h2
      refine trV_addT E _ (by omega) hE.slot h2.2 ?_
      show HalfC.icf t.c (E (pS t.s) (4 * (l / 4) + t.p / 4 ^ (l % 4) % 4)) + 0 = _
      rw [Fin.add_zero, hE.slot _ h2.1 _ (by omega)]
      exact (cm_eq _ _).symm

theorem lin_sees (hE : Sees E S R f) : ∀ {os : List Sum8}, wfOp f (.lin os) = true →
    (∀ s ≤ 10, ∀ l < 8, spE (os.map fun o => (pS o.d, quad (sumL o))) E (pS s) l = linS S os s l) ∧
      ∀ l < 8, spE (os.map fun o => (pS o.d, quad (sumL o))) E pB l = 0
  | [], _ => ⟨hE.slot, hE.bias⟩
  | o :: os, hw => by
    have hw : (decide (o.d ≤ 10) && (o.bias || !o.ts.isEmpty) && o.ts.all fun t => decide (t.s ≤ 10)) = true ∧ wfOp f (.lin os) = true := by
      rw [← Bool.and_eq_true]; exact hw
    obtain ⟨h1, h2⟩ := lin_sees hE hw.2
    have hw := hw.1
    rw [Bool.and_assoc, Bool.and_eq_true] at hw
    refine ⟨fun s hs l hl => ?_, fun l hl => ?_⟩
    · show (if pS s = pS o.d then trV E (l / 4) ((quad (sumL o)).getD (l % 4) []) else _) = if s = o.d then _ else _
      rw [quad_get, trV_sumL hE hw.2 hl]
      simp only [pS_inj]
      split
      · rfl
      · exact h1 s hs l hl
    · show (if pB = pS o.d then _ else _) = _
      rw [ite_eq_right (by rw [pB_ne]; exact id)]; exact h2 l hl

theorem op_sees (h : Sees E S R f) {op : Op} (hw : wfOp f op = true) :
    Sees (evalOp V op E) (stpS S R op) (match op with | .sel a i => V a i | _ => R) (isSel op) := by
  have hb := h.bias
  have hs' := h.slot
  cases op with
  | sel a i =>
    refine ⟨fun s hs l hl => ?_, fun l hl => ?_, fun _ l _ => ?_⟩
    · show (if pS s = 0 then _ else E (pS s) l) = _
      rw [ite_eq_right (by unfold pS; omega)]; exact h.slot s hs l hl
    · exact h.bias l hl
    · rfl
  | mul a b o =>
    simp only [wfOp, decide_eq_true_eq] at hw
    refine ⟨fun s hs l hl => ?_, fun l hl => ?_, fun h => nomatch h⟩
    · evals [mulF]
      rw [hs' a hw.1 l hl, hs' b hw.2.1 l hl, hs' s hs l hl]
    · evals [mulF]; exact hb l hl
  | sqr a o =>
    simp only [wfOp, decide_eq_true_eq] at hw
    refine ⟨fun s hs l hl => ?_, fun l hl => ?_, fun h => nomatch h⟩
    · evals [sqrF]
      rw [hs' a hw.1 l hl, hs' s hs l hl]
    · evals [sqrF]; exact hb l hl
  | st o =>
    simp only [wfOp, Bool.and_eq_true, decide_eq_true_eq] at hw
    refine ⟨fun s hs l hl => ?_, fun l hl => ?_, fun h => nomatch h⟩
    · evals [stF]
      rw [h.reg hw.1 l hl, hs' s hs l hl]
    · evals [stF]; exact hb l hl
  | pair a u =>
    simp only [wfOp, Bool.and_eq_true, decide_eq_true_eq] at hw
    refine ⟨fun s hs l hl => ?_, fun l hl => ?_, fun h => nomatch h⟩
    · evals [pairF]
      rw [h.reg hw.1 l hl, hs' s hs l hl, hs' a hw.2.1 l hl, hb l hl, Fin.add_zero, ← Lean.Grind.Fin.sub_eq_add_neg]
    · evals [pairF]; exact hb l hl
  | rise a b =>
    simp only [wfOp, Bool.and_eq_true, decide_eq_true_eq] at hw
    refine ⟨fun s hs l hl => ?_, fun l hl => ?_, fun h => nomatch h⟩
    · evals [riseF]
      rw [h.reg hw.1 l hl, hs' s hs l hl, hs' a hw.2.1 l hl, hs' b hw.2.2.1 l hl, hb l hl, Fin.add_zero, ← Lean.Grind.Fin.sub_eq_add_neg]
    · evals [riseF]; exact hb l hl
  | chord a w n q =>
    simp only [wfOp, decide_eq_true_eq] at hw
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
    refine ⟨fun s hs l hl => ?_, fun l hl => ?_, fun h => nomatch h⟩
    · evals [chordF, h5, h6, h7, Ne.symm h7]
      rw [hs' a h1 l hl, hs' w h2 l hl, hs' n h3 l hl, hs' q h4 l hl, hs' s hs l hl, hb l hl]
      generalize S a l = A; generalize S w l = W; generalize S n l * S q l = N
      by_cases e : s = n
      · simp only [e, ↓reduceIte]; grind
      · simp only [e, ↓reduceIte, ← Lean.Grind.Fin.sub_eq_add_neg]
    · evals [chordF]; exact hb l hl
  | lin os => exact ⟨(lin_sees h hw).1, (lin_sees h hw).2, fun h => nomatch h⟩
  | swap a o =>
    simp only [wfOp, decide_eq_true_eq] at hw
    refine ⟨fun s hs l hl => ?_, fun l hl => ?_, fun h => nomatch h⟩
    · show (if pS s = pS o then E (pS a) ((l + 4) % 8) else E (pS s) l) = if s = o then _ else _
      rw [hs' a hw.1 _ (by omega), hs' s hs l hl]
      simp only [pS_inj]
    · show (if pB = pS o then _ else _) = _
      rw [ite_eq_right (by rw [pB_ne]; exact id)]; exact hb l hl

theorem run_sees : ∀ {ops : List Op} {E : Nat → Nat → Fin m} {S : SEnv m} {R : Nat → Fin m} {f : Bool}, wfOps f ops = true → Sees E S R f →
    ∀ s ≤ 10, ∀ l < 8, evalOps V ops E (pS s) l = runS V ops S R s l
  | [], _, _, _, _, _, h => h.slot
  | op :: ops, E, S, R, f, hw, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hw
    have := run_sees h2 (op_sees V h h1)
    cases op <;> exact this

end

theorem wf_ops : wfOps false ops = true := by decide +kernel

end VG.Proof.Fe48.X86_64.P384Half
