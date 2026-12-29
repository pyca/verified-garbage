module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Tree
public import VerifiedGarbage.Proof.Fe48.X86_64.FldSym
public import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

-- separate module: the match of products' atoms with statements, for any program, apart from the kernel checks that use it

/-!
# Products' atoms as statements' variables

A program of checked blocks gives each element a combination of atoms (`symRun`), and each product's atoms the
product of two combinations (`oblig`). Here those are matched with a list of statements (`P384Tree.CSt`, latest
first): `srunL atm l v k` is lane `k` of variable `v` after the statements `l` as a combination of atoms, an input's
lane `k` atom `4 v + k`, a product's `atm v k`; `chkL` checks that each product's atoms are the products of its
factors' combinations, up to the order of terms and atoms of zero (`canon`). Then every variable's combination
is its value (`srunL_ok`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Tree

open VG.Proof.Fe48.X86_64 (Tm evF scaleT)
open VG.Impl.Fe48.X86_64.P384Tree (CSt Sc)
open VG.Proof.Fe48.X86_64.P384Tree (icf scV stVal run)

variable {m : Nat} [NeZero m]

/-! ## Combinations in a normal form -/

/-- `c` times atom `a` added to a list of atoms and coefficients ordered by atom. -/
def insC (a : Nat) (c : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => [(a, c)]
  | (b, d) :: l => if a < b then (a, c) :: (b, d) :: l else if a = b then (b, c + d) :: l else (b, d) :: insC a c l

/-- A term's coefficient. -/
def tmI (t : Tm) : Int := if t.s then -(t.c : Int) else t.c

/-- A combination in normal form: its atoms ordered, each once, none with a coefficient zero or for which `Z` holds. -/
def canon (Z : Nat → Bool) (l : List Tm) : List (Nat × Int) :=
  (l.foldr (fun t acc => insC t.i (tmI t) acc) []).filter fun p => p.2 != 0 && !Z p.1

def evC (x : Nat → Fin m) : List (Nat × Int) → Fin m
  | [] => 0
  | (a, c) :: l => evC x l + icf c (x a)

theorem ofNat_add' (a b : Nat) : Fin.ofNat m (a + b) = Fin.ofNat m a + Fin.ofNat m b := by
  apply Fin.ext
  show (a + b) % m = (a % m + b % m) % m
  exact Nat.add_mod a b m

theorem icf_add (c d : Int) (y : Fin m) : icf (c + d) y = icf c y + icf d y := by
  unfold icf
  have T : ∀ q : Prop, ∀ [Decidable q], q → decide q = true := fun _ _ h => decide_eq_true h
  have F : ∀ q : Prop, ∀ [Decidable q], ¬ q → decide q = false := fun _ _ h => decide_eq_false h
  rcases Int.lt_or_le c 0 with hc | hc <;> rcases Int.lt_or_le d 0 with hd | hd <;>
    rcases Int.lt_or_le (c + d) 0 with h | h
  · rw [T _ hc, T _ hd, T _ h]
    have e : (c + d).natAbs = c.natAbs + d.natAbs := by omega
    simp only [Bool.cond_true, e, ofNat_add']; grind
  · omega
  · rw [T _ hc, F _ (show ¬ d < 0 by omega), T _ h]
    have e : c.natAbs = (c + d).natAbs + d.natAbs := by omega
    simp only [Bool.cond_true, Bool.cond_false, e, ofNat_add']; grind
  · rw [T _ hc, F _ (show ¬ d < 0 by omega), F _ (show ¬ c + d < 0 by omega)]
    have e : d.natAbs = (c + d).natAbs + c.natAbs := by omega
    simp only [Bool.cond_true, Bool.cond_false, e, ofNat_add']; grind
  · rw [F _ (show ¬ c < 0 by omega), T _ hd, T _ h]
    have e : d.natAbs = (c + d).natAbs + c.natAbs := by omega
    simp only [Bool.cond_true, Bool.cond_false, e, ofNat_add']; grind
  · rw [F _ (show ¬ c < 0 by omega), T _ hd, F _ (show ¬ c + d < 0 by omega)]
    have e : c.natAbs = (c + d).natAbs + d.natAbs := by omega
    simp only [Bool.cond_true, Bool.cond_false, e, ofNat_add']; grind
  · omega
  · rw [F _ (show ¬ c < 0 by omega), F _ (show ¬ d < 0 by omega), F _ (show ¬ c + d < 0 by omega)]
    have e : (c + d).natAbs = c.natAbs + d.natAbs := by omega
    simp only [Bool.cond_false, e, ofNat_add']; grind

theorem ofNat_zero' : Fin.ofNat m 0 = 0 := rfl

theorem ofNat_one_mul' (y : Fin m) : Fin.ofNat m 1 * y = y := by
  apply Fin.ext
  show 1 % m * y.val % m = y.val
  have h := Nat.mul_mod 1 y.val m
  rw [Nat.one_mul, Nat.mod_eq_of_lt y.isLt] at h
  exact h.symm

theorem icf_zero (y : Fin m) : icf 0 y = 0 := by
  unfold icf
  rw [decide_eq_false (by omega), Bool.cond_false, Int.natAbs_zero, ofNat_zero']; grind

theorem evC_insC (x : Nat → Fin m) (a : Nat) (c : Int) :
    ∀ L : List (Nat × Int), evC x (insC a c L) = evC x L + icf c (x a)
  | [] => by simp only [insC, evC]
  | (b, d) :: l => by
    unfold insC
    split
    · simp only [evC]
    · split
      · rename_i h; subst h; simp only [evC, icf_add]; grind
      · simp only [evC, evC_insC x a c l]; grind

theorem icf_tm (t : Tm) (y : Fin m) :
    icf (tmI t) y = bif t.s then -(Fin.ofNat m t.c * y) else Fin.ofNat m t.c * y := by
  unfold tmI icf
  cases t.s
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_natCast, Bool.cond_false]
    rw [decide_eq_false (by omega), Bool.cond_false]
  · simp only [↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast, Bool.cond_true]
    rcases Nat.eq_zero_or_pos t.c with h | h
    · rw [h, decide_eq_false (by omega), Bool.cond_false]
      simp only [ofNat_zero']; grind
    · rw [decide_eq_true (by omega), Bool.cond_true]

theorem evC_fold (x : Nat → Fin m) : ∀ l : List Tm,
    evC x (l.foldr (fun t acc => insC t.i (tmI t) acc) []) = evF x l
  | [] => rfl
  | t :: l => by
    rw [List.foldr_cons, evC_insC, evC_fold x l, icf_tm]
    simp only [evF]
    cases t.s <;> simp only [Bool.cond_false, Bool.cond_true] <;> grind

theorem evC_filter (x : Nat → Fin m) (Z : Nat → Bool) (hZ : ∀ a, Z a = true → x a = 0) :
    ∀ L : List (Nat × Int), evC x (L.filter fun p => p.2 != 0 && !Z p.1) = evC x L
  | [] => rfl
  | (a, c) :: l => by
    rw [List.filter_cons]
    split
    · simp only [evC, evC_filter x Z hZ l]
    · rename_i h
      replace h : c = 0 ∨ Z a = true := by
        revert h; cases Z a <;> by_cases hc : c = 0 <;> simp [hc]
      rw [evC, evC_filter x Z hZ l]
      rcases h with h | h
      · rw [h, icf_zero]; grind
      · rw [hZ a h]
        have : icf c (0 : Fin m) = 0 := by unfold icf; cases decide (c < 0) <;> simp only [Bool.cond_false, Bool.cond_true] <;> grind
        rw [this]; grind

theorem evF_canon (x : Nat → Fin m) (Z : Nat → Bool) (hZ : ∀ a, Z a = true → x a = 0) (l : List Tm) :
    evC x (canon Z l) = evF x l := by
  unfold canon; rw [evC_filter x Z hZ, evC_fold]

/-- Two combinations equal in normal form have one value. -/
theorem evF_eq_of_canon {x : Nat → Fin m} {Z : Nat → Bool} (hZ : ∀ a, Z a = true → x a = 0) {l l' : List Tm}
    (h : canon Z l = canon Z l') : evF x l = evF x l' := by
  rw [← evF_canon x Z hZ l, ← evF_canon x Z hZ l', h]

/-! ## Statements as combinations of atoms -/

/-- A lane's combination of the variables' combinations `S`. -/
def scT (S : Nat → Nat → List Tm) : Sc → List Tm
  | [] => []
  | (u, j, c) :: l => scT S l ++ scaleT ⟨0, c.natAbs, decide (c < 0)⟩ (S u j)

/-- Lane `k` of variable `v` after the statements `l` (latest first), as a combination of atoms: an input's atom
`4 v + k`, a product's `atm v k`. -/
def srunL (atm : Nat → Nat → Nat) : List CSt → Nat → Nat → List Tm
  | [] => fun v k => [⟨4 * v + k, 1, false⟩]
  | st :: l => fun v k => if v = st.d then
      (match st with
        | .lanes _ ls => scT (srunL atm l) (ls.getD k [])
        | .mul d _ _ | .sqr d _ => [⟨atm d k, 1, false⟩])
    else srunL atm l v k

/-- The obligation of atom `q`, if any. -/
def findO (O : List (Nat × List Tm × List Tm)) (q : Nat) : Option (List Tm × List Tm) :=
  (O.find? fun o => o.1 == q).map (·.2)

/-- The factors' combinations are those of a product's obligation, in either order. -/
def facOk (Z : Nat → Bool) (o : Option (List Tm × List Tm)) (a b : List Tm) : Bool :=
  match o with
  | some (x, y) => (canon Z x == canon Z a && canon Z y == canon Z b) || (canon Z x == canon Z b && canon Z y == canon Z a)
  | none => false

/-- Each statement's lanes read lanes below four, and each product's atoms, lane by lane, are products of its
factors' combinations. -/
def chkL (atm : Nat → Nat → Nat) (Z : Nat → Bool) (O : List (Nat × List Tm × List Tm)) : List CSt → Bool
  | [] => true
  | .lanes _ ls :: l => ls.all (fun sc => sc.all fun t => decide (t.2.1 < 4)) && chkL atm Z O l
  | .mul d a b :: l => (List.range 4).all (fun k => facOk Z (findO O (atm d k)) (srunL atm l a k) (srunL atm l b k)) &&
      chkL atm Z O l
  | .sqr d a :: l => (List.range 4).all (fun k => facOk Z (findO O (atm d k)) (srunL atm l a k) (srunL atm l a k)) &&
      chkL atm Z O l

kernel_fn chkL

theorem evF_scaleT (x : Nat → Fin m) (c : Int) (L : List Tm) :
    evF x (scaleT ⟨0, c.natAbs, decide (c < 0)⟩ L) = icf c (evF x L) := by
  rw [VG.Proof.Fe48.X86_64.evF_scaleT]
  unfold icf
  cases decide (c < 0) <;> simp only [Bool.cond_false, Bool.cond_true] <;> grind

theorem findO_mem {O : List (Nat × List Tm × List Tm)} {q : Nat} {x y : List Tm} (h : findO O q = some (x, y)) :
    (q, x, y) ∈ O := by
  unfold findO at h
  obtain ⟨o, ho, e⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some ho
  have hq := List.find?_some ho
  simp only [beq_iff_eq] at hq
  obtain ⟨q', x', y'⟩ := o
  simp only [Prod.mk.injEq] at hq e
  obtain ⟨rfl, rfl⟩ := e
  subst hq; exact hm

theorem facOk_val {x : Nat → Fin m} {Z : Nat → Bool} (hZ : ∀ a, Z a = true → x a = 0)
    {O : List (Nat × List Tm × List Tm)} (hO : ∀ q ∈ O, x q.1 = evF x q.2.1 * evF x q.2.2) {q : Nat} {a b : List Tm}
    (h : facOk Z (findO O q) a b = true) : x q = evF x a * evF x b := by
  unfold facOk at h
  split at h
  · rename_i u v e
    rw [hO _ (findO_mem e)]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [evF_eq_of_canon hZ h1, evF_eq_of_canon hZ h2]
    · rw [evF_eq_of_canon hZ h1, evF_eq_of_canon hZ h2]; grind
  · cases h

theorem evF_scT (x : Nat → Fin m) (S : Nat → Nat → List Tm) (E : Nat → Nat → Fin m)
    (hS : ∀ v, ∀ j < 4, evF x (S v j) = E v j) :
    ∀ sc : Sc, sc.all (fun t => decide (t.2.1 < 4)) = true → evF x (scT S sc) = scV E sc
  | [] , _ => rfl
  | (u, j, c) :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [scT, VG.Proof.Fe48.X86_64.evF_append, evF_scaleT, evF_scT x S E hS l h.2, hS u j h.1, scV]

/-- Every variable's combination is its value, from the inputs' atoms, when the products' atoms are the products
their obligations say. -/
theorem srunL_ok {x : Nat → Fin m} {atm : Nat → Nat → Nat} {Z : Nat → Bool} (hZ : ∀ a, Z a = true → x a = 0)
    {O : List (Nat × List Tm × List Tm)} (hO : ∀ q ∈ O, x q.1 = evF x q.2.1 * evF x q.2.2) :
    ∀ l : List CSt, chkL atm Z O l = true →
      ∀ v, ∀ k < 4, evF x (srunL atm l v k) = run (fun v k => x (4 * v + k)) l v k
  | [], _, v, k, _ => by
    simp only [srunL, run, evF, Bool.cond_false, ofNat_one_mul']; grind
  | st :: l, h, v, k, hk => by
    have IH : chkL atm Z O l = true → ∀ v, ∀ k < 4, evF x (srunL atm l v k) = run (fun v k => x (4 * v + k)) l v k :=
      srunL_ok hZ hO l
    simp only [srunL, run]
    by_cases e : v = st.d
    · rw [ite_eq_left_of_eq_true _ _ (eq_true e), ite_eq_left_of_eq_true _ _ (eq_true e)]
      cases st with
      | lanes d ls =>
        simp only [chkL, Bool.and_eq_true] at h
        simp only [stVal]
        refine evF_scT x _ _ (IH h.2) _ ?_
        rw [List.getD_eq_getElem?_getD]
        cases hg : ls[k]? with
        | none => rfl
        | some sc => exact List.all_eq_true.1 h.1 sc (List.mem_of_getElem? hg)
      | mul d a b =>
        simp only [chkL, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
        simp only [stVal]
        rw [evF, Bool.cond_false, evF, facOk_val hZ hO (h.1 k hk), IH h.2 a k hk,
          IH h.2 b k hk, ofNat_one_mul']; grind
      | sqr d a =>
        simp only [chkL, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
        simp only [stVal]
        rw [evF, Bool.cond_false, evF, facOk_val hZ hO (h.1 k hk), IH h.2 a k hk, ofNat_one_mul']; grind
    · rw [ite_eq_right_of_eq_false _ _ (eq_false e), ite_eq_right_of_eq_false _ _ (eq_false e)]
      refine IH ?_ v k hk
      cases st <;> simp only [chkL, Bool.and_eq_true] at h <;> exact h.2

end VG.Proof.Fe48.X86_64.P521Tree
