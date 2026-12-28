module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Tree
public import VerifiedGarbage.Proof.Fe48.X86_64.Fld
public import VerifiedGarbage.Proof.Weierstrass.Tree

/-!
# What a tree's statements compute

`run` gives every variable's four lanes after the statements (`Impl/Fe48/X86_64/P384Tree.lean`), each statement's
value from those before it. The helpers that write statements are stated as what they leave in `run`: a new
variable whose lanes are the combination or product asked for, with every earlier variable kept.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Tree

open VG.Impl.Fe48.X86_64.P384Tree
open VG.Impl.Fe48.X86_64.Lanes (VE)

section
variable {m : Nat} [NeZero m]

/-- `c` times `x`. -/
def icf (c : Int) (x : Fin m) : Fin m := bif decide (c < 0) then -(Fin.ofNat m c.natAbs * x) else Fin.ofNat m c.natAbs * x

/-- A lane's combination. -/
def scV (E : Nat → Nat → Fin m) : Sc → Fin m
  | [] => 0
  | (v, j, c) :: l => scV E l + icf c (E v j)

def stVal (E : Nat → Nat → Fin m) : CSt → Nat → Fin m
  | .lanes _ ls => fun k => scV E (ls.getD k [])
  | .mul _ a b => fun k => E a k * E b k
  | .sqr _ a => fun k => E a k * E a k

/-- The variables after the statements `l`, latest first, from `E₀`. -/
def run (E₀ : Nat → Nat → Fin m) : List CSt → Nat → Nat → Fin m
  | [] => E₀
  | st :: l => fun v k => if v = st.d then stVal (run E₀ l) st k else run E₀ l v k

/-- What a helper leaves: the statements before it kept, for the variables before `s.next`. -/
structure Ext (E₀ : Nat → Nat → Fin m) (s s' : BS) : Prop where
  le : s.next ≤ s'.next
  keep : ∀ v < s.next, ∀ k, run E₀ s'.body v k = run E₀ s.body v k

theorem Ext.refl (E₀ : Nat → Nat → Fin m) (s : BS) : Ext E₀ s s := ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

theorem Ext.trans {E₀ : Nat → Nat → Fin m} {s₁ s₂ s₃ : BS} (h₁ : Ext E₀ s₁ s₂) (h₂ : Ext E₀ s₂ s₃) : Ext E₀ s₁ s₃ :=
  ⟨Nat.le_trans h₁.le h₂.le, fun v hv k => (h₂.keep v (Nat.lt_of_lt_of_le hv h₁.le) k).trans (h₁.keep v hv k)⟩

theorem scV_append (E : Nat → Nat → Fin m) (a b : Sc) : scV E (a ++ b) = scV E a + scV E b := by
  induction a with
  | nil => simp [scV]
  | cons t a ih => obtain ⟨v, j, c⟩ := t; simp only [List.cons_append, scV, ih]; grind

theorem scV_filter (E : Nat → Nat → Fin m) (p : Nat × Nat × Int → Bool) (l : Sc) :
    scV E (l.filter p) + scV E (l.filter fun x => !p x) = scV E l := by
  induction l with
  | nil => simp [scV]
  | cons t l ih =>
    obtain ⟨v, j, c⟩ := t
    by_cases h : p (v, j, c) <;> simp [h, scV, ← ih] <;> grind

theorem scV_congr {E E' : Nat → Nat → Fin m} : ∀ {l : Sc}, (∀ t ∈ l, E t.1 t.2.1 = E' t.1 t.2.1) → scV E l = scV E' l
  | [], _ => rfl
  | (v, j, c) :: l, h => by
    simp only [scV]; rw [scV_congr fun t ht => h t (List.mem_cons_of_mem _ ht), h (v, j, c) List.mem_cons_self]

/-- Every variable the combinations read is before `n`. -/
def ScLt (n : Nat) (ls : List Sc) : Prop := ∀ l ∈ ls, ∀ t ∈ l, t.1 < n

theorem ScLt.getD {n : Nat} {ls : List Sc} (h : ScLt n ls) (k : Nat) : ∀ t ∈ ls.getD k [], t.1 < n := by
  intro t ht
  rw [List.getD_eq_getElem?_getD] at ht
  cases e : ls[k]? with
  | none => rw [e] at ht; exact absurd ht List.not_mem_nil
  | some l => rw [e, Option.getD_some] at ht; exact h l (List.mem_of_getElem? e) t ht

theorem newSt_run (f : Nat → CSt) (s : BS) : (newSt f).run s = (s.next, { next := s.next + 1, body := f s.next :: s.body }) := rfl

theorem newSt_ext (E₀ : Nat → Nat → Fin m) (f : Nat → CSt) (hf : ∀ d, (f d).d = d) (s : BS) :
    Ext E₀ s ((newSt f).run s).2 :=
  ⟨Nat.le_succ _, fun v hv k => by
    rw [newSt_run]; show (if v = (f s.next).d then _ else _) = _
    rw [hf, ite_eq_right (Nat.ne_of_lt hv)]⟩

theorem newSt_val (E₀ : Nat → Nat → Fin m) (f : Nat → CSt) (hf : ∀ d, (f d).d = d) (s : BS) (k : Nat) :
    run E₀ ((newSt f).run s).2.body ((newSt f).run s).1 k = stVal (run E₀ s.body) (f s.next) k := by
  rw [newSt_run]; show (if s.next = (f s.next).d then _ else _) = _
  rw [hf, ite_eq_left rfl]

theorem ofNat_add' (p q : Nat) : Fin.ofNat m (p + q) = Fin.ofNat m p + Fin.ofNat m q :=
  Fin.ext (by simp [Fin.val_add, Nat.add_mod])

theorem icf_nat (p : Nat) (x : Fin m) : icf (p : Int) x = Fin.ofNat m p * x := by
  simp [icf, show ¬ ((p : Int) < 0) by omega]

theorem icf_neg (p : Nat) (x : Fin m) : icf (-(p : Int)) x = -(Fin.ofNat m p * x) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [icf]; grind
  · simp only [icf, show (-(p : Int)) < 0 by omega, decide_true, Bool.cond_true, Int.natAbs_neg, Int.natAbs_natCast]

theorem icf_sub_nat (p q : Nat) (x : Fin m) : icf ((p : Int) - q) x = Fin.ofNat m p * x - Fin.ofNat m q * x := by
  rcases Nat.le_total q p with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show ((q + d : Nat) : Int) - q = (d : Int) by omega, icf_nat, ofNat_add']; grind
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (p : Int) - ((p + d : Nat) : Int) = -(d : Int) by omega, icf_neg, ofNat_add']; grind

theorem icf_add (a b : Int) (x : Fin m) : icf (a + b) x = icf a x + icf b x := by
  obtain ⟨p, rfl | rfl⟩ := Int.eq_nat_or_neg a <;> obtain ⟨q, rfl | rfl⟩ := Int.eq_nat_or_neg b
  · rw [show (p : Int) + q = ((p + q : Nat) : Int) by omega, icf_nat, icf_nat, icf_nat, ofNat_add']; grind
  · rw [show (p : Int) + -q = (p : Int) - q by omega, icf_sub_nat, icf_nat, icf_neg]; grind
  · rw [show -(p : Int) + q = (q : Int) - p by omega, icf_sub_nat, icf_nat, icf_neg]; grind
  · rw [show -(p : Int) + -q = -((p + q : Nat) : Int) by omega, icf_neg, icf_neg, icf_neg, ofNat_add']; grind

theorem icf_zero (x : Fin m) : icf 0 x = 0 := by
  have := icf_add 0 0 x; simp only [Int.add_zero] at this; grind

theorem getD_map_lt' {α β : Type} (f : α → β) {l : List α} {i : Nat} (hi : i < l.length) {d : α} {d' : β} :
    (l.map f).getD i d' = f (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]; rfl

theorem getD_map_nil {α β : Type} (f : List α → List β) (hf : f [] = []) (l : List (List α)) (i : Nat) :
    (l.map f).getD i [] = f (l.getD i []) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases l[i]? <;> simp [hf]

theorem icf_one (x : Fin m) : icf 1 x = x := by
  simp only [icf, show ¬ ((1 : Int) < 0) by decide, decide_false, Bool.cond_false, Int.natAbs_one]
  apply Fin.ext
  rw [Fin.val_mul, Fin.val_ofNat]
  have := x.isLt
  rcases Nat.lt_or_ge 1 m with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.one_mul, Nat.mod_eq_of_lt this]
  · have : m = 1 := by have := ‹NeZero m›.out; omega
    subst this; omega

/-- What a combination into a new variable leaves. -/
structure LanesOk (E₀ : Nat → Nat → Fin m) (s : BS) (ls : List Sc) (r : Nat × BS) : Prop where
  ext : Ext E₀ s r.2
  lo : s.next ≤ r.1
  hi : r.1 < r.2.next
  val : ∀ k < 4, run E₀ r.2.body r.1 k = scV (run E₀ s.body) (ls.getD k [])

theorem lanesN_ok (E₀ : Nat → Nat → Fin m) : ∀ (f : Nat) (ls : List Sc) (s : BS), ScLt s.next ls →
    LanesOk E₀ s ls ((lanesN f ls).run s)
  | 0, ls, s, _ => by
    unfold lanesN
    exact ⟨newSt_ext E₀ _ (fun _ => rfl) s, by rw [newSt_run], by rw [newSt_run]; exact Nat.lt_succ_self _,
      fun k _ => newSt_val E₀ _ (fun _ => rfl) s k⟩
  | f + 1, ls, s, h => by
    unfold lanesN
    dsimp only
    split
    · exact ⟨newSt_ext E₀ _ (fun _ => rfl) s, by rw [newSt_run], by rw [newSt_run]; exact Nat.lt_succ_self _,
        fun k _ => newSt_val E₀ _ (fun _ => rfl) s k⟩
    · have e : ∀ (x : B Nat) (g : Nat → B Nat), (x >>= g).run s = (g (x.run s).1).run (x.run s).2 := fun _ _ => rfl
      rw [e]
      have h1 := lanesN_ok E₀ f (ls.map fun l => l.filter fun x => ((varsOf ls).take 2).contains x.1) s
        (fun l hl t ht => by
          obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
          exact h l' hl' t (List.mem_filter.1 ht).1)
      generalize (lanesN f (ls.map fun l => l.filter fun x => ((varsOf ls).take 2).contains x.1)).run s = r1 at h1 ⊢
      have hn : s.next ≤ r1.2.next := Nat.le_trans h1.lo (Nat.le_of_lt h1.hi)
      have h2 := lanesN_ok E₀ f ((List.range 4).map fun k =>
          (if (ls.getD k []).any (fun x => ((varsOf ls).take 2).contains x.1) then [(r1.1, k, 1)] else []) ++
            (ls.getD k []).filter fun x => !((varsOf ls).take 2).contains x.1) r1.2
        (fun l hl t ht => by
          obtain ⟨k, -, rfl⟩ := List.mem_map.1 hl
          rcases List.mem_append.1 ht with ht | ht
          · split at ht
            · rw [List.mem_singleton.1 ht]; exact h1.hi
            · exact absurd ht List.not_mem_nil
          · exact Nat.lt_of_lt_of_le (h.getD k t (List.mem_filter.1 ht).1) hn)
      generalize (lanesN f _).run r1.2 = r2 at h2 ⊢
      refine ⟨h1.ext.trans h2.ext, Nat.le_trans hn h2.lo, h2.hi, fun k hk => ?_⟩
      rw [h2.val k hk, getD_map_lt' _ (d := 0) (by rw [List.length_range]; exact hk), List.getD_eq_getElem?_getD (l := List.range 4),
        List.getElem?_range hk, Option.getD_some, scV_append]
      rw [scV_congr (E' := run E₀ s.body) (fun t ht => h1.ext.keep _ (h.getD k t (List.mem_filter.1 ht).1) _)]
      rw [← scV_filter (run E₀ s.body) (fun x => ((varsOf ls).take 2).contains x.1) (ls.getD k [])]
      congr 1
      split
      · rw [scV, scV, icf_one, h1.val k hk, getD_map_nil _ List.filter_nil]
        grind
      · rename_i hany
        rw [List.filter_eq_nil_iff.2 fun t ht ht' => hany (List.any_eq_true.2 ⟨t, ht, ht'⟩)]
        rfl

theorem icf_x0 (c : Int) : icf c (0 : Fin m) = 0 := by
  simp only [icf]; cases decide (c < 0) <;> simp <;> grind

theorem scV_addTm (E : Nat → Nat → Fin m) (t : Nat × Nat × Int) : ∀ l : Sc,
    scV E (addTm t l) = scV E l + icf t.2.2 (E t.1 t.2.1)
  | [] => by obtain ⟨v, j, c⟩ := t; simp [addTm, scV]
  | u :: l => by
    obtain ⟨v, j, c⟩ := t; obtain ⟨w, i, d⟩ := u
    unfold addTm
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h
      simp only [scV, icf_add]; grind
    · simp only [scV, scV_addTm _ _ l]; grind

theorem scV_merge (E : Nat → Nat → Fin m) (l : Sc) : scV E (merge l) = scV E l := by
  have hf : ∀ l : Sc, scV E (l.filter (·.2.2 != 0)) = scV E l := by
    intro l; induction l with
    | nil => rfl
    | cons t l ih =>
      obtain ⟨v, j, c⟩ := t
      by_cases h : c = 0
      · subst h; simp [scV, ih, icf_zero]
      · simp [h, scV, ih]
  unfold merge; rw [hf]
  induction l with
  | nil => rfl
  | cons t l ih => obtain ⟨v, j, c⟩ := t; rw [List.foldr_cons, scV_addTm, ih]; rfl

/-- A vector's lane. -/
def veV (E : Nat → Nat → Fin m) (e : VE) (k : Nat) : Fin m :=
  match e.lane k with
  | some (v, j) => E v j
  | none => 0

/-- A vector combination's lane. -/
def linV (E : Nat → Nat → Fin m) : List (VE × Int) → Nat → Fin m
  | [], _ => 0
  | (e, c) :: l, k => linV E l k + icf c (veV E e k)

theorem scV_perLane (E : Nat → Nat → Fin m) (ts : List (VE × Int)) {k : Nat} (hk : k < 4) :
    scV E ((perLane ts).getD k []) = linV E ts k := by
  rw [perLane, getD_map_lt' _ (d := 0) (by rw [List.length_range]; exact hk), List.getD_eq_getElem?_getD (l := List.range 4),
    List.getElem?_range hk, Option.getD_some]
  induction ts with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨e, c⟩ := t
    rw [List.filterMap_cons]
    simp only [linV, ← ih, veV]
    cases e.lane k with
    | none => simp [icf_x0]
    | some p => obtain ⟨v, j⟩ := p; simp [scV]

theorem mem_addTm {t : Nat × Nat × Int} : ∀ {l : Sc} {u : Nat × Nat × Int}, u ∈ addTm t l → u.1 = t.1 ∨ ∃ w ∈ l, u.1 = w.1
  | [], u, h => by simp [addTm] at h; exact Or.inl (by rw [h])
  | w :: l, u, h => by
    unfold addTm at h
    split at h
    · rename_i hw
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl hw.1
      · exact Or.inr ⟨u, List.mem_cons_of_mem _ h, rfl⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr ⟨u, List.mem_cons_self, rfl⟩
      · rcases mem_addTm h with h | ⟨w', hw', e⟩
        · exact Or.inl h
        · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', e⟩

theorem mem_foldr_addTm {l : Sc} {u : Nat × Nat × Int} (h : u ∈ l.foldr addTm []) : ∃ w ∈ l, u.1 = w.1 := by
  induction l generalizing u with
  | nil => simp at h
  | cons t l ih =>
    rw [List.foldr_cons] at h
    rcases mem_addTm h with e | ⟨w, hw, e⟩
    · exact ⟨t, List.mem_cons_self, e⟩
    · obtain ⟨w', hw', e'⟩ := ih hw
      exact ⟨w', List.mem_cons_of_mem _ hw', e.trans e'⟩

theorem mem_merge {l : Sc} {u : Nat × Nat × Int} (h : u ∈ merge l) : ∃ w ∈ l, u.1 = w.1 :=
  mem_foldr_addTm (List.mem_filter.1 h).1

/-- What a vector into a variable, new or not, leaves. -/
structure VarOk (E₀ : Nat → Nat → Fin m) (s : BS) (r : Nat × BS) (val : Nat → Fin m) : Prop where
  ext : Ext E₀ s r.2
  lt : r.1 < r.2.next
  val : ∀ k < 4, run E₀ r.2.body r.1 k = val k

theorem lanes_ok (E₀ : Nat → Nat → Fin m) (ls : List Sc) (s : BS) (h : ScLt s.next ls) :
    VarOk E₀ s ((lanes ls).run s) (fun k => scV (run E₀ s.body) (ls.getD k [])) := by
  have h' := lanesN_ok E₀ 8 ((List.range 4).map fun k => merge (ls.getD k [])) s (fun l hl t ht => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hl
    obtain ⟨w, hw, e⟩ := mem_merge ht
    rw [e]; exact h.getD k w hw)
  refine ⟨h'.ext, h'.hi, fun k hk => ?_⟩
  rw [lanes, h'.val k hk, getD_map_lt' _ (d := 0) (by rw [List.length_range]; exact hk),
    List.getD_eq_getElem?_getD (l := List.range 4), List.getElem?_range hk, Option.getD_some, scV_merge]

/-- Every variable of the combination is before `n`. -/
def TsLt (n : Nat) (ts : List (VE × Int)) : Prop := ∀ t ∈ ts, ∀ k, ∀ p, t.1.lane k = some p → p.1 < n

theorem TsLt.mono {n n' : Nat} {ts : List (VE × Int)} (h : TsLt n ts) (hn : n ≤ n') : TsLt n' ts :=
  fun t ht k p hp => Nat.lt_of_lt_of_le (h t ht k p hp) hn

theorem linV_congr {E E' : Nat → Nat → Fin m} {n : Nat} (hE : ∀ v < n, ∀ k, E v k = E' v k) :
    ∀ {ts : List (VE × Int)}, TsLt n ts → ∀ k, linV E ts k = linV E' ts k
  | [], _, _ => rfl
  | (e, c) :: l, h, k => by
    simp only [linV]
    rw [linV_congr hE (fun t ht => h t (List.mem_cons_of_mem _ ht)) k]
    congr 1; unfold veV
    cases hl : e.lane k with
    | none => rfl
    | some p => obtain ⟨v, j⟩ := p; exact congrArg _ (hE v (h _ List.mem_cons_self k _ hl) j)

theorem lin_ok (E₀ : Nat → Nat → Fin m) (ts : List (VE × Int)) (s : BS) (h : TsLt s.next ts) :
    VarOk E₀ s ((lin ts).run s) (linV (run E₀ s.body) ts) := by
  have h' := lanes_ok E₀ (perLane ts) s (fun l hl t ht => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hl
    obtain ⟨⟨e, c⟩, he, ht⟩ := List.mem_filterMap.1 ht
    dsimp only at ht
    cases hl : e.lane k with
    | none => rw [hl] at ht; cases ht
    | some p => rw [hl] at ht; cases ht; exact h _ he k p hl)
  exact ⟨h'.ext, h'.lt, fun k hk => (h'.val k hk).trans (scV_perLane _ ts hk)⟩

theorem asV_ok (E₀ : Nat → Nat → Fin m) (ts : List (VE × Int)) (s : BS) (h : TsLt s.next ts) :
    VarOk E₀ s ((asV ts).run s) (linV (run E₀ s.body) ts) := by
  unfold asV
  split
  · rename_i v
    refine ⟨Ext.refl E₀ s, h _ List.mem_cons_self 0 (v, 0) rfl, fun k _ => ?_⟩
    show run E₀ s.body v k = 0 + icf 1 (run E₀ s.body v k)
    rw [icf_one]; grind
  · exact lin_ok E₀ ts s h

theorem mul_ok (E₀ : Nat → Nat → Fin m) (a b : List (VE × Int)) (s : BS) (ha : TsLt s.next a) (hb : TsLt s.next b) :
    VarOk E₀ s ((mul a b).run s) (fun k => linV (run E₀ s.body) a k * linV (run E₀ s.body) b k) := by
  have e : ∀ {α β : Type} (x : B α) (g : α → B β) (s : BS), (x >>= g).run s = (g (x.run s).1).run (x.run s).2 :=
    fun _ _ _ => rfl
  simp only [VG.Impl.Fe48.X86_64.P384Tree.mul, e]
  have h1 := asV_ok E₀ a s ha
  generalize (asV a).run s = r1 at h1 ⊢
  have h2 := asV_ok E₀ b r1.2 (hb.mono h1.ext.le)
  generalize (asV b).run r1.2 = r2 at h2 ⊢
  refine ⟨h1.ext.trans (h2.ext.trans (newSt_ext E₀ _ (fun _ => rfl) _)), by rw [newSt_run]; exact Nat.lt_succ_self _,
    fun k hk => ?_⟩
  rw [newSt_val E₀ _ (fun _ => rfl)]
  show run E₀ r2.2.body r1.1 k * run E₀ r2.2.body r2.1 k = _
  rw [h2.ext.keep _ h1.lt, h1.val k hk, h2.val k hk, linV_congr (fun v hv k => h1.ext.keep v hv k) hb]

theorem sqr_ok (E₀ : Nat → Nat → Fin m) (a : List (VE × Int)) (s : BS) (ha : TsLt s.next a) :
    VarOk E₀ s ((sqr a).run s) (fun k => linV (run E₀ s.body) a k * linV (run E₀ s.body) a k) := by
  have e : ∀ {α β : Type} (x : B α) (g : α → B β) (s : BS), (x >>= g).run s = (g (x.run s).1).run (x.run s).2 :=
    fun _ _ _ => rfl
  simp only [VG.Impl.Fe48.X86_64.P384Tree.sqr, e]
  have h1 := asV_ok E₀ a s ha
  generalize (asV a).run s = r1 at h1 ⊢
  refine ⟨h1.ext.trans (newSt_ext E₀ _ (fun _ => rfl) _), by rw [newSt_run]; exact Nat.lt_succ_self _, fun k hk => ?_⟩
  rw [newSt_val E₀ _ (fun _ => rfl)]
  show run E₀ r1.2.body r1.1 k * run E₀ r1.2.body r1.1 k = _
  rw [h1.val k hk]

theorem bind_run {α β : Type} (x : B α) (g : α → B β) (s : BS) : (x >>= g).run s = (g (x.run s).1).run (x.run s).2 := rfl

theorem pure_run {α : Type} (a : α) (s : BS) : (pure a : B α).run s = (a, s) := rfl

theorem tsLt_vars {n : Nat} : ∀ {ts : List (VE × Int)}, (∀ t ∈ ts, ∃ v, t.1 = .var v ∧ v < n) → TsLt n ts := by
  intro ts h t ht k p hp
  obtain ⟨v, e, hv⟩ := h t ht
  rw [e] at hp; cases hp; exact hv

theorem linV_one (E : Nat → Nat → Fin m) (v k : Nat) : linV E [(.var v, 1)] k = E v k := by
  show 0 + icf 1 (E v k) = E v k; rw [icf_one]; grind

theorem linV_two (E : Nat → Nat → Fin m) (a b k : Nat) (c d : Int) :
    linV E [(.var a, c), (.var b, d)] k = icf c (E a k) + icf d (E b k) := by
  show 0 + icf d (E b k) + icf c (E a k) = _; grind

theorem icf_m1 (x : Fin m) : icf (-1) x = -x := by
  have h1 : icf ((1 : Nat) : Int) x = x := icf_one x
  rw [show (-1 : Int) = -((1 : Nat) : Int) from rfl, icf_neg, ← icf_nat, h1]

theorem icf_2 (x : Fin m) : icf 2 x = x + x := by
  have := icf_add 1 1 x; rw [icf_one] at this; exact this

/-- A point of the comb: its abscissa and twice its ordinate, at some scale. -/
abbrev Pt := VG.Impl.Fe48.X86_64.P384Tree.Pt

/-- What `chord` leaves, lane by lane. -/
theorem chord_ok (E₀ : Nat → Nat → Fin m) (a b : Pt) (l : Option Nat) (q2 q3 : Nat) (s : BS)
    (ha : a.x < s.next ∧ a.n < s.next) (hb : b.x < s.next ∧ b.n < s.next) (hl : ∀ v, l = some v → v < s.next)
    (hq : q2 < s.next ∧ q3 < s.next) :
    let r := (chord a b l q2 q3).run s
    Ext E₀ s r.2 ∧ r.1.x < r.2.next ∧ r.1.n < r.2.next ∧ ∀ k < 4,
      let E := run E₀ s.body
      (run E₀ r.2.body r.1.x k, run E₀ r.2.body r.1.n k) =
        VG.Proof.Weierstrass.chordF (E a.x k) (E a.n k) (E b.x k) (E b.n k) (match l with | some v => E v k | none => 1)
          (E q2 k) (E q3 k) := by
  intro r
  obtain ⟨hax, han⟩ := ha; obtain ⟨hbx, hbn⟩ := hb; obtain ⟨hq2, hq3⟩ := hq
  simp only [r, chord, bind_run]
  have t1 : ∀ {n v : Nat} {c : Int}, v < n → TsLt n [(.var v, c)] := fun h => tsLt_vars (by simpa using h)
  have t2 : ∀ {n v w : Nat} {c d : Int}, v < n → w < n → TsLt n [(.var v, c), (.var w, d)] := fun h h' =>
    tsLt_vars (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro t (rfl | rfl) <;> simp [*])
  -- w
  have h1 := mul_ok E₀ [(.var a.x, 1), (.var b.x, 1)] (V q2) s (t2 hax hbx) (t1 hq2)
  generalize (mul [(.var a.x, 1), (.var b.x, 1)] (V q2)).run s = r1 at h1 ⊢
  have n1 := h1.ext.le
  have l1 := h1.lt
  -- s
  have h2 : VarOk E₀ r1.2 ((riseBy [(.var b.n, 1), (.var a.n, -1)] l).run r1.2)
      (fun k => (run E₀ r1.2.body b.n k - run E₀ r1.2.body a.n k) *
        (match l with | some v => run E₀ r1.2.body v k | none => 1)) := by
    cases l with
    | some v =>
      show VarOk E₀ r1.2 ((mul [(.var b.n, 1), (.var a.n, -1)] (V v)).run r1.2) _
      have h := mul_ok E₀ [(.var b.n, 1), (.var a.n, -1)] (V v) r1.2 (t2 (by omega) (by omega)) (t1 (by have := hl v rfl; omega))
      exact ⟨h.ext, h.lt, fun k hk => by rw [h.val k hk]; simp only [V, linV_two, linV_one, icf_one, icf_m1]; grind⟩
    | none =>
      show VarOk E₀ r1.2 ((lin [(.var b.n, 1), (.var a.n, -1)]).run r1.2) _
      have h := lin_ok E₀ [(.var b.n, 1), (.var a.n, -1)] r1.2 (t2 (by omega) (by omega))
      exact ⟨h.ext, h.lt, fun k hk => by rw [h.val k hk, linV_two, icf_one, icf_m1]; grind⟩
  generalize (riseBy [(.var b.n, 1), (.var a.n, -1)] l).run r1.2 = r2 at h2 ⊢
  have n2 := h2.ext.le
  have l2 := h2.lt
  -- ss
  have h3 := sqr_ok E₀ (V r2.1) r2.2 (t1 h2.lt)
  generalize (sqr (V r2.1)).run r2.2 = r3 at h3 ⊢
  have n3 := h3.ext.le
  have l3 := h3.lt
  -- X
  have h4 := lin_ok E₀ [(.var r3.1, 1), (.var r1.1, -1)] r3.2 (t2 h3.lt (by omega))
  generalize (lin [(.var r3.1, 1), (.var r1.1, -1)]).run r3.2 = r4 at h4 ⊢
  have n4 := h4.ext.le
  have l4 := h4.lt
  -- st
  have h5 := mul_ok E₀ (V r2.1) [(.var r4.1, 2), (.var r1.1, -1)] r4.2 (t1 (by omega)) (t2 h4.lt (by omega))
  generalize (mul (V r2.1) [(.var r4.1, 2), (.var r1.1, -1)]).run r4.2 = r5 at h5 ⊢
  have n5 := h5.ext.le
  have l5 := h5.lt
  -- nq
  have h6 := mul_ok E₀ [(.var a.n, 1), (.var b.n, 1)] (V q3) r5.2 (t2 (by omega) (by omega)) (t1 (by omega))
  generalize (mul [(.var a.n, 1), (.var b.n, 1)] (V q3)).run r5.2 = r6 at h6 ⊢
  have n6 := h6.ext.le
  have l6 := h6.lt
  -- N
  have h7 := lin_ok E₀ [(.var r5.1, 1), (.var r6.1, 1)] r6.2 (t2 (by omega) h6.lt)
  generalize (lin [(.var r5.1, 1), (.var r6.1, 1)]).run r6.2 = r7 at h7 ⊢
  have n7 := h7.ext.le
  have l7 := h7.lt
  have e47 := h5.ext.trans (h6.ext.trans h7.ext)
  rw [pure_run]
  dsimp only
  refine ⟨h1.ext.trans (h2.ext.trans (h3.ext.trans (h4.ext.trans e47))), by show r4.1 < _; omega, h7.lt, fun k hk => ?_⟩
  have x14 := h2.ext.trans (h3.ext.trans h4.ext)
  have x25 := h3.ext.trans (h4.ext.trans h5.ext)
  have x05 := h1.ext.trans (h2.ext.trans x25)
  have v4 : run E₀ r7.2.body r4.1 k = run E₀ r3.2.body r3.1 k - run E₀ r3.2.body r1.1 k := by
    rw [e47.keep _ l4, h4.val k hk, linV_two, icf_one, icf_m1]; grind
  have v3 : run E₀ r3.2.body r3.1 k = run E₀ r2.2.body r2.1 k * run E₀ r2.2.body r2.1 k := by
    rw [h3.val k hk]; simp only [V, linV_one]
  have w3 : run E₀ r3.2.body r1.1 k = (run E₀ s.body a.x k + run E₀ s.body b.x k) * run E₀ s.body q2 k := by
    rw [(h2.ext.trans h3.ext).keep _ l1, h1.val k hk, linV_two, icf_one, icf_one]; simp only [V, linV_one]
  have v2 : run E₀ r2.2.body r2.1 k = (run E₀ s.body b.n k - run E₀ s.body a.n k) *
      (match l with | some v => run E₀ s.body v k | none => 1) := by
    rw [h2.val k hk, h1.ext.keep _ hbn, h1.ext.keep _ han]
    cases l with
    | some v => dsimp only; rw [h1.ext.keep _ (hl v rfl)]
    | none => rfl
  have v7 : run E₀ r7.2.body r7.1 k = run E₀ r6.2.body r5.1 k + run E₀ r6.2.body r6.1 k := by
    rw [h7.val k hk, linV_two, icf_one, icf_one]
  have v5 : run E₀ r6.2.body r5.1 k = run E₀ r2.2.body r2.1 k *
      ((run E₀ r3.2.body r3.1 k - run E₀ r3.2.body r1.1 k) + (run E₀ r3.2.body r3.1 k - run E₀ r3.2.body r1.1 k) -
        run E₀ r3.2.body r1.1 k) := by
    rw [h6.ext.keep _ l5, h5.val k hk]
    simp only [V, linV_one, linV_two, icf_2, icf_m1]
    rw [(h3.ext.trans h4.ext).keep _ l2, h4.val k hk, linV_two, icf_one, icf_m1, h4.ext.keep _ (by omega),
      ← h3.ext.keep _ (by omega)]
    grind
  have v6 : run E₀ r6.2.body r6.1 k = (run E₀ s.body a.n k + run E₀ s.body b.n k) * run E₀ s.body q3 k := by
    rw [h6.val k hk, linV_two, icf_one, icf_one]
    simp only [V, linV_one]
    rw [x05.keep _ han, x05.keep _ hbn, x05.keep _ hq3]
  rw [v4, v7, v5, v6, v3, w3, v2]
  simp only [VG.Proof.Weierstrass.chordF]
  grind

/-! ## Values that later statements keep -/

/-- `v` is a variable of `s` whose lanes are `f`. -/
structure Val (E₀ : Nat → Nat → Fin m) (s : BS) (v : Nat) (f : Nat → Fin m) : Prop where
  lt : v < s.next
  val : ∀ k < 4, run E₀ s.body v k = f k

theorem Val.mono {E₀ : Nat → Nat → Fin m} {s s' : BS} {v : Nat} {f : Nat → Fin m} (h : Val E₀ s v f)
    (e : Ext E₀ s s') : Val E₀ s' v f :=
  ⟨Nat.lt_of_lt_of_le h.lt e.le, fun k hk => (e.keep v h.lt k).trans (h.val k hk)⟩

theorem Val.congr {E₀ : Nat → Nat → Fin m} {s : BS} {v : Nat} {f g : Nat → Fin m} (h : Val E₀ s v f)
    (e : ∀ k < 4, f k = g k) : Val E₀ s v g :=
  ⟨h.lt, fun k hk => (h.val k hk).trans (e k hk)⟩

/-- A combination of variables of `s` whose lanes are `f`. -/
structure LinVal (E₀ : Nat → Nat → Fin m) (s : BS) (ts : List (VE × Int)) (f : Nat → Fin m) : Prop where
  lt : TsLt s.next ts
  val : ∀ k < 4, linV (run E₀ s.body) ts k = f k

theorem LinVal.mono {E₀ : Nat → Nat → Fin m} {s s' : BS} {ts : List (VE × Int)} {f : Nat → Fin m}
    (h : LinVal E₀ s ts f) (e : Ext E₀ s s') : LinVal E₀ s' ts f :=
  ⟨h.lt.mono e.le, fun k hk => (linV_congr (fun v hv k => e.keep v hv k) h.lt k).trans (h.val k hk)⟩

theorem Val.lin {E₀ : Nat → Nat → Fin m} {s : BS} {v : Nat} {f : Nat → Fin m} (h : Val E₀ s v f) :
    LinVal E₀ s (V v) f :=
  ⟨tsLt_vars (by simp only [V, List.mem_cons, List.not_mem_nil, or_false]; rintro t rfl; exact ⟨v, rfl, h.lt⟩),
    fun k hk => by rw [V, linV_one, h.val k hk]⟩

theorem Val.lin2 {E₀ : Nat → Nat → Fin m} {s : BS} {a b : Nat} {f g : Nat → Fin m} (ha : Val E₀ s a f)
    (hb : Val E₀ s b g) (c d : Int) :
    LinVal E₀ s [(.var a, c), (.var b, d)] (fun k => icf c (f k) + icf d (g k)) :=
  ⟨tsLt_vars (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro t (rfl | rfl)
      · exact ⟨a, rfl, ha.lt⟩
      · exact ⟨b, rfl, hb.lt⟩),
    fun k hk => by rw [linV_two, ha.val k hk, hb.val k hk]⟩

theorem Val.lin2x {E₀ : Nat → Nat → Fin m} {s : BS} {v : Nat} {f : Nat → Fin m} (h : Val E₀ s v f) :
    LinVal E₀ s (sc 2 (V v)) (fun k => f k + f k) :=
  ⟨tsLt_vars (by simp only [sc, V, List.map, List.mem_cons, List.not_mem_nil, or_false]; rintro t rfl; exact ⟨v, rfl, h.lt⟩),
    fun k hk => by
      show 0 + icf (2 * 1) (run E₀ s.body v k) = _
      rw [show (2 * 1 : Int) = 2 from rfl, icf_2, h.val k hk]; grind⟩

/-- What a helper run from `s` leaves: `s` kept, and `Q` of its result. -/
def Wp (E₀ : Nat → Nat → Fin m) {α : Type} (x : B α) (s : BS) (Q : α → BS → Prop) : Prop :=
  Ext E₀ s (x.run s).2 ∧ Q (x.run s).1 (x.run s).2

theorem Wp.bind {E₀ : Nat → Nat → Fin m} {α β : Type} {x : B α} {g : α → B β} {s : BS} {P : α → BS → Prop}
    {Q : β → BS → Prop} (hx : Wp E₀ x s P) (hg : ∀ a s₁, Ext E₀ s s₁ → P a s₁ → Wp E₀ (g a) s₁ Q) :
    Wp E₀ (x >>= g) s Q := by
  have h := hg _ _ hx.1 hx.2
  unfold Wp; rw [bind_run]
  exact ⟨hx.1.trans h.1, h.2⟩

theorem Wp.pure {E₀ : Nat → Nat → Fin m} {α : Type} {a : α} {s : BS} {Q : α → BS → Prop} (h : Q a s) :
    Wp E₀ (Pure.pure a) s Q := ⟨Ext.refl E₀ s, h⟩

theorem Wp.mono {E₀ : Nat → Nat → Fin m} {α : Type} {x : B α} {s : BS} {P Q : α → BS → Prop} (h : Wp E₀ x s P)
    (hPQ : ∀ a s', P a s' → Q a s') : Wp E₀ x s Q := ⟨h.1, hPQ _ _ h.2⟩

theorem mul_wp {E₀ : Nat → Nat → Fin m} {s : BS} {a b : List (VE × Int)} {fa fb : Nat → Fin m}
    (ha : LinVal E₀ s a fa) (hb : LinVal E₀ s b fb) :
    Wp E₀ (mul a b) s (fun r s' => Val E₀ s' r (fun k => fa k * fb k)) := by
  have h := mul_ok E₀ a b s ha.lt hb.lt
  exact ⟨h.ext, h.lt, fun k hk => by rw [h.val k hk, ha.val k hk, hb.val k hk]⟩

theorem sqr_wp {E₀ : Nat → Nat → Fin m} {s : BS} {a : List (VE × Int)} {fa : Nat → Fin m}
    (ha : LinVal E₀ s a fa) : Wp E₀ (sqr a) s (fun r s' => Val E₀ s' r (fun k => fa k * fa k)) := by
  have h := sqr_ok E₀ a s ha.lt
  exact ⟨h.ext, h.lt, fun k hk => by rw [h.val k hk, ha.val k hk]⟩

theorem lin_wp {E₀ : Nat → Nat → Fin m} {s : BS} {a : List (VE × Int)} {fa : Nat → Fin m}
    (ha : LinVal E₀ s a fa) : Wp E₀ (lin a) s (fun r s' => Val E₀ s' r fa) := by
  have h := lin_ok E₀ a s ha.lt
  exact ⟨h.ext, h.lt, fun k hk => by rw [h.val k hk, ha.val k hk]⟩

theorem asV_wp {E₀ : Nat → Nat → Fin m} {s : BS} {a : List (VE × Int)} {fa : Nat → Fin m}
    (ha : LinVal E₀ s a fa) : Wp E₀ (asV a) s (fun r s' => Val E₀ s' r fa) := by
  have h := asV_ok E₀ a s ha.lt
  exact ⟨h.ext, h.lt, fun k hk => by rw [h.val k hk, ha.val k hk]⟩

/-- A factor that may be absent: its value, or one. -/
def OVal (E₀ : Nat → Nat → Fin m) (s : BS) : Option Nat → (Nat → Fin m) → Prop
  | some v, f => Val E₀ s v f
  | none, f => ∀ k, f k = 1

/-- The chord's two results as values. -/
def ChordV (E₀ : Nat → Nat → Fin m) (xa ma xb mb L Q2 Q3 : Nat → Fin m) (r : Pt) (s : BS) : Prop :=
  Val E₀ s r.x (fun k => (VG.Proof.Weierstrass.chordF (xa k) (ma k) (xb k) (mb k) (L k) (Q2 k) (Q3 k)).1) ∧
  Val E₀ s r.n (fun k => (VG.Proof.Weierstrass.chordF (xa k) (ma k) (xb k) (mb k) (L k) (Q2 k) (Q3 k)).2)

theorem ChordV.mono {E₀ : Nat → Nat → Fin m} {xa ma xb mb L Q2 Q3 : Nat → Fin m} {r : Pt} {s s' : BS}
    (h : ChordV E₀ xa ma xb mb L Q2 Q3 r s) (e : Ext E₀ s s') : ChordV E₀ xa ma xb mb L Q2 Q3 r s' :=
  ⟨h.1.mono e, h.2.mono e⟩

theorem chord_wp {E₀ : Nat → Nat → Fin m} {s : BS} {a b : Pt} {l : Option Nat} {q2 q3 : Nat}
    {xa ma xb mb L Q2 Q3 : Nat → Fin m} (hax : Val E₀ s a.x xa) (han : Val E₀ s a.n ma) (hbx : Val E₀ s b.x xb)
    (hbn : Val E₀ s b.n mb) (hl : OVal E₀ s l L) (h2 : Val E₀ s q2 Q2) (h3 : Val E₀ s q3 Q3) :
    Wp E₀ (chord a b l q2 q3) s (ChordV E₀ xa ma xb mb L Q2 Q3) := by
  have hl' : ∀ v, l = some v → v < s.next := by
    intro v e; subst e; exact Val.lt hl
  have hc := chord_ok E₀ a b l q2 q3 s ⟨hax.lt, han.lt⟩ ⟨hbx.lt, hbn.lt⟩ hl' ⟨h2.lt, h3.lt⟩
  unfold Wp
  dsimp only at hc
  generalize (chord a b l q2 q3).run s = r at hc ⊢
  obtain ⟨he, hx, hn, hv⟩ := hc
  have e : ∀ k < 4, (run E₀ r.2.body r.1.x k, run E₀ r.2.body r.1.n k) =
      VG.Proof.Weierstrass.chordF (xa k) (ma k) (xb k) (mb k) (L k) (Q2 k) (Q3 k) := by
    intro k hk
    have e := hv k hk
    rw [hax.val k hk, han.val k hk, hbx.val k hk, hbn.val k hk, h2.val k hk, h3.val k hk] at e
    rw [e]
    cases l with
    | some v => dsimp only; rw [show run E₀ s.body v k = L k from hl.val k hk]
    | none => dsimp only; rw [show L k = 1 from hl k]
  exact ⟨he, ⟨hx, fun k hk => congrArg Prod.fst (e k hk)⟩, ⟨hn, fun k hk => congrArg Prod.snd (e k hk)⟩⟩

theorem LinVal.congr {E₀ : Nat → Nat → Fin m} {s : BS} {ts : List (VE × Int)} {f g : Nat → Fin m}
    (h : LinVal E₀ s ts f) (e : ∀ k < 4, f k = g k) : LinVal E₀ s ts g :=
  ⟨h.lt, fun k hk => (h.val k hk).trans (e k hk)⟩

/-! ## A level of the tree -/

/-- `D a * D (a + 1) * … * D (a + c - 1)`. -/
def rp (D : Nat → Nat → Fin m) : Nat → Nat → Nat → Fin m
  | _, 0, _ => 1
  | a, c + 1, k => D a k * rp D (a + 1) c k

theorem rp_succ (D : Nat → Nat → Fin m) : ∀ (a c k : Nat), rp D a (c + 1) k = rp D a c k * D (a + c) k
  | a, 0, k => by simp only [rp, Nat.add_zero]; grind
  | a, c + 1, k => by
    rw [rp, rp_succ D (a + 1) c k, rp, show a + 1 + c = a + (c + 1) by omega]; grind

theorem moreBy_wp {E₀ : Nat → Nat → Fin m} {by_ : Option Nat} {B : Nat → Fin m} {s₀ s : BS}
    {x : List (VE × Int)} {f : Nat → Fin m} (hby : OVal E₀ s₀ by_ B) (e : Ext E₀ s₀ s) (hx : LinVal E₀ s x f) :
    Wp E₀ (moreBy by_ x) s (fun r s' => Val E₀ s' r (fun k => B k * f k)) := by
  cases by_ with
  | none =>
    show Wp E₀ (asV x) s _
    exact (asV_wp hx).mono fun r s' h => h.congr fun k _ => by rw [show B k = 1 from hby k]; grind
  | some b =>
    show Wp E₀ (mul x (V b)) s _
    exact (mul_wp hx (Val.lin (Val.mono (f := B) hby e))).mono fun r s' h => h.congr fun k _ => by grind

theorem prefixes_wp {E₀ : Nat → Nat → Fin m} {s₀ : BS} (h : Nat → List (VE × Int)) (D : Nat → Nat → Fin m)
    (B : Nat → Fin m) :
    ∀ (c i prev : Nat) (s : BS), Ext E₀ s₀ s → (∀ j, i ≤ j → j < i + c → LinVal E₀ s₀ (h j) (D j)) →
      Val E₀ s prev (fun k => B k * rp D 0 i k) →
      Wp E₀ (prefixes h c i prev) s (fun r s' => r.length = c ∧
        ∀ t < c, Val E₀ s' (r.getD t 0) (fun k => B k * rp D 0 (i + t + 1) k))
  | 0, _, _, _, _, _, _ => Wp.pure ⟨rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | c + 1, i, prev, s, e, hh, hp => by
    rw [prefixes]
    refine Wp.bind (mul_wp ((hh i (Nat.le_refl _) (by omega)).mono e) hp.lin) fun v s₁ e₁ hv => ?_
    refine Wp.bind (prefixes_wp h D B c (i + 1) v s₁ (e.trans e₁) (fun j h₁ h₂ => hh j (by omega) (by omega))
      (hv.congr fun k _ => by rw [rp_succ, Nat.zero_add]; grind)) fun r s₂ e₂ hr => ?_
    refine Wp.pure ⟨by simp [hr.1], fun t ht => ?_⟩
    cases t with
    | zero => exact (hv.mono e₂).congr fun k _ => by rw [Nat.add_zero, rp_succ, Nat.zero_add]; grind
    | succ t =>
      exact (hr.2 t (by omega)).congr fun k _ => by rw [show i + 1 + t + 1 = i + (t + 1) + 1 by omega]

theorem mids_wp {E₀ : Nat → Nat → Fin m} {s₀ : BS} (chd : Nat → Option Nat → B Pt) (h : Nat → List (VE × Int))
    (more : List (VE × Int) → B Nat) (before : List Nat) (n : Nat) (D : Nat → Nat → Fin m) (B : Nat → Fin m)
    (P : Nat → (Nat → Fin m) → Pt → BS → Prop) (hP : ∀ j L r s s', P j L r s → Ext E₀ s s' → P j L r s')
    (hchd : ∀ j < n, ∀ l L s, Ext E₀ s₀ s → Val E₀ s l L → Wp E₀ (chd j (some l)) s (P j L))
    (hmore : ∀ x f s, Ext E₀ s₀ s → LinVal E₀ s x f → Wp E₀ (more x) s (fun r s' => Val E₀ s' r (fun k => B k * f k)))
    (hh : ∀ j < n, LinVal E₀ s₀ (h j) (D j))
    (hb : ∀ t < n, Val E₀ s₀ (before.getD t 0) (fun k => B k * rp D 0 (t + 1) k)) :
    ∀ (i after : Nat) (s : BS), Ext E₀ s₀ s → i + 1 < n → Val E₀ s after (rp D (i + 1) (n - 1 - i)) →
      Wp E₀ (mids chd h more before i after) s (fun r s' => r.length = i + 1 ∧ ∀ t ≤ i,
        P (i - t) (fun k => B k * rp D 0 (i - t) k * rp D (i - t + 1) (n - 1 - (i - t)) k) (r.getD t ⟨0, 0⟩) s')
  | 0, after, s, e, _, ha => by
    rw [mids]
    refine Wp.bind (hmore _ _ s e ha.lin) fun l s₁ e₁ hl => ?_
    refine Wp.bind (hchd 0 (by omega) l (fun k => B k * rp D 0 (0 - 0) k * rp D (0 - 0 + 1) (n - 1 - (0 - 0)) k) s₁ (e.trans e₁)
      (hl.congr fun k _ => by simp only [rp, Nat.sub_zero, Nat.zero_add]; grind)) fun c s₂ _ hc => ?_
    exact Wp.pure ⟨rfl, fun t ht => by cases Nat.le_zero.1 ht; exact hc⟩
  | i + 1, after, s, e, hi, ha => by
    rw [mids]
    refine Wp.bind (mul_wp ha.lin ((hb i (by omega)).mono e).lin) fun l s₁ e₁ hl => ?_
    refine Wp.bind (mul_wp ((hh (i + 1) (by omega)).mono (e.trans e₁)) (ha.mono e₁).lin) fun a' s₂ e₂ ha' => ?_
    refine Wp.bind (hchd (i + 1) (by omega) l (fun k => B k * rp D 0 (i + 1 - 0) k * rp D (i + 1 - 0 + 1) (n - 1 - (i + 1 - 0)) k)
      s₂ (e.trans (e₁.trans e₂)) ((hl.mono e₂).congr fun k _ => by simp only [Nat.sub_zero]; grind))
      fun c s₃ e₃ hc => ?_
    refine Wp.bind (mids_wp chd h more before n D B P hP hchd hmore hh hb i a' s₃ (e.trans (e₁.trans (e₂.trans e₃)))
      (by omega) ((ha'.mono e₃).congr fun k _ => by
        rw [show n - 1 - i = (n - 1 - (i + 1)) + 1 by omega, rp])) fun r s₄ e₄ hr => ?_
    refine Wp.pure ⟨by simp [hr.1], fun t ht => ?_⟩
    cases t with
    | zero => exact hP _ _ _ _ _ hc e₄
    | succ t =>
      have := hr.2 t (by omega)
      rw [show i + 1 - (t + 1) = i - t by omega]
      exact this

theorem getD_reverse' {α : Type} (l : List α) (d : α) {j : Nat} (hj : j < l.length) :
    l.reverse.getD j d = l.getD (l.length - 1 - j) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse (by simpa using hj)]

/-- The pairs of a level as values: pair `j` is `(xa j, ma j)` and `(xb j, mb j)`. -/
def PairsV (E₀ : Nat → Nat → Fin m) (s : BS) (p : List Pt) (xa ma xb mb : Nat → Nat → Fin m) : Prop :=
  ∀ j < p.length / 2, Val E₀ s (p.getD (2 * j) ⟨0, 0⟩).x (xa j) ∧ Val E₀ s (p.getD (2 * j) ⟨0, 0⟩).n (ma j) ∧
    Val E₀ s (p.getD (2 * j + 1) ⟨0, 0⟩).x (xb j) ∧ Val E₀ s (p.getD (2 * j + 1) ⟨0, 0⟩).n (mb j)

/-- `levelF`: `level_wp`'s results, and the variables of the squares and cubes of the new scale over the old. -/
theorem levelF_wp {E₀ : Nat → Nat → Fin m} {s : BS} (p : List Pt) (leaves : Bool) (by_ : Option Nat)
    (xa ma xb mb : Nat → Nat → Fin m) (B : Nat → Fin m) (hn : 2 ≤ p.length / 2)
    (hp : PairsV E₀ s p xa ma xb mb) (hby : OVal E₀ s by_ B) :
    let n := p.length / 2
    let D := fun j k => xb j k - xa j k
    let Q := fun k => B k * rp D 0 n k
    let cq := fun k => if leaves then Q k else Q k + Q k
    Wp E₀ (levelF p leaves by_) s (fun r s' => r.1.length = n ∧ Val E₀ s' r.2.1 Q ∧
      Val E₀ s' r.2.2.1 (fun k => cq k * cq k) ∧ Val E₀ s' r.2.2.2 (fun k => cq k * cq k * Q k) ∧ ∀ j < n,
      ChordV E₀ (xa j) (ma j) (xb j) (mb j) (fun k => B k * rp D 0 j k * rp D (j + 1) (n - 1 - j) k)
        (fun k => cq k * cq k) (fun k => cq k * cq k * Q k) (r.1.getD j ⟨0, 0⟩) s') := by
  intro n D Q cq
  have hh : ∀ j < n, LinVal E₀ s (xApart (p.getD (2 * j) ⟨0, 0⟩) (p.getD (2 * j + 1) ⟨0, 0⟩)) (D j) :=
    fun j hj => ((hp j hj).2.2.1.lin2 (hp j hj).1 1 (-1)).congr fun k _ => by rw [icf_one, icf_m1]; grind
  unfold levelF
  refine Wp.bind (moreBy_wp hby (Ext.refl _ _) (hh 0 (by omega))) fun b0 s₁ e₁ hb0 => ?_
  refine Wp.bind (prefixes_wp _ D B (n - 1) 1 b0 s₁ e₁ (fun j _ hj => hh j (by omega))
    (hb0.congr fun k _ => by simp only [rp]; grind)) fun bs s₂ e₂ hbs => ?_
  have hbef : ∀ t < n, Val E₀ s₂ ((b0 :: bs).getD t 0) (fun k => B k * rp D 0 (t + 1) k) := by
    intro t ht
    cases t with
    | zero => exact (hb0.mono e₂).congr fun k _ => by simp only [rp]; grind
    | succ t => exact (hbs.2 t (by omega)).congr fun k _ => by rw [show 1 + t + 1 = t + 1 + 1 by omega]
  have hq : Val E₀ s₂ ((b0 :: bs).getD (n - 1) 0) Q :=
    (hbef (n - 1) (by omega)).congr fun k _ => by rw [show n - 1 + 1 = n by omega]
  have hcq : LinVal E₀ s₂ (if leaves then V ((b0 :: bs).getD (n - 1) 0) else sc 2 (V ((b0 :: bs).getD (n - 1) 0))) cq := by
    cases leaves
    · exact hq.lin2x
    · exact hq.lin
  refine Wp.bind (sqr_wp hcq) fun q2 s₃ e₃ hq2 => ?_
  refine Wp.bind (mul_wp hq2.lin (hq.mono e₃).lin) fun q3 s₄ e₄ hq3 => ?_
  refine Wp.bind (lin_wp ((hh (n - 1) (by omega)).mono (e₁.trans (e₂.trans (e₃.trans e₄))))) fun af s₅ e₅ haf => ?_
  have e05 : Ext E₀ s s₅ := e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅)))
  have hchd : ∀ j < n, ∀ l L s', Ext E₀ s₅ s' → OVal E₀ s' l L →
      Wp E₀ (chord (p.getD (2 * j) ⟨0, 0⟩) (p.getD (2 * j + 1) ⟨0, 0⟩) l q2 q3) s'
        (ChordV E₀ (xa j) (ma j) (xb j) (mb j) L (fun k => cq k * cq k) (fun k => cq k * cq k * Q k)) := by
    intro j hj l L s' e hl
    obtain ⟨h1, h2, h3, h4⟩ := hp j hj
    exact chord_wp (h1.mono (e05.trans e)) (h2.mono (e05.trans e)) (h3.mono (e05.trans e)) (h4.mono (e05.trans e)) hl
      ((hq2.mono e₄).mono (e₅.trans e)) (hq3.mono (e₅.trans e))
  have e25 : Ext E₀ s₂ s₅ := e₃.trans (e₄.trans e₅)
  refine Wp.bind (hchd (n - 1) (by omega) _ (fun k => B k * rp D 0 (n - 1) k * rp D (n - 1 + 1) (n - 1 - (n - 1)) k)
    s₅ (Ext.refl _ _) (((hbef (n - 2) (by omega)).mono e25).congr fun k _ => by
      rw [show n - 2 + 1 = n - 1 by omega, Nat.sub_self]; simp only [rp]; grind)) fun top s₆ e₆ htop => ?_
  refine Wp.bind (mids_wp (s₀ := s₅)
    (fun i l => chord (p.getD (2 * i) ⟨0, 0⟩) (p.getD (2 * i + 1) ⟨0, 0⟩) l q2 q3)
    (fun i => xApart (p.getD (2 * i) ⟨0, 0⟩) (p.getD (2 * i + 1) ⟨0, 0⟩)) (moreBy by_) (b0 :: bs) n D B
    (fun j L r s' => ChordV E₀ (xa j) (ma j) (xb j) (mb j) L (fun k => cq k * cq k) (fun k => cq k * cq k * Q k) r s')
    (fun _ _ _ _ _ h e => h.mono e) (fun j hj l L s' e hl => hchd j hj (some l) L s' e hl)
    (fun x f s' e hx => moreBy_wp hby (e05.trans e) hx) (fun j hj => (hh j hj).mono e05)
    (fun t ht => (hbef t ht).mono e25) (n - 2) af s₆ e₆ (by omega)
    ((haf.mono e₆).congr fun k _ => by
      rw [show n - 2 + 1 = n - 1 by omega, show n - 1 - (n - 2) = 1 by omega]; simp only [rp]; grind))
    fun rest s₇ e₇ hr => ?_
  have hlen : (top :: rest).length = n := by simp only [List.length_cons, hr.1]; omega
  refine Wp.pure ⟨by rw [List.length_reverse, hlen], (hq.mono (e25.trans (e₆.trans e₇))),
    (hq2.mono (e₄.trans (e₅.trans (e₆.trans e₇)))), (hq3.mono (e₅.trans (e₆.trans e₇))), fun j hj => ?_⟩
  rw [getD_reverse' _ _ (by omega), hlen]
  by_cases hj' : j = n - 1
  · subst hj'
    simp only [Nat.sub_self] at htop ⊢
    exact htop.mono e₇
  · have := hr.2 (n - 2 - j) (by omega)
    rw [show n - 2 - (n - 2 - j) = j by omega] at this
    rw [show (top :: rest).getD (n - 1 - j) ⟨0, 0⟩ = rest.getD (n - 2 - j) ⟨0, 0⟩ by
      rw [show n - 1 - j = (n - 2 - j) + 1 by omega]; rfl]
    exact this

/-! ## Lanes as values: the quad-add rounds -/

/-- A lane's combination of variables of `s`, whose value is `x`. -/
structure ScVal (E₀ : Nat → Nat → Fin m) (s : BS) (l : Sc) (x : Fin m) : Prop where
  lt : ∀ t ∈ l, t.1 < s.next
  val : scV (run E₀ s.body) l = x

theorem ScVal.nil (E₀ : Nat → Nat → Fin m) (s : BS) : ScVal E₀ s [] 0 := ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩

theorem Val.sc {E₀ : Nat → Nat → Fin m} {s : BS} {v : Nat} {f : Nat → Fin m} (h : Val E₀ s v f) {j : Nat}
    (hj : j < 4) : ScVal E₀ s (S v j) (f j) :=
  ⟨fun t ht => by simp only [S, List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht; exact h.lt,
    by show 0 + icf 1 _ = _; rw [icf_one, h.val j hj]; grind⟩

theorem lanes_wp {E₀ : Nat → Nat → Fin m} {s : BS} (ls : List Sc) (f : Nat → Fin m)
    (h : ∀ k < ls.length, ScVal E₀ s (ls.getD k []) (f k)) :
    Wp E₀ (lanes ls) s (fun r s' => Val E₀ s' r (fun k => if k < ls.length then f k else 0)) := by
  have h' := lanes_ok E₀ ls s (fun l hl t ht => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    have := (h k hk).lt t
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at this
    exact this ht)
  refine ⟨h'.ext, h'.lt, fun k hk => ?_⟩
  rw [h'.val k hk]
  by_cases hkl : k < ls.length
  · rw [ite_eq_left hkl, (h k hkl).val]
  · rw [ite_eq_right hkl, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-- The values of `quad`'s results, in its order. -/
def quadV (X N z e C x n c cube : Fin m) (last unit : Bool) : Fin m × Fin m × Fin m × Fin m × Fin m :=
  let l := (X + icf (-1) C) * (X + C)
  let g := N * N
  let q := if unit then N else N * e
  let xz := if unit then x else x * z
  let L := icf 3 l
  let LL := L * L
  let b := icf (-1) X * g
  let gq := q * g
  let U := xz * g
  let M := icf 2 b + LL
  let D := M + b
  let h := M + icf (-1) U
  let H := icf 2 (L * D) + g * g
  let s := H + gq * n
  let I := icf 4 (h * h)
  let zw := if last then C else z
  let v := h * icf 2 H
  let w := if unit && !last then g else g * zw
  let E := s * s + icf (-1) ((icf 2 M + U) * I)
  let sE := E * s
  let F := E * E
  let j := sE + v * I
  let e' := E * gq * F
  let z' := w * F
  let k := j + sE
  let zc := if last then e' else z'
  let by_ := if last then cube else c
  (U * F + v * k, (icf 2 H * j + icf (-1) F) * k + e' * n, z', e', zc * by_)

/-! ## The comb -/

theorem Val.perm {E₀ : Nat → Nat → Fin m} {s : BS} {v : Nat} {f : Nat → Fin m} (h : Val E₀ s v f)
    (i0 i1 i2 i3 : Nat) (hi : i0 < 4 ∧ i1 < 4 ∧ i2 < 4 ∧ i3 < 4) :
    LinVal E₀ s [(.perm (.var v) i0 i1 i2 i3, 1)] (fun k => f ([i0, i1, i2, i3].getD k 0)) := by
  have hk : ∀ k < 4, [i0, i1, i2, i3].getD k 0 < 4 := by
    intro k hk
    match k, hk with
    | 0, _ => exact hi.1
    | 1, _ => exact hi.2.1
    | 2, _ => exact hi.2.2.1
    | 3, _ => exact hi.2.2.2
  refine ⟨fun t ht k p hp => ?_, fun k hk' => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; cases hp; exact h.lt
  · show 0 + icf 1 (veV _ (.perm (.var v) i0 i1 i2 i3) k) = _
    rw [icf_one]
    show 0 + run E₀ s.body v ([i0, i1, i2, i3].getD k 0) = _
    rw [h.val _ (hk k hk')]; grind

/-- `others`: the product of the other lanes' values, and of all. -/
theorem others_wp {E₀ : Nat → Nat → Fin m} {s : BS} {v : Nat} {f : Nat → Fin m} (h : Val E₀ s v f) :
    let p1 := fun k => [1, 0, 3, 2].getD k 0
    let p2 := fun k => [2, 3, 0, 1].getD k 0
    let l := fun k => f (p1 k) * (f (p2 k) * f (p1 (p2 k)))
    Wp E₀ (others v) s (fun r s' => Val E₀ s' r.1 l ∧ Val E₀ s' r.2 (fun k => f k * l k)) := by
  intro p1 p2 l
  unfold others
  refine Wp.bind (mul_wp h.lin (h.perm 1 0 3 2 (by decide))) fun b s₁ e₁ hb => ?_
  refine Wp.bind (mul_wp ((h.mono e₁).perm 1 0 3 2 (by decide)) (hb.perm 2 3 0 1 (by decide))) fun l' s₂ e₂ hl => ?_
  refine Wp.bind (mul_wp ((h.mono (e₁.trans e₂)).lin) hl.lin) fun all s₃ e₃ ha => ?_
  exact Wp.pure ⟨hl.mono e₃, ha⟩

/-- Pair `j`'s chord of a level, in lane `k`. -/
def levelOut (xa ma xb mb : Nat → Nat → Fin m) (B : Nat → Fin m) (n : Nat) (leaves : Bool) (j k : Nat) :
    Fin m × Fin m :=
  let D := fun j k => xb j k - xa j k
  let Q := B k * rp D 0 n k
  let cq := if leaves then Q else Q + Q
  VG.Proof.Weierstrass.chordF (xa j k) (ma j k) (xb j k) (mb j k) (B k * rp D 0 j k * rp D (j + 1) (n - 1 - j) k)
    (cq * cq) (cq * cq * Q)

/-- The factor of a level, in lane `k`. -/
def levelQ (xa xb : Nat → Nat → Fin m) (B : Nat → Fin m) (n k : Nat) : Fin m :=
  B k * rp (fun j k => xb j k - xa j k) 0 n k

theorem xApart_val {E₀ : Nat → Nat → Fin m} {s : BS} {a b : Pt} {fa fb : Nat → Fin m} (ha : Val E₀ s a.x fa)
    (hb : Val E₀ s b.x fb) : LinVal E₀ s (xApart a b) (fun k => fb k - fa k) :=
  (hb.lin2 ha 1 (-1)).congr fun k _ => by rw [icf_one, icf_m1]; try grind

/-! ## The joins as quad-adds -/

theorem icf_3 (x : Fin m) : icf 3 x = x + x + x := by
  have := icf_add 2 1 x; rw [icf_one, icf_2] at this; exact this
theorem icf_4 (x : Fin m) : icf 4 x = x + x + x + x := by
  have := icf_add 3 1 x; rw [icf_one, icf_3] at this; exact this
/-- The middle joins compute `quadF`. -/
theorem quadV_ff (X N z e C x n c cube : Fin m) :
    (quadV X N z e C x n c cube false false) = (VG.Proof.Weierstrass.quadF X N z e C x n c) := by
  simp only [quadV, VG.Proof.Weierstrass.quadF, icf_m1, icf_2, icf_3, icf_4, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  generalize hm1 : (X - C) * (X + C) = m1
  rw [show (X + -C) * (X + C) = m1 by rw [← hm1]; grind]
  generalize N * N = g
  generalize N * e = p
  generalize x * z = xz
  generalize hL : 3 * m1 = L
  rw [show m1 + m1 + m1 = L by rw [← hL]; grind]
  generalize L * L = A
  generalize hb : g * X = b1
  rw [show -X * g = -b1 by rw [← hb]; grind]
  generalize hgp : g * p = gp
  rw [show p * g = gp by rw [← hgp]; grind]
  generalize hU : g * xz = U
  rw [show xz * g = U by rw [← hU]; grind]
  generalize hM : A - 2 * b1 = M
  rw [show -b1 + -b1 + A = M by rw [← hM]; grind]
  generalize hD : A - 3 * b1 = D
  rw [show M + -b1 = D by rw [← hD, ← hM]; grind]
  generalize hh : M - U = h
  rw [show M + -U = h by rw [← hh]; grind]
  generalize L * D = LD
  generalize g * g = G
  generalize gp * n = S
  generalize hI : h * h = I
  generalize hH : G + 2 * LD = H
  rw [show LD + LD + G = H by rw [← hH]; grind]
  generalize H + S = r
  generalize g * z = w
  generalize hE : r * r - 4 * (I * (U + 2 * M)) = E
  rw [show r * r + -((M + M + U) * (I + I + I + I)) = E by rw [← hE]; grind]
  generalize E * E = FF
  generalize hv : gp * E = v
  rw [show E * gp = v by rw [← hv]; grind]
  generalize hq : 2 * (h * H) = q
  rw [show h * (H + H) = q by rw [← hq]; grind]
  simp only [Prod.mk.injEq]
  exact ⟨by grind, by grind, trivial, trivial, by grind⟩

/-- The only join, the first and the last, from `z = e = 1`. -/
theorem quadV_unit_last (X N z e C x n c cube : Fin m) :
    quadV X N z e C x n c cube true true = quadV X N 1 1 C x n c cube true false := by
  simp only [quadV, Fin.mul_one, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.and_false]

/-- The last join: `z` takes the factor `c`, and `C` is `e` times `cube`. -/
theorem quadV_last (X N z e x n c cube : Fin m) :
    quadV X N z e (c * z) x n c cube true false =
      ((quadV X N z e (c * z) x n c cube false false).1, (quadV X N z e (c * z) x n c cube false false).2.1,
        c * (quadV X N z e (c * z) x n c cube false false).2.2.1, (quadV X N z e (c * z) x n c cube false false).2.2.2.1,
        (quadV X N z e (c * z) x n c cube false false).2.2.2.1 * cube) := by
  have key : ∀ g F : Fin m, g * (c * z) * F = c * (g * z * F) := by intro g F; grind
  simp only [quadV, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, Bool.false_and]
  exact ⟨trivial, trivial, key _ _, trivial⟩

/-! ## The levels as sums of points -/

theorem rp_split (D : Nat → Nat → Fin m) (k : Nat) : ∀ (a b c : Nat), rp D a (b + c) k = rp D a b k * rp D (a + b) c k
  | a, 0, c => by simp only [Nat.zero_add, rp, Nat.add_zero]; grind
  | a, b + 1, c => by
    rw [show b + 1 + c = (b + c) + 1 by omega, rp, rp_split D k (a + 1) b c, rp,
      show a + 1 + b = a + (b + 1) by omega]; grind

theorem rp_mul_D (D : Nat → Nat → Fin m) (k : Nat) {j n : Nat} (hj : j < n) :
    rp D 0 j k * rp D (j + 1) (n - 1 - j) k * D j k = rp D 0 n k := by
  rw [show n = j + (1 + (n - 1 - j)) by omega, rp_split D k 0 j, Nat.zero_add, rp_split D k j 1, rp, rp,
    show n - 1 - j = (j + (1 + (n - 1 - j))) - 1 - j by omega, show j + 1 = j + 1 + 0 by rfl]
  grind

end

section Points
open Spec.Weierstrass VG.Proof.Weierstrass
variable {C : Curve}

theorem rp_ne (hC : Law C) (D : Nat → Nat → Fe C) (k : Nat) :
    ∀ (a c : Nat), (∀ j, a ≤ j → j < a + c → D j k ≠ 0) → rp D a c k ≠ 0
  | _, 0, _ => hC.one_ne_zero
  | a, c + 1, h => hC.mul_ne_zero (h a (Nat.le_refl _) (by omega))
      (rp_ne hC D k (a + 1) c fun j h1 h2 => h j (by omega) (by omega))

/-- A level as sums of points: pair `j` holds the affine points `(ax j, ay j)` and `(bx j, by' j)` of distinct
abscissas at the scale `F`, whose ordinates are scaled by `μ` (`1` and `F = 1` for the leaves, else `2`); its
results are minus their sums at the scale `cq F`, `cq` the level's factor `Q` for the leaves, else `2 Q`. -/
theorem level_scl (hC : Law C) (xa ma xb mb : Nat → Nat → Fe C) (B : Nat → Fe C) (n : Nat) (leaves : Bool)
    (k : Nat) (F μ : Fe C) (ax ay bx by' : Nat → Fe C) (h2 : (2 : Fe C) ≠ 0) (hB : B k ≠ 0) (hF : F ≠ 0)
    (hμ : if leaves then μ = 1 ∧ F = 1 else μ = 2) (hd : ∀ j < n, ax j ≠ bx j)
    (hxa : ∀ j < n, xa j k = ax j * (F * F)) (hma : ∀ j < n, ma j k = μ * ay j * (F * F * F))
    (hxb : ∀ j < n, xb j k = bx j * (F * F)) (hmb : ∀ j < n, mb j k = μ * by' j * (F * F * F)) :
    levelQ xa xb B n k ≠ 0 ∧ ∀ j < n,
      Scl C (levelOut xa ma xb mb B n leaves j k).1 (levelOut xa ma xb mb B n leaves j k).2
        ((if leaves then levelQ xa xb B n k else levelQ xa xb B n k + levelQ xa xb B n k) * F)
        (negPt (Spec.Weierstrass.add (.affine (ax j) (ay j)) (.affine (bx j) (by' j)))) := by
  have hD : ∀ j < n, xb j k - xa j k = (bx j - ax j) * (F * F) := fun j hj => by rw [hxa j hj, hxb j hj]; grind
  have hQ : levelQ xa xb B n k ≠ 0 := by
    refine hC.mul_ne_zero hB (rp_ne hC _ k 0 n fun j _ hj => ?_)
    rw [hD j (by omega)]
    exact hC.mul_ne_zero (fun e => hd j (by omega) (eq_of_sub_eq_zero' e).symm) (hC.mul_ne_zero hF hF)
  refine ⟨hQ, fun j hj => ?_⟩
  have hl := rp_mul_D (fun j k => xb j k - xa j k) k hj
  simp only [levelOut, levelQ] at hQ ⊢
  rw [hxa j hj, hma j hj, hxb j hj, hmb j hj]
  generalize rp (fun j k => xb j k - xa j k) 0 j k = r0 at hl
  generalize rp (fun j k => xb j k - xa j k) (j + 1) (n - 1 - j) k = r1 at hl
  generalize rp (fun j k => xb j k - xa j k) 0 n k = Q at hl hQ
  rw [hD j hj] at hl
  cases leaves with
  | true =>
    obtain ⟨rfl, rfl⟩ := hμ
    simp only [↓reduceIte] at hQ ⊢
    refine chordF_scl hC (hd j hj) ?_ ?_ ?_ ?_ <;> grind
  | false =>
    subst hμ
    simp only [Bool.false_eq_true, ↓reduceIte] at hQ ⊢
    refine chordF_scl hC (hd j hj) ?_ ?_ ?_ ?_
    · rw [show B k * Q + B k * Q = 2 * (B k * Q) by grind]; exact hC.mul_ne_zero (hC.mul_ne_zero h2 hQ) hF
    · grind
    · grind
    · grind

theorem scl_affine {x n F : Fe C} {P : Point C} (h : Scl C x n F P) :
    P = .affine (afx P) (afy P) ∧ x = afx P * (F * F) ∧ n = 2 * afy P * (F * F * F) := by
  obtain ⟨-, a, b, rfl, hx, hn⟩ := h
  exact ⟨rfl, hx, hn⟩

theorem two_ne (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {x : Fe C} (hx : x ≠ 0) : x + x ≠ 0 := by
  rw [show x + x = 2 * x by grind]; exact hC.mul_ne_zero h2 hx

theorem scl_sub_ne (hC : Law C) {x1 n1 x2 n2 F : Fe C} {P1 P2 : Point C} (h1 : Scl C x1 n1 F P1)
    (h2 : Scl C x2 n2 F P2) (hd : afx P1 ≠ afx P2) : x2 - x1 ≠ 0 := by
  rw [(scl_affine h1).2.1, (scl_affine h2).2.1]
  intro e
  have : (afx P2 - afx P1) * (F * F) = 0 := by grind
  rcases Classical.em (afx P2 - afx P1 = 0) with h | h
  · exact hd (eq_of_sub_eq_zero' h).symm
  · exact hC.mul_ne_zero h (hC.mul_ne_zero h1.1 h1.1) this

/-- A level above the leaves, from its pairs as points at the scale `F`. -/
theorem level_pts (hC : Law C) (h2 : (2 : Fe C) ≠ 0) (xa ma xb mb : Nat → Nat → Fe C) (B : Nat → Fe C) (n k : Nat)
    (F : Fe C) (Pa Pb : Nat → Point C) (hn : 0 < n) (hB : B k ≠ 0)
    (ha : ∀ j < n, Scl C (xa j k) (ma j k) F (Pa j)) (hb : ∀ j < n, Scl C (xb j k) (mb j k) F (Pb j))
    (hd : ∀ j < n, afx (Pa j) ≠ afx (Pb j)) :
    levelQ xa xb B n k ≠ 0 ∧ ∀ j < n,
      Scl C (levelOut xa ma xb mb B n false j k).1 (levelOut xa ma xb mb B n false j k).2
        ((levelQ xa xb B n k + levelQ xa xb B n k) * F) (negPt (Spec.Weierstrass.add (Pa j) (Pb j))) := by
  have h := level_scl hC xa ma xb mb B n false k F 2 (fun j => afx (Pa j)) (fun j => afy (Pa j))
    (fun j => afx (Pb j)) (fun j => afy (Pb j)) h2 hB (ha 0 hn).1 rfl hd
    (fun j hj => (scl_affine (ha j hj)).2.1) (fun j hj => (scl_affine (ha j hj)).2.2)
    (fun j hj => (scl_affine (hb j hj)).2.1) (fun j hj => (scl_affine (hb j hj)).2.2)
  refine ⟨h.1, fun j hj => ?_⟩
  have h' := h.2 j hj
  simp only [Bool.false_eq_true, ↓reduceIte] at h'
  rwa [← (scl_affine (ha j hj)).1, ← (scl_affine (hb j hj)).1] at h'

/-- The level of the leaves, affine points. -/
theorem level_leaves (hC : Law C) (h2 : (2 : Fe C) ≠ 0) (xa ma xb mb : Nat → Nat → Fe C) (B : Nat → Fe C)
    (n k : Nat) (Pa Pb : Nat → Point C) (hB : B k ≠ 0)
    (ha : ∀ j < n, Pa j = .affine (xa j k) (ma j k)) (hb : ∀ j < n, Pb j = .affine (xb j k) (mb j k))
    (hd : ∀ j < n, xa j k ≠ xb j k) :
    levelQ xa xb B n k ≠ 0 ∧ ∀ j < n,
      Scl C (levelOut xa ma xb mb B n true j k).1 (levelOut xa ma xb mb B n true j k).2
        (levelQ xa xb B n k) (negPt (Spec.Weierstrass.add (Pa j) (Pb j))) := by
  have h := level_scl hC xa ma xb mb B n true k 1 1 (fun j => xa j k) (fun j => ma j k)
    (fun j => xb j k) (fun j => mb j k) h2 hB hC.one_ne_zero ⟨rfl, rfl⟩ hd
    (fun j _ => by grind) (fun j _ => by grind) (fun j _ => by grind) (fun j _ => by grind)
  refine ⟨h.1, fun j hj => ?_⟩
  have h' := h.2 j hj
  simp only [↓reduceIte, Fin.mul_one] at h'
  rwa [← ha j hj, ← hb j hj] at h'

/-- `alone`'s chord as a sum of points at the scale `F`. -/
theorem alone_pts (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {xa ma xb mb L F : Fe C} {Pa Pb : Point C} (hL : L ≠ 0)
    (ha : Scl C xa ma F Pa) (hb : Scl C xb mb F Pb) (hd : afx Pa ≠ afx Pb) :
    (xb - xa) * L ≠ 0 ∧
      Scl C (chordF xa ma xb mb L (((xb - xa) * L + (xb - xa) * L) * ((xb - xa) * L + (xb - xa) * L))
          (((xb - xa) * L + (xb - xa) * L) * ((xb - xa) * L + (xb - xa) * L) * ((xb - xa) * L))).1
        (chordF xa ma xb mb L (((xb - xa) * L + (xb - xa) * L) * ((xb - xa) * L + (xb - xa) * L))
          (((xb - xa) * L + (xb - xa) * L) * ((xb - xa) * L + (xb - xa) * L) * ((xb - xa) * L))).2
        (((xb - xa) * L + (xb - xa) * L) * F) (negPt (Spec.Weierstrass.add Pa Pb)) := by
  obtain ⟨ea, hxa, hma⟩ := scl_affine ha
  obtain ⟨eb, hxb, hmb⟩ := scl_affine hb
  have hF := ha.1
  have hD : xb - xa = (afx Pb - afx Pa) * (F * F) := by rw [hxa, hxb]; grind
  have hQ : (xb - xa) * L ≠ 0 := by
    rw [hD]
    exact hC.mul_ne_zero (hC.mul_ne_zero (fun e => hd (eq_of_sub_eq_zero' e).symm) (hC.mul_ne_zero hF hF)) hL
  refine ⟨hQ, ?_⟩
  rw [ea, eb]
  generalize hQv : (xb - xa) * L = Q at hQ
  rw [hD] at hQv
  rw [hxa, hma, hxb, hmb]
  refine chordF_scl (μ := 2) hC hd ?_ ?_ ?_ ?_
  · rw [show Q + Q = 2 * Q by grind]; exact hC.mul_ne_zero (hC.mul_ne_zero h2 hQ) hF
  · grind
  · grind
  · rw [← hQv]; grind

/-! ## The joins as points -/

/-- One join, `R ← −(4 R + T)`: `R` affine `(rx, ry)` as `(X, N, z, e, C')` over the scale `F` with `z = Z²`,
`e = Z³`, `C' = F² z`; `T` at the scale `F`. Unless `2 R = O`, `2 R` and `T` share an abscissa, or `2 R + T` and
`2 R` do, the result is `−(4 R + T)` in the same form, over `Z'`. -/
theorem join_pts (hC : Law C) (ha : (Fin.ofNat C.p C.a : Fe C) = -3) (h2 : (2 : Fe C) ≠ 0)
    {rx ry F Z X N z e C' x n c : Fe C} {T : Point C} (hF : F ≠ 0) (hZ : Z ≠ 0) (hy : ry ≠ 0)
    (hX : X = rx * (F * F) * (Z * Z)) (hN : N = 2 * ry * (F * F * F) * (Z * Z * Z)) (hz : z = Z * Z)
    (he : e = Z * Z * Z) (hC' : C' = F * F * z) (hc : c = F * F) (hT : Scl C x n F T)
    (hST : afx (Spec.Weierstrass.add (.affine rx ry) (.affine rx ry)) ≠ afx T)
    (hSTS : afx (Spec.Weierstrass.add (Spec.Weierstrass.add (.affine rx ry) (.affine rx ry)) T) ≠
      afx (Spec.Weierstrass.add (.affine rx ry) (.affine rx ry))) :
    ∃ Z', Z' ≠ 0 ∧
      Scl C (quadF X N z e C' x n c).1 (quadF X N z e C' x n c).2.1 (F * Z')
        (negPt (Spec.Weierstrass.add (Spec.Weierstrass.add (Spec.Weierstrass.add (.affine rx ry) (.affine rx ry)) T)
          (Spec.Weierstrass.add (.affine rx ry) (.affine rx ry)))) ∧
      (quadF X N z e C' x n c).2.2.1 = Z' * Z' ∧ (quadF X N z e C' x n c).2.2.2.1 = Z' * Z' * Z' ∧
      (quadF X N z e C' x n c).2.2.2.2 = F * F * (Z' * Z') := by
  have hd := dbl_scl hC ha h2 hF hZ hy hX hN (hC'.trans (by rw [hz]))
  have hNZ : N * Z ≠ 0 := by
    have := hd.1; intro e0; exact this (by rw [e0]; grind)
  have hT' := hT.lift hC hNZ
  have hd' : Scl C (quadM X N C') (-(quadH X N C')) (F * (N * Z))
      (Spec.Weierstrass.add (.affine rx ry) (.affine rx ry)) := hd
  have hx : quadM X N C' ≠ x * ((N * Z) * (N * Z)) := fun e0 =>
    scl_sub_ne hC hd' hT' hST (by rw [← e0]; grind)
  have hE := twiceF_E_ne hC h2 hd' hT' hx hSTS
  obtain ⟨h1, h2', h3, h4⟩ := quadF_scl hC ha h2 hF hZ hy hX hN hz he hC' hT hx hE
  refine ⟨_, fun e0 => h1.1 (by rw [e0]; grind), h1, h2', h3, by rw [h4, hc]⟩

/-- `−(4 R + T)`, as the join computes it. -/
def joinPt (R T : Point C) : Point C :=
  negPt (Spec.Weierstrass.add (Spec.Weierstrass.add (Spec.Weierstrass.add R R) T) (Spec.Weierstrass.add R R))

/-- What a join needs: `2 R ≠ O`, and `2 R` and `T`, and `2 R + T` and `2 R`, of distinct abscissas. -/
structure JoinOk (R T : Point C) : Prop where
  y : afy R ≠ 0
  st : afx (Spec.Weierstrass.add R R) ≠ afx T
  sts : afx (Spec.Weierstrass.add (Spec.Weierstrass.add R R) T) ≠ afx (Spec.Weierstrass.add R R)

theorem join_step (hC : Law C) (ha : (Fin.ofNat C.p C.a : Fe C) = -3) (h2 : (2 : Fe C) ≠ 0)
    {F Z X N z e C' x n c : Fe C} {R T : Point C} (hZ : Z ≠ 0) (hR : Scl C X N (F * Z) R) (hz : z = Z * Z)
    (he : e = Z * Z * Z) (hC' : C' = F * F * z) (hc : c = F * F) (hT : Scl C x n F T) (hJ : JoinOk R T) :
    ∃ Z', Z' ≠ 0 ∧ Scl C (quadF X N z e C' x n c).1 (quadF X N z e C' x n c).2.1 (F * Z') (joinPt R T) ∧
      (quadF X N z e C' x n c).2.2.1 = Z' * Z' ∧ (quadF X N z e C' x n c).2.2.2.1 = Z' * Z' * Z' ∧
      (quadF X N z e C' x n c).2.2.2.2 = F * F * (Z' * Z') := by
  obtain ⟨eR, hX, hN⟩ := scl_affine hR
  obtain ⟨hy, hst, hsts⟩ := hJ
  rw [eR] at hst hsts
  rw [eR, joinPt]
  exact join_pts hC ha h2 hT.1 hZ hy (by rw [hX]; grind) (by rw [hN]; grind) hz he hC' hc hT hst hsts

end Points

end VG.Proof.Fe48.X86_64.P384Tree
