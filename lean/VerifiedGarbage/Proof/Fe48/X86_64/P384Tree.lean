module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Tree
public import VerifiedGarbage.Proof.Fe48.X86_64.Fld

/-!
# What the P-384 comb's statements compute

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

theorem ScLt.mono {n n' : Nat} {ls : List Sc} (h : ScLt n ls) (hn : n ≤ n') : ScLt n' ls :=
  fun l hl t ht => Nat.lt_of_lt_of_le (h l hl t ht) hn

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

end

end VG.Proof.Fe48.X86_64.P384Tree
