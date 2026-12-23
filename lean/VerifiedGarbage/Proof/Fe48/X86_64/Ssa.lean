module

public import VerifiedGarbage.Proof.Fe48.X86_64.Pts

-- separate module: facts about programs in single assignment, generic, apart from the checker that uses them

/-!
# Programs of blocks as graphs of values

A long program of blocks (`Pts.lean`) is easier to reason about as the values it computes: a list of nodes
(`Nd`), each an input, a product of two earlier nodes, or a linear combination of earlier nodes (`evF`'s
shape). `nodeV` is the value of every node. A program's elements are labelled with nodes (`Lab`), and
`LabOk`, which the kernel evaluates, checks that every block computes its elements' nodes from those before:
then each element after the program is its node's value (`seqX_lab`). What the nodes compute is proved from
their shapes alone (`NodeEq`), a few at a time, so that the proof of a formula is about its own nodes wherever
the program has them.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64

/-- A node: input `k`, the product of nodes `a` and `b`, or a linear combination of nodes. -/
inductive Nd where
  | inp (k : Nat)
  | mul (a b : Nat)
  | lin (l : List Tm)

section
variable {m : Nat} [NeZero m]

/-- A node's value, from those of the others. -/
def Nd.val (env : Nat → Fin m) (V : Nat → Fin m) : Nd → Fin m
  | .inp k => env k
  | .mul a b => V a * V b
  | .lin l => evF V l

/-- The values of the nodes `ds` after the values `v`, each from those before it. -/
def vals (env : Nat → Fin m) : List Nd → List (Fin m) → List (Fin m)
  | [], v => v
  | d :: ds, v => vals env ds (v ++ [d.val env fun a => v.getD a 0])

/-- The value of every node. -/
def nodeV (env : Nat → Fin m) (ns : List Nd) (t : Nat) : Fin m := (vals env ns []).getD t 0

end

/-- Every node refers only to nodes before it, the first after `o` others. -/
def Nd.back (t : Nat) : Nd → Bool
  | .inp _ => true
  | .mul a b => a < t && b < t
  | .lin l => l.all fun x => x.i < t

def Back (ns : List Nd) : Prop := ∀ t < ns.length, (ns.getD t (.inp 0)).back t = true

instance (ns : List Nd) : Decidable (Back ns) := inferInstanceAs (Decidable (∀ t < ns.length, _))

section
variable {m : Nat} [NeZero m]

theorem Nd.val_congr (env : Nat → Fin m) {V W : Nat → Fin m} {t : Nat} {d : Nd} (hb : d.back t = true)
    (h : ∀ a < t, V a = W a) : d.val env V = d.val env W := by
  cases d with
  | inp k => rfl
  | mul a b =>
    simp only [Nd.back, Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [Nd.val, h a hb.1, h b hb.2]
  | lin l =>
    simp only [Nd.back, List.all_eq_true, decide_eq_true_eq] at hb
    exact evF_congr fun x hx => h x.i (hb x hx)

theorem vals_length (env : Nat → Fin m) : ∀ (ds : List Nd) (v : List (Fin m)), (vals env ds v).length = v.length + ds.length
  | [], v => by simp [vals]
  | d :: ds, v => by rw [vals, vals_length env ds, List.length_append, List.length_cons]; simp; omega

theorem vals_keep (env : Nat → Fin m) : ∀ (ds : List Nd) (v : List (Fin m)) {i : Nat}, i < v.length →
    (vals env ds v).getD i 0 = v.getD i 0
  | [], v, _, _ => rfl
  | d :: ds, v, i, hi => by
    rw [vals, vals_keep env ds _ (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem vals_node (env : Nat → Fin m) : ∀ (ds : List Nd) (v : List (Fin m)),
    (∀ t < ds.length, (ds.getD t (.inp 0)).back (v.length + t) = true) →
    ∀ t < ds.length, (vals env ds v).getD (v.length + t) 0 =
      (ds.getD t (.inp 0)).val env fun a => (vals env ds v).getD a 0
  | [], _, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | d :: ds, v, hb, t, ht => by
    cases t with
    | zero =>
      have hb0 := hb 0 (by simp)
      simp only [List.getD_cons_zero, Nat.add_zero] at hb0 ⊢
      rw [vals, vals_keep env ds _ (by simp)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      refine Nd.val_congr env hb0 fun a ha => ?_
      have := vals_keep env ds (v ++ [d.val env fun a => v.getD a 0]) (i := a) (by simp; omega)
      simp only [List.getD_eq_getElem?_getD] at this ⊢
      rw [this, List.getElem?_append_left ha]
    | succ k =>
      have ih := vals_node env ds (v ++ [d.val env fun a => v.getD a 0])
        (fun t ht => by
          have := hb (t + 1) (by simp; omega)
          simp only [List.getD_cons_succ] at this
          simpa [Nat.add_assoc, Nat.add_comm 1 t] using this) k (by simp at ht; omega)
      simp only [List.length_append, List.length_singleton] at ih
      rw [vals, show v.length + (k + 1) = v.length + 1 + k by omega, ih]
      rfl

/-- Each node's value is its operation on the values of the nodes before it. -/
theorem nodeV_eq (env : Nat → Fin m) {ns : List Nd} (hb : Back ns) {t : Nat} (ht : t < ns.length) :
    nodeV env ns t = (ns.getD t (.inp 0)).val env (nodeV env ns) := by
  have := vals_node env ns [] (fun t ht => by simpa using hb t ht) t ht
  simp only [List.length_nil, Nat.zero_add] at this
  exact this

end

/-! ## Labels of a program's elements -/

/-- The node of a product of two labelled elements. -/
def isMul (ns : List Nd) (r a b : Nat) : Bool :=
  r < ns.length && match ns.getD r (.inp 0) with
    | .mul a' b' => a' == a && b' == b
    | _ => false

/-- Terms over elements, as terms over their labels. -/
def mapTm (lab : List Nat) (l : List Tm) : List Tm := l.map fun t => { t with i := lab.getD t.i 0 }

def tmEq (a b : Tm) : Bool := a.i == b.i && a.c == b.c && a.s == b.s

def tmsEq : List Tm → List Tm → Bool
  | [], [] => true
  | a :: l, b :: l' => tmEq a b && tmsEq l l'
  | _, _ => false

/-- A copy of a labelled element. -/
def copyOk (lab : List Nat) (r : Nat) : List Tm → Bool
  | [t] => t.c == 1 && !t.s && r == lab.getD t.i 0
  | _ => false

/-- A linear combination's node. -/
def nodeOk (ns : List Nd) (lab : List Nat) (r : Nat) (l : List Tm) : Bool :=
  r < ns.length && match ns.getD r (.inp 0) with
    | .lin l' => tmsEq l' (mapTm lab l)
    | _ => false

/-- An element made by a linear block: a copy of a labelled element, or a linear combination's node. -/
def linOk (ns : List Nd) (lab : List Nat) (r : Nat) (l : List Tm) : Bool :=
  (l.all fun t => t.i < lab.length) && (copyOk lab r l || nodeOk ns lab r l)

/-- A block's elements have the labels `r`, from those `lab` before. -/
def Blk.labOk (ns : List Nd) (lab r : List Nat) : Blk → Bool
  | .sqr => 4 ≤ lab.length && r.length == 4 && (List.range 4).all fun k => isMul ns (r.getD k 0) (lab.getD k 0) (lab.getD k 0)
  | .mul => 8 ≤ lab.length && r.length == 4 &&
      (List.range 4).all fun k => isMul ns (r.getD k 0) (lab.getD k 0) (lab.getD (4 + k) 0)
  | .lin o _ => r.length == o.length && (List.range o.length).all fun j => linOk ns lab (r.getD j 0) (o.getD j ⟨0, 0, []⟩).l

/-- The labels after a block. -/
def Blk.lab (lab r : List Nat) : Blk → List Nat
  | .sqr => r ++ lab.drop 4
  | .mul => r ++ lab.drop 8
  | .lin _ _ => r

/-- Every block of a program computes its elements' labels from those before, the labels `rs` of each block's in turn. -/
def LabOk (ns : List Nd) : List Nat → List Blk → List (List Nat) → Bool
  | _, [], _ => true
  | lab, b :: l, r :: rs => b.labOk ns lab r && LabOk ns (b.lab lab r) l rs
  | _, _ :: _, [] => false

/-- The labels after a program. -/
def labs : List Nat → List Blk → List (List Nat) → List Nat
  | lab, [], _ => lab
  | lab, b :: l, r :: rs => labs (b.lab lab r) l rs
  | lab, _ :: _, [] => lab

section
variable {m : Nat} [NeZero m]

theorem tmsEq_eq : ∀ {a b : List Tm}, tmsEq a b = true → a = b
  | [], [], _ => rfl
  | x :: l, y :: l', h => by
    simp only [tmsEq, tmEq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [tmsEq_eq h4]
    cases x; cases y; simp_all
  | [], _ :: _, h => by simp [tmsEq] at h
  | _ :: _, [], h => by simp [tmsEq] at h

theorem evF_mapTm (V : Nat → Fin m) (lab : List Nat) : ∀ l : List Tm,
    evF V (mapTm lab l) = evF (fun i => V (lab.getD i 0)) l
  | [] => rfl
  | t :: l => by simp only [mapTm, List.map_cons] at *; unfold evF; rw [← mapTm, evF_mapTm V lab l]

/-- A labelled program's elements are the values of their labels' nodes. -/
def LabX (V : Nat → Fin m) (lab : List Nat) (x : Nat → Fin m) : Prop := ∀ i < lab.length, x i = V (lab.getD i 0)

theorem isMul_val (env : Nat → Fin m) {ns : List Nd} (hb : Back ns) {r a b : Nat} (h : isMul ns r a b = true) :
    nodeV env ns r = nodeV env ns a * nodeV env ns b := by
  simp only [isMul, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hr, h⟩ := h
  rw [nodeV_eq env hb hr]
  revert h
  generalize ns.getD r (.inp 0) = d
  cases d with
  | mul a' b' => simp only [Bool.and_eq_true, beq_iff_eq]; rintro ⟨rfl, rfl⟩; rfl
  | _ => simp

theorem copyOk_val {V : Nat → Fin m} {lab : List Nat} {r : Nat} : ∀ {l : List Tm}, copyOk lab r l = true →
    evF (fun i => V (lab.getD i 0)) l = V r
  | [⟨i, c, s⟩], h => by
    simp only [copyOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨⟨hc, hs⟩, hr⟩ := h
    subst hc hs hr
    simp only [evF, Bool.cond_false, fin1]; grind
  | [], h => by simp [copyOk] at h
  | _ :: _ :: _, h => by simp [copyOk] at h

theorem nodeOk_val (env : Nat → Fin m) {ns : List Nd} (hb : Back ns) {lab : List Nat} {r : Nat} {l : List Tm}
    (h : nodeOk ns lab r l = true) : evF (fun i => nodeV env ns (lab.getD i 0)) l = nodeV env ns r := by
  simp only [nodeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hr, h⟩ := h
  rw [nodeV_eq env hb hr]
  revert h; generalize ns.getD r (.inp 0) = d
  cases d with
  | lin l' => intro h; rw [Nd.val, tmsEq_eq h, evF_mapTm]
  | _ => simp

theorem linOk_val (env : Nat → Fin m) {ns : List Nd} (hb : Back ns) {lab : List Nat} {x : Nat → Fin m}
    (hx : LabX (nodeV env ns) lab x) {r : Nat} {l : List Tm} (h : linOk ns lab r l = true) :
    evF x l = nodeV env ns r := by
  simp only [linOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨hl, h⟩ := h
  rw [evF_congr (y := fun i => nodeV env ns (lab.getD i 0)) fun t ht => hx t.i (hl t ht)]
  rcases h with h | h
  · exact copyOk_val h
  · exact nodeOk_val env hb h

theorem blk_lab (env : Nat → Fin m) {ns : List Nd} (hb : Back ns) {lab r : List Nat} {x : Nat → Fin m}
    (hx : LabX (nodeV env ns) lab x) {b : Blk} (h : b.labOk ns lab r = true) :
    LabX (nodeV env ns) (b.lab lab r) (b.val x) := by
  cases b with
  | sqr =>
    simp only [Blk.labOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨hl, hr⟩, hk⟩ := h
    intro i hi
    simp only [Blk.lab, List.length_append, List.length_drop, hr] at hi
    simp only [Blk.lab, Blk.val, sq4]
    by_cases h4 : i < 4
    · simp only [h4, ↓reduceIte]; rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD,
        isMul_val env hb (hk i h4), hx i (by omega)]
    · simp only [h4, ↓reduceIte]; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hr, List.getElem?_drop,
        ← List.getD_eq_getElem?_getD, hx _ (by omega)]
      congr 2; omega
  | mul =>
    simp only [Blk.labOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨hl, hr⟩, hk⟩ := h
    intro i hi
    simp only [Blk.lab, List.length_append, List.length_drop, hr] at hi
    simp only [Blk.lab, Blk.val, ml4]
    by_cases h4 : i < 4
    · simp only [h4, ↓reduceIte]; rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD,
        isMul_val env hb (hk i h4), hx i (by omega), hx (4 + i) (by omega)]
    · simp only [h4, ↓reduceIte]; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hr, List.getElem?_drop,
        ← List.getD_eq_getElem?_getD, hx _ (by omega)]
      congr 2; omega
  | lin o is =>
    simp only [Blk.labOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨hr, hj⟩ := h
    intro j hj'
    simp only [Blk.lab] at hj'
    simp only [Blk.lab, Blk.val, outX]
    exact linOk_val env hb hx (hj j (by omega))

/-- After a labelled program, each element is its label's node's value. -/
theorem seqX_lab (env : Nat → Fin m) {ns : List Nd} (hb : Back ns) :
    ∀ {lab : List Nat} {l : List Blk} {rs : List (List Nat)} {x : Nat → Fin m},
      LabX (nodeV env ns) lab x → LabOk ns lab l rs = true → LabX (nodeV env ns) (labs lab l rs) (seqX x l)
  | _, [], _, _, hx, _ => hx
  | lab, b :: l, r :: rs, x, hx, h => by
    simp only [LabOk, Bool.and_eq_true] at h
    exact seqX_lab env hb (lab := b.lab lab r) (l := l) (rs := rs) (x := b.val x) (blk_lab env hb hx h.1) h.2
  | _, _ :: _, [], _, _, h => by simp [LabOk] at h

end

end VG.Proof.Fe48.X86_64
