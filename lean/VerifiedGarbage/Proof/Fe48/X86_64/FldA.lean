module

public import VerifiedGarbage.Proof.Fe48.X86_64.Pts

-- separate module: the framework of any field's narrow products, independent of P-384's code

/-!
# Field elements in vectors with bounds above and below

`Fld.lean`'s and `Pts.lean`'s elements carry one bound, in units of `un n`, which their products' factors may be up to
`41` times. Products whose factors must be smaller (`P384Avx2N.lean`'s, within `±7 U`) need tighter bounds: here an
element's limbs are within `[-lo U, hi U]` for a unit `U` of the products' choosing, with `lo` and `hi` apart. The
linear blocks are checked as `linChk` checks them, with the bounds of a combination above and below kept apart
(`evHA`, `evLA`); programs of blocks run as `Run`'s do (`RunA`, `run_okA`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma

/-- A field element: the place of its first limb, its lane, and the bounds on its limbs above and below, in units. -/
structure EntN where
  b : Nat
  k : Nat
  hi : Nat
  lo : Nat

def EntN.zero : EntN := ⟨0, 0, 0, 0⟩

/-- Its place and lane. -/
def EntN.ent (a : EntN) : Ent := ⟨a.b, a.k, 0⟩

def entsN (K : List EntN) : List Ent := K.map EntN.ent

theorem entsN_getD (K : List EntN) (i : Nat) : (entsN K).getD i .zero = (K.getD i .zero).ent := by
  rw [entsN, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases K[i]? <;> rfl

theorem entsN_length (K : List EntN) : (entsN K).length = K.length := List.length_map _

section
variable {m : Nat} [NeZero m]

/-- The place and lane of an element hold the limbs of `x`, within its bounds. -/
structure HdA (U al n : Nat) (s : State) (a : EntN) (x : Fin m) : Prop where
  bd : ∀ j < n, -(a.lo * U : Nat) ≤ pl al s (a.b + j) a.k ∧ pl al s (a.b + j) a.k ≤ (a.hi * U : Nat)
  val : ofI m (numL (fun j => pl al s (a.b + j) a.k) n) = x

/-- The elements `K` are the field elements `x 0`, `x 1`, …. -/
def HoldsA (U al n : Nat) (s : State) (K : List EntN) (x : Nat → Fin m) : Prop :=
  ∀ i < K.length, HdA U al n s (K.getD i .zero) (x i)

end

/-! ## Linear combinations -/

/-- The bounds of a linear combination, above and below. -/
def evHA (K : List EntN) : List Tm → Nat
  | [] => 0
  | t :: l => evHA K l + t.c * (bif t.s then (K.getD t.i .zero).lo else (K.getD t.i .zero).hi)
def evLA (K : List EntN) : List Tm → Nat
  | [] => 0
  | t :: l => evLA K l + t.c * (bif t.s then (K.getD t.i .zero).hi else (K.getD t.i .zero).lo)

theorem evIA_bound {K : List EntN} {g : Nat → Int} (D : Nat) : ∀ {l : List Tm},
    (∀ t ∈ l, -((K.getD t.i .zero).lo * D : Nat) ≤ g t.i ∧ g t.i ≤ ((K.getD t.i .zero).hi * D : Nat)) →
    -(evLA K l * D : Nat) ≤ evI g l ∧ evI g l ≤ (evHA K l * D : Nat)
  | [], _ => by simp only [evI, evLA, evHA, Nat.zero_mul]; omega
  | t :: l, h => by
    obtain ⟨h1, h2⟩ := evIA_bound (K := K) (g := g) D fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨h3, h4⟩ := h t List.mem_cons_self
    simp only [evI, evLA, evHA]
    generalize (K.getD t.i .zero).hi = u at *
    generalize (K.getD t.i .zero).lo = v at *
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    generalize evLA K l * D = w at *
    generalize evHA K l * D = w' at *
    have p1 := Int.mul_le_mul_of_nonneg_left h4 (Int.natCast_nonneg t.c)
    have p2 := Int.mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg t.c)
    rw [Int.mul_neg] at p2
    rw [Int.natCast_add, Int.natCast_add]
    cases t.s <;> simp only [Bool.cond_true, Bool.cond_false, Int.natCast_mul] at * <;> omega

/-- The check of a linear block: as `linChk`'s, with each element's bounds within `X` units above and below. -/
noncomputable def linChkA (P : Par) (n X : Nat) (K : List EntN) (outs : List Out) (is : List Instr) : Option Unit :=
  VSym.runK P is fun t st =>
    bif List.rec (motive := fun _ => Bool) true (fun o _ ih =>
      bif Nat.blt o.k 4 then (bif Nat.ble (evHA K o.l) X then (bif Nat.ble (evLA K o.l) X then
        (bif inK (entsN K) o.l then (bif allLt (limbOk P (entsN K) t st o) n then ih else false) else false) else false) else false) else false) outs
    then some () else none

/-- The elements after a block. -/
def outKA (K : List EntN) (outs : List Out) : List EntN := outs.map fun o => ⟨o.b, o.k, evHA K o.l, evLA K o.l⟩

/-- What a linear block does to the field elements known. -/
theorem lin_okA {m : Nat} [NeZero m] {P : Par} {U n X : Nat} (hX : X * U < 2 ^ 63) {K : List EntN} {x : Nat → Fin m} {outs : List Out}
    {is : List Instr} {s₀ : State} (hal : P.al < 32) (hc : Ctx P s₀) (hH : HoldsA U P.al n s₀ K x) (e : linChkA P n X K outs is = some ()) :
    WP isa (.block is) s₀ fun s => (∃ σ, SRel P σ s₀ s) ∧ HoldsA U P.al n s (outKA K outs) (outX x outs) := by
  obtain ⟨σ, t, h1, h2, h3⟩ := VSym.runK_ok e
  refine WP.mono (srun_ok hc is (SRel.init P s₀) h1) fun s hs => ⟨⟨σ, hs⟩, ?_⟩
  have h4 : ∀ o ∈ outs, o.k < 4 ∧ evHA K o.l ≤ X ∧ evLA K o.l ≤ X ∧ inK (entsN K) o.l = true ∧ ∀ j < n, limbOk P (entsN K) t σ.st o j = true := by
    cases h : (List.rec (motive := fun _ => Bool) true (fun o _ ih =>
      bif Nat.blt o.k 4 then (bif Nat.ble (evHA K o.l) X then (bif Nat.ble (evLA K o.l) X then
        (bif inK (entsN K) o.l then (bif allLt (limbOk P (entsN K) t σ.st o) n then ih else false) else false) else false) else false) else false) outs : Bool) with
    | false => rw [h] at h3; cases h3
    | true =>
      clear h3 e
      induction outs with
      | nil => exact fun _ h => absurd h List.not_mem_nil
      | cons o outs ih =>
        obtain ⟨a1, h⟩ := bif_true h
        obtain ⟨a2, h⟩ := bif_true h
        obtain ⟨a2', h⟩ := bif_true h
        obtain ⟨a3, h⟩ := bif_true h
        obtain ⟨a4, h⟩ := bif_true h
        intro o' ho
        rcases List.mem_cons.1 ho with rfl | ho
        · exact ⟨Nat.blt_eq.mp a1, Nat.ble_eq.mp a2, Nat.ble_eq.mp a2', a3, allLt_ok a4⟩
        · exact ih h o' ho
  have h5 : ∀ o ∈ outs, HdA U P.al n s ⟨o.b, o.k, evHA K o.l, evLA K o.l⟩ (evF x o.l) := by
    intro o ho
    obtain ⟨a1, a2, a2', a3, a4⟩ := h4 o ho
    have a3 := inK_ok a3
    rw [entsN_length] at a3
    have hv : ∀ j < n, pl P.al s (o.b + j) o.k = evI (fun i => pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k) o.l ∧
        -(evLA K o.l * U : Nat) ≤ pl P.al s (o.b + j) o.k ∧ pl P.al s (o.b + j) o.k ≤ (evHA K o.l * U : Nat) := by
      intro j hj
      have b := evIA_bound (K := K) (g := fun i => pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k) (l := o.l) U
        fun t ht => (hH t.i (a3 t ht).1).bd j hj
      have c := a4 j hj
      have r : R64 ((leafP P.al (o.b + j)).eval s o.k) (evI (fun i => pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k) o.l) := by
        have ng := negL_ok P.al s₀ (K := entsN K) j (l := o.l) fun t ht => (a3 t ht).2
        simp only [entsN_getD, EntN.ent] at ng
        have fin {f : LF} {u : BitVec 64} (hu : R64 u (ev (valP P.al s₀) f)) (hf : allM (2 ^ 64) (LF.add f (negL (entsN K) j o.l)) = true) :
            R64 u (evI (fun i => pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k) o.l) := by
          have := allM_ok (v := valP P.al s₀) hf
          rw [ev_add] at this
          refine r64_dvd hu (dvd_eq (Int.dvd_sub (show (2 ^ 64 : Int) ∣ _ from this) ng) (by omega))
        unfold limbOk at c
        cases hb : Nat.blt (Nat.add o.b j) 32 with
        | true =>
          have hb' := Nat.blt_eq.mp hb
          rw [place_ok (p := o.b + j) hs hc.small hal a1 (Or.inl hb'), show Nat.blt (o.b + j) 32 = true from hb]
          rw [hb] at c
          have c : (Option.rec false (fun f => allM (2 ^ 64) (LF.add f (negL (entsN K) j o.l))) (t.get (o.b + j) fun v => linT P.al v o.k) : Bool) = true := c
          rw [SymRun.Tree.get_eq 5 h2 (k := o.b + j) hb'] at c
          cases hf : linT P.al (σ.reg (o.b + j)) o.k with
          | none => rw [hf] at c; cases c
          | some f => rw [hf] at c; exact fin (linT_ok hal s₀ _ a1 hf) c
        | false =>
          rw [hb] at c
          cases hw : Nat.ble (Nat.add (Nat.add P.al (Nat.mul 32 (Nat.sub (Nat.add o.b j) 32))) 32) P.win with
          | false => rw [hw] at c; cases c
          | true =>
            rw [place_ok (p := o.b + j) hs hc.small hal a1 (Or.inr (Nat.ble_eq.mp hw)), show Nat.blt (o.b + j) 32 = false from hb]
            rw [hw] at c
            have c : (Option.rec false (fun f => allM (2 ^ 64) (LF.add f (negL (entsN K) j o.l)))
                (linT P.al (look σ.st (Nat.add P.al (Nat.mul 32 (Nat.sub (Nat.add o.b j) 32)))) o.k) : Bool) = true := c
            cases hf : linT P.al (look σ.st (Nat.add P.al (Nat.mul 32 (Nat.sub (Nat.add o.b j) 32)))) o.k with
            | none => rw [hf] at c; cases c
            | some f => rw [hf] at c; exact fin (linT_ok hal s₀ _ a1 hf) c
      have l := Nat.mul_le_mul_right U a2
      have l' := Nat.mul_le_mul_right U a2'
      have q : pl P.al s (o.b + j) o.k = _ := r.int (by omega) (by omega)
      rw [q]; exact ⟨rfl, b⟩
    refine ⟨fun j hj => (hv j hj).2, ?_⟩
    show ofI m (sumL (wds n) (fun j => pl P.al s (o.b + j) o.k) (List.range n)) = _
    rw [sumL_congr fun j hj => (hv j (List.mem_range.1 hj)).1, sumL_evI, evF_ofI]
    exact evF_congr fun t ht => (hH t.i (a3 t ht).1).val
  intro i hi
  simp only [outKA, List.length_map] at hi
  have e1 : (outKA K outs).getD i .zero = ⟨outs[i].b, outs[i].k, evHA K outs[i].l, evLA K outs[i].l⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp only [outKA, List.length_map]; exact hi)]
    simp only [outKA, List.getElem_map, Option.getD_some]
  have e2 : outX x outs i = evF x outs[i].l := by
    unfold outX; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [e1, e2]
  exact h5 _ (List.getElem_mem hi)

/-! ## Products -/

theorem HdA.keep {m : Nat} [NeZero m] {P : Par} {U n : Nat} {zs : List (Nat × Nat)} {s₀ s : State} {a : EntN} {x : Fin m}
    (h : Vs { P with zs } s₀ s) (ha : Slot P.al n zs a.ent) (H : HdA U P.al n s₀ a x) : HdA U P.al n s a x := by
  have e : ∀ j < n, pl P.al s (a.b + j) a.k = pl P.al s₀ (a.b + j) a.k := by
    intro j hj
    have hk := Hd.keep (x := (0 : Fin m)) h ha
    obtain ⟨h1, h2, hz, h3⟩ := ha
    have h1 : 32 ≤ a.b := h1
    have h3 : a.k < 4 := h3
    unfold pl leafP
    rw [show Nat.blt (a.b + j) 32 = false from Bool.eq_false_iff.mpr fun hb => by have := Nat.blt_eq.mp hb; omega]
    show (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (P.al + 32 * (a.b + j - 32) + 8 * a.k)) 64).toInt =
      (s₀.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (P.al + 32 * (a.b + j - 32) + 8 * a.k)) 64).toInt
    rw [h.gpr]
    congr 1
    refine Mem.readW_congr fun i hi => h.mem _ fun w hw => ?_
    have hz := hz w hw
    have h2 : P.al + 32 * (a.b + n - 32) ≤ 2 ^ 20 := h2
    rw [VG.Proof.Mont.ofs, BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by omega)]
    simp only [EntN.ent] at hz
    omega
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [e j hj]; exact H.bd j hj
  · rw [← H.val]; exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))

/-- The first `c` elements are a product's factors, four from place 0 and then four from place `yb`, each within `Y` units, and the others
are in slots, none in the parts `zs`. -/
structure ArgsA (al n yb Y : Nat) (zs : List (Nat × Nat)) (c : Nat) (K : List EntN) : Prop where
  len : c ≤ K.length
  reg : ∀ i < c, (K.getD i .zero).b = (if i < 4 then 0 else yb) ∧ (K.getD i .zero).k = i % 4 ∧ (K.getD i .zero).hi ≤ Y ∧ (K.getD i .zero).lo ≤ Y
  slot : ∀ a ∈ K.drop c, Slot al n zs a.ent

instance (al n yb Y : Nat) (zs : List (Nat × Nat)) (c : Nat) (K : List EntN) : Decidable (ArgsA al n yb Y zs c K) :=
  decidable_of_iff (c ≤ K.length ∧ (∀ i < c, (K.getD i .zero).b = (if i < 4 then 0 else yb) ∧ (K.getD i .zero).k = i % 4 ∧
    (K.getD i .zero).hi ≤ Y ∧ (K.getD i .zero).lo ≤ Y) ∧ ∀ a ∈ K.drop c, Slot al n zs a.ent) ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

/-- Four elements in the registers from 0, in `[0, U]`. -/
def one4A : List EntN := [⟨0, 0, 1, 0⟩, ⟨0, 1, 1, 0⟩, ⟨0, 2, 1, 0⟩, ⟨0, 3, 1, 0⟩]

theorem holds_prodA {m : Nat} [NeZero m] {P : Par} {U n yb Y c : Nat} {zs : List (Nat × Nat)} {s₀ s : State} {K : List EntN} {x : Nat → Fin m}
    {y : Nat → Fin m} (hv : Vs { P with zs } s₀ s) (hA : ArgsA P.al n yb Y zs c K) (hH : HoldsA U P.al n s₀ K x)
    (h4 : ∀ k < 4, HdA U P.al n s ⟨0, k, 1, 0⟩ (y k)) :
    HoldsA U P.al n s (one4A ++ K.drop c) fun i => if i < 4 then y i else x (i - 4 + c) := by
  intro i hi
  by_cases h : i < 4
  · simp only [h, ite_true]
    have := h4 i h
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals exact this
  · simp only [h, ite_false]
    have hi' : i - 4 + c < K.length := by
      simp only [List.length_append, List.length_drop, one4A, List.length_cons, List.length_nil] at hi; have := hA.len; omega
    have e : (one4A ++ K.drop c).getD i .zero = K.getD (i - 4 + c) .zero := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by show 4 ≤ i; omega), List.getElem?_drop, List.getD_eq_getElem?_getD, Nat.add_comm c]
      rfl
    rw [e]
    refine HdA.keep hv (hA.slot _ ?_) (hH _ hi')
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, List.mem_drop_iff_getElem]
    exact ⟨i - 4, by omega, by congr 1; omega⟩

/-- The squares and the products of four elements, whose second factors are at place `yb`, for factors within `Y` units and results in
`[0, U]`, with code `sq` and `ml` whose own slots are in the parts `zs` of the working space. -/
structure ProdsA (P : Par) (m n yb U Y : Nat) [NeZero m] (zs : List (Nat × Nat)) (sq ml : List Instr) : Prop where
  cst : 4 ≤ P.cst.length
  sqr_ok {s₀ : State} (hc : Ctx P s₀) {K : List EntN} {x : Nat → Fin m} (hA : ArgsA P.al n yb Y zs 4 K) (hH : HoldsA U P.al n s₀ K x) :
    WP isa (.block sq) s₀ fun s => Vs P s₀ s ∧ HoldsA U P.al n s (one4A ++ K.drop 4) fun i => if i < 4 then x i * x i else x (i - 4 + 4)
  mul_ok {s₀ : State} (hc : Ctx P s₀) {K : List EntN} {x : Nat → Fin m} (hA : ArgsA P.al n yb Y zs 8 K) (hH : HoldsA U P.al n s₀ K x) :
    WP isa (.block ml) s₀ fun s => Vs P s₀ s ∧ HoldsA U P.al n s (one4A ++ K.drop 8) fun i => if i < 4 then x i * x (4 + i) else x (i - 4 + 8)

/-! ## Programs of blocks -/

/-- The elements known after a block. -/
def Blk.entsN (K : List EntN) : Blk → List EntN
  | .sqr => one4A ++ K.drop 4
  | .mul => one4A ++ K.drop 8
  | .lin o _ => outKA K o

def seqKA (K : List EntN) : List Blk → List EntN
  | [] => K
  | b :: l => seqKA (b.entsN K) l

/-- The checks of the blocks. -/
def Blk.OkA (P : Par) (n yb Y X : Nat) (zs : List (Nat × Nat)) (K : List EntN) : Blk → Prop
  | .sqr => ArgsA P.al n yb Y zs 4 K
  | .mul => ArgsA P.al n yb Y zs 8 K
  | .lin o is => linChkA P n X K o is = some ()

noncomputable instance (P : Par) (n yb Y X : Nat) (zs : List (Nat × Nat)) (K : List EntN) : (b : Blk) → Decidable (b.OkA P n yb Y X zs K)
  | .sqr => inferInstanceAs (Decidable (ArgsA P.al n yb Y zs 4 K))
  | .mul => inferInstanceAs (Decidable (ArgsA P.al n yb Y zs 8 K))
  | .lin o is => inferInstanceAs (Decidable (linChkA P n X K o is = some ()))

def SeqOkA (P : Par) (n yb Y X : Nat) (zs : List (Nat × Nat)) (K : List EntN) : List Blk → Prop
  | [] => True
  | b :: l => b.OkA P n yb Y X zs K ∧ SeqOkA P n yb Y X zs (b.entsN K) l

noncomputable instance SeqOkA.dec (P : Par) (n yb Y X : Nat) (zs : List (Nat × Nat)) : (K : List EntN) → (l : List Blk) → Decidable (SeqOkA P n yb Y X zs K l)
  | _, [] => inferInstanceAs (Decidable True)
  | K, b :: l => @instDecidableAnd _ _ _ (SeqOkA.dec P n yb Y X zs (b.entsN K) l)

/-- The same places, with larger bounds. -/
def LeKA (K K' : List EntN) : Prop := K'.length ≤ K.length ∧ ∀ i < K'.length, (K.getD i .zero).b = (K'.getD i .zero).b ∧
  (K.getD i .zero).k = (K'.getD i .zero).k ∧ (K.getD i .zero).hi ≤ (K'.getD i .zero).hi ∧ (K.getD i .zero).lo ≤ (K'.getD i .zero).lo

instance (K K' : List EntN) : Decidable (LeKA K K') := inferInstanceAs (Decidable (_ ∧ _))

/-- From the elements `K` the blocks can run, and give the elements `K'`. -/
structure RunA (P : Par) (n yb Y X : Nat) (zs : List (Nat × Nat)) (K : List EntN) (l : List Blk) (K' : List EntN) : Prop where
  ok : SeqOkA P n yb Y X zs K l
  le : LeKA (seqKA K l) K'

noncomputable instance (P : Par) (n yb Y X : Nat) (zs : List (Nat × Nat)) (K : List EntN) (l : List Blk) (K' : List EntN) :
    Decidable (RunA P n yb Y X zs K l K') :=
  decidable_of_iff (SeqOkA P n yb Y X zs K l ∧ LeKA (seqKA K l) K') ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

section
variable {m : Nat} [NeZero m] {U : Nat}

/-- Larger bounds, and equal elements. -/
theorem holds_leA {al n : Nat} {s : State} {K K' : List EntN} {x y : Nat → Fin m} (h : HoldsA U al n s K x) (hK : LeKA K K')
    (hx : ∀ i < K'.length, x i = y i) : HoldsA U al n s K' y := by
  intro i hi
  have h' := h i (Nat.lt_of_lt_of_le hi hK.1)
  obtain ⟨e1, e2, e3, e4⟩ := hK.2 i hi
  rw [hx i hi] at h'
  generalize K.getD i .zero = a at *
  generalize K'.getD i .zero = b at *
  obtain ⟨b1, k1, h1, l1⟩ := a
  obtain ⟨b2, k2, h2, l2⟩ := b
  obtain rfl : b1 = b2 := e1
  obtain rfl : k1 = k2 := e2
  have e3 : h1 ≤ h2 := e3
  have e4 : l1 ≤ l2 := e4
  refine ⟨fun j hj => ?_, h'.val⟩
  obtain ⟨a1, a2⟩ := h'.bd j hj
  have := Nat.mul_le_mul_right U e3
  have := Nat.mul_le_mul_right U e4
  dsimp only at a1 a2 ⊢
  exact ⟨by omega, by omega⟩

variable {P : Par} {n yb Y X : Nat} {zs : List (Nat × Nat)} {sq ml : List Instr}

theorem blk_okA (h : ProdsA P m n yb U Y zs sq ml) (hX : X * U < 2 ^ 63) (hal : P.al < 32) {s₀ : State} (hc : Ctx P s₀) {K : List EntN}
    {x : Nat → Fin m} (hH : HoldsA U P.al n s₀ K x) {b : Blk} (hb : b.OkA P n yb Y X zs K) :
    WP isa (.block (b.code sq ml)) s₀ fun s => Vs P s₀ s ∧ Ctx P s ∧ HoldsA U P.al n s (b.entsN K) (b.val x) :=
  match b, hb with
  | .sqr, hb => WP.mono (h.sqr_ok hc hb hH) fun _ ⟨v, H⟩ => ⟨v, hc.vs h.cst v, H⟩
  | .mul, hb => WP.mono (h.mul_ok hc hb hH) fun _ ⟨v, H⟩ => ⟨v, hc.vs h.cst v, H⟩
  | .lin _ _, hb => WP.mono (lin_okA hX hal hc hH hb) fun _ ⟨⟨_, r⟩, H⟩ => ⟨r.vs hc.small, hc.vs h.cst (r.vs hc.small), H⟩

theorem seq_okA (h : ProdsA P m n yb U Y zs sq ml) (hX : X * U < 2 ^ 63) (hal : P.al < 32) : ∀ (l : List Blk) {s₀ : State}, Ctx P s₀ →
    ∀ {K : List EntN} {x : Nat → Fin m}, HoldsA U P.al n s₀ K x → SeqOkA P n yb Y X zs K l →
    WP isa (seqC sq ml l) s₀ fun s => Vs P s₀ s ∧ Ctx P s ∧ HoldsA U P.al n s (seqKA K l) (seqX x l)
  | [], _, hc, _, _, hH, _ => WP.block_nil ⟨Vs.refl _ _, hc, hH⟩
  | [_], _, hc, _, _, hH, hl => blk_okA h hX hal hc hH hl.1
  | _ :: b :: l, _, hc, _, _, hH, hl => WP.seq (WP.mono (blk_okA h hX hal hc hH hl.1) fun _ ⟨v, c, H⟩ =>
      WP.mono (seq_okA h hX hal (b :: l) c H hl.2) fun _ ⟨v', c', H'⟩ => ⟨v.trans v', c', H'⟩)

/-- What blocks do to the field elements. -/
theorem run_okA (h : ProdsA P m n yb U Y zs sq ml) (hX : X * U < 2 ^ 63) (hal : P.al < 32) {l : List Blk} {K K' : List EntN}
    (r : RunA P n yb Y X zs K l K') {s₀ : State} (hc : Ctx P s₀) {x y : Nat → Fin m} (hH : HoldsA U P.al n s₀ K x)
    (hy : ∀ i < K'.length, seqX x l i = y i) :
    WP isa (seqC sq ml l) s₀ fun s => Vs P s₀ s ∧ Ctx P s ∧ HoldsA U P.al n s K' y :=
  WP.mono (seq_okA h hX hal l hc hH r.ok) fun _ ⟨v, c, H⟩ => ⟨v, c, holds_leA H r.le hy⟩

/-- Two lists of elements. -/
theorem HoldsA.app {al n : Nat} {s : State} {K K' : List EntN} {x : Nat → Fin m} (h : HoldsA U al n s (K ++ K') x) :
    HoldsA U al n s K x ∧ HoldsA U al n s K' fun i => x (K.length + i) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h' := h i (by rw [List.length_append]; omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD] at h'
  · have h' := h (K.length + i) (by rw [List.length_append]; omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), ← List.getD_eq_getElem?_getD, Nat.add_sub_cancel_left] at h'

theorem HoldsA.mk {al n : Nat} {s : State} {K K' : List EntN} {x y : Nat → Fin m} (h : HoldsA U al n s K x) (h' : HoldsA U al n s K' y) :
    HoldsA U al n s (K ++ K') fun i => if i < K.length then x i else y (i - K.length) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases e : i < K.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left e, ← List.getD_eq_getElem?_getD]
    simp only [e, ite_true]; exact h i e
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD]
    simp only [e, ite_false]; exact h' _ (by omega)

theorem HoldsA.congr {al n : Nat} {s : State} {K : List EntN} {x y : Nat → Fin m} (h : HoldsA U al n s K x) (e : ∀ i < K.length, x i = y i) :
    HoldsA U al n s K y := fun i hi => e i hi ▸ h i hi

end

end VG.Proof.Fe48.X86_64

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma

theorem hdA_reg {m : Nat} [NeZero m] {U al n o k hi lo : Nat} {s : State} {x : Fin m} (ho : o + n ≤ 32) :
    HdA U al n s ⟨o, k, hi, lo⟩ x ↔ (∀ j < n, -(lo * U : Nat) ≤ (envOf s).v (o + j) k ∧ (envOf s).v (o + j) k ≤ (hi * U : Nat)) ∧
      ofI m (nR n s o k) = x := by
  have e : ∀ j < n, pl al s (o + j) k = (envOf s).v (o + j) k := fun j hj => pl_reg al s (by omega) k
  have e' : numL (fun j => pl al s (o + j) k) n = nR n s o k := sumL_congr fun j hj => e j (List.mem_range.1 hj)
  constructor
  · intro h
    refine ⟨fun j hj => ?_, e' ▸ h.val⟩
    rw [← e j hj]; exact h.bd j hj
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · show _ ≤ pl al s (o + j) k ∧ pl al s (o + j) k ≤ _
      rw [e j hj]; exact h.1 j hj
    · show ofI m (numL (fun j => pl al s (o + j) k) n) = x
      rw [e']; exact h.2

end VG.Proof.Fe48.X86_64
