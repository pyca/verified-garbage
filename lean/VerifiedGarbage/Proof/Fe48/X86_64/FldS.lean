module

public import VerifiedGarbage.Proof.Fe48.X86_64.Pts
public import VerifiedGarbage.Proof.Fe48.X86_64.SymK

-- separate module: the framework of any field's products from limbs that are not negative, independent of P-384's code

/-!
# Field elements in vectors with signed bounds above and below

`FldA.lean`'s elements have limbs within `[-lo U, hi U]` for bounds `lo` and `hi` that are not negative. Products
whose factors' limbs must not be negative (`P384N.lean`'s, with no carries first) need a bound below that is above
zero: here `lo` and `hi` are integers, so that a combination that adds a bias (an element whose limbs are all large,
and which is zero modulo the field's prime) to a difference has a bound below that the checks can see is not
negative. The linear blocks are checked as `linChkA` checks them (`linChkS`); programs of blocks run as `RunA`'s do
(`RunS`, `run_okS`), with the squares' factors within `Ys` units and the products' within `Y` units above, and both
within `Yl` units below.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma

/-- A field element: the place of its first limb, its lane, and the bounds on its limbs above and below, in units. -/
structure EntS where
  b : Nat
  k : Nat
  hi : Int
  lo : Int

def EntS.zero : EntS := ⟨0, 0, 0, 0⟩

/-- Its place and lane. -/
def EntS.ent (a : EntS) : Ent := ⟨a.b, a.k, 0⟩

def entsS (K : List EntS) : List Ent := K.map EntS.ent

theorem entsS_getD (K : List EntS) (i : Nat) : (entsS K).getD i .zero = (K.getD i .zero).ent := by
  rw [entsS, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases K[i]? <;> rfl

theorem entsS_length (K : List EntS) : (entsS K).length = K.length := List.length_map _

section
variable {m : Nat} [NeZero m]

/-- The place and lane of an element hold the limbs of `x`, within its bounds. -/
structure HdS (U al n : Nat) (s : State) (a : EntS) (x : Fin m) : Prop where
  bd : ∀ j < n, -(a.lo * U) ≤ pl al s (a.b + j) a.k ∧ pl al s (a.b + j) a.k ≤ a.hi * U
  val : ofI m (numL (fun j => pl al s (a.b + j) a.k) n) = x

/-- The elements `K` are the field elements `x 0`, `x 1`, …. -/
def HoldsS (U al n : Nat) (s : State) (K : List EntS) (x : Nat → Fin m) : Prop :=
  ∀ i < K.length, HdS U al n s (K.getD i .zero) (x i)

end

/-! ## Linear combinations -/

/-- The bounds of a linear combination, above and below. -/
def evHS (K : List EntS) : List Tm → Int
  | [] => 0
  | t :: l => evHS K l + t.c * (bif t.s then (K.getD t.i .zero).lo else (K.getD t.i .zero).hi)
def evLS (K : List EntS) : List Tm → Int
  | [] => 0
  | t :: l => evLS K l + t.c * (bif t.s then (K.getD t.i .zero).hi else (K.getD t.i .zero).lo)

theorem evIS_bound {K : List EntS} {g : Nat → Int} (D : Nat) : ∀ {l : List Tm},
    (∀ t ∈ l, -((K.getD t.i .zero).lo * D) ≤ g t.i ∧ g t.i ≤ (K.getD t.i .zero).hi * D) →
    -(evLS K l * D) ≤ evI g l ∧ evI g l ≤ evHS K l * D
  | [], _ => by simp only [evI, evLS, evHS, Int.zero_mul]; omega
  | t :: l, h => by
    obtain ⟨h1, h2⟩ := evIS_bound (K := K) (g := g) D fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨h3, h4⟩ := h t List.mem_cons_self
    simp only [evI, evLS, evHS]
    generalize (K.getD t.i .zero).hi = u at *
    generalize (K.getD t.i .zero).lo = v at *
    rw [Int.add_mul, Int.add_mul]
    generalize evLS K l * D = w at *
    generalize evHS K l * D = w' at *
    have p1 := Int.mul_le_mul_of_nonneg_left h4 (Int.natCast_nonneg t.c)
    have p2 := Int.mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg t.c)
    rw [Int.mul_neg] at p2
    cases t.s <;> simp only [Bool.cond_true, Bool.cond_false, Int.mul_assoc] at * <;> omega

/-- The check of a linear block: as `linChk`'s, with each element's bounds at most `X` units above and below. -/
noncomputable def chkS (P : Par) (n X : Nat) (K : List EntS) (outs : List Out) (t : SymRun.Tree T) (st : List (Nat × T)) : Option Unit :=
  bif List.rec (motive := fun _ => Bool) true (fun o _ ih =>
    bif Nat.blt o.k 4 then (bif decide (evHS K o.l ≤ X) then (bif decide (evLS K o.l ≤ X) then
      (bif inK (entsS K) o.l then (bif allLt (limbOk P (entsS K) t st o) n then ih else false) else false) else false) else false) else false) outs
  then some () else none

noncomputable def linChkS (P : Par) (n X : Nat) (K : List EntS) (outs : List Out) (is : List Instr) : Option Unit :=
  VSym.runK P is (chkS P n X K outs)

/-- `linChkS` with the masked additions, under the masks `km`. -/
noncomputable def linChkSK (P : Par) (km : List (KReg × Nat)) (n X : Nat) (K : List EntS) (outs : List Out) (is : List Instr) : Option Unit :=
  VSym.runKK P km is (chkS P n X K outs)

/-- The elements after a block. -/
def outKS (K : List EntS) (outs : List Out) : List EntS := outs.map fun o => ⟨o.b, o.k, evHS K o.l, evLS K o.l⟩

/-- What a linear block does to the field elements known. -/
theorem lin_okS_of {m : Nat} [NeZero m] {P : Par} {U n X : Nat} (hX : X * U < 2 ^ 63) {K : List EntS} {x : Nat → Fin m} {outs : List Out}
    {is : List Instr} {s₀ : State} (hal : P.al < 32) (hc : Ctx P s₀) (hH : HoldsS U P.al n s₀ K x) {σ : VSym} {t : SymRun.Tree T}
    (hw : WP isa (.block is) s₀ (SRel P σ s₀)) (h2 : SymRun.Tree.Holds 5 t σ.reg) (h3 : chkS P n X K outs t σ.st = some ()) :
    WP isa (.block is) s₀ fun s => (∃ σ, SRel P σ s₀ s) ∧ HoldsS U P.al n s (outKS K outs) (outX x outs) := by
  unfold chkS at h3
  refine WP.mono hw fun s hs => ⟨⟨σ, hs⟩, ?_⟩
  have h4 : ∀ o ∈ outs, o.k < 4 ∧ evHS K o.l ≤ X ∧ evLS K o.l ≤ X ∧ inK (entsS K) o.l = true ∧ ∀ j < n, limbOk P (entsS K) t σ.st o j = true := by
    cases h : (List.rec (motive := fun _ => Bool) true (fun o _ ih =>
      bif Nat.blt o.k 4 then (bif decide (evHS K o.l ≤ X) then (bif decide (evLS K o.l ≤ X) then
        (bif inK (entsS K) o.l then (bif allLt (limbOk P (entsS K) t σ.st o) n then ih else false) else false) else false) else false) else false) outs : Bool) with
    | false => rw [h] at h3; cases h3
    | true =>
      clear h3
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
        · exact ⟨Nat.blt_eq.mp a1, of_decide_eq_true a2, of_decide_eq_true a2', a3, allLt_ok a4⟩
        · exact ih h o' ho
  have h5 : ∀ o ∈ outs, HdS U P.al n s ⟨o.b, o.k, evHS K o.l, evLS K o.l⟩ (evF x o.l) := by
    intro o ho
    obtain ⟨a1, a2, a2', a3, a4⟩ := h4 o ho
    have a3 := inK_ok a3
    rw [entsS_length] at a3
    have hv : ∀ j < n, pl P.al s (o.b + j) o.k = evI (fun i => pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k) o.l ∧
        -(evLS K o.l * U) ≤ pl P.al s (o.b + j) o.k ∧ pl P.al s (o.b + j) o.k ≤ evHS K o.l * U := by
      intro j hj
      have b := evIS_bound (K := K) (g := fun i => pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k) (l := o.l) U
        fun t ht => (hH t.i (a3 t ht).1).bd j hj
      have c := a4 j hj
      have r : R64 ((leafP P.al (o.b + j)).eval s o.k) (evI (fun i => pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k) o.l) := by
        have ng := negL_ok P.al s₀ (K := entsS K) j (l := o.l) fun t ht => (a3 t ht).2
        simp only [entsS_getD, EntS.ent] at ng
        have fin {f : LF} {u : BitVec 64} (hu : R64 u (ev (valP P.al s₀) f)) (hf : allM (2 ^ 64) (LF.add f (negL (entsS K) j o.l)) = true) :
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
          have c : (Option.rec false (fun f => allM (2 ^ 64) (LF.add f (negL (entsS K) j o.l))) (t.get (o.b + j) fun v => linT P.al v o.k) : Bool) = true := c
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
            have c : (Option.rec false (fun f => allM (2 ^ 64) (LF.add f (negL (entsS K) j o.l)))
                (linT P.al (look σ.st (Nat.add P.al (Nat.mul 32 (Nat.sub (Nat.add o.b j) 32)))) o.k) : Bool) = true := c
            cases hf : linT P.al (look σ.st (Nat.add P.al (Nat.mul 32 (Nat.sub (Nat.add o.b j) 32)))) o.k with
            | none => rw [hf] at c; cases c
            | some f => rw [hf] at c; exact fin (linT_ok hal s₀ _ a1 hf) c
      have l := Int.mul_le_mul_of_nonneg_right a2 (Int.natCast_nonneg U)
      have l' := Int.mul_le_mul_of_nonneg_right a2' (Int.natCast_nonneg U)
      have hX' : ((X * U : Nat) : Int) < 2 ^ 63 := by exact_mod_cast hX
      rw [Int.natCast_mul] at hX'
      have q : pl P.al s (o.b + j) o.k = _ := r.int (by omega) (by omega)
      rw [q]; exact ⟨rfl, b⟩
    refine ⟨fun j hj => (hv j hj).2, ?_⟩
    show ofI m (sumL (wds n) (fun j => pl P.al s (o.b + j) o.k) (List.range n)) = _
    rw [sumL_congr fun j hj => (hv j (List.mem_range.1 hj)).1, sumL_evI, evF_ofI]
    exact evF_congr fun t ht => (hH t.i (a3 t ht).1).val
  intro i hi
  simp only [outKS, List.length_map] at hi
  have e1 : (outKS K outs).getD i .zero = ⟨outs[i].b, outs[i].k, evHS K outs[i].l, evLS K outs[i].l⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp only [outKS, List.length_map]; exact hi)]
    simp only [outKS, List.getElem_map, Option.getD_some]
  have e2 : outX x outs i = evF x outs[i].l := by
    unfold outX; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [e1, e2]
  exact h5 _ (List.getElem_mem hi)

theorem lin_okS {m : Nat} [NeZero m] {P : Par} {U n X : Nat} (hX : X * U < 2 ^ 63) {K : List EntS} {x : Nat → Fin m} {outs : List Out}
    {is : List Instr} {s₀ : State} (hal : P.al < 32) (hc : Ctx P s₀) (hH : HoldsS U P.al n s₀ K x) (e : linChkS P n X K outs is = some ()) :
    WP isa (.block is) s₀ fun s => (∃ σ, SRel P σ s₀ s) ∧ HoldsS U P.al n s (outKS K outs) (outX x outs) := by
  obtain ⟨σ, t, h1, h2, h3⟩ := VSym.runK_ok e
  exact lin_okS_of hX hal hc hH (srun_ok hc is (SRel.init P s₀) h1) h2 h3

/-- What a linear block with masked additions does, under the masks `km`. -/
theorem lin_okSK {m : Nat} [NeZero m] {P : Par} {km : List (KReg × Nat)} {U n X : Nat} (hX : X * U < 2 ^ 63) {K : List EntS}
    {x : Nat → Fin m} {outs : List Out} {is : List Instr} {s₀ : State} (hal : P.al < 32) (hc : Ctx P s₀) (hk : KOk km s₀)
    (hH : HoldsS U P.al n s₀ K x) (e : linChkSK P km n X K outs is = some ()) :
    WP isa (.block is) s₀ fun s => (∃ σ, SRel P σ s₀ s) ∧ HoldsS U P.al n s (outKS K outs) (outX x outs) := by
  obtain ⟨σ, t, h1, h2, h3⟩ := VSym.runKK_ok e
  exact lin_okS_of hX hal hc hH (srun_okK hc hk is (SRel.init P s₀) h1) h2 h3

/-! ## Products -/

theorem HdS.keep {m : Nat} [NeZero m] {P : Par} {U n : Nat} {zs : List (Nat × Nat)} {s₀ s : State} {a : EntS} {x : Fin m}
    (h : Vs { P with zs } s₀ s) (ha : Slot P.al n zs a.ent) (H : HdS U P.al n s₀ a x) : HdS U P.al n s a x := by
  have e : ∀ j < n, pl P.al s (a.b + j) a.k = pl P.al s₀ (a.b + j) a.k := by
    intro j hj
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
    simp only [EntS.ent] at hz
    omega
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [e j hj]; exact H.bd j hj
  · rw [← H.val]; exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))

/-- The first `c` elements are a product's factors, four from place 0 and then four from place `yb`, each within `Y` units above
and `Yl` below, and the others are in slots, none in the parts `zs`. -/
structure ArgsS (al n yb : Nat) (Y Yl : Int) (zs : List (Nat × Nat)) (c : Nat) (K : List EntS) : Prop where
  len : c ≤ K.length
  reg : ∀ i < c, (K.getD i .zero).b = (if i < 4 then 0 else yb) ∧ (K.getD i .zero).k = i % 4 ∧ (K.getD i .zero).hi ≤ Y ∧ (K.getD i .zero).lo ≤ Yl
  slot : ∀ a ∈ K.drop c, Slot al n zs a.ent

instance (al n yb : Nat) (Y Yl : Int) (zs : List (Nat × Nat)) (c : Nat) (K : List EntS) : Decidable (ArgsS al n yb Y Yl zs c K) :=
  decidable_of_iff (c ≤ K.length ∧ (∀ i < c, (K.getD i .zero).b = (if i < 4 then 0 else yb) ∧ (K.getD i .zero).k = i % 4 ∧
    (K.getD i .zero).hi ≤ Y ∧ (K.getD i .zero).lo ≤ Yl) ∧ ∀ a ∈ K.drop c, Slot al n zs a.ent) ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

/-- Four elements in the registers from 0, in `[0, U]`. -/
def one4S : List EntS := [⟨0, 0, 1, 0⟩, ⟨0, 1, 1, 0⟩, ⟨0, 2, 1, 0⟩, ⟨0, 3, 1, 0⟩]

theorem holds_prodS {m : Nat} [NeZero m] {P : Par} {U n yb : Nat} {Y Yl : Int} {c : Nat} {zs : List (Nat × Nat)} {s₀ s : State} {K : List EntS}
    {x : Nat → Fin m} {y : Nat → Fin m} (hv : Vs { P with zs } s₀ s) (hA : ArgsS P.al n yb Y Yl zs c K) (hH : HoldsS U P.al n s₀ K x)
    (h4 : ∀ k < 4, HdS U P.al n s ⟨0, k, 1, 0⟩ (y k)) :
    HoldsS U P.al n s (one4S ++ K.drop c) fun i => if i < 4 then y i else x (i - 4 + c) := by
  intro i hi
  by_cases h : i < 4
  · simp only [h, ite_true]
    have := h4 i h
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals exact this
  · simp only [h, ite_false]
    have hi' : i - 4 + c < K.length := by
      simp only [List.length_append, List.length_drop, one4S, List.length_cons, List.length_nil] at hi; have := hA.len; omega
    have e : (one4S ++ K.drop c).getD i .zero = K.getD (i - 4 + c) .zero := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by show 4 ≤ i; omega), List.getElem?_drop, List.getD_eq_getElem?_getD, Nat.add_comm c]
      rfl
    rw [e]
    refine HdS.keep hv (hA.slot _ ?_) (hH _ hi')
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, List.mem_drop_iff_getElem]
    exact ⟨i - 4, by omega, by congr 1; omega⟩

/-- The squares and the products of four elements, whose second factors are at place `yb`, for factors within `Ys` units above (a
square's) or `Y` (a product's), and `Yl` below, and results in `[0, U]`, with code `sq` and `ml` whose own slots are in the parts `zs`
of the working space. -/
structure ProdsS (P : Par) (m n yb U : Nat) (Ys Y Yl : Int) [NeZero m] (zs : List (Nat × Nat)) (sq ml : List Instr) : Prop where
  cst : 4 ≤ P.cst.length
  sqr_ok {s₀ : State} (hc : Ctx P s₀) {K : List EntS} {x : Nat → Fin m} (hA : ArgsS P.al n yb Ys Yl zs 4 K) (hH : HoldsS U P.al n s₀ K x) :
    WP isa (.block sq) s₀ fun s => Vs P s₀ s ∧ HoldsS U P.al n s (one4S ++ K.drop 4) fun i => if i < 4 then x i * x i else x (i - 4 + 4)
  mul_ok {s₀ : State} (hc : Ctx P s₀) {K : List EntS} {x : Nat → Fin m} (hA : ArgsS P.al n yb Y Yl zs 8 K) (hH : HoldsS U P.al n s₀ K x) :
    WP isa (.block ml) s₀ fun s => Vs P s₀ s ∧ HoldsS U P.al n s (one4S ++ K.drop 8) fun i => if i < 4 then x i * x (4 + i) else x (i - 4 + 8)

/-! ## Programs of blocks -/

/-- The elements known after a block. -/
def Blk.entsS (K : List EntS) : Blk → List EntS
  | .sqr => one4S ++ K.drop 4
  | .mul => one4S ++ K.drop 8
  | .lin o _ => outKS K o

def seqKS (K : List EntS) : List Blk → List EntS
  | [] => K
  | b :: l => seqKS (b.entsS K) l

/-- The checks of the blocks. -/
def Blk.OkS (P : Par) (n yb : Nat) (Ys Y Yl : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) : Blk → Prop
  | .sqr => ArgsS P.al n yb Ys Yl zs 4 K
  | .mul => ArgsS P.al n yb Y Yl zs 8 K
  | .lin o is => linChkS P n X K o is = some ()

noncomputable instance (P : Par) (n yb : Nat) (Ys Y Yl : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) :
    (b : Blk) → Decidable (b.OkS P n yb Ys Y Yl X zs K)
  | .sqr => inferInstanceAs (Decidable (ArgsS P.al n yb Ys Yl zs 4 K))
  | .mul => inferInstanceAs (Decidable (ArgsS P.al n yb Y Yl zs 8 K))
  | .lin o is => inferInstanceAs (Decidable (linChkS P n X K o is = some ()))

def SeqOkS (P : Par) (n yb : Nat) (Ys Y Yl : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) : List Blk → Prop
  | [] => True
  | b :: l => b.OkS P n yb Ys Y Yl X zs K ∧ SeqOkS P n yb Ys Y Yl X zs (b.entsS K) l

noncomputable instance SeqOkS.dec (P : Par) (n yb : Nat) (Ys Y Yl : Int) (X : Nat) (zs : List (Nat × Nat)) :
    (K : List EntS) → (l : List Blk) → Decidable (SeqOkS P n yb Ys Y Yl X zs K l)
  | _, [] => inferInstanceAs (Decidable True)
  | K, b :: l => @instDecidableAnd _ _ _ (SeqOkS.dec P n yb Ys Y Yl X zs (b.entsS K) l)

/-- The same places, with larger bounds. -/
def LeKS (K K' : List EntS) : Prop := K'.length ≤ K.length ∧ ∀ i < K'.length, (K.getD i .zero).b = (K'.getD i .zero).b ∧
  (K.getD i .zero).k = (K'.getD i .zero).k ∧ (K.getD i .zero).hi ≤ (K'.getD i .zero).hi ∧ (K.getD i .zero).lo ≤ (K'.getD i .zero).lo

instance (K K' : List EntS) : Decidable (LeKS K K') := inferInstanceAs (Decidable (_ ∧ _))

/-- From the elements `K` the blocks can run, and give the elements `K'`. -/
structure RunS (P : Par) (n yb : Nat) (Ys Y Yl : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) (l : List Blk) (K' : List EntS) :
    Prop where
  ok : SeqOkS P n yb Ys Y Yl X zs K l
  le : LeKS (seqKS K l) K'

noncomputable instance (P : Par) (n yb : Nat) (Ys Y Yl : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) (l : List Blk)
    (K' : List EntS) : Decidable (RunS P n yb Ys Y Yl X zs K l K') :=
  decidable_of_iff (SeqOkS P n yb Ys Y Yl X zs K l ∧ LeKS (seqKS K l) K') ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

section
variable {m : Nat} [NeZero m] {U : Nat}

/-- Larger bounds, and equal elements. -/
theorem holds_leS {al n : Nat} {s : State} {K K' : List EntS} {x y : Nat → Fin m} (h : HoldsS U al n s K x) (hK : LeKS K K')
    (hx : ∀ i < K'.length, x i = y i) : HoldsS U al n s K' y := by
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
  have := Int.mul_le_mul_of_nonneg_right e3 (Int.natCast_nonneg U)
  have := Int.mul_le_mul_of_nonneg_right e4 (Int.natCast_nonneg U)
  dsimp only at a1 a2 ⊢
  exact ⟨by omega, by omega⟩

variable {P : Par} {n yb : Nat} {Ys Y Yl : Int} {X : Nat} {zs : List (Nat × Nat)} {sq ml : List Instr}

theorem blk_okS (h : ProdsS P m n yb U Ys Y Yl zs sq ml) (hX : X * U < 2 ^ 63) (hal : P.al < 32) {s₀ : State} (hc : Ctx P s₀) {K : List EntS}
    {x : Nat → Fin m} (hH : HoldsS U P.al n s₀ K x) {b : Blk} (hb : b.OkS P n yb Ys Y Yl X zs K) :
    WP isa (.block (b.code sq ml)) s₀ fun s => Vs P s₀ s ∧ Ctx P s ∧ HoldsS U P.al n s (b.entsS K) (b.val x) :=
  match b, hb with
  | .sqr, hb => WP.mono (h.sqr_ok hc hb hH) fun _ ⟨v, H⟩ => ⟨v, hc.vs h.cst v, H⟩
  | .mul, hb => WP.mono (h.mul_ok hc hb hH) fun _ ⟨v, H⟩ => ⟨v, hc.vs h.cst v, H⟩
  | .lin _ _, hb => WP.mono (lin_okS hX hal hc hH hb) fun _ ⟨⟨_, r⟩, H⟩ => ⟨r.vs hc.small, hc.vs h.cst (r.vs hc.small), H⟩

theorem seq_okS (h : ProdsS P m n yb U Ys Y Yl zs sq ml) (hX : X * U < 2 ^ 63) (hal : P.al < 32) : ∀ (l : List Blk) {s₀ : State}, Ctx P s₀ →
    ∀ {K : List EntS} {x : Nat → Fin m}, HoldsS U P.al n s₀ K x → SeqOkS P n yb Ys Y Yl X zs K l →
    WP isa (seqC sq ml l) s₀ fun s => Vs P s₀ s ∧ Ctx P s ∧ HoldsS U P.al n s (seqKS K l) (seqX x l)
  | [], _, hc, _, _, hH, _ => WP.block_nil ⟨Vs.refl _ _, hc, hH⟩
  | [_], _, hc, _, _, hH, hl => blk_okS h hX hal hc hH hl.1
  | _ :: b :: l, _, hc, _, _, hH, hl => WP.seq (WP.mono (blk_okS h hX hal hc hH hl.1) fun _ ⟨v, c, H⟩ =>
      WP.mono (seq_okS h hX hal (b :: l) c H hl.2) fun _ ⟨v', c', H'⟩ => ⟨v.trans v', c', H'⟩)

/-- What blocks do to the field elements. -/
theorem run_okS (h : ProdsS P m n yb U Ys Y Yl zs sq ml) (hX : X * U < 2 ^ 63) (hal : P.al < 32) {l : List Blk} {K K' : List EntS}
    (r : RunS P n yb Ys Y Yl X zs K l K') {s₀ : State} (hc : Ctx P s₀) {x y : Nat → Fin m} (hH : HoldsS U P.al n s₀ K x)
    (hy : ∀ i < K'.length, seqX x l i = y i) :
    WP isa (seqC sq ml l) s₀ fun s => Vs P s₀ s ∧ Ctx P s ∧ HoldsS U P.al n s K' y :=
  WP.mono (seq_okS h hX hal l hc hH r.ok) fun _ ⟨v, c, H⟩ => ⟨v, c, holds_leS H r.le hy⟩

/-- Two lists of elements. -/
theorem HoldsS.app {al n : Nat} {s : State} {K K' : List EntS} {x : Nat → Fin m} (h : HoldsS U al n s (K ++ K') x) :
    HoldsS U al n s K x ∧ HoldsS U al n s K' fun i => x (K.length + i) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h' := h i (by rw [List.length_append]; omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD] at h'
  · have h' := h (K.length + i) (by rw [List.length_append]; omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), ← List.getD_eq_getElem?_getD, Nat.add_sub_cancel_left] at h'

theorem HoldsS.mk {al n : Nat} {s : State} {K K' : List EntS} {x y : Nat → Fin m} (h : HoldsS U al n s K x) (h' : HoldsS U al n s K' y) :
    HoldsS U al n s (K ++ K') fun i => if i < K.length then x i else y (i - K.length) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases e : i < K.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left e, ← List.getD_eq_getElem?_getD]
    simp only [e, ite_true]; exact h i e
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD]
    simp only [e, ite_false]; exact h' _ (by omega)

theorem HoldsS.congr {al n : Nat} {s : State} {K : List EntS} {x y : Nat → Fin m} (h : HoldsS U al n s K x) (e : ∀ i < K.length, x i = y i) :
    HoldsS U al n s K y := fun i hi => e i hi ▸ h i hi

end

theorem hdS_reg {m : Nat} [NeZero m] {U al n o k : Nat} {hi lo : Int} {s : State} {x : Fin m} (ho : o + n ≤ 32) :
    HdS U al n s ⟨o, k, hi, lo⟩ x ↔ (∀ j < n, -(lo * U) ≤ (envOf s).v (o + j) k ∧ (envOf s).v (o + j) k ≤ hi * U) ∧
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
