module

public import VerifiedGarbage.Proof.Fe48.X86_64.Pts
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset

-- separate module: the checker of elements bounded at both ends (Holdsu, Runu), apart from the products' proofs, which no change to it should repeat
/-!
# Field elements in 48-bit limbs on x86-64: bounds in a unit of one's choice

`Fld.lean` bounds the limbs of the elements a program keeps (`Hd`) in units of
`un n`, about what a product's limbs are below, and `Pts.lean` checks programs
of products and the blocks between them (`Run`). A product whose operands are
not carried first (`P384Mul8n.lean`) needs its operands' limbs within a few
times what its own results' limbs are below: its unit is far smaller. Here are
the same, `Hdu`, `linChku`, `Argsu` and `Runu`, for a unit `U.D`: limbs of `u`
units are within `[-(u - U.d) U.D, u U.D]`, a linear block's results may be of
`U.X` units, and so may a product's operands. A program here is of products
(`Mulu`) and linear blocks only.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Weierstrass (Unch)

/-- A unit of the limbs' bounds `D`; `d`, where a limb of `u` units is not below `u - d` of them below zero; and `X`, the units of
a linear block's results and of a product's operands. -/
structure Fu where
  d : Nat
  D : Nat
  X : Nat

/-- The place and lane of an element hold the limbs of `x`. -/
structure Hdu {m : Nat} [NeZero m] (U : Fu) (al n : Nat) (s : State) (a : Ent) (x : Fin m) : Prop where
  bd : ∀ j < n, -((a.u - U.d) * U.D : Nat) ≤ pl al s (a.b + j) a.k ∧ pl al s (a.b + j) a.k ≤ (a.u * U.D : Nat)
  val : ofI m (numL (fun j => pl al s (a.b + j) a.k) n) = x

/-- The elements `K` are the field elements `x 0`, `x 1`, …. -/
def Holdsu {m : Nat} [NeZero m] (U : Fu) (al n : Nat) (s : State) (K : List Ent) (x : Nat → Fin m) : Prop :=
  ∀ i < K.length, Hdu U al n s (K.getD i .zero) (x i)

/-- `linChk`, for the unit `U`. -/
noncomputable def linChku (P : Par) (n : Nat) (U : Fu) (K : List Ent) (outs : List Out) (is : List Instr) : Option Unit :=
  VSym.runK P is fun t st =>
    bif List.rec (motive := fun _ => Bool) true (fun o _ ih =>
      bif Nat.blt o.k 4 then (bif Nat.ble (evU U.d K o.l) U.X then (bif inK K o.l then (bif allLt (limbOk P K t st o) n then ih else false) else false) else false) else false) outs
    then some () else none

/-- What a linear block does to the field elements known. -/
theorem lin_oku {m : Nat} [NeZero m] {P : Par} {n : Nat} {U : Fu} (hU : U.X * U.D < 2 ^ 63) {K : List Ent} {x : Nat → Fin m} {outs : List Out}
    {is : List Instr} {s₀ : State} (hal : P.al < 32) (hc : Ctx P s₀) (hH : Holdsu U P.al n s₀ K x) (e : linChku P n U K outs is = some ()) :
    WP isa (.block is) s₀ fun s => (∃ σ, SRel P σ s₀ s) ∧ Holdsu U P.al n s (outK K outs U.d) (outX x outs) := by
  obtain ⟨σ, t, h1, h2, h3⟩ := VSym.runK_ok e
  refine WP.mono (srun_ok hc is (SRel.init P s₀) h1) fun s hs => ⟨⟨σ, hs⟩, ?_⟩
  have h4 : ∀ o ∈ outs, o.k < 4 ∧ evU U.d K o.l ≤ U.X ∧ inK K o.l = true ∧ ∀ j < n, limbOk P K t σ.st o j = true := by
    cases h : (List.rec (motive := fun _ => Bool) true (fun o _ ih =>
      bif Nat.blt o.k 4 then (bif Nat.ble (evU U.d K o.l) U.X then (bif inK K o.l then (bif allLt (limbOk P K t σ.st o) n then ih else false) else false) else false) else false) outs : Bool) with
    | false => rw [h] at h3; cases h3
    | true =>
      clear h3 e
      induction outs with
      | nil => exact fun _ h => absurd h List.not_mem_nil
      | cons o outs ih =>
        obtain ⟨a1, h⟩ := bif_true h
        obtain ⟨a2, h⟩ := bif_true h
        obtain ⟨a3, h⟩ := bif_true h
        obtain ⟨a4, h⟩ := bif_true h
        intro o' ho
        rcases List.mem_cons.1 ho with rfl | ho
        · exact ⟨Nat.blt_eq.mp a1, Nat.ble_eq.mp a2, a3, allLt_ok a4⟩
        · exact ih h o' ho
  have h5 : ∀ o ∈ outs, Hdu U P.al n s ⟨o.b, o.k, evU U.d K o.l⟩ (evF x o.l) := by
    intro o ho
    obtain ⟨a1, a2, a3, a4⟩ := h4 o ho
    have a3 := inK_ok a3
    have hv : ∀ j < n, pl P.al s (o.b + j) o.k = evI (fun i => pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k) o.l ∧
        -((evU U.d K o.l - U.d) * U.D : Nat) ≤ pl P.al s (o.b + j) o.k ∧ pl P.al s (o.b + j) o.k ≤ (evU U.d K o.l * U.D : Nat) := by
      intro j hj
      have b := evI_bound (K := K) (g := fun i => pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k) (l := o.l) U.D
        fun t ht => (hH t.i (a3 t ht).1).bd j hj
      have c := a4 j hj
      have r : R64 ((leafP P.al (o.b + j)).eval s o.k) (evI (fun i => pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k) o.l) := by
        have ng := negL_ok P.al s₀ (K := K) j (l := o.l) fun t ht => (a3 t ht).2
        have fin {f : LF} {u : BitVec 64} (hu : R64 u (ev (valP P.al s₀) f)) (hf : allM (2 ^ 64) (LF.add f (negL K j o.l)) = true) :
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
          have c : (Option.rec false (fun f => allM (2 ^ 64) (LF.add f (negL K j o.l))) (t.get (o.b + j) fun v => linT P.al v o.k) : Bool) = true := c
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
            have c : (Option.rec false (fun f => allM (2 ^ 64) (LF.add f (negL K j o.l))) (linT P.al (look σ.st (Nat.add P.al (Nat.mul 32 (Nat.sub (Nat.add o.b j) 32)))) o.k) : Bool) = true := c
            cases hf : linT P.al (look σ.st (Nat.add P.al (Nat.mul 32 (Nat.sub (Nat.add o.b j) 32)))) o.k with
            | none => rw [hf] at c; cases c
            | some f => rw [hf] at c; exact fin (linT_ok hal s₀ _ a1 hf) c
      have l := Nat.mul_le_mul_right U.D a2
      have l' := Nat.mul_le_mul_right U.D (Nat.sub_le (evU U.d K o.l) U.d)
      have q : pl P.al s (o.b + j) o.k = _ := r.int (by omega) (by omega)
      rw [q]; exact ⟨rfl, b⟩
    refine ⟨fun j hj => (hv j hj).2, ?_⟩
    show ofI m (sumL (wds n) (fun j => pl P.al s (o.b + j) o.k) (List.range n)) = _
    rw [sumL_congr fun j hj => (hv j (List.mem_range.1 hj)).1, sumL_evI, evF_ofI]
    exact evF_congr fun t ht => (hH t.i (a3 t ht).1).val
  intro i hi
  simp only [outK, List.length_map] at hi
  have e1 : (outK K outs U.d).getD i .zero = ⟨outs[i].b, outs[i].k, evU U.d K outs[i].l⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp only [outK, List.length_map]; exact hi)]
    simp only [outK, List.getElem_map, Option.getD_some]
  have e2 : outX x outs i = evF x outs[i].l := by
    unfold outX; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [e1, e2]
  exact h5 _ (List.getElem_mem hi)

theorem Hdu.keep {m : Nat} [NeZero m] {U : Fu} {P : Par} {n : Nat} {zs : List (Nat × Nat)} {s₀ s : State} {a : Ent} {x : Fin m}
    (h : Vs { P with zs } s₀ s) (ha : Slot P.al n zs a) (H : Hdu U P.al n s₀ a x) : Hdu U P.al n s a x := by
  have e : ∀ j < n, pl P.al s (a.b + j) a.k = pl P.al s₀ (a.b + j) a.k := by
    intro j hj
    obtain ⟨h1, h2, hz, h3⟩ := ha
    unfold pl leafP
    rw [show Nat.blt (a.b + j) 32 = false from Bool.eq_false_iff.mpr fun hb => by have := Nat.blt_eq.mp hb; omega]
    show (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (P.al + 32 * (a.b + j - 32) + 8 * a.k)) 64).toInt =
      (s₀.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (P.al + 32 * (a.b + j - 32) + 8 * a.k)) 64).toInt
    rw [h.gpr]
    congr 1
    refine Mem.readW_congr fun i hi => h.mem _ fun w hw => ?_
    have hz := hz w hw
    rw [VG.Proof.Mont.ofs, BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by omega)]
    omega
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [e j hj]; exact H.bd j hj
  · rw [← H.val]; exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))

theorem hdu_reg {m : Nat} [NeZero m] {U : Fu} {al n o k u : Nat} {s : State} {x : Fin m} (ho : o + n ≤ 32) :
    Hdu U al n s ⟨o, k, u⟩ x ↔ (∀ j < n, -((u - U.d) * U.D : Nat) ≤ (envOf s).v (o + j) k ∧ (envOf s).v (o + j) k ≤ (u * U.D : Nat)) ∧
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

/-- The first `c` elements are a product's factors, four from place 0 and then four from place `yb`, each of `U.X` units at most,
and the others are in slots, none in the parts `zs`. -/
structure Argsu (U : Fu) (al n yb : Nat) (zs : List (Nat × Nat)) (c : Nat) (K : List Ent) : Prop where
  len : c ≤ K.length
  reg : ∀ i < c, (K.getD i .zero).b = (if i < 4 then 0 else yb) ∧ (K.getD i .zero).k = i % 4 ∧ (K.getD i .zero).u ≤ U.X
  slot : ∀ a ∈ K.drop c, Slot al n zs a

instance (U : Fu) (al n yb : Nat) (zs : List (Nat × Nat)) (c : Nat) (K : List Ent) : Decidable (Argsu U al n yb zs c K) :=
  decidable_of_iff (c ≤ K.length ∧ (∀ i < c, (K.getD i .zero).b = (if i < 4 then 0 else yb) ∧ (K.getD i .zero).k = i % 4 ∧ (K.getD i .zero).u ≤ U.X) ∧
    ∀ a ∈ K.drop c, Slot al n zs a) ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

theorem holdsu_prod {m : Nat} [NeZero m] {U : Fu} {P : Par} {n yb c : Nat} {zs : List (Nat × Nat)} {s₀ s : State} {K : List Ent}
    {x : Nat → Fin m} {y : Nat → Fin m} (hv : Vs { P with zs } s₀ s) (hA : Argsu U P.al n yb zs c K) (hH : Holdsu U P.al n s₀ K x)
    (h4 : ∀ k < 4, Hdu U P.al n s ⟨0, k, 1⟩ (y k)) :
    Holdsu U P.al n s (one4 ++ K.drop c) fun i => if i < 4 then y i else x (i - 4 + c) := by
  intro i hi
  by_cases h : i < 4
  · simp only [h, ite_true]
    have := h4 i h
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> exact this
  · simp only [h, ite_false]
    have hi' : i - 4 + c < K.length := by
      simp only [List.length_append, List.length_drop, one4, List.length_cons, List.length_nil] at hi; have := hA.len; omega
    have e : (one4 ++ K.drop c).getD i .zero = K.getD (i - 4 + c) .zero := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by show 4 ≤ i; omega), List.getElem?_drop, List.getD_eq_getElem?_getD, Nat.add_comm c]
      rfl
    rw [e]
    refine Hdu.keep hv (hA.slot _ ?_) (hH _ hi')
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, List.mem_drop_iff_getElem]
    exact ⟨i - 4, by omega, by congr 1; omega⟩

/-- The arguments of a product, as integers in registers: each limb within `[-B, B]`, for `U.X U.D ≤ B`. -/
theorem argsu_reg {m : Nat} [NeZero m] {U : Fu} {al n yb N c B : Nat} {zs : List (Nat × Nat)} {K : List Ent} {s : State} {x : Nat → Fin m}
    (hN : N * n ≤ 32) (hc : c = 4 * N) (h2 : N = 1 ∨ N = 2 ∧ yb = n) (hB : U.X * U.D ≤ B)
    (hA : Argsu U al n yb zs c K) (hH : Holdsu U al n s K x) :
    Within (N * n) (-B) B s ∧ ∀ i < c, ofI m (nR n s (n * (i / 4)) (i % 4)) = x i := by
  have key : ∀ i < c, (∀ j < n, -(B : Int) ≤ (envOf s).v (n * (i / 4) + j) (i % 4) ∧ (envOf s).v (n * (i / 4) + j) (i % 4) ≤ B) ∧
      ofI m (nR n s (n * (i / 4)) (i % 4)) = x i := by
    intro i hi
    have h := hH i (by have := hA.len; omega)
    obtain ⟨e1, e2, e3⟩ := hA.reg i hi
    have e0 : (if i < 4 then 0 else yb) = n * (i / 4) := by
      split
      · rw [Nat.div_eq_of_lt ‹_›]; rfl
      · rw [show i / 4 = 1 by omega]; omega
    rw [e0] at e1
    have hb : n * (i / 4) + n ≤ 32 := by
      have : n * (i / 4 + 1) ≤ n * N := Nat.mul_le_mul_left n (by omega)
      rw [Nat.mul_comm N] at hN
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    generalize K.getD i .zero = a at *
    obtain ⟨b, k, u⟩ := a
    obtain rfl : b = _ := e1
    obtain rfl : k = _ := e2
    obtain ⟨h1, h2⟩ := (hdu_reg hb).1 h
    refine ⟨fun j hj => ?_, h2⟩
    have := h1 j hj
    have e3 : u ≤ U.X := e3
    exact within_le e3 hB this
  refine ⟨fun r hr k hk => ?_, fun i hi => (key i hi).2⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · omega
    · exact h
  have hq : r / n < N := (Nat.div_lt_iff_lt_mul hn).2 hr
  have := (key (4 * (r / n) + k) (by omega)).1 (r % n) (Nat.mod_lt _ hn)
  rw [show (4 * (r / n) + k) / 4 = r / n by omega, show (4 * (r / n) + k) % 4 = k by omega, Nat.div_add_mod] at this
  exact this

/-- The products of four elements, whose second factors are at place `yb`, with code `ml` whose own slots are in the parts `zs` of
the working space. -/
structure Mulu (P : Par) (m n yb : Nat) [NeZero m] (U : Fu) (zs : List (Nat × Nat)) (ml : List Instr) : Prop where
  cst : 4 ≤ P.cst.length
  ok : U.X * U.D < 2 ^ 63
  mul_ok {s₀ : State} (hc : Ctx P s₀) {K : List Ent} {x : Nat → Fin m} (hA : Argsu U P.al n yb zs 8 K) (hH : Holdsu U P.al n s₀ K x) :
    WP isa (.block ml) s₀ fun s => Vs P s₀ s ∧ Holdsu U P.al n s (one4 ++ K.drop 8) fun i => if i < 4 then x i * x (4 + i) else x (i - 4 + 8)

/-! ## Programs of products and linear blocks -/

/-- A block: four products, or additions that leave the elements `o`. -/
inductive NBlk where
  | mul
  | lin (o : List Out) (is : List Instr)

def NBlk.code (ml : List Instr) : NBlk → List Instr
  | .mul => ml
  | .lin _ is => is

/-- Blocks one after the other. -/
def nseqC (ml : List Instr) : List NBlk → Prog isa
  | [] => .block []
  | [b] => .block (b.code ml)
  | b :: l => .seq (.block (b.code ml)) (nseqC ml l)

/-- The elements known after a block. -/
def NBlk.ents (U : Fu) (K : List Ent) : NBlk → List Ent
  | .mul => one4 ++ K.drop 8
  | .lin o _ => outK K o U.d

def nseqK (U : Fu) (K : List Ent) : List NBlk → List Ent
  | [] => K
  | b :: l => nseqK U (b.ents U K) l

/-- The checks of the blocks. -/
def NBlk.Ok (P : Par) (n yb : Nat) (U : Fu) (zs : List (Nat × Nat)) (K : List Ent) : NBlk → Prop
  | .mul => Argsu U P.al n yb zs 8 K
  | .lin o is => linChku P n U K o is = some ()

noncomputable instance (P : Par) (n yb : Nat) (U : Fu) (zs : List (Nat × Nat)) (K : List Ent) : (b : NBlk) → Decidable (b.Ok P n yb U zs K)
  | .mul => inferInstanceAs (Decidable (Argsu U P.al n yb zs 8 K))
  | .lin o is => inferInstanceAs (Decidable (linChku P n U K o is = some ()))

def NSeqOk (P : Par) (n yb : Nat) (U : Fu) (zs : List (Nat × Nat)) (K : List Ent) : List NBlk → Prop
  | [] => True
  | b :: l => b.Ok P n yb U zs K ∧ NSeqOk P n yb U zs (b.ents U K) l

noncomputable instance NSeqOk.dec (P : Par) (n yb : Nat) (U : Fu) (zs : List (Nat × Nat)) : (K : List Ent) → (l : List NBlk) →
    Decidable (NSeqOk P n yb U zs K l)
  | _, [] => inferInstanceAs (Decidable True)
  | K, b :: l => @instDecidableAnd _ _ _ (NSeqOk.dec P n yb U zs (b.ents U K) l)

/-- From the elements `K` the blocks can run, and give the elements `K'`. -/
structure Runu (P : Par) (n yb : Nat) (U : Fu) (zs : List (Nat × Nat)) (K : List Ent) (l : List NBlk) (K' : List Ent) : Prop where
  ok : NSeqOk P n yb U zs K l
  le : LeK (nseqK U K l) K'

noncomputable instance (P : Par) (n yb : Nat) (U : Fu) (zs : List (Nat × Nat)) (K : List Ent) (l : List NBlk) (K' : List Ent) :
    Decidable (Runu P n yb U zs K l K') :=
  decidable_of_iff (NSeqOk P n yb U zs K l ∧ LeK (nseqK U K l) K') ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

section
variable {m : Nat} [NeZero m]

def NBlk.val (x : Nat → Fin m) : NBlk → Nat → Fin m
  | .mul => ml4 x
  | .lin o _ => outX x o

def nseqX (x : Nat → Fin m) : List NBlk → Nat → Fin m
  | [] => x
  | b :: l => nseqX (b.val x) l

/-- Larger bounds, and equal elements. -/
theorem holdsu_le {U : Fu} {al n : Nat} {s : State} {K K' : List Ent} {x y : Nat → Fin m} (h : Holdsu U al n s K x)
    (hK : LeK K K') (hx : ∀ i < K'.length, x i = y i) : Holdsu U al n s K' y := by
  intro i hi
  have h' := h i (Nat.lt_of_lt_of_le hi hK.1)
  obtain ⟨e1, e2, e3⟩ := hK.2 i hi
  rw [hx i hi] at h'
  generalize K.getD i .zero = a at *
  generalize K'.getD i .zero = b at *
  obtain ⟨b1, k1, u1⟩ := a
  obtain ⟨b2, k2, u2⟩ := b
  obtain rfl : b1 = b2 := e1
  obtain rfl : k1 = k2 := e2
  exact ⟨fun j hj => bd_le (D := U.D) e3 (h'.bd j hj), h'.val⟩

variable {P : Par} {n yb : Nat} {U : Fu} {zs : List (Nat × Nat)} {ml : List Instr}

theorem nblk_ok (h : Mulu P m n yb U zs ml) (hal : P.al < 32) {s₀ : State} (hc : Ctx P s₀) {K : List Ent} {x : Nat → Fin m}
    (hH : Holdsu U P.al n s₀ K x) {b : NBlk} (hb : b.Ok P n yb U zs K) :
    WP isa (.block (b.code ml)) s₀ fun s => Vs P s₀ s ∧ Ctx P s ∧ Holdsu U P.al n s (b.ents U K) (b.val x) :=
  match b, hb with
  | .mul, hb => WP.mono (h.mul_ok hc hb hH) fun _ ⟨v, H⟩ => ⟨v, hc.vs h.cst v, H⟩
  | .lin _ _, hb => WP.mono (lin_oku h.ok hal hc hH hb) fun _ ⟨⟨_, r⟩, H⟩ => ⟨r.vs hc.small, hc.vs h.cst (r.vs hc.small), H⟩

theorem nseq_ok (h : Mulu P m n yb U zs ml) (hal : P.al < 32) : ∀ (l : List NBlk) {s₀ : State}, Ctx P s₀ → ∀ {K : List Ent} {x : Nat → Fin m},
    Holdsu U P.al n s₀ K x → NSeqOk P n yb U zs K l →
    WP isa (nseqC ml l) s₀ fun s => Vs P s₀ s ∧ Ctx P s ∧ Holdsu U P.al n s (nseqK U K l) (nseqX x l)
  | [], _, hc, _, _, hH, _ => WP.block_nil ⟨Vs.refl _ _, hc, hH⟩
  | [_], _, hc, _, _, hH, hl => nblk_ok h hal hc hH hl.1
  | _ :: b :: l, _, hc, _, _, hH, hl => WP.seq (WP.mono (nblk_ok h hal hc hH hl.1) fun _ ⟨v, c, H⟩ =>
      WP.mono (nseq_ok h hal (b :: l) c H hl.2) fun _ ⟨v', c', H'⟩ => ⟨v.trans v', c', H'⟩)

/-! ## Two more elements carried through the blocks -/

/-- Two more elements, of the slot at `b`, carried through a block that knows `L` before it. -/
def keepO (b L : Nat) (o : List Out) : List Out := o ++ [⟨b, 0, [⟨L, 1, false⟩]⟩, ⟨b, 1, [⟨L + 1, 1, false⟩]⟩]

/-- The blocks `l`, carrying the two elements of the slot at `b`, for `L` known before them. -/
def keepB (b : Nat) : Nat → List NBlk → List NBlk
  | _, [] => []
  | L, .mul :: l => .mul :: keepB b (L - 4) l
  | L, .lin o is :: l => .lin (keepO b L o) is :: keepB b o.length l

/-- The blocks read only the elements known: `L` before them, and eight at least for products. -/
def WfB : Nat → List NBlk → Bool
  | _, [] => true
  | L, .mul :: l => Nat.ble 8 L && WfB (L - 4) l
  | L, .lin o _ :: l => o.all (fun q => q.l.all fun t => Nat.blt t.i L) && WfB o.length l

/-- The elements known after the blocks. -/
def lenB : Nat → List NBlk → Nat
  | L, [] => L
  | L, .mul :: l => lenB (L - 4) l
  | _, .lin o _ :: l => lenB o.length l

/-- `x` below `L`, then `a` and `b`. -/
def ext2 (x : Nat → Fin m) (L : Nat) (a b : Fin m) (i : Nat) : Fin m := if i < L then x i else if i = L then a else b

theorem nseqC_keepB (ml : List Instr) (b : Nat) : ∀ (L : Nat) (l : List NBlk), nseqC ml (keepB b L l) = nseqC ml l
  | _, [] => rfl
  | _, [.mul] => rfl
  | _, [.lin _ _] => rfl
  | L, .mul :: c :: l => by
    have := nseqC_keepB ml b (L - 4) (c :: l)
    revert this; cases c <;> intro e <;> simp only [keepB, nseqC, NBlk.code] at e ⊢ <;> rw [e]
  | L, .lin o is :: c :: l => by
    have := nseqC_keepB ml b o.length (c :: l)
    revert this; cases c <;> intro e <;> simp only [keepB, nseqC, NBlk.code] at e ⊢ <;> rw [e]

theorem evF_congrL {x y : Nat → Fin m} {L : Nat} (h : ∀ i < L, x i = y i) : ∀ (l : List Tm), (l.all fun t => Nat.blt t.i L) = true → evF x l = evF y l
  | [], _ => rfl
  | t :: l, hl => by
    simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hl
    simp only [evF, h t.i hl.1, evF_congrL h l hl.2]

theorem keep_val (b : Nat) {a c : Fin m} : ∀ (l : List NBlk) (L : Nat) (x x' : Nat → Fin m), WfB L l = true → (∀ i < L + 2, x' i = ext2 x L a c i) →
    ∀ i < lenB L l + 2, nseqX x' (keepB b L l) i = ext2 (nseqX x l) (lenB L l) a c i
  | [], L, x, x', _, hx, i, hi => hx i hi
  | .mul :: l, L, x, x', hw, hx, i, hi => by
    simp only [WfB, Bool.and_eq_true, Nat.ble_eq] at hw
    refine keep_val b l (L - 4) (ml4 x) (ml4 x') hw.2 (fun j hj => ?_) i hi
    have e1 := hx j (by omega)
    by_cases j4 : j < 4
    · have e2 := hx (4 + j) (by omega)
      simp only [ext2, ml4, j4, ↓reduceIte, show j < L by omega, show 4 + j < L by omega, show j < L - 4 by omega] at e1 e2 ⊢
      rw [e1, e2]
    · have e3 := hx (j - 4 + 8) (by omega)
      by_cases j1 : j < L - 4
      · simp only [ext2, ml4, j4, j1, ↓reduceIte, show j - 4 + 8 < L by omega] at e3 ⊢
        exact e3
      · by_cases j2 : j = L - 4
        · subst j2
          simp only [ext2, ml4, Nat.lt_irrefl, ↓reduceIte, show L - 4 - 4 + 8 = L by omega, show ¬ L - 4 < 4 by omega] at e3 ⊢
          exact e3
        · simp only [ext2, ml4, j4, j1, j2, ↓reduceIte, show ¬ j - 4 + 8 < L by omega, show ¬ j - 4 + 8 = L by omega] at e3 ⊢
          exact e3
  | .lin o is :: l, L, x, x', hw, hx, i, hi => by
    simp only [WfB, Bool.and_eq_true, List.all_eq_true] at hw
    refine keep_val b l o.length (outX x o) (outX x' (keepO b L o)) hw.2 (fun j hj => ?_) i hi
    unfold outX keepO
    have hfin : ∀ y : Fin m, Fin.ofNat m 1 * y = y := fun y =>
      Fin.ext (by rw [Fin.val_mul, Fin.val_ofNat, Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt y.2])
    by_cases j1 : j < o.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left j1, ← List.getD_eq_getElem?_getD]
      simp only [ext2, j1, ↓reduceIte]
      have hm : o.getD j ⟨0, 0, []⟩ ∈ o := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j1, Option.getD_some]; exact List.getElem_mem j1
      exact evF_congrL (L := L) (fun k hk => by rw [hx k (by omega)]; simp only [ext2, hk, ↓reduceIte]) _ (List.all_eq_true.2 (hw.1 _ hm))
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD]
      by_cases j2 : j = o.length
      · subst j2
        have e := hx L (by omega)
        simp only [ext2, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, List.getD_cons_zero, evF, Bool.cond_false, Fin.zero_add, hfin] at e ⊢
        exact e
      · have e := hx (L + 1) (by omega)
        simp only [ext2, j1, j2, ↓reduceIte, show j - o.length = 0 + 1 by omega, List.getD_cons_succ, List.getD_cons_zero, evF, Bool.cond_false,
          Fin.zero_add, hfin, show ¬ L + 1 < L by omega, show ¬ L + 1 = L by omega] at e ⊢
        exact e

theorem nrun_ok (h : Mulu P m n yb U zs ml) (hal : P.al < 32) {l : List NBlk} {K K' : List Ent} (r : Runu P n yb U zs K l K') {s₀ : State}
    (hc : Ctx P s₀) {x y : Nat → Fin m} (hH : Holdsu U P.al n s₀ K x) (hy : ∀ i < K'.length, nseqX x l i = y i) :
    WP isa (nseqC ml l) s₀ fun s => Vs P s₀ s ∧ Ctx P s ∧ Holdsu U P.al n s K' y :=
  WP.mono (nseq_ok h hal l hc hH r.ok) fun _ ⟨v, c, H⟩ => ⟨v, c, holdsu_le H r.le hy⟩

end

end VG.Proof.Fe48.X86_64
