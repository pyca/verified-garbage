module

public import VerifiedGarbage.Proof.Fe48.X86_64.FldL
public import VerifiedGarbage.Proof.Fe48.X86_64.LimbLoopN

-- separate module: the framework of P-521's comb, whose limbs are of two widths, apart from P-384's

/-!
# Field elements with bounds in units of each limb's own

`FldS.lean`'s elements have every limb within `[-lo U, hi U]`; P-521's limbs are of 48 and 47 bits, so that a bound in
one unit for all would lose a factor of two on the narrower ones. Here limb `j` is within `[-lo U j, hi U j]`
(`HdW`): the linear blocks are `FldS.lean`'s (`linChkS`, the same checks), and what they do is proved again with these
bounds (`lin_okW`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma

section
variable {m : Nat} [NeZero m]


/-- The place and lane of an element hold the limbs of `x`, within its bounds. -/
structure HdW (U : Nat → Nat) (al n : Nat) (s : State) (a : EntS) (x : Fin m) : Prop where
  bd : ∀ j < n, -(a.lo * U j) ≤ pl al s (a.b + j) a.k ∧ pl al s (a.b + j) a.k ≤ a.hi * U j
  val : ofI m (numL (fun j => pl al s (a.b + j) a.k) n) = x

/-- The elements `K` are the field elements `x 0`, `x 1`, …. -/
def HoldsW (U : Nat → Nat) (al n : Nat) (s : State) (K : List EntS) (x : Nat → Fin m) : Prop :=
  ∀ i < K.length, HdW U al n s (K.getD i .zero) (x i)

/-- What a linear block does to the field elements known. -/
theorem lin_okW_of {m : Nat} [NeZero m] {P : Par} {U : Nat → Nat} {n X : Nat} (hX : ∀ j < n, X * U j < 2 ^ 63) {K : List EntS} {x : Nat → Fin m} {outs : List Out}
    {is : List Instr} {s₀ : State} (hal : P.al < 32) (hc : Ctx P s₀) (hH : HoldsW U P.al n s₀ K x) {σ : VSym} {t : SymRun.Tree T}
    (hw : WP isa (.block is) s₀ (SRel P σ s₀)) (h2 : SymRun.Tree.Holds 5 t σ.reg) (h3 : chkS P n X K outs t σ.st = some ()) :
    WP isa (.block is) s₀ fun s => (∃ σ, SRel P σ s₀ s) ∧ HoldsW U P.al n s (outKS K outs) (outX x outs) := by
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
  have h5 : ∀ o ∈ outs, HdW U P.al n s ⟨o.b, o.k, evHS K o.l, evLS K o.l⟩ (evF x o.l) := by
    intro o ho
    obtain ⟨a1, a2, a2', a3, a4⟩ := h4 o ho
    have a3 := inK_ok a3
    rw [entsS_length] at a3
    have hv : ∀ j < n, pl P.al s (o.b + j) o.k = evI (fun i => pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k) o.l ∧
        -(evLS K o.l * U j) ≤ pl P.al s (o.b + j) o.k ∧ pl P.al s (o.b + j) o.k ≤ evHS K o.l * U j := by
      intro j hj
      have b := evIS_bound (K := K) (g := fun i => pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k) (l := o.l) (U j)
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
      have l := Int.mul_le_mul_of_nonneg_right a2 (Int.natCast_nonneg (U j))
      have l' := Int.mul_le_mul_of_nonneg_right a2' (Int.natCast_nonneg (U j))
      have hX' : ((X * U j : Nat) : Int) < 2 ^ 63 := by exact_mod_cast hX j hj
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

theorem lin_okW {m : Nat} [NeZero m] {P : Par} {U : Nat → Nat} {n X : Nat} (hX : ∀ j < n, X * U j < 2 ^ 63) {K : List EntS} {x : Nat → Fin m} {outs : List Out}
    {is : List Instr} {s₀ : State} (hal : P.al < 32) (hc : Ctx P s₀) (hH : HoldsW U P.al n s₀ K x) (e : linChkS P n X K outs is = some ()) :
    WP isa (.block is) s₀ fun s => (∃ σ, SRel P σ s₀ s) ∧ HoldsW U P.al n s (outKS K outs) (outX x outs) := by
  obtain ⟨σ, t, h1, h2, h3⟩ := VSym.runK_ok e
  exact lin_okW_of hX hal hc hH (srun_ok hc is (SRel.init P s₀) h1) h2 h3

/-- What a linear block with masked additions does, under the masks `km`. -/
theorem lin_okWK {m : Nat} [NeZero m] {P : Par} {km : List (KReg × Nat)} {U : Nat → Nat} {n X : Nat} (hX : ∀ j < n, X * U j < 2 ^ 63) {K : List EntS}
    {x : Nat → Fin m} {outs : List Out} {is : List Instr} {s₀ : State} (hal : P.al < 32) (hc : Ctx P s₀) (hk : KOk km s₀)
    (hH : HoldsW U P.al n s₀ K x) (e : linChkSK P km n X K outs is = some ()) :
    WP isa (.block is) s₀ fun s => (∃ σ, SRel P σ s₀ s) ∧ HoldsW U P.al n s (outKS K outs) (outX x outs) := by
  obtain ⟨σ, t, h1, h2, h3⟩ := VSym.runKK_ok e
  exact lin_okW_of hX hal hc hH (srun_okK hc hk is (SRel.init P s₀) h1) h2 h3

theorem HdW.keep {m : Nat} [NeZero m] {P : Par} {U : Nat → Nat} {n : Nat} {zs : List (Nat × Nat)} {s₀ s : State} {a : EntS} {x : Fin m}
    (h : Vs { P with zs } s₀ s) (ha : Slot P.al n zs a.ent) (H : HdW U P.al n s₀ a x) : HdW U P.al n s a x := by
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


variable {U : Nat → Nat}

/-- Larger bounds, and equal elements. -/
theorem holds_leW {al n : Nat} {s : State} {K K' : List EntS} {x y : Nat → Fin m} (h : HoldsW U al n s K x) (hK : LeKS K K')
    (hx : ∀ i < K'.length, x i = y i) : HoldsW U al n s K' y := by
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
  have := Int.mul_le_mul_of_nonneg_right e3 (Int.natCast_nonneg (U j))
  have := Int.mul_le_mul_of_nonneg_right e4 (Int.natCast_nonneg (U j))
  dsimp only at a1 a2 ⊢
  exact ⟨by omega, by omega⟩


/-- Two lists of elements. -/
theorem HoldsW.app {al n : Nat} {s : State} {K K' : List EntS} {x : Nat → Fin m} (h : HoldsW U al n s (K ++ K') x) :
    HoldsW U al n s K x ∧ HoldsW U al n s K' fun i => x (K.length + i) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h' := h i (by rw [List.length_append]; omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD] at h'
  · have h' := h (K.length + i) (by rw [List.length_append]; omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), ← List.getD_eq_getElem?_getD, Nat.add_sub_cancel_left] at h'

theorem HoldsW.mk {al n : Nat} {s : State} {K K' : List EntS} {x y : Nat → Fin m} (h : HoldsW U al n s K x) (h' : HoldsW U al n s K' y) :
    HoldsW U al n s (K ++ K') fun i => if i < K.length then x i else y (i - K.length) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases e : i < K.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left e, ← List.getD_eq_getElem?_getD]
    simp only [e, ite_true]; exact h i e
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD]
    simp only [e, ite_false]; exact h' _ (by omega)

theorem HoldsW.congr {al n : Nat} {s : State} {K : List EntS} {x y : Nat → Fin m} (h : HoldsW U al n s K x) (e : ∀ i < K.length, x i = y i) :
    HoldsW U al n s K y := fun i hi => e i hi ▸ h i hi

end


theorem hdW_reg {m : Nat} [NeZero m] {U : Nat → Nat} {al n o k : Nat} {hi lo : Int} {s : State} {x : Fin m} (ho : o + n ≤ 32) :
    HdW U al n s ⟨o, k, hi, lo⟩ x ↔ (∀ j < n, -(lo * U j) ≤ (envOf s).v (o + j) k ∧ (envOf s).v (o + j) k ≤ hi * U j) ∧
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


/-! ## Products with bounds on each register -/

section
open VG.SymRun (exec Tree)
open VG.Proof.Bignum.X86_64.Ifma (vi vi_lt vi_vreg qv)
variable {s₀ : State} {B : Bnds} {M : Nat} {tr : Nat → T} {k : Nat}

/-- `chk`, with bounds `[lo r, hi r]` for each register `r`. -/
noncomputable def chkW (M : Nat) (neg : LF) (W R : List Nat) (lo hi : Nat → Nat) (t : Tree AV) : Option Unit :=
  bif allM M (LF.add (sumA W R t) neg) then
    (bif List.rec (motive := fun _ => Bool) true (fun r _ ih => bif t.get r (fun v => within (lo r) (hi r) v.iv) then ih else false) R then some () else none)
  else none

/-- `check`, with bounds on each register. -/
noncomputable def checkW (P : Par) (M : Nat) (l h : Nat → Int) (neg : LF) (W R : List Nat) (lo hi : Nat → Nat) (is : List Instr) : Option Unit :=
  SymRun.run AV.seq (actA P M) (num 32 is) (Tree.ofFn 5 fun r => av0 l h (r % 32)) [] fun t _ => chkW M neg W R lo hi t

theorem chkW_ok {P : Par} {neg : LF} {W R : List Nat} {lo hi : Nat → Nat} {s : State} {t : Tree AV} {g : Nat → AV} {st : List (Nat × AV)}
    (hB : EnvOK s₀ B) (hR : ∀ r ∈ R, r < 32) (hlo : ∀ r ∈ R, ivO - 2 ^ 63 ≤ lo r) (hhi : ∀ r ∈ R, hi r < ivO + 2 ^ 63) (h2 : t.Holds 5 g)
    (h5 : ∀ r k, k < 4 → Inv s₀ B M tr (g r) k) (hs : SRel P (toV g st) s₀ s) (h3 : chkW M neg W R lo hi t = some ()) (hk : k < 4) :
    ((M : Int) ∣ sumL W (fun r => (envOf s).v r k) R + ev (val (fun i => (envOf s₀).v i k) fun i => (tr i).int (envOf s₀) k) neg) ∧
      ∀ r ∈ R, (lo r : Int) - ivO ≤ (envOf s).v r k ∧ (envOf s).v r k ≤ (hi r : Int) - ivO := by
  unfold chkW at h3
  cases c1 : allM M (LF.add (sumA W R t) neg) with
  | false => rw [c1] at h3; cases h3
  | true =>
    rw [c1] at h3
    cases c2 : (List.rec (motive := fun _ => Bool) true (fun r _ ih => bif t.get r (fun v => within (lo r) (hi r) v.iv) then ih else false) R : Bool) with
    | false => rw [c2] at h3; cases h3
    | true =>
      have hb : ∀ r ∈ R, (envOf s).v r k = (g r).t.int (envOf s₀) k ∧ (lo r : Int) - ivO ≤ (envOf s).v r k ∧ (envOf s).v r k ≤ (hi r : Int) - ivO := by
        clear h3 c1
        induction R with
        | nil => exact fun _ h => absurd h List.not_mem_nil
        | cons r R ih =>
          have c2 : (bif t.get r (fun v => within (lo r) (hi r) v.iv) then
            List.rec (motive := fun _ => Bool) true (fun r _ ih => bif t.get r (fun v => within (lo r) (hi r) v.iv) then ih else false) R else false) = true := c2
          have hr := hR r List.mem_cons_self
          rw [SymRun.Tree.get_eq 5 h2 hr] at c2
          cases c3 : within (lo r) (hi r) (g r).iv with
          | false => rw [c3] at c2; cases c2
          | true =>
            rw [c3] at c2
            intro r' h'
            rcases List.mem_cons.1 h' with rfl | h'
            · obtain ⟨p, e1, e2, e3⟩ := within_ok c3
              obtain ⟨y, hy, r1, r2⟩ := T.ivN_ok _ _ k ((h5 r' k hk).iv _ e1)
              obtain ⟨e4, l1, l2⟩ := iv_ok hB _ k y hk hy
              have hq : (envOf s).v r' k = (g r').t.int (envOf s₀) k := by
                show (qv s (VG.Impl.Rsa.X86_64.CrtIfma.vreg r') k).toInt = _
                rw [hs.reg _ k hk]
                refine R64.int (by simp only [toV, vi_vreg r' hr]; exact e4) ?_ ?_
                · have := hlo r' List.mem_cons_self
                  unfold ivO at *; omega_using [l1, r1, e2, this]
                · have := hhi r' List.mem_cons_self
                  unfold ivO at *; omega_using [l2, r2, e3, this]
              refine ⟨hq, ?_, ?_⟩ <;> rw [hq]
              · omega_using [l1, r1, e2]
              · omega_using [l2, r2, e3]
            · exact ih (fun r h => hR r (List.mem_cons_of_mem _ h)) (fun r h => hlo r (List.mem_cons_of_mem _ h))
                (fun r h => hhi r (List.mem_cons_of_mem _ h)) c2 r' h'
      refine ⟨?_, fun r hr => (hb r hr).2⟩
      have a1 := sumA_ok h2 (fun r => h5 r k hk) W R hR
      have a2 := allM_ok (v := val (fun i => (envOf s₀).v i k) fun i => (tr i).int (envOf s₀) k) c1
      rw [ev_add] at a2
      rw [sumL_congr fun r hr => (hb r hr).1]
      exact dvd_eq (Int.dvd_add a1 a2) (by omega)


/-- What a checked block does: modulo `M`, the registers `R` are, as limbs, the negation of `neg`, within the bounds. -/
theorem checkW_wp {P : Par} {M : Nat} (hM : 1 ≤ M) {l h : Nat → Int} {neg : LF} {W R : List Nat} {lo hi : Nat → Nat}
    {is : List Instr} {s₀ : State} (hc : Ctx P s₀) (hB : EnvOK s₀ (bnds l h)) (hR : ∀ r ∈ R, r < 32)
    (hlo : ∀ r ∈ R, ivO - 2 ^ 63 ≤ lo r) (hhi : ∀ r ∈ R, hi r < ivO + 2 ^ 63) (e : checkW P M l h neg W R lo hi is = some ()) :
    WP isa (.block is) s₀ fun s => ∃ σ, SRel P σ s₀ s ∧ ∀ k, k < 4 →
      (∃ V, (M : Int) ∣ sumL W (fun r => (envOf s).v r k) R + ev (val (fun i => (envOf s₀).v i k) V) neg) ∧
      ∀ r ∈ R, (lo r : Int) - ivO ≤ (envOf s).v r k ∧ (envOf s).v r k ≤ (hi r : Int) - ivO := by
  obtain ⟨g, st, t, h1, h2, h3⟩ := SymRun.run_sound AV.seq_eq (actA_below P M) (num 32 is) (SymRun.Tree.holds_ofFn 5 fun r => av0 l h (r % 32)) e
  obtain ⟨tr, ht, ht0⟩ := tr_exists P M is 32 .reg (fun r => av0 l h (r % 32)) []
  obtain ⟨h4, h5, -⟩ := run_inv (tr := tr) (M := M) hB hM is 32
    (fun r k hk => av0_inv (Nat.mod_lt r (by decide)) (ht0 _ (Nat.mod_lt r (by decide)))) (fun _ h => absurd h List.not_mem_nil) ht h1
  refine WP.mono (srun_ok hc is (srel0 P l h s₀) h4) fun s hs => ⟨_, hs, fun k hk => ?_⟩
  obtain ⟨a, b⟩ := chkW_ok hB hR hlo hhi h2 h5 hs h3 hk
  exact ⟨⟨_, a⟩, b⟩

end

end VG.Proof.Fe48.X86_64
