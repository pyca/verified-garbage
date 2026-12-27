module

public import VerifiedGarbage.Proof.Fe48.X86_64.FldL
public import VerifiedGarbage.Proof.Fe48.X86_64.LimbLoopN
public import VerifiedGarbage.Impl.Fe48.X86_64.P521K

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
open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG.Proof.Bignum.X86_64.Ifma (qv)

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
  refine WP.mono hw fun s hs => ⟨⟨σ, hs⟩, ?_⟩
  have h4 := chkS_ok h3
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


/-! ### Registers kept -/

section
open VG.SymRun (exec Tree)
open VG.Proof.Bignum.X86_64.Ifma (vi vi_lt vi_vreg qv)

/-- Whether a term is register `r` as it was. -/
def isRegT (r : Nat) : T → Bool
  | .reg r' => Nat.beq r r'
  | _ => false

/-- The registers `Kr` hold what they held before. -/
noncomputable def keepB (Kr : List Nat) (t : Tree AV) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun r _ ih => bif t.get r (fun v => isRegT r v.t) then ih else false) Kr

/-- `checkW`, and the registers `Kr` kept. -/
noncomputable def checkWK (P : Par) (M : Nat) (l h : Nat → Int) (neg : LF) (W R : List Nat) (lo hi : Nat → Nat) (Kr : List Nat)
    (is : List Instr) : Option Unit :=
  SymRun.run AV.seq (actA P M) (num 32 is) (Tree.ofFn 5 fun r => av0 l h (r % 32)) [] fun t _ =>
    bif keepB Kr t then chkW M neg W R lo hi t else none

theorem keepB_ok {t : Tree AV} {g : Nat → AV} {Kr : List Nat} (h2 : t.Holds 5 g) (hK : ∀ r ∈ Kr, r < 32)
    (h : keepB Kr t = true) : ∀ r ∈ Kr, (g r).t = .reg r := by
  induction Kr with
  | nil => intro _ h; cases h
  | cons r Kr ih =>
    have h' : (bif t.get r (fun v => isRegT r v.t) then keepB Kr t else false) = true := h
    have hr : r < 2 ^ 5 := by have := hK r List.mem_cons_self; omega
    rw [SymRun.Tree.get_eq 5 h2 hr] at h'
    cases c : isRegT r (g r).t with
    | false => rw [c] at h'; cases h'
    | true =>
      rw [c] at h'
      intro r' hr'
      rcases List.mem_cons.1 hr' with rfl | hr'
      · revert c
        cases (g r').t with
        | reg q => intro c; rw [Nat.eq_of_beq_eq_true c]
        | _ => intro c; cases c
      · exact ih (fun r h => hK r (List.mem_cons_of_mem _ h)) h' r' hr'

/-- What a checked block does, and the registers `Kr` kept. -/
theorem checkWK_wp {P : Par} {M : Nat} (hM : 1 ≤ M) {l h : Nat → Int} {neg : LF} {W R : List Nat} {lo hi : Nat → Nat}
    {Kr : List Nat} {is : List Instr} {s₀ : State} (hc : Ctx P s₀) (hB : EnvOK s₀ (bnds l h)) (hR : ∀ r ∈ R, r < 32)
    (hK : ∀ r ∈ Kr, r < 32) (hlo : ∀ r ∈ R, ivO - 2 ^ 63 ≤ lo r) (hhi : ∀ r ∈ R, hi r < ivO + 2 ^ 63)
    (e : checkWK P M l h neg W R lo hi Kr is = some ()) :
    WP isa (.block is) s₀ fun s => ∃ σ, SRel P σ s₀ s ∧ (∀ k, k < 4 →
      (∃ V, (M : Int) ∣ sumL W (fun r => (envOf s).v r k) R + ev (val (fun i => (envOf s₀).v i k) V) neg) ∧
      ∀ r ∈ R, (lo r : Int) - ivO ≤ (envOf s).v r k ∧ (envOf s).v r k ≤ (hi r : Int) - ivO) ∧
      ∀ r ∈ Kr, ∀ k < 4, (envOf s).v r k = (envOf s₀).v r k := by
  obtain ⟨g, st, t, h1, h2, h3⟩ := SymRun.run_sound AV.seq_eq (actA_below P M) (num 32 is) (SymRun.Tree.holds_ofFn 5 fun r => av0 l h (r % 32)) e
  obtain ⟨tr, ht, ht0⟩ := tr_exists P M is 32 .reg (fun r => av0 l h (r % 32)) []
  obtain ⟨h4, h5, -⟩ := run_inv (tr := tr) (M := M) hB hM is 32
    (fun r k hk => av0_inv (Nat.mod_lt r (by decide)) (ht0 _ (Nat.mod_lt r (by decide)))) (fun _ h => absurd h List.not_mem_nil) ht h1
  cases hk : keepB Kr t with
  | false => rw [hk] at h3; cases h3
  | true =>
    rw [hk] at h3
    have hg := keepB_ok h2 hK hk
    refine WP.mono (srun_ok hc is (srel0 P l h s₀) h4) fun s hs => ⟨_, hs, fun k hk => ?_, fun r hr k hk => ?_⟩
    · obtain ⟨a, b⟩ := chkW_ok hB hR hlo hhi h2 h5 hs h3 hk
      exact ⟨⟨_, a⟩, b⟩
    · have hr' := hK r hr
      show (qv s (VG.Impl.Rsa.X86_64.CrtIfma.vreg r) k).toInt = (qv s₀ (VG.Impl.Rsa.X86_64.CrtIfma.vreg r) k).toInt
      rw [hs.reg _ k hk, vi_vreg r hr']
      show ((g r).t.eval s₀ k).toInt = _
      rw [hg r hr]
      rfl

end


/-! ## Blocks with bounds on each register -/

/-- Bounds of the first `N` registers. -/
def bdW (N : Nat) (f : Nat → Int) (d : Int) (r : Nat) : Int := bif Nat.blt r N then f r else d

/-- The limbs of register `r` are within `[l r, h r]`, for the first `N`. -/
def WithinW (N : Nat) (l h : Nat → Int) (s : State) : Prop := ∀ r < N, ∀ k < 4, l r ≤ (envOf s).v r k ∧ (envOf s).v r k ≤ h r

theorem WithinW.env {N : Nat} {l h : Nat → Int} {s : State} (hw : WithinW N l h s) :
    EnvOK s (bnds (bdW N l (-2 ^ 63)) (bdW N h (2 ^ 63 - 1))) := by
  refine ⟨fun r k hk => ?_, fun b d k hk => ?_⟩
  · show bdW N l _ r ≤ _ ∧ _ ≤ bdW N h _ r
    unfold bdW
    cases hb : Nat.blt r N with
    | true => exact hw r (Nat.blt_eq.mp hb) k hk
    | false =>
      show (-2 ^ 63 : Int) ≤ (qv s (VG.Impl.Rsa.X86_64.CrtIfma.vreg r) k).toInt ∧ (qv s (VG.Impl.Rsa.X86_64.CrtIfma.vreg r) k).toInt ≤ 2 ^ 63 - 1
      generalize qv s (VG.Impl.Rsa.X86_64.CrtIfma.vreg r) k = v
      have := BitVec.toInt_lt (x := v); have := BitVec.le_toInt (x := v)
      omega
  · show (-2 ^ 64 : Int) ≤ (envOf s).m b d k ∧ (envOf s).m b d k ≤ 2 ^ 64
    simp only [envOf]
    split
    · have := (s.mem.readW (s.gpr b + BitVec.ofNat 64 (d + 8 * k)) 64).isLt; omega
    · generalize s.mem.readW (s.gpr b + BitVec.ofNat 64 (d + 8 * k)) 64 = v
      have := BitVec.toInt_lt (x := v); have := BitVec.le_toInt (x := v)
      omega

theorem rg_ltW {o n : Nat} (ho : o + n ≤ 32) : ∀ r ∈ rg o n, r < 32 := by
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
  have := List.mem_range.1 hj
  show o + j < 32; omega

theorem mem_rg {o j n : Nat} (hj : j < n) : o + j ∈ rg o n := List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩

/-- A checked block's result is the number in the registers from `o` of before, each register within its bounds. -/
theorem carry_okW {m : Nat} [NeZero m] {P : Par} {n N o : Nat} {l h : Nat → Int} {L H : Nat → Nat} {is : List Instr} {s₀ : State}
    (hc : Ctx P s₀) (hw : WithinW N l h s₀) (ho : o + n ≤ 32) (hL : ∀ r ∈ rg o n, ivO - 2 ^ 63 ≤ L r)
    (hH : ∀ r ∈ rg o n, H r < ivO + 2 ^ 63)
    (e : checkW P m (bdW N l (-2 ^ 63)) (bdW N h (2 ^ 63 - 1)) (linR (m - 1) (wds n) (rg o n)) (wds n) (rg o n) L H is = some ()) :
    WP isa (.block is) s₀ fun s => Vs P s₀ s ∧ ∀ k < 4, ofI m (nR n s o k) = ofI m (nR n s₀ o k) ∧
      ∀ j < n, (L (o + j) : Int) - ivO ≤ (envOf s).v (o + j) k ∧ (envOf s).v (o + j) k ≤ (H (o + j) : Int) - ivO := by
  have hr := rg_ltW ho
  refine WP.mono (checkW_wp (Nat.pos_of_ne_zero (NeZero.ne m)) hc hw.env hr hL hH e) fun s ⟨σ, hs, h⟩ => ⟨hs.vs hc.small, fun k hk => ?_⟩
  obtain ⟨⟨V, h1⟩, h2⟩ := h k hk
  rw [linR_ok _ hr, sumL_rg, sumL_rg] at h1
  exact ⟨ofI_dvd h1, fun j hj => h2 (o + j) (mem_rg hj)⟩

/-- `carry_okW`, and the registers `Kr` kept. -/
theorem carry_okWK {m : Nat} [NeZero m] {P : Par} {n N o : Nat} {l h : Nat → Int} {L H : Nat → Nat} {Kr : List Nat} {is : List Instr}
    {s₀ : State} (hc : Ctx P s₀) (hw : WithinW N l h s₀) (ho : o + n ≤ 32) (hK : ∀ r ∈ Kr, r < 32)
    (hL : ∀ r ∈ rg o n, ivO - 2 ^ 63 ≤ L r) (hH : ∀ r ∈ rg o n, H r < ivO + 2 ^ 63)
    (e : checkWK P m (bdW N l (-2 ^ 63)) (bdW N h (2 ^ 63 - 1)) (linR (m - 1) (wds n) (rg o n)) (wds n) (rg o n) L H Kr is = some ()) :
    WP isa (.block is) s₀ fun s => Vs P s₀ s ∧ (∀ k < 4, ofI m (nR n s o k) = ofI m (nR n s₀ o k) ∧
      ∀ j < n, (L (o + j) : Int) - ivO ≤ (envOf s).v (o + j) k ∧ (envOf s).v (o + j) k ≤ (H (o + j) : Int) - ivO) ∧
      ∀ r ∈ Kr, ∀ k < 4, (envOf s).v r k = (envOf s₀).v r k := by
  have hr := rg_ltW ho
  refine WP.mono (checkWK_wp (Nat.pos_of_ne_zero (NeZero.ne m)) hc hw.env hr hK hL hH e) fun s ⟨σ, hs, h, hk'⟩ =>
    ⟨hs.vs hc.small, fun k hk => ?_, hk'⟩
  obtain ⟨⟨V, h1⟩, h2⟩ := h k hk
  rw [linR_ok _ hr, sumL_rg, sumL_rg] at h1
  exact ⟨ofI_dvd h1, fun j hj => h2 (o + j) (mem_rg hj)⟩

/-- A checked block's result is the product of the numbers in the registers from `0` and `o`, each register within its bounds. -/
theorem prod_okW {m : Nat} [NeZero m] {P : Par} {n N o : Nat} {l h : Nat → Int} {L H : Nat → Nat} {is : List Instr} {s₀ : State}
    (hc : Ctx P s₀) (hw : WithinW N l h s₀) (ho : o + n ≤ 32) (hn : n ≤ 32) (hL : ∀ r ∈ rg 0 n, ivO - 2 ^ 63 ≤ L r)
    (hH : ∀ r ∈ rg 0 n, H r < ivO + 2 ^ 63)
    (e : checkW P m (bdW N l (-2 ^ 63)) (bdW N h (2 ^ 63 - 1)) (mulR (m - 1) (wds n) (wds n) (rg 0 n) (rg o n)) (wds n) (rg 0 n)
      L H is = some ()) :
    WP isa (.block is) s₀ fun s => Vs P s₀ s ∧ ∀ k < 4, ofI m (nR n s 0 k) = ofI m (nR n s₀ 0 k) * ofI m (nR n s₀ o k) ∧
      ∀ j < n, (L (0 + j) : Int) - ivO ≤ (envOf s).v (0 + j) k ∧ (envOf s).v (0 + j) k ≤ (H (0 + j) : Int) - ivO := by
  have h0 := rg_ltW (o := 0) (n := n) (by omega)
  refine WP.mono (checkW_wp (Nat.pos_of_ne_zero (NeZero.ne m)) hc hw.env h0 hL hH e) fun s ⟨σ, hs, h⟩ => ⟨hs.vs hc.small, fun k hk => ?_⟩
  obtain ⟨⟨V, h1⟩, h2⟩ := h k hk
  rw [mulR_ok _ (rg_ltW ho) h0, sumL_rg, sumL_rg, sumL_rg] at h1
  exact ⟨(ofI_dvd h1).trans (ofI_mul _ _), fun j hj => h2 (0 + j) (mem_rg hj)⟩

/-- The first `c` elements are a product's factors, four from place 0 within `YA` units and then four from place `yb` within
`YB`, none negative, and the others are in slots, none in the parts `zs`. -/
structure ArgsW (al n yb : Nat) (YA YB : Int) (zs : List (Nat × Nat)) (c : Nat) (K : List EntS) : Prop where
  len : c ≤ K.length
  reg : ∀ i < c, (K.getD i .zero).b = (if i < 4 then 0 else yb) ∧ (K.getD i .zero).k = i % 4 ∧
    (K.getD i .zero).hi ≤ (if i < 4 then YA else YB) ∧ (K.getD i .zero).lo ≤ 0
  slot : ∀ a ∈ K.drop c, Slot al n zs a.ent

instance (al n yb : Nat) (YA YB : Int) (zs : List (Nat × Nat)) (c : Nat) (K : List EntS) : Decidable (ArgsW al n yb YA YB zs c K) :=
  decidable_of_iff (c ≤ K.length ∧ (∀ i < c, (K.getD i .zero).b = (if i < 4 then 0 else yb) ∧ (K.getD i .zero).k = i % 4 ∧
    (K.getD i .zero).hi ≤ (if i < 4 then YA else YB) ∧ (K.getD i .zero).lo ≤ 0) ∧ ∀ a ∈ K.drop c, Slot al n zs a.ent)
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

/-- Four elements in the registers from 0, in `[0, Y]` units. -/
def oneW (Y : Int) : List EntS := [⟨0, 0, Y, 0⟩, ⟨0, 1, Y, 0⟩, ⟨0, 2, Y, 0⟩, ⟨0, 3, Y, 0⟩]

theorem holds_prodW {m : Nat} [NeZero m] {P : Par} {U : Nat → Nat} {n yb : Nat} {YA YB Y : Int} {c : Nat} {zs : List (Nat × Nat)}
    {s₀ s : State} {K : List EntS} {x : Nat → Fin m} {y : Nat → Fin m} (hv : Vs { P with zs } s₀ s) (hA : ArgsW P.al n yb YA YB zs c K)
    (hH : HoldsW U P.al n s₀ K x) (h4 : ∀ k < 4, HdW U P.al n s ⟨0, k, Y, 0⟩ (y k)) :
    HoldsW U P.al n s (oneW Y ++ K.drop c) fun i => if i < 4 then y i else x (i - 4 + c) := by
  intro i hi
  by_cases h : i < 4
  · simp only [h, ite_true]
    have := h4 i h
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals exact this
  · simp only [h, ite_false]
    have hi' : i - 4 + c < K.length := by
      simp only [List.length_append, List.length_drop, oneW, List.length_cons, List.length_nil] at hi; have := hA.len; omega
    have e : (oneW Y ++ K.drop c).getD i .zero = K.getD (i - 4 + c) .zero := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by show 4 ≤ i; omega), List.getElem?_drop, List.getD_eq_getElem?_getD, Nat.add_comm c]
      rfl
    rw [e]
    refine HdW.keep hv (hA.slot _ ?_) (hH _ hi')
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, List.mem_drop_iff_getElem]
    exact ⟨i - 4, by omega, by congr 1; omega⟩

/-- The carries and products of four elements of `n` limbs, whose second factors are at place `yb`: a carry's inputs within `Yc`
units, a product's first factors within `Ya` units (`Yc` where the product carries them first, `ca`) and second within `Yb` (`Yc`
where `cb`), none negative, and results in `[0, Yo]` units, with code `car` and `ml ca cb` whose own slots are in the parts `zs`
of the working space. -/
structure ProdsW (P : Par) (m n yb : Nat) (U : Nat → Nat) (Ya Yb Yc Yo : Int) [NeZero m] (zs : List (Nat × Nat)) (car : Prog isa)
    (ml : Bool → Bool → Prog isa) : Prop where
  cst : 4 ≤ P.cst.length
  car_ok {s₀ : State} (hc : Ctx P s₀) {K : List EntS} {x : Nat → Fin m} (hA : ArgsW P.al n yb Yc Yc zs 4 K) (hH : HoldsW U P.al n s₀ K x) :
    WP isa car s₀ fun s => Vs P s₀ s ∧ HoldsW U P.al n s (oneW Yo ++ K.drop 4) fun i => if i < 4 then x i else x (i - 4 + 4)
  mul_ok (ca cb : Bool) {s₀ : State} (hc : Ctx P s₀) {K : List EntS} {x : Nat → Fin m}
    (hA : ArgsW P.al n yb (if ca then Yc else Ya) (if cb then Yc else Yb) zs 8 K) (hH : HoldsW U P.al n s₀ K x) :
    WP isa (ml ca cb) s₀ fun s => Vs P s₀ s ∧ HoldsW U P.al n s (oneW Yo ++ K.drop 8) fun i => if i < 4 then x i * x (4 + i) else x (i - 4 + 8)

/-! ## Programs of blocks over 11 limbs -/

/-- What a product block does: carry four elements, or multiply eight, carrying the first or second four first. -/
inductive PK where
  | car
  | mul (ca cb : Bool)

/-- One factor only. -/
def PK.sq : PK → Bool
  | .car => true
  | .mul .. => false

def PK.c (k : PK) : Nat := cOf k.sq

def PK.ya (Ya Yc : Int) : PK → Int
  | .car => Yc
  | .mul ca _ => if ca then Yc else Ya

def PK.yb (Yb Yc : Int) : PK → Int
  | .car => Yc
  | .mul _ cb => if cb then Yc else Yb

def PK.code (car : Prog isa) (ml : Bool → Bool → Prog isa) : PK → Prog isa
  | .car => car
  | .mul ca cb => ml ca cb

/-- What it does to the values, as `Pts.lean`'s blocks. -/
def PK.blks : PK → List Blk
  | .car => []
  | .mul .. => [.mul]

open VG.Impl.Fe48.X86_64.P521K (ldA11 ldB11 stR11 stS11)

/-- Blocks: straight-line under masks, loops over the 11 limbs, carries and products through slots (the factors at bytes
`a` and `b`, or in registers where `a` is 0; the result to byte `o`, or left in registers where it is 0). -/
inductive BlkW where
  | lin (o : List Out) (m6 m7 : Nat) (is : List Instr)
  | loop (o : List Out) (m6 m7 : Nat) (body : List Instr)
  | prod (k : PK) (a b o : Nat)
  | sum (o : List Out) (a b d : Nat) (mid : List Instr)

/-- The code of a sum through slots, with its call inlined. -/
def sumCW (a b d : Nat) (mid : List Instr) : Prog isa :=
  .seq (.block (leaL [(.r8, a), (.r9, b), (.rdx, d)])) (.block (ldA11 ++ (ldB11 ++ (mid ++ stS11))))

/-- A sum's code, rebased. -/
def sumRW (a b d : Nat) (mid : List Instr) : List Instr :=
  ldA11.map (rbI (a : Int)) ++ (ldB11.map (rbI (b : Int)) ++ (mid.map (rbI 0) ++ stS11.map (rbI (d : Int))))

/-- The code of a carry or product through slots, with the calls inlined. -/
def prodCW (car : Prog isa) (ml : Bool → Bool → Prog isa) (k : PK) (a b o : Nat) : Prog isa :=
  if a = 0 ∧ o = 0 then k.code car ml else
    .seq (.block (leaL (prodLeas k.sq a b o)))
      (.seq (.block (if a = 0 then [] else ldA11 ++ (if k.sq then [] else ldB11)))
        (.seq (k.code car ml) (.block (if o = 0 then [] else stR11))))

def BlkW.prog (car : Prog isa) (ml : Bool → Bool → Prog isa) : BlkW → Prog isa
  | .lin _ m6 m7 is => .block (kpre m6 m7 ++ is)
  | .loop _ m6 m7 body => .seq (.block (kpre m6 m7 ++ [.lea .r11 (at_ .rdi 0), .mov32 .rcx (.imm 11)])) (limbLoop body)
  | .prod k a b o => prodCW car ml k a b o
  | .sum _ a b d mid => sumCW a b d mid

/-- A product's factors into place 0 (and 11), the other elements where they are. -/
def ldOutsW (c : Nat) (K : List EntS) : List Out :=
  cpOuts (fun i => if i < c then (if i < 4 then 0 else 11, i % 4) else ((K.getD i .zero).b, (K.getD i .zero).k)) (max c K.length)

/-- The loads, rebased. -/
def ldRW (s : Bool) (a b : Nat) : List Instr :=
  ldA11.map (rbI (a : Int)) ++ (if s then [] else ldB11.map (rbI (b : Int)))

/-- The elements after a product's loads. -/
def prodK1W (k : PK) (a : Nat) (K : List EntS) : List EntS := if a = 0 then K else outKS K (ldOutsW k.c K)

/-- The elements after a product. -/
def prodK2W (Yo : Int) (k : PK) (a : Nat) (K : List EntS) : List EntS := oneW Yo ++ (prodK1W k a K).drop k.c

def BlkW.ents (Yo : Int) (K : List EntS) : BlkW → List EntS
  | .lin o .. | .loop o .. | .sum o .. => outKS K o
  | .prod k a _ o => if o = 0 then prodK2W Yo k a K else outKS (prodK2W Yo k a K) (stOuts (o / 32 + 32) (prodK2W Yo k a K))

/-- What a block computes, as `Pts.lean`'s blocks. -/
def BlkW.blks : BlkW → List Blk
  | .lin o .. | .loop o .. | .sum o .. => [.lin o []]
  | .prod k .. => k.blks

/-- The checks of a block. -/
def BlkW.Ok (P : Par) (Ya Yb Yc Yo : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) : BlkW → Prop
  | .lin o m6 m7 is => linChkSK P (kmL m6 m7) 11 X K o is = some ()
  | .loop o m6 m7 body => body.all (safeI .r11) = true ∧ linChkSK P (kmL m6 m7) 11 X K o (unrollN 11 body) = some ()
  | .prod k a b o => (a ≠ 0 → linChkS P 11 X K (ldOutsW k.c K) (ldRW k.sq a b) = some ()) ∧
      ArgsW P.al 11 11 (k.ya Ya Yc) (k.yb Yb Yc) zs k.c (prodK1W k a K) ∧
      (o ≠ 0 → linChkS P 11 X (prodK2W Yo k a K) (stOuts (o / 32 + 32) (prodK2W Yo k a K)) (stR11.map (rbI (o : Int))) = some ())
  | .sum o a b d mid => mid.all (safeI .rdi) = true ∧ linChkS P 11 X K o (sumRW a b d mid) = some ()

def seqCW (car : Prog isa) (ml : Bool → Bool → Prog isa) : List BlkW → Prog isa
  | [] => .block []
  | [b] => b.prog car ml
  | b :: l => .seq (b.prog car ml) (seqCW car ml l)

def seqKW (Yo : Int) (K : List EntS) : List BlkW → List EntS
  | [] => K
  | b :: l => seqKW Yo (b.ents Yo K) l

def SeqOkW (P : Par) (Ya Yb Yc Yo : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) : List BlkW → Prop
  | [] => True
  | b :: l => b.Ok P Ya Yb Yc Yo X zs K ∧ SeqOkW P Ya Yb Yc Yo X zs (b.ents Yo K) l

/-- From the elements `K` the blocks can run, and give the elements `K'`. -/
structure RunW (P : Par) (Ya Yb Yc Yo : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) (l : List BlkW) (K' : List EntS) :
    Prop where
  ok : SeqOkW P Ya Yb Yc Yo X zs K l
  le : LeKS (seqKW Yo K l) K'

/-- Whether the checks of a block of the elements `K` hold, and `k` of those after it. -/
noncomputable def BlkW.okF (P : Par) (Ya Yb Yc Yo : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) (b : BlkW)
    (k : List EntS → Bool) : Bool :=
  BlkW.rec (fun o m6 m7 is => Option.rec false (fun _ => outF K o k) (linChkSK P (kmL m6 m7) 11 X K o is))
    (fun o m6 m7 body => bif body.all (safeI .r11) then
      Option.rec false (fun _ => outF K o k) (linChkSK P (kmL m6 m7) 11 X K o (unrollN 11 body)) else false)
    (fun j a b o => prodF P 11 X j.c 11 (oneW Yo) (fun K => decide (ArgsW P.al 11 11 (j.ya Ya Yc) (j.yb Yb Yc) zs j.c K)) a o (ldRW j.sq a b)
      (stR11.map (rbI (o : Int))) K k)
    (fun o a b d mid => bif mid.all (safeI .rdi) then
      Option.rec false (fun _ => outF K o k) (linChkS P 11 X K o (sumRW a b d mid)) else false) b

theorem BlkW.okF_iff {P : Par} {Ya Yb Yc Yo : Int} {X : Nat} {zs : List (Nat × Nat)} {K : List EntS} {k : List EntS → Bool} :
    ∀ {b : BlkW}, b.okF P Ya Yb Yc Yo X zs K k = true ↔ b.Ok P Ya Yb Yc Yo X zs K ∧ k (b.ents Yo K) = true
  | .lin o m6 m7 is => by
    show (Option.rec false (fun _ => outF K o k) (linChkSK P (kmL m6 m7) 11 X K o is) : Bool) = true ↔ _
    rw [outF_eq]; exact okF_lin
  | .loop o m6 m7 body => by
    show (bif body.all (safeI .r11) then
      (Option.rec false (fun _ => outF K o k) (linChkSK P (kmL m6 m7) 11 X K o (unrollN 11 body)) : Bool) else false) = true ↔ _
    rw [outF_eq]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h₁, h₂⟩ := bif_true h
      exact ⟨⟨h₁, (okF_lin.1 h₂).1⟩, (okF_lin.1 h₂).2⟩
    · rw [h.1.1]; exact okF_lin.2 ⟨h.1.2, h.2⟩
  | .prod .. => (prodF_iff rfl rfl).trans (and_congr_left' (and_congr_right' (and_congr_left' decide_eq_true_iff)))
  | .sum o a b d mid => by
    show (bif mid.all (safeI .rdi) then
      (Option.rec false (fun _ => outF K o k) (linChkS P 11 X K o (sumRW a b d mid)) : Bool) else false) = true ↔ _
    rw [outF_eq]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h₁, h₂⟩ := bif_true h
      exact ⟨⟨h₁, (okF_lin.1 h₂).1⟩, (okF_lin.1 h₂).2⟩
    · rw [h.1.1]; exact okF_lin.2 ⟨h.1.2, h.2⟩

/-- The checks of a program, as `runB`. -/
noncomputable def runBW (P : Par) (Ya Yb Yc Yo : Int) (X : Nat) (zs : List (Nat × Nat)) (K' : List EntS) (l : List BlkW) :
    List EntS → Bool :=
  List.rec (motive := fun _ => List EntS → Bool) (fun K => decide (LeKS K K')) (fun b _ ih K => b.okF P Ya Yb Yc Yo X zs K ih) l

theorem runBW_iff {P : Par} {Ya Yb Yc Yo : Int} {X : Nat} {zs : List (Nat × Nat)} {K' : List EntS} : ∀ {l : List BlkW} {K : List EntS},
    runBW P Ya Yb Yc Yo X zs K' l K = true ↔ RunW P Ya Yb Yc Yo X zs K l K'
  | [], _ => ⟨fun h => ⟨trivial, of_decide_eq_true h⟩, fun h => decide_eq_true h.le⟩
  | _ :: l, _ => (BlkW.okF_iff (k := runBW P Ya Yb Yc Yo X zs K' l)).trans
    ⟨fun h => ⟨⟨h.1, (runBW_iff.1 h.2).ok⟩, (runBW_iff.1 h.2).le⟩, fun h => ⟨h.ok.1, runBW_iff.2 ⟨h.ok.2, h.le⟩⟩⟩

noncomputable instance (P : Par) (Ya Yb Yc Yo : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) (l : List BlkW)
    (K' : List EntS) : Decidable (RunW P Ya Yb Yc Yo X zs K l K') :=
  decidable_of_iff (runBW P Ya Yb Yc Yo X zs K' l K = true) runBW_iff

theorem seqX_append {m : Nat} [NeZero m] (x : Nat → Fin m) : ∀ (a b : List Blk), seqX x (a ++ b) = seqX (seqX x a) b
  | [], _ => rfl
  | c :: a, b => seqX_append (c.val x) a b

theorem ldA11_safe : ldA11.all (safeI .r8) = true := by decide
theorem ldB11_safe : ldB11.all (safeI .r9) = true := by decide
theorem stR11_safe : stR11.all (safeI .rdx) = true := by decide
theorem stS11_safe : stS11.all (safeI .rdx) = true := by decide

section
variable {m : Nat} [NeZero m] {U : Nat → Nat} {P : Par} {Ya Yb Yc Yo : Int} {X : Nat} {zs : List (Nat × Nat)}
  {car : Prog isa} {ml : Bool → Bool → Prog isa}

theorem HoldsW.lt {al n : Nat} {s u : State} {K : List EntS} {x : Nat → Fin m} (h : HoldsW U al n s K x)
    (hl : Lt s u) : HoldsW U al n u K x := by
  intro i hi
  have H := h i hi
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [pl_lt hl]; exact H.bd j hj
  · rw [← H.val]
    exact congrArg _ (congrArg (numL · n) (funext fun j => pl_lt hl _ _))

/-- Copies do not change the elements' values. -/
theorem HoldsW.cp {al n : Nat} {s : State} {K : List EntS} {x : Nat → Fin m} {f : Nat → Nat × Nat}
    {len : Nat} (h : HoldsW U al n s (outKS K (cpOuts f len)) (outX x (cpOuts f len))) :
    HoldsW U al n s (outKS K (cpOuts f len)) x :=
  h.congr fun i hi => by
    rw [outKS_length, cpOuts_length] at hi
    exact cpOuts_val x f hi

variable (hX : ∀ j < 11, X * U j < 2 ^ 63) (hal : P.al < 32)
include hX hal

/-- A product's loads. -/
theorem ld_okW {s : Bool} {c a b : Nat} (hcs : c = cOf s) {s₁ : State} (hc : Ctx P s₁) {K : List EntS}
    {x : Nat → Fin m} (hH : HoldsW U P.al 11 s₁ K x)
    (hk : a ≠ 0 → linChkS P 11 X K (ldOutsW c K) (ldRW s a b) = some ())
    (h8 : a ≠ 0 → s₁.gpr .r8 = s₁.gpr .rdi + BitVec.ofInt 64 (a : Int))
    (h9 : a ≠ 0 → s = false → s₁.gpr .r9 = s₁.gpr .rdi + BitVec.ofInt 64 (b : Int)) :
    WP isa (.block (if a = 0 then [] else ldA11 ++ (if s then [] else ldB11))) s₁ fun t =>
      Vs P s₁ t ∧ Kp s₁ t ∧ HoldsW U P.al 11 t (if a = 0 then K else outKS K (ldOutsW c K)) x := by
  subst hcs
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte]
    exact WP.block_nil ⟨Vs.refl _ _, Kp.refl _, hH⟩
  simp only [ha, ↓reduceIte]
  have hw := lin_okW hX hal hc hH (hk ha)
  have post : ∀ t, ((∃ σ, SRel P σ s₁ t) ∧ HoldsW U P.al 11 t (outKS K (ldOutsW (cOf s) K)) (outX x (ldOutsW (cOf s) K))) →
      Kp s₁ t → Vs P s₁ t ∧ Kp s₁ t ∧ HoldsW U P.al 11 t (outKS K (ldOutsW (cOf s) K)) x :=
    fun t ⟨⟨_, r⟩, H⟩ hp => ⟨r.vs hc.small, hp, HoldsW.cp H⟩
  cases s
  · simp only [ldRW, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    rw [WP.block_append_iff] at hw ⊢
    refine WP.mono (block_rb_kp ldA11_safe (h8 ha) hw) fun t ⟨hw', hp⟩ => ?_
    refine WP.mono (block_rb_kp ldB11_safe (by rw [hp.1]; exact h9 ha rfl) hw') fun t' ⟨hq, hp'⟩ =>
      post t' hq (hp.trans hp')
  · simp only [ldRW, ↓reduceIte, List.append_nil] at hw ⊢
    exact WP.mono (block_rb_kp ldA11_safe (h8 ha) hw) fun t ⟨hq, hp⟩ => post t hq hp

/-- A product's store. -/
theorem stL_okW {o : Nat} {s₂ : State} (hc : Ctx P s₂) {K : List EntS}
    {x : Nat → Fin m} (hH : HoldsW U P.al 11 s₂ K x)
    (hk : o ≠ 0 → linChkS P 11 X K (stOuts (o / 32 + 32) K) (stR11.map (rbI (o : Int))) = some ())
    (hd : o ≠ 0 → s₂.gpr .rdx = s₂.gpr .rdi + BitVec.ofInt 64 (o : Int)) :
    WP isa (.block (if o = 0 then [] else stR11)) s₂ fun t =>
      Vs P s₂ t ∧ Kp s₂ t ∧ HoldsW U P.al 11 t (if o = 0 then K else outKS K (stOuts (o / 32 + 32) K)) x := by
  by_cases ho : o = 0
  · simp only [ho, ↓reduceIte]
    exact WP.block_nil ⟨Vs.refl _ _, Kp.refl _, hH⟩
  simp only [ho, ↓reduceIte]
  exact WP.mono (block_rb_kp stR11_safe (hd ho) (lin_okW hX hal hc hH (hk ho))) fun t ⟨⟨⟨_, r⟩, H⟩, hp⟩ =>
    ⟨r.vs hc.small, hp, HoldsW.cp H⟩

end

section
variable {m : Nat} [NeZero m] {U : Nat → Nat} {P : Par} {Ya Yb Yc Yo : Int} {X : Nat} {zs : List (Nat × Nat)}
  {car : Prog isa} {ml : Bool → Bool → Prog isa}

/-- A product's core. -/
theorem core_okW (h : ProdsW P m 11 11 U Ya Yb Yc Yo zs car ml) {k : PK} {a : Nat} {t : State} (hc : Ctx P t) {K : List EntS}
    {x : Nat → Fin m} (hA : ArgsW P.al 11 11 (k.ya Ya Yc) (k.yb Yb Yc) zs k.c (prodK1W k a K))
    (hH : HoldsW U P.al 11 t (prodK1W k a K) x) :
    WP isa (k.code car ml) t fun u => Vs P t u ∧ HoldsW U P.al 11 u (prodK2W Yo k a K) (seqX x k.blks) := by
  cases k with
  | car =>
    refine WP.mono (h.car_ok hc hA hH) fun u ⟨v, H⟩ => ⟨v, H.congr fun i _ => ?_⟩
    show (if i < 4 then x i else x (i - 4 + 4)) = x i
    split <;> first | rfl | (congr 1; omega)
  | mul ca cb => exact h.mul_ok ca cb hc hA hH

variable (hp : ParL P) (hX : ∀ j < 11, X * U j < 2 ^ 63) (hal : P.al < 32)
include hp hX hal

/-- A carry or product through slots. -/
theorem prodW_ok (h : ProdsW P m 11 11 U Ya Yb Yc Yo zs car ml) {s₀ : State} (hc : Ctx P s₀) (hk₀ : KOk kFix s₀) {K : List EntS}
    {x : Nat → Fin m} (hH : HoldsW U P.al 11 s₀ K x) {k : PK} {a b o : Nat} (hb : (BlkW.prod k a b o).Ok P Ya Yb Yc Yo X zs K) :
    WP isa (prodCW car ml k a b o) s₀ fun t => VsL P s₀ t ∧ Ctx P t ∧ KOk kFix t ∧
      HoldsW U P.al 11 t ((BlkW.prod k a b o).ents Yo K) (seqX x k.blks) := by
  obtain ⟨hld, hA, hst⟩ := hb
  by_cases hz : a = 0 ∧ o = 0
  · obtain ⟨rfl, rfl⟩ := hz
    simp only [prodCW, and_self, ↓reduceIte]
    refine WP.mono (core_okW (x := x) h hc hA (by simp only [prodK1W, ↓reduceIte]; exact hH)) fun t ⟨v, H⟩ => ?_
    have V := v.vsL
    exact ⟨V, Ctx.vsL hp hc V, KOk.vsL hk₀ V, by simp only [BlkW.ents, ↓reduceIte]; exact H⟩
  simp only [prodCW, hz, ↓reduceIte]
  refine WP.seq (WP.mono (leaL_ok _ (prodLeas_nodup k.sq a b o) (prodLeas_rdi k.sq a b o) s₀) fun s₁ ⟨hl, hk, hg, hpl⟩ => ?_)
  have v₁ : VsL P s₀ s₁ := Lt.vsL (VsL.refl _ _) hl
    (fun r hr => hg r fun p hq e => by have := prodLeas_scr k.sq a b o p hq; rw [e, hr] at this; cases this)
    (fun k _ _ => by rw [hk])
  have c₁ := Ctx.vsL hp hc v₁
  have mem : ∀ {p : Reg × Nat}, p ∈ prodLeas k.sq a b o → s₁.gpr p.1 = s₁.gpr .rdi + BitVec.ofInt 64 (p.2 : Int) :=
    fun hq => by rw [hpl _ hq, v₁.rdi]
  have h8 : a ≠ 0 → s₁.gpr .r8 = s₁.gpr .rdi + BitVec.ofInt 64 (a : Int) := fun ha =>
    mem (p := (.r8, a)) (by simp only [prodLeas, ha, ↓reduceIte, List.mem_append, List.mem_singleton, true_or])
  have h9 : a ≠ 0 → k.sq = false → s₁.gpr .r9 = s₁.gpr .rdi + BitVec.ofInt 64 (b : Int) := fun ha hs =>
    mem (p := (.r9, b)) (by simp only [prodLeas, ha, hs, ↓reduceIte, List.mem_append, List.mem_singleton, true_or, or_true,
      or_false, Bool.false_eq_true])
  have hd : o ≠ 0 → s₁.gpr .rdx = s₁.gpr .rdi + BitVec.ofInt 64 (o : Int) := fun ho =>
    mem (p := (.rdx, o)) (by simp only [prodLeas, ho, ↓reduceIte, List.mem_append, List.mem_singleton, or_true])
  refine WP.seq (WP.mono (ld_okW hX hal rfl c₁ (hH.lt hl) hld h8 h9) fun t ⟨vt, kt, Ht⟩ => ?_)
  have ct := c₁.vs hp.cst vt
  refine WP.seq (WP.mono (core_okW (x := x) h ct hA Ht) fun t₂ ⟨v₂, H₂⟩ => ?_)
  have c₂ := ct.vs hp.cst v₂
  have hd' : o ≠ 0 → t₂.gpr .rdx = t₂.gpr .rdi + BitVec.ofInt 64 (o : Int) := fun ho => by
    rw [v₂.gpr, kt.1]; exact hd ho
  refine WP.mono (stL_okW hX hal c₂ H₂ hst hd') fun t₃ ⟨v₃, _, H₃⟩ => ?_
  have V := v₁.trans (vt.trans (v₂.trans v₃)).vsL
  exact ⟨V, Ctx.vsL hp hc V, KOk.vsL hk₀ V, H₃⟩

/-- A sum through slots. -/
theorem sumW_ok {s₀ : State} (hc : Ctx P s₀) (hk₀ : KOk kFix s₀) {K : List EntS} {x : Nat → Fin m}
    (hH : HoldsW U P.al 11 s₀ K x) {o : List Out} {a b d : Nat} {mid : List Instr} (hs : mid.all (safeI .rdi) = true)
    (hb : linChkS P 11 X K o (sumRW a b d mid) = some ()) :
    WP isa (sumCW a b d mid) s₀ fun t => VsL P s₀ t ∧ Ctx P t ∧ KOk kFix t ∧ HoldsW U P.al 11 t (outKS K o) (outX x o) := by
  refine WP.seq (WP.mono (leaL_ok [(.r8, a), (.r9, b), (.rdx, d)] (show [Reg.r8, .r9, .rdx].Nodup by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; decide) s₀) fun s₁ ⟨hl, hk, hg, hpl⟩ => ?_)
  have v₁ : VsL P s₀ s₁ := Lt.vsL (VsL.refl _ _) hl
    (fun r hr => hg r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; cases hr)))
    (fun k _ _ => by rw [hk])
  have c₁ := Ctx.vsL hp hc v₁
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ← v₁.rdi] at hpl
  obtain ⟨h8, h9, hd⟩ := hpl
  have hw := lin_okW hX hal c₁ (hH.lt hl) hb
  unfold sumRW at hw
  rw [WP.block_append_iff] at hw ⊢
  refine WP.mono (block_rb_kp ldA11_safe h8 hw) fun t₁ ⟨w₁, k₁⟩ => ?_
  rw [WP.block_append_iff] at w₁ ⊢
  refine WP.mono (block_rb_kp ldB11_safe (by rw [k₁.1]; exact h9) w₁) fun t₂ ⟨w₂, k₂⟩ => ?_
  rw [WP.block_append_iff] at w₂ ⊢
  refine WP.mono (block_rb_kp hs (by rw [show BitVec.ofInt 64 (0 : Int) = 0#64 by decide, BitVec.add_zero]) w₂) fun t₃ ⟨w₃, k₃⟩ => ?_
  refine WP.mono (block_rb_kp stS11_safe (by rw [k₃.1, k₂.1, k₁.1]; exact hd) w₃) fun t ⟨⟨⟨_, r⟩, H⟩, _⟩ => ?_
  have V := v₁.trans (r.vs c₁.small).vsL
  exact ⟨V, Ctx.vsL hp hc V, KOk.vsL hk₀ V, H⟩

/-- A straight-line block under its masks. -/
theorem linW_ok {s₀ : State} (hc : Ctx P s₀) (hk₀ : KOk kFix s₀) {K : List EntS} {x : Nat → Fin m}
    (hH : HoldsW U P.al 11 s₀ K x) {o : List Out} {m6 m7 : Nat} {is : List Instr} (hb : linChkSK P (kmL m6 m7) 11 X K o is = some ()) :
    WP isa (.block (kpre m6 m7 ++ is)) s₀ fun t => VsL P s₀ t ∧ Ctx P t ∧ KOk kFix t ∧ HoldsW U P.al 11 t (outKS K o) (outX x o) := by
  rw [WP.block_append_iff]
  refine kpre_ok hk₀ fun u hl hg hk hku => ?_
  have v₁ : VsL P s₀ u := Lt.vsL (VsL.refl _ _) hl (fun r hr => hg r (by rintro rfl; cases hr)) hk
  have c₁ := Ctx.vsL hp hc v₁
  refine WP.mono (lin_okWK hX hal c₁ hku (hH.lt hl) hb) fun t ⟨⟨_, r⟩, H⟩ => ?_
  have V := v₁.trans (r.vs c₁.small).vsL
  exact ⟨V, Ctx.vsL hp hc V, KOk.vsL hk₀ V, H⟩

/-- A loop over the 11 limbs. -/
theorem loopW_ok {s₀ : State} (hc : Ctx P s₀) (hk₀ : KOk kFix s₀) {K : List EntS} {x : Nat → Fin m}
    (hH : HoldsW U P.al 11 s₀ K x) {o : List Out} {m6 m7 : Nat} {body : List Instr} (hs : body.all (safeI .r11) = true)
    (hb : linChkSK P (kmL m6 m7) 11 X K o (unrollN 11 body) = some ()) :
    WP isa (.seq (.block (kpre m6 m7 ++ ([.lea .r11 (at_ .rdi 0), .mov32 .rcx (.imm 11)] : List Instr))) (limbLoop body)) s₀ fun t =>
      VsL P s₀ t ∧ Ctx P t ∧ KOk kFix t ∧ HoldsW U P.al 11 t (outKS K o) (outX x o) := by
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine kpre_ok hk₀ fun u hl hg hk hku => ?_
  have v₁ : VsL P s₀ u := Lt.vsL (VsL.refl _ _) hl (fun r hr => hg r (by rintro rfl; cases hr)) hk
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩⟩
  show WP isa (limbLoop body) ((u.setReg .r11 (u.ea (at_ .rdi 0))).setReg32 .rcx 11) _
  generalize hu₂ : (u.setReg .r11 (u.ea (at_ .rdi 0))).setReg32 .rcx 11 = u₂
  have g : ∀ r, r ≠ .r11 → r ≠ .rcx → u₂.gpr r = u.gpr r := fun r h1 h2 => by
    rw [← hu₂]; simp only [State.setReg32, State.setReg, h1, h2, ↓reduceIte]
  have hl₂ : Lt u u₂ := ⟨u₂.gpr, u.cf, u.zf, u.sf, u.of, u.kreg, by rw [← hu₂]; rfl, g .rdi (by decide) (by decide)⟩
  have h11 : u₂.gpr .r11 = u₂.gpr .rdi := by
    rw [g .rdi (by decide) (by decide), ← hu₂]
    simp only [State.setReg32, State.setReg, show Reg.r11 ≠ Reg.rcx by decide, ↓reduceIte, ea_atL, Int.natCast_zero,
      BitVec.ofInt_ofNat, BitVec.add_zero]
  have hcx : u₂.gpr .rcx = BitVec.ofNat 64 11 := by
    rw [← hu₂]; simp only [State.setReg32, State.setReg, ↓reduceIte]; decide
  have v₂ : VsL P s₀ u₂ := Lt.vsL v₁ hl₂ (fun r hr => g r (by rintro rfl; cases hr) (by rintro rfl; cases hr))
    (fun _ _ _ => by rw [← hu₂]; rfl)
  have c₂ := Ctx.vsL hp hc v₂
  have hk₂ : KOk (kmL m6 m7) u₂ := by rw [← hu₂]; exact hku
  refine WP.mono (limbLoopN_ok (by decide) (by decide) hs h11 hcx (lin_okWK hX hal c₂ hk₂ ((hH.lt hl).lt hl₂) hb))
    fun v ⟨t, ⟨⟨_, r⟩, Ht⟩, hgt, g', c, z, sg, of, hv, g11, gcx, gr⟩ => ?_
  have vt := (r.vs c₂.small).vsL
  have hl₃ : Lt t v := ⟨g', c, z, sg, of, t.kreg, hv, (gr .rdi (by decide) (by decide)).trans (congrFun hgt .rdi).symm⟩
  have V : VsL P s₀ v := Lt.vsL (v₂.trans vt) hl₃
    (fun r hr => by rw [hv]; exact (gr r (by rintro rfl; cases hr) (by rintro rfl; cases hr)).trans (congrFun hgt r).symm)
    (fun _ _ _ => by rw [hv]; rfl)
  exact ⟨V, Ctx.vsL hp hc V, KOk.vsL hk₀ V, Ht.lt hl₃⟩

/-- A block. -/
theorem blkW_ok (h : ProdsW P m 11 11 U Ya Yb Yc Yo zs car ml) {s₀ : State} (hc : Ctx P s₀) (hk₀ : KOk kFix s₀) {K : List EntS}
    {x : Nat → Fin m} (hH : HoldsW U P.al 11 s₀ K x) {b : BlkW} (hb : b.Ok P Ya Yb Yc Yo X zs K) :
    WP isa (b.prog car ml) s₀ fun t => VsL P s₀ t ∧ Ctx P t ∧ KOk kFix t ∧ HoldsW U P.al 11 t (b.ents Yo K) (seqX x b.blks) :=
  match b, hb with
  | .lin .., hb => linW_ok hp hX hal hc hk₀ hH hb
  | .loop .., hb => loopW_ok hp hX hal hc hk₀ hH hb.1 hb.2
  | .prod .., hb => prodW_ok hp hX hal h hc hk₀ hH hb
  | .sum .., hb => sumW_ok hp hX hal hc hk₀ hH hb.1 hb.2

theorem seq_okW (h : ProdsW P m 11 11 U Ya Yb Yc Yo zs car ml) : ∀ (l : List BlkW) {s₀ : State}, Ctx P s₀ → KOk kFix s₀ →
    ∀ {K : List EntS} {x : Nat → Fin m}, HoldsW U P.al 11 s₀ K x → SeqOkW P Ya Yb Yc Yo X zs K l →
    WP isa (seqCW car ml l) s₀ fun s => VsL P s₀ s ∧ Ctx P s ∧ KOk kFix s ∧ HoldsW U P.al 11 s (seqKW Yo K l) (seqX x (l.flatMap BlkW.blks))
  | [], _, hc, hk, _, _, hH, _ => WP.block_nil ⟨VsL.refl _ _, hc, hk, hH⟩
  | [b], _, hc, hk, _, x, hH, hl => by
    rw [List.flatMap_singleton]; exact blkW_ok hp hX hal h hc hk hH hl.1
  | a :: b :: l, _, hc, hk, _, x, hH, hl => by
    rw [List.flatMap_cons, seqX_append]
    exact WP.seq (WP.mono (blkW_ok hp hX hal h hc hk hH hl.1) fun _ ⟨v, c, k, H⟩ =>
      WP.mono (seq_okW h (b :: l) c k H hl.2) fun _ ⟨v', c', k', H'⟩ => ⟨v.trans v', c', k', H'⟩)

/-- What blocks do to the field elements. -/
theorem run_okW (h : ProdsW P m 11 11 U Ya Yb Yc Yo zs car ml) {l : List BlkW} {K K' : List EntS}
    (r : RunW P Ya Yb Yc Yo X zs K l K') {s₀ : State} (hc : Ctx P s₀) (hk : KOk kFix s₀) {x y : Nat → Fin m}
    (hH : HoldsW U P.al 11 s₀ K x) (hy : ∀ i < K'.length, seqX x (l.flatMap BlkW.blks) i = y i) :
    WP isa (seqCW car ml l) s₀ fun s => VsL P s₀ s ∧ Ctx P s ∧ KOk kFix s ∧ HoldsW U P.al 11 s K' y :=
  WP.mono (seq_okW hp hX hal h l hc hk hH r.ok) fun _ ⟨v, c, k, H⟩ => ⟨v, c, k, holds_leW H r.le hy⟩

end


/-! ## Elements kept and moved -/

section Keep
variable {m : Nat} [NeZero m] {U : Nat → Nat}

theorem numL_cg {f g : Nat → Int} {n : Nat} (h : ∀ j < n, f j = g j) : numL f n = numL g n :=
  sumL_congr fun r hr => h r (List.mem_range.1 hr)

theorem numL_sub (f g : Nat → Int) (n : Nat) : numL (fun j => f j - g j) n = numL f n - numL g n := by
  have h := sumL_lin f g (-1) (wds n) (List.range n)
  unfold numL
  rw [show (fun j => f j - g j) = fun r => f r + -1 * g r from funext fun _ => by omega, h]
  omega

/-- An element moved from `a` (in `s`) to `e` (in `u`), with bounds at least as wide. -/
theorem hdW_mv {al n : Nat} {s u : State} {a e : EntS} {x : Fin m}
    (h : ∀ j < n, pl al u (e.b + j) e.k = pl al s (a.b + j) a.k) (hhi : a.hi ≤ e.hi) (hlo : a.lo ≤ e.lo)
    (H : HdW U al n s a x) : HdW U al n u e x := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [h j hj]
    obtain ⟨l, r⟩ := H.bd j hj
    exact ⟨Int.le_trans (Int.neg_le_neg (Int.mul_le_mul_of_nonneg_right hlo (Int.natCast_nonneg _))) l,
      Int.le_trans r (Int.mul_le_mul_of_nonneg_right hhi (Int.natCast_nonneg _))⟩
  · rw [numL_cg h]; exact H.val

theorem HdW.keepL {P : Par} {n : Nat} {zs : List (Nat × Nat)} {s₀ s : State} {a : EntS} {x : Fin m}
    (h : VsL { P with zs } s₀ s) (ha : Slot P.al n zs a.ent) (H : HdW U P.al n s₀ a x) : HdW U P.al n s a x := by
  have e : ∀ j < n, pl P.al s (a.b + j) a.k = pl P.al s₀ (a.b + j) a.k := by
    intro j hj
    obtain ⟨h1, h2, hz, h3⟩ := ha
    have h1 : 32 ≤ a.b := h1
    have h3 : a.k < 4 := h3
    unfold pl leafP
    rw [show Nat.blt (a.b + j) 32 = false from Bool.eq_false_iff.mpr fun hb => by have := Nat.blt_eq.mp hb; omega]
    show (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (P.al + 32 * (a.b + j - 32) + 8 * a.k)) 64).toInt =
      (s₀.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (P.al + 32 * (a.b + j - 32) + 8 * a.k)) 64).toInt
    rw [h.rdi]
    congr 1
    refine Mem.readW_congr fun i hi => h.mem _ fun w hw => ?_
    have hz := hz w hw
    have h2 : P.al + 32 * (a.b + n - 32) ≤ 2 ^ 20 := h2
    rw [VG.Proof.Mont.ofs, BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by omega)]
    simp only [EntS.ent] at hz
    omega
  exact hdW_mv (fun j hj => e j hj) (Int.le_refl _) (Int.le_refl _) H

/-- Elements in slots outside the parts written are kept. -/
theorem HoldsW.keepL {P : Par} {n : Nat} {zs : List (Nat × Nat)} {s₀ s : State} {K : List EntS}
    {x : Nat → Fin m} (h : VsL { P with zs } s₀ s) (hK : ∀ a ∈ K, Slot P.al n zs a.ent) (H : HoldsW U P.al n s₀ K x) :
    HoldsW U P.al n s K x := fun i hi =>
  HdW.keepL h (hK _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi))
    (H i hi)

/-- Elements keep their values when the vector registers and the memory do. -/
theorem holdsW_vk {n : Nat} {s t : State} (hv : ∀ r k, (envOf t).v r k = (envOf s).v r k) (hm : t.mem = s.mem)
    (hd : t.gpr .rdi = s.gpr .rdi) {K : List EntS} {x : Nat → Fin m} (h : HoldsW U 0 n s K x) : HoldsW U 0 n t K x := by
  have e (q k : Nat) : pl 0 t q k = pl 0 s q k := by
    by_cases hq : q < 32
    · rw [pl_reg 0 t hq, pl_reg 0 s hq, hv]
    · rw [pl_slot rfl (by omega), pl_slot rfl (by omega), hm, hd]
  intro i hi
  exact hdW_mv (fun j _ => e _ _) (Int.le_refl _) (Int.le_refl _) (h i hi)

end Keep

end VG.Proof.Fe48.X86_64
