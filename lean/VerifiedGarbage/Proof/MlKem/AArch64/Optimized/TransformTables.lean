module

public import VerifiedGarbage.Impl.MlKem.AArch64.Ntt16.ReadonlyCalls
public import VerifiedGarbage.Proof.Framework.Covers
public import VerifiedGarbage.Proof.MlKem.AArch64.KeccakCall
public import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Arith
public import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Lit
public import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Trace
public import VerifiedGarbage.Proof.MlKem.Kpke16Contract
public import VerifiedGarbage.Proof.MlKem.Mem
public import VerifiedGarbage.Proof.MlKem.PolyContract
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.AArch64.HashProof
import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Proof.MlKem.Mem16Bytes
import VerifiedGarbage.Proof.Rc4.AArch64.Vec
meta import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Lit
meta import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Trace

/-!
# The NTT: its values, and its code

`fw F l` is the coefficients after `l` layers, of which the code computes exactly these halfwords
(`code_run`), whatever the order it computes them in. They represent the coefficients of the NTT
(`rep_fw`), within bounds that keep every sum in range.
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Ntt16.Forward

open VG VG.AArch64 VG.Impl.MlKem.AArch64.Ntt16 VG.Impl.MlKem.AArch64.Ntt16.Forward VG.Proof.MlKem.AArch64.Ntt16
open VG.Spec.MlKem (Poly Zq)

/-- Coefficient `i` after the first `l` layers, of the coefficients `F`. -/
def fw (F : Nat → BitVec 16) : Nat → Nat → BitVec 16
  | 0, i => F i
  | l + 1, i =>
    if i % (2 * (128 >>> l)) < 128 >>> l then
      fw F l i + red (fw F l (i + 128 >>> l)) (zB (2 ^ l + i / (2 * (128 >>> l)))) (tB (2 ^ l + i / (2 * (128 >>> l))))
    else
      fw F l (i - 128 >>> l) - red (fw F l i) (zB (2 ^ l + i / (2 * (128 >>> l)))) (tB (2 ^ l + i / (2 * (128 >>> l))))

/-- Value `256 l + i`: coefficient `i` after `l` layers, or its least residue at the end, for `l = 8`. -/
def value (F : Nat → BitVec 16) (n : Nat) : BitVec 16 :=
  if n / 256 ≤ 7 then fw F (n / 256) (n % 256) else canon (fw F 7 (n % 256))

/-- The values `u` and `v` are the inputs of a butterfly. -/
def pairOk (u v : Nat) : Bool :=
  let l := u / 256
  let i := u % 256
  Nat.blt l 7 && Nat.beq v (u + 128 >>> l) && Nat.blt (i % (2 * (128 >>> l))) (128 >>> l)

/-- `z` and `t` are the multiplier of the butterfly of `u`. -/
def mulOk (u z t : Nat) : Bool :=
  let l := u / 256
  let k := 2 ^ l + u % 256 / (2 * (128 >>> l))
  Nat.beq z (cen (Impl.MlKem.AArch64.Ntt16.zeta k)) && Nat.beq t (quo (Impl.MlKem.AArch64.Ntt16.zeta k))

/-- A butterfly. -/
def bfly (us vs zs ts : List Nat) : Bool := all3 (fun u v _ => pairOk u v) 8 us vs vs && all3 mulOk 8 us zs ts

def dir : Dir where
  add a b := match a, b with
    | .coef us, .prod vs zs ts => if bfly us vs zs ts then some (.coef (next 256 us)) else none
    | _, _ => none
  sub a b := match a, b with
    | .coef us, .prod vs zs ts => if bfly us vs zs ts then some (.coef (next 256 vs)) else none
    | _, _ => none
  prod ns zs ts := some (.prod ns zs ts)
  canon ns := if all3 (fun n _ _ => Nat.beq (n / 256) 7) 8 ns ns ns then some (.coef (next 256 ns)) else none

/-! ## The values -/

/-- What the lower output of a butterfly of layer `l` is. -/
theorem lower_facts {l i : Nat} (hl : l < 7) (hi : i % (2 * (128 >>> l)) < 128 >>> l) (h : i < 256) :
    i + 128 >>> l < 256 ∧ ¬ (i + 128 >>> l) % (2 * (128 >>> l)) < 128 >>> l ∧
      (i + 128 >>> l) / (2 * (128 >>> l)) = i / (2 * (128 >>> l)) ∧ 2 ^ l + i / (2 * (128 >>> l)) < 128 := by
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
    simp only [Nat.reduceShiftRight, Nat.reduceMul, Nat.reducePow] at hi ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega_using [hi, h]
  | _ + 7, h => exact absurd h (by omega_using [])

theorem pairOk_spec {u v : Nat} (h : pairOk u v = true) :
    u / 256 < 7 ∧ u % 256 % (2 * (128 >>> (u / 256))) < 128 >>> (u / 256) ∧ v / 256 = u / 256 ∧
      v % 256 = u % 256 + 128 >>> (u / 256) := by
  simp only [pairOk, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h2 := Nat.eq_of_beq_eq_true h2
  have := (lower_facts h1 h3 (Nat.mod_lt _ (by decide))).1
  generalize 128 >>> (u / 256) = d at *
  refine ⟨h1, h3, ?_, ?_⟩ <;> omega_using [h2, this]

theorem bfly_value {us vs zs ts : List Nat} (h : bfly us vs zs ts = true) (F : Nat → BitVec 16) {e : Nat} (he : e < 8) :
    value F (us.getD e 0 + 256) = value F (us.getD e 0) + red (value F (vs.getD e 0)) (cst zs e) (cst ts e) ∧
      value F (vs.getD e 0 + 256) = value F (us.getD e 0) - red (value F (vs.getD e 0)) (cst zs e) (cst ts e) := by
  simp only [bfly, Bool.and_eq_true] at h
  have hm := all3_get h.2 e he
  have hp := pairOk_spec (all3_get h.1 e he)
  simp only [mulOk, Bool.and_eq_true] at hm
  simp only [cst, Nat.eq_of_beq_eq_true hm.1, Nat.eq_of_beq_eq_true hm.2]
  clear hm h
  generalize us.getD e 0 = u at *
  generalize vs.getD e 0 = v at *
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨f1, f2, f3, f4⟩ := lower_facts h1 h2 (Nat.mod_lt _ (by decide))
  simp only [value, show (u + 256) / 256 = u / 256 + 1 by omega_using [], show (u + 256) % 256 = u % 256 by omega_using [],
    show (v + 256) / 256 = u / 256 + 1 by omega_using [h3], show (v + 256) % 256 = v % 256 by omega_using [], h3, h4]
  simp only [show u / 256 + 1 ≤ 7 by omega_using [h1], show u / 256 ≤ 7 by omega_using [h1], ↓reduceIte]
  constructor
  · rw [fw, ite_eq_left h2, zB, tB]
  · rw [fw, ite_eq_right f2, f3, Nat.add_sub_cancel, zB, tB]

theorem dir_sound (F : Nat → BitVec 16) : dir.Sound (value F) where
  add := by
    intro a b c h e he
    simp only [dir] at h
    split at h
    · split at h
      · rename_i us vs zs ts hb
        cases h
        have hl := (all3_length (Bool.and_eq_true _ _ ▸ hb : _ ∧ _).1).1
        simp only [Val.lane]
        rw [getD_next (by omega_using [hl, he]), (bfly_value hb F he).1]
      · cases h
    · cases h
  sub := by
    intro a b c h e he
    simp only [dir] at h
    split at h
    · split at h
      · rename_i us vs zs ts hb
        cases h
        have hl := (all3_length (Bool.and_eq_true _ _ ▸ hb : _ ∧ _).1).2
        simp only [Val.lane]
        rw [getD_next (by omega_using [hl, he]), (bfly_value hb F he).2]
      · cases h
    · cases h
  prod := by
    intro ns zs ts c h e he
    simp only [dir] at h
    cases h
    rfl
  canon := by
    intro ns c h e he
    simp only [dir] at h
    split at h
    · rename_i hb
      cases h
      have hl := (all3_length hb).1
      have hn := Nat.eq_of_beq_eq_true (all3_get hb e he)
      simp only [Val.lane]
      rw [getD_next (by omega_using [hl, he])]
      generalize ns.getD e 0 = n at hn
      simp only [value, show (n + 256) / 256 = 8 by omega_using [hn], show (n + 256) % 256 = n % 256 by omega_using [], hn,
        Nat.reduceLeDiff, ↓reduceIte, canon]
    · cases h

/-! ## The code -/

/-- The state before the code. -/
def start : St := ⟨List.replicate 32 none, (List.range 32).map fun i => (List.range 8).map fun e => 8 * i + e⟩

/-- The polynomial after it. -/
def final : List (List Nat) := (List.range 32).map fun i => (List.range 8).map fun e => 2048 + 8 * i + e

theorem code_run : ((run dir fwdRows.lit body start).map fun a => decide (a.mem = final)) = some true := by
  lit_decide

/-! ## What the values represent -/

/-- The coefficients after `l` layers represent those of the NTT, and are at most `3328 (l + 1)`. -/
theorem rep_fw {F : Nat → BitVec 16} {P : Poly} (hF : ∀ i < 256, (F i).toNat = (P[i]!).val) :
    ∀ l ≤ 7, ∀ i < 256, Rep (fw F l i) (nttL l P)[i]! (-(3328 * (l + 1))) (3328 * (l + 1))
  | 0, _, i, hi => by
    have h := hF i hi
    have hl := val_lt_int (P[i]!)
    have := BitVec.toInt_eq_toNat_cond (F i)
    rw [ite_eq_left (by omega_using [h, hl])] at this
    refine ⟨?_, ?_, ?_⟩ <;> simp only [fw, nttL_zero] <;> omega_using [this, h, hl]
  | l + 1, hl, i, hi => by
    have ih := rep_fw hF l (by omega_using [hl])
    have hl' : l < 7 := by omega_using [hl]
    have hlen : 0 < 128 >>> l ∧ 2 * (128 >>> l) * (128 / (128 >>> l)) = 256 ∧ 128 / (128 >>> l) = 2 ^ l := by
      match l, hl' with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => decide
      | _ + 7, h => exact absurd h (by omega_using [])
    have hb : (3328 * ((l : Int) + 1)) + 3328 < 32768 := by omega_using [hl']
    rw [nttL_succ P hl', nttLayer_get _ hlen.1 hlen.2.1 hi, hlen.2.2, fw]
    by_cases c : i % (2 * (128 >>> l)) < 128 >>> l
    · rw [ite_eq_left c, ite_eq_left c]
      obtain ⟨f1, _, _, f4⟩ := lower_facts hl' c hi
      exact ((ih i hi).add (rep_red (ih _ f1).mod (isMul f4)) (by omega_using [hb]) hb).mono (by push_cast; omega_using []) (by push_cast; omega_using [])
    · rw [ite_eq_right c, ite_eq_right c]
      have f : i - 128 >>> l < 256 ∧ 2 ^ l + i / (2 * (128 >>> l)) < 128 := by
        match l, hl' with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
          simp only [Nat.reduceShiftRight, Nat.reduceMul, Nat.reducePow]
          constructor <;> omega_using [hi]
        | _ + 7, h => exact absurd h (by omega_using [])
      exact ((ih _ f.1).sub (rep_red (ih i hi).mod (isMul f.2)) (by omega_using [hb]) (by omega_using [hb])).mono (by push_cast; omega_using []) (by push_cast; omega_using [])

/-- The values that the code leaves are the coefficients of the NTT. -/
theorem value_final {F : Nat → BitVec 16} {P : Poly} (hF : ∀ i < 256, (F i).toNat = (P[i]!).val) {i : Nat}
    (hi : i < 256) : (value F (2048 + i)).toNat = ((Spec.MlKem.ntt P)[i]!).val := by
  rw [value, ite_eq_right (by omega_using [hi]), show (2048 + i) % 256 = i by omega_using [hi], ntt_eq_nttL]
  exact canon_toNat (rep_fw hF 7 (by decide) i hi) (by decide) (by decide)

end VG.Proof.MlKem.AArch64.Ntt16.Forward

end

/-!
# The inverse NTT: its values, and its code

`iv F l` is the coefficients after `l` layers, and `raw` the sums and differences of a layer before
its products, of which the code computes exactly these halfwords (`code_run`), whatever the order it
computes them in. They represent the coefficients of the inverse NTT (`rep_lo`, and times `128⁻¹`
from the fourth layer on, `rep_hi`), within bounds that keep every sum and difference in range.
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Ntt16.Inverse

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.Ntt16 VG.Impl.MlKem.AArch64.Ntt16.Inverse VG.Proof.MlKem.AArch64.Ntt16
open VG.Spec.MlKem (Poly Zq)

/-- Coefficient `i` is the upper input and output of its butterfly of layer `l`. -/
def Low (l i : Nat) : Prop := i % (2 * (2 <<< l)) < 2 <<< l

instance (l i : Nat) : Decidable (Low l i) := inferInstanceAs (Decidable (_ < _))

/-- What is subtracted from coefficient `i`, a sum, in layer `l`. -/
def ofsN (l i : Nat) : Nat := if l = 3 ∧ i % 16 < 2 then 26632 else 0

/-- The constant that multiplies coefficient `i` in layer `l`. -/
def mulN (l i : Nat) : Nat :=
  let z := Impl.MlKem.AArch64.Ntt16.zeta (128 >>> l - 1 - i / (2 * (2 <<< l)))
  if l = 3 then if Low l i then 3303 else z * 3303 % 3329 else z

def mulB (l i : Nat) : BitVec 16 := BitVec.ofNat 16 (cen (mulN l i))
def mulT (l i : Nat) : BitVec 16 := BitVec.ofNat 16 (quo (mulN l i))

/-- The sums and differences of layer `l` of `g`. -/
def raw (l : Nat) (g : Nat → BitVec 16) (i : Nat) : BitVec 16 :=
  if Low l i then g i + g (i + 2 <<< l) - BitVec.ofNat 16 (ofsN l i) else g i - g (i - 2 <<< l)

/-- Layer `l`, of its sums and differences `r`. -/
def out (l : Nat) (r : Nat → BitVec 16) (i : Nat) : BitVec 16 :=
  if l = 6 then if Low l i then canon (r i) else pos (red (r i) (mulB l i) (mulT l i))
  else if l ≠ 3 ∧ Low l i then r i else red (r i) (mulB l i) (mulT l i)

/-- The coefficients after the first `l` layers, of the coefficients `F`. -/
def iv (F : Nat → BitVec 16) : Nat → Nat → BitVec 16
  | 0 => F
  | l + 1 => out l (raw l (iv F l))

/-- Value `512 l + i`: coefficient `i` after `l` layers; value `512 l + 256 + i`: its sum or
difference in the next. -/
def value (F : Nat → BitVec 16) (n : Nat) : BitVec 16 :=
  if n / 256 % 2 = 0 then iv F (n / 512) (n % 256) else raw (n / 512) (iv F (n / 512)) (n % 256)

/-- `Low`, of a value. -/
def lowN (n : Nat) : Bool := Nat.blt (n % 256 % (2 * (2 <<< (n / 512)))) (2 <<< (n / 512))

/-- The values `u` and `v` are the inputs of a butterfly. -/
def pairOk (u v : Nat) : Bool :=
  Nat.beq (u / 256 % 2) 0 && Nat.blt (u / 512) 7 && Nat.beq v (u + 2 <<< (u / 512)) && lowN u

/-- `c` is what is subtracted from the sum that replaces `u`. -/
def ofsOk (c u : Nat) : Bool := Nat.beq c (ofsN (u / 512) (u % 256))

/-- `z` and `t` are the multiplier of the sum or difference `n`. -/
def mulOk (n z t : Nat) : Bool :=
  Nat.beq (n / 256 % 2) 1 && Nat.beq z (cen (mulN (n / 512) (n % 256))) && Nat.beq t (quo (mulN (n / 512) (n % 256)))

def dir : Dir where
  add a b := match a, b with
    | .coef us, .coef vs =>
      if all3 (fun u v _ => pairOk u v) 8 us vs vs then
        if all3 (fun u _ _ => !Nat.beq (u / 512) 3 && !Nat.beq (u / 512) 6) 8 us us us then some (.coef (next 512 us))
        else if all3 (fun u _ _ => ofsOk 0 u) 8 us us us then some (.coef (next 256 us))
        else some (.sum us vs)
      else none
    | .prod ns zs ts, .fix ms ws xs =>
      if decide (ms = ns) && decide (ws = zs) && decide (xs = ts) && all3 mulOk 8 ns zs ts &&
          all3 (fun n _ _ => Nat.beq (n / 512) 6 && !lowN n) 8 ns ns ns then
        some (.coef (next 256 ns)) else none
    | _, _ => none
  sub a b := match a, b with
    | .coef vs, .coef us => if all3 (fun u v _ => pairOk u v) 8 us vs vs then some (.coef (next 256 vs)) else none
    | .sum us vs, .lit cs =>
      if all3 (fun u v _ => pairOk u v) 8 us vs vs && all3 (fun c u _ => ofsOk c u) 8 cs us us then
        some (.coef (next 256 us)) else none
    | _, _ => none
  prod ns zs ts :=
    if all3 (fun n _ _ => Nat.beq (n / 512) 6) 8 ns ns ns then some (.prod ns zs ts)
    else if all3 mulOk 8 ns zs ts &&
        all3 (fun n _ _ => Nat.blt (n / 512) 6 && (Nat.beq (n / 512) 3 || !lowN n)) 8 ns ns ns then
      some (.coef (next 256 ns)) else none
  canon ns :=
    if all3 (fun n _ _ => Nat.beq (n / 256) 13 && lowN n) 8 ns ns ns then some (.coef (next 256 ns)) else none

/-! ## The values -/

/-- What the lower output of a butterfly of layer `l` is. -/
theorem lower_facts {l i : Nat} (hl : l < 7) (hi : Low l i) (h : i < 256) :
    i + 2 <<< l < 256 ∧ ¬ Low l (i + 2 <<< l) := by
  simp only [Low] at hi ⊢
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
    simp only [Nat.reduceShiftLeft, Nat.reduceMul] at hi ⊢
    refine ⟨?_, ?_⟩ <;> omega_using [hi, h]
  | _ + 7, h => exact absurd h (by omega_using [])

theorem lowN_iff {n : Nat} : lowN n = true ↔ Low (n / 512) (n % 256) := by simp only [lowN, Nat.blt_eq, Low]

theorem lowN_false {n : Nat} (h : (!lowN n) = true) : ¬ Low (n / 512) (n % 256) := fun hl => by
  rw [lowN_iff.2 hl] at h; cases h

theorem pairOk_spec {u v : Nat} (h : pairOk u v = true) :
    u / 256 % 2 = 0 ∧ u / 512 < 7 ∧ Low (u / 512) (u % 256) ∧ v / 256 = u / 256 ∧ v / 512 = u / 512 ∧
      v % 256 = u % 256 + 2 <<< (u / 512) := by
  simp only [pairOk, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h3 := Nat.eq_of_beq_eq_true h3
  have h4 := lowN_iff.1 h4
  have := (lower_facts h2 h4 (Nat.mod_lt _ (by decide))).1
  generalize 2 <<< (u / 512) = d at *
  refine ⟨h1, h2, h4, ?_, ?_, ?_⟩ <;> omega_using [h3, this]

/-- A sum. -/
theorem value_sum {u v : Nat} (h : pairOk u v = true) (F : Nat → BitVec 16) :
    value F (u + 256) = value F u + value F v - BitVec.ofNat 16 (ofsN (u / 512) (u % 256)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pairOk_spec h
  simp only [value, show (u + 256) / 256 % 2 = 1 by omega_using [h1], show (u + 256) / 512 = u / 512 by omega_using [h1],
    show (u + 256) % 256 = u % 256 by omega_using [], h4, h5, h1, h6, show ¬ (1 = 0) by decide, ↓reduceIte]
  rw [raw, ite_eq_left h3]

/-- A difference. -/
theorem value_diff {u v : Nat} (h : pairOk u v = true) (F : Nat → BitVec 16) :
    value F (v + 256) = value F v - value F u := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pairOk_spec h
  simp only [value, show (v + 256) / 256 % 2 = 1 by omega_using [h1, h4], show (v + 256) / 512 = u / 512 by omega_using [h1, h4],
    show (v + 256) % 256 = v % 256 by omega_using [], h4, h5, h1, h6, show ¬ (1 = 0) by decide, ↓reduceIte]
  rw [raw, ite_eq_right (lower_facts h2 h3 (Nat.mod_lt _ (by decide))).2, Nat.add_sub_cancel]

/-- What follows a sum or difference. -/
theorem value_out {n : Nat} (h : n / 256 % 2 = 1) (F : Nat → BitVec 16) :
    value F (n + 256) = out (n / 512) (raw (n / 512) (iv F (n / 512))) (n % 256) ∧
      value F n = raw (n / 512) (iv F (n / 512)) (n % 256) := by
  constructor
  · simp only [value, show (n + 256) / 256 % 2 = 0 by omega_using [h], show (n + 256) / 512 = n / 512 + 1 by omega_using [h],
      show (n + 256) % 256 = n % 256 by omega_using [], ↓reduceIte, iv]
  · simp only [value, h, show ¬ (1 = 0) by decide, ↓reduceIte]

theorem mulOk_spec {n z t : Nat} (h : mulOk n z t = true) : n / 256 % 2 = 1 ∧
    BitVec.ofNat 16 z = mulB (n / 512) (n % 256) ∧ BitVec.ofNat 16 t = mulT (n / 512) (n % 256) := by
  simp only [mulOk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨Nat.eq_of_beq_eq_true h1, by rw [Nat.eq_of_beq_eq_true h2]; rfl, by rw [Nat.eq_of_beq_eq_true h3]; rfl⟩

theorem dir_sound (F : Nat → BitVec 16) : dir.Sound (value F) where
  add := by
    intro a b c h e he
    simp only [dir] at h
    split at h
    · rename_i us vs
      split at h
      · rename_i hp
        have hl := (all3_length hp).1
        have hpe := all3_get hp e he
        have hs := value_sum hpe F
        have hf := pairOk_spec hpe
        split at h
        · rename_i hn
          cases h
          have hn := all3_get hn e he
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hn
          have n3 := Nat.ne_of_beq_eq_false hn.1
          have n6 := Nat.ne_of_beq_eq_false hn.2
          simp only [Val.lane]
          rw [getD_next (by omega_using [hl, he])]
          generalize us.getD e 0 = u at *
          generalize vs.getD e 0 = v at *
          have hh : (u + 256) / 256 % 2 = 1 ∧ (u + 256) / 512 = u / 512 ∧ (u + 256) % 256 = u % 256 := by
            refine ⟨?_, ?_, ?_⟩ <;> omega_using [hf.1]
          obtain ⟨o1, o2⟩ := value_out hh.1 F
          rw [show u + 512 = u + 256 + 256 from rfl, o1, hh.2.1, hh.2.2, out, ite_eq_right n6, ite_eq_left ⟨n3, hf.2.2.1⟩]
          rw [hh.2.1, hh.2.2] at o2
          rw [← o2, hs, ofsN, ite_eq_right (fun hc => n3 hc.1)]
          exact BitVec.sub_zero _
        · split at h
          · rename_i ho
            cases h
            simp only [Val.lane]
            rw [getD_next (by omega_using [hl, he]), hs, ← Nat.eq_of_beq_eq_true (all3_get ho e he)]
            exact BitVec.sub_zero _
          · cases h; rfl
      · cases h
    · rename_i ns zs ts ms ws xs
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hm⟩, hn⟩ := hc
        cases h
        have hl := (all3_length hm).1
        have hn := all3_get hn e he
        simp only [Bool.and_eq_true] at hn
        obtain ⟨m1, m2, m3⟩ := mulOk_spec (all3_get hm e he)
        simp only [Val.lane, cst]
        rw [getD_next (by omega_using [hl, he]), m2, m3, (value_out m1 F).1, (value_out m1 F).2,
          out, ite_eq_left (Nat.eq_of_beq_eq_true hn.1), ite_eq_right (lowN_false hn.2)]
        rfl
      · cases h
    · cases h
  sub := by
    intro a b c h e he
    simp only [dir] at h
    split at h
    · split at h
      · rename_i vs us hp
        cases h
        simp only [Val.lane]
        rw [getD_next (by have := (all3_length hp).2; omega_using [this, he]), value_diff (all3_get hp e he) F]
      · cases h
    · rename_i us vs cs
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        cases h
        simp only [Val.lane, cst]
        rw [getD_next (by have := (all3_length hc.1).1; omega_using [this, he]), value_sum (all3_get hc.1 e he) F,
          ← Nat.eq_of_beq_eq_true (all3_get hc.2 e he)]
      · cases h
    · cases h
  prod := by
    intro ns zs ts c h e he
    simp only [dir] at h
    split at h
    · cases h; rfl
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        cases h
        have hl := (all3_length hc.1).1
        have hn := all3_get hc.2 e he
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hn
        obtain ⟨m1, m2, m3⟩ := mulOk_spec (all3_get hc.1 e he)
        simp only [Val.lane, cst]
        rw [getD_next (by omega_using [hl, he]), m2, m3, (value_out m1 F).1, (value_out m1 F).2, out,
          ite_eq_right (by omega_using [hn.1]), ite_eq_right]
        intro hh
        rcases hn.2 with h3 | h3
        · exact hh.1 (Nat.eq_of_beq_eq_true h3)
        · exact lowN_false h3 hh.2
      · cases h
  canon := by
    intro ns c h e he
    simp only [dir] at h
    split at h
    · rename_i hb
      cases h
      have hl := (all3_length hb).1
      have hn := all3_get hb e he
      simp only [Bool.and_eq_true] at hn
      have hn1 := Nat.eq_of_beq_eq_true hn.1
      simp only [Val.lane]
      rw [getD_next (by omega_using [hl, he])]
      obtain ⟨o1, o2⟩ := value_out (n := ns.getD e 0) (by omega_using [hn1]) F
      rw [o1, o2, out, ite_eq_left (by omega_using [hn1]), ite_eq_left (lowN_iff.1 hn.2)]
      rfl
    · cases h

/-! ## The code -/

/-- The state before the code. -/
def start : St := ⟨List.replicate 32 none, (List.range 32).map fun i => (List.range 8).map fun e => 8 * i + e⟩

/-- The polynomial after it. -/
def final : List (List Nat) := (List.range 32).map fun i => (List.range 8).map fun e => 3584 + 8 * i + e

theorem code_run : ((run dir invRows.lit body start).map fun a => decide (a.mem = final)) = some true := by
  lit_decide

/-! ## What the values represent -/

theorem mul_assoc_zq (a b c : Zq) : a * b * c = a * (b * c) := Fin.ext (by
  rw [val_mul_nat, val_mul_nat, val_mul_nat, val_mul_nat, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])

theorem mul_comm_zq (a b : Zq) : a * b = b * a := Fin.ext (by rw [val_mul_nat, val_mul_nat, Nat.mul_comm])

theorem mul_add_zq (c a b : Zq) : c * (a + b) = c * a + c * b := Fin.ext (by
  rw [val_mul_nat, val_add_nat, val_add_nat, val_mul_nat, val_mul_nat, Nat.mul_mod_mod, ← Nat.add_mod, Nat.mul_add])

theorem mul_sub_zq (c a b : Zq) : c * (a - b) = c * a - c * b := by
  have h : a - b + b = a := Fin.ext (by
    have := val_lt_int a; have := val_lt_int b
    have := val_sub_nat a b
    have := val_add_nat (a - b) b
    omega)
  have h' := mul_add_zq c (a - b) b
  rw [h] at h'
  apply Fin.ext
  have h1 := val_lt_int (c * (a - b))
  have h2 := val_lt_int (c * b)
  have h3 := val_sub_nat (c * a) (c * b)
  have h4 := val_add_nat (c * (a - b)) (c * b)
  have h5 := val_lt_int (c * a)
  rw [← h'] at h4
  generalize (c * (a - b)).val = X at *
  generalize (c * a).val = Y at *
  generalize (c * b).val = Z at *
  omega_using [h1, h2, h3, h4, h5]

/-- Bounds on coefficient `i` after `l ≤ 3` layers. -/
def hiB (l i : Nat) : Int :=
  let m := i % 2 ^ (l + 1)
  3328 * if m < 2 then 2 ^ l else if m < 4 then 2 ^ (l - 1) else if m < 8 then 2 ^ (l - 2) else 1

def loB (l i : Nat) : Int := if i % 2 ^ (l + 1) < 2 then 0 else -hiB l i

theorem bounds : ∀ l < 3, ∀ i < 256,
    if Low l i then loB (l + 1) i ≤ loB l i + loB l (i + 2 <<< l) ∧ hiB l i + hiB l (i + 2 <<< l) ≤ hiB (l + 1) i ∧
      -32768 ≤ loB l i + loB l (i + 2 <<< l) ∧ hiB l i + hiB l (i + 2 <<< l) < 32768
    else loB (l + 1) i ≤ -3328 ∧ 3328 ≤ hiB (l + 1) i ∧
      -32768 ≤ loB l i - hiB l (i - 2 <<< l) ∧ hiB l i - loB l (i - 2 <<< l) < 32768 := by
  decide +kernel

theorem bounds3 : ∀ i < 256, if Low 3 i then
      -32768 ≤ loB 3 i + loB 3 (i + 2 <<< 3) - ofsN 3 i ∧ hiB 3 i + hiB 3 (i + 2 <<< 3) - ofsN 3 i < 32768
    else -32768 ≤ loB 3 i - hiB 3 (i - 2 <<< 3) ∧ hiB 3 i - loB 3 (i - 2 <<< 3) < 32768 := by
  decide +kernel

/-- The standard's zeta of coefficient `i` in layer `l`. -/
def zk (l i : Nat) : Zq := Proof.MlKem.zeta (256 / (2 <<< l) - 1 - i / (2 * (2 <<< l)))

theorem zk_val {l i : Nat} (hl : l < 7) :
    Impl.MlKem.AArch64.Ntt16.zeta (128 >>> l - 1 - i / (2 * (2 <<< l))) = (zk l i).val := by
  have h : 256 / (2 <<< l) = 128 >>> l ∧ 128 >>> l ≤ 128 := by
    match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => decide
    | _ + 7, h => exact absurd h (by omega_using [])
  rw [zk, h.1, ← zeta_val (by omega_using [h.2])]
  rfl

theorem scaled_facts : ∀ k < 16,
    (BitVec.ofNat 16 (cen (zetaTable.getD k 0 * 3303 % 3329))).toInt % 3329 = ((zetaTable.getD k 0 * 3303 % 3329 : Nat) : Int) ∧
    -1664 ≤ 32768 * (BitVec.ofNat 16 (cen (zetaTable.getD k 0 * 3303 % 3329))).toInt -
      3329 * (BitVec.ofNat 16 (quo (zetaTable.getD k 0 * 3303 % 3329))).toInt ∧
    32768 * (BitVec.ofNat 16 (cen (zetaTable.getD k 0 * 3303 % 3329))).toInt -
      3329 * (BitVec.ofNat 16 (quo (zetaTable.getD k 0 * 3303 % 3329))).toInt ≤ 1664 := by
  decide +kernel

theorem isMulN {l : Nat} (i : Nat) (hl : l < 7) : IsMul (mulB l i) (mulT l i)
    (if l = 3 then if Low l i then (3303 : Zq) else 3303 * zk l i else zk l i) := by
  by_cases h : l = 3
  · subst h
    rw [ite_eq_left rfl]
    by_cases c : Low 3 i
    · rw [ite_eq_left c, mulB, mulT, mulN, ite_eq_left rfl, ite_eq_left c]
      exact ⟨by decide, by decide, by decide⟩
    · rw [ite_eq_right c, mulB, mulT, mulN, ite_eq_left rfl, ite_eq_right c]
      have hk : 128 >>> 3 - 1 - i / (2 * (2 <<< 3)) < 16 := by
        simp only [Nat.reduceShiftRight, Nat.reduceShiftLeft, Nat.reduceMul]; omega_using []
      obtain ⟨h1, h2, h3⟩ := scaled_facts _ hk
      refine ⟨?_, h2, h3⟩
      rw [val_mul_nat, ← zk_val hl, Nat.mul_comm (3303 : Zq).val]
      exact h1
  · rw [ite_eq_right h, mulB, mulT, mulN, ite_eq_right h, zk]
    have hk : 256 / (2 <<< l) - 1 - i / (2 * (2 <<< l)) < 128 ∧ 256 / (2 <<< l) = 128 >>> l := by
      match l, hl with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
        simp only [Nat.reduceShiftRight, Nat.reduceShiftLeft, Nat.reduceMul, Nat.reduceDiv]; omega_using []
      | _ + 7, h => exact absurd h (by omega_using [])
    rw [← hk.2]
    exact isMul hk.1

theorem low_iff (l i : Nat) : Low l i ↔ i % (2 * (2 <<< l)) < 2 <<< l := Iff.rfl

/-- The lower input of a butterfly of which `i` is the upper. -/
theorem high_facts {l i : Nat} (h : i < 256) : i - 2 <<< l < 256 := by omega_using [h]

/-- The first three layers. -/
theorem rep_lo {F : Nat → BitVec 16} {P : Poly} (hF : ∀ i < 256, (F i).toNat = (P[i]!).val) :
    ∀ l ≤ 3, ∀ i < 256, Rep (iv F l i) (nttInvL l P)[i]! (loB l i) (hiB l i)
  | 0, _, i, hi => by
    have h := hF i hi
    have hl := val_lt_int (P[i]!)
    have := BitVec.toInt_eq_toNat_cond (F i)
    rw [ite_eq_left (by omega_using [h, hl])] at this
    have hb : loB 0 i = 0 ∧ hiB 0 i = 3328 := by
      have : i % 2 ^ (0 + 1) < 2 := Nat.mod_lt _ (by decide)
      simp only [loB, hiB, this, ↓reduceIte]; decide
    rw [hb.1, hb.2]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [iv, show nttInvL 0 P = P from rfl] <;> omega_using [this, h, hl]
  | l + 1, hl, i, hi => by
    have ih := rep_lo hF l (by omega_using [hl])
    have hl' : l < 7 := by omega_using [hl]
    have hb := bounds l (by omega_using [hl]) i hi
    rw [nttInvL_succ_get P hl' hi, iv, out, ite_eq_right (show ¬ l = 6 by omega_using [hl])]
    by_cases c : Low l i
    · rw [ite_eq_left c] at hb
      rw [ite_eq_left ⟨by omega_using [hl], c⟩, raw, ite_eq_left c, ite_eq_left ((low_iff l i).1 c), ofsN,
        ite_eq_right (fun hc => absurd hc.1 (by omega_using [hl])), show BitVec.ofNat 16 0 = 0#16 from rfl, BitVec.sub_zero]
      exact ((ih i hi).add (ih _ (lower_facts hl' c hi).1) hb.2.2.1 hb.2.2.2).mono hb.1 hb.2.1
    · rw [ite_eq_right c] at hb
      rw [ite_eq_right (fun hc => c hc.2), raw, ite_eq_right c, ite_eq_right (fun hc => c ((low_iff l i).2 hc))]
      have hm := isMulN i hl'
      rw [ite_eq_right (show ¬ l = 3 by omega_using [hl])] at hm
      exact (rep_red ((ih i hi).sub (ih _ (high_facts hi)) hb.2.2.1 hb.2.2.2).mod hm).mono hb.1 hb.2.1

/-- After the fourth layer, whose outputs are multiplied by 3303. -/
theorem rep_four {F : Nat → BitVec 16} {P : Poly} (hF : ∀ i < 256, (F i).toNat = (P[i]!).val) (i : Nat) (hi : i < 256) :
    Rep (iv F 4 i) (3303 * (nttInvL 4 P)[i]!) (-3328) 3328 := by
  have ih := rep_lo hF 3 (by decide)
  have hb := bounds3 i hi
  rw [nttInvL_succ_get P (j := 3) (by decide) hi, iv, out, ite_eq_right (by decide), ite_eq_right (fun h => h.1 rfl)]
  have hm := isMulN (l := 3) i (by decide)
  rw [ite_eq_left rfl] at hm
  by_cases c : Low 3 i
  · rw [ite_eq_left c] at hb hm
    rw [raw, ite_eq_left c, ite_eq_left ((low_iff 3 i).1 c)]
    refine rep_red (Rep.mod (lo := loB 3 i + loB 3 (i + 2 <<< 3) - ofsN 3 i) (hi := hiB 3 i + hiB 3 (i + 2 <<< 3) - ofsN 3 i) ?_) hm
    by_cases ho : i % 16 < 2
    · have e : ofsN 3 i = 26632 := by rw [ofsN, ite_eq_left ⟨rfl, ho⟩]
      rw [e] at hb ⊢
      exact (ih i hi).addOfs (ih _ (lower_facts (by decide) c hi).1) hb.1 hb.2
    · have e : ofsN 3 i = 0 := by rw [ofsN, ite_eq_right (fun hc => ho hc.2)]
      rw [e, Int.natCast_zero, Int.sub_zero, Int.sub_zero] at hb
      rw [e, Int.natCast_zero, Int.sub_zero, Int.sub_zero, show BitVec.ofNat 16 0 = 0#16 from rfl, BitVec.sub_zero]
      exact (ih i hi).add (ih _ (lower_facts (by decide) c hi).1) hb.1 hb.2
  · rw [ite_eq_right c] at hb hm
    rw [raw, ite_eq_right c, ite_eq_right (fun hc => c ((low_iff 3 i).2 hc)), ← mul_assoc_zq]
    exact rep_red ((ih i hi).sub (ih _ (high_facts hi)) hb.1 hb.2).mod hm

/-- The fifth and sixth layers. -/
theorem rep_hi {F : Nat → BitVec 16} {P : Poly} (hF : ∀ i < 256, (F i).toNat = (P[i]!).val) :
    ∀ k ≤ 2, ∀ i < 256, Rep (iv F (4 + k) i) (3303 * (nttInvL (4 + k) P)[i]!) (-(3328 * 2 ^ k)) (3328 * 2 ^ k)
  | 0, _, i, hi => by
    have := rep_four hF i hi
    rw [show (3328 * 2 ^ 0 : Int) = 3328 from rfl, Nat.add_zero]
    exact this
  | k + 1, hk, i, hi => by
    have ih := rep_hi hF k (by omega_using [hk])
    have hl : 4 + k < 7 := by omega_using [hk]
    have hb : (3328 * 2 ^ k : Int) + 3328 * 2 ^ k = 3328 * 2 ^ (k + 1) ∧ (3328 : Int) ≤ 3328 * 2 ^ (k + 1) ∧
        (3328 * 2 ^ (k + 1) : Int) < 32768 := by
      match k, hk with
      | 0, _ | 1, _ => decide
      | _ + 2, h => exact absurd h (by omega_using [])
    rw [show 4 + (k + 1) = 4 + k + 1 from rfl, nttInvL_succ_get P hl hi, iv, out,
      ite_eq_right (show ¬ 4 + k = 6 by omega_using [hk])]
    by_cases c : Low (4 + k) i
    · rw [ite_eq_left ⟨by omega_using [], c⟩, raw, ite_eq_left c, ite_eq_left ((low_iff _ i).1 c), ofsN,
        ite_eq_right (fun hc => absurd hc.1 (by omega_using [])), show BitVec.ofNat 16 0 = 0#16 from rfl, BitVec.sub_zero,
        mul_add_zq]
      exact ((ih i hi).add (ih _ (lower_facts hl c hi).1) (by omega_using [hb]) (by omega_using [hb])).mono
        (by omega_using [hb]) (by omega_using [hb])
    · rw [ite_eq_right (fun hc => c hc.2), raw, ite_eq_right c, ite_eq_right (fun hc => c ((low_iff _ i).2 hc)),
        ← mul_assoc_zq, mul_comm_zq 3303, mul_assoc_zq, mul_sub_zq]
      have hm := isMulN i hl
      rw [ite_eq_right (show ¬ 4 + k = 3 by omega_using [])] at hm
      exact (rep_red ((ih i hi).sub (ih _ (high_facts hi)) (by omega_using [hb]) (by omega_using [hb])).mod hm).mono
        (by omega_using [hb]) (by omega_using [hb])

/-- The values that the code leaves are the coefficients of the inverse NTT. -/
theorem value_final {F : Nat → BitVec 16} {P : Poly} (hF : ∀ i < 256, (F i).toNat = (P[i]!).val) {i : Nat}
    (hi : i < 256) : (value F (3584 + i)).toNat = ((Spec.MlKem.nttInv P)[i]!).val := by
  have ih : ∀ i < 256, Rep (iv F 6 i) (3303 * (nttInvL 6 P)[i]!) (-13312) 13312 := fun i hi =>
    (rep_hi hF 2 (by decide) i hi).mono (by decide) (by decide)
  rw [value, ite_eq_left (by omega_using [hi]), show (3584 + i) / 512 = 7 by omega_using [hi],
    show (3584 + i) % 256 = i by omega_using [hi], nttInv_eq_nttInvL, map_mul_get _ hi, mul_comm_zq,
    nttInvL_succ_get P (j := 6) (by decide) hi, iv, out, ite_eq_left rfl]
  by_cases c : Low 6 i
  · rw [ite_eq_left c, raw, ite_eq_left c, ite_eq_left ((low_iff 6 i).1 c), ofsN,
      ite_eq_right (fun hc => absurd hc.1 (by decide)), show BitVec.ofNat 16 0 = 0#16 from rfl, BitVec.sub_zero, mul_add_zq]
    exact canon_toNat ((ih i hi).add (ih _ (lower_facts (by decide) c hi).1) (by decide) (by decide)) (by decide) (by decide)
  · rw [ite_eq_right c, raw, ite_eq_right c, ite_eq_right (fun hc => c ((low_iff 6 i).2 hc)),
      ← mul_assoc_zq, mul_comm_zq 3303, mul_assoc_zq, mul_sub_zq]
    have hm := isMulN (l := 6) i (by decide)
    rw [ite_eq_right (show ¬ 6 = 3 by decide)] at hm
    exact pos_toNat (rep_red ((ih i hi).sub (ih _ (high_facts hi)) (by decide) (by decide)).mod hm)

end VG.Proof.MlKem.AArch64.Ntt16.Inverse

end

/-! # Calling the NTT of 16-bit coefficients and its inverse -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Ntt16

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.Ntt16
open VG.Spec.MlKem (Poly ntt nttInv)
open VG.Proof.MlKem

/-- The memory at `p` holds the words `W`, of `n` bytes. -/
def Holds (m : Mem) (p : Addr) (n : Nat) (W : List (BitVec 64)) : Prop :=
  ∀ i < n / 8, m.readW (p + BitVec.ofNat 64 (8 * i)) 64 = W.getD i 0

/-- The table `name` of a transform called on the polynomial at `f`, whose caller has working space
at `w`. -/
structure Ready (name : String) (n : Nat) (W : List (BitVec 64)) (s : State) (f w : Addr) : Prop where
  held : Holds s.mem (s.syms name) n W
  read : Covers [⟨s.syms name, n⟩] (s.rd ++ s.wr)
  output : (Region.mk (s.syms name) n).Disjoint ⟨f, 1024⟩
  scratch : (Region.mk (s.syms name) n).Disjoint ⟨w, 1024⟩

/-- The sizes of the tables. -/
abbrev fwdBytes : Nat := 1152
abbrev invBytes : Nat := 1216

/-- The regions of the tables. -/
abbrev fwdRegion (s : State) : Region := ⟨s.syms Forward.name, fwdBytes⟩
abbrev invRegion (s : State) : Region := ⟨s.syms Inverse.name, invBytes⟩

abbrev FwdReady (s : State) (f w : Addr) : Prop := Ready Forward.name fwdBytes Forward.words s f w
abbrev InvReady (s : State) (f w : Addr) : Prop := Ready Inverse.name invBytes Inverse.words s f w

theorem fwd_length : Forward.words.length = 144 := by lit_decide
theorem inv_length : Inverse.words.length = 152 := by lit_decide

theorem Holds.frame {m m' : Mem} {p : Addr} {n : Nat} {W : List (BitVec 64)} (h : Holds m p n W) {rs : List Region}
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, (Region.mk p n).Disjoint r) (hn : n < 2 ^ 32 := by decide) :
    Holds m' p n W := fun i hi => by
  rw [hf.readW (r := ⟨p, n⟩) (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi, hn])) hd (by decide)]
  exact h i hi

theorem Ready.frame {name : String} {n : Nat} {W : List (BitVec 64)} {s t : State} {f w : Addr}
    (h : Ready name n W s f w) (hs : t.syms = s.syms) (hr : t.rd = s.rd) (hw : t.wr = s.wr) {rs : List Region}
    (hf : Frame rs s.mem t.mem) (hd : ∀ r ∈ rs, (Region.mk (s.syms name) n).Disjoint r) (hn : n < 2 ^ 32 := by decide) :
    Ready name n W t f w := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hs]
  · exact h.held.frame hf hd hn
  · rw [hr, hw]; exact h.read
  · exact h.output
  · exact h.scratch

/-! ## The functions -/

/-- The contract of a transform of the polynomial at `x0`, whose table is `name`. -/
def contract (op : Poly → Poly) (name : String) (n : Nat) (W : List (BitVec 64)) : Contract isa where
  pre s := s.rd = [⟨s.syms name, n⟩] ∧ s.wr = [⟨s.gpr .x0, 512⟩] ∧
    (Region.mk (s.syms name) n).Disjoint ⟨s.gpr .x0, 512⟩ ∧ Holds s.mem (s.syms name) n W ∧
    ReducedW 16 s.mem (s.gpr .x0)
  post s s' := PolyIsW 16 s'.mem (s.gpr .x0) (op (polyAtW 16 s.mem (s.gpr .x0)))
  pub _ _ := True

/-- The rows of a table, from its words. -/
theorem rows_of {m : Mem} {p : Addr} {W : List (BitVec 64)} {T : List (List Nat)} (h : Holds m p (16 * T.length) W)
    (hT : ∀ i < T.length, ∀ e < 8, vhalf (ofVDwords (W.getD (2 * i) 0) (W.getD (2 * i + 1) 0)) e = cst (T.getD i []) e) :
    ∀ i < T.length, ∀ e < 8, vhalf (m.read (p + BitVec.ofNat 64 (16 * i)) 16) e = cst (T.getD i []) e := fun i hi e he => by
  have h0 := h (2 * i) (by omega_using [hi])
  have h1 := h (2 * i + 1) (by omega_using [hi])
  rw [show 8 * (2 * i) = 16 * i by omega_using []] at h0
  rw [show 8 * (2 * i + 1) = 16 * i + 8 by omega_using [], BitVec.ofNat_add, ← BitVec.add_assoc] at h1
  rw [read16_dw, h0, show (8#64) = BitVec.ofNat 64 8 from rfl, h1, hT i hi e he]

/-- A transform, from a run of its code on numbered values. -/
theorem correct {op : Poly → Poly} {name : String} {W : List (BitVec 64)} {T : List (List Nat)} {body : List Instr}
    (hT : ∀ i < T.length, ∀ e < 8, vhalf (ofVDwords (W.getD (2 * i) 0) (W.getD (2 * i + 1) 0)) e = cst (T.getD i []) e)
    (hl : T.length ≤ 4096) {D : Dir} {value : (Nat → BitVec 16) → Nat → BitVec 16} (hD : ∀ F, D.Sound (value F)) {k : Nat}
    (hv : ∀ F, ∀ i < 256, value F i = F i)
    (hrun : ((run D T body ⟨List.replicate 32 none, (List.range 32).map fun i => (List.range 8).map fun e => 8 * i + e⟩).map
      fun a => decide (a.mem = (List.range 32).map fun i => (List.range 8).map fun e => k + 8 * i + e)) = some true)
    (hk : ∀ (F : Nat → BitVec 16) (P : Poly), (∀ i < 256, (F i).toNat = (P[i]!).val) →
      ∀ i < 256, (value F (k + i)).toNat = ((op P)[i]!).val) :
    ∀ s, (contract op name (16 * T.length) W).pre s → ∃ tr s', Exec isa (.block (.adrSym .x2 name :: body)) s tr s' ∧
      abiPreserved s s' ∧ (contract op name (16 * T.length) W).post s s' := by
  intro s ⟨hrd, hwr, hd, hh, hr⟩
  obtain ⟨b, hb, hbm⟩ := Option.map_eq_some_iff.1 hrun
  have hbm := of_decide_eq_true hbm
  have cells : ∀ (k : Nat) {i : Nat}, i < 32 → ∀ e < 8,
      (((List.range 32).map fun i => (List.range 8).map fun e => k + 8 * i + e).getD i []).getD e 0 = k + 8 * i + e :=
    fun k i hi e he => by
      rw [List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map, List.getElem?_range hi, Option.map_some,
        Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he]
      rfl
  let s₀ := s.write .x .x2 (s.syms name)
  have he : Env T (s.gpr .x0) (s.syms name) s₀ := {
    x0 := RegUpd.gpr_write_of_ne _ _ _ (by decide)
    x2 := by rw [RegUpd.gpr_write_self]; exact BitVec.setWidth_eq _
    wr := by
      rw [RegUpd.wr_write, hwr]; exact Covers.refl _
    rd := by
      rw [RegUpd.rd_write, RegUpd.wr_write, hrd]; exact Covers.left (Covers.refl _)
    apart := hd
    len := hl
    row := rows_of hh hT }
  let F := fun i => coeffAtW 16 s.mem (s.gpr .x0) i
  have hr0 : Rel (value F) (s.gpr .x0) s₀ ⟨List.replicate 32 none,
      (List.range 32).map fun i => (List.range 8).map fun e => 8 * i + e⟩ s₀ := {
    gpr := rfl, sp := rfl, rd := rfl, wr := rfl
    vcs := fun _ _ => rfl
    frame := Frame.refl _ _
    v := fun r x h => by
      simp only [Regs.get, List.getD_eq_getElem?_getD, List.getElem?_replicate, index_lt r, ↓reduceIte] at h
      cases h
    vlen := rfl
    mlen := rfl
    mem := fun i hi e he' => by
      have := cells 0 hi e he'
      simp only [Nat.zero_add] at this
      rw [this, hv F _ (by omega_using [hi, he'])]
      rfl }
  obtain ⟨tr, s', hx, hr'⟩ := run_sound (hD F) he hb hr0
  have hcons : WP isa (.block (.adrSym .x2 name :: body)) s fun s' => Rel (value F) (s.gpr .x0) s₀ b s' :=
    WP.block_cons_iff.2 ⟨s₀, rfl, ⟨tr, s', hx, hr'⟩⟩
  obtain ⟨tr, s', hx, hr'⟩ := hcons
  have hfin : ∀ i < 256, (coeffAtW 16 s'.mem (s.gpr .x0) i).toNat = ((op (polyAtW 16 s.mem (s.gpr .x0)))[i]!).val :=
    fun i hi => by
      have := hr'.mem (i / 8) (by omega_using [hi]) (i % 8) (by omega_using [])
      rw [hbm, cells k (by omega_using [hi]) _ (by omega_using []), show 8 * (i / 8) + i % 8 = i by omega_using [],
        show k + 8 * (i / 8) + i % 8 = k + i by omega_using []] at this
      rw [this]
      exact hk F _ (fun j hj => polyIsW16_toNat ⟨hr, rfl⟩ hj) i hi
  refine ⟨tr, s', hx, ?_, ?_⟩
  · refine ⟨fun r h => ?_, ?_, fun r h => ?_⟩
    · rw [hr'.gpr]; exact RegUpd.gpr_write_of_ne _ _ _ (fun e => by subst e; exact absurd h (by decide))
    · rw [hr'.sp]; rfl
    · rw [hr'.vcs r h]; rfl
  · refine ⟨fun i hi => by rw [hfin i hi]; exact Fin.isLt _, ext_getElem! fun i hi => ?_⟩
    have e : (polyAtW 16 s'.mem (s.gpr .x0))[i]! = Spec.MlKem.ofNat (coeffAtW 16 s'.mem (s.gpr .x0) i).toNat := by
      rw [getElem!_eq _ hi, polyAtW, Vector.getElem_ofFn]
    rw [e, hfin i hi, ofNat_val]

private theorem fwd_value (F : Nat → BitVec 16) : ∀ i < 256, Forward.value F i = F i := fun i hi => by
  rw [Forward.value, ite_eq_left (by omega_using [hi]), show i / 256 = 0 by omega_using [hi], show i % 256 = i by omega_using [hi]]
  rfl

private theorem inv_value (F : Nat → BitVec 16) : ∀ i < 256, Inverse.value F i = F i := fun i hi => by
  rw [Inverse.value, ite_eq_left (by omega_using [hi]), show i / 512 = 0 by omega_using [hi], show i % 256 = i by omega_using [hi]]
  rfl

private theorem fwd_rows : ∀ i < fwdRows.lit.length, ∀ e < 8,
    vhalf (ofVDwords (Forward.words.getD (2 * i) 0) (Forward.words.getD (2 * i + 1) 0)) e = cst (fwdRows.lit.getD i []) e := by
  lit_decide

private theorem inv_rows : ∀ i < invRows.lit.length, ∀ e < 8,
    vhalf (ofVDwords (Inverse.words.getD (2 * i) 0) (Inverse.words.getD (2 * i + 1) 0)) e = cst (invRows.lit.getD i []) e := by
  lit_decide

theorem fwd_correct : ∀ s, (contract ntt Forward.name fwdBytes Forward.words).pre s →
    ∃ tr s', Exec isa Forward.code s tr s' ∧ abiPreserved s s' ∧
      (contract ntt Forward.name fwdBytes Forward.words).post s s' :=
  correct fwd_rows (by decide) Forward.dir_sound fwd_value Forward.code_run fun _ _ h _ hi => Forward.value_final h hi

theorem inv_correct : ∀ s, (contract nttInv Inverse.name invBytes Inverse.words).pre s →
    ∃ tr s', Exec isa Inverse.code s tr s' ∧ abiPreserved s s' ∧
      (contract nttInv Inverse.name invBytes Inverse.words).post s s' :=
  correct inv_rows (by decide) Inverse.dir_sound inv_value Inverse.code_run fun _ _ h _ hi => Inverse.value_final h hi

/-! ## The calls -/

theorem call_ok {op : Poly → Poly} {fn name : String} {n : Nat} {W : List (BitVec 64)} {c : Prog isa}
    (hv : ∀ s, (contract op name n W).pre s → ∃ tr s', Exec isa c s tr s' ∧ abiPreserved s s' ∧ (contract op name n W).post s s')
    (hn : c.noFrames = true) {s : State} {off : Nat} {f w : Addr} {F : Poly} (ho : off < 65536)
    (hf : s.gpr .x27 + BitVec.ofNat 64 off = f) (hp : PolyIsW 16 s.mem f F) (hw : Covers [⟨f, 512⟩] s.wr)
    (hr : Ready name n W s f w) :
    WP isa (.seq (.block (ptrTo .x0 .x27 off)) (.call fn c)) s fun t =>
      Kept [⟨f, 512⟩] s t ∧ PolyIsW 16 t.mem f (op F) := by
  refine WP.seq (WP.mono_syms (wp_ptrTo' (by decide) ho fun s₁ h₁ e₁ => And.intro h₁ e₁) fun s₁ ⟨h₁, e₁⟩ hy => ?_)
  have c0 : s₁.callEntry.gpr .x0 = f := (State.callEntry_gpr s₁ (by decide)).trans (e₁.trans hf)
  have cy : s₁.callEntry.syms = s.syms := hy
  have hsub : Region.Sub ⟨f, 512⟩ ⟨f, 1024⟩ := Region.sub_prefix (by decide)
  refine WP.callV (k := contract op name n W) hv (rd := [⟨s.syms name, n⟩]) (wr := [⟨f, 512⟩]) ?_ ?_ ?_ ?_ hn
  · simp only [contract, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
      State.withRegions_mem, State.callEntry_mem, c0]
    rw [show (s₁.callEntry.withRegions [⟨s.syms name, n⟩] [⟨f, 512⟩]).syms = s.syms from cy, h₁.mem]
    exact ⟨rfl, trivial, hr.output.sub_right hsub, hr.held, hp.1⟩
  · rw [h₁.rd, h₁.wr]; exact Covers.cons hr.read (Covers.right hw)
  · rw [h₁.wr]; exact hw
  · intro t hrd hwr hsp hf' hcs _ hvec hpost
    simp only [contract, State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem, c0, h₁.mem, hp.2] at hpost
    refine ⟨⟨fun r h1 h2 => ?_, hsp.trans h₁.sp, hrd.trans h₁.rd, hwr.trans h₁.wr, by rw [← h₁.mem]; exact hf',
      fun r h => (hvec r h).trans (h₁.vcs r h)⟩, hpost⟩
    rw [hcs r h1 h2]
    exact h₁.gpr r fun h => by rw [List.mem_singleton.1 h] at h1; exact absurd h1 (by decide)

theorem nttAtWithW_ok {s : State} {off ns : Nat} {f w : Addr} {F : Poly} (ho : off < 65536)
    (hf : s.gpr .x27 + BitVec.ofNat 64 off = f) (hp : PolyIsW 16 s.mem f F) (hw : Covers [⟨f, 512⟩] s.wr)
    (hr : FwdReady s f w) :
    WP isa (Readonly.nttAtWithW off ns) s fun t => Kept [⟨f, 512⟩] s t ∧ PolyIsW 16 t.mem f (ntt F) :=
  call_ok fwd_correct (by lit_decide) ho hf hp hw hr

theorem nttInvAtWithW_ok {s : State} {off ns : Nat} {f w : Addr} {F : Poly} (ho : off < 65536)
    (hf : s.gpr .x27 + BitVec.ofNat 64 off = f) (hp : PolyIsW 16 s.mem f F) (hw : Covers [⟨f, 512⟩] s.wr)
    (hr : InvReady s f w) :
    WP isa (Readonly.nttInvAtWithW off ns) s fun t => Kept [⟨f, 512⟩] s t ∧ PolyIsW 16 t.mem f (nttInv F) :=
  call_ok inv_correct (by lit_decide) ho hf hp hw hr

end VG.Proof.MlKem.AArch64.Ntt16

end

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Optimized
open VG VG.AArch64 VG.Proof.MlKem VG.Proof.MlKem.AArch64
open VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.Ntt16

/-- The table `symbol`, of `n` bytes, holds the words `W`. -/
def TransformTable (s : State) (symbol : String) (n : Nat) (W : List (BitVec 64)) : Prop :=
 Ntt16.Holds s.mem (s.syms symbol) n W ∧
 Covers [⟨s.syms symbol,n⟩] (s.rd++s.wr) ∧
 ∀r∈s.wr,(Region.mk (s.syms symbol) n).Disjoint r

/-- The tables of `vg_mlkem16_ntt` and `vg_mlkem16_inv_ntt`. -/
structure TransformTables (s : State) : Prop where
 forward : TransformTable s Forward.name Ntt16.fwdBytes Forward.words
 inverse : TransformTable s Inverse.name Ntt16.invBytes Inverse.words
 forwardStack : (Ntt16.fwdRegion s).Disjoint (below s.sp 64)
 inverseStack : (Ntt16.invRegion s).Disjoint (below s.sp 64)

theorem TransformTable.apart {s : State} {symbol : String} {n : Nat} {W : List (BitVec 64)}
 (h : TransformTable s symbol n W) {r : Region} (hc : Covers [r] s.wr) :
 (Region.mk (s.syms symbol) n).Disjoint r := by
 intro addr ha hb
 have hi := hc addr 1 ⟨r,by simp,hb⟩
 obtain ⟨q,hq,hh⟩ := hi
 exact h.2.2 q hq addr ha hh

theorem TransformTable.frameFar {s t : State} {symbol : String} {n : Nat} {W : List (BitVec 64)} {rs : List Region}
 (h : TransformTable s symbol n W) (hs : t.syms=s.syms) (hr : t.rd=s.rd) (hw : t.wr=s.wr)
 (hf : Frame rs s.mem t.mem) (hd : ∀r∈rs,(Region.mk (s.syms symbol) n).Disjoint r) (hn : n < 2^32 := by decide) :
 TransformTable t symbol n W := by
 refine ⟨?_,by simpa only [hs,hr,hw] using h.2.1,by simpa only [hs,hw] using h.2.2⟩
 rw [hs]
 exact h.1.frame hf hd hn

theorem TransformTable.frame {s t : State} {symbol : String} {n : Nat} {W : List (BitVec 64)} {rs : List Region}
 (h : TransformTable s symbol n W) (hs : t.syms=s.syms) (hr : t.rd=s.rd) (hw : t.wr=s.wr)
 (hf : Frame rs s.mem t.mem) (hc : Covers rs s.wr) (hn : n < 2^32 := by decide) : TransformTable t symbol n W :=
 h.frameFar hs hr hw hf (fun r hh =>
   h.apart (fun a n ⟨q,hq,ha⟩=>hc a n ⟨q,by rw [List.mem_singleton.mp hq]; exact hh,ha⟩)) hn

/-- The table is ready for a transform of the polynomial at `f`. -/
theorem TransformTable.ready {s : State} {symbol : String} {n : Nat} {W : List (BitVec 64)}
 (h : TransformTable s symbol n W) {f w : Addr} (hc : Covers [⟨f,1024⟩,⟨w,1024⟩] s.wr) : Ntt16.Ready symbol n W s f w :=
 ⟨h.1,h.2.1,h.apart (Covers.head hc),h.apart (Covers.head (Covers.tail hc))⟩

theorem TransformTables.frame {s t : State} {rs : List Region} (h : TransformTables s)
 (hs : t.syms=s.syms) (hr : t.rd=s.rd) (hw : t.wr=s.wr) (hsp : t.sp=s.sp)
 (hf : Frame rs s.mem t.mem) (hc : Covers rs s.wr) : TransformTables t :=
 ⟨h.forward.frame hs hr hw hf hc,h.inverse.frame hs hr hw hf hc,
   by simpa only [Ntt16.fwdRegion,hs,hsp] using h.forwardStack,by simpa only [Ntt16.invRegion,hs,hsp] using h.inverseStack⟩
theorem TransformTables.frameFar {s t : State} {rs : List Region} (h : TransformTables s)
 (hs : t.syms=s.syms) (hr : t.rd=s.rd) (hw : t.wr=s.wr) (hsp : t.sp=s.sp)
 (hf : Frame rs s.mem t.mem)
 (hd : ∀r∈rs,(Ntt16.fwdRegion s).Disjoint r ∧ (Ntt16.invRegion s).Disjoint r) :
 TransformTables t :=
 ⟨h.forward.frameFar hs hr hw hf (fun r hr=>(hd r hr).1),
   h.inverse.frameFar hs hr hw hf (fun r hr=>(hd r hr).2),
   by simpa only [Ntt16.fwdRegion,hs,hsp] using h.forwardStack,by simpa only [Ntt16.invRegion,hs,hsp] using h.inverseStack⟩

end VG.Proof.MlKem.AArch64.Optimized
