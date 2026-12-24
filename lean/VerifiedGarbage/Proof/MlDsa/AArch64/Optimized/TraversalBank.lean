module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.OuterRun
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Traversal
public import VerifiedGarbage.Proof.MlDsa.Arith.Pairs
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Butterfly
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Residue
import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly


/-! ## MlDsa.AArch64.Optimized.TraversalChecked -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Traversal

theorem outer_checked :
    Schedule.check key mask ((List.range 8).map outerSlice) = some standardOuter := by
  decide +kernel

theorem inner_checked :
    Schedule.check key mask ((List.range 8).map innerSlice) = some standardInner := by
  decide +kernel

end VG.Proof.MlDsa.AArch64.Optimized.Traversal

end

/-! ## From `TraversalSpec.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Traversal
open VG.Spec.MlDsa VG.Proof.MlDsa.Arith

theorem run_append (xs ys : List Op) (w : Poly) : run (xs++ys) w=run ys (run xs w) :=
  List.foldl_append

theorem run_layer (len : Nat) (w : Poly) : run (layerSchedule len) w=nttLayer w len := by
  unfold run layerSchedule nttLayer layerN blockN
  rw [List.foldl_flatMap]
  congr 1
  funext p g
  rw [List.foldl_map, List.range'_eq_map_range, List.foldl_map]
  rfl

theorem run_layers (lens : List Nat) (w : Poly) :
    run (lens.flatMap layerSchedule) w=lens.foldl nttLayer w := by
  induction lens generalizing w with
  | nil => rfl
  | cons len lens ih =>
    rw [List.flatMap_cons, run_append, run_layer, List.foldl_cons, ih]

theorem standard_ntt (w : Poly) : run (standardOuter++standardInner) w=ntt w := by
  rw [standardOuter,standardInner,← List.flatMap_append,run_layers,ntt_eq_layers]
  rfl

end VG.Proof.MlDsa.AArch64.Optimized.Traversal

end

/-! ## From `TraversalCorrect.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Traversal
open VG.Spec.MlDsa VG.Proof.MlDsa.Arith

theorem outer_run (w : Poly) : run outerSchedule w=run standardOuter w :=
  (Schedule.check_run (fun _ _ h => mask_comm h) outer_checked w).symm

theorem inner_run (w : Poly) : run innerSchedule w=run standardInner w :=
  (Schedule.check_run (fun _ _ h => mask_comm h) inner_checked w).symm

/-- The selected three-layer strided pass followed by five-layer contiguous
passes is exactly the standard forward transform. -/
theorem traversal_ntt (w : Poly) : run innerSchedule (run outerSchedule w)=ntt w := by
  rw [outer_run, inner_run, ← run_append, standard_ntt]

theorem ofInt_zetaNat (k : Nat) : ofInt (zetaNat k : Int)=zetas k := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [VG.Proof.MlDsa.KeyGen.ofInt_val]
  rw [Int.emod_eq_of_lt (by omega_using []) (by have := zetaNat_lt k; change _<8380417 at this; omega_using [this])]
  exact congrArg (fun n : Nat => (n : Int)) (zetaNat_eq k)

end VG.Proof.MlDsa.AArch64.Optimized.Traversal

end

/-! ### `MlDsa.AArch64.Optimized.TraversalSlice`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Traversal
open VG.Spec.MlDsa VG.Proof.MlDsa.Arith

theorem blockPrefix_get (w : Poly) {len : Nat} {z : Zq} {start t : Nat} (hlen : 0 < len) (ht : t ≤ len)
    (hs : start + len + t ≤ n) {i : Nat} (hi : i < n) :
    (blockN bfly w len z start t)[i]! =
      if start ≤ i ∧ i < start + t then w[i]! + z * w[i + len]!
      else if start + len ≤ i ∧ i < start + len + t then w[i - len]! - z * w[i]!
      else w[i]! := by
  induction t generalizing i with
  | zero =>
    rw [blockN_zero, ite_eq_right (by omega_arith), ite_eq_right (by omega_arith)]
  | succ t ih =>
    rw [blockN_succ, bfly_get _ hlen (by omega_arith) _ hi, ih (i := start + t) (by omega_arith) (by omega_arith) (by omega_arith),
      ih (i := start + t + len) (by omega_arith) (by omega_arith) (by omega_arith), ih (by omega_arith) (by omega_arith) hi]
    rcases (by omega_arith : i < start ∨ (start ≤ i ∧ i < start + t) ∨ i = start + t ∨
        (start + t < i ∧ i < start + len) ∨ (start + len ≤ i ∧ i < start + t + len) ∨
        i = start + t + len ∨ start + t + len < i) with h | h | rfl | h | h | rfl | h <;>
      simp (disch := omega_arith) only [↓ite_eq_left, ↓ite_eq_right, Nat.add_sub_cancel]

def loc (u i e : Nat) : Nat := 32*i+4*u+e

def regBlock (w : Poly) (base gap u : Nat) (z : Zq) (t : Nat) : Poly :=
  (List.range t).foldl (fun w j => blockN bfly w (32*gap) z (loc u (base+j) 0) 4) w

/-- A register group's first t butterflies update exactly its selected register
pairs, independently in each of the four lanes. -/
theorem regBlock_get (w : Poly) {base gap u t : Nat} (hgap : 0<gap)
    (hb : base+2*gap≤8) (hu : u<8) (ht : t≤gap) (z : Zq)
    {i e : Nat} (hi : i<8) (he : e<4) :
    (regBlock w base gap u z t)[loc u i e]! =
      if base≤i ∧ i<base+t then w[loc u i e]! + z*w[loc u (i+gap) e]!
      else if base+gap≤i ∧ i<base+gap+t then w[loc u (i-gap) e]! - z*w[loc u i e]!
      else w[loc u i e]! := by
  induction t generalizing i with
  | zero =>
    simp only [regBlock,List.range_zero,List.foldl_nil,Nat.add_zero]
    rw [ite_eq_right (by omega_arith),ite_eq_right (by omega_arith)]
  | succ t ih =>
    rw [regBlock,foldl_range_succ]
    change (blockN bfly (regBlock w base gap u z t) (32*gap) z (loc u (base+t) 0) 4)[loc u i e]! = _
    rw [blockPrefix_get _ (by omega_arith) (by omega_arith) (by unfold loc n; omega_arith) (by unfold loc n; omega_arith)]
    by_cases ha : i=base+t
    · subst i
      rw [ite_eq_left (by unfold loc; omega_arith),
        show loc u (base+t) e+32*gap=loc u (base+t+gap) e by unfold loc; omega_arith,
        ih (by omega_arith) hi, ih (by omega_arith) (by omega_arith)]
      simp (disch := omega_arith) only [↓ite_eq_left,ite_eq_right]
    · by_cases hd : i=base+t+gap
      · subst i
        rw [ite_eq_right (by unfold loc; omega_arith),ite_eq_left (by unfold loc; omega_arith),
          show loc u (base+t+gap) e-32*gap=loc u (base+t) e by unfold loc; omega_arith,
          ih (by omega_arith) hi,ih (by omega_arith) (by omega_arith)]
        simp (disch := omega_arith) only [↓ite_eq_left,ite_eq_right]
        rw [Nat.add_sub_cancel]
      · rw [ite_eq_right (by unfold loc; omega_arith),ite_eq_right (by unfold loc; omega_arith),ih (by omega_arith) hi]
        have h1 : (base≤i ∧ i<base+t) ↔ (base≤i ∧ i<base+(t+1)) := by omega_arith
        have h2 : (base+gap≤i ∧ i<base+gap+t) ↔ (base+gap≤i ∧ i<base+gap+(t+1)) := by omega_arith
        simp only [h1,h2]

def regGroupSchedule (u base gap rootIndex : Nat) : List Op :=
  (List.range gap).flatMap fun j => (List.range 4).map fun e =>
    ⟨loc u (base+j) e,32*gap,rootIndex⟩

theorem run_regGroup (w : Poly) (u base gap rootIndex : Nat) :
    run (regGroupSchedule u base gap rootIndex) w=
      regBlock w base gap u (zetas rootIndex) gap := by
  unfold run regGroupSchedule regBlock
  rw [List.foldl_flatMap]
  apply congrArg (fun f => (List.range gap).foldl f w)
  funext p j
  rw [List.foldl_map]
  unfold blockN
  rw [List.range'_eq_map_range,List.foldl_map]
  apply congrArg (fun f => (List.range 4).foldl f p)
  funext p e
  change bfly p (loc u (base+j) e) (32*gap) (zetas rootIndex)=
    bfly p (loc u (base+j) 0+e) (32*gap) (zetas rootIndex)
  rw [loc,loc,Nat.add_zero]

end VG.Proof.MlDsa.AArch64.Optimized.Traversal

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Proof.MlDsa.Pairs
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

/-- The bound on a value after `c` layers of butterflies: each adds a product to it, or takes one
from it, which is at most `q + q / 16` in size. -/
def layerBound (c : Nat) : Int := 8380417+8904193*c

/-- A signed bound for the eight logical SIMD registers, from the layers each has been through. -/
def BankBound (v : Vector (BitVec 128) 8) (c : Nat → Nat) : Prop :=
  ∀ i : Fin 8, ∀ e<4, -layerBound (c i.val)≤(vword v[i.val] e).toInt ∧
    (vword v[i.val] e).toInt≤layerBound (c i.val)

/-- The layers each register has been through after a group of butterflies. -/
def groupLayers (gap g : Nat) (c : Nat → Nat) (i : Nat) : Nat :=
  if 2*gap*g≤i ∧ i<2*gap*g+gap then c i+1
  else if 2*gap*g+gap≤i ∧ i<2*gap*g+2*gap then c (i-gap)+1 else c i

/-- The layers each register has been through after some groups, if no group's operand has been
through more than seven. -/
def stepLayers : (Nat → Nat) → List (Nat × Nat) → Option (Nat → Nat)
  | c, [] => some c
  | c, p::ps => if ∀ i : Fin 8, c i.val≤7 then stepLayers (groupLayers p.1 p.2 c) ps else none

theorem afterValues_eq (v : Vector (BitVec 128) 8) (ps : List (Fin 8 × Fin 8)) :
    afterValues v ps = pairsApply (fun a b => (VArr.s4.map2 (fun _ a b => a+b) a b,
      VArr.s4.map2 (fun _ a b => a-b) a b)) v ps := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih => obtain ⟨i, j⟩ := p; exact ih _

/-- Entry `k` is the first of a pair of the group: its pair and which entries are products. -/
def LeftFacts (gap g : Nat) : Prop := ∀ k : Fin 8, 2*gap*g≤k.val ∧ k.val<2*gap*g+gap →
  pairOf (groupPairs gap g) k = some (k, ⟨(k.val+gap)%8, Nat.mod_lt _ (by decide)⟩) ∧ k.val+gap<8 ∧
  k ∉ (groupPairs gap g).map Prod.snd ∧
  (⟨(k.val+gap)%8, Nat.mod_lt _ (by decide)⟩ : Fin 8) ∈ (groupPairs gap g).map Prod.snd

/-- Entry `k` is the second of a pair of the group. -/
def RightFacts (gap g : Nat) : Prop := ∀ k : Fin 8, 2*gap*g+gap≤k.val ∧ k.val<2*gap*g+2*gap →
  pairOf (groupPairs gap g) k = some (⟨(k.val-gap)%8, Nat.mod_lt _ (by decide)⟩, k) ∧ gap≤k.val ∧
  (⟨(k.val-gap)%8, Nat.mod_lt _ (by decide)⟩ : Fin 8) ≠ k ∧
  (⟨(k.val-gap)%8, Nat.mod_lt _ (by decide)⟩ : Fin 8) ∉ (groupPairs gap g).map Prod.snd ∧
  k ∈ (groupPairs gap g).map Prod.snd

/-- Entry `k` is in no pair of the group. -/
def RestFacts (gap g : Nat) : Prop := ∀ k : Fin 8,
  ¬(2*gap*g≤k.val ∧ k.val<2*gap*g+gap) → ¬(2*gap*g+gap≤k.val ∧ k.val<2*gap*g+2*gap) →
  pairOf (groupPairs gap g) k = none ∧ k ∉ (groupPairs gap g).map Prod.snd

/-- Where each entry of a butterfly group comes from: finite facts for each valid group. -/
theorem groupFacts {gap g : Nat} (hg : ValidGroup gap g) : (entries (groupPairs gap g)).Nodup ∧
    LeftFacts gap g ∧ RightFacts gap g ∧ RestFacts gap g := by
  have h : ∀ p ∈ [(4,0),(2,0),(2,1),(1,0),(1,1),(1,2),(1,3)], (entries (groupPairs p.1 p.2)).Nodup ∧
      LeftFacts p.1 p.2 ∧ RightFacts p.1 p.2 ∧ RestFacts p.1 p.2 := by
    have h0 : ∀ p ∈ [(4,0),(2,0),(2,1),(1,0),(1,1),(1,2),(1,3)], (entries (groupPairs p.1 p.2)).Nodup := by
      decide +kernel
    have h1 : ∀ p ∈ [(4,0),(2,0),(2,1),(1,0),(1,1),(1,2),(1,3)], LeftFacts p.1 p.2 := by
      unfold LeftFacts; decide +kernel
    have h2 : ∀ p ∈ [(4,0),(2,0),(2,1),(1,0),(1,1),(1,2),(1,3)], RightFacts p.1 p.2 := by
      unfold RightFacts; decide +kernel
    have h3 : ∀ p ∈ [(4,0),(2,0),(2,1),(1,0),(1,1),(1,2),(1,3)], RestFacts p.1 p.2 := by
      unfold RestFacts; decide +kernel
    exact fun p hp => ⟨h0 p hp, h1 p hp, h2 p hp, h3 p hp⟩
  rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,hg⟩
  · exact h (4,0) (by simp)
  · exact h (2,0) (by simp)
  · exact h (2,1) (by simp)
  · rcases (show g=0 ∨ g=1 ∨ g=2 ∨ g=3 by omega_arith) with rfl|rfl|rfl|rfl
    · exact h (1,0) (by simp)
    · exact h (1,1) (by simp)
    · exact h (1,2) (by simp)
    · exact h (1,3) (by simp)

/-- Exact word result of one independent butterfly group. -/
theorem coreValues_word (v : Vector (BitVec 128) 8) {gap g : Nat} (hg : ValidGroup gap g)
    (z : Nat → Int) (i : Fin 8) {e : Nat} (he : e<4) :
    vword (coreValues v gap g z)[i.val] e =
      if 2*gap*g≤i.val ∧ i.val<2*gap*g+gap then
        vword v[i.val] e + fastMulWord (vword v[i.val+gap]! e) (z e)
      else if 2*gap*g+gap≤i.val ∧ i.val<2*gap*g+2*gap then
        vword v[i.val-gap]! e - fastMulWord (vword v[i.val] e) (z e)
      else vword v[i.val] e := by
  obtain ⟨hd, hL, hR, hN⟩ := groupFacts hg
  rw [coreValues, afterValues_eq, pairsApply_get _ _ hd i]
  by_cases h1 : 2*gap*g≤i.val ∧ i.val<2*gap*g+gap
  · obtain ⟨hp, hlt, hni, hj⟩ := hL i h1
    simp only [Nat.mod_eq_of_lt hlt] at hp hj
    rw [hp]
    simp only [h1, and_self, ite_true, productValues, Vector.getElem_ofFn, hni, hj, ite_false, vword_map2 _ _ _ he,
      fastVector_word _ _ he, getElem!_pos v (i.val+gap) hlt]
  · simp only [h1, ite_false]
    by_cases h2 : 2*gap*g+gap≤i.val ∧ i.val<2*gap*g+2*gap
    · obtain ⟨hp, hle, hne, hni, hj⟩ := hR i h2
      have hlt : i.val-gap<8 := by omega_arith
      simp only [Nat.mod_eq_of_lt hlt] at hp hne hni
      rw [hp]
      simp only [h2, and_self, hne, ite_false, productValues, Vector.getElem_ofFn, hni, hj, ite_true, vword_map2 _ _ _ he,
        fastVector_word _ _ he, getElem!_pos v (i.val-gap) hlt]
    · obtain ⟨hp, hni⟩ := hN i h1 h2
      rw [hp]
      simp only [h2, productValues, Vector.getElem_ofFn, hni, ite_false]

theorem ValidGroup.bounds {gap g : Nat} (hg : ValidGroup gap g) :
    0<gap ∧ 2*gap*g+2*gap≤8 := by
  rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
  · decide
  · rcases hg with rfl | rfl <;> decide
  · omega_arith

/-- A product of a value that has been through at most seven layers. -/
theorem layer_product {x z : Int} {c : Nat} (hc : c≤7) (hl : -layerBound c≤x) (hh : x≤layerBound c) :
    -8904193≤fastMul x z ∧ fastMul x z≤8904193 := by
  unfold layerBound at hl hh
  exact fastMul_layer (by omega_using [hc, hl]) (by omega_using [hc, hh])

/-- The layers' bound keeps every scalar addition exact as a signed word. -/
theorem coreValues_int (v : Vector (BitVec 128) 8) {gap g : Nat} (hg : ValidGroup gap g)
    (z : Nat → Int) {c : Nat → Nat} (hc : ∀ i<8, c i≤7)
    (hv : BankBound v c) (i : Fin 8) {e : Nat} (he : e<4) :
    (vword (coreValues v gap g z)[i.val] e).toInt =
      if 2*gap*g≤i.val ∧ i.val<2*gap*g+gap then
        (vword v[i.val] e).toInt + fastMul (vword v[i.val+gap]! e).toInt (z e)
      else if 2*gap*g+gap≤i.val ∧ i.val<2*gap*g+2*gap then
        (vword v[i.val-gap]! e).toInt - fastMul (vword v[i.val] e).toInt (z e)
      else (vword v[i.val] e).toInt := by
  rw [coreValues_word v hg z i he]
  split
  · rename_i hi
    have hidx : i.val+gap<8 := by have := hg.bounds.2; omega_using [hi, this]
    have ha := hv i e he
    have hb := hv ⟨i.val+gap,hidx⟩ e he
    have hae : v[i.val+gap]! = v[i.val+gap] := getElem!_pos v _ hidx
    rw [← hae] at hb
    have hm := layer_product (z := z e) (hc _ hidx) hb.1 hb.2
    have hci := hc _ i.isLt
    unfold layerBound at ha
    rw [addWord_int _ _ (by rw [fastMulWord_int]; omega_using [ha, hm, hci]) (by rw [fastMulWord_int]; omega_using [ha, hm, hci]), fastMulWord_int]
  · split
    · rename_i hi
      have hidx : i.val-gap<8 := by omega_arith
      have ha := hv ⟨i.val-gap,hidx⟩ e he
      have hae : v[i.val-gap]! = v[i.val-gap] := getElem!_pos v _ hidx
      rw [← hae] at ha
      have hb := hv i e he
      have hm := layer_product (z := z e) (hc _ i.isLt) hb.1 hb.2
      have hci := hc _ hidx
      unfold layerBound at ha
      dsimp only at ha
      rw [subWord_int _ _ (by rw [fastMulWord_int]; omega_using [ha, hm, hci]) (by rw [fastMulWord_int]; omega_using [ha, hm, hci]), fastMulWord_int]
    · rfl

theorem coreValues_bound (v : Vector (BitVec 128) 8) {gap g : Nat} (hg : ValidGroup gap g)
    (z : Nat → Int) {c : Nat → Nat} (hc : ∀ i<8, c i≤7)
    (hv : BankBound v c) : BankBound (coreValues v gap g z) (groupLayers gap g c) := by
  intro i e he
  rw [coreValues_int v hg z hc hv i he]
  unfold groupLayers
  split
  · rename_i hi
    have hidx : i.val+gap<8 := by have := hg.bounds.2; omega_using [hi, this]
    have ha := hv i e he
    have hb := hv ⟨i.val+gap,hidx⟩ e he
    have hae : v[i.val+gap]! = v[i.val+gap] := getElem!_pos v _ hidx
    rw [← hae] at hb
    have hm := layer_product (z := z e) (hc _ hidx) hb.1 hb.2
    unfold layerBound at ha ⊢
    omega_using [ha, hm]
  · split
    · rename_i hi
      have hidx : i.val-gap<8 := by omega_arith
      have ha := hv ⟨i.val-gap,hidx⟩ e he
      have hae : v[i.val-gap]! = v[i.val-gap] := getElem!_pos v _ hidx
      rw [← hae] at ha
      have hb := hv i e he
      have hm := layer_product (z := z e) (hc _ i.isLt) hb.1 hb.2
      unfold layerBound at ha ⊢
      dsimp only at ha
      omega_using [ha, hm]
    · exact hv i e he

open VG.Spec.MlDsa VG.Proof.MlDsa.Arith

/-- Logical bank lanes represent the corresponding strided field coefficients. -/
def BankField (u : Nat) (v : Vector (BitVec 128) 8) (w : Poly) : Prop :=
  ∀ i : Fin 8, ∀ e<4, ofInt (vword v[i.val] e).toInt=w[Traversal.loc u i.val e]!

theorem coreValues_field (v : Vector (BitVec 128) 8) (w : Poly) {gap g u : Nat}
    (hg : ValidGroup gap g) (hu : u<8) (rootIndex : Nat) {c : Nat → Nat}
    (hc : ∀ i<8, c i≤7) (hv : BankBound v c) (hf : BankField u v w) :
    BankField u (coreValues v gap g (fun _ => (zetaNat rootIndex : Int)))
      (Traversal.run (Traversal.regGroupSchedule u (2*gap*g) gap rootIndex) w) := by
  intro i e he
  rw [coreValues_int v hg _ hc hv i he,Traversal.run_regGroup,
    Traversal.regBlock_get _ hg.bounds.1 hg.bounds.2 hu (Nat.le_refl _) _ i.isLt he,
    show 2*gap*g+gap+gap=2*gap*g+2*gap by omega_arith]
  by_cases hl : 2*gap*g≤i.val ∧ i.val<2*gap*g+gap
  · rw [ite_eq_left hl,ite_eq_left hl,ofInt_add,fastMul_field,Traversal.ofInt_zetaNat,hf i e he]
    have hidx : i.val+gap<8 := by have := hg.bounds.2; omega_arith
    have hae : v[i.val+gap]! = v[i.val+gap] := getElem!_pos v _ hidx
    rw [hae,hf ⟨i.val+gap,hidx⟩ e he,Fin.mul_comm]
  · rw [ite_eq_right hl,ite_eq_right hl]
    by_cases hr : 2*gap*g+gap≤i.val ∧ i.val<2*gap*g+2*gap
    · rw [ite_eq_left hr,ite_eq_left hr,ofInt_sub,fastMul_field,Traversal.ofInt_zetaNat,hf i e he]
      have hidx : i.val-gap<8 := by omega_arith
      have hae : v[i.val-gap]! = v[i.val-gap] := getElem!_pos v _ hidx
      rw [hae,hf ⟨i.val-gap,hidx⟩ e he,Fin.mul_comm]
    · rw [ite_eq_right hr,ite_eq_right hr,hf i e he]

def outerGroupSchedule (u : Nat) (p : Nat × Nat) : List Traversal.Op :=
  Traversal.regGroupSchedule u (2*p.1*p.2) p.1 (4/p.1+p.2)

theorem outerValues_field (v : Vector (BitVec 128) 8) (w : Poly) (ps : List (Nat × Nat))
    (hps : ∀ p∈ps,ValidGroup p.1 p.2) {u : Nat} (hu : u<8) {c c' : Nat → Nat}
    (hc : stepLayers c ps=some c') (hv : BankBound v c) (hf : BankField u v w) :
    BankBound (outerValues v (fun k => (zetaNat k : Int)) ps) c' ∧
    BankField u (outerValues v (fun k => (zetaNat k : Int)) ps)
      (Traversal.run (ps.flatMap (outerGroupSchedule u)) w) := by
  induction ps generalizing v w c with
  | nil =>
    obtain rfl := Option.some.inj hc
    simpa only [outerValues,List.flatMap_nil,Traversal.run,List.foldl_nil] using And.intro hv hf
  | cons p ps ih =>
    have hp := hps p (by simp)
    rw [stepLayers] at hc
    split at hc
    · rename_i hle
      have h7 : ∀ i<8, c i≤7 := fun i hi => hle ⟨i,hi⟩
      have hh := ih _ (Traversal.run (outerGroupSchedule u p) w) (fun a ha => hps a (by simp [ha])) hc
        (coreValues_bound v hp (fun _ => (zetaNat (4/p.1+p.2) : Int)) h7 hv)
        (coreValues_field v w hp hu (4/p.1+p.2) h7 hv hf)
      simpa only [outerValues,List.flatMap_cons,Traversal.run_append] using hh
    · cases hc

theorem outerGroupSchedule_eq (u : Nat) :
    steps.flatMap (outerGroupSchedule u)=Traversal.outerSlice u := by
  simp [steps,outerGroupSchedule,Traversal.regGroupSchedule,Traversal.outerSlice,
    Traversal.loc,List.range_succ,Nat.mul_add,Nat.add_assoc]

theorem BankBound.congr {v : Vector (BitVec 128) 8} {c c' : Nat → Nat} (h : BankBound v c)
    (he : ∀ i : Fin 8, c i.val=c' i.val) : BankBound v c' := fun i e hk => he i ▸ h i e hk

/-- Every register has been through `n` layers, by evaluation. -/
theorem layers_of {o : Option (Nat → Nat)} {n : Nat}
    (h : (o.any fun c => decide (∀ i : Fin 8, c i.val=n))=true) :
    ∃ c, o=some c ∧ ∀ i : Fin 8, c i.val=n := by
  cases o with
  | none => cases h
  | some c => exact ⟨c,rfl,of_decide_eq_true h⟩

theorem outerThree_field (v : Vector (BitVec 128) 8) (w : Poly) {u : Nat} (hu : u<8)
    (hv : BankBound v fun _ => 0) (hf : BankField u v w) :
    BankBound (outerValues v (fun k => (zetaNat k : Int)) steps) (fun _ => 3) ∧
    BankField u (outerValues v (fun k => (zetaNat k : Int)) steps)
      (Traversal.run (Traversal.outerSlice u) w) := by
  obtain ⟨c',hc,h3⟩ := layers_of (o := stepLayers (fun _ => 0) steps) (n := 3) (by decide +kernel)
  have h := outerValues_field v w steps steps_valid hu hc hv hf
  rw [outerGroupSchedule_eq] at h
  exact ⟨h.1.congr h3,h.2⟩

end VG.Proof.MlDsa.AArch64.Optimized
