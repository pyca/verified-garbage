module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Inverse
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Bank
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
public import VerifiedGarbage.Proof.MlDsa.Arith.Pairs
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Vec

/-! ## Several additions and subtractions at once, for two polynomials' butterflies -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg)

/-- One independent inverse butterfly before reciprocal multiplication. -/
structure PairRegs where
  left : VReg
  right : VReg
  free : VReg
  deriving DecidableEq, Inhabited

def PairRegs.all (p : PairRegs) : List VReg := [p.left,p.right,p.free]
def PairRegs.writes (p : PairRegs) : List VReg := [p.free,p.left]
def PairRegs.code (p : PairRegs) : List Instr :=
  [.vop (.sub .s4 p.free p.left p.right),.vop (.add .s4 p.left p.left p.right)]

def pairWrites (ps : List PairRegs) : List VReg := ps.flatMap PairRegs.writes

theorem pairWrites_subset (ps : List PairRegs) {r : VReg} (hr : r∈pairWrites ps) :
    r∈ps.flatMap PairRegs.all := by
  rcases List.mem_flatMap.mp hr with ⟨p,hp,hr⟩
  apply List.mem_flatMap.mpr ⟨p,hp,?_⟩
  simp only [PairRegs.writes,PairRegs.all,List.mem_cons,List.not_mem_nil,or_false] at *
  grind only

/-- Interleaving SUB and ADD for disjoint pairs preserves every original input
needed by the remaining pairs. The proof records the whole read/write set. -/
theorem pairs_ok (ps : List PairRegs) (hn : (ps.flatMap PairRegs.all).Nodup)
    {s : State} {rest : List Instr} {Q : State → Prop}
    (k : ∀ t, VChg (pairWrites ps) s t →
      (∀ p∈ps, t.v p.left=VArr.s4.map2 (fun _ a b => a+b) (s.v p.left) (s.v p.right) ∧
        t.v p.free=VArr.s4.map2 (fun _ a b => a-b) (s.v p.left) (s.v p.right)) →
      WP isa (.block rest) t Q) :
    WP isa (.block (ps.flatMap PairRegs.code ++ rest)) s Q := by
  induction ps generalizing s with
  | nil => exact k s (VChg.refl _ _) (by simp)
  | cons p ps ih =>
    have hn' := List.nodup_append.mp hn
    have hd : ∀ r∈p.all, r∉ps.flatMap PairRegs.all := by
      intro r hr hm
      exact hn'.2.2 r hr r hm rfl
    have hab : p.left≠p.free ∧ p.right≠p.free := by
      have hh := hn'.1
      simp only [PairRegs.all,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at hh
      grind only
    have leftKeep {r : VReg} (hr : r∈p.all) : r∉pairWrites ps := by
      intro hm
      exact hd _ hr (pairWrites_subset ps hm)
    have rightKeep {q : PairRegs} (hq : q∈ps) {r : VReg} (hr : r∈q.all) : r∉[p.free,p.left] := by
      have hm : r∈ps.flatMap PairRegs.all := List.mem_flatMap.mpr ⟨q,hq,hr⟩
      intro hw
      have hw' : r∈p.all := by
        simp only [PairRegs.all,List.mem_cons,List.not_mem_nil,or_false] at *
        grind only
      exact hd _ hw' hm
    simp only [List.flatMap_cons,PairRegs.code,List.cons_append,List.nil_append]
    refine renamed_pair_ok hab.1 hab.2 fun a ha hsum hdiff => ?_
    have hs : a.v p.left=VArr.s4.map2 (fun _ x y => x+y) (s.v p.left) (s.v p.right) := by
      apply vec_ext
      intro e he
      rw [hsum e he,VG.AArch64.vword_map2 _ _ _ he]
    have hdf : a.v p.free=VArr.s4.map2 (fun _ x y => x-y) (s.v p.left) (s.v p.right) := by
      apply vec_ext
      intro e he
      rw [hdiff e he,VG.AArch64.vword_map2 _ _ _ he]
    refine ih hn'.2.1 fun t ht hv => ?_
    refine k t (ha.trans ht) ?_
    intro q hq
    rcases List.mem_cons.mp hq with hq | hq
    · subst q
      rw [ht.get p.left (leftKeep (by simp [PairRegs.all])),
        ht.get p.free (leftKeep (by simp [PairRegs.all]))]
      exact ⟨hs,hdf⟩
    · have he := hv q hq
      rw [ha.get q.left (rightKeep hq (by simp [PairRegs.all])),
        ha.get q.right (rightKeep hq (by simp [PairRegs.all]))] at he
      exact he

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

/-! ## The registers of one polynomial's butterflies -/

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Inverse (Alloc times butterfly butterflies)
open VG.Proof.MlKem.AArch64 (VChg)

/-- The registers of a transform's vectors, with the one left over. -/
def dataRegs : List VReg := [.v0,.v1,.v2,.v3,.v4,.v5,.v6,.v7,.v16]

/-- What the first pass writes: those, and a root with its reciprocal. -/
def runRegs : List VReg := dataRegs++[.v20,.v21]

/-- The nine registers are different ones of `dataRegs`. -/
structure AllocOk (A : Alloc) : Prop where
  inj : Function.Injective (fun i : Fin 8 => A.regs[i.val])
  apart : ∀ i : Fin 8, A.regs[i.val] ≠ A.free
  mem : ∀ i : Fin 8, A.regs[i.val] ∈ dataRegs
  free : A.free ∈ dataRegs

theorem AllocOk.first : AllocOk Alloc.first where
  inj := show ∀ a b : Fin 8, Alloc.first.regs[a.val]=Alloc.first.regs[b.val] → a=b by decide +kernel
  apart := by decide +kernel
  mem := by decide +kernel
  free := by decide +kernel

theorem AllocOk.next {A : Alloc} (h : AllocOk A) (j : Fin 8) : AllocOk (A.next j) where
  inj := (rename_shape A.regs j A.free h.inj h.apart).1
  apart := (rename_shape A.regs j A.free h.inj h.apart).2
  mem i := by
    change (A.regs.set j.val A.free)[i.val] ∈ dataRegs
    rw [Vector.getElem_set]
    split
    · exact h.free
    · exact h.mem i
  free := h.mem j

theorem AllocOk.after {A : Alloc} (h : AllocOk A) (ps : List (Fin 8 × Fin 8)) : AllocOk (A.after ps) := by
  induction ps generalizing A with
  | nil => exact h
  | cons p ps ih => exact ih (h.next p.2)

/-- A root vector and its reciprocal, in registers that no butterfly writes, and `q`. -/
structure RootIn (s : State) (zr br : VReg) (z : Nat → Int) : Prop where
  rootApart : zr ∉ dataRegs
  recipApart : br ∉ dataRegs
  range : ∀ e<4, 0≤z e ∧ z e<8380417
  root : ∀ e<4, vword (s.v zr) e=BitVec.ofInt 32 (z e)
  recip : ∀ e<4, vword (s.v br) e=BitVec.ofInt 32 (reciprocal (z e))
  q : ∀ e<4, vword (s.v .v31) e=8380417#32

theorem RootIn.frame {s t : State} {zr br : VReg} {z : Nat → Int} (h : RootIn s zr br z)
    (hc : VChg dataRegs s t) : RootIn t zr br z where
  rootApart := h.rootApart
  recipApart := h.recipApart
  range := h.range
  root := by rw [hc.get zr h.rootApart]; exact h.root
  recip := by rw [hc.get br h.recipApart]; exact h.recip
  q := by rw [hc.get .v31 (by decide)]; exact h.q

theorem times_ok {d t zr br : VReg} (hd : d ∈ dataRegs) (ht : t ∈ dataRegs) (hdt : d ≠ t)
    {s : State} {rest : List Instr} {Q : State → Prop} {z : Nat → Int} (hz : RootIn s zr br z)
    (k : ∀ s', VChg [t,d] s s' → s'.v d=fastVector (s.v d) z → WP isa (.block rest) s' Q) :
    WP isa (.block (times d t zr br ++ rest)) s Q := by
  have h31 {r : VReg} (hr : r ∈ dataRegs) : r ≠ .v31 := fun h => absurd (h ▸ hr) (by decide)
  refine fastMul_ok (d := d) (tmp := t) (qr := .v31) hdt (fun h => hz.rootApart (by rw [← h]; exact ht)) (h31 ht)
    (h31 hd) hz.range hz.root hz.recip hz.q fun s' hc hv => k s' hc ?_
  apply vec_ext
  intro e he
  rw [hv e he,fastVector_word _ _ he]

/-- Vectors `i` and `j` after a butterfly. -/
def pairValues (v : Vector (BitVec 128) 8) (i j : Fin 8) (z : Nat → Int) : Vector (BitVec 128) 8 :=
  (v.set i.val (VArr.s4.map2 (fun _ a b => a+b) v[i.val] v[j.val])).set j.val
    (fastVector (VArr.s4.map2 (fun _ a b => a-b) v[i.val] v[j.val]) z)

/-- The bank after butterflies with one root. -/
def groupValues (v : Vector (BitVec 128) 8) (z : Nat → Int) : List (Fin 8 × Fin 8) → Vector (BitVec 128) 8
  | [] => v
  | (i,j)::ps => groupValues (pairValues v i j z) z ps

theorem VChg.sub_data {s t : State} {rs : List VReg} (h : VChg rs s t) (hr : ∀ r∈rs, r∈dataRegs) :
    VChg dataRegs s t := h.mono fun r hm => hr r hm

theorem butterfly_ok {A : Alloc} (hA : AllocOk A) (i j : Fin 8) {zr br : VReg}
    {s : State} {rest : List Instr} {Q : State → Prop} {z : Nat → Int} {v : Vector (BitVec 128) 8}
    (hv : Bank s A.regs v) (hz : RootIn s zr br z)
    (k : ∀ t, VChg dataRegs s t → Bank t (A.next j).regs (pairValues v i j z) → WP isa (.block rest) t Q) :
    WP isa (.block (butterfly A (i,j) zr br ++ rest)) s Q := by
  unfold butterfly
  simp only [List.cons_append,List.nil_append]
  refine renamed_pair_ok (hA.apart i) (hA.apart j) fun a ha hsum hdiff => ?_
  have hs : a.v A.regs[i.val]=VArr.s4.map2 (fun _ x y => x+y) (s.v A.regs[i.val]) (s.v A.regs[j.val]) := by
    apply vec_ext
    intro e he
    rw [hsum e he,VG.AArch64.vword_map2 _ _ _ he]
  have hd : a.v A.free=VArr.s4.map2 (fun _ x y => x-y) (s.v A.regs[i.val]) (s.v A.regs[j.val]) := by
    apply vec_ext
    intro e he
    rw [hdiff e he,VG.AArch64.vword_map2 _ _ _ he]
  have hbank := hv.pair hA.inj i j A.free hA.apart ha hs hd
  have ha' : VChg dataRegs s a := VChg.sub_data ha (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hA.free
    · rw [List.mem_singleton.mp hr]; exact hA.mem i)
  refine times_ok hA.free (hA.mem j) (Ne.symm (hA.apart j)) (hz.frame ha') fun t ht hm => ?_
  refine k t ((ha'.trans (VChg.sub_data ht (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hA.mem j
    · rw [List.mem_singleton.mp hr]; exact hA.free))).mono (by simp)) ?_
  have hn := hA.next j
  intro l
  have hl := hbank l
  change t.v (A.regs.set j.val A.free)[l.val]=(pairValues v i j z)[l.val]
  change a.v (A.regs.set j.val A.free)[l.val]=_ at hl
  by_cases hjl : j = l
  · subst l
    simp only [pairValues,Vector.getElem_set,ite_true] at hl ⊢
    rw [hm,hl]
  · have hjl' : j.val ≠ l.val := fun h => hjl (Fin.ext h)
    have hr : (A.regs.set j.val A.free)[l.val] ∉ [A.regs[j.val],A.free] := by
      simp only [Vector.getElem_set,hjl',ite_false,List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨fun h => hjl (hA.inj h).symm,hA.apart l⟩
    rw [ht.get _ hr,hl]
    simp only [pairValues,Vector.getElem_set,hjl',ite_false]

theorem butterflies_ok (ps : List (Fin 8 × Fin 8)) {A : Alloc} (hA : AllocOk A)
    {zr br : VReg} {s : State} {rest : List Instr} {Q : State → Prop} {z : Nat → Int}
    {v : Vector (BitVec 128) 8} (hv : Bank s A.regs v) (hz : RootIn s zr br z)
    (k : ∀ t, VChg dataRegs s t → Bank t (A.after ps).regs (groupValues v z ps) →
      WP isa (.block rest) t Q) :
    WP isa (.block (butterflies zr br A ps ++ rest)) s Q := by
  induction ps generalizing A s v with
  | nil => exact k s (VChg.refl _ _) hv
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    simp only [butterflies,List.append_assoc]
    refine butterfly_ok hA i j hv hz fun a ha hva => ?_
    refine ih (hA.next j) hva (hz.frame ha) fun t ht hvt => ?_
    exact k t ((ha.trans ht).mono (by simp)) hvt

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

/-! ## Three layers over eight vectors -/

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Inverse (Alloc groups)
open VG.Proof.MlDsa.Pairs

/-- Increasing inverse-layer gaps; the same seven groups occur in each pass. -/
def steps : List (Nat × Nat) := [(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(4,0)]

def leftSide (i k : Nat) : Prop :=
  2*steps[i]!.1*steps[i]!.2≤k ∧ k<2*steps[i]!.1*steps[i]!.2+steps[i]!.1
instance (i k : Nat) : Decidable (leftSide i k) := inferInstanceAs (Decidable (_ ∧ _))
def rightSide (i k : Nat) : Prop :=
  2*steps[i]!.1*steps[i]!.2+steps[i]!.1≤k ∧ k<2*steps[i]!.1*steps[i]!.2+2*steps[i]!.1
instance (i k : Nat) : Decidable (rightSide i k) := inferInstanceAs (Decidable (_ ∧ _))

def leftSource (i : Nat) (k : Fin 8) : Fin 8 :=
  ⟨(if rightSide i k.val then k.val-steps[i]!.1 else k.val)%8,Nat.mod_lt _ (by decide)⟩
def rightSource (i : Nat) (k : Fin 8) : Fin 8 :=
  ⟨(if leftSide i k.val then k.val+steps[i]!.1 else k.val)%8,Nat.mod_lt _ (by decide)⟩

def stageValues (i : Nat) (v : Vector (BitVec 128) 8) (z : Nat → Int) : Vector (BitVec 128) 8 :=
  Vector.ofFn fun k =>
    if leftSide i k.val then VArr.s4.map2 (fun _ a b => a+b) v[(leftSource i k).val] v[(rightSource i k).val]
    else if rightSide i k.val then fastVector
      (VArr.s4.map2 (fun _ a b => a-b) v[(leftSource i k).val] v[(rightSource i k).val]) z
    else v[k.val]

def stagePairs (i : Fin 7) : List (Fin 8 × Fin 8) := groups[i.val]'i.isLt

theorem stagePairs_ne (i : Fin 7) : ∀ p∈stagePairs i, p.1≠p.2 := by
  exact (show ∀ i : Fin 7, ∀ p∈stagePairs i, p.1≠p.2 by decide) i

theorem groupValues_eq (v : Vector (BitVec 128) 8) (z : Nat → Int) (ps : List (Fin 8 × Fin 8)) :
    groupValues v z ps = pairsApply (fun a b => (VArr.s4.map2 (fun _ a b => a+b) a b,
      fastVector (VArr.s4.map2 (fun _ a b => a-b) a b) z)) v ps := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih => obtain ⟨i, j⟩ := p; exact ih _

/-- Which pair of stage `i` holds each entry: a finite fact. -/
theorem stagePairs_pairOf : ∀ i : Fin 7, ∀ k : Fin 8,
    (entries (stagePairs i)).Nodup ∧
    pairOf (stagePairs i) k = (if leftSide i.val k.val ∨ rightSide i.val k.val then
      some (leftSource i.val k, rightSource i.val k) else none) ∧
    (leftSide i.val k.val → leftSource i.val k = k) ∧
    (rightSide i.val k.val → ¬leftSide i.val k.val ∧ leftSource i.val k ≠ k) := by
  decide +kernel

/-- A group's butterflies, one after another, are the layer's values at each vector. -/
theorem groupValues_stage (i : Fin 7) (v : Vector (BitVec 128) 8) (z : Nat → Int) :
    groupValues v z (stagePairs i)=stageValues i.val v z := by
  refine Vector.ext fun k hk => ?_
  obtain ⟨hd, hp, hl, hr⟩ := stagePairs_pairOf i ⟨k, hk⟩
  rw [groupValues_eq, pairsApply_get _ _ hd ⟨k, hk⟩, hp]
  simp only [stageValues, Vector.getElem_ofFn]
  by_cases h1 : leftSide i.val k
  · simp only [h1, true_or, ite_true, hl h1]
  · by_cases h2 : rightSide i.val k
    · simp only [h1, h2, or_true, ite_true, ite_false, (hr h2).2]
    · simp only [h1, h2, or_self, ite_false]

end VG.Proof.MlDsa.AArch64.Optimized.Inverse
