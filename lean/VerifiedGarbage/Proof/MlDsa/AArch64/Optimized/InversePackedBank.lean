module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Inverse
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseStage

import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Vec
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Trace

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Inverse (Alloc times packed1 packed2)
open VG.Proof.MlKem.AArch64 (VChg wp_vop)

def gather (len : Nat) (second : Bool) (a b : BitVec 128) : BitVec 128 :=
  (if len=1 then (if second then VPermOp.uzp2 else .uzp1)
    else (if second then .trn2 else .trn1)).eval (if len=1 then .s4 else .d2) a b

def scatter (len : Nat) (second : Bool) (a b : BitVec 128) : BitVec 128 :=
  (if len=1 then (if second then VPermOp.zip2 else .zip1)
    else (if second then .trn2 else .trn1)).eval (if len=1 then .s4 else .d2) a b

def packedResult (len : Nat) (second : Bool) (a b : BitVec 128) (z : Nat → Int) : BitVec 128 :=
  let x := gather len false a b
  let y := gather len true a b
  scatter len second (VArr.s4.map2 (fun _ a b => a+b) x y)
    (fastVector (VArr.s4.map2 (fun _ a b => a-b) x y) z)

open VG.Proof.MlKem.AArch64 in
/-- The second layer's inputs, taken from the first layer's results before those are put in order. -/
theorem gather_scatter (s d : BitVec 128) (second : Bool) :
    (if second then VPermOp.trn2 else .trn1).eval .s4 s d =
      gather 2 second (scatter 1 false s d) (scatter 1 true s d) := by
  apply VG.AArch64.vec_ext
  intro e he
  have z1 k (hk : k<4) := vword_zip1_s4' s d hk
  have z2 k (hk : k<4) := vword_zip2_s4 s d hk
  have four : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega_using [he]
  cases second
  · simp only [gather,scatter,Bool.false_eq_true,ite_true,ite_false,show ¬(2=1) by decide]
    rw [Ntt16.vword_trn1_s4 _ _ he,vword_trn1_d2 _ _ he]
    rcases four with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceLT,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub,Nat.reduceDiv,Nat.reduceEqDiff,
        reduceIte,z1 _ (by decide : 0<4),z1 _ (by decide : 1<4),z2 _ (by decide : 0<4),z2 _ (by decide : 1<4)]
  · simp only [gather,scatter,Bool.false_eq_true,ite_true,ite_false,show ¬(2=1) by decide]
    rw [Ntt16.vword_trn2_s4 _ _ he,vword_trn2_d2 _ _ he]
    rcases four with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceLT,Nat.reduceMod,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceEqDiff,
        reduceIte,z1 _ (by decide : 2<4),z1 _ (by decide : 3<4),z2 _ (by decide : 2<4),z2 _ (by decide : 3<4)]

def packedValues (v : Vector (BitVec 128) 8) (i j : Fin 8) (len : Nat) (z : Nat → Int) :
    Vector (BitVec 128) 8 :=
  (v.set i.val (packedResult len false v[i.val] v[j.val] z)).set j.val
    (packedResult len true v[i.val] v[j.val] z)

/-- What `packed1` leaves of two vectors: the second layer's inputs. -/
def firstHalf (second : Bool) (a b : BitVec 128) (z : Nat → Int) : BitVec 128 :=
  gather 2 second (packedResult 1 false a b z) (packedResult 1 true a b z)

def firstValues (v : Vector (BitVec 128) 8) (i j : Fin 8) (z : Nat → Int) : Vector (BitVec 128) 8 :=
  (v.set i.val (firstHalf false v[i.val] v[j.val] z)).set j.val (firstHalf true v[i.val] v[j.val] z)

/-- What `packed2` leaves of its inputs. -/
def secondHalf (second : Bool) (x y : BitVec 128) (z : Nat → Int) : BitVec 128 :=
  scatter 2 second (VArr.s4.map2 (fun _ a b => a+b) x y)
    (fastVector (VArr.s4.map2 (fun _ a b => a-b) x y) z)

def secondValues (v : Vector (BitVec 128) 8) (i j : Fin 8) (z : Nat → Int) : Vector (BitVec 128) 8 :=
  (v.set i.val (secondHalf false v[i.val] v[j.val] z)).set j.val (secondHalf true v[i.val] v[j.val] z)

/-- Two registers' new vectors, in a bank whose other registers are kept. -/
theorem Bank.two {s t : State} {r r' : Vector VReg 8} {v : Vector (BitVec 128) 8} {i j : Fin 8}
    {x y : BitVec 128} (hb : Bank s r v)
    (hr : ∀ k : Fin 8, k≠i → k≠j → r'[k.val]=r[k.val] ∧ t.v r[k.val]=s.v r[k.val])
    (hi : i≠j → t.v r'[i.val]=x) (hj : t.v r'[j.val]=y) :
    Bank t r' ((v.set i.val x).set j.val y) := by
  intro k
  change t.v r'[k.val]=((v.set i.val x).set j.val y)[k.val]
  simp only [Vector.getElem_set]
  by_cases hjk : j=k
  · subst k
    simp only [ite_true]
    exact hj
  · have hjk' : j.val≠k.val := fun h => hjk (Fin.ext h)
    simp only [hjk',ite_false]
    by_cases hik : i=k
    · subst k
      simp only [ite_true]
      exact hi (Ne.symm hjk)
    · have hik' : i.val≠k.val := fun h => hik (Fin.ext h)
      simp only [hik',ite_false]
      have h := hr k (Ne.symm hik) (Ne.symm hjk)
      rw [h.1,h.2]
      exact hb k

theorem packed1_ok {A : Alloc} (hA : AllocOk A) (i j : Fin 8) (hij : i≠j)
    {s : State} {rest : List Instr} {Q : State → Prop} {z : Nat → Int} {v : Vector (BitVec 128) 8}
    (hv : Bank s A.regs v) (hz : RootIn s .v20 .v21 z)
    (k : ∀ t, VChg dataRegs s t → Bank t (A.next j).regs (firstValues v i j z) → WP isa (.block rest) t Q) :
    WP isa (.block (packed1 A i j ++ rest)) s Q := by
  have hvi : s.v A.regs[i.val]=v[i.val] := hv i
  have hvj : s.v A.regs[j.val]=v[j.val] := hv j
  have hxy : A.regs[i.val]≠A.regs[j.val] := fun h => hij (hA.inj h)
  have hxt := hA.apart i
  have hyt := hA.apart j
  simp only [packed1,List.append_assoc,List.cons_append,List.nil_append]
  refine wp_vop (d := A.free) rfl fun s₁ h₁ => wp_vop (d := A.regs[i.val]) rfl fun s₂ h₂ =>
    wp_vop (d := A.regs[j.val]) rfl fun s₃ h₃ => wp_vop (d := A.regs[i.val]) rfl fun s₄ h₄ => ?_
  have hsub : ∀ {l : List VReg}, (∀ r∈l, r=A.regs[i.val] ∨ r=A.regs[j.val] ∨ r=A.free) → ∀ r∈l, r∈dataRegs :=
    fun h r hr => by
      rcases h r hr with h | h | h
      · rw [h]; exact hA.mem i
      · rw [h]; exact hA.mem j
      · rw [h]; exact hA.free
  have hc₄ : VChg dataRegs s s₄ := VChg.sub_data (((h₁.chg.trans h₂.chg).trans h₃.chg).trans h₄.chg) (hsub (by
    intro r hr
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    grind only))
  have e₁ : s₁.v A.free=gather 1 true v[i.val] v[j.val] := by rw [h₁.v,hvi,hvj]; rfl
  have e₂ : s₂.v A.regs[i.val]=gather 1 false v[i.val] v[j.val] := by
    rw [h₂.v,h₁.get _ hxt,h₁.get _ hyt,hvi,hvj]; rfl
  have e₃ : s₃.v A.regs[j.val]=VArr.s4.map2 (fun _ a b => a-b) (gather 1 false v[i.val] v[j.val])
      (gather 1 true v[i.val] v[j.val]) := by
    rw [h₃.v,e₂,h₂.get _ (Ne.symm hxt),e₁]
  have e₄ : s₄.v A.regs[i.val]=VArr.s4.map2 (fun _ a b => a+b) (gather 1 false v[i.val] v[j.val])
      (gather 1 true v[i.val] v[j.val]) := by
    rw [h₄.v,h₃.get _ hxy,e₂,h₃.get _ (Ne.symm hyt),h₂.get _ (Ne.symm hxt),e₁]
  refine times_ok (hA.mem j) hA.free hyt (hz.frame hc₄) fun s₅ h₅ hm => ?_
  rw [h₄.get _ (Ne.symm hxy),e₃] at hm
  have e₅ : s₅.v A.regs[i.val]=s₄.v A.regs[i.val] := h₅.get _ (by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨hxt,hxy⟩)
  refine wp_vop (d := A.free) rfl fun s₆ h₆ => wp_vop (d := A.regs[i.val]) rfl fun t h₇ => ?_
  have hc₇ : VChg dataRegs s t := (hc₄.trans (VChg.sub_data ((h₅.trans h₆.chg).trans h₇.chg) (hsub (by
    intro r hr
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    grind only)))).mono (by simp)
  refine k t hc₇ (Bank.two hv ?_ ?_ ?_)
  · intro l hli hlj
    have h1 : (A.next j).regs[l.val]=A.regs[l.val] := by
      change (A.regs.set j.val A.free)[l.val]=_
      simp only [Vector.getElem_set,show ¬j.val=l.val from fun h => hlj (Fin.ext h).symm,ite_false]
    have hi' : A.regs[l.val]≠A.regs[i.val] := fun h => hli (hA.inj h)
    have hj' : A.regs[l.val]≠A.regs[j.val] := fun h => hlj (hA.inj h)
    have hf' := hA.apart l
    refine ⟨h1,?_⟩
    rw [h₇.get _ hi',h₆.get _ hf',h₅.get _ (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨hf',hj'⟩),h₄.get _ hi',h₃.get _ hj',h₂.get _ hi',h₁.get _ hf']
  · intro _
    have h1 : (A.next j).regs[i.val]=A.regs[i.val] := by
      change (A.regs.set j.val A.free)[i.val]=_
      simp only [Vector.getElem_set,show ¬j.val=i.val from fun h => hij (Fin.ext h).symm,ite_false]
    rw [h1,h₇.v,h₆.get _ hxt,h₆.get _ hyt,hm,e₅,e₄]
    exact gather_scatter _ _ false
  · have h1 : (A.next j).regs[j.val]=A.free := by
      change (A.regs.set j.val A.free)[j.val]=_
      simp only [Vector.getElem_set,ite_true]
    rw [h1,h₇.get _ (Ne.symm hxt),h₆.v,hm,e₅,e₄]
    exact gather_scatter _ _ true

theorem packed2_ok {A : Alloc} (hA : AllocOk A) (i j : Fin 8) (hij : i≠j)
    {s : State} {rest : List Instr} {Q : State → Prop} {z : Nat → Int} {v : Vector (BitVec 128) 8}
    (hv : Bank s A.regs v) (hz : RootIn s .v20 .v21 z)
    (k : ∀ t, VChg dataRegs s t → Bank t A.regs (secondValues v i j z) → WP isa (.block rest) t Q) :
    WP isa (.block (packed2 A i j ++ rest)) s Q := by
  have hvi : s.v A.regs[i.val]=v[i.val] := hv i
  have hvj : s.v A.regs[j.val]=v[j.val] := hv j
  have hxy : A.regs[i.val]≠A.regs[j.val] := fun h => hij (hA.inj h)
  have hxt := hA.apart i
  have hyt := hA.apart j
  simp only [packed2,List.append_assoc,List.cons_append,List.nil_append]
  refine wp_vop (d := A.free) rfl fun s₁ h₁ => wp_vop (d := A.regs[i.val]) rfl fun s₂ h₂ => ?_
  have hsub : ∀ {l : List VReg}, (∀ r∈l, r=A.regs[i.val] ∨ r=A.regs[j.val] ∨ r=A.free) → ∀ r∈l, r∈dataRegs :=
    fun h r hr => by
      rcases h r hr with h | h | h
      · rw [h]; exact hA.mem i
      · rw [h]; exact hA.mem j
      · rw [h]; exact hA.free
  have hc₂ : VChg dataRegs s s₂ := VChg.sub_data (h₁.chg.trans h₂.chg) (hsub (by
    intro r hr
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    grind only))
  have e₁ : s₂.v A.free=VArr.s4.map2 (fun _ a b => a-b) v[i.val] v[j.val] := by
    rw [h₂.get _ (Ne.symm hxt),h₁.v,hvi,hvj]
  have e₂ : s₂.v A.regs[i.val]=VArr.s4.map2 (fun _ a b => a+b) v[i.val] v[j.val] := by
    rw [h₂.v,h₁.get _ hxt,h₁.get _ hyt,hvi,hvj]
  refine times_ok hA.free (hA.mem j) (Ne.symm hyt) (hz.frame hc₂) fun s₃ h₃ hm => ?_
  rw [e₁] at hm
  have e₃ : s₃.v A.regs[i.val]=s₂.v A.regs[i.val] := h₃.get _ (by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨hxy,hxt⟩)
  refine wp_vop (d := A.regs[j.val]) rfl fun s₄ h₄ => wp_vop (d := A.regs[i.val]) rfl fun t h₅ => ?_
  have hc₅ : VChg dataRegs s t := (hc₂.trans (VChg.sub_data ((h₃.trans h₄.chg).trans h₅.chg) (hsub (by
    intro r hr
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    grind only)))).mono (by simp)
  refine k t hc₅ (Bank.two hv ?_ ?_ ?_)
  · intro l hli hlj
    have hi' : A.regs[l.val]≠A.regs[i.val] := fun h => hli (hA.inj h)
    have hj' : A.regs[l.val]≠A.regs[j.val] := fun h => hlj (hA.inj h)
    have hf' := hA.apart l
    refine ⟨rfl,?_⟩
    rw [h₅.get _ hi',h₄.get _ hj',h₃.get _ (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨hj',hf'⟩),h₂.get _ hi',h₁.get _ hf']
  · intro _
    rw [h₅.v,h₄.get _ hxy,h₄.get _ (Ne.symm hyt),hm,e₃,e₂]
    rfl
  · rw [h₅.get _ (Ne.symm hxy),h₄.v,hm,e₃,e₂]
    rfl

end VG.Proof.MlDsa.AArch64.Optimized.Inverse
