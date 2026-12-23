module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.OuterRun
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Vec

/-! # The forward transform's last five layers, on one slice -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg wp_vop wp_ldrq)
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

/-! ## The roots -/

/-- At `a` are the vector `z` and, after it, its reciprocals. -/
structure RootAt (s : State) (a : Addr) (z : Nat → Int) : Prop where
  range : ∀ e < 4, 0 ≤ z e ∧ z e < 8380417
  read : ∀ b ∈ [0,16], InRegions (s.rd++s.wr) (a+BitVec.ofNat 64 b) 16
  root : ∀ e < 4, vword (s.mem.read a 16) e = BitVec.ofInt 32 (z e)
  bar : ∀ e < 4, vword (s.mem.read (a+BitVec.ofNat 64 16) 16) e = BitVec.ofInt 32 (reciprocal (z e))

/-- The roots of one slice, from `p`. -/
structure SliceRoots (s : State) (p : Addr) (zi zt : Nat → Nat → Nat → Int) : Prop where
  inner : ∀ gap g, ValidGroup gap g → RootAt s (p+BitVec.ofNat 64 (groupOffset gap g)) (zi gap g)
  tail : ∀ g < 4, ∀ len, len=1 ∨ len=2 → RootAt s (p+BitVec.ofNat 64 (laneOffset len g)) (zt g len)

theorem RootAt.keep {vs : List VReg} {s t : State} {a : Addr} {z : Nat → Int} (h : RootAt s a z)
    (hc : VChg vs s t) : RootAt t a z := by
  refine ⟨h.range,?_,?_,?_⟩
  · simpa only [hc.rd,hc.wr] using h.read
  · simpa only [hc.mem] using h.root
  · simpa only [hc.mem] using h.bar

theorem SliceRoots.keep {vs : List VReg} {s t : State} {p : Addr} {zi zt : Nat → Nat → Nat → Int}
    (h : SliceRoots s p zi zt) (hc : VChg vs s t) : SliceRoots t p zi zt :=
  ⟨fun gap g hg => (h.inner gap g hg).keep hc,fun g hg len hl => (h.tail g hg len hl).keep hc⟩

theorem loadRoot_ok (r : Regs) (hne : r.root ≠ r.bar) {off : Nat} (ho : off%16=0 ∧ off+16<65536)
    {s : State} {rest : List Instr} {Q : State → Prop} {a : Addr} {z : Nat → Int}
    (ha : s.gpr .x3+BitVec.ofNat 64 off=a) (h : RootAt s a z)
    (k : ∀ t, VChg [r.root,r.bar] s t → Rooted t r z → WP isa (.block rest) t Q) :
    WP isa (.block (loadRoot r off ++ rest)) s Q := by
  have hb : s.gpr .x3+BitVec.ofNat 64 (off+16)=a+BitVec.ofNat 64 16 := by
    rw [BitVec.ofNat_add,← BitVec.add_assoc,ha]
  refine wp_ldrq (by omega_using [ho]) ha ?_ fun s₁ h₁ => ?_
  · simpa only [BitVec.add_zero] using h.read 0 (by decide)
  refine wp_ldrq (a := a+BitVec.ofNat 64 16) (by omega_using [ho]) (by rw [h₁.gpr]; exact hb) ?_ fun s₂ h₂ => ?_
  · simpa only [h₁.rd,h₁.wr] using h.read 16 (by decide)
  refine k s₂ (h₁.chg.trans h₂.chg) ⟨h.range,?_,?_⟩
  · intro e he
    rw [h₂.get _ (by simpa only [List.mem_singleton] using hne),h₁.v]
    exact h.root e he
  · intro e he
    rw [h₂.v,h₁.mem]
    exact h.bar e he

/-! ## The layers between registers -/

/-- A slice's registers: its live ones and its roots'. -/
def Regs.all (L : List VReg) (r : Regs) : List VReg := [r.root,r.bar] ++ L

theorem Good.rootsApart {L : List VReg} {r : Regs} (h : Good L r) : ∀ v ∈ L, v ∉ [r.root,r.bar] := by
  intro v hv hm
  have n := h.ne hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  exact hm.elim n.1 n.2.1

theorem Good.modulusApart {L : List VReg} {r : Regs} (h : Good L r) : VReg.v16 ∉ Regs.all L r := h.modulus

def innerValues (v : Vector (BitVec 128) 8) (z : Nat → Nat → Nat → Int) : List (Nat × Nat) → Vector (BitVec 128) 8
  | [] => v
  | (gap,g) :: ps => innerValues (coreValues v gap g (z gap g)) z ps

theorem groupOffset_ok {gap g o : Nat} (h : ValidGroup gap g) (ho : o%16=0 ∧ o<32768) :
    (o+groupOffset gap g)%16=0 ∧ o+groupOffset gap g+16<65536 := by
  unfold groupOffset
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ <;> simp <;> omega

theorem innerSteps_ok {L : List VReg} {o : Nat} (ho : o%16=0 ∧ o<32768) {r : Regs} (hr : Good L r)
    (ps : List (Nat × Nat)) (hv : ∀ p ∈ ps, ValidGroup p.1 p.2)
    {s : State} {rest : List Instr} {Q : State → Prop} {v : Vector (BitVec 128) 8} {p : Addr}
    {zi zt : Nat → Nat → Nat → Int} (hp : s.gpr .x3+BitVec.ofNat 64 o=p)
    (hb : Bank s r.data v) (hz : SliceRoots s p zi zt) (hq : Modulus s)
    (k : ∀ t, VChg (Regs.all L r) s t → Bank t (afterSteps r ps).data (innerValues v zi ps) →
      WP isa (.block rest) t Q) :
    WP isa (.block (innerSteps o r ps ++ rest)) s Q := by
  induction ps generalizing r s v with
  | nil => exact k s (VChg.refl _ _) hb
  | cons q ps ih =>
    obtain ⟨gap,g⟩ := q
    have hvg : ValidGroup gap g := hv (gap,g) (by simp)
    simp only [innerSteps,List.append_assoc]
    refine loadRoot_ok r hr.roots (groupOffset_ok hvg ho)
      (by rw [BitVec.ofNat_add,← BitVec.add_assoc,hp]) (hz.inner gap g hvg) fun s₁ hc₁ hR => ?_
    have n16 := List.not_mem_of_not_mem_cons (List.not_mem_of_not_mem_cons hr.modulus)
    have hq₁ := hq.keep hc₁ (fun h => hr.modulus (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
      exact h.elim Or.inl fun h => Or.inr (Or.inl h)))
    refine butterflies_ok hr _ (hb.keep hc₁ fun i => hr.rootsApart _ (hr.data i)) hR hq₁ fun s₂ hc₂ h₂ => ?_
    rw [butterfliesValues _ _ hvg] at h₂
    have root := afterPairs_root r (groupPairs gap g)
    refine ih (hr.pairs _) (fun p hp => hv p (List.mem_cons_of_mem _ hp)) (by rw [hc₂.gpr,hc₁.gpr]; exact hp)
      h₂ ((hz.keep hc₁).keep hc₂) (hq₁.keep hc₂ n16) fun t hc hb => ?_
    refine k t (((hc₁.trans hc₂).trans hc).mono ?_) hb
    intro w hw
    simp only [Regs.all,root.1,root.2,List.mem_append] at hw ⊢
    grind only

/-! ## The layers between lanes -/

def gatherWord (len : Nat) (second : Bool) (a b : BitVec 128) : BitVec 128 :=
  (if len=2 then (if second then VPermOp.trn2 else .trn1)
    else (if second then .uzp2 else .uzp1)).eval (if len=2 then .d2 else .s4) a b

def scatterWord (len : Nat) (second : Bool) (a b : BitVec 128) : BitVec 128 :=
  (if len=2 then (if second then VPermOp.trn2 else .trn1)
    else (if second then .zip2 else .zip1)).eval (if len=2 then .d2 else .s4) a b

def packedResult (len : Nat) (second : Bool) (a b : BitVec 128) (z : Nat → Int) : BitVec 128 :=
  let x := gatherWord len false a b
  let y := fastVector (gatherWord len true a b) z
  scatterWord len second (VArr.s4.map2 (fun _ a b => a+b) x y)
    (VArr.s4.map2 (fun _ a b => a-b) x y)

/-- One layer between the lanes of two registers, its values left where `trn1`
and `trn2` gathered them. -/
def laneResult (len : Nat) (second : Bool) (a b : BitVec 128) (z : Nat → Int) : BitVec 128 :=
  let arr : VArr := if len=2 then .d2 else .s4
  let x := VPermOp.trn1.eval arr a b
  let y := fastVector (VPermOp.trn2.eval arr a b) z
  if second then VArr.s4.map2 (fun _ a b => a-b) x y else VArr.s4.map2 (fun _ a b => a+b) x y

private theorem eval_trn_s4 (x y : BitVec 128) :
    VPermOp.eval .trn1 .s4 x y = ofVWords (vword x 0) (vword y 0) (vword x 2) (vword y 2) ∧
    VPermOp.eval .trn2 .s4 x y = ofVWords (vword x 1) (vword y 1) (vword x 3) (vword y 3) := by
  have sw : ∀ w : BitVec 32, (w.setWidth 128).setWidth 32 = w := fun w => by
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  constructor <;>
  simp only [VPermOp.eval,VArr.lanes,VArr.ofLanes,List.length_cons,List.length_nil,Nat.reduceAdd,
    Nat.reduceDiv,List.range_succ,List.range_zero,List.nil_append,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.append_nil,List.getD_cons_zero,List.getD_cons_succ,
    Nat.mul_zero,Nat.mul_one,sw]

/-- Gathering the last layer's operands straight from the layer before it: no
need to put those lanes back in order first. -/
private theorem gather_scatter (x y : BitVec 128) (second : Bool) :
    gatherWord 1 second (scatterWord 2 false x y) (scatterWord 2 true x y) =
      (if second then VPermOp.trn2 else .trn1).eval .s4 x y := by
  apply VG.AArch64.vec_ext
  intro e he
  have he' : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega_using [he]
  cases second <;> rcases he' with rfl | rfl | rfl | rfl <;>
    simp (disch := decide) [gatherWord,scatterWord,show ¬ (1:Nat)=2 by decide,eval_trn_s4,
      VG.AArch64.vword_ofVWords,VG.Proof.MlKem.AArch64.vword_trn1_d2,VG.Proof.MlKem.AArch64.vword_trn2_d2,
      VG.Proof.MlKem.AArch64.vword_uzp1_s4,VG.Proof.MlKem.AArch64.vword_uzp2_s4]

theorem laneResult_packed (a b : BitVec 128) (z z' : Nat → Int) (second : Bool) :
    scatterWord 1 second
      (laneResult 1 false (laneResult 2 false a b z) (laneResult 2 true a b z) z')
      (laneResult 1 true (laneResult 2 false a b z) (laneResult 2 true a b z) z') =
    packedResult 1 second (packedResult 2 false a b z) (packedResult 2 true a b z) z' := by
  have hx : ∀ s, gatherWord 1 s (packedResult 2 false a b z) (packedResult 2 true a b z) =
      (if s then VPermOp.trn2 else .trn1).eval .s4 (laneResult 2 false a b z) (laneResult 2 true a b z) :=
    fun s => gather_scatter _ _ s
  have step (a b : BitVec 128) (z : Nat → Int) : packedResult 1 second a b z =
      scatterWord 1 second (VArr.s4.map2 (fun _ a b => a+b) (gatherWord 1 false a b) (fastVector (gatherWord 1 true a b) z))
        (VArr.s4.map2 (fun _ a b => a-b) (gatherWord 1 false a b) (fastVector (gatherWord 1 true a b) z)) := rfl
  rw [step,hx,hx]
  rfl

def packedValues (v : Vector (BitVec 128) 8) (i j : Fin 8) (len : Nat) (z : Nat → Int) :
    Vector (BitVec 128) 8 :=
  (v.set i.val (packedResult len false v[i.val] v[j.val] z)).set j.val
    (packedResult len true v[i.val] v[j.val] z)

def laneValues (len : Nat) (zt : Nat → Nat → Nat → Int) (v : Vector (BitVec 128) 8) (g : Fin 4) :
    Vector (BitVec 128) 8 :=
  (v.set (2*g.val) (laneResult len false v[2*g.val] v[2*g.val+1] (zt g.val len))).set (2*g.val+1)
    (laneResult len true v[2*g.val] v[2*g.val+1] (zt g.val len))

def unzipValues (v : Vector (BitVec 128) 8) (g : Fin 4) : Vector (BitVec 128) 8 :=
  (v.set (2*g.val) (scatterWord 1 false v[2*g.val] v[2*g.val+1])).set (2*g.val+1)
    (scatterWord 1 true v[2*g.val] v[2*g.val+1])

/-- Two registers of a bank are written, and nothing else of it. -/
theorem Bank.two {vs : List VReg} {s t : State} {regs : Vector VReg 8} {v : Vector (BitVec 128) 8}
    (h : Bank s regs v) (hc : VChg vs s t) {i j : Nat} (hi : i<8) (hj : j<8) (hij : i≠j) {x y : BitVec 128}
    (hx : t.v regs[i]=x) (hy : t.v regs[j]=y)
    (hn : ∀ k : Fin 8, k.val≠i → k.val≠j → regs[k.val] ∉ vs) : Bank t regs ((v.set i x).set j y) := by
  intro k
  simp only [Vector.getElem_set]
  by_cases hkj : j=k.val
  · subst hkj
    simp only [ite_true]
    exact hy
  · by_cases hki : i=k.val
    · subst hki
      simp only [hkj,ite_false,ite_true]
      exact hx
    · simp only [hkj,hki,ite_false]
      rw [hc.get _ (hn k (Ne.symm hki) (Ne.symm hkj))]
      exact h k

theorem laneOffset_ok {len g o : Nat} (hl : len=1 ∨ len=2) (hg : g<4) (ho : o%16=0 ∧ o<32768) :
    (o+laneOffset len g)%16=0 ∧ o+laneOffset len g+16<65536 := by
  unfold laneOffset
  rcases hl with rfl | rfl <;> simp <;> omega

theorem lanes_ok {L : List VReg} {o : Nat} (ho : o%16=0 ∧ o<32768) {r : Regs} (hr : Good L r)
    {len : Nat} (hl : len=1 ∨ len=2) (g : Fin 4)
    {s : State} {rest : List Instr} {Q : State → Prop} {v : Vector (BitVec 128) 8} {p : Addr}
    {zi zt : Nat → Nat → Nat → Int} (hp : s.gpr .x3+BitVec.ofNat 64 o=p)
    (hb : Bank s r.data v) (hz : SliceRoots s p zi zt) (hq : Modulus s)
    (k : ∀ t, VChg (Regs.all L r) s t → Bank t r.data (laneValues len zt v g) → WP isa (.block rest) t Q) :
    WP isa (.block (lanes o r len g ++ rest)) s Q := by
  let i : Fin 8 := ⟨2*g.val,by omega_using []⟩
  let j : Fin 8 := ⟨2*g.val+1,by omega_using []⟩
  have hij : i≠j := by intro h; have := congrArg Fin.val h; simp only [i,j] at this; omega_using [this]
  have ab : r.data[i.val]≠r.data[j.val] := fun h => hij (hr.injective h)
  have ha := hr.apart i
  have hb' := hr.apart j
  simp only [lanes,List.append_assoc]
  refine loadRoot_ok r hr.roots (laneOffset_ok hl g.isLt ho)
    (by rw [BitVec.ofNat_add,← BitVec.add_assoc,hp]) (hz.tail g.val g.isLt len hl) fun s₁ hc₁ hR => ?_
  have hq₁ := hq.keep hc₁ (fun h => hr.modulus (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    exact h.elim Or.inl fun h => Or.inr (Or.inl h)))
  have b₁ := hb.keep hc₁ fun i => hr.rootsApart _ (hr.data i)
  simp only [List.cons_append,List.nil_append]
  change WP isa (.block (.vop (.perm .trn2 _ r.free r.data[i.val] r.data[j.val]) ::
    .vop (.perm .trn1 _ r.data[i.val] r.data[i.val] r.data[j.val]) :: (r.mul r.free r.data[j.val] ++
      .vop (.sub .s4 r.data[j.val] r.data[i.val] r.free) :: .vop (.add .s4 r.data[i.val] r.data[i.val] r.free) ::
        rest))) s₁ Q
  generalize harr : (if len=2 then VArr.d2 else .s4) = arr
  refine wp_vop (d := r.free) rfl fun s₂ h₂ => wp_vop (d := r.data[i.val]) rfl fun s₃ h₃ => ?_
  have hc₂₃ := h₂.chg.trans h₃.chg
  have hu : s₃.v r.data[i.val] = VPermOp.trn1.eval arr v[i.val] v[j.val] := by
    rw [h₃.v,h₂.get _ ha,h₂.get _ hb',b₁ i,b₁ j]
  have hw : s₃.v r.free = VPermOp.trn2.eval arr v[i.val] v[j.val] := by
    rw [h₃.get _ (Ne.symm ha),h₂.v,b₁ i,b₁ j]
  have hR₃ := hR.keep hc₂₃ (by
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨Ne.symm (hr.ne hr.free).1,Ne.symm (hr.ne (hr.data i)).1⟩) (by
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨Ne.symm (hr.ne hr.free).2.1,Ne.symm (hr.ne (hr.data i)).2.1⟩)
  have hq₃ := hq₁.keep hc₂₃ (by
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨Ne.symm (hr.ne hr.free).2.2,Ne.symm (hr.ne (hr.data i)).2.2⟩)
  refine mul_ok hr hr.free (hr.data j) (Ne.symm hb') hR₃ hq₃ fun s₄ hc₄ hv₄ => ?_
  refine wp_vop (d := r.data[j.val]) rfl fun s₅ h₅ => wp_vop (d := r.data[i.val]) rfl fun s₆ h₆ => ?_
  have hu₄ : s₄.v r.data[i.val] = VPermOp.trn1.eval arr v[i.val] v[j.val] := by
    rw [hc₄.get _ (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨ab,ha⟩),hu]
  rw [hw] at hv₄
  have hc := ((hc₂₃.trans hc₄).trans h₅.chg).trans h₆.chg
  refine k s₆ ((hc₁.trans hc).mono ?_) (b₁.two hc i.isLt j.isLt (fun h => hij (Fin.ext h)) ?_ ?_ ?_)
  · intro w hw
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,Regs.all] at hw ⊢
    have := hr.data i
    have := hr.data j
    have := hr.free
    grind only
  · rw [h₆.v,h₅.get _ ab,h₅.get _ (Ne.symm hb'),hu₄,hv₄,laneResult,harr]
    rfl
  · rw [h₆.get _ (Ne.symm ab),h₅.v,hu₄,hv₄,laneResult,harr]
    rfl
  · intro a hai haj
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
    have n1 : r.data[a.val]≠r.data[i.val] := fun h => hai (congrArg Fin.val (hr.injective h))
    have n2 : r.data[a.val]≠r.data[j.val] := fun h => haj (congrArg Fin.val (hr.injective h))
    have n3 := hr.apart a
    grind only

end VG.Proof.MlDsa.AArch64.Optimized
