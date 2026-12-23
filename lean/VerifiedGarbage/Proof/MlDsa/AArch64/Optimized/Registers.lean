module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Ntt
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Bank
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Vec

/-! # The forward transform's butterflies on one slice's registers -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg)
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

/-- A slice's values and its free register are among `L`, distinct, and apart
from its root and the modulus. -/
structure Good (L : List VReg) (r : Regs) : Prop where
  injective : Function.Injective (fun i : Fin 8 => r.data[i.val])
  apart : ∀ i : Fin 8, r.data[i.val] ≠ r.free
  data : ∀ i : Fin 8, r.data[i.val] ∈ L
  free : r.free ∈ L
  root : r.root ∉ L
  bar : r.bar ∉ L
  roots : r.root ≠ r.bar
  modulus : VReg.v16 ∉ r.root :: r.bar :: L

theorem Good.move {L : List VReg} {r : Regs} (h : Good L r) (j : Fin 8) : Good L (r.move j) := by
  have hs := rename_shape r.data j r.free h.injective h.apart
  refine ⟨hs.1,hs.2,?_,h.data j,h.root,h.bar,h.roots,h.modulus⟩
  intro k
  change (r.data.set j.val r.free)[k.val] ∈ L
  rw [Vector.getElem_set]
  split
  · exact h.free
  · exact h.data k

theorem Good.pairs {L : List VReg} {r : Regs} (h : Good L r) (ps : List (Fin 8 × Fin 8)) :
    Good L (afterPairs r ps) := by
  induction ps generalizing r with
  | nil => exact h
  | cons p ps ih => exact ih (h.move p.2)

theorem Good.steps {L : List VReg} {r : Regs} (h : Good L r) (ps : List (Nat × Nat)) :
    Good L (afterSteps r ps) := by
  induction ps generalizing r with
  | nil => exact h
  | cons p ps ih => exact ih (h.pairs _)

theorem afterPairs_root (r : Regs) (ps : List (Fin 8 × Fin 8)) :
    (afterPairs r ps).root = r.root ∧ (afterPairs r ps).bar = r.bar := by
  induction ps generalizing r with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih => exact ih (r.move p.2)

theorem Good.ne {L : List VReg} {r : Regs} (h : Good L r) {v : VReg} (hv : v ∈ L) :
    v ≠ r.root ∧ v ≠ r.bar ∧ v ≠ .v16 := by
  refine ⟨fun he => h.root (he ▸ hv),fun he => h.bar (he ▸ hv),fun he => h.modulus ?_⟩
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (he ▸ hv))

/-- The modulus is in `v16`. -/
def Modulus (s : State) : Prop := ∀ e < 4, vword (s.v .v16) e = 8380417#32

theorem Modulus.keep {vs : List VReg} {s t : State} (h : Modulus s) (hc : VChg vs s t)
    (hq : VReg.v16 ∉ vs) : Modulus t := by
  intro e he
  rw [hc.get .v16 hq]
  exact h e he

/-- A slice's root registers hold `z` and its reciprocal, lane by lane. -/
structure Rooted (s : State) (r : Regs) (z : Nat → Int) : Prop where
  range : ∀ e < 4, 0 ≤ z e ∧ z e < 8380417
  root : ∀ e < 4, vword (s.v r.root) e = BitVec.ofInt 32 (z e)
  bar : ∀ e < 4, vword (s.v r.bar) e = BitVec.ofInt 32 (reciprocal (z e))

theorem Rooted.keep {vs : List VReg} {s t : State} {r : Regs} {z : Nat → Int} (h : Rooted s r z)
    (hc : VChg vs s t) (hr : r.root ∉ vs) (hb : r.bar ∉ vs) : Rooted t r z := by
  refine ⟨h.range,?_,?_⟩
  · intro e he
    rw [hc.get _ hr]
    exact h.root e he
  · intro e he
    rw [hc.get _ hb]
    exact h.bar e he

theorem Bank.keep {vs : List VReg} {s t : State} {regs : Vector VReg 8} {v : Vector (BitVec 128) 8}
    (h : Bank s regs v) (hc : VChg vs s t) (hr : ∀ i : Fin 8, regs[i.val] ∉ vs) : Bank t regs v := by
  intro i
  rw [hc.get _ (hr i)]
  exact h i

/-- A product by the root, in place; `q` takes the quotient. -/
theorem mul_ok {L : List VReg} {r : Regs} (hr : Good L r) {d q : VReg} (hd : d ∈ L) (hf : q ∈ L) (hdq : d ≠ q)
    {s : State} {rest : List Instr} {Q : State → Prop} {z : Nat → Int}
    (hz : Rooted s r z) (hq : Modulus s)
    (k : ∀ t, VChg [q,d] s t → t.v d = fastVector (s.v d) z → WP isa (.block rest) t Q) :
    WP isa (.block (r.mul d q ++ rest)) s Q := by
  have n := hr.ne hf
  refine fastMul_ok hdq n.1 n.2.2 (hr.ne hd).2.2 hz.range hz.root hz.bar hq fun t hc hv => k t hc ?_
  apply VG.AArch64.vec_ext
  intro e he
  rw [hv e he,fastVector_word _ _ he]

def pairValues (v : Vector (BitVec 128) 8) (i j : Fin 8) : Vector (BitVec 128) 8 :=
  (v.set i.val (VArr.s4.map2 (fun _ a b => a + b) v[i.val] v[j.val])).set j.val
    (VArr.s4.map2 (fun _ a b => a - b) v[i.val] v[j.val])

/-- One butterfly's values: `j` multiplied, then the sum and the difference. -/
def butterflyValues (v : Vector (BitVec 128) 8) (z : Nat → Int) (p : Fin 8 × Fin 8) :
    Vector (BitVec 128) 8 := pairValues (productValues v [p.2] z) p.1 p.2

theorem butterfly_ok {L : List VReg} {r : Regs} (hr : Good L r) (p : Fin 8 × Fin 8)
    {s : State} {rest : List Instr} {Q : State → Prop} {v : Vector (BitVec 128) 8} {z : Nat → Int}
    (h : Bank s r.data v) (hz : Rooted s r z) (hq : Modulus s)
    (k : ∀ t, VChg L s t → Bank t (r.move p.2).data (butterflyValues v z p) → WP isa (.block rest) t Q) :
    WP isa (.block (butterfly r p ++ rest)) s Q := by
  simp only [butterfly,List.append_assoc]
  refine mul_ok hr (hr.data p.2) hr.free (hr.apart p.2) hz hq fun s₁ hc₁ hv₁ => ?_
  have h₁ : Bank s₁ r.data (productValues v [p.2] z) := by
    refine h.products hr.injective [p.2] [r.free] z
      (fun i => by simpa only [List.mem_singleton] using hr.apart i) hc₁ ?_
    intro i hi e he
    have hi' := List.mem_singleton.mp hi
    subst i
    rw [hv₁,fastVector_word _ _ he]
  simp only [List.cons_append,List.nil_append]
  refine renamed_pair_ok (hr.apart p.1) (hr.apart p.2) fun s₂ hc₂ ha hb => ?_
  refine k s₂ ((hc₁.trans hc₂).mono ?_) (h₁.pair hr.injective p.1 p.2 r.free hr.apart hc₂ ?_ ?_)
  · intro w hw
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hr.free
    · exact hr.data p.2
    · exact hr.free
    · exact hr.data p.1
  · apply VG.AArch64.vec_ext
    intro e he
    rw [ha e he,VG.AArch64.vword_map2 _ _ _ he]
  · apply VG.AArch64.vec_ext
    intro e he
    rw [hb e he,VG.AArch64.vword_map2 _ _ _ he]

theorem butterflies_ok {L : List VReg} {r : Regs} (hr : Good L r) (ps : List (Fin 8 × Fin 8))
    {s : State} {rest : List Instr} {Q : State → Prop} {v : Vector (BitVec 128) 8} {z : Nat → Int}
    (h : Bank s r.data v) (hz : Rooted s r z) (hq : Modulus s)
    (k : ∀ t, VChg L s t → Bank t (afterPairs r ps).data (ps.foldl (butterflyValues · z ·) v) →
      WP isa (.block rest) t Q) :
    WP isa (.block (butterflies r ps ++ rest)) s Q := by
  induction ps generalizing r s v with
  | nil => exact k s (VChg.refl _ _) h
  | cons p ps ih =>
    simp only [butterflies,List.append_assoc]
    refine butterfly_ok hr p h hz hq fun s₁ hc₁ h₁ => ?_
    have hz₁ := hz.keep hc₁ hr.root hr.bar
    refine ih (hr.move p.2) h₁ ⟨hz₁.range,hz₁.root,hz₁.bar⟩ (hq.keep hc₁ ?_) fun s₂ hc₂ h₂ => ?_
    · exact fun hm => hr.modulus (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    · exact k s₂ ((hc₁.trans hc₂).mono (by
        intro w hw; simpa only [List.mem_append,or_self] using hw)) h₂

/-! ## A group's values, all products first -/

def ValidGroup (gap group : Nat) : Prop :=
  (gap = 4 ∧ group = 0) ∨ (gap = 2 ∧ (group = 0 ∨ group = 1)) ∨ (gap = 1 ∧ group < 4)

def afterValues (values : Vector (BitVec 128) 8) : List (Fin 8 × Fin 8) → Vector (BitVec 128) 8
  | [] => values
  | (i,j) :: ps => afterValues (pairValues values i j) ps

def coreValues (v : Vector (BitVec 128) 8) (gap group : Nat) (z : Nat → Int) : Vector (BitVec 128) 8 :=
  afterValues (productValues v ((groupPairs gap group).map Prod.snd) z) (groupPairs gap group)

/-- The butterflies of a group touch different values, so the products may as
well all come first. -/
theorem butterfliesValues (v : Vector (BitVec 128) 8) (z : Nat → Int) {gap g : Nat} (h : ValidGroup gap g) :
    (groupPairs gap g).foldl (butterflyValues · z ·) v = coreValues v gap g z := by
  have all : ∀ p ∈ [(4,0),(2,0),(2,1),(1,0),(1,1),(1,2),(1,3)],
      (groupPairs p.1 p.2).foldl (butterflyValues · z ·) v = coreValues v p.1 p.2 z := by
    generalize hf : (fun x => fastVector x z) = f
    have l3 : (3 : Fin 8).val = 3 := rfl
    have l4 : (4 : Fin 8).val = 4 := rfl
    have l5 : (5 : Fin 8).val = 5 := rfl
    have l6 : (6 : Fin 8).val = 6 := rfl
    have l7 : (7 : Fin 8).val = 7 := rfl
    have hf' : ∀ x, fastVector x z = f x := fun x => congrFun hf x
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (apply Vector.ext
       intro i hi
       have hi' : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega_using [hi]
       rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
         simp [groupPairs,butterflyValues,coreValues,afterValues,pairValues,productValues,hf',
           Vector.getElem_set,l3,l4,l5,l6,l7])
  refine all (gap,g) ?_
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩ | ⟨rfl,hg⟩
  · decide
  · decide
  · decide
  · have h : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega_using [hg]
    rcases h with rfl | rfl | rfl | rfl <;> decide

theorem steps_valid : ∀ p ∈ Impl.MlDsa.AArch64.Optimized.Ntt.steps, ValidGroup p.1 p.2 := by
  simp only [Impl.MlDsa.AArch64.Optimized.Ntt.steps,List.mem_cons,List.not_mem_nil,or_false]
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ValidGroup]

end VG.Proof.MlDsa.AArch64.Optimized
