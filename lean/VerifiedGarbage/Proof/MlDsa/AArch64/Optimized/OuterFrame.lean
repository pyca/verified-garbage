module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InnerRun
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.OuterLoop
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PackedBank
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Slice
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.SliceFrame

/-! # The table of the last five layers' roots, and what the passes write -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

def innerOffset (gap : Nat) : Nat := if gap=4 then 0 else if gap=2 then 32 else 96

def tailOffset (len : Nat) : Nat := if len=2 then 224 else 352

def rootAddress (p : Addr) (u offset g b : Nat) : Addr :=
  p+BitVec.ofNat 64 (480*u+offset+32*g+b)

theorem inner_contains (p : Addr) {u gap g b : Nat} (hu : u<8) (hg : ValidGroup gap g)
    (hb : b=0 ∨ b=16) : (expandedRegion p).Contains (rootAddress p u (innerOffset gap) g b) 16 := by
  have h : 480*u+innerOffset gap+32*g+b+16 ≤ 3904 := by
    rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ <;>
      simp only [innerOffset,ite_true,show ¬2=4 by decide,show ¬1=4 by decide,show ¬1=2 by decide,ite_false] <;> omega_arith
  exact Offset.contains_base p h (by omega_using [h])

theorem tail_contains (p : Addr) {u len g b : Nat} (hu : u<8) (hg : g<4)
    (hl : len=1 ∨ len=2) (hb : b=0 ∨ b=16) :
    (expandedRegion p).Contains (rootAddress p u (tailOffset len) g b) 16 := by
  have h : 480*u+tailOffset len+32*g+b+16 ≤ 3904 := by
    rcases hl with rfl | rfl <;> simp only [tailOffset,show ¬1=2 by decide,ite_false,ite_true] <;> omega_using [hu, hg, hb]
  exact Offset.contains_base p h (by omega_using [h])

/-- Logical values of the immutable prearranged inner table, independent of
its assembler symbol or host allocation. -/
structure RootTable (m : Mem) (p : Addr) (zi zt : Nat → Nat → Nat → Nat → Int) : Prop where
  inner_range : ∀ u < 8, ∀ gap g, ValidGroup gap g → ∀ e < 4,
    0 ≤ zi u gap g e ∧ zi u gap g e < 8380417
  tail_range : ∀ u < 8, ∀ g < 4, ∀ len, len=1 ∨ len=2 → ∀ e < 4,
    0 ≤ zt u g len e ∧ zt u g len e < 8380417
  inner_root : ∀ u < 8, ∀ gap g, ValidGroup gap g → ∀ e < 4,
    vword (m.read (rootAddress p u (innerOffset gap) g 0) 16) e = BitVec.ofInt 32 (zi u gap g e)
  inner_reciprocal : ∀ u < 8, ∀ gap g, ValidGroup gap g → ∀ e < 4,
    vword (m.read (rootAddress p u (innerOffset gap) g 16) 16) e =
      BitVec.ofInt 32 (reciprocal (zi u gap g e))
  tail_root : ∀ u < 8, ∀ g < 4, ∀ len, len=1 ∨ len=2 → ∀ e < 4,
    vword (m.read (rootAddress p u (tailOffset len) g 0) 16) e = BitVec.ofInt 32 (zt u g len e)
  tail_reciprocal : ∀ u < 8, ∀ g < 4, ∀ len, len=1 ∨ len=2 → ∀ e < 4,
    vword (m.read (rootAddress p u (tailOffset len) g 16) 16) e =
      BitVec.ofInt 32 (reciprocal (zt u g len e))

theorem RootTable.frame {m m' : Mem} {p : Addr} {zi zt : Nat → Nat → Nat → Nat → Int}
    {W : List Region} (h : RootTable m p zi zt) (hf : Frame W m m')
    (hd : ∀ r ∈ W, (expandedRegion p).Disjoint r) : RootTable m' p zi zt := by
  refine ⟨h.inner_range,h.tail_range,?_,?_,?_,?_⟩
  · intro u hu gap g hg e he
    rw [hf.read (inner_contains p hu hg (Or.inl rfl)) hd (by decide)]
    exact h.inner_root u hu gap g hg e he
  · intro u hu gap g hg e he
    rw [hf.read (inner_contains p hu hg (Or.inr rfl)) hd (by decide)]
    exact h.inner_reciprocal u hu gap g hg e he
  · intro u hu g hg len hl e he
    rw [hf.read (tail_contains p hu hg hl (Or.inl rfl)) hd (by decide)]
    exact h.tail_root u hu g hg len hl e he
  · intro u hu g hg len hl e he
    rw [hf.read (tail_contains p hu hg hl (Or.inr rfl)) hd (by decide)]
    exact h.tail_reciprocal u hu g hg len hl e he

private theorem root_at {s : State} {p : Addr} {u offset g : Nat} {z : Nat → Int}
    (hr : expandedRegion p ∈ s.rd++s.wr)
    (hc : ∀ b, b=0 ∨ b=16 → (expandedRegion p).Contains (rootAddress p u offset g b) 16)
    (range : ∀ e < 4, 0 ≤ z e ∧ z e < 8380417)
    (root : ∀ e < 4, vword (s.mem.read (rootAddress p u offset g 0) 16) e = BitVec.ofInt 32 (z e))
    (bar : ∀ e < 4, vword (s.mem.read (rootAddress p u offset g 16) 16) e = BitVec.ofInt 32 (reciprocal (z e))) :
    RootAt s (p+BitVec.ofNat 64 (480*u)+BitVec.ofNat 64 (offset+32*g)) z := by
  have ha (b : Nat) : p+BitVec.ofNat 64 (480*u)+BitVec.ofNat 64 (offset+32*g)+BitVec.ofNat 64 b =
      rootAddress p u offset g b := by
    simp only [rootAddress,BitVec.ofNat_add,BitVec.add_assoc]
  have h0 : p+BitVec.ofNat 64 (480*u)+BitVec.ofNat 64 (offset+32*g) = rootAddress p u offset g 0 := by
    rw [← ha 0]
    exact (BitVec.add_zero _).symm
  refine ⟨range,?_,by rw [h0]; exact root,by rw [ha]; exact bar⟩
  intro b hb
  rw [ha]
  exact ⟨_,hr,hc b (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hb)⟩

theorem RootTable.slice {s : State} {p : Addr} {u : Nat} {zi zt : Nat → Nat → Nat → Nat → Int}
    (h : RootTable s.mem p zi zt) (hu : u<8) (hr : expandedRegion p ∈ s.rd++s.wr) :
    SliceRoots s (p+BitVec.ofNat 64 (480*u)) (zi u) (zt u) :=
  ⟨fun gap g hg => root_at hr (fun _ hb => inner_contains p hu hg hb) (h.inner_range u hu gap g hg)
      (h.inner_root u hu gap g hg) (h.inner_reciprocal u hu gap g hg),
    fun g hg len hl => root_at hr (fun _ hb => tail_contains p hu hg hl hb) (h.tail_range u hu g hg len hl)
      (h.tail_root u hu g hg len hl) (h.tail_reciprocal u hu g hg len hl)⟩

theorem outerPass_frame {m : Mem} {p : Addr} {r : Region} {z : Nat → Int} {N : Nat}
    (hcontains : ∀ u < N, ∀ i : Fin 8, r.Contains
      ((p+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (128*i.val)) 16) :
    Frame [r] m (outerPassMem m p z N) := by
  induction N with
  | zero => exact Frame.refl _ _
  | succ N ih =>
    have hframe := ih (fun u hu i => hcontains u (by omega_using [hu]) i)
    simp only [outerPassMem,outerMemStep]
    exact writeBank_frame _ _ _ (by simp) (hcontains N (by omega_using [])) hframe

def outputRegion (p : Addr) : Region := ⟨p,1024⟩

theorem outer_contains (p : Addr) {u : Nat} (hu : u<8) (i : Fin 8) :
    (outputRegion p).Contains ((p+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (128*i.val)) 16 := by
  rw [BitVec.add_assoc,←BitVec.ofNat_add]
  exact Offset.contains_base p (by omega_using [hu]) (by omega_using [hu])

theorem inner_output_contains (p : Addr) {u : Nat} (hu : u<8) (i : Fin 8) :
    (outputRegion p).Contains ((p+BitVec.ofNat 64 (128*u))+BitVec.ofNat 64 (16*i.val)) 16 := by
  rw [BitVec.add_assoc,←BitVec.ofNat_add]
  exact Offset.contains_base p (by omega_using [hu]) (by omega_using [hu])

end VG.Proof.MlDsa.AArch64.Optimized
