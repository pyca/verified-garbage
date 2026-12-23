module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Ntt
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.OuterRun
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Slice
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.SliceFrame

/-! # The loop over the first three layers' slices -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64
open VG.Impl.MlKem.AArch64 (mov)
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

def outerMemStep (m : Mem) (p : Addr) (z : Nat → Int) : Mem :=
  writeBank (outerValues (readBank m p 128) z steps) p 128 m

def outerPassMem (m : Mem) (p : Addr) (z : Nat → Int) : Nat → Mem
  | 0 => m
  | u+1 => outerMemStep (outerPassMem m p z u) (p+BitVec.ofNat 64 (16*u)) z

def outerOutMemStep (m : Mem) (p src : Addr) (z : Nat → Int) : Mem :=
  writeBank (outerValues (readBank m src 128) z steps) p 128 m

def outerOutPassMem (m : Mem) (p src : Addr) (z : Nat → Int) : Nat → Mem
  | 0 => m
  | u+1 => outerOutMemStep (outerOutPassMem m p src z u) (p+BitVec.ofNat 64 (16*u)) (src+BitVec.ofNat 64 (16*u)) z

theorem outerOutPass_self (m : Mem) (p : Addr) (z : Nat → Int) (N : Nat) :
    outerOutPassMem m p p z N = outerPassMem m p z N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [outerOutPassMem,outerPassMem,ih,outerOutMemStep,outerMemStep]

/-- The slots of the slices at `src` that are read after the slice before them
is stored are apart from it. -/
def SourceApart (p src : Addr) : Prop := ∀ u < 4, ∀ i j : Fin 8,
  (⟨src+BitVec.ofNat 64 (16*(2*u+1)+128*i.val),16⟩ : Region).Disjoint
    ⟨p+BitVec.ofNat 64 (16*(2*u)+128*j.val),16⟩

theorem sourceApart_self (p : Addr) : SourceApart p p := by
  intro u hu i j
  exact Offset.disjoint _ (by omega_using []) (by omega_using [hu]) (by omega_using [hu])

/-- Two slices together leave what one after the other does. -/
theorem outerPairMem_eq (m : Mem) {p src : Addr} (z : Nat → Int) (h : SourceApart p src) {u : Nat} (hu : u<4) :
    outerPairMem (outerOutPassMem m p src z (2*u)) (p+BitVec.ofNat 64 (32*u)) (src+BitVec.ofNat 64 (32*u)) z =
      outerOutPassMem m p src z (2*(u+1)) := by
  have hp (q : Addr) : (q+BitVec.ofNat 64 (32*u))+BitVec.ofNat 64 16 = q+BitVec.ofNat 64 (16*(2*u+1)) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add,show 32*u+16=16*(2*u+1) by omega_using []]
  rw [show 2*(u+1)=2*u+1+1 by omega_using []]
  simp only [outerPairMem,outerOutPassMem,outerOutMemStep,hp,show 16*(2*u)=32*u by omega_using []]
  rw [readBank_writeBank]
  intro i j
  have hd := h u hu i j
  rwa [BitVec.ofNat_add,BitVec.ofNat_add,← BitVec.add_assoc,← BitVec.add_assoc,
    show 16*(2*u)=32*u by omega_using []] at hd

/-! ## The table -/

def expandedRegion (p : Addr) : Region := ⟨p,3904⟩

structure HoistedTable (m : Mem) (p : Addr) (z : Nat → Int) : Prop where
  range : ∀ i < 8, 0 ≤ z (i+1) ∧ z (i+1) < 8380417
  roots : ∀ g < 4, ∀ e < 4,
    vword (m.read (p+BitVec.ofNat 64 (3840+16*g)) 16) e =
      if e%2=0 then BitVec.ofInt 32 (z (2*g+e/2+1))
      else BitVec.ofInt 32 (reciprocal (z (2*g+e/2+1)))

private theorem hoisted_contains (p : Addr) {g : Nat} (hg : g<4) :
    (expandedRegion p).Contains (p+BitVec.ofNat 64 (3840+16*g)) 16 :=
  Offset.contains_base _ (by omega_using [hg]) (by omega_using [hg])

theorem HoistedTable.mem {s : State} {z : Nat → Int} (h : HoistedTable s.mem (s.gpr .x1) z)
    (hr : expandedRegion (s.gpr .x1) ∈ s.rd++s.wr) : HoistedMem s z :=
  ⟨h.range,fun i => ⟨_,hr,hoisted_contains _ i.isLt⟩,h.roots⟩

theorem HoistedTable.frame {m m' : Mem} {p : Addr} {z : Nat → Int} {W : List Region}
    (h : HoistedTable m p z) (hf : Frame W m m') (hd : ∀ r ∈ W, (expandedRegion p).Disjoint r) :
    HoistedTable m' p z := by
  refine ⟨h.range,fun g hg e he => ?_⟩
  rw [hf.read (hoisted_contains p hg) hd (by decide)]
  exact h.roots g hg e he

/-! ## The loop -/

theorem outerOutPass_frame {m : Mem} {p src : Addr} {r : Region} {z : Nat → Int} {N : Nat}
    (hc : ∀ u<N, ∀ i : Fin 8, r.Contains
      ((p+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (128*i.val)) 16) :
    Frame [r] m (outerOutPassMem m p src z N) := by
  induction N with
  | zero => exact Frame.refl _ _
  | succ N ih =>
    have hf := ih (fun u hu i => hc u (by omega_using [hu]) i)
    simp only [outerOutPassMem,outerOutMemStep]
    exact writeBank_frame _ _ _ (by simp) (hc N (by omega_using [])) hf

/-- What moves the loop on to its next two slices. -/
structure OuterAdvance (src : Reg) (ks : List Reg) (adv : List Instr) : Prop where
  table : .x1 ∉ ks
  ok : ∀ s, WP isa (.block adv) s fun t =>
    ((t.gpr .x2 = s.gpr .x2+32 ∧ t.gpr .x5 = s.gpr .x5-1 ∧ t.gpr src = s.gpr src+32 ∧ t.mem = s.mem) ∧
      Keep ks s t) ∧ t.v = s.v

theorem outerAdvance_ok : OuterAdvance .x2 [.x2,.x5]
    [.addImm .x .x2 .x2 32,.subImm .x .x5 .x5 1] := by
  refine ⟨by decide,fun s => ?_⟩
  apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv := rfl)
  arun
  exact ⟨rfl,rfl,rfl⟩

theorem outerOutAdvance_ok : OuterAdvance .x11 [.x2,.x5,.x11]
    [.addImm .x .x2 .x2 32,.addImm .x .x11 .x11 32,.subImm .x .x5 .x5 1] := by
  refine ⟨by decide,fun s => ?_⟩
  apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv := rfl)
  arun
  exact ⟨rfl,rfl,rfl⟩

private theorem slot (q : Addr) (u v b : Nat) :
    ((q+BitVec.ofNat 64 (32*u))+BitVec.ofNat 64 (16*v))+BitVec.ofNat 64 b =
      (q+BitVec.ofNat 64 (16*(2*u+v)))+BitVec.ofNat 64 b := by
  rw [BitVec.add_assoc q,← BitVec.ofNat_add,show 32*u+16*v=16*(2*u+v) by omega_using []]

/-- All eight strided slices, with an exact memory result. The array need not
contain canonical words; only the reciprocal table and access bounds matter. -/
theorem outerLoop_ok (src : Reg) (hsrc : src=.x2 ∨ src=.x11) {ks : List Reg} {adv : List Instr}
    (ha : OuterAdvance src ks adv) {s : State} {z : Nat → Int} {r : Region}
    (hT : HoistedTable s.mem (s.gpr .x1) z) (hq : Modulus s) (hc : s.gpr .x5 = 4)
    (htr : expandedRegion (s.gpr .x1) ∈ s.rd++s.wr) (hr : r ∈ s.wr)
    (hsep : (expandedRegion (s.gpr .x1)).Disjoint r)
    (hd : SourceApart (s.gpr .x2) (s.gpr src))
    (hin : ∀ u < 8, ∀ i : Fin 8, InRegions (s.rd++s.wr)
      ((s.gpr src+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (128*i.val)) 16)
    (hcontains : ∀ u < 8, ∀ i : Fin 8, r.Contains
      ((s.gpr .x2+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (128*i.val)) 16) :
    WP isa (.loop (.block (outerPair src ++ adv)) (.nonzero .x .x5)) s fun t =>
      Keep ks s t ∧ Modulus t ∧ t.mem = outerOutPassMem s.mem (s.gpr .x2) (s.gpr src) z 8 := by
  let I := fun u t => Keep ks s t ∧ Modulus t ∧
    t.gpr .x2 = s.gpr .x2+BitVec.ofNat 64 (32*u) ∧
    t.gpr src = s.gpr src+BitVec.ofNat 64 (32*u) ∧
    t.mem = outerOutPassMem s.mem (s.gpr .x2) (s.gpr src) z (2*u)
  refine WP.mono (VG.Proof.MlDsa.AArch64.Arith.wp_countdown (N := 4) (by decide) (by decide) I ?_ ?_ hc)
    fun t ⟨hk,hq,_,_,hm⟩ => ⟨hk,hq,hm⟩
  · intro u hu t ht _
    rcases ht with ⟨hk,hqt,hp,hs,hm⟩
    have hf : Frame [r] s.mem t.mem := by
      rw [hm]
      exact outerOutPass_frame fun v hv i => hcontains v (by omega_using [hu,hv]) i
    have hTt : HoistedTable t.mem (t.gpr .x1) z := by
      rw [hk.get .x1 ha.table]
      exact hT.frame hf (by intro r' hr'; have he := List.mem_singleton.mp hr'; subst r'; exact hsep)
    have hz := hTt.mem (by simpa only [hk.rd,hk.wr,hk.get .x1 ha.table] using htr)
    refine outerPair_ok src hsrc hz hqt ?_ ?_ fun t₁ ⟨v,hv,hv₁⟩ => ?_
    · intro v hv i
      rw [hk.rd,hk.wr,hs,slot]
      exact hin (2*u+v) (by omega_using [hu,hv]) i
    · intro v hv i
      rw [hk.wr,hp,slot]
      exact ⟨r,hr,hcontains (2*u+v) (by omega_using [hu,hv]) i⟩
    · have hk₁ : Keep [] t t₁ := (hv.keep.trans hv₁.keep).mono
      have hstep (q : Addr) : q+BitVec.ofNat 64 (32*u)+32=q+BitVec.ofNat 64 (32*(u+1)) := by
        rw [show 32*(u+1)=32*u+32 by omega_using [],BitVec.ofNat_add,BitVec.add_assoc]
        rfl
      refine WP.mono (ha.ok t₁) fun t₂ ⟨⟨⟨hp₂,hc₂,hs₂,hm₂⟩,hk₂⟩,hvec₂⟩ => ?_
      refine ⟨⟨((hk.trans hk₁).trans hk₂).mono (by
        intro w hw; simpa only [List.append_nil,List.mem_append,or_self] using hw), ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro e he
        rw [hvec₂,hv₁.v]
        exact hqt.keep hv (by decide) e he
      · rw [hp₂,hk₁.get .x2,hp,hstep]
      · rw [hs₂,hk₁.get src List.not_mem_nil,hs,hstep]
      · rw [hm₂,hv₁.mem,hm,hp,hs]
        exact outerPairMem_eq _ z hd hu
      · rw [hc₂,hk₁.get .x5]
        rfl
  · exact ⟨Keep.refl _ _,hq,by simp,by simp,rfl⟩

theorem outerSetup_ok (s : State) :
    WP isa (.block [mov .x2 .x0,.movz .x .x5 4 0]) s fun t =>
      ((t.gpr .x2=s.gpr .x0 ∧ t.gpr .x5=4 ∧ t.mem=s.mem) ∧ Keep [.x2,.x5] s t) ∧ t.v=s.v := by
  apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv := rfl)
  arun [mov]

theorem outerRenamed_ok {s : State} {z : Nat → Int} {r : Region}
    (hT : HoistedTable s.mem (s.gpr .x1) z) (hq : Modulus s)
    (htr : expandedRegion (s.gpr .x1) ∈ s.rd++s.wr) (hr : r ∈ s.wr)
    (hsep : (expandedRegion (s.gpr .x1)).Disjoint r)
    (hcontains : ∀ u < 8, ∀ i : Fin 8, r.Contains
      ((s.gpr .x0+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (128*i.val)) 16) :
    WP isa outerRenamed s fun t => Keep [.x2,.x5] s t ∧ Modulus t ∧
      t.mem=outerPassMem s.mem (s.gpr .x0) z 8 := by
  refine WP.seq (WP.mono (outerSetup_ok s) fun s₁ ⟨⟨⟨hp₁,hc₁,hm₁⟩,hk₁⟩,hv₁⟩ => ?_)
  refine WP.mono (outerLoop_ok .x2 (Or.inl rfl) outerAdvance_ok (r := r) (z := z)
    (by simpa only [hm₁,hk₁.get .x1] using hT) (by simpa only [Modulus,hv₁] using hq) hc₁
    (by simpa only [hk₁.rd,hk₁.wr,hk₁.get .x1] using htr) (by simpa only [hk₁.wr] using hr)
    (by simpa only [hk₁.get .x1] using hsep) (sourceApart_self _) ?_ (by simpa only [hp₁] using hcontains))
    fun t ⟨hk₂,hq₂,hm₂⟩ => ⟨(hk₁.trans hk₂).mono,hq₂,?_⟩
  · intro u hu i
    rw [hk₁.rd,hk₁.wr,hp₁]
    exact ⟨r,List.mem_append_right _ hr,hcontains u hu i⟩
  · rw [hm₂,hm₁,hp₁,outerOutPass_self]

theorem outerOut_ok {s : State} {z : Nat → Int} {r : Region}
    (hT : HoistedTable s.mem (s.gpr .x1) z) (hq : Modulus s)
    (htr : expandedRegion (s.gpr .x1) ∈ s.rd++s.wr) (hr : r ∈ s.wr)
    (hsep : (expandedRegion (s.gpr .x1)).Disjoint r)
    (hd : SourceApart (s.gpr .x0) (s.gpr .x11))
    (hin : ∀ u < 8, ∀ i : Fin 8, InRegions (s.rd++s.wr)
      ((s.gpr .x11+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (128*i.val)) 16)
    (hcontains : ∀ u < 8, ∀ i : Fin 8, r.Contains
      ((s.gpr .x0+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (128*i.val)) 16) :
    WP isa outerOut s fun t => Keep [.x2,.x5,.x11] s t ∧ Modulus t ∧
      t.mem=outerOutPassMem s.mem (s.gpr .x0) (s.gpr .x11) z 8 := by
  refine WP.seq (WP.mono (outerSetup_ok s) fun s₁ ⟨⟨⟨hp₁,hc₁,hm₁⟩,hk₁⟩,hv₁⟩ => ?_)
  have h11 := hk₁.get .x11
  refine WP.mono (outerLoop_ok .x11 (Or.inr rfl) outerOutAdvance_ok (r := r) (z := z)
    (by simpa only [hm₁,hk₁.get .x1] using hT) (by simpa only [Modulus,hv₁] using hq) hc₁
    (by simpa only [hk₁.rd,hk₁.wr,hk₁.get .x1] using htr) (by simpa only [hk₁.wr] using hr)
    (by simpa only [hk₁.get .x1] using hsep) (by rw [hp₁,h11]; exact hd)
    (by simpa only [hk₁.rd,hk₁.wr,h11] using hin) (by simpa only [hp₁] using hcontains))
    fun t ⟨hk₂,hq₂,hm₂⟩ => ⟨(hk₁.trans hk₂).mono,hq₂,?_⟩
  rw [hm₂,hm₁,hp₁,h11]

end VG.Proof.MlDsa.AArch64.Optimized
