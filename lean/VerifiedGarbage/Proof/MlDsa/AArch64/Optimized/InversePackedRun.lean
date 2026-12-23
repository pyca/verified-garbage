module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Inverse
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InversePackedBank
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseStage
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTableConstants
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTableWords


/-! ### `MlDsa.AArch64.Optimized.InverseTableMemory`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.InverseTable
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Inverse

/-- The immutable inverse table's actual packed artifact data. -/
def Artifact (m : Mem) (p : Addr) : Prop :=
  ∀ i<488, m.readW (p+BitVec.ofNat 64 (8*i)) 64=expandedWords[i]!

def Words (m : Mem) (p : Addr) : Prop :=
  ∀ k<976, m.readW (p+BitVec.ofNat 64 (4*k)) 32=BitVec.ofNat 32 expandedVals[k]!

theorem Artifact.words {m : Mem} {p : Addr} (h : Artifact m p) : Words m p := by
  intro k hk
  have hi : k/2<488 := by omega_using [hk]
  have hv := h (k/2) hi
  have hr : k%2=0 ∨ k%2=1 := by omega_using []
  rcases hr with hr | hr
  · have he : k=2*(k/2) := by omega_using [hr]
    have hx := congrArg (fun v : BitVec 64 => v.extractLsb' 0 32) hv
    rw [readW64_lo,expandedWords_low hi] at hx
    simpa only [show 8*(k/2)=4*k by omega_using [hr],← he] using hx
  · have he : k=2*(k/2)+1 := by omega_using [hr]
    have hx := congrArg (fun v : BitVec 64 => v.extractLsb' 32 32) hv
    rw [readW64_hi,expandedWords_high hi,BitVec.add_assoc,
      ← BitVec.ofNat_add (8*(k/2)) 4] at hx
    simpa only [show 8*(k/2)+4=4*k by omega_using [hr],← he] using hx

theorem Words.vector {m : Mem} {p : Addr} (h : Words m p)
    {k e : Nat} (hk : k+4≤976) (he : e<4) :
    vword (m.read (p+BitVec.ofNat 64 (4*k)) 16) e=BitVec.ofNat 32 expandedVals[k+e]! := by
  rw [VG.Proof.MlDsa.AArch64.Arith.Neon.vword_read16 _ _ he,
    BitVec.add_assoc,← BitVec.ofNat_add,← Nat.mul_add]
  exact h _ (by omega_using [hk, he])

/-- A pair of SIMD loads selects a root and its reciprocal from one row. -/
theorem Words.row {m : Mem} {p : Addr} (h : Words m p)
    {u off g e root : Nat} (ho : off%4=0) (he : e<4)
    (hb : 480*u+off+32*g+32≤3904)
    (hv : expandedVals[120*u+off/4+8*g+e]! = z root ∧
      expandedVals[120*u+off/4+8*g+e+4]! = bar (z root)) :
    vword (m.read (p+BitVec.ofNat 64 (480*u+off+32*g)) 16) e=BitVec.ofNat 32 (z root) ∧
    vword (m.read (p+BitVec.ofNat 64 (480*u+off+32*g+16)) 16) e=BitVec.ofNat 32 (bar (z root)) := by
  have h0 : 480*u+off+32*g=4*(120*u+off/4+8*g) := by omega_using [ho]
  have h1 : 480*u+off+32*g+16=4*(120*u+off/4+8*g+4) := by omega_using [ho]
  constructor
  · rw [h0,h.vector (by omega_using [hb]) he,hv.1]
  · rw [h1,h.vector (by omega_using [hb]) he]
    rw [show 120*u+off/4+8*g+4+e=120*u+off/4+8*g+e+4 by omega_using [],hv.2]

end VG.Proof.MlDsa.AArch64.Optimized.InverseTable

end

end

/-! ## From `InverseTableDecode.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.InverseTable
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Inverse

theorem Words.layer1 {m : Mem} {p : Addr} (h : Words m p)
    {u g e : Nat} (hu : u<8) (hg : g<4) (he : e<4) :
    vword (m.read (p+BitVec.ofNat 64 (480*u+0+32*g)) 16) e=BitVec.ofNat 32 (z (255-16*u-4*g-e)) ∧
    vword (m.read (p+BitVec.ofNat 64 (480*u+0+32*g+16)) 16) e=BitVec.ofNat 32 (bar (z (255-16*u-4*g-e))) := by
  exact h.row (by decide) he (by omega_using [hu, hg]) (layer1_values hu hg he)

theorem Words.layer2 {m : Mem} {p : Addr} (h : Words m p)
    {u g e : Nat} (hu : u<8) (hg : g<4) (he : e<4) :
    vword (m.read (p+BitVec.ofNat 64 (480*u+128+32*g)) 16) e=BitVec.ofNat 32 (z (127-8*u-2*g-e/2)) ∧
    vword (m.read (p+BitVec.ofNat 64 (480*u+128+32*g+16)) 16) e=BitVec.ofNat 32 (bar (z (127-8*u-2*g-e/2))) := by
  exact h.row (by decide) he (by omega_using [hu, hg]) (layer2_values hu hg he)

theorem Words.layer4 {m : Mem} {p : Addr} (h : Words m p)
    {u g e : Nat} (hu : u<8) (hg : g<4) (he : e<4) :
    vword (m.read (p+BitVec.ofNat 64 (480*u+256+32*g)) 16) e=BitVec.ofNat 32 (z (63-4*u-g)) ∧
    vword (m.read (p+BitVec.ofNat 64 (480*u+256+32*g+16)) 16) e=BitVec.ofNat 32 (bar (z (63-4*u-g))) := by
  exact h.row (by decide) he (by omega_using [hu, hg]) (layer4_values hu hg he)

theorem Words.layer8 {m : Mem} {p : Addr} (h : Words m p)
    {u g e : Nat} (hu : u<8) (hg : g<2) (he : e<4) :
    vword (m.read (p+BitVec.ofNat 64 (480*u+384+32*g)) 16) e=BitVec.ofNat 32 (z (31-2*u-g)) ∧
    vword (m.read (p+BitVec.ofNat 64 (480*u+384+32*g+16)) 16) e=BitVec.ofNat 32 (bar (z (31-2*u-g))) := by
  exact h.row (by decide) he (by omega_using [hu, hg]) (layer8_values hu hg he)

theorem Words.layer16 {m : Mem} {p : Addr} (h : Words m p)
    {u e : Nat} (hu : u<8) (he : e<4) :
    vword (m.read (p+BitVec.ofNat 64 (480*u+448)) 16) e=BitVec.ofNat 32 (z (15-u)) ∧
    vword (m.read (p+BitVec.ofNat 64 (480*u+464)) 16) e=BitVec.ofNat 32 (bar (z (15-u))) := by
  exact h.row (g := 0) (off := 448) (by decide) he (by omega_using [hu]) (layer16_values hu he)

theorem Words.tail {m : Mem} {p : Addr} (h : Words m p)
    {j e : Nat} (hj : j<2) (he : e<4) :
    vword (m.read (p+BitVec.ofNat 64 (3840+16*j)) 16) e=BitVec.ofNat 32 (z (7-(4*j+e))) ∧
    vword (m.read (p+BitVec.ofNat 64 (3872+16*j)) 16) e=BitVec.ofNat 32 (bar (z (7-(4*j+e)))) := by
  have hv := tail_values (j := 4*j+e) (by omega_using [hj, he])
  have h0 : 3840+16*j=4*(960+4*j) := by omega_using []
  have h1 : 3872+16*j=4*(968+4*j) := by omega_using []
  constructor
  · rw [h0,h.vector (by omega_using [hj]) he,show 960+4*j+e=960+(4*j+e) by omega_using [],hv.1]
  · rw [h1,h.vector (by omega_using [hj]) he,show 968+4*j+e=968+(4*j+e) by omega_using [],hv.2]

end VG.Proof.MlDsa.AArch64.Optimized.InverseTable

end

/-! ## From `InverseRoots.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg wp_vop wp_ldrq)

/-- Static table root and reciprocal, loaded without touching the live bank. -/
theorem rootLoads_ok (off : Nat) (ha : off%16=0) (hi : off+16<65536)
    {s : State} {rest : List Instr} {Q : State → Prop}
    (hr : InRegions (s.rd++s.wr) (s.gpr .x1+BitVec.ofNat 64 off) 16)
    (hb : InRegions (s.rd++s.wr) (s.gpr .x1+BitVec.ofNat 64 (off+16)) 16)
    (k : ∀ t, VChg [.v20,.v21] s t →
      t.v .v20=s.mem.read (s.gpr .x1+BitVec.ofNat 64 off) 16 →
      t.v .v21=s.mem.read (s.gpr .x1+BitVec.ofNat 64 (off+16)) 16 → WP isa (.block rest) t Q) :
    WP isa (.block (.ldrq .v20 .x1 off :: .ldrq .v21 .x1 (off+16) :: rest)) s Q := by
  refine wp_ldrq (by omega_using [ha, hi]) rfl hr fun a h₁ => ?_
  refine wp_ldrq (by omega_using [ha, hi]) rfl ?_ fun t h₂ => ?_
  · simpa only [h₁.rd,h₁.wr,h₁.gpr] using hb
  · refine k t (h₁.chg.trans h₂.chg) ?_ ?_
    · rw [h₂.get .v20,h₁.v]
    · rw [h₂.v,h₁.mem,h₁.gpr]

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Inverse (Alloc tableRoot packed1 packed2)
open VG.Proof.MlKem.AArch64 (VChg)

def packedOffset (g len : Nat) : Nat := (if len=1 then 0 else 128)+32*g

structure PackedRoots (s : State) (z : Nat → Nat → Nat → Int) : Prop where
  q : ∀ e<4, vword (s.v .v31) e=8380417#32
  range : ∀ g<4, ∀ len, len=1 ∨ len=2 → ∀ e<4, 0≤z g len e ∧ z g len e<8380417
  read : ∀ g<4, ∀ len, len=1 ∨ len=2 → ∀ b, b=0 ∨ b=16 →
    InRegions (s.rd++s.wr) (s.gpr .x1+BitVec.ofNat 64 (packedOffset g len+b)) 16
  root : ∀ g<4, ∀ len, len=1 ∨ len=2 → ∀ e<4,
    vword (s.mem.read (s.gpr .x1+BitVec.ofNat 64 (packedOffset g len)) 16) e=BitVec.ofInt 32 (z g len e)
  recip : ∀ g<4, ∀ len, len=1 ∨ len=2 → ∀ e<4,
    vword (s.mem.read (s.gpr .x1+BitVec.ofNat 64 (packedOffset g len+16)) 16) e=BitVec.ofInt 32 (reciprocal (z g len e))

theorem PackedRoots.frame {s t : State} {z : Nat → Nat → Nat → Int} {clob : List VReg}
    (h : PackedRoots s z) (hc : VChg clob s t) (hq : .v31∉clob) : PackedRoots t z := by
  refine ⟨?_,h.range,?_,?_,?_⟩
  · intro e he
    rw [hc.get .v31 hq]
    exact h.q e he
  · simpa only [hc.rd,hc.wr,hc.gpr] using h.read
  · simpa only [hc.mem,hc.gpr] using h.root
  · simpa only [hc.mem,hc.gpr] using h.recip

def packedSteps : List (Fin 4 × Nat) := [(0,1),(1,1),(2,1),(3,1),(0,2),(1,2),(2,2),(3,2)]

def packedRunValues (v : Vector (BitVec 128) 8) (z : Nat → Nat → Nat → Int) :
    List (Fin 4 × Nat) → Vector (BitVec 128) 8
  | [] => v
  | (g,len)::ps => packedRunValues
      (packedValues v ⟨2*g.val,by omega_using []⟩ ⟨2*g.val+1,by omega_using []⟩ len (z g.val len)) z ps

/-- The two vectors of a packed butterfly. -/
def packLeft (g : Fin 4) : Fin 8 := ⟨2*g.val,by omega_using []⟩
def packRight (g : Fin 4) : Fin 8 := ⟨2*g.val+1,by omega_using []⟩

theorem pack_ne (g : Fin 4) : packLeft g≠packRight g := by
  intro h
  have := congrArg Fin.val h
  simp only [packLeft,packRight] at this
  omega_using [this]

/-- A packed layer's root and reciprocal, loaded from the table. -/
theorem packedLoad_ok (g : Fin 4) (len : Nat) (hl : len=1 ∨ len=2)
    {s : State} {rest : List Instr} {Q : State → Prop} {z : Nat → Nat → Nat → Int} {A : Alloc} (hA : AllocOk A)
    {v : Vector (BitVec 128) 8} (hv : Bank s A.regs v) (hr : PackedRoots s z)
    (k : ∀ t, VChg [.v20,.v21] s t → PackedRoots t z → RootIn t .v20 .v21 (z g.val len) →
      Bank t A.regs v → WP isa (.block rest) t Q) :
    WP isa (.block ((tableRoot (packedOffset g.val len)).load ++ rest)) s Q := by
  have ho : packedOffset g.val len%16=0 ∧ packedOffset g.val len+16<65536 := by
    rcases hl with rfl | rfl <;> simp [packedOffset] <;> omega_using []
  refine rootLoads_ok _ ho.1 ho.2 ?_ (hr.read g.val g.isLt len hl 16 (Or.inr rfl)) fun t hc hz hb => ?_
  · simpa only [Nat.add_zero] using hr.read g.val g.isLt len hl 0 (Or.inl rfl)
  · have hr' := hr.frame hc (by decide)
    refine k t hc hr' ⟨by decide,by decide,hr.range g.val g.isLt len hl,?_,?_,hr'.q⟩ fun a => ?_
    · rw [hz]
      exact hr.root g.val g.isLt len hl
    · rw [hb]
      exact hr.recip g.val g.isLt len hl
    · rw [hc.get _ (fun h => (show ∀ r∈[VReg.v20,.v21], r∉dataRegs by decide) _ h (hA.mem a))]
      exact hv a

/-- The first layer on each pair of vectors, with the registers it leaves them in. -/
def firstCode : Alloc → List (Fin 4) → List Instr
  | _,[] => []
  | A,g::gs => (tableRoot (packedOffset g.val 1)).load ++ packed1 A (packLeft g) (packRight g) ++
      firstCode (A.next (packRight g)) gs

def firstAlloc (A : Alloc) (gs : List (Fin 4)) : Alloc := gs.foldl (fun A g => A.next (packRight g)) A

def firstRunValues (v : Vector (BitVec 128) 8) (z : Nat → Nat → Nat → Int) : List (Fin 4) → Vector (BitVec 128) 8
  | [] => v
  | g::gs => firstRunValues (firstValues v (packLeft g) (packRight g) (z g.val 1)) z gs

theorem firstRun_ok (gs : List (Fin 4)) {A : Alloc} (hA : AllocOk A)
    {s : State} {rest : List Instr} {Q : State → Prop}
    {v : Vector (BitVec 128) 8} {z : Nat → Nat → Nat → Int}
    (hb : Bank s A.regs v) (hr : PackedRoots s z)
    (k : ∀ t, VChg runRegs s t → PackedRoots t z → AllocOk (firstAlloc A gs) →
      Bank t (firstAlloc A gs).regs (firstRunValues v z gs) → WP isa (.block rest) t Q) :
    WP isa (.block (firstCode A gs ++ rest)) s Q := by
  induction gs generalizing A s v with
  | nil => exact k s (VChg.refl _ _) hr hA hb
  | cons g gs ih =>
    simp only [firstCode,List.append_assoc]
    refine packedLoad_ok g 1 (Or.inl rfl) hA hb hr fun a ha hra hza hba => ?_
    refine packed1_ok hA _ _ (pack_ne g) hba hza fun b hb' hbb => ?_
    refine ih (hA.next _) hbb (hra.frame hb' (by decide)) fun t ht hrt hAt hbt => ?_
    refine k t (VChg.mono ((ha.trans hb').trans ht) ?_) hrt hAt hbt
    intro r h
    simp only [runRegs,List.mem_append] at h ⊢
    grind only

/-- The second layer on each pair of vectors. -/
def secondCode (A : Alloc) (gs : List (Fin 4)) : List Instr :=
  gs.flatMap fun g => (tableRoot (packedOffset g.val 2)).load ++ packed2 A (packLeft g) (packRight g)

def secondRunValues (v : Vector (BitVec 128) 8) (z : Nat → Nat → Nat → Int) : List (Fin 4) → Vector (BitVec 128) 8
  | [] => v
  | g::gs => secondRunValues (secondValues v (packLeft g) (packRight g) (z g.val 2)) z gs

theorem secondRun_ok (gs : List (Fin 4)) {A : Alloc} (hA : AllocOk A)
    {s : State} {rest : List Instr} {Q : State → Prop}
    {v : Vector (BitVec 128) 8} {z : Nat → Nat → Nat → Int}
    (hb : Bank s A.regs v) (hr : PackedRoots s z)
    (k : ∀ t, VChg runRegs s t → Bank t A.regs (secondRunValues v z gs) → WP isa (.block rest) t Q) :
    WP isa (.block (secondCode A gs ++ rest)) s Q := by
  induction gs generalizing s v with
  | nil => exact k s (VChg.refl _ _) hb
  | cons g gs ih =>
    simp only [secondCode,List.flatMap_cons,List.append_assoc]
    refine packedLoad_ok g 2 (Or.inr rfl) hA hb hr fun a ha hra hza hba => ?_
    refine packed2_ok hA _ _ (pack_ne g) hba hza fun b hb' hbb => ?_
    refine ih hbb (hra.frame hb' (by decide)) fun t ht hbt => ?_
    refine k t (VChg.mono ((ha.trans hb').trans ht) ?_) hbt
    intro r h
    simp only [runRegs,List.mem_append] at h ⊢
    grind only

theorem secondHalf_first (second : Bool) (a b : BitVec 128) (z z' : Nat → Int) :
    secondHalf second (firstHalf false a b z) (firstHalf true a b z) z'=
      packedResult 2 second (packedResult 1 false a b z) (packedResult 1 true a b z) z' := rfl

/-- Both layers over all vectors are the two layers in the coefficients' order. -/
theorem packed_values (v : Vector (BitVec 128) 8) (z : Nat → Nat → Nat → Int) :
    secondRunValues (firstRunValues v z (List.finRange 4)) z (List.finRange 4)=
      packedRunValues v z packedSteps := by
  have hf : List.finRange 4=[0,1,2,3] := by decide
  refine Vector.ext fun k hk => ?_
  rw [hf]
  have h8 : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega_using [hk]
  simp only [packedSteps,packedRunValues,packedValues,secondRunValues,firstRunValues,secondValues,firstValues,
    packLeft,packRight,show (0 : Fin 4).val=0 from rfl,show (1 : Fin 4).val=1 from rfl,
    show (2 : Fin 4).val=2 from rfl,show (3 : Fin 4).val=3 from rfl,Nat.reduceMul,Nat.reduceAdd]
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Vector.getElem_set,↓reduceIte,Nat.reduceEqDiff,Nat.one_ne_zero,
      reduceCtorEq,secondHalf_first]

/-- Two layers on eight vectors of neighbouring coefficients. -/
def packedCode : List Instr :=
  firstCode .first (List.finRange 4) ++ secondCode .packed (List.finRange 4)

theorem packed_alloc : firstAlloc Alloc.first (List.finRange 4)=Alloc.packed := by rfl

theorem AllocOk.packed : AllocOk Alloc.packed :=
  (((AllocOk.first.next 1).next 3).next 5).next 7

theorem packedRun_ok
    {s : State} {rest : List Instr} {Q : State → Prop}
    {v : Vector (BitVec 128) 8} {z : Nat → Nat → Nat → Int}
    (hb : Bank s Alloc.first.regs v) (hr : PackedRoots s z)
    (k : ∀ t, VChg runRegs s t → Bank t Alloc.packed.regs (packedRunValues v z packedSteps) →
      WP isa (.block rest) t Q) :
    WP isa (.block (packedCode ++ rest)) s Q := by
  unfold packedCode
  rw [List.append_assoc]
  refine firstRun_ok _ AllocOk.first hb hr fun a ha hra _ hba => ?_
  rw [packed_alloc] at hba
  refine secondRun_ok _ AllocOk.packed hba hra fun t ht hbt => ?_
  rw [packed_values] at hbt
  exact k t ((ha.trans ht).mono (by simp)) hbt

end VG.Proof.MlDsa.AArch64.Optimized.Inverse
