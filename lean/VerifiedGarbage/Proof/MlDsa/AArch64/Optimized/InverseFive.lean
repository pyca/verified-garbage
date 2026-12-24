module

import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InversePackedRun
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseRun

/-! ### `MlDsa.AArch64.Optimized.InverseLocalTable`, which this module and modules that import it used -/

section

/-! ## From `InverseLocalRoots.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Inverse (Alloc tableRoot groups layers localOffset)
open VG.Proof.MlKem.AArch64 (VChg)

/-- Every lane is at most `b` in size. -/
def BankBound (v : Vector (BitVec 128) 8) (b : Int) : Prop :=
  ∀ i : Fin 8, ∀ e<4, -b≤(vword v[i.val] e).toInt ∧ (vword v[i.val] e).toInt≤b

/-- Root vectors for the seven local groups, relative to the current table
cursor. Both readable ranges and exact field constants are explicit. -/
structure TableRoots (offset : Nat → Nat) (z : Nat → Nat → Int) (s : State) : Prop where
  q : ∀ e<4, vword (s.v .v31) e=8380417#32
  read : ∀ i : Fin 7, ∀ b, b=0 ∨ b=16 →
    InRegions (s.rd++s.wr) (s.gpr .x1+BitVec.ofNat 64 (offset i.val+b)) 16
  root : ∀ i : Fin 7, ∀ e<4,
    vword (s.mem.read (s.gpr .x1+BitVec.ofNat 64 (offset i.val)) 16) e=BitVec.ofInt 32 (z i.val e)
  recip : ∀ i : Fin 7, ∀ e<4,
    vword (s.mem.read (s.gpr .x1+BitVec.ofNat 64 (offset i.val+16)) 16) e=
      BitVec.ofInt 32 (reciprocal (z i.val e))

theorem TableRoots.frame {offset : Nat → Nat} {z : Nat → Nat → Int} {s t : State}
    {clob : List VReg} (h : TableRoots offset z s) (hc : VChg clob s t) (hq : .v31∉clob) :
    TableRoots offset z t := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e he
    rw [hc.get .v31 hq]
    exact h.q e he
  · simpa only [hc.rd,hc.wr,hc.gpr] using h.read
  · simpa only [hc.mem,hc.gpr] using h.root
  · simpa only [hc.mem,hc.gpr] using h.recip

def tablePlan (offset : Nat → Nat) (z : Nat → Nat → Int)
    (ha : ∀ i : Fin 7, offset i.val%16=0)
    (hi : ∀ i : Fin 7, offset i.val+16<65536)
    (hz : ∀ i : Fin 7, ∀ e<4, 0≤z i.val e ∧ z i.val e<8380417) : RootPlan where
  root i := tableRoot (offset i)
  clob := [.v20,.v21]
  value := z
  invariant := TableRoots offset z
  apart := by decide
  stable hc hs := hs.frame hc (by decide)
  load_ok i _ _ _ hs k := by
    refine rootLoads_ok (offset i.val) (ha i) (hi i) ?_ (hs.read i 16 (Or.inr rfl)) fun t ht hroot hrecip => ?_
    · simpa only [Nat.add_zero] using hs.read i 0 (Or.inl rfl)
    · have hp := hs.frame ht (by decide)
      refine k t ht hp ⟨by exact (show VReg.v20∉dataRegs by decide),by exact (show VReg.v21∉dataRegs by decide),
        hz i,?_,?_,hp.q⟩
      · intro e he
        change vword (t.v .v20) e=_
        rw [hroot]
        exact hs.root i e he
      · intro e he
        change vword (t.v .v21) e=_
        rw [hrecip]
        exact hs.recip i e he

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

/-! ## From `InverseLocalTable.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Inverse (Alloc tableRoot groups layers localOffset)

def localIndex (u i : Nat) : Nat := if i<4 then 63-4*u-i else if i<6 then 31-2*u-(i-4) else 15-u

def localRoot (u i : Nat) (_e : Nat) : Int := VG.Impl.MlDsa.AArch64.Optimized.Inverse.z (localIndex u i)

theorem reciprocal_nat (n : Nat) :
    BitVec.ofNat 32 (VG.Impl.MlDsa.AArch64.Optimized.Inverse.bar n)=BitVec.ofInt 32 (reciprocal (n : Int)) := by
  unfold VG.Impl.MlDsa.AArch64.Optimized.Inverse.bar
  rw [← BitVec.ofInt_natCast, Int.natCast_ediv, Int.natCast_mul]
  rfl

theorem localRoot_range (u : Nat) (i : Fin 7) (e : Nat) :
    0≤localRoot u i.val e ∧ localRoot u i.val e<8380417 := by
  have h := Nat.mod_lt (8380417-1753^VG.Spec.MlDsa.bitRev8 (localIndex u i.val)%8380417) (by decide : 0<8380417)
  change 0≤(VG.Impl.MlDsa.AArch64.Optimized.Inverse.z (localIndex u i.val) : Int) ∧ _
  exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr h⟩

theorem nat_row {a b : BitVec 32} {n : Nat}
    (h : a=BitVec.ofNat 32 n ∧ b=BitVec.ofNat 32 (VG.Impl.MlDsa.AArch64.Optimized.Inverse.bar n)) :
    a=BitVec.ofInt 32 (n : Int) ∧ b=BitVec.ofInt 32 (reciprocal (n : Int)) := by
  exact ⟨h.1.trans (BitVec.ofInt_natCast ..).symm,h.2.trans (reciprocal_nat n)⟩

theorem local_words {m : Mem} {p : Addr} (h : InverseTable.Words m p)
    {u : Nat} (hu : u<8) (i : Fin 7) {e : Nat} (he : e<4) :
    vword (m.read (p+BitVec.ofNat 64 (480*u+localOffset i.val)) 16) e=BitVec.ofInt 32 (localRoot u i.val e) ∧
    vword (m.read (p+BitVec.ofNat 64 (480*u+localOffset i.val+16)) 16) e=
      BitVec.ofInt 32 (reciprocal (localRoot u i.val e)) := by
  by_cases hi : i.val<4
  · simp only [localOffset,localRoot,localIndex,hi,ite_true,← Nat.add_assoc]
    exact nat_row (n := VG.Impl.MlDsa.AArch64.Optimized.Inverse.z (63-4*u-i.val)) (h.layer4 (u := u) (g := i.val) (e := e) hu hi he)
  · by_cases hj : i.val<6
    · simp only [localOffset,localRoot,localIndex,hi,hj,ite_false,ite_true,← Nat.add_assoc]
      exact nat_row (n := VG.Impl.MlDsa.AArch64.Optimized.Inverse.z (31-2*u-(i.val-4))) (h.layer8 (u := u) (g := i.val-4) (e := e) hu (by omega_using [hj]) he)
    · simp only [localOffset,localRoot,localIndex,hi,hj,ite_false]
      exact nat_row (n := VG.Impl.MlDsa.AArch64.Optimized.Inverse.z (15-u)) (h.layer16 (u := u) (e := e) hu he)


theorem localOffset_bound (i : Fin 7) : localOffset i.val≤448 ∧ localOffset i.val%16=0 := by
  exact (show ∀ i : Fin 7, localOffset i.val≤448 ∧ localOffset i.val%16=0 by decide +kernel) i

theorem local_tableRoots {s : State} {p : Addr} {u : Nat} (hu : u<8)
    (h : InverseTable.Words s.mem p)
    (hr : ∀ off, off+16≤3904 → InRegions (s.rd++s.wr) (p+BitVec.ofNat 64 off) 16)
    (hx : s.gpr .x1=p+BitVec.ofNat 64 (480*u))
    (hq : ∀ e<4, vword (s.v .v31) e=8380417#32) :
    TableRoots localOffset (localRoot u) s := by
  refine ⟨hq,?_,?_,?_⟩
  · intro i b hb
    rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]
    have ho := (localOffset_bound i).1
    exact hr _ (by rcases hb with rfl | rfl <;> omega_using [hu, ho])
  · intro i e he
    rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]
    exact (local_words h hu i he).1
  · intro i e he
    rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]
    simpa only [Nat.add_assoc] using (local_words h hu i he).2

def localPlan (u : Nat) : RootPlan :=
  tablePlan localOffset (localRoot u)
    (fun i => (localOffset_bound i).2)
    (fun i => by have := (localOffset_bound i).1; omega_using [this])
    (fun i e _ => localRoot_range u i e)

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

end

end

/-! ### `MlDsa.AArch64.Optimized.InversePackedTable`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Inverse (Alloc tableRoot groups layers localOffset)

def packedRoot (u g len e : Nat) : Int := VG.Impl.MlDsa.AArch64.Optimized.Inverse.z
  (if len=1 then 255-16*u-4*g-e else 127-8*u-2*g-e/2)

theorem packedRoot_range (u g len e : Nat) : 0≤packedRoot u g len e ∧ packedRoot u g len e<8380417 := by
  unfold packedRoot VG.Impl.MlDsa.AArch64.Optimized.Inverse.z
  exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide))⟩

theorem packed_words {m : Mem} {p : Addr} (h : InverseTable.Words m p)
    {u g len e : Nat} (hu : u<8) (hg : g<4) (hl : len=1 ∨ len=2) (he : e<4) :
    vword (m.read (p+BitVec.ofNat 64 (480*u+packedOffset g len)) 16) e=BitVec.ofInt 32 (packedRoot u g len e) ∧
    vword (m.read (p+BitVec.ofNat 64 (480*u+packedOffset g len+16)) 16) e=
      BitVec.ofInt 32 (reciprocal (packedRoot u g len e)) := by
  rcases hl with rfl | rfl
  · simp only [packedRoot,packedOffset,ite_true,← Nat.add_assoc]
    exact nat_row (n := VG.Impl.MlDsa.AArch64.Optimized.Inverse.z (255-16*u-4*g-e))
      (h.layer1 (u := u) (g := g) (e := e) hu hg he)
  · simp only [packedRoot,packedOffset,show ¬(2=1) by decide,ite_false,← Nat.add_assoc]
    exact nat_row (n := VG.Impl.MlDsa.AArch64.Optimized.Inverse.z (127-8*u-2*g-e/2))
      (h.layer2 (u := u) (g := g) (e := e) hu hg he)

theorem packed_tableRoots {s : State} {p : Addr} {u : Nat} (hu : u<8)
    (h : InverseTable.Words s.mem p)
    (hr : ∀ off, off+16≤3904 → InRegions (s.rd++s.wr) (p+BitVec.ofNat 64 off) 16)
    (hx : s.gpr .x1=p+BitVec.ofNat 64 (480*u))
    (hq : ∀ e<4, vword (s.v .v31) e=8380417#32) : PackedRoots s (packedRoot u) := by
  refine ⟨hq,fun g _ len _ e _ => packedRoot_range u g len e,?_,?_,?_⟩
  · intro g hg len hl b hb
    rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]
    have ho : packedOffset g len≤224 := by
      rcases hl with rfl | rfl <;> simp [packedOffset] <;> omega_using [hg]
    exact hr _ (by rcases hb with rfl | rfl <;> omega_using [hu, ho])
  · intro g hg len hl e he
    rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]
    exact (packed_words h hu hg hl he).1
  · intro g hg len hl e he
    rw [hx,BitVec.add_assoc,← BitVec.ofNat_add]
    simpa only [Nat.add_assoc] using (packed_words h hu hg hl he).2

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Inverse (Alloc tableRoot groups layers localOffset)
open VG.Proof.MlKem.AArch64 (VChg)

def fiveCode : List Instr :=
  packedCode ++ layers (fun i => tableRoot (localOffset i)) 0 .packed groups

def fiveValues (u : Nat) (v : Vector (BitVec 128) 8) : Vector (BitVec 128) 8 :=
  runValues (localRoot u) 0 7 (packedRunValues v (packedRoot u) packedSteps)

theorem five_ok (u : Nat) {s : State} {rest : List Instr} {Q : State → Prop}
    {v : Vector (BitVec 128) 8} (hb : Bank s Alloc.first.regs v)
    (hp : PackedRoots s (packedRoot u)) (hl : TableRoots localOffset (localRoot u) s)
    (k : ∀ t, VChg runRegs s t → Bank t Alloc.packed.done.regs (fiveValues u v) → WP isa (.block rest) t Q) :
    WP isa (.block (fiveCode ++ rest)) s Q := by
  unfold fiveCode
  rw [List.append_assoc]
  refine packedRun_ok hb hp fun s₁ hc₁ hb₁ => ?_
  refine run_ok (localPlan u) AllocOk.packed hb₁ (hl.frame hc₁ (by decide)) fun t hc₂ _ hb₂ => ?_
  refine k t ((hc₁.trans hc₂).mono fun r h => (List.mem_append.mp h).elim id id) hb₂

def firstLoads : List Instr := (List.finRange 8).map fun j => Instr.ldrq Alloc.first.regs[j.val] .x0 (16*j.val)
def firstStores : List Instr := (List.finRange 8).map fun j => Instr.strq Alloc.packed.done.regs[j.val] .x0 (16*j.val)
def firstAdvance : List Instr := [.addImm .x .x0 .x0 128,.addImm .x .x1 .x1 480,.subImm .x .x11 .x11 1]

theorem firstArithmetic_eq : VG.Impl.MlDsa.AArch64.Optimized.Inverse.firstArithmetic=
    fiveCode ++ firstStores := by kernel_rfl

theorem firstBlock_eq : VG.Impl.MlDsa.AArch64.Optimized.Inverse.firstBlock=
    firstLoads ++ fiveCode ++ firstStores ++ firstAdvance := by
  rw [List.append_assoc firstLoads,← firstArithmetic_eq]
  rfl

end VG.Proof.MlDsa.AArch64.Optimized.Inverse
