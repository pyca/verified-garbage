module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejSegmentLayout
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejThree
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejPrefix
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejRows
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.Rej4
public import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.X3Call
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentBytes
import VerifiedGarbage.Proof.MlKem.AArch64.Vec
import VerifiedGarbage.Proof.Sha3.AArch64.Neon.Pair
import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Boundary
import VerifiedGarbage.Proof.Sha3.AArch64.Sums

/-! ## From `ResidentRejFlagsSemantic.lean` -/

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Optimized/ResidentRejFlags.lean`, which only this module imported.
section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Spec.MlDsa (Zq)

def foldedFlags (C : Nat→BitVec 64) (n : Nat) : BitVec 64 :=
 (List.range n).foldl (fun a i=>a|||C (i+1)) (C 0)

theorem foldedFlags_succ (C : Nat→BitVec 64) (n : Nat) :
    foldedFlags C (n+1)=foldedFlags C n|||C (n+1) := by
  simp only [foldedFlags,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

def flagStep (i : Nat) : List Instr :=
 [.ldr .x .x6 .x19 (7904+8*(i+1)),.logic .orr .x .x27 .x27 .x6]

theorem flagStep_ok {s : State} {i : Nat} (hi : i<3) {b : Addr} (hb : s.gpr .x19=b)
    (hr : InRegions (s.rd++s.wr) (b+BitVec.ofNat 64 (7904+8*(i+1))) 8) :
    WP isa (.block (flagStep i)) s fun t=>Only [.x6,.x27] s t ∧
      t.gpr .x27=s.gpr .x27|||s.mem.readW (b+BitVec.ofNat 64 (7904+8*(i+1))) 64 := by
  unfold flagStep
  refine wp_ldrx (by omega_using [hi]) (by rw [hb]) hr fun a ha h6=>
    wp_orr fun t ht h27=>wp_nil ⟨(ha.trans ht).mono (by decide),?_⟩
  rw [h27,h6,ha.get .x27]

theorem flagsTailN_ok {n : Nat} (hn : n≤3) {s : State} {b : Addr} (hb : s.gpr .x19=b) {C : Nat→BitVec 64}
    (hc : ∀i<n+1,s.mem.readW (b+BitVec.ofNat 64 (7904+8*i)) 64=C i) (h27 : s.gpr .x27=C 0)
    (hr : ∀i<n+1,InRegions (s.rd++s.wr) (b+BitVec.ofNat 64 (7904+8*i)) 8) :
    WP isa (.block ((List.range n).flatMap flagStep)) s fun t=>Only [.x6,.x27] s t ∧
      t.gpr .x27=foldedFlags C n := by
  refine wp_range_flatMap (M := isa) (N := n)
    (fun k t=>Only [.x6,.x27] s t ∧ t.gpr .x27=foldedFlags C k)
    (fun k t hk ht=>?_) n (Nat.le_refl _) s ⟨Only.refl _ _,h27⟩
  refine WP.mono (flagStep_ok (s := t) (i := k) (b := b) (by omega_using [hn, hk]) (by rw [ht.1.get .x19]; exact hb)
    (by rw [ht.1.rd,ht.1.wr]; exact hr (k+1) (by omega_using [hk]))) fun u ⟨hu,he⟩=>?_
  refine ⟨(ht.1.trans hu).mono (by decide),?_⟩
  rw [he,ht.2,ht.1.mem,hc (k+1) (by omega_using [hk]),foldedFlags_succ]

theorem foldedFlags_zero (C : Nat → BitVec 64) (n : Nat) :
    foldedFlags C n=0#64 ↔ ∀i<n+1,C i=0#64 := by
  induction n with
  | zero =>
    change C 0=0#64 ↔ ∀i<1,C i=0#64
    constructor
    · intro h i hi
      have hi0 : i=0 := by omega_using [hi]
      subst i
      exact h
    · intro h; exact h 0 (by decide)
  | succ n ih =>
    rw [foldedFlags_succ,BitVec.or_eq_zero_iff,ih]
    constructor
    · rintro ⟨h,hLast⟩ i hi
      by_cases he : i=n+1
      · subst i; exact hLast
      · exact h i (by omega_using [hi, he])
    · intro h
      exact ⟨fun i hi => h i (by omega_using [hi]),h (n+1) (by omega_using [])⟩

theorem foldedFlags_bound (C : Nat → BitVec 64) (n : Nat)
    (hc : ∀i<n+1,(C i).toNat≤256) : (foldedFlags C n).toNat<512 := by
  induction n with
  | zero => change (C 0).toNat<512; have:=hc 0 (by decide); omega_using [this]
  | succ n ih =>
    rw [foldedFlags_succ,BitVec.toNat_or]
    exact Nat.or_lt_two_pow (n := 9) (ih (fun i hi => hc i (by omega_using [hi])))
      (by have:=hc (n+1) (by omega_using []); omega_using [this])

theorem smallFlag_status (x : BitVec 64) (hx : x.toNat<512) :
    (x-1#64)>>>63 = if x=0#64 then 1#64 else 0#64 := by
  by_cases hz : x=0#64
  · subst x; decide
  · rw [ite_eq_right hz]
    have hn : x.toNat≠0 := by intro h; exact hz (BitVec.eq_of_toNat_eq h)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega

theorem Rows.of_control {v blocks : Nat} {σ s t : State} {L : Nat → List Zq} {rs : List Reg}
    (h : Rows v blocks σ L s) (ht : Only rs s t)
    (hregs : ∀r∈[Reg.x19,.x20,.x21,.x28,.x30],r∉rs) : Rows v blocks σ L t := by
  refine ⟨h.env.lowStep (rs := []) (by rw [ht.mem]; exact Frame.refl _ _) (by simp)
    ht.rd ht.wr ht.sp (fun r hr => ht.get r (hregs r hr)),h.blockBound,?_,?_,?_,h.length,?_,?_⟩
  · simpa only [ht.mem] using h.pairs
  · simpa only [ht.mem] using h.third
  · simpa only [ht.mem] using h.bytes
  · simpa only [ht.mem] using h.counts
  · simpa only [ht.mem] using h.stored

def flagsCode (n : Nat) : List Instr :=
  .ldr .x .x27 .x19 7904::(List.range n).flatMap flagStep

theorem flagsRows_ok {v blocks : Nat} {σ s : State} {L : Nat → List Zq}
    (hp : Pre v σ) (h : Rows v blocks σ L s) :
    WP isa (.block (flagsCode (v-1))) s fun t => Rows v blocks σ L t ∧
      t.gpr .x27=foldedFlags (fun k => s.mem.readW (countP σ k) 64) (v-1) := by
  have hv : 0<v ∧ v≤4 := by have:=hp.streams; omega_using [this]
  have hr (i : Nat) (hi : i<v) : InRegions (s.rd++s.wr) (countP σ i) 8 :=
    in_scr_rd hp h.env.wr (by unfold Impl.MlDsa.AArch64.Optimized.ResidentRej.counts; omega_using [hv, hi])
  unfold flagsCode
  refine wp_ldrx (a := countP σ 0) (by decide) (by rw [h.env.x19]; rfl)
    (hr 0 hv.1) fun a ha h27 => ?_
  refine WP.mono (flagsTailN_ok (n := v-1) (by omega_using [hv]) (s := a) (b := scr σ)
    (by rw [ha.get .x19]; exact h.env.x19)
    (C := fun k => s.mem.readW (countP σ k) 64)
    (fun i _ => by rw [ha.mem]; rfl) h27
    (fun i hi => by rw [ha.rd,ha.wr]; exact hr i (by omega_using [hv, hi]))) fun t ⟨ht,he⟩ => ?_
  refine ⟨h.of_control ((ha.trans ht).mono (by decide :
    [Reg.x27]++[.x6,.x27] ⊆ [.x6,.x27])) ?_,he⟩
  intro r hrmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hrmem
  rcases hrmem with rfl | rfl | rfl | rfl | rfl <;> decide

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
end

end

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Spec.MlDsa (Zq)

structure Flags (v : Nat) (L : Nat → List Zq) (s : State) : Prop where
  bound : (s.gpr .x27).toNat<512
  zero : s.gpr .x27=0#64 ↔ ∀k<v,(L k).length=256

theorem flagsSemantic_ok {v blocks : Nat} {σ s : State} {L : Nat → List Zq}
    (hp : Pre v σ) (h : Rows v blocks σ L s) :
    WP isa (.block (flagsCode (v-1))) s fun t => Rows v blocks σ L t ∧ Flags v L t := by
  refine WP.mono (flagsRows_ok hp h) fun t ⟨ht,hf⟩ => ⟨ht,?_,?_⟩
  · rw [hf]
    apply foldedFlags_bound
    intro k hk
    have hkv : k<v := by have:=hp.streams; omega_using [hk, this]
    rw [h.counts k hkv]
    omega_using []
  · rw [hf,foldedFlags_zero]
    constructor
    · intro hz k hk
      have he := congrArg BitVec.toNat (hz k (by have:=hp.streams; omega_using [hk]))
      rw [h.counts k hk] at he
      have := h.length k hk
      change 256-(L k).length=0 at he
      omega_using [this, he]
    · intro hz k hk
      have hkv : k<v := by have:=hp.streams; omega_using [hk, this]
      apply BitVec.eq_of_toNat_eq
      rw [h.counts k hkv,hz k hkv]
      rfl

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ## From `ResidentRejDone.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlDsa.Sample

/-- Parsing complete: this predicate does not require the optional sixth block to exist. -/
structure Done (v : Nat) (σ s : State) : Prop where
  env : Env v σ s
  length : ∀k<v,(prefixRow σ k 1008).length≤256
  counts : ∀k<v,(s.mem.readW (countP σ k) 64).toNat=256-(prefixRow σ k 1008).length
  stored : ∀k<v,Stored s.mem (polyP σ k) (prefixRow σ k 1008)
  flags : Flags v (fun k => prefixRow σ k 1008) s

theorem prefixRow_full (σ : State) (k : Nat)
    (h : (prefixRow σ k 840).length=256) : prefixRow σ k 1008=prefixRow σ k 840 := by
  change rnFold [] (streamBytes σ k 0 (840+168))=prefixRow σ k 840
  rw [streamBytes_append,rnFold_append _ _ _ (by rw [streamBytes_length])]
  exact rnFold_full h _

theorem Rows.done {v blocks : Nat} {σ s : State}
    (h : Rows v blocks σ (fun k => prefixRow σ k 1008) s)
    (hf : Flags v (fun k => prefixRow σ k 1008) s) : Done v σ s :=
  ⟨h.env,h.length,h.counts,h.stored,hf⟩

theorem Rows.early_done {v : Nat} {σ s : State}
    (h : Rows v 5 σ (fun k => prefixRow σ k 840) s)
    (hf : Flags v (fun k => prefixRow σ k 840) s) (hz : s.gpr .x27=0#64) : Done v σ s := by
  have hfull := hf.zero.mp hz
  have he (k : Nat) (hk : k<v) : prefixRow σ k 1008=prefixRow σ k 840 :=
    prefixRow_full σ k (hfull k hk)
  refine ⟨h.env,?_,?_,?_,hf.bound,?_⟩
  · intro k hk; rw [he k hk]; exact h.length k hk
  · intro k hk; rw [he k hk]; exact h.counts k hk
  · intro k hk; rw [he k hk]; exact h.stored k hk
  · constructor
    · intro _ k hk; rw [he k hk]; exact hfull k hk
    · intro _; exact hz

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

end

/-! ## From `ResidentRejRestoreV.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Impl.Sha3.AArch64.Sha3.Vector (vreg)
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (restoreV oSave)
open VG.Proof.MlDsa.AArch64.Sample.Rej4 (restoreV_step)

theorem restoreV_with {κ : BitVec 64} {v : Nat} {σ s : State} (he : EnvAt κ v σ s)
    (hr : ∀d n,d+n≤8192 → InRegions (s.rd++s.wr) (at' σ d) n) :
    WP isa (.block restoreV) s fun t => RegKeep [.x8] s t ∧ t.mem = s.mem ∧
      ∀ i < 8,vdword (t.v (vreg (8+i))) 0 = vdword (σ.v (vreg (8+i))) 0 := by
  unfold restoreV
  refine wp_range_flatMap (M := isa)
    (fun k t => RegKeep [.x8] s t ∧ t.mem = s.mem ∧
      ∀ i < k,vdword (t.v (vreg (8+i))) 0 = vdword (σ.v (vreg (8+i))) 0)
    (fun k t hk ⟨ht,hm,hvals⟩ => ?_) 8 (Nat.le_refl _) s
    ⟨RegKeep.refl _ _,rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  refine WP.mono (restoreV_step hk ((ht.gpr .x19 (by decide)).trans he.x19)
    (by rw [ht.rd,ht.wr]; exact hr _ _ (by dsimp only [oSave]; omega_using [hk])))
      fun u ⟨hu,hmu,hvu,hother⟩ => ?_
  refine ⟨(ht.trans hu).mono (by simp),hmu.trans hm,fun i hi => ?_⟩
  by_cases heq : i = k
  · subst i
    rw [hvu,hm]
    exact he.savedV k hk
  · rw [hother (vreg (8+i)) (fun h => heq (by
      have e := (vreg_inj (8+i) (by omega_using [hk, hi]) (8+k) (by omega_using [hk])).mp h
      omega_using [e]))]
    exact hvals i (by omega_using [hi, heq])
end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ## From `ResidentRejRestoreG.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Only wp_ldrx)
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (restoreG oSave saved)
open VG.Proof.MlDsa.AArch64.Sample.Rej4 (saved_inj)

/-- Restore x20 through x27 while keeping the scratch base in x19. -/
theorem restoreG_with {κ : BitVec 64} {v : Nat} {σ s : State} (he : EnvAt κ v σ s)
    (hr : ∀d n,d+n≤8192 → InRegions (s.rd++s.wr) (at' σ d) n) :
    WP isa (.block restoreG) s fun t => Only (saved.drop 1) s t ∧
      ∀ i < 8,t.gpr (saved[i+1]!) = σ.gpr (saved[i+1]!) := by
  unfold restoreG
  rw [List.map_eq_flatMap]
  refine wp_range_flatMap (M := isa)
    (fun k t => Only (saved.drop 1) s t ∧ ∀ i < k,t.gpr (saved[i+1]!) = σ.gpr (saved[i+1]!))
    (fun k t hk ⟨ht,hvals⟩ => ?_) 8 (Nat.le_refl _) s
    ⟨Only.refl _ _,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  have hin : InRegions (t.rd++t.wr) (at' σ (oSave+8*(k+1))) 8 := by
    rw [ht.rd,ht.wr]
    exact hr _ _ (by dsimp only [oSave]; omega_using [hk])
  refine wp_ldrx ⟨by dsimp only [oSave]; omega_using [],by dsimp only [oSave]; omega_using [hk]⟩
    (by rw [ht.get .x19,he.x19]; rfl) hin fun u hu eu => WP.block_nil_iff.mpr ⟨?_,fun i hi => ?_⟩
  · exact (ht.trans hu).mono (by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hr
      · rw [List.mem_singleton.mp hr]
        exact (by
          have hm : ∀ j < 8,saved[j+1]! ∈ saved.drop 1 := by decide
          exact hm k hk))
  · by_cases heq : i = k
    · subst i
      rw [eu,ht.mem]
      exact he.savedG (k+1) (by omega_using [hk])
    · rw [hu.get (saved[i+1]!) (by
        simp only [List.mem_singleton,saved_inj (i+1) (by omega_using [hk, hi]) (k+1) (by omega_using [hk])]
        omega_using [heq])]
      exact hvals i (by omega_using [hi, heq])
end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ## From `ResidentRejEpi.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (wp_mov wp_ldrx)
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (epi oSave saved)
open VG.Proof.MlDsa.AArch64.Sample.Rej4 (saved_ne19)

theorem epi_with {κ : BitVec 64} {v : Nat} {σ s : State} (he : EnvAt κ v σ s)
    (hr : ∀d n,d+n≤8192 → InRegions (s.rd++s.wr) (at' σ d) n) :
    WP isa (.block epi) s fun t => abiPreserved σ t ∧ t.mem = s.mem ∧ t.gpr .x0 = s.gpr .x27 ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  unfold epi
  rw [List.append_assoc,List.append_assoc,WP.block_append_iff]
  refine wp_mov fun s1 h1 e1 => WP.block_nil_iff.mpr ?_
  have he1 := he.lowStep (rs := []) (by rw [h1.mem]; exact Frame.refl _ _) (by simp)
    h1.rd h1.wr h1.sp (fun r hr => h1.get r (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide))
  rw [WP.block_append_iff]
  refine WP.mono (restoreV_with he1 (by intro d n hn; rw [h1.rd,h1.wr]; exact hr d n hn)) fun s2 ⟨h2,m2,v2⟩ => ?_
  have he2 := he1.lowStep (rs := []) (by rw [m2]; exact Frame.refl _ _) (by simp)
    h2.rd h2.wr h2.sp (fun r hr => h2.gpr r (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide))
  rw [WP.block_append_iff]
  refine WP.mono (restoreG_with he2 (by intro d n hn; rw [h2.rd,h2.wr,h1.rd,h1.wr]; exact hr d n hn)) fun s3 ⟨h3,g3⟩ => ?_
  refine wp_ldrx (a := at' σ oSave) ⟨by decide,by decide⟩ (by rw [h3.get .x19,he2.x19]; rfl)
    (by rw [h3.rd,h3.wr,h2.rd,h2.wr,h1.rd,h1.wr]; exact hr oSave 8 (by decide))
    fun t h4 e4 => WP.block_nil_iff.mpr ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro r hr
    have hs : ∀ r ∈ preserved,r = .x19 ∨ r = .x30 ∨ r = .x28 ∨ ∃ i < 8,r = saved[i+1]! := by decide
    rcases hs r hr with rfl | rfl | rfl | ⟨i,hi,rfl⟩
    · rw [e4,h3.mem,m2,h1.mem]
      exact he.savedG 0 (by decide)
    · rw [h4.get .x30,h3.get .x30,h2.gpr .x30 (by decide),he1.x30]
    · rw [h4.get .x28,h3.get .x28 (by decide),h2.gpr .x28 (by decide),he1.x28]
    · rw [h4.get (saved[i+1]!) (by simpa only [List.mem_singleton] using saved_ne19 i hi)]
      exact g3 i hi
  · exact h4.sp.trans (h3.sp.trans (h2.sp.trans he1.sp))
  · intro r hr
    have hs : ∀ r ∈ preservedV,∃ i < 8,r = VG.Impl.Sha3.AArch64.Sha3.Vector.vreg (8+i) := by decide
    obtain ⟨i,hi,rfl⟩ := hs r hr
    rw [h4.vcs _ hr,h3.vcs _ hr]
    exact v2 i hi
  · exact h4.mem.trans (h3.mem.trans (m2.trans h1.mem))
  · rw [h4.get .x0,h3.get .x0,h2.gpr .x0 (by decide),e1]
  · exact h4.rd.trans (h3.rd.trans (h2.rd.trans h1.rd))
  · exact h4.wr.trans (h3.wr.trans (h2.wr.trans h1.wr))
end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

end

/-! ## MlDsa.AArch64.Optimized.ResidentRejRowStep -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlDsa.Sample
open VG.Spec.MlDsa (Zq)

def updateRow (L : Nat → List Zq) (k : Nat) (R : List Zq) : Nat → List Zq :=
  fun j => if j=k then R else L j

theorem rowStep_ok {v blocks k off n : Nat} {σ s : State} {L : Nat → List Zq}
    (hp : Pre v σ) (h : Rows v blocks σ L s) (hk : k<v) (hptr : Ptrs σ off k s)
    (hn : off+3*n≤168*blocks) (hmod : n%4=0) (variant : Nat) :
    WP isa (Impl.MlDsa.AArch64.Optimized.ResidentRej.segment variant n) s fun t =>
      Rows v blocks σ (updateRow L k (rowResult σ k off n (L k))) t ∧
      Ptrs σ off (k+1) t ∧ t.gpr .x27=s.gpr .x27-BitVec.ofNat 64 1 ∧ Frame (segmentWrites σ k) s.mem t.mem := by
  refine WP.mono (segmentEnv_ok hp h.env hk hptr (by have:=h.blockBound; omega_using [hn, this]) hmod
    (h.length k hk) (h.counts k hk) (h.stored k hk) variant)
    fun t ⟨he,hf,hc,hs,hptr',h27⟩ => ?_
  rw [segmentResult_rows h hk hn] at hc hs
  refine ⟨⟨he,h.blockBound,?_,fun h3 => (segment_third_keep hp hk hf).trans (h.third h3),?_,?_,?_,?_⟩,hptr',h27,hf⟩
  · intro p hpv
    exact segment_pair_keep hp hk hpv hf (h.pairs p hpv)
  · intro j hj d hd
    rw [segment_buffer_keep hp hk hj (by have:=h.blockBound; omega_using [hd, this]) hf]
    exact h.bytes j hj d hd
  · intro j hj
    by_cases heq : j=k
    · subst j
      simpa only [updateRow,ite_true,rowResult,Spec.MlDsa.n] using rnFold_length_le (h.length k hk) (streamBytes σ k off (3*n))
    · simpa only [updateRow,ite_eq_right_iff.mpr (fun ht => False.elim (heq ht))] using h.length j hj
  · intro j hj
    by_cases heq : j=k
    · subst j
      simpa only [updateRow,ite_true] using hc
    · rw [segment_count_keep hp hk hj heq hf]
      simpa only [updateRow,ite_eq_right_iff.mpr (fun ht => False.elim (heq ht))] using h.counts j hj
  · intro j hj
    by_cases heq : j=k
    · subst j
      simpa only [updateRow,ite_true] using hs
    · have hx := segment_stored_keep hp hk hj heq hf (h.length j hj) (h.stored j hj)
      simpa only [updateRow,ite_eq_right_iff.mpr (fun ht => False.elim (heq ht))] using hx

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! # ML-DSA on AArch64: three polynomials of the matrix at a time are correct -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR stateAt_frame)
open VG.Proof.MlDsa.AArch64.Sample.Rej4 (seedR seed_contains seedAddr seedLast_ok seedState seedState_get seedState_eq
  tailWord lastWord)
open VG.Spec.Sha3 (stateAt)

section start
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej (absorbThird initCounts start)

/-- The third state after `k` words of the seed at `a`, where `src` has it. -/
structure ThirdAt (src : Mem) (a q : Addr) (k : Nat) (s t : State) : Prop where
  keep : RegKeep [.x6] s t
  frame : Frame [stR q] s.mem t.mem
  words : ∀ i < 25, t.mem.readW (q + BitVec.ofNat 64 (8 * i)) 64 = if i < k then src.readW (seedAddr a i) 64 else 0

theorem thirdWords_ok {s : State} {a q p : Addr} (h3 : s.gpr .x3 = a) (h19 : s.gpr .x19 = p) (hq : p + BitVec.ofNat 64 400 = q)
    (hin : ∀ j < 4, InRegions (s.rd ++ s.wr) (seedAddr a j) 8)
    (hw : ∀ j < 4, InRegions s.wr (q + BitVec.ofNat 64 (8 * j)) 8)
    (hd : (seedR a).Disjoint (stR q)) (hz : ∀ i < 25, s.mem.readW (q + BitVec.ofNat 64 (8 * i)) 64 = 0) :
    WP isa (.block ((List.range 4).flatMap (fun j => [.ldr .x .x6 .x3 (8*j), .str .x .x6 .x19 (400+8*j)]))) s
      (ThirdAt s.mem a q 4 s) := by
  refine wp_range_flatMap (M := isa) (fun k t => ThirdAt s.mem a q k s t) (fun k t hk h => ?_) 4 (Nat.le_refl _) s
    ⟨RegKeep.refl _ _, Frame.refl _ _, fun i hi => by rw [ite_eq_right (Nat.not_lt_zero _)]; exact hz i hi⟩
  refine wp_ldrx (a := seedAddr a k) ⟨by omega, by omega⟩ (by rw [h.keep.gpr _ (by decide), h3]; rfl)
    (by rw [h.keep.rd, h.keep.wr]; exact hin k hk) fun u hu e6 => ?_
  refine wp_strx (a := q + BitVec.ofNat 64 (8 * k)) ⟨by omega, by omega⟩
    (by rw [hu.get .x19, h.keep.gpr _ (by decide), h19, ← hq, Offset.add_add])
    (by rw [hu.wr, h.keep.wr]; exact hw k hk) fun v hv => WP.block_nil ?_
  have hm : v.mem = t.mem.writeW (q + BitVec.ofNat 64 (8 * k)) (s.mem.readW (seedAddr a k) 64) := by
    rw [hv.mem, e6, hu.mem, h.frame.readW (seed_contains a hk)
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd) (by decide)]
  refine ⟨⟨fun r hr => ?_, hv.rd.trans (hu.rd.trans h.keep.rd), hv.wr.trans (hu.wr.trans h.keep.wr),
    hv.sp.trans (hu.sp.trans h.keep.sp)⟩, ?_, fun i hi => ?_⟩
  · rw [hv.gpr, hu.gpr r hr, h.keep.gpr r hr]
  · rw [hm]
    exact h.frame.writeW (List.mem_singleton_self _) _ (Offset.contains_base q (by omega) (by omega))
  · rw [hm]
    by_cases he : i = k
    · subst he; rw [Mem.readW_writeW_self64, ite_eq_left (by omega)]
    · rw [Mem.readW_writeW_sep (Offset.sep q (by omega) (by omega) (by omega)) (by decide), h.words i hi]
      by_cases hl : i < k
      · rw [ite_eq_left hl, ite_eq_left (by omega)]
      · rw [ite_eq_right hl, ite_eq_right (by omega)]

/-- The third seed is absorbed into zeros. -/
theorem thirdState_ok {s : State} {a q p : Addr} (h20 : s.gpr .x20 + BitVec.ofNat 64 68 = a) (h19 : s.gpr .x19 = p)
    (hq : p + BitVec.ofNat 64 400 = q)
    (hin : ∀ d n, d + n ≤ 34 → InRegions (s.rd ++ s.wr) (a + BitVec.ofNat 64 d) n)
    (hw : ∀ j < 25, InRegions s.wr (q + BitVec.ofNat 64 (8 * j)) 8)
    (hd : (seedR a).Disjoint (stR q)) (hz : ∀ i < 25, s.mem.readW (q + BitVec.ofNat 64 (8 * i)) 64 = 0) :
    WP isa (.block absorbThird) s fun t => RegKeep [.x3, .x6, .x8, .x9] s t ∧ Frame [stR q] s.mem t.mem ∧
      stateAt t.mem q = seedState s.mem a := by
  unfold absorbThird
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine wp_addImm (by decide) fun s1 h1 e1 => WP.block_nil ?_
  rw [WP.block_append_iff]
  refine WP.mono (thirdWords_ok (s := s1) (a := a) (q := q) (p := p) (by rw [e1, h20]) (by rw [h1.get .x19, h19]) hq
    (fun j hj => by rw [h1.rd, h1.wr]; exact hin _ _ (by omega)) (fun j hj => by rw [h1.wr]; exact hw j (by omega)) hd
    (by rw [h1.mem]; exact hz)) fun s2 h2 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (seedLast_ok (r := .x6) (n := .x3) (a := a) (by decide) (by decide)
    (by rw [h2.keep.gpr _ (by decide), e1, h20])
    (by rw [h2.keep.rd, h2.keep.wr, h1.rd, h1.wr]; exact hin 32 1 (by decide))
    (by rw [h2.keep.rd, h2.keep.wr, h1.rd, h1.wr]; exact hin 33 1 (by decide))) fun s3 ⟨h3, e3⟩ => ?_
  have hb (j : Nat) (hj : j < 34) : s2.mem (a + BitVec.ofNat 64 j) = s1.mem (a + BitVec.ofNat 64 j) :=
    h2.frame _ fun r hr => by
      rw [List.mem_singleton.mp hr]; exact hd _ (Offset.contains_base a (by omega) (by omega))
  have hl : lastWord s2.mem a = lastWord s1.mem a := by
    unfold lastWord
    rw [show a + 32 = a + BitVec.ofNat 64 32 from rfl, show a + 33 = a + BitVec.ofNat 64 33 from rfl,
      hb 32 (by decide), hb 33 (by decide)]
  let s4 := s3.write .x .x9 (0x1f0000 : BitVec 64)
  refine VG.Proof.Sha3.AArch64.WP.cons (s' := s4) rfl ?_
  have h4 := only_write s3 .x .x9 (0x1f0000 : BitVec 64)
  have e4 : s4.gpr .x9 = 0x1f0000 := (VG.AArch64.RegUpd.gpr_write_self s3 .x .x9 _).trans rfl
  refine wp_add fun s5 h5 e5 => ?_
  have hk5 : RegKeep [.x3, .x6, .x8, .x9] s s5 :=
    ((((RegKeep.only h1).trans h2.keep).trans (RegKeep.only h3)).trans (RegKeep.only h4)).trans (RegKeep.only h5)
      |>.mono (by simp)
  have h19' : s5.gpr .x19 = p := (hk5.gpr _ (by decide)).trans h19
  refine wp_strx (a := q + BitVec.ofNat 64 (8 * 4)) (by decide) (by rw [h19', ← hq, Offset.add_add])
    (by rw [hk5.wr]; exact hw 4 (by decide)) fun s6 h6 => ?_
  let s7 := s6.write .x .x9 (0x8000000000000000 : BitVec 64)
  refine VG.Proof.Sha3.AArch64.WP.cons (s' := s7) rfl ?_
  have h7 := only_write s6 .x .x9 (0x8000000000000000 : BitVec 64)
  have e7 : s7.gpr .x9 = 0x8000000000000000 :=
    (VG.AArch64.RegUpd.gpr_write_self s6 .x .x9 _).trans rfl
  refine wp_strx (a := q + BitVec.ofNat 64 (8 * 20)) (by decide) (by rw [h7.get .x19, h6.gpr, h19', ← hq, Offset.add_add])
    (by rw [h7.wr, h6.wr, hk5.wr]; exact hw 20 (by decide)) fun t h8 => WP.block_nil ?_
  have hm : t.mem = (s2.mem.writeW (q + BitVec.ofNat 64 (8 * 4)) (tailWord s.mem a)).writeW
      (q + BitVec.ofNat 64 (8 * 20)) 0x8000000000000000#64 := by
    rw [h8.mem, e7, h7.mem, h6.mem, e5, h5.mem, h4.mem, h3.mem, e4, h4.get .x6, e3, hl, h1.mem]; rfl
  refine ⟨⟨fun r hr => ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [h8.gpr, h7.gpr r (by simp at hr ⊢; exact hr.2.2.2), h6.gpr, hk5.gpr r hr]
  · rw [h8.rd, h7.rd, h6.rd, hk5.rd]
  · rw [h8.wr, h7.wr, h6.wr, hk5.wr]
  · rw [h8.sp, h7.sp, h6.sp, hk5.sp]
  · rw [hm, ← h1.mem]
    exact (h2.frame.writeW (List.mem_singleton_self _) _ (Offset.contains_base q (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (Offset.contains_base q (by decide) (by decide))
  · apply Vector.ext
    intro i hi
    rw [← Proof.Sha3.getElem!_eq _ hi, ← Proof.Sha3.getElem!_eq _ hi, seedState_get _ _ hi, Proof.Sha3.getElem!_eq _ hi]
    unfold stateAt
    rw [Vector.getElem_ofFn, hm]
    by_cases h20 : i = 20
    · subst h20; rw [Mem.readW_writeW_self64]; rfl
    rw [Mem.readW_writeW_sep (Offset.sep q (d := 8 * i) (e := 8 * 20) (n := 8) (k := 8) (by omega) (by omega) (by omega)) (by decide)]
    by_cases h4 : i = 4
    · subst h4; rw [Mem.readW_writeW_self64]; rfl
    rw [Mem.readW_writeW_sep (Offset.sep q (d := 8 * i) (e := 8 * 4) (n := 8) (k := 8) (by omega) (by omega) (by omega)) (by decide), h2.words i hi, h1.mem,
      ite_eq_right h4, ite_eq_right h20]
    rfl

theorem stateP_one (σ : State) : stateP σ 0 + BitVec.ofNat 64 400 = stateP σ 1 := by
  change scr σ + BitVec.ofNat 64 (400 * 0) + BitVec.ofNat 64 400 = scr σ + BitVec.ofNat 64 (400 * 1)
  rw [Offset.add_add]

theorem stateP_zero (σ : State) : stateP σ 0 = scr σ := BitVec.add_zero _

/-- The seeds absorbed. -/
theorem start_ok {σ : State} (hp : Pre 3 σ) : WP isa (.block start) σ (Rows 3 0 σ fun _ => []) := by
  unfold start
  rw [List.append_assoc, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (pro_ok hp) fun s1 he1 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (zeroAll_ok hp he1) fun s2 ⟨he2, hz2⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (absorbPair_ok (p := 0) hp he2 (by decide) (fun i hi => by
    rw [stateP_zero]; exact hz2 i (by omega_using [hi]))) fun s3 ⟨he3, hp3, hf3⟩ => ?_
  have d01 : (pairR (stateP σ 0)).Disjoint (stR (stateP σ 1)) :=
    Offset.disjoint (scr σ) (d := 400 * 0) (e := 400 * 1) (n := 400) (k := 200) (by decide) (by decide) (by decide)
  have hst : Region.Sub (stR (stateP σ 1)) (lowR σ) := Offset.sub_base (scr σ) (by decide)
  have hz3 (i : Nat) (hi : i < 25) : s3.mem.readW (stateP σ 1 + BitVec.ofNat 64 (8 * i)) 64 = 0 := by
    rw [hf3.readW (r := stR (stateP σ 1)) (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact d01.symm) (by decide)]
    have h := congrArg (fun v => vdword v (i % 2)) (hz2 (25 + i / 2) (by omega_using [hi]))
    rw [show wordAddr (scr σ) (25 + i / 2) = scr σ + BitVec.ofNat 64 (16 * (25 + i / 2)) from rfl,
      vdword_read16 _ _ (by omega_using []), Offset.add_add] at h
    change s2.mem.readW (scr σ + BitVec.ofNat 64 (400 * 1) + _) 64 = 0
    rw [Offset.add_add, show 400 * 1 + 8 * i = 16 * (25 + i / 2) + 8 * (i % 2) by omega_using [], h]
    unfold vdword
    exact BitVec.extractLsb'_zero
  rw [WP.block_append_iff]
  refine WP.mono (thirdState_ok (a := seedP σ + BitVec.ofNat 64 (34 * 2)) (q := stateP σ 1) (p := scr σ)
    (by rw [he3.x20]) he3.x19 rfl (fun d n hd => by rw [Offset.add_add]; exact in_seed hp he3.rd (by omega_using [hd]))
    (fun j hj => by
      change InRegions s3.wr (scr σ + BitVec.ofNat 64 (400 * 1) + _) 8
      rw [Offset.add_add]; exact in_scr hp he3.wr (by omega_using [hj]))
    ((hp.seed_scr.sub_left (seed_sub (by decide))).sub_right (Offset.sub_base (scr σ) (by decide))) hz3)
    fun s4 ⟨h4, hf4, hs4⟩ => ?_
  have he4 : Env 3 σ s4 := he3.lowStep hf4 (fun r hr => by rw [List.mem_singleton.mp hr]; exact hst) h4.rd h4.wr h4.sp
    (fun r hr => h4.gpr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide))
  rw [seedState_eq, seed_eq hp he3 (by decide)] at hs4
  refine WP.mono (initCounts_ok hp he4) fun t ⟨he5, hf5, hc5⟩ => ⟨he5, by decide, fun p hpv => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : p = 0 := by omega_using [hpv]
    subst e
    intro i hi
    rw [hf5.read (pair_contains (stateP σ 0) hi) (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint (scr σ) (d := 400 * 0) (e := 7904) (n := 400) (k := 32) (by decide) (by decide) (by decide))
      (by decide), hf4.read (pair_contains (stateP σ 0) hi) (fun r hr => by rw [List.mem_singleton.mp hr]; exact d01)
      (by decide)]
    exact hp3 i hi
  · intro _
    rw [stateAt_frame hf5 (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint (scr σ) (d := 400 * 1) (e := 7904) (n := 200) (k := 32) (by decide) (by decide) (by decide)), hs4]
    rfl
  · exact fun k hk j hj => absurd hj (Nat.not_lt_zero _)
  · exact fun k hk => by decide
  · intro k hk; rw [hc5 k hk]; rfl
  · exact fun k hk => Proof.MlDsa.Sample.stored_nil _ _

end start

section segments
open VG.Spec.MlDsa (Zq)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej (segments segmentsInit)

theorem Rows.congr {v blocks : Nat} {σ s : State} {L R : Nat → List Zq}
    (h : Rows v blocks σ L s) (hr : ∀k<v,L k=R k) : Rows v blocks σ R s := by
  refine ⟨h.env,h.blockBound,h.pairs,h.third,h.bytes,?_,?_,?_⟩
  · intro k hk; rw [←hr k hk]; exact h.length k hk
  · intro k hk; rw [←hr k hk]; exact h.counts k hk
  · intro k hk; rw [←hr k hk]; exact h.stored k hk

/-- The rows after the first `k` streams' segments. -/
def doneRows (σ : State) (off n k : Nat) (L : Nat → List Zq) : Nat → List Zq :=
  fun j => if j<k then rowResult σ j off n (L j) else L j

theorem ofNat_bne_zero {k : Nat} (h : k<2^64) :
    (BitVec.ofNat 64 k != 0)=decide (k≠0) := by
  by_cases hk : k=0
  · subst hk; rfl
  · have : BitVec.ofNat 64 k≠0 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega_using [h, hk, this]
    rw [show (BitVec.ofNat 64 k != 0)=true from bne_iff_ne.mpr this]
    simp [hk]

/-- The segment loop before stream `k`'s segment: the rows of the streams
below `k` are parsed (with the results of `ρ`'s run), the pointers are at
stream `k`, and x27 counts the streams left. -/
def SegAt (v blocks off n : Nat) (σ ρ : State) (L : Nat → List Zq) (k : Nat) (t : State) : Prop :=
  Rows v blocks σ (doneRows ρ off n k L) t ∧ Ptrs σ off k t ∧ t.gpr .x27=BitVec.ofNat 64 (v-k)

theorem segAt_init {v blocks off count : Nat} {σ ρ s : State} {L : Nat → List Zq}
    (n : Nat) (hp : Pre v σ) (h : Rows v blocks σ L s) (hv : count=v) (ho : off≤1008) :
    WP isa (.block (segmentsInit off count)) s (SegAt v blocks off n σ ρ L 0) := by
  have hv4 : v≤4 := by have:=hp.streams; omega_using [this]
  unfold segmentsInit
  refine wp_addImm (by omega_using [ho]) fun a ha ea => wp_mov fun b hb' eb =>
    wp_addImm (by decide) fun c hc ec => wp_addImm (by decide) fun d hd ed =>
    wp_movz fun e he ee => wp_nil ?_
  have hO : Only [.x24,.x25,.x26,.x27] s e :=
    ((((ha.trans hb').trans hc).trans hd).trans he).mono (by decide)
  have h19 : s.gpr .x19=scr σ := h.env.x19
  have h21 : s.gpr .x21=aP σ := h.env.x21
  refine ⟨(h.of_control hO (by decide)).congr fun j _ => ?_,⟨?_,?_,?_⟩,?_⟩
  · simp [doneRows]
  · rw [he.get .x24,hd.get .x24,hc.get .x24,hb'.get .x24,ea,h19]
    change scr σ+BitVec.ofNat 64 (840+off)=(scr σ+BitVec.ofNat 64 (840+1008*0))+BitVec.ofNat 64 off
    rw [Offset.add_add]
  · rw [he.get .x25,hd.get .x25,hc.get .x25,eb,ha.get .x21,h21]
    exact (BitVec.add_zero _).symm
  · rw [he.get .x26,ed,ec,hb'.get .x19,ha.get .x19,h19,Offset.add_add]
    change _=scr σ+BitVec.ofNat 64 (Impl.MlDsa.AArch64.Optimized.ResidentRej.counts+8*0)
    exact congrArg (fun d => scr σ+BitVec.ofNat 64 d)
      (by unfold Impl.MlDsa.AArch64.Optimized.ResidentRej.counts; omega_using [])
  · rw [ee]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.natCast_eq_ofNat,BitVec.toNat_ofNat]
    omega_using [hv, hv4]

theorem segmentsInit_mem {off : Nat} (count : Nat) (s : State) (ho : off≤1008) :
    WP isa (.block (segmentsInit off count)) s fun t => t.mem=s.mem := by
  unfold segmentsInit
  exact wp_addImm (by omega_using [ho]) fun a ha _ => wp_mov fun b hb _ =>
    wp_addImm (by decide) fun c hc _ => wp_addImm (by decide) fun d hd _ =>
    wp_movz fun e he _ => wp_nil (he.mem.trans (hd.mem.trans (hc.mem.trans (hb.mem.trans ha.mem))))

/-- One stream's segment, with `ρ`'s results equal to `σ`'s. -/
theorem segAt_step_frame {v blocks off n k : Nat} {σ ρ s : State} {L : Nat → List Zq}
    (hp : Pre v σ) (hr : ∀j<v,∀M,rowResult σ j off n M=rowResult ρ j off n M) (hk : k<v)
    (hn : off+3*n≤168*blocks) (hmod : n%4=0) (variant : Nat)
    (h : SegAt v blocks off n σ ρ L k s) :
    WP isa (Impl.MlDsa.AArch64.Optimized.ResidentRej.segment variant n) s
      fun t => SegAt v blocks off n σ ρ L (k+1) t ∧ Frame (segmentWrites σ k) s.mem t.mem := by
  refine WP.mono (rowStep_ok hp h.1 hk h.2.1 hn hmod variant) fun t ⟨ht,hptr,h27,hf⟩ => ?_
  refine ⟨⟨ht.congr fun j _ => ?_,hptr,?_⟩,hf⟩
  · unfold updateRow doneRows
    by_cases hj : j=k
    · subst hj; simp [hr j hk]
    · by_cases hjk : j<k
      · simp [hj,hjk,show j<k+1 by omega_using [hjk]]
      · simp [hj,hjk,show ¬j<k+1 by omega_using [hj, hjk]]
  · rw [h27,h.2.2,show v-k=(v-(k+1))+1 by omega_using [hk],BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _

theorem segAt_step {v blocks off n k : Nat} {σ ρ s : State} {L : Nat → List Zq}
    (hp : Pre v σ) (hr : ∀j<v,∀M,rowResult σ j off n M=rowResult ρ j off n M) (hk : k<v)
    (hn : off+3*n≤168*blocks) (hmod : n%4=0) (variant : Nat)
    (h : SegAt v blocks off n σ ρ L k s) :
    WP isa (Impl.MlDsa.AArch64.Optimized.ResidentRej.segment variant n) s
      (SegAt v blocks off n σ ρ L (k+1)) :=
  WP.mono (segAt_step_frame hp hr hk hn hmod variant h) fun _ h => h.1

theorem segAt_eval {v blocks off n k : Nat} {σ ρ s : State} {L : Nat → List Zq}
    (h : SegAt v blocks off n σ ρ L k s) (hk : k≤v) (hv : v≤4) :
    isa.eval (.nonzero .x .x27) s=some (decide (v-k≠0)) := by
  show some (s.read .x .x27 != 0)=_
  have hrd : s.read .x .x27=s.gpr .x27 := rfl
  rw [hrd,h.2.2,ofNat_bne_zero (by omega)]

theorem SegAt.last {v blocks off n : Nat} {σ ρ s : State} {L : Nat → List Zq}
    (h : SegAt v blocks off n σ ρ L v s) :
    Rows v blocks σ (fun k => rowResult ρ k off n (L k)) s :=
  h.1.congr fun j hj => by simp [doneRows,hj]

/-- The segment loop parses the same range of each of the first `count`
streams' buffers, and writes only the outputs and the counts. -/
theorem segments_frame {v blocks off n count : Nat} {σ s : State} {L : Nat → List Zq}
    (hp : Pre v σ) (h : Rows v blocks σ L s) (hv : count=v)
    (hn : off+3*n≤168*blocks) (hmod : n%4=0) (variant : Nat) :
    WP isa (segments variant off n count) s fun t =>
      Rows v blocks σ (fun k => rowResult σ k off n (L k)) t ∧ Frame [aR v σ,countR σ] s.mem t.mem := by
  have hv4 : v≤4 := by have:=hp.streams; omega_using [this]
  have hb := h.blockBound
  unfold segments
  refine WP.seq (WP.mono (WP.and (segAt_init (ρ := σ) n hp h hv (by omega_using [hn, hb]))
    (segmentsInit_mem count s (by omega_using [hn, hb]))) fun e ⟨he,hm₀⟩ => ?_)
  refine WP.loop (M := isa) (fun m t => ∃ k, k<v ∧ m=v-k ∧ SegAt v blocks off n σ σ L k t ∧
      Frame [aR v σ,countR σ] s.mem t.mem)
    (fun m t ⟨k,hk,hm,ht,hf⟩ => ?_) v e ⟨0,by have:=hp.streams; omega_using [this],by omega_using [],he,
      by rw [hm₀]; exact Frame.refl _ _⟩
  subst hm
  refine WP.mono (segAt_step_frame hp (fun _ _ _ => rfl) hk hn hmod variant ht) fun t' ⟨ht',hf₁⟩ => ?_
  have hf' : Frame [aR v σ,countR σ] s.mem t'.mem := hf.trans (hf₁.sub fun r hr => by
    simp only [segmentWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨aR v σ,by simp,poly_sub hk⟩
    · exact ⟨countR σ,by simp,Offset.sub (scr σ) (d := Impl.MlDsa.AArch64.Optimized.ResidentRej.counts+8*k)
        (n := 8) (e := Impl.MlDsa.AArch64.Optimized.ResidentRej.counts) (k := 32) (by omega_using [])
        (by omega_using [hk, hv4])⟩)
  rw [segAt_eval ht' (by omega_using [hk]) hv4]
  by_cases hl : k+1=v
  · left
    subst hl
    exact ⟨by simp,ht'.last,hf'⟩
  · right
    exact ⟨by simp; omega_using [hk, hl],v-(k+1),by omega_using [hk],k+1,by omega_using [hk, hl],rfl,ht',hf'⟩

theorem segments_ok {v blocks off n count : Nat} {σ s : State} {L : Nat → List Zq}
    (hp : Pre v σ) (h : Rows v blocks σ L s) (hv : count=v)
    (hn : off+3*n≤168*blocks) (hmod : n%4=0) (variant : Nat) :
    WP isa (segments variant off n count) s (Rows v blocks σ (fun k => rowResult σ k off n (L k))) :=
  WP.mono (segments_frame hp h hv hn hmod variant) fun _ h => h.1

end segments

section squeeze
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej (copyThird serialize step squeezeN)
open VG.Proof.MlDsa.AArch64.Optimized.Resident (RateBlock RatePairs SqueezeKeep permuted)
open VG.Proof.MlDsa.AArch64.Sample.Rej4 (F F_block)
open VG.Spec.Sha3 (keccakF)
open VG.Spec.MlDsa (Zq)

theorem word_stateAt (m : Mem) (q : Addr) {i : Nat} (hi : i < 25) :
    (stateAt m q)[i]! = m.readW (q + BitVec.ofNat 64 (8 * i)) 64 := by
  rw [Proof.Sha3.getElem!_eq _ hi]; unfold stateAt; rw [Vector.getElem_ofFn]

theorem read_stateAt (m : Mem) (q : Addr) {i : Nat} (hi : 2 * i + 1 < 25) :
    m.read (q + BitVec.ofNat 64 (16 * i)) 16 = ofVDwords (stateAt m q)[2 * i]! (stateAt m q)[2 * i + 1]! := by
  rw [word_stateAt m q (by omega), word_stateAt m q hi, VG.Proof.Sha3.AArch64.Sha3.Vector.dwords (m.read _ 16), vdword_read16 _ _ (by decide),
    vdword_read16 _ _ (by decide), Offset.add_add, Offset.add_add, show 16 * i + 8 * 0 = 8 * (2 * i) by omega,
    show 16 * i + 8 * 1 = 8 * (2 * i + 1) by omega]

/-- The third state's block goes out, and nothing else changes. -/
theorem copyThird_ok {s : State} {p q c : Addr} (h19 : s.gpr .x19 = p) (hq : p + BitVec.ofNat 64 400 = q)
    (h26 : s.gpr .x26 = c) (hin : ∀ d n, d + n ≤ 200 → InRegions (s.rd ++ s.wr) (q + BitVec.ofNat 64 d) n)
    (hw : ∀ d n, d + n ≤ 168 → InRegions s.wr (c + BitVec.ofNat 64 d) n) (hd : (stR q).Disjoint ⟨c, 168⟩) :
    WP isa (.block copyThird) s fun t => RegKeep [.x6] s t ∧ RateBlock t.mem c 10 (stateAt s.mem q) ∧
      Frame [⟨c, 168⟩] s.mem t.mem := by
  unfold copyThird
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun k t => RegKeep [] s t ∧ RatePairs t.mem c k (stateAt s.mem q) ∧
    Frame [⟨c, 168⟩] s.mem t.mem) (fun k t hk ⟨ht, hr, hf⟩ => ?_) 10 (Nat.le_refl _) s
    ⟨RegKeep.refl _ _, fun i hi => absurd hi (Nat.not_lt_zero _), Frame.refl _ _⟩) fun t ⟨ht, hr, hf⟩ => ?_
  · refine wp_ldrq (a := q + BitVec.ofNat 64 (16 * k)) ⟨by omega, by omega⟩
      (by rw [ht.gpr _ (by decide), h19, ← hq, Offset.add_add])
      (by rw [ht.rd, ht.wr]; exact hin _ _ (by omega)) fun u hu => ?_
    refine wp_strq (a := c + BitVec.ofNat 64 (16 * k)) ⟨by omega, by omega⟩
      (by rw [hu.gpr, ht.gpr _ (by decide), h26]) (by rw [hu.wr, ht.wr]; exact hw _ _ (by omega)) fun v hv => WP.block_nil ?_
    have hm : v.mem = t.mem.write (c + BitVec.ofNat 64 (16 * k)) 16
        (ofVDwords (stateAt s.mem q)[2 * k]! (stateAt s.mem q)[2 * k + 1]!) := by
      rw [hv.mem, hu.v, hu.mem, read_stateAt _ _ (by omega), stateAt_frame hf (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact hd)]
    refine ⟨(ht.trans (RegKeep.vupd hu)).trans (RegKeep.vmem hv), fun i hi => ?_, ?_⟩
    · rw [hm]
      by_cases he : i = k
      · subst he; exact read_write16 _ _ _
      · rw [Mem.read_write_sep (Offset.sep c (d := 16 * i) (n := 16) (e := 16 * k) (k := 16)
          (by omega) (by omega) (by omega)) (by decide)]
        exact hr i (by omega)
    · rw [hm]
      exact hf.write (List.mem_singleton_self _) _ (Offset.contains_base c (by omega) (by omega))
  · refine wp_ldrx (a := q + BitVec.ofNat 64 (8 * 20)) (by decide) (by rw [ht.gpr _ (by decide), h19, ← hq, Offset.add_add])
      (by rw [ht.rd, ht.wr]; exact hin _ _ (by decide)) fun u hu e6 => ?_
    refine wp_strx (a := c + BitVec.ofNat 64 160) (by decide) (by rw [hu.get .x26, ht.gpr _ (by decide), h26])
      (by rw [hu.wr, ht.wr]; exact hw _ _ (by decide)) fun v hv => WP.block_nil ?_
    have hm : v.mem = t.mem.writeW (c + BitVec.ofNat 64 160) (stateAt s.mem q)[20]! := by
      rw [hv.mem, e6, hu.mem, ← word_stateAt _ _ (by decide), stateAt_frame hf (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact hd)]
    refine ⟨⟨fun r hr => ?_, hv.rd.trans (hu.rd.trans ht.rd), hv.wr.trans (hu.wr.trans ht.wr),
      hv.sp.trans (hu.sp.trans ht.sp)⟩, ⟨fun i hi => ?_, ?_⟩, ?_⟩
    · rw [hv.gpr, hu.gpr r hr, ht.gpr r (by simp)]
    · rw [hm, Mem.writeW, Mem.read_write_sep (Offset.sep c (d := 16 * i) (n := 16) (e := 160) (k := 8)
        (by omega) (by omega) (by omega)) (by decide)]
      exact hr i hi
    · rw [hm]; exact Mem.readW_writeW_self64 _ _ _
    · rw [hm]
      exact hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base c (by decide) (by decide))

/-- Block `b` of stream `k`'s output. -/
def blk (σ : State) (b k : Nat) : Addr := scr σ + BitVec.ofNat 64 (840 + 1008 * k + 168 * b)
def blkR (σ : State) (b k : Nat) : Region := ⟨blk σ b k, 168⟩

theorem blk_disjoint (σ : State) {b j k : Nat} (hb : b < 6) (hj : j < 3) (hk : k < 3) (h : j ≠ k) :
    (blkR σ b j).Disjoint (blkR σ b k) := Offset.disjoint (scr σ) (by omega) (by omega) (by omega)

theorem blk_low (σ : State) {b k : Nat} (hb : b < 6) (hk : k < 3) : Region.Sub (blkR σ b k) (lowR σ) :=
  Offset.sub_base (scr σ) (by unfold Impl.MlDsa.AArch64.Sample.Rej4.oSave; omega)

theorem low_disjoint (σ : State) {b k d n : Nat} (hb : b < 6) (hk : k < 3) (hd : d + n ≤ 840) :
    (Region.mk (scr σ + BitVec.ofNat 64 d) n).Disjoint (blkR σ b k) := Offset.disjoint (scr σ) (by omega) (by omega) (by omega)

theorem serialize_ok {σ s : State} {b : Nat} {A B : Spec.Sha3.State} (hp : Pre 3 σ) (he : Env 3 σ s) (hb : b < 6)
    (h24 : s.gpr .x24 = blk σ b 0) (hP : PairAt s.mem (stateP σ 0) A B) :
    WP isa (.block serialize) s fun t => Env 3 σ t ∧ (RateBlock t.mem (blk σ b 0) 10 A ∧ RateBlock t.mem (blk σ b 1) 10 B ∧
      RateBlock t.mem (blk σ b 2) 10 (stateAt s.mem (stateP σ 1))) ∧
      Frame [blkR σ b 0, blkR σ b 1, blkR σ b 2] s.mem t.mem ∧
      t.gpr .x24 = blk σ (b + 1) 0 ∧ t.gpr .x22 = s.gpr .x22 - 1 := by
  have hin (d n : Nat) (hd : d + n ≤ 8192) : InRegions s.wr (scr σ + BitVec.ofNat 64 d) n := in_scr hp he.wr hd
  have hbk (k : Nat) (hk : k < 3) (d n : Nat) (hd : d + n ≤ 168) : InRegions s.wr (blk σ b k + BitVec.ofNat 64 d) n := by
    unfold blk; rw [Offset.add_add]; exact hin _ _ (by omega)
  have adv (n m : Nat) (h : 840 + 1008 * 0 + 168 * b + n = m) : blk σ b 0 + BitVec.ofNat 64 n = scr σ + BitVec.ofNat 64 m := by
    unfold blk; rw [Offset.add_add, h]
  unfold serialize
  rw [List.append_assoc, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (load_ok (he.x19.trans (stateP_zero σ).symm) hP fun i hi => by
    rw [stateP_zero]
    obtain ⟨r, hr, hc⟩ := hin (16 * i) 16 (by omega)
    exact ⟨r, List.mem_append_right _ hr, hc⟩) fun s1 ⟨h1, hP1⟩ => ?_
  rw [WP.block_append_iff]
  refine VG.Proof.Sha3.AArch64.wp_addImm (by decide) fun a ha =>
    VG.Proof.Sha3.AArch64.wp_addImm (by decide) fun c hc => WP.block_nil ?_
  have hPc : Pairs c A B := fun i hi => by rw [hc.vec, ha.vec]; exact hP1 i hi
  have hkc : RegKeep [.x25, .x26] s c :=
    ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hc.other r hr.2, ha.other r hr.1, h1.gpr], by rw [hc.rd, ha.rd, h1.rd], by rw [hc.wr, ha.wr, h1.wr],
      by rw [hc.sp, ha.sp, h1.sp]⟩
  have hmc : c.mem = s.mem := by rw [hc.mem, ha.mem, h1.mem]
  have e24 : c.gpr .x24 = blk σ b 0 := (hkc.gpr _ (by decide)).trans h24
  have e25 : c.gpr .x25 = blk σ b 1 := by
    rw [hc.other _ (by decide), ha.gpr, h1.gpr, h24]; exact adv _ _ (by omega)
  have e26 : c.gpr .x26 = blk σ b 2 := by
    rw [hc.gpr, ha.other _ (by decide), h1.gpr, h24]; exact adv _ _ (by omega)
  rw [WP.block_append_iff]
  refine WP.mono (Resident.squeeze_ok (n := 10) (by decide) hPc e24 e25 (by decide) (by decide) (by decide) (by decide)
    (blk_disjoint σ hb (j := 0) (k := 1) (by decide) (by decide) (by decide))
    (fun i hi => by rw [hkc.wr]; exact hbk 0 (by decide) _ _ (by omega))
    (fun i hi => by rw [hkc.wr]; exact hbk 1 (by decide) _ _ (by omega))
    (by rw [hkc.wr]; exact hbk 0 (by decide) _ _ (by decide)) (by rw [hkc.wr]; exact hbk 1 (by decide) _ _ (by decide)))
    fun d ⟨hd, _, ra, rb, hfd⟩ => ?_
  have hfd' : Frame [blkR σ b 0, blkR σ b 1] s.mem d.mem := by rw [← hmc]; exact hfd
  have hth : stateAt d.mem (stateP σ 1) = stateAt s.mem (stateP σ 1) := stateAt_frame hfd' fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact low_disjoint σ (d := 400) hb (by decide) (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copyThird_ok (p := scr σ) (q := stateP σ 1) (c := blk σ b 2)
    (by rw [hd.gpr _ (by decide) (by decide), hkc.gpr _ (by decide)]; exact he.x19) rfl
    (by rw [hd.gpr _ (by decide) (by decide)]; exact e26)
    (fun o n h => by
      rw [hd.rd, hd.wr, hkc.rd, hkc.wr]
      change InRegions _ (scr σ + BitVec.ofNat 64 (400 * 1) + _) n
      rw [Offset.add_add]
      obtain ⟨r, hr, hc⟩ := hin (400 * 1 + o) n (by omega)
      exact ⟨r, List.mem_append_right _ hr, hc⟩)
    (fun o n h => by rw [hd.wr, hkc.wr]; exact hbk 2 (by decide) _ _ h)
    (low_disjoint σ (d := 400) hb (by decide) (by decide))) fun e ⟨hke, rc, hfe⟩ => ?_
  refine wp_addImm (by decide) fun f hf ef => wp_subImm (by decide) fun t ht et => WP.block_nil ?_
  have hm : t.mem = e.mem := by rw [ht.mem, hf.mem]
  have hk : RegKeep [.x6, .x7, .x24, .x25, .x26, .x22] s t := by
    refine ⟨fun r hr => ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [ht.gpr r (by simp [hr]), hf.gpr r (by simp [hr]), hke.gpr r (by simp [hr]), hd.gpr r hr.1 hr.2.1,
        hkc.gpr r (by simp [hr])]
    · rw [ht.rd, hf.rd, hke.rd, hd.rd, hkc.rd]
    · rw [ht.wr, hf.wr, hke.wr, hd.wr, hkc.wr]
    · rw [ht.sp, hf.sp, hke.sp, hd.sp, hkc.sp]
  have hft : Frame [blkR σ b 0, blkR σ b 1, blkR σ b 2] s.mem t.mem := by
    rw [hm]
    exact (hfd'.mono (by simp)).trans (hfe.mono (by simp [blkR]))
  have kp {k : Nat} {S : Spec.Sha3.State} (hk : k < 3) (h2 : k ≠ 2) (h : RateBlock d.mem (blk σ b k) 10 S) :
      RateBlock t.mem (blk σ b k) 10 S := by
    rw [hm]
    exact h.keep (by decide) hfe fun r hr => by
      rw [List.mem_singleton.mp hr]; exact blk_disjoint σ hb hk (by decide) h2
  refine ⟨he.lowStep hft (fun r hr => ?_) hk.rd hk.wr hk.sp (fun r hr => hk.gpr r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)), ⟨kp (by decide) (by decide) ra, kp (by decide) (by decide) rb, ?_⟩,
    hft, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact blk_low σ hb (by decide)
  · rw [hm, ← hth]; exact rc
  · rw [ht.get .x24, ef, hke.gpr _ (by decide), hd.gpr _ (by decide) (by decide), e24]; exact adv _ _ (by omega)
  · rw [et, hf.get .x22, hke.gpr _ (by decide), hd.gpr _ (by decide) (by decide), hkc.gpr _ (by decide)]; rfl

theorem callAt {v : Nat} {σ s : State} (hp : Pre v σ) (he : Env v σ s) :
    Sha3.AArch64.Hybrid.X3.CallAt .x19 400 3872 (stateP σ 0) (stateP σ 1) (scr σ + BitVec.ofNat 64 3872) s where
  base := he.x19.trans (stateP_zero σ).symm
  hst := stateP_one σ
  hq := by rw [stateP_zero]
  d01 := Offset.disjoint (scr σ) (d := 400 * 0) (e := 400 * 1) (n := 400) (k := 200) (by decide) (by decide) (by decide)
  d02 := Offset.disjoint (scr σ) (d := 400 * 0) (e := 3872) (n := 400) (k := 136) (by decide) (by decide) (by decide)
  d12 := Offset.disjoint (scr σ) (d := 400 * 1) (e := 3872) (n := 200) (k := 136) (by decide) (by decide) (by decide)
  cov := by
    rw [he.wr.trans hp.wr]
    refine Covers.of_sub fun r hr => ⟨scrR σ, by simp, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨400 * 0, rfl, by change 400 * 0 + 400 ≤ 8192; decide⟩
    · exact ⟨400 * 1, rfl, by change 400 * 1 + 200 ≤ 8192; decide⟩
    · exact ⟨3872, rfl, by change 3872 + 136 ≤ 8192; decide⟩
  sp48 := by rw [he.sp]; exact hp.sp48
  d0k := by
    rw [he.sp]
    exact hp.stk_scr.sub_left (Offset.sub_base (scr σ) (d := 400 * 0) (n := 400) (by decide))
  d1k := by
    rw [he.sp]
    exact hp.stk_scr.sub_left (Offset.sub_base (scr σ) (d := 400 * 1) (n := 200) (by decide))
  dqk := by rw [he.sp]; exact hp.stk_scr.sub_left (Offset.sub_base (scr σ) (d := 3872) (n := 136) (by decide))

/-- What a permutation and the blocks it gives write. -/
def stepWrites (σ : State) (b : Nat) : List Region :=
  [pairR (stateP σ 0), stR (stateP σ 1), X2.callR (scr σ + BitVec.ofNat 64 3872), blkR σ b 0, blkR σ b 1, blkR σ b 2,
    ⟨σ.sp - 48, 48⟩]

theorem stepWrites_out {σ : State} {b d n : Nat} (hb : b < 6) (h : 600 ≤ d ∧ d + n ≤ 8192)
    (hc : d + n ≤ 3872 ∨ 4008 ≤ d)
    (hk : ∀ k < 3, d + n ≤ 840 + 1008 * k + 168 * b ∨ 840 + 1008 * k + 168 * b + 168 ≤ d)
    (hkk : (Region.mk (scr σ + BitVec.ofNat 64 d) n).Disjoint ⟨σ.sp - 48, 48⟩) :
    ∀ r ∈ stepWrites σ b, (Region.mk (scr σ + BitVec.ofNat 64 d) n).Disjoint r := by
  intro r hr
  simp only [stepWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Offset.disjoint (scr σ) (e := 400 * 0) (k := 400) (by omega) (by omega) (by omega)
  · exact Offset.disjoint (scr σ) (e := 400 * 1) (k := 200) (by omega) (by omega) (by omega)
  · exact Offset.disjoint (scr σ) (e := 3872) (k := 136) (by omega) (by omega) (by omega)
  · exact Offset.disjoint (scr σ) (k := 168) (by have := hk 0; omega) (by omega) (by omega)
  · exact Offset.disjoint (scr σ) (k := 168) (by have := hk 1; omega) (by omega) (by omega)
  · exact Offset.disjoint (scr σ) (k := 168) (by have := hk 2; omega) (by omega) (by omega)
  · exact hkk

theorem stepWrites_low {σ : State} {b : Nat} (hb : b < 6) :
    ∀ r ∈ stepWrites σ b, Region.Sub r (lowR σ) ∨ r = ⟨σ.sp - 48, 48⟩ := by
  intro r hr
  simp only [stepWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (Offset.sub_base (scr σ) (by decide))
  · exact .inl (Offset.sub_base (scr σ) (by decide))
  · exact .inl (Offset.sub_base (scr σ) (by decide))
  · exact .inl (blk_low σ hb (by decide))
  · exact .inl (blk_low σ hb (by decide))
  · exact .inl (blk_low σ hb (by decide))
  · exact .inr rfl

theorem save_stk {v : Nat} {σ : State} (hp : Pre v σ) : (saveR σ).Disjoint ⟨σ.sp - 48, 48⟩ :=
  hp.stk_scr.sub_left (Offset.sub_base (scr σ) (d := Impl.MlDsa.AArch64.Sample.Rej4.oSave) (n := 144) (by decide))

theorem step_ok {sha3 : Impl.Sha3.AArch64.PairKernel} {σ s : State} {b : Nat} {L : Nat → List Zq} (hp : Pre 3 σ) (h : Rows 3 b σ L s) (hb : b < 6)
    (h24 : s.gpr .x24 = blk σ b 0) :
    WP isa (step sha3) s fun t => Rows 3 (b + 1) σ L t ∧ t.gpr .x24 = blk σ (b + 1) 0 ∧ t.gpr .x22 = s.gpr .x22 - 1 := by
  have hP := h.pairs 0 (by decide)
  refine WP.seq (WP.mono (Sha3.AArch64.Hybrid.X3.call_ok (callAt hp h.env) (by decide) (by decide) (by decide) (by decide)
    (by decide) hP) fun a ⟨ha, hfa, hPa, hta⟩ => ?_)
  rw [h.env.sp] at hfa
  have inSW : ∀ r ∈ [pairR (stateP σ 0), stR (stateP σ 1), X2.callR (scr σ + BitVec.ofNat 64 3872),
      ⟨σ.sp - 48, 48⟩], r ∈ stepWrites σ b := fun r hr => by
    simp only [stepWrites, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl <;> simp
  have hea : Env 3 σ a := h.env.frameStepK hfa (fun r hr => (stepWrites_low hb r (inSW r hr)).elim
      (fun hs => ⟨scrR σ, by simp, fun x hx => (Region.sub_prefix (by decide : Impl.MlDsa.AArch64.Sample.Rej4.oSave≤8192)) x (hs x hx)⟩)
      (fun he => by subst he; exact ⟨_, by simp, fun _ h => h⟩))
    (fun r hr => (stepWrites_low hb r (inSW r hr)).elim
      (fun hs => (VG.Proof.MlDsa.AArch64.Sample.Rej4.low_save σ).sub_right hs)
      (fun he => by subst he; exact save_stk hp)) ha.rd ha.wr ha.sp (fun r hr => ha.gpr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide))
  refine WP.mono (serialize_ok hp hea hb ((ha.gpr _ (by decide)).trans h24) hPa) fun t ⟨he, hr, hft, e24, e28⟩ => ?_
  have hf : Frame (stepWrites σ b) s.mem t.mem := (hfa.mono (by simp [stepWrites])).trans (hft.mono (by simp [stepWrites]))
  have low (d n : Nat) (hd : d + n ≤ 840) : ∀ r ∈ [blkR σ b 0, blkR σ b 1, blkR σ b 2],
      (Region.mk (scr σ + BitVec.ofNat 64 d) n).Disjoint r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact low_disjoint σ hb (by decide) hd
  refine ⟨⟨he, hb, fun p hpv => ?_, ?_, fun k hk j hj => ?_, h.length, fun k hk => ?_, fun k hk => ?_⟩, e24,
    e28.trans (by rw [ha.gpr _ (by decide)])⟩
  · have e : p = 0 := by omega
    subst e
    intro i hi
    rw [hft.read (pair_contains (stateP σ 0) hi) (low (400 * 0) 400 (by decide)) (by decide)]
    exact hPa i hi
  · intro h3
    refine Eq.trans (b := stateAt a.mem (stateP σ 1)) (stateAt_frame hft (low (400 * 1) 200 (by decide))) ?_
    rw [hta, h.third h3]; rfl
  · by_cases hj' : j < 168 * b
    · rw [← h.bytes k hk j hj']
      apply hf
      intro r hr
      have := stepWrites_out (σ := σ) (b := b) (d := 840 + 1008 * k) (n := 168 * b) hb (by omega) (by omega) (by omega)
        (hp.stk_scr.sub_left (Offset.sub_base (scr σ) (by omega))) r hr
      exact this _ (Offset.contains_base (bufP σ k) (by omega) (by omega))
    · have hrk : RateBlock t.mem (blk σ b k) 10 (permuted (A0 σ k) (b + 1)) := by
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · exact hr.1
        · exact hr.2.1
        · have := hr.2.2; rw [hta, h.third rfl] at this; exact this
      have hx := hrk.byte (j := j - 168 * b) (by omega)
      unfold blk at hx
      rw [Offset.add_add, Resident.permuted_eq_iterF] at hx
      have hfb := F_block σ k (n := b) (j := j - 168 * b) hb (by omega)
      rw [show 168 * b + (j - 168 * b) = j by omega] at hfb
      rw [hfb, ← hx]
      change t.mem (scr σ + BitVec.ofNat 64 (840 + 1008 * k) + _) = _
      rw [Offset.add_add, show 840 + 1008 * k + 168 * b + (j - 168 * b) = 840 + 1008 * k + j by omega]
  · rw [← h.counts k hk, hf.readW (Region.contains_self _ _)
      (stepWrites_out (d := 7904 + 8 * k) (n := 8) hb (by omega) (by omega) (by omega)
        (hp.stk_scr.sub_left (Offset.sub_base (scr σ) (by omega)))) (by decide)]
  · refine Proof.MlDsa.Sample.stored_frame hf (fun r hr => ?_) (h.stored k hk) (h.length k hk)
    rcases stepWrites_low hb r hr with hs | rfl
    · exact (hp.a_scr.sub_left (poly_sub hk)).sub_right fun x hx =>
        (Region.sub_prefix (by decide : 7968 ≤ 8192)) x (hs x hx)
    · exact hp.stk_a.sub_left (poly_sub hk)

theorem squeezeInit_ok {σ s : State} {b n : Nat} {L : Nat → List Zq} (h : Rows 3 b σ L s) (hn : 0 < n) (hb : b + n ≤ 6) :
    WP isa (.block [.addImm .x .x24 .x19 (840 + 168 * b), .movz .x .x22 (BitVec.ofNat 16 n) 0]) s fun t =>
      Rows 3 (b + 0) σ L t ∧ t.gpr .x24 = blk σ (b + 0) 0 ∧ t.gpr .x22 = BitVec.ofNat 64 (n - 0) := by
  refine wp_addImm (by omega) fun c hc ec => wp_movz fun d hd ed => WP.block_nil
    ⟨h.of_control (hc.trans hd) (by decide), ?_, ?_⟩
  · rw [hd.get .x24, ec, h.env.x19]
    exact congrArg (fun d => scr σ + BitVec.ofNat 64 d) (by omega)
  · rw [ed]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

theorem stepI_ok {sha3 : Impl.Sha3.AArch64.PairKernel} {σ s : State} {b j n : Nat} {L : Nat → List Zq} (hp : Pre 3 σ) (h : Rows 3 (b + j) σ L s)
    (hb : b + j < 6) (h24 : s.gpr .x24 = blk σ (b + j) 0) (h28 : s.gpr .x22 = BitVec.ofNat 64 (n - j)) (hj : j < n) :
    WP isa (step sha3) s fun t => Rows 3 (b + (j + 1)) σ L t ∧ t.gpr .x24 = blk σ (b + (j + 1)) 0 ∧
      t.gpr .x22 = BitVec.ofNat 64 (n - (j + 1)) := by
  refine WP.mono (step_ok hp h hb h24) fun u ⟨hu, e24, e28⟩ => ⟨hu, e24, ?_⟩
  rw [e28, h28, show n - j = (n - (j + 1)) + 1 by omega, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

/-- The next `n` blocks of each stream. -/
theorem squeezeN_ok {sha3 : Impl.Sha3.AArch64.PairKernel} {σ s : State} {b n : Nat} {L : Nat → List Zq} (hp : Pre 3 σ) (h : Rows 3 b σ L s)
    (hn : 0 < n) (hb : b + n ≤ 6) : WP isa (squeezeN sha3 (168 * b) n) s (Rows 3 (b + n) σ L) := by
  unfold squeezeN
  refine WP.seq (WP.mono (squeezeInit_ok h hn hb) fun d hd => ?_)
  refine WP.loop (M := isa) (fun m t => ∃ j, j < n ∧ m = n - j ∧ Rows 3 (b + j) σ L t ∧ t.gpr .x24 = blk σ (b + j) 0 ∧
    t.gpr .x22 = BitVec.ofNat 64 (n - j)) (fun m t ⟨j, hj, hm, hR, h24, h28⟩ => ?_) n d ⟨0, hn, rfl, hd⟩
  subst hm
  refine WP.mono (stepI_ok hp hR (by omega) h24 h28 hj) fun u ⟨hu, e24, e⟩ => ?_
  rw [eval_nonzero, e, ofNat_bne_zero (by omega)]
  by_cases hl : j + 1 = n
  · left; subst hl; exact ⟨by simp, hu⟩
  · right; exact ⟨by simp; omega, n - (j + 1), by omega, j + 1, by omega, rfl, hu, e24, rfl⟩

end squeeze

section result
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej (sixth flags rejNTT3Main)
open VG.Proof.MlDsa.Sample

theorem sixth_ok {sha3 : Impl.Sha3.AArch64.PairKernel} {σ s : State} (hp : Pre 3 σ) (h : Rows 3 5 σ (fun k => prefixRow σ k 840) s)
    (hf : Flags 3 (fun k => prefixRow σ k 840) s) : WP isa (sixth sha3) s (Done 3 σ) := by
  by_cases hz : s.gpr .x27 = 0#64
  · exact WP.ite true (by rw [eval_zero, hz]; rfl) (fun _ => WP.block_nil (h.early_done hf hz)) (by simp)
  · refine WP.ite false (by rw [eval_zero]; exact congrArg some (beq_eq_false_iff_ne.mpr hz)) (by simp) fun _ => ?_
    refine WP.seq (WP.mono (squeezeN_ok hp h (b := 5) (n := 1) (by decide) (by decide)) fun a ha => WP.seq ?_)
    refine WP.mono (segments_ok hp ha rfl (by decide : 840 + 3 * 56 ≤ 168 * 6) (by decide) 0) fun b hb => ?_
    exact WP.mono (flagsSemantic_ok hp (hb.congr fun k _ => rowResult_prefix σ k 840 56 (by decide)))
      fun _ ⟨ht, hft⟩ => ht.done hft

structure Result (v : Nat) (σ t : State) : Prop where
  abi : abiPreserved σ t
  frame : Frame [aR v σ,scrR σ,⟨σ.sp - 48, 48⟩] σ.mem t.mem
  rd : t.rd=σ.rd
  wr : t.wr=σ.wr
  stored : ∀k<v,Stored t.mem (polyP σ k) (prefixRow σ k 1008)
  status : t.gpr .x0=if (∀k<v,(prefixRow σ k 1008).length=256) then 1#64 else 0#64

theorem finish_mem {v : Nat} {σ s : State} (hp : Pre v σ) (h : Done v σ s) :
    WP isa (.block (([.subImm .x .x27 .x27 1,.lsr .x .x27 .x27 63] : List Instr)++
      Impl.MlDsa.AArch64.Sample.Rej4.epi)) s fun t => Result v σ t ∧ t.mem=s.mem := by
  refine wp_subImm (by decide) fun a ha ea => wp_lsr (by decide) fun b hb eb => ?_
  have he : Env v σ b := h.env.lowStep (rs := [])
    (by rw [hb.mem,ha.mem]; exact Frame.refl _ _) (by simp)
    (hb.rd.trans ha.rd) (hb.wr.trans ha.wr) (hb.sp.trans ha.sp)
    (fun r hr => by
      have hn : r∉[Reg.x27] := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hb.get r hn,ha.get r hn])
  have eflag : b.gpr .x27=if (∀k<v,(prefixRow σ k 1008).length=256) then 1#64 else 0#64 := by
    rw [eb,ea,smallFlag_status _ h.flags.bound]
    by_cases hz : s.gpr .x27=0#64
    · simp only [ite_eq_left hz,ite_eq_left (h.flags.zero.mp hz)]
    · simp only [ite_eq_right hz,ite_eq_right (fun he => hz (h.flags.zero.mpr he))]
  refine WP.mono (epi_with he (fun d n hn => in_scr_rd hp he.wr hn)) fun t ht => ?_
  exact ⟨⟨ht.1,by rw [ht.2.1]; exact he.frame,ht.2.2.2.1.trans he.rd,
    ht.2.2.2.2.trans he.wr,by simpa only [ht.2.1,hb.mem,ha.mem] using h.stored,
    ht.2.2.1.trans eflag⟩,ht.2.1.trans (hb.mem.trans ha.mem)⟩

theorem finish_ok {v : Nat} {σ s : State} (hp : Pre v σ) (h : Done v σ s) :
    WP isa (.block (([.subImm .x .x27 .x27 1,.lsr .x .x27 .x27 63] : List Instr)++
      Impl.MlDsa.AArch64.Sample.Rej4.epi)) s (Result v σ) :=
  WP.mono (finish_mem hp h) fun _ h => h.1

theorem three_ok {sha3 : Impl.Sha3.AArch64.PairKernel} {σ : State} (hp : Pre 3 σ) : WP isa (rejNTT3Main sha3) σ (Result 3 σ) := by
  refine WP.seq (WP.mono (start_ok hp) fun a ha => WP.seq ?_)
  refine WP.mono (squeezeN_ok hp ha (b := 0) (n := 5) (by decide) (by decide)) fun b hb => WP.seq ?_
  refine WP.mono (segments_ok hp hb rfl (by decide : 0 + 3 * 280 ≤ 168 * 5) (by decide) 0) fun c hc => WP.seq ?_
  refine WP.mono (flagsSemantic_ok hp (hc.congr (R := fun k => prefixRow σ k 840) fun k _ => rfl)) fun d ⟨hd, hf⟩ => ?_
  exact WP.seq (WP.mono (sixth_ok hp hd hf) fun e he => finish_ok hp he)

def Outcome (v : Nat) (σ t : State) : Prop :=
  let r := (t.gpr .x0).setWidth 32
  (r=1 → ∀k<v,Proof.MlDsa.Reduced t.mem (Proof.MlDsa.poly4 (aP σ) k)) ∧
    ((r=1 ∧ ∀k<v,∃b : Spec.MlDsa.Bounds,Spec.MlDsa.rejNTTPoly b.rejNTT
      (Proof.MlDsa.seed4 σ.mem (seedP σ) k)=some (Proof.MlDsa.polyAt t.mem (Proof.MlDsa.poly4 (aP σ) k))) ∨
     (r=0 ∧ ∃k<v,Spec.MlDsa.rejNTTPoly Spec.MlDsa.minBounds.rejNTT
      (Proof.MlDsa.seed4 σ.mem (seedP σ) k)=none))

theorem prefixRow_spec (σ : State) (k : Nat) :
    prefixRow σ k 1008=rnFold [] (Spec.MlDsa.G (Proof.MlDsa.seed4 σ.mem (seedP σ) k) 1008) := by
  unfold prefixRow
  rw [streamBytes_full]

theorem Result.outcome {v : Nat} {σ t : State} (h : Result v σ t) : Outcome v σ t := by
  unfold Outcome
  by_cases hall : ∀k<v,(prefixRow σ k 1008).length=256
  · have hr : (t.gpr .x0).setWidth 32=1 := by rw [h.status,ite_eq_left hall]; rfl
    have hp : ∀k<v,Proof.MlDsa.PolyIs t.mem (polyP σ k) (toPoly (prefixRow σ k 1008)) :=
      fun k hk => stored_polyIs (h.stored k hk) (hall k hk)
    refine ⟨fun _ k hk => (hp k hk).1,.inl ⟨hr,fun k hk =>
      ⟨{Spec.MlDsa.minBounds with rejNTT := 1008},?_⟩⟩⟩
    have hs := hall k hk
    rw [prefixRow_spec] at hs
    rw [rejNTT_some hs]
    exact congrArg some (by
      rw [← prefixRow_spec]
      exact (hp k hk).2.symm)
  · have hr : (t.gpr .x0).setWidth 32=0 := by rw [h.status,ite_eq_right hall]; rfl
    refine ⟨fun hh => absurd (hr.symm.trans hh) (by decide),.inr ⟨hr,?_⟩⟩
    simp only [Classical.not_forall] at hall
    obtain ⟨k,hk,hbad⟩ := hall
    refine ⟨k,hk,rejNTT_none (B := 1008) (by decide) (by decide) ?_⟩
    simpa only [prefixRow_spec] using hbad

end result

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
