module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.NttTable
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Core
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InnerBank
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Representation
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.StaticCore
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TableMemory
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TailBank
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Traversal
public import VerifiedGarbage.Proof.MlDsa.Arith.Mem
public import VerifiedGarbage.Proof.MlDsa.Contract
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MemoryBank
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MemoryOuterPass
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MemorySchedule
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttTiming
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TableWords
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TraversalCorrect
import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly
import VerifiedGarbage.Proof.MlKem.AArch64.Common

/-! ## From `Mem.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG.Spec.MlDsa
open VG.Proof.MlDsa.Arith

theorem positiveWord_field (x : BitVec 32) :
    ofNat (positiveWord x).toNat = ofInt x.toInt := by
  have hp := positive_bounds (BitVec.le_toInt x) (BitVec.toInt_lt (x := x))
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [val_ofNat, Int.natCast_emod, positiveWord_nat,
    Int.toNat_of_nonneg (by omega_using [hp]), VG.Proof.MlDsa.KeyGen.ofInt_val]
  exact positive_mod _

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `TailValues.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

def tailGroupSchedule (u : Nat) (root : Nat → Nat → Nat → Nat) (p : Fin 4 × Nat) : List Traversal.Op :=
  Traversal.packedSchedule (32*u+8*p.1.val) p.2 (root p.1.val p.2)

theorem tailValues_field (v : Vector (BitVec 128) 8) (w : Poly) (ps : List (Fin 4 × Nat))
    (hps : ∀ p∈ps,p.2=1 ∨ p.2=2) (root : Nat → Nat → Nat → Nat) {u : Nat} (hu : u<8) {b : Int}
    (hb : 0≤b) (hs : b+16760834*(ps.length : Int)<2147483648)
    (hv : BankBound v b) (hf : InnerBankField u v w) :
    BankBound (tailValues v (fun g len e => (zetaNat (root g len e) : Int)) ps)
      (b+16760834*(ps.length : Int)) ∧
    InnerBankField u (tailValues v (fun g len e => (zetaNat (root g len e) : Int)) ps)
      (Traversal.run (ps.flatMap (tailGroupSchedule u root)) w) := by
  induction ps generalizing v w b with
  | nil => simpa only [tailValues,List.length_nil,Int.natCast_zero,Int.mul_zero,Int.add_zero,
      List.flatMap_nil,Traversal.run,List.foldl_nil] using And.intro hv hf
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hs' : b+16760834<2147483648 := by
      simp only [List.length_cons,Int.natCast_add,Int.natCast_one] at hs; omega_using [hs]
    have hb' := packedValues_bound v p.1.isLt hp (fun e => (zetaNat (root p.1.val p.2 e) : Int)) hb hs' hv
    have hf' := packedValues_field v w p.1.isLt hp hu (root p.1.val p.2) hb hs' hv hf
    have hh := ih _ (Traversal.run (tailGroupSchedule u root p) w)
      (fun a ha => hps a (by simp [ha])) (b := b+16760834) (by omega_using [hb]) (by
        simp only [List.length_cons,Int.natCast_add,Int.natCast_one] at hs
        omega_using [hs]) hb' hf'
    simpa only [tailValues,List.length_cons,Int.natCast_add,Int.natCast_one,List.flatMap_cons,
      Traversal.run_append,show b+16760834*((ps.length : Int)+1)=
        (b+16760834)+16760834*(ps.length : Int) by omega_using []] using hh

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `FiveTraversal.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

def innerRootIndex (u gap g : Nat) : Nat :=
  if gap=4 then 8+u else if gap=2 then 16+2*u+g else 32+4*u+g

def tailRootIndex (u g len e : Nat) : Nat :=
  if len=2 then 64+8*u+2*g+e/2 else 128+16*u+4*g+e

theorem inner_schedule (u : Nat) :
    outerSteps.flatMap (innerGroupSchedule u (innerRootIndex u)) ++
      tailSteps.flatMap (tailGroupSchedule u (tailRootIndex u))=Traversal.innerSlice u := by
  simp [outerSteps,tailSteps,innerGroupSchedule,tailGroupSchedule,innerRootIndex,tailRootIndex,
    Traversal.innerRegGroupSchedule,Traversal.packedSchedule,Traversal.innerSlice,Traversal.innerLoc,
    show (3:Fin 4).val=3 from rfl,List.range_succ,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  omega_using []

theorem fiveValues_field (v : Vector (BitVec 128) 8) (w : Poly) {u : Nat} (hu : u<8)
    (hv : BankBound v (15*8380417)) (hf : InnerBankField u v w) :
    (∀ i : Fin 8, ∀ e<4, (vword (fiveValues v (innerRoot u) (tailRoot u))[i.val] e).toNat<3*8380417) ∧
    (∀ i : Fin 8, ∀ e<4, ofNat (vword (fiveValues v (innerRoot u) (tailRoot u))[i.val] e).toNat=
      (Traversal.run (Traversal.innerSlice u) w)[Traversal.innerLoc u i.val e]!) := by
  have hi := innerValues_field v w outerSteps outerSteps_valid (innerRootIndex u) hu
    (by decide) (by decide) hv hf
  have ht := tailValues_field _ _ tailSteps tailSteps_valid (tailRootIndex u) hu
    (by decide) (by decide) hi.1 hi.2
  have hei : (fun gap g _ => (zetaNat (innerRootIndex u gap g) : Int))=innerRoot u := rfl
  have het : (fun g len e => (zetaNat (tailRootIndex u g len e) : Int))=tailRoot u := rfl
  rw [hei,het,← Traversal.run_append,inner_schedule] at ht
  constructor
  · intro i e he
    simp only [fiveValues,Vector.getElem_map,positiveVector_word _ he,positiveWord_nat]
    have hb := positive_lt_three_q
      (BitVec.le_toInt (vword (tailValues (innerValues v (innerRoot u) outerSteps) (tailRoot u) tailSteps)[i.val] e))
      (BitVec.toInt_lt (x := vword (tailValues (innerValues v (innerRoot u) outerSteps) (tailRoot u) tailSteps)[i.val] e))
    simp only [q] at hb
    omega
  · intro i e he
    simp only [fiveValues,Vector.getElem_map,positiveVector_word _ he,positiveWord_field]
    exact ht.2 i e he

end VG.Proof.MlDsa.AArch64.Optimized

end

end

/-! ## From `MemoryInner.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

private theorem positive_toInt {x : BitVec 32} (h : x.toNat<3*8380417) :
    x.toInt=(x.toNat : Int) := by
  have ht := BitVec.toInt_eq_toNat_cond x
  split at ht <;> omega_arith

private theorem ofInt_nat (n : Nat) : ofInt (n : Int)=ofNat n := by
  apply Fin.ext
  simp only [ofInt,ofNat,Fin.val_ofNat,← Int.natCast_emod,Int.toNat_natCast,Nat.mod_mod]

def fiveMemStep (m : Mem) (p : Addr) (u : Nat) : Mem :=
  writeBank (fiveValues (readBank m (coeffAddr p (32*u)) 16) (innerRoot u) (tailRoot u))
    (coeffAddr p (32*u)) 16 m

theorem readInner_bank {m : Mem} {p : Addr} {w : Poly} {u : Nat} (hu : u<8)
    (h : SignedPolyIs m p w (-15*8380417) (15*8380417)) :
    BankBound (readBank m (coeffAddr p (32*u)) 16) (15*8380417) ∧
      InnerBankField u (readBank m (coeffAddr p (32*u)) 16) w := by
  constructor
  · intro i e he
    rw [readBank_coeff m p (32*u) 4 i he]
    exact h.bound _ (by unfold n; omega_using [hu, he])
  · intro i e he
    rw [readBank_coeff m p (32*u) 4 i he]
    exact h.value _ (by unfold n; omega_using [hu, he])

theorem fiveMemStep_at (m : Mem) (p : Addr) {u : Nat} (hu : u<8) (i : Fin 8)
    {e : Nat} (he : e<4) :
    coeffAt (fiveMemStep m p u) p (32*u+4*i.val+e)=
      vword (fiveValues (readBank m (coeffAddr p (32*u)) 16) (innerRoot u) (tailRoot u))[i.val] e := by
  unfold fiveMemStep
  exact writeBank_coeff_at _ m p (start := 32*u) (step := 4) (by decide) (by omega_using [hu]) i he

theorem fiveMemStep_outside (m : Mem) (p : Addr) {u k : Nat} (hu : u<8) (hk : k<256)
    (ho : k/32≠u) : coeffAt (fiveMemStep m p u) p k=coeffAt m p k := by
  unfold fiveMemStep
  exact writeBank_coeff_outside _ m p (start := 32*u) (step := 4) (by omega_using [hu]) hk (fun i => by omega_using [ho])

/-- One contiguous slice preserves the signed representation globally and
normalizes its own 32 coefficients into the positive range. -/
theorem fiveMemStep_field {m : Mem} {p : Addr} {w : Poly} {u : Nat} (hu : u<8)
    (h : SignedPolyIs m p w (-15*8380417) (15*8380417)) :
    SignedPolyIs (fiveMemStep m p u) p (Traversal.run (Traversal.innerSlice u) w)
      (-15*8380417) (15*8380417) ∧
    (∀ k<256, k/32=u → (coeffAt (fiveMemStep m p u) p k).toNat<3*8380417) := by
  have hb := readInner_bank hu h
  have hv := fiveValues_field _ w hu hb.1 hb.2
  have hAt (k : Nat) (hk : k<256) (he : k/32=u) :
      (coeffAt (fiveMemStep m p u) p k).toNat<3*8380417 ∧
      ofNat (coeffAt (fiveMemStep m p u) p k).toNat=
        (Traversal.run (Traversal.innerSlice u) w)[k]! := by
    let i : Fin 8 := ⟨k%32/4,by omega_using []⟩
    have heq : k=32*u+4*i.val+k%4 := by dsimp only [i]; omega_using [he]
    rw [heq,fiveMemStep_at m p hu i (by omega_using [])]
    exact ⟨hv.1 i _ (by omega_using []),hv.2 i _ (by omega_using [])⟩
  constructor
  · constructor
    · intro k hk
      by_cases he : k/32=u
      · have hv := (hAt k hk he).1
        rw [positive_toInt hv]
        omega_using [hv]
      · rw [fiveMemStep_outside m p hu hk he]
        exact h.bound k hk
    · intro k hk
      by_cases he : k/32=u
      · have hv := hAt k hk he
        rw [positive_toInt hv.1,ofInt_nat]
        exact hv.2
      · rw [fiveMemStep_outside m p hu hk he,
          Traversal.run_outside _ _ _ (Traversal.inner_supported ⟨u,hu⟩) w hk he]
        exact h.value k hk
  · intro k hk he
    exact (hAt k hk he).1

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `MemoryInnerPass.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

def innerFieldPass (w : Poly) : Nat → Poly
  | 0 => w
  | u+1 => Traversal.run (Traversal.innerSlice u) (innerFieldPass w u)

theorem innerFieldPass_eq (w : Poly) (N : Nat) :
    innerFieldPass w N=Traversal.run ((List.range N).flatMap Traversal.innerSlice) w := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [innerFieldPass,ih,List.range_succ,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,Traversal.run_append]

theorem fivePassMem_step (m : Mem) (p : Addr) (u : Nat) :
    fivePassMem m p innerRoot tailRoot (u+1)=
      fiveMemStep (fivePassMem m p innerRoot tailRoot u) p u := by
  simp only [fivePassMem,fiveMemStep,coeffAddr,show 128*u=4*(32*u) by omega_using []]

theorem fivePassMem_field_prefix {m : Mem} {p : Addr} {w : Poly}
    (h : SignedPolyIs m p w (-15*8380417) (15*8380417)) {N : Nat} (hn : N≤8) :
    SignedPolyIs (fivePassMem m p innerRoot tailRoot N) p (innerFieldPass w N)
      (-15*8380417) (15*8380417) ∧
    (∀ k<32*N, (coeffAt (fivePassMem m p innerRoot tailRoot N) p k).toNat<3*8380417) := by
  induction N with
  | zero => exact ⟨h,fun k hk => by omega⟩
  | succ N ih =>
    have hi := ih (by omega_using [hn])
    have hs := fiveMemStep_field (u := N) (by omega_using [hn]) hi.1
    rw [fivePassMem_step]
    refine ⟨hs.1,?_⟩
    intro k hk
    by_cases he : k/32=N
    · exact hs.2 k (by omega_using [hn, hk]) he
    · rw [fiveMemStep_outside _ _ (by omega_using [hn]) (by omega_using [hn, hk]) he]
      exact hi.2 k (by omega_using [hk, he])

/-- All eight slices finish in the positive internal representation, with the
same field polynomial as the exact inner NTT traversal. -/
theorem fivePassMem_field {m : Mem} {p : Addr} {w : Poly}
    (h : SignedPolyIs m p w (-15*8380417) (15*8380417)) :
    PosPolyIs (fivePassMem m p innerRoot tailRoot 8) p
      (Traversal.run Traversal.innerSchedule w) := by
  have hp := fivePassMem_field_prefix h (N := 8) (by decide)
  rw [innerFieldPass_eq] at hp
  constructor
  · intro k hk
    exact hp.2 k hk
  · apply ext_getElem!
    intro k hk
    rw [polyAt_get _ _ hk]
    have hb := hp.2 k hk
    have hv := hp.1.value k hk
    have ht := BitVec.toInt_eq_toNat_cond
      (coeffAt (fivePassMem m p innerRoot tailRoot 8) p k)
    have he : (coeffAt (fivePassMem m p innerRoot tailRoot 8) p k).toInt=
        ((coeffAt (fivePassMem m p innerRoot tailRoot 8) p k).toNat : Int) := by
      split at ht <;> omega_arith
    rw [he] at hv
    have hc (j : Nat) : ofInt (j : Int)=ofNat j := by
      apply Fin.ext
      simp only [ofInt,ofNat,Fin.val_ofNat,← Int.natCast_emod,Int.toNat_natCast,Nat.mod_mod]
    rw [hc] at hv
    exact hv

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `MemoryTraversal.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.Spec.MlDsa VG.Proof.MlDsa.Arith

/-- The exact stored result of the complete selected machine schedule is the
standard forward NTT, represented by positive words below three times q. -/
theorem nttMemory_field {m : Mem} {p : Addr} {w : Poly} (h : PolyIs m p w) :
    PosPolyIs (nttMemory m p ordinaryRoot innerRoot tailRoot) p (ntt w) := by
  have ho := outerPass_all h
  have hi := fivePassMem_field (by
    simpa only [Int.neg_mul] using ho)
  have hz : ordinaryRoot=(fun k => (zetaNat k : Int)) := rfl
  simpa only [nttMemory,hz,Traversal.traversal_ntt] using hi

end VG.Proof.MlDsa.AArch64.Optimized

end

end

/-! ### `MlDsa.AArch64.Optimized.NttVerified`, which this module and modules that import it used -/

section

/-! ### `MlDsa.PositiveNttContract`, which this module and modules that import it used -/

section

/-!
# ML-DSA: the contract of NTTs with positive representatives

Not trusted: the contracts that the proofs of internal functions (`Rust.Internal`),
which only verified code calls, are of, and that the proofs of their callers
compose. Only the callers' contracts, in `Spec/`, are trusted.

Separate internal transform contracts. They retain the standard NTT field
value while explicitly allowing positive representatives below three times q.
The canonical `nttContract`, `Reduced`, and `PolyIs` contracts are unchanged.
-/

@[expose] public section

namespace VG.Proof.MlDsa

open VG.Spec VG.Spec.MlDsa

/-- Internal positive representatives, not canonical residues. -/
def PositivePolyIs (m : Mem) (p : Addr) (f : Poly) : Prop :=
  (∀ i<n, (coeffAt m p i).toNat<3*q) ∧ polyAt m p=f

def positiveNttSig : Sig where
  params := [("f",.array true .u32 256)]

def positiveNttContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  positiveNttSig.contract A
    (pre := fun f m => Reduced m f)
    (post := fun f m m' _ => PositivePolyIs m' f (ntt (polyAt m f)))
    (writeArgs := true) (stack := stack)

def positiveNttOutSig : Sig where
  params := [("out",.array true .u32 256),("f",.array false .u32 256)]

/-- Separate source and destination; callers needing exact aliasing use the
in-place helper. No initial destination contents are required. -/
def positiveNttOutContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  positiveNttOutSig.contract A
    (pre := fun _out f m => Reduced m f)
    (post := fun out f m m' _ => PositivePolyIs m' out (ntt (polyAt m f)))
    (writeArgs := true) (stack := stack)

end VG.Proof.MlDsa

end

end

/-! ## From `NttContract.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

def positiveNttK : Contract isa where
  pre s := expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED") ∈ s.rd++s.wr ∧
    outputRegion (s.gpr .x0) ∈ s.wr ∧
    (expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED")).Disjoint (outputRegion (s.gpr .x0)) ∧
    ExpandedArtifact s.mem (s.syms "VG_MLDSA_NTT_EXPANDED") ∧ Reduced s.mem (s.gpr .x0)
  post s t := PositivePolyIs t.mem (s.gpr .x0) (ntt (polyAt s.mem (s.gpr .x0)))
  pub s t := s.gpr .x0=t.gpr .x0 ∧ s.sp=t.sp ∧
    s.syms "VG_MLDSA_NTT_EXPANDED"=t.syms "VG_MLDSA_NTT_EXPANDED"

theorem positiveNtt_correct (s : State) (hp : positiveNttK.pre s) :
    ∃ trace t, Exec isa staticNtt s trace t ∧ abiPreserved s t ∧ positiveNttK.post s t := by
  obtain ⟨htr,hw,hsep,ht,hred⟩ := hp
  obtain ⟨tr,t,he,hk,hf,hm⟩ := staticNtt_words_ok ht htr hw hsep
  have hv := nttMemory_field (m := s.mem) (p := s.gpr .x0) ⟨hred,rfl⟩
  rw [← hm] at hv
  refine ⟨tr,t,he,⟨?_,hk.sp,hk.vcs⟩,hv.bound,hv.value⟩
  intro r hr
  apply hk.gpr r
  simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem positiveNtt_ct : ConstantTime isa positiveNttK.pre positiveNttK.pub staticNtt := by
  intro s t tr₁ tr₂ s' t' _ _ hp he₁ he₂
  apply staticNtt_ct s t tr₁ tr₂ s' t' trivial trivial ?_ he₁ he₂
  refine ⟨VG.Proof.MlKem.AArch64.agree_of hp.2.1 ?_,?_⟩
  · intro r hr
    have he : r=.x0 := by simpa only [List.mem_singleton] using hr
    subst r; exact hp.1
  · intro name hn
    have he : name="VG_MLDSA_NTT_EXPANDED" := by simpa only [List.mem_singleton] using hn
    subst name; exact hp.2.2

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `NttSat.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

def nttSat : State where
  gpr r := if r=.x0 then 4096 else 0
  sp := 131072
  syms _ := 65536
  mem := constMem 65536 staticNttWords
  rd := [⟨65536,3904⟩]
  wr := [⟨4096,1024⟩]

theorem nttSat_held : ∀ i<488,
    nttSat.mem.readW (65536+BitVec.ofNat 64 (8*i)) 64=staticNttWords.getD i 0 := by
  intro i hi
  dsimp only [nttSat]
  exact constMem_held 65536 staticNttWords (by rw [TableConstants.staticNttWords_length]; decide)
    i (by rw [TableConstants.staticNttWords_length]; exact hi)

theorem nttSat_reduced : Reduced nttSat.mem 4096 := by
  intro i hi
  simp only [nttSat,coeffAt,Mem.readW,BitVec.setWidth_eq]
  rw [Mem.read_eq_of_bytes (v := (0#32)) ?_]
  · decide
  · intro j hj
    have ha : ¬ ((4096+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j)-65536).toNat<8*staticNttWords.length := by
      rw [TableConstants.staticNttWords_length]
      have hi' : i<256 := hi
      simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat,show (4096:BitVec 64).toNat=4096 by decide,
        show (65536:BitVec 64).toNat=65536 by decide]
      omega_using [hj, hi']
    simp only [constMem,ha,ite_false]
    simp

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `NttVerified.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

theorem nttConsts_eq : nttConsts=[("VG_MLDSA_NTT_EXPANDED",staticNttWords)] := rfl

theorem positiveNtt_pre {s : State}
    (h : (positiveNttContract (abi.withConsts nttConsts)).pre s) : positiveNttK.pre s := by
  sig_pre [positiveNttContract,positiveNttSig,abi,argRegs,nttConsts_eq,Abi.withConsts,
    Abi.constRegions,Abi.constsHeld,TableConstants.staticNttWords_length,stackBelow] at h
  obtain ⟨hd,held,_,hsep,_,ht,hw,_,hred⟩ := h
  have hrd : s.rd=[expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED")] := by
    rw [← List.take_append_drop (s.rd.length-1) s.rd,ht,hd]
    rfl
  refine ⟨by rw [hrd]; simp,by rw [hw]; simp [outputRegion],?_,?_,hred⟩
  · exact hsep _ (by rw [hw]; simp [outputRegion])
  · intro i hi
    have hh := held i hi
    have eq (xs : List (BitVec 64)) (j : Nat) (hj : j<xs.length) : xs.getD j 0=xs[j]! := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some,getElem!_pos xs j hj]
    exact hh.trans (eq _ _ (by rw [TableConstants.staticNttWords_length]; exact hi))

 theorem positiveNtt_spec_pre {s : State}
    (hrd : s.rd=[expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED")])
    (hwr : s.wr=[outputRegion (s.gpr .x0)])
    (held : ∀ i<488,s.mem.readW (s.syms "VG_MLDSA_NTT_EXPANDED"+BitVec.ofNat 64 (8*i)) 64=
      staticNttWords.getD i 0)
    (hfit : (s.syms "VG_MLDSA_NTT_EXPANDED").toNat+3904≤2^64)
    (hsep : (expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED")).Disjoint (outputRegion (s.gpr .x0)))
    (hal : (s.syms "VG_MLDSA_NTT_EXPANDED").toNat%64=0)
    (hpfit : (s.gpr .x0).toNat+1024≤2^64) (hred : Reduced s.mem (s.gpr .x0)) :
    (positiveNttContract (abi.withConsts nttConsts)).pre s := by
  sig_pre [positiveNttContract,positiveNttSig,abi,argRegs,nttConsts_eq,Abi.withConsts,
    Abi.constRegions,Abi.constsHeld,TableConstants.staticNttWords_length,stackBelow]
  refine ⟨by rw [hrd]; rfl,held,hfit,?_,hal,by rw [hrd]; rfl,hwr,hpfit,hred⟩
  intro r hr
  rw [hwr] at hr
  have he := List.mem_singleton.mp hr
  subst r
  exact hsep

theorem positiveNtt_sat : (positiveNttContract (abi.withConsts nttConsts)).pre nttSat := by
  exact positiveNtt_spec_pre rfl rfl nttSat_held (by decide)
    (Region.disjoint_of_sep (by decide)) (by decide) (by decide) nttSat_reduced

/-- A separate positive-output contract: no canonical-output claim is used. -/
theorem positiveNtt_verified : Verified target staticNtt
    (positiveNttContract (abi.withConsts nttConsts)) := by
  refine Verified.of_correct positiveNtt_correct positiveNtt_ct
    { pre := fun _ h => positiveNtt_pre h,post := ?_,pub := ?_,sat := ⟨nttSat,positiveNtt_sat⟩ }
  · intro s t _ h
    sig_post [positiveNttContract,positiveNttSig,abi,argRegs,Abi.withConsts,nttConsts_eq]
    exact h
  · intro s t _ _ h
    sig_pub [positiveNttContract,positiveNttSig,abi,argRegs,Abi.withConsts,nttConsts_eq] at h
    exact ⟨h.2.2,h.1,h.2.1⟩

end VG.Proof.MlDsa.AArch64.Optimized

end

end

end

/-! ## From `MemoryOut.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

/-- A disjoint source polynomial is unchanged throughout the outer pass. -/
theorem outerOutPass_source {m : Mem} {p src : Addr} {z : Nat → Int} {u : Nat}
    (hu : u≤8) (hd : (polyRegion src).Disjoint (polyRegion p))
    {k : Nat} (hk : k<n) :
    coeffAt (outerOutPassMem m p src z u) src k=coeffAt m src k := by
  have hf : Frame [outputRegion p] m (outerOutPassMem m p src z u) :=
    outerOutPass_frame (fun v hv i => outer_contains p (by omega_using [hu, hv]) i)
  exact coeffAt_frame hf (by intro r hr; have he := List.mem_singleton.mp hr; subst r; exact hd) hk

/-- The next source bank equals the corresponding in-place input bank. -/
theorem outerOutPass_bank {m : Mem} {p src : Addr} {z : Nat → Int} {u : Nat}
    (hu : u<8) (hd : (polyRegion src).Disjoint (polyRegion p)) :
    readBank (outerOutPassMem m p src z u) (coeffAddr src (4*u)) 128 =
      readBank (outerPassMem m src z u) (coeffAddr src (4*u)) 128 := by
  apply Vector.ext
  intro i hi
  apply vec_ext
  intro e he
  rw [readBank_coeff _ src (4*u) 32 ⟨i,hi⟩ he,
    readBank_coeff _ src (4*u) 32 ⟨i,hi⟩ he]
  have hk : 4*u+32*i+e<n := by change 4*u+32*i+e<256; omega_using [hu, hi, he]
  rw [outerOutPass_source (by omega_using [hu]) hd hk,
    outerPass_untouched m src z (by omega_using [hu]) hk (by omega_using [hu, he])]

/-- Every completed slice agrees word-for-word with the in-place reference. -/
theorem outerOutPass_processed {m : Mem} {p src : Addr} {z : Nat → Int}
    (hd : (polyRegion src).Disjoint (polyRegion p)) {u k : Nat}
    (hu : u≤8) (hk : k<n) (hprocessed : k%32/4<u) :
    coeffAt (outerOutPassMem m p src z u) p k=
      coeffAt (outerPassMem m src z u) src k := by
  induction u with
  | zero => omega
  | succ u ih =>
    have hp (a : Addr) : a+BitVec.ofNat 64 (16*u)=coeffAddr a (4*u) := by
      simp only [coeffAddr,show 4*(4*u)=16*u by omega_using []]
    simp only [outerOutPassMem,outerPassMem,outerOutMemStep,outerMemStep,hp]
    rw [outerOutPass_bank (by omega_using [hu]) hd]
    by_cases he : k%32/4=u
    · have ki : k/32<8 := by change k<256 at hk; omega_using [hk]
      have ke : k=4*u+32*(k/32)+k%4 := by omega_using [he]
      rw [ke,writeBank_coeff_at (start := 4*u) (step := 32) (e := k%4) _ _ p (by decide) (by omega_using [hu]) ⟨k/32,ki⟩ (by omega_using []),
        writeBank_coeff_at (start := 4*u) (step := 32) (e := k%4) _ _ src (by decide) (by omega_using [hu]) ⟨k/32,ki⟩ (by omega_using [])]
    · have hout : ∀ i : Fin 8, ¬(4*u+32*i.val≤k ∧ k<4*u+32*i.val+4) := by
        intro i; omega_using [hu, he]
      rw [writeBank_coeff_outside (step := 32) _ _ p (by omega_using [hu]) hk hout,
        writeBank_coeff_outside (step := 32) _ _ src (by omega_using [hu]) hk hout]
      exact ih (by omega_using [hu]) (by omega_using [hprocessed, he])

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `MemoryOutTraversal.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.Spec.MlDsa VG.Proof.MlDsa.Arith

/-- The separate-source outer pass stores exactly the reference field result. -/
theorem outerOutPass_field {m : Mem} {p src : Addr} {w : Poly}
    (h : PolyIs m src w) (hd : (polyRegion src).Disjoint (polyRegion p)) :
    SignedPolyIs (outerOutPassMem m p src ordinaryRoot 8) p
      (Traversal.run Traversal.outerSchedule w) (-(15*8380417)) (15*8380417) := by
  apply (outerPass_all h).congr
  intro k hk
  exact outerOutPass_processed hd (by decide) hk (by omega_using [])

/-- A disjoint-source optimized transform implements the standard NTT. -/
theorem outMemory_field_disjoint {m : Mem} {p src : Addr} {w : Poly}
    (h : PolyIs m src w) (hd : (polyRegion src).Disjoint (polyRegion p)) :
    PosPolyIs (outMemory m p src ordinaryRoot innerRoot tailRoot) p (ntt w) := by
  have ho := outerOutPass_field h hd
  have hi := fivePassMem_field (by simpa only [Int.neg_mul] using ho)
  simpa only [outMemory,Traversal.traversal_ntt] using hi

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `NttOutContract.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

def positiveNttOutK : Contract isa where
  pre s := expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED") ∈ s.rd++s.wr ∧
    outputRegion (s.gpr .x0) ∈ s.wr ∧
    outputRegion (s.gpr .x1) ∈ s.rd++s.wr ∧
    (outputRegion (s.gpr .x1)).Disjoint (outputRegion (s.gpr .x0)) ∧
    (expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED")).Disjoint (outputRegion (s.gpr .x0)) ∧
    ExpandedArtifact s.mem (s.syms "VG_MLDSA_NTT_EXPANDED") ∧ Reduced s.mem (s.gpr .x1)
  post s t := PositivePolyIs t.mem (s.gpr .x0) (ntt (polyAt s.mem (s.gpr .x1)))
  pub s t := s.gpr .x0=t.gpr .x0 ∧ s.gpr .x1=t.gpr .x1 ∧ s.sp=t.sp ∧
    s.syms "VG_MLDSA_NTT_EXPANDED"=t.syms "VG_MLDSA_NTT_EXPANDED"

theorem positiveNttOut_correct (s : State) (hp : positiveNttOutK.pre s) :
    ∃ trace t, Exec isa outNtt s trace t ∧ abiPreserved s t ∧ positiveNttOutK.post s t := by
  obtain ⟨htr,hw,hr,hio,hsep,ht,hred⟩ := hp
  obtain ⟨tr,t,he,hk,hf,hm⟩ := outNtt_words_ok ht htr hr hw hsep
  have hv := outMemory_field_disjoint (m := s.mem) (p := s.gpr .x0) ⟨hred,rfl⟩ hio
  rw [← hm] at hv
  refine ⟨tr,t,he,⟨?_,hk.sp,hk.vcs⟩,hv.bound,hv.value⟩
  intro r hr
  apply hk.gpr r
  simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem positiveNttOut_ct : ConstantTime isa positiveNttOutK.pre positiveNttOutK.pub outNtt := by
  intro s t tr₁ tr₂ s' t' _ _ hp he₁ he₂
  apply outNtt_ct s t tr₁ tr₂ s' t' trivial trivial ?_ he₁ he₂
  refine ⟨VG.Proof.MlKem.AArch64.agree_of hp.2.2.1 ?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.1
    · exact hp.2.1
  · intro name hn
    have he : name="VG_MLDSA_NTT_EXPANDED" := by simpa only [List.mem_singleton] using hn
    subst name; exact hp.2.2.2

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `NttOutVerified.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

theorem positiveNttOut_pre {s : State}
    (h : (positiveNttOutContract (abi.withConsts nttConsts)).pre s) : positiveNttOutK.pre s := by
  sig_pre [positiveNttOutContract,positiveNttOutSig,abi,argRegs,nttConsts_eq,Abi.withConsts,
    Abi.constRegions,Abi.constsHeld,TableConstants.staticNttWords_length,stackBelow] at h
  obtain ⟨hd,held,_,hsep,_,ht,hw,hio,_,_,hred⟩ := h
  have hrd : s.rd=[outputRegion (s.gpr .x1),expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED")] := by
    rw [← List.take_append_drop (s.rd.length-1) s.rd,ht,hd]
    rfl
  refine ⟨by rw [hrd]; simp,by rw [hw]; simp [outputRegion],by rw [hrd]; simp,
    hio.symm,?_,?_,hred⟩
  · exact hsep _ (by rw [hw]; simp [outputRegion])
  · intro i hi
    have eq (xs : List (BitVec 64)) (j : Nat) (hj : j<xs.length) : xs.getD j 0=xs[j]! := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some,getElem!_pos xs j hj]
    exact (held i hi).trans (eq _ _ (by rw [TableConstants.staticNttWords_length]; exact hi))

theorem positiveNttOut_spec_pre {s : State}
    (hrd : s.rd=[outputRegion (s.gpr .x1),expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED")])
    (hwr : s.wr=[outputRegion (s.gpr .x0)])
    (held : ∀ i<488,s.mem.readW (s.syms "VG_MLDSA_NTT_EXPANDED"+BitVec.ofNat 64 (8*i)) 64=
      staticNttWords.getD i 0)
    (hfit : (s.syms "VG_MLDSA_NTT_EXPANDED").toNat+3904≤2^64)
    (hsep : (expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED")).Disjoint (outputRegion (s.gpr .x0)))
    (hal : (s.syms "VG_MLDSA_NTT_EXPANDED").toNat%64=0)
    (hio : (outputRegion (s.gpr .x0)).Disjoint (outputRegion (s.gpr .x1)))
    (hpfit : (s.gpr .x0).toNat+1024≤2^64) (hsfit : (s.gpr .x1).toNat+1024≤2^64)
    (hred : Reduced s.mem (s.gpr .x1)) :
    (positiveNttOutContract (abi.withConsts nttConsts)).pre s := by
  sig_pre [positiveNttOutContract,positiveNttOutSig,abi,argRegs,nttConsts_eq,Abi.withConsts,
    Abi.constRegions,Abi.constsHeld,TableConstants.staticNttWords_length,stackBelow]
  refine ⟨by rw [hrd]; rfl,held,hfit,?_,hal,by rw [hrd]; rfl,hwr,hio,hpfit,hsfit,hred⟩
  intro r hr
  rw [hwr] at hr
  have he := List.mem_singleton.mp hr
  subst r
  exact hsep

def nttOutSat : State := { nttSat with
  gpr := fun r => if r=.x0 then 8192 else if r=.x1 then 4096 else 0
  rd := [⟨4096,1024⟩,⟨65536,3904⟩]
  wr := [⟨8192,1024⟩] }

theorem positiveNttOut_sat : (positiveNttOutContract (abi.withConsts nttConsts)).pre nttOutSat := by
  apply positiveNttOut_spec_pre (s:=nttOutSat) rfl rfl
  · simpa only [nttOutSat,show nttSat.syms "VG_MLDSA_NTT_EXPANDED"=65536 from rfl] using nttSat_held
  · decide
  · exact Region.disjoint_of_sep (by decide)
  · decide
  · exact Region.disjoint_of_sep (by decide)
  · decide
  · decide
  · simpa only [nttOutSat,nttSat,show (Reg.x1=Reg.x0)=False from propext (by decide),ite_false,ite_true] using nttSat_reduced

theorem positiveNttOut_verified : Verified target outNtt
    (positiveNttOutContract (abi.withConsts nttConsts)) := by
  refine Verified.of_correct positiveNttOut_correct positiveNttOut_ct
    { pre := fun _ h => positiveNttOut_pre h,post := ?_,pub := ?_,sat := ⟨nttOutSat,positiveNttOut_sat⟩ }
  · intro s t _ h
    sig_post [positiveNttOutContract,positiveNttOutSig,abi,argRegs,Abi.withConsts,nttConsts_eq]
    exact h
  · intro s t _ _ h
    sig_pub [positiveNttOutContract,positiveNttOutSig,abi,argRegs,Abi.withConsts,nttConsts_eq] at h
    exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

end VG.Proof.MlDsa.AArch64.Optimized

end
