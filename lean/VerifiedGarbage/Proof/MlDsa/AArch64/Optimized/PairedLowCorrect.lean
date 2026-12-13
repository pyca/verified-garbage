module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Inverse
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.PairedConsts
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.PairedTable
public import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Call
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InnerBank
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseFinalSlice
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseStaticCore
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTraversal
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedEntryAccess
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedFinalMemory
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedFirstMemory
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedKernelReady
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedSaved
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedTableMemory
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ProductLoad
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Representation
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseFinish
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TraversalBank
public import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Basic
public import VerifiedGarbage.Proof.MlDsa.Arith.Mem
public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
public import VerifiedGarbage.Proof.MlDsa.FusedInverseContract
public import VerifiedGarbage.Proof.MlDsa.RawInverseContract
public import VerifiedGarbage.Proof.MlDsa.ResponseZContract
public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.TCB.AArch64.Target
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.InstancePriority
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseCore
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseMemoryCorrect
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MemoryBank
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttCallTiming
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedFirstLoop
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Residue
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseLowWord
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.SliceFrame
import VerifiedGarbage.Proof.MlDsa.Sign.Iter
import VerifiedGarbage.Proof.MlDsa.Verify.Mem
import VerifiedGarbage.Proof.MlKem.AArch64.Common
import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.TCB.AArch64.Simd
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedEntryAccess
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Basic
meta import VerifiedGarbage.Proof.MlKem.AArch64.Common

/-! ### `MlDsa.AArch64.Optimized.ProductMemoryField`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.ProductMemoryBankField`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.ProductPassMemory`, which this module and modules that import it used -/

section

/-! ## From `ProductFive.lean` -/

@[expose] public section

/-! ## From `ProductPassMemory.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

def productValues (m : Mem) (a b : Addr) (u : Nat) : Vector (BitVec 128) 8 :=
  Vector.ofFn fun j => ofVWords
    (centeredProduct (coeffAt m a (32*u+4*j.val)) (coeffAt m b (32*u+4*j.val)))
    (centeredProduct (coeffAt m a (32*u+4*j.val+1)) (coeffAt m b (32*u+4*j.val+1)))
    (centeredProduct (coeffAt m a (32*u+4*j.val+2)) (coeffAt m b (32*u+4*j.val+2)))
    (centeredProduct (coeffAt m a (32*u+4*j.val+3)) (coeffAt m b (32*u+4*j.val+3)))

theorem productValues_word (m : Mem) (a b : Addr) (u : Nat) (j : Fin 8) {e : Nat} (he : e<4) :
    vword (productValues m a b u)[j.val] e=
      centeredProduct (coeffAt m a (32*u+4*j.val+e)) (coeffAt m b (32*u+4*j.val+e)) := by
  simp only [productValues,Vector.getElem_ofFn]
  rw [VG.Proof.MlKem.AArch64.vword_ofVWords _ _ _ _ he]
  have h : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega_using [he]
  rcases h with rfl | rfl | rfl | rfl <;> rfl

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

theorem productValues_bound {m : Mem} {a b : Addr} {f g : Poly}
    (hf : PosPolyIs m a f) (hg : PosPolyIs m b g) {u : Nat} (hu : u<8) :
    BankBound (productValues m a b u) 8380417 := by
  intro j e he
  rw [productValues_word _ _ _ _ _ he]
  have hi : 32*u+4*j.val+e<n := by change 32*u+4*j.val+e<256; omega_using [hu, he]
  have h := centeredProduct_bounds _ _ (hf.bound _ hi) (hg.bound _ hi)
  change -8380417≤_ ∧ _≤8380417
  change -8380417≤_ ∧ _≤147168 at h
  omega_using [h]

theorem productValues_field {m : Mem} {a b : Addr} {f g : Poly}
    (hf : PosPolyIs m a f) (hg : PosPolyIs m b g) {u : Nat} (hu : u<8) :
    InnerBankField u (productValues m a b u) (Representation.product true f g) := by
  intro j e he
  rw [productValues_word _ _ _ _ _ he]
  have hi : 32*u+4*j.val+e<n := by change 32*u+4*j.val+e<256; omega_using [hu, he]
  have hs := centeredProduct_scaled _ _ (hf.bound _ hi) (hg.bound _ hi)
  rw [ofInt_nat_eq,ofInt_nat_eq,← polyAt_get _ _ hi,← polyAt_get _ _ hi,hf.value,hg.value] at hs
  have hc : ofInt 4294967296 * montgomeryRInv = 1 := by decide +kernel
  have hv := congrArg (fun x : Zq => x * montgomeryRInv) hs
  rw [Fin.mul_assoc,hc,Fin.mul_one] at hv
  change _ = (Montgomery.scale montgomeryRInv (multiplyNTT f g))[32*u+4*j.val+e]!
  rw [Montgomery.scale_get,mul_get _ _ hi]
  exact hv

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

end

/-! ## From `ProductMemoryValues.lean` -/

@[expose] public section

/-! ## From `ProductMemoryField.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

theorem local_coordinate (w : Poly) {k : Nat} (hk : k<n) :
    (InverseTraversal.run InverseTraversal.localSchedule w)[k]! =
      (InverseTraversal.run (InverseTraversal.localSlice (k/32)) w)[k]! := by
  exact InverseTraversal.prefix_selected InverseTraversal.localSlice (fun k => k/32) 8
    (fun u hu => InverseTraversal.local_supported ⟨u,hu⟩) w hk (by change k<256 at hk; omega_using [hk])

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

end

end

/-! ## From `RawInverseField.lean` -/

@[expose] public section

/-! ## From `InverseRawBankField.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

/-- Omitting the final correction retains the exact field result in the
strict signed Barrett interval. -/
theorem rawFinalValues_field (v : Vector (BitVec 128) 8) (w : Poly)
    {u : Nat} (hu : u<8) (hv : BankBound v 268173344) (hf : BankField u v w)
    (i : Fin 8) {e : Nat} (he : e<4) :
    -8380417<(vword (rawFinalValues v)[i.val] e).toInt ∧
      (vword (rawFinalValues v)[i.val] e).toInt<2*8380417 ∧
      ofInt (vword (rawFinalValues v)[i.val] e).toInt=
        (InverseTraversal.run (InverseTraversal.stridedSlice u) w)[4*u+32*i.val+e]! * 16382 := by
  have hp := runValues_final_six 0 6 (by decide) v w hu
    ((stageBound_zero v 268173344).mpr hv) hf
  have hl := foldedStage_field _ _ hu hp.1 hp.2 i he
  rw [rawFinalValues,runValues_split_last]
  refine ⟨hl.1,hl.2.1,?_⟩
  simpa only [← InverseTraversal.run_append,stridedOps_eq hu,
    InverseTraversal.stridedLoc,show 32*i.val+4*u+e=4*u+32*i.val+e by omega_using [],
    show ofInt (16382 : Int)=(16382 : Zq) by decide +kernel] using hl.2.2

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

/-! ## From `ProductMemoryCorrect.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

theorem positiveReduced_is {m : Mem} {p : Addr} (h : PositiveReduced m p) :
    PosPolyIs m p (polyAt m p) := ⟨h,rfl⟩

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

/-! ### `MlDsa.AArch64.Optimized.PairedCheckSlot`, which this module and modules that import it used -/

section

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Optimized/PairedCheckOutput.lean`, which only this module imported.
section

/-! ## From `PairedCheckRead.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64

/-- A check sequence preserves any untouched vector, independently of flags. -/
theorem checkRun_read_other (v : Values) (out aux : Addr) (c : CheckConstants)
    (d : CheckData) (js : List (Fin 2 × Fin 8)) (a : Addr)
    (hs : ∀i∈js,Mem.Sep a 16 (out+BitVec.ofNat 64 (1024*i.1.val+128*i.2.val)) 16) :
    (checkRun v out aux c d js).mem.read a 16=d.mem.read a 16 := by
  induction js generalizing d with
  | nil => rfl
  | cons i js ih =>
    change (checkRun v out aux c (checkStep ((v i.1)[i.2.val])
      (out+BitVec.ofNat 64 (1024*i.1.val+128*i.2.val))
      (aux+BitVec.ofNat 64 (1024*i.1.val+128*i.2.val)) c d) js).mem.read a 16=_
    rw [ih _ (fun j hj => hs j (List.mem_cons_of_mem _ hj))]
    exact Mem.read_write_sep (hs i (by simp)) (by decide)

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedCheckOutput.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlDsa.AArch64.Optimized.Response (laneVector reduceWord hintWord)

def checkOutput (raw low high : BitVec 128) (c : CheckConstants) : BitVec 128 :=
  laneVector fun e => hintWord (vword c.gamma e) (reduceWord (vword raw e)+vword low e) (vword high e)

theorem checkStep_read_self (raw : BitVec 128) (out aux : Addr)
    (c : CheckConstants) (d : CheckData) :
    (checkStep raw out aux c d).mem.read out 16=
      checkOutput raw (d.mem.read out 16) (d.mem.read aux 16) c := by
  have hm : (checkStep raw out aux c d).mem =
      d.mem.write out 16 (checkOutput raw (d.mem.read out 16) (d.mem.read aux 16) c) := rfl
  rw [hm]
  exact Mem.readW_writeW_self d.mem out 16
    (checkOutput raw (d.mem.read out 16) (d.mem.read aux 16) c) (by decide)

/-- Once a vector is checked, the remaining distinct checks preserve its output. -/
theorem checkRun_head_output (v : Values) (out aux : Addr) (c : CheckConstants)
    (d : CheckData) (i : Fin 2 × Fin 8) (js : List (Fin 2 × Fin 8))
    (hs : ∀j∈js,Mem.Sep (out+BitVec.ofNat 64 (1024*i.1.val+128*i.2.val)) 16
      (out+BitVec.ofNat 64 (1024*j.1.val+128*j.2.val)) 16) :
    (checkRun v out aux c d (i::js)).mem.read (out+BitVec.ofNat 64 (1024*i.1.val+128*i.2.val)) 16=
      checkOutput ((v i.1)[i.2.val])
        (d.mem.read (out+BitVec.ofNat 64 (1024*i.1.val+128*i.2.val)) 16)
        (d.mem.read (aux+BitVec.ofNat 64 (1024*i.1.val+128*i.2.val)) 16) c := by
  rw [checkRun,checkRun_read_other _ _ _ _ _ _ _ hs,checkStep_read_self]

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end
end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64

def checkAddr (base : Addr) (i : Fin 2 × Fin 8) : Addr :=
  base+BitVec.ofNat 64 (1024*i.1.val+128*i.2.val)

theorem checkAddr_sep (base : Addr) {i j : Fin 2 × Fin 8} (hne : j≠i) :
    Mem.Sep (checkAddr base i) 16 (checkAddr base j) 16 := by
  have hd : j.1.val≠i.1.val ∨ j.2.val≠i.2.val := by
    by_contra h
    simp only [not_or,Classical.not_not] at h
    exact hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  exact Offset.sep base (by omega_using [hd]) (by omega_using []) (by omega_using [])

/-- Every checked vector has exactly its prescribed output, using its original
inputs; arbitrary earlier and later disjoint stores cannot alter the result. -/
theorem checkRun_read_slot (v : Values) (out aux : Addr) (c : CheckConstants)
    (d : CheckData) (js : List (Fin 2 × Fin 8)) (i : Fin 2 × Fin 8)
    (hi : i∈js) (hn : js.Nodup)
    (hs : ∀j∈js,j≠i → Mem.Sep (checkAddr out i) 16 (checkAddr out j) 16)
    (ha : ∀j∈js,Mem.Sep (checkAddr aux i) 16 (checkAddr out j) 16) :
    (checkRun v out aux c d js).mem.read (checkAddr out i) 16=
      checkOutput ((v i.1)[i.2.val]) (d.mem.read (checkAddr out i) 16)
        (d.mem.read (checkAddr aux i) 16) c := by
  induction js generalizing d with
  | nil => simp at hi
  | cons j js ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases he : j=i
    · subst j
      exact checkRun_head_output v out aux c d i js
        (fun j hj => hs j (List.mem_cons_of_mem _ hj) (by intro he; subst j; exact hn'.1 hj))
    · have hit : i∈js := (List.mem_cons.mp hi).resolve_left (Ne.symm he)
      simp only [checkRun]
      rw [ih _ hit hn'.2 (fun k hk => hs k (List.mem_cons_of_mem _ hk))
        (fun k hk => ha k (List.mem_cons_of_mem _ hk))]
      have ho : (checkStep ((v j.1)[j.2.val]) (checkAddr out j) (checkAddr aux j) c d).mem.read
          (checkAddr out i) 16=d.mem.read (checkAddr out i) 16 :=
        Mem.read_write_sep (hs j (by simp) he) (by decide)
      have haux : (checkStep ((v j.1)[j.2.val]) (checkAddr out j) (checkAddr aux j) c d).mem.read
          (checkAddr aux i) 16=d.mem.read (checkAddr aux i) 16 :=
        Mem.read_write_sep (ha j (by simp)) (by decide)
      simp only [checkAddr] at ho haux ⊢
      rw [ho,haux]

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ### `MlDsa.PairedResponseContract`, which this module and modules that import it used -/

section

/-! ### `MlDsa.ResponseHintContract`, which this module and modules that import it used -/

section

/-!
# ML-DSA: the contract of the response hint and its norm

Not trusted: the contracts that the proofs of internal functions (`Rust.Internal`),
which only verified code calls, are of, and that the proofs of their callers
compose. Only the callers' contracts, in `Spec/`, are trusted.
-/

@[expose] public section

namespace VG.Proof.MlDsa

open VG.Spec VG.Spec.MlDsa

/-- Reconstruct the field coefficient represented by its signed low part and high part. -/
def responseHintBase (m : Mem) (low high : Addr) (g i : Nat) : Zq :=
  ofInt ((coeffAt m low i).toInt+2*(g:Int)*(coeffAt m high i).toNat)

/-- Inputs are an exact decomposition, including the special high-zero boundary. -/
def ResponseDecomposed (m : Mem) (low high : Addr) (g : Nat) : Prop :=
  ∀i<n,(coeffAt m low i).toInt=lowBits g (responseHintBase m low high g i) ∧
    (coeffAt m high i).toNat=(highBits g (responseHintBase m low high g i)).toNat

end VG.Proof.MlDsa

end

end

/-!
# ML-DSA: the contract of the paired response checks

Not trusted: the contracts that the proofs of internal functions (`Rust.Internal`),
which only verified code calls, are of, and that the proofs of their callers
compose. Only the callers' contracts, in `Spec/`, are trusted.
-/

@[expose] public section

namespace VG.Proof.MlDsa

open VG.Spec VG.Spec.MlDsa

/-- Polynomial j in a contiguous pair. -/
def pairPolyPtr (p : Addr) (j : Nat) : Addr := p+BitVec.ofNat 64 (1024*j)

/-- Compose the existing NTT product and inverse-transform specifications. -/
def pairedProduct (m : Mem) (challenge secret : Addr) (j : Nat) : Poly :=
  nttInv (multiplyNTT (polyAt m challenge) (polyAt m (pairPolyPtr secret j)))

def pairedProductsReduced (m : Mem) (challenge secret : Addr) : Prop :=
  PositiveReduced m challenge ∧ ∀j<2,PositiveReduced m (pairPolyPtr secret j)

def pairedHintSig : Sig where
  params := [("challenge",.array false .u32 256),("secret",.array false .u32 512),
    ("low",.array true .u32 512),("high",.array false .u32 512),
    ("work",.array true .u64 272),("gamma2",.int .u32 true),("bound",.int .u32 false)]
  ret := some .u64

def pairedHintPoly (m : Mem) (c secret low high : Addr) (g j : Nat) : Vector Bool n :=
  Vector.ofFn fun i =>
    let ct := (pairedProduct m c secret j)[i.val]!
    makeHint g (-ct) (responseHintBase m (pairPolyPtr low j) (pairPolyPtr high j) g i.val+ct)

/-- Return the total hint count in low32 and strict norm success in high32.
All 512 hints are exact on both acceptance and rejection. -/
def pairedHintContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  pairedHintSig.contract A
    (pre := fun c secret low high _work gamma2 bound m =>
      pairedProductsReduced m c secret ∧ gamma2.toNat∈gamma2s ∧ bound=gamma2 ∧
      ∀j<2,ResponseDecomposed m (pairPolyPtr low j) (pairPolyPtr high j) gamma2.toNat)
    (post := fun c secret low high _work gamma2 _bound m m' r =>
      let hints := (List.range 2).map fun j => pairedHintPoly m c secret low high gamma2.toNat j
      HintIs m' low 2 hints ∧
      r=BitVec.ofNat 64 (hintOnes hints+
        if normRq ((List.range 2).map fun j => pairedProduct m c secret j)<gamma2.toNat then 4294967296 else 0))
    (writeArgs := true) (stack := stack)

end VG.Proof.MlDsa

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedCheckFlags`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlDsa.AArch64.Optimized.Response

def checkMask (raw : BitVec 128) (c : CheckConstants) (e : Nat) : BitVec 32 :=
  normMask (reduceWord (vword raw e))
    (vword c.lower e) (vword c.width e)

theorem checkStep_flag (raw : BitVec 128) (out aux : Addr)
    (c : CheckConstants) (d : CheckData) {e : Nat} (he : e<4) :
    vword (checkStep raw out aux c d).flags e=
      vword d.flags e ||| checkMask raw c e := by
  simp only [checkStep,checkMask,laneVector_word _ he]

theorem checkStep_flag_zero (raw : BitVec 128) (out aux : Addr)
    (c : CheckConstants) (d : CheckData) {e : Nat} (he : e<4) :
    vword (checkStep raw out aux c d).flags e=0 ↔
      vword d.flags e=0 ∧ checkMask raw c e=0 := by
  rw [checkStep_flag _ _ _ _ _ he]
  exact BitVec.or_eq_zero_iff

/-- Acceptance of a distinct-vector check sequence is exactly acceptance
of every original coefficient check and the incoming accumulator. -/
theorem checkRun_flag_zero_iff (v : Values) (out aux : Addr)
    (c : CheckConstants) (d : CheckData) (js : List (Fin 2 × Fin 8))
    {e : Nat} (he : e<4) :
    vword (checkRun v out aux c d js).flags e=0 ↔
      vword d.flags e=0 ∧ ∀i∈js,
        checkMask ((v i.1)[i.2.val]) c e=0 := by
  induction js generalizing d with
  | nil => simp only [checkRun,List.not_mem_nil,false_implies,implies_true,and_true]
  | cons i js ih =>
    rw [checkRun,ih,checkStep_flag_zero _ _ _ _ _ he]
    simp only [List.mem_cons,forall_eq_or_imp,and_assoc]

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedRawField`, which this module and modules that import it used -/

section

/-! ## From `PairedProductBankField.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

/-- Each paired input bank is exactly the previously verified product bank. -/
theorem valuesAt_productValues (m : Mem) (a b : Addr) (u : Nat) (poly : Fin 2) :
    valuesAt m (a+BitVec.ofNat 64 (128*u)) (b+BitVec.ofNat 64 (128*u)) poly =
      Inverse.productValues m a (b+BitVec.ofNat 64 (1024*poly.val)) u := by
  apply Vector.ext
  intro j hj
  apply vec_ext
  intro e he
  exact (valuesAt_coeff m a b u poly ⟨j,hj⟩ he).trans
    (Inverse.productValues_word m a (b+BitVec.ofNat 64 (1024*poly.val)) u ⟨j,hj⟩ he).symm

/-- The paired five-layer transform preserves the exact field meaning and
its signed 32q bound for either polynomial. -/
theorem fiveValues_field {m : Mem} {a b : Addr} {u : Nat} {poly : Fin 2} {f g : Poly}
    (hu : u<8) (hf : PosPolyIs m a f)
    (hg : PosPolyIs m (b+BitVec.ofNat 64 (1024*poly.val)) g) :
    BankBound (Inverse.fiveValues u
      (valuesAt m (a+BitVec.ofNat 64 (128*u)) (b+BitVec.ofNat 64 (128*u)) poly)) 268173344 ∧
    InnerBankField u (Inverse.fiveValues u
      (valuesAt m (a+BitVec.ofNat 64 (128*u)) (b+BitVec.ofNat 64 (128*u)) poly))
      (InverseTraversal.run (InverseTraversal.localSlice u) (Representation.product true f g)) := by
  rw [valuesAt_productValues]
  exact Inverse.fiveValues_field _ _ hu (Inverse.productValues_bound hf hg hu)
    (Inverse.productValues_field hf hg hu)

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedFinalBankField.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

/-- The strided final-pass bank contains the complete first-five-layer field
result, with the signed range needed by the remaining inverse layers. -/
theorem firstPass_finalBank_field {m : Mem} {p a b : Addr} {u : Nat} (hu : u<8)
    (ha : (⟨a,1024⟩ : Region).Disjoint ⟨p,2048⟩)
    (hb : (⟨b,2048⟩ : Region).Disjoint ⟨p,2048⟩) (poly : Fin 2) {f g : Poly}
    (hf : PosPolyIs m a f) (hg : PosPolyIs m (b+BitVec.ofNat 64 (1024*poly.val)) g) :
    BankBound (readPair (firstPassMem m p a b 8) (p+BitVec.ofNat 64 (16*u)) 128 poly) 268173344 ∧
    ∀j : Fin 8, ∀e<4,
      ofInt (vword ((readPair (firstPassMem m p a b 8) (p+BitVec.ofNat 64 (16*u)) 128 poly)[j.val]) e).toInt =
      (InverseTraversal.run InverseTraversal.localSchedule (Representation.product true f g))[32*j.val+4*u+e]! := by
  rw [firstPass_finalBank hu ha hb poly]
  constructor
  · intro j e he
    simp only [Vector.getElem_ofFn]
    exact (fiveValues_field j.isLt hf hg).1 ⟨u,hu⟩ e he
  · intro j e he
    simp only [Vector.getElem_ofFn]
    have hv := (fiveValues_field j.isLt hf hg).2 ⟨u,hu⟩ e he
    have hi : 32*j.val+4*u+e<n := by change 32*j.val+4*u+e<256; omega_using [hu, he]
    rw [Inverse.local_coordinate _ hi]
    have hd : (32*j.val+4*u+e)/32=j.val := by omega_using [hu, he]
    rw [hd]
    exact hv

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedRawField.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

/-- The complete paired transform yields the ordinary inverse pointwise
product in the strict signed interval expected by the fused checks. -/
theorem rawFinal_field {m : Mem} {p a b : Addr} {u : Nat} (hu : u<8)
    (ha : (⟨a,1024⟩ : Region).Disjoint ⟨p,2048⟩)
    (hb : (⟨b,2048⟩ : Region).Disjoint ⟨p,2048⟩) (poly : Fin 2) {f g : Poly}
    (hf : PosPolyIs m a f) (hg : PosPolyIs m (b+BitVec.ofNat 64 (1024*poly.val)) g)
    (i : Fin 8) {e : Nat} (he : e<4) :
    let v := Inverse.rawFinalValues (readPair (firstPassMem m p a b 8) (p+BitVec.ofNat 64 (16*u)) 128 poly);
    -8380417<(vword v[i.val] e).toInt ∧ (vword v[i.val] e).toInt<2*8380417 ∧
      ofInt (vword v[i.val] e).toInt=(nttInv (multiplyNTT f g))[4*u+32*i.val+e]! := by
  dsimp only
  have hbank := firstPass_finalBank_field hu ha hb poly hf hg
  have hv := Inverse.rawFinalValues_field _
    (InverseTraversal.run InverseTraversal.localSchedule (Representation.product true f g)) hu hbank.1
    (fun j e he => by simpa only [Traversal.loc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hbank.2 j e he) i he
  refine ⟨hv.1,hv.2.1,hv.2.2.trans ?_⟩
  have hk : 4*u+32*i.val+e<n := by change 4*u+32*i.val+e<256; omega_using [hu, he]
  have hu' : (4*u+32*i.val+e)%32/4=u := by omega_using [hu, he]
  have hcoord := InverseTraversal.strided_coordinate
    (InverseTraversal.run InverseTraversal.localSchedule (Representation.product true f g)) hk
  rw [hu'] at hcoord
  rw [←hcoord,←map_mul_get _ _ hk,InverseTraversal.traversal_montgomery]
  change (Representation.inverse true (Representation.product true f g))[_]! = _
  rw [Representation.inverse_product]

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedMaskInvariant`, which this module and modules that import it used -/

section

/-! ## From `PairedFinishSemantic.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlDsa.AArch64.Optimized.Response

def FlagMasks (v : BitVec 128) : Prop := ∀e<4,vword v e=0 ∨ vword v e= -1

theorem flag_lanes_zero (v : BitVec 128) :
    (∀e<4,vword v e=0) ↔ vword v 0=0 ∧ vword v 1=0 ∧ vword v 2=0 ∧ vword v 3=0 := by
  constructor
  · intro h
    exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩
  · rintro ⟨h0,h1,h2,h3⟩ e he
    rcases (show e=0 ∨ e=1 ∨ e=2 ∨ e=3 by omega_using [he]) with rfl | rfl | rfl | rfl <;>
      with_reducible assumption

/-- Exact success-bit reduction for the four SIMD rejection-mask lanes. -/
theorem finishValue_accept (v : BitVec 128) (hv : FlagMasks v) :
    finishValue v= @ite _ (∀e<4,vword v e=0) (Classical.propDecidable _) 1 0 := by
  rw [flag_lanes_zero,finishValue]
  rcases hv 0 (by decide) with h0 | h0 <;>
    rcases hv 1 (by decide) with h1 | h1 <;>
    rcases hv 2 (by decide) with h2 | h2 <;>
    rcases hv 3 (by decide) with h3 | h3 <;>
    rw [h0,h1,h2,h3] <;> simp

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

/-! ## From `PairedMaskInvariant.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlDsa.AArch64.Optimized.Response

theorem mask_or_closed {a b : BitVec 32} (ha : a=0 ∨ a= -1) (hb : b=0 ∨ b= -1) :
    a|||b=0 ∨ a|||b= -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem normMask_closed (x lo width : BitVec 32) : normMask x lo width=0 ∨ normMask x lo width= -1 := by
  unfold normMask
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem checkStep_masks (raw : BitVec 128) (out aux : Addr) (c : CheckConstants)
    (d : CheckData) (hd : FlagMasks d.flags) : FlagMasks (checkStep raw out aux c d).flags := by
  intro e he
  rw [checkStep_flag _ _ _ _ _ he]
  exact mask_or_closed (hd e he) (normMask_closed _ _ _)

theorem checkRun_masks (v : Values) (out aux : Addr) (c : CheckConstants)
    (d : CheckData) (js : List (Fin 2 × Fin 8)) (hd : FlagMasks d.flags) :
    FlagMasks (checkRun v out aux c d js).flags := by
  induction js generalizing d with
  | nil => exact hd
  | cons i js ih => exact ih _ (checkStep_masks _ _ _ _ _ hd)

theorem finalPass_masks (work out aux : Addr) (c : CheckConstants)
    (d : CheckData) (n : Nat) (hd : FlagMasks d.flags) :
    FlagMasks (finalPassData work out aux c d n).flags := by
  induction n with
  | zero => exact hd
  | succ n ih => exact checkRun_masks _ _ _ _ _ _ ih

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedSatMemory`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.Paired

def pairedSatMem : Mem := constMem 65536 expandedWords

theorem pairedSat_held : ∀i<512,pairedSatMem.readW (65536+BitVec.ofNat 64 (8*i)) 64=expandedWords.getD i 0 := by
  intro i hi
  exact constMem_held 65536 expandedWords (by rw [PairedTable.expandedWords_length]; decide)
    i (by rw [PairedTable.expandedWords_length]; exact hi)

theorem pairedSat_coeff_zero {p : Nat} (hp : p≤32768) {i : Nat} (hi : i<n) :
    coeffAt pairedSatMem (BitVec.ofNat 64 p) i=0 := by
  simp only [pairedSatMem,coeffAt,Mem.readW,BitVec.setWidth_eq]
  rw [Mem.read_eq_of_bytes (v := (0#32)) ?_]
  · rfl
  · intro j hj
    have ha : ¬ ((BitVec.ofNat 64 p+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j)-65536).toNat<8*expandedWords.length := by
      rw [PairedTable.expandedWords_length]
      have hi' : i<256 := hi
      simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat,
        show (65536:BitVec 64).toNat=65536 by decide]
      omega_using [hp, hj, hi']
    simp only [constMem,ha,ite_false]
    simp

theorem pairedSat_positive {p : Nat} (hp : p≤32768) : PositiveReduced pairedSatMem (BitVec.ofNat 64 p) := by
  intro i hi
  rw [pairedSat_coeff_zero hp hi]
  decide

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedSpecFrame`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64 VG.Spec.MlDsa

theorem positiveReduced_frame {rs : List Region} {m m' : Mem} {p : Addr}
    (hf : Frame rs m m') (hd : ∀r∈rs,(⟨p,1024⟩:Region).Disjoint r)
    (hp : PositiveReduced m p) : PositiveReduced m' p := by
  intro i hi
  rw [VG.Proof.MlDsa.Verify.coeffAt_congr (VG.Proof.MlKem.bytes_frame hf hd (by decide)) hi]
  exact hp i hi

theorem pairedProduct_frame {rs : List Region} {m m' : Mem} {challenge secret : Addr}
    (hf : Frame rs m m')
    (hc : ∀r∈rs,(⟨challenge,1024⟩:Region).Disjoint r)
    (hs : ∀r∈rs,(⟨secret,2048⟩:Region).Disjoint r) {j : Nat} (hj : j<2) :
    pairedProduct m' challenge secret j=pairedProduct m challenge secret j := by
  have hp : ∀r∈rs,(⟨pairPolyPtr secret j,1024⟩:Region).Disjoint r := by
    intro r hr
    exact (hs r hr).sub_left (Offset.sub_base secret (by omega_using [hj]))
  rw [pairedProduct,VG.Proof.MlDsa.Verify.polyAt_frame hf hc,
    VG.Proof.MlDsa.Verify.polyAt_frame hf hp]
  rfl

theorem pairedProductsReduced_frame {rs : List Region} {m m' : Mem} {challenge secret : Addr}
    (hf : Frame rs m m')
    (hc : ∀r∈rs,(⟨challenge,1024⟩:Region).Disjoint r)
    (hs : ∀r∈rs,(⟨secret,2048⟩:Region).Disjoint r)
    (hp : pairedProductsReduced m challenge secret) : pairedProductsReduced m' challenge secret := by
  refine ⟨positiveReduced_frame hf hc hp.1,?_⟩
  intro j hj
  apply positiveReduced_frame hf _ (hp.2 j hj)
  intro r hr
  exact (hs r hr).sub_left (Offset.sub_base secret (by omega_using [hj]))

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedSpecPre`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.Paired

theorem pairedConsts_eq : pairedConsts=[("VG_MLDSA_INV_PAIR",expandedWords)] := rfl

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedAbi`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.PairedEntry`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.PairedKernel`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Paired
open VG.Proof.MlKem.AArch64 (Keep)

def kernelRegs : List Reg := [.x0,.x1,.x2,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16]

theorem checkKernel_ok {s₀ s : State}
    {gr : List Reg} {vr : List VReg}
    (hf : CallFrame gr vr s₀ s) (hs : Saved s.mem (s.gpr .x0) s₀.v)
    (ha : KernelAccess s) (ht : PairedTable.Words s.mem (s.gpr .x1))
    (hdw : (⟨s.gpr .x1,4096⟩:Region).Disjoint ⟨s.gpr .x0,2048⟩)
    (hdd : (⟨s.gpr .x1,4096⟩:Region).Disjoint ⟨s.gpr .x15,2048⟩)
    (hsd : (⟨s.gpr .x0+BitVec.ofNat 64 2048,128⟩:Region).Disjoint ⟨s.gpr .x15,2048⟩)
    (haux : ∀off,off+16≤2048 → InRegions (s.rd++s.wr) (s.gpr .x16+BitVec.ofNat 64 off) 16) :
    WP isa kernel s fun t =>
      ∃u,Prepared s u ∧ CheckSetup s u ∧
        Keep (gr++kernelRegs) s₀ t ∧
        let d := finalPassData (s.gpr .x0) (s.gpr .x15) (s.gpr .x16) (constantsAt u) (dataAt u) 8
        t.mem=d.mem ∧ t.gpr .x0=Response.hintFinishValue d.count d.flags := by
  apply checkKernel_wp
  refine WP.seq (WP.mono (firstKernel_access_ok ha ht hdw) fun b ⟨hb,hq,h0,h1,_,_,hm⟩ => ?_)
  have hq' : ∀e<4,vword (b.v .v31) e=8380417#32 := by
    intro e he
    rw [hq.qv]
    exact HighPack.repeatedWord_lane 8380417 he
  refine WP.seq (WP.mono (checkMiddle_ok b hq') fun u ⟨hu,hum,hu0,hu2,hu12,hc⟩ => ?_)
  have huf := ((hf.trans (CallFrame.ofKeepWide hb)).trans hu)
  have hu2' : u.gpr .x2=s.gpr .x0 := by rw [hu2,h0]; bv_omega_arith
  have hu1 : u.gpr .x1=s.gpr .x1+BitVec.ofNat 64 3840 := by
    rw [hu.gpr .x1 (by decide),h1]
    rfl
  have hu15 : u.gpr .x15=s.gpr .x15 :=
    (hu.gpr .x15 (by decide)).trans (hb.get .x15 (by decide))
  have hu16 : u.gpr .x16=s.gpr .x16 :=
    (hu.gpr .x16 (by decide)).trans (hb.get .x16 (by decide))
  have huframe : Frame [⟨s.gpr .x0,2048⟩] s.mem u.mem := by
    rw [hum,hm]; exact firstPass_frame (by decide)
  have htu : PairedTable.Words u.mem (s.gpr .x1) :=
    tableWords_frame ht huframe (by simpa only [List.mem_singleton,forall_eq] using hdw)
  have hsu : Saved u.mem (s.gpr .x0) s₀.v := hs.workFrame huframe
  have hac : CheckSetup s u := by
    refine ⟨hc.ready,hc.flags,hc.count,?_,?_,?_⟩
    · simpa only [hb.get .x17 (by decide)] using hc.gamma
    · simpa only [hb.get .x8 (by decide)] using hc.lower
    · simpa only [hb.get .x8 (by decide)] using hc.width
  refine WP.mono (finalKernel_ok huf hsu hu2' ?_ ?_ htu ?_ hu1 hu12 hc.ready ?_ ?_ ?_)
    fun t ⟨hkeep,htm,htv⟩ => ?_
  · simpa only [hu15] using hsd
  · intro p hp
    simp only [hu.rd,hu.wr,hb.rd,hb.wr,BitVec.add_assoc,←BitVec.ofNat_add]
    apply ha.workRead
    obtain ⟨i,rfl⟩ := (extraSlots_mem _ _).mp hp
    omega_using []
  · simpa only [hu15] using hdd
  · simpa only [hu.rd,hu.wr,hb.rd,hb.wr] using ha.table
  · intro i hi p j
    simp only [hu.rd,hu.wr,hb.rd,hb.wr,hu2',BitVec.add_assoc,←BitVec.ofNat_add]
    exact ha.workRead _ (by omega_using [hi])
  · intro i hi p j
    simp only [hu.rd,hu.wr,hb.rd,hb.wr,hu15,hu16,BitVec.add_assoc,←BitVec.ofNat_add]
    exact ⟨ha.dataRead _ (by omega_using [hi]),haux _ (by omega_using [hi]),ha.dataWrite _ (by omega_using [hi])⟩
  · refine ⟨u,⟨hum.trans hm,hu2',hu15,hu16⟩,hac,?_,?_,?_⟩
    · refine hkeep.mono ?_
      intro r hr
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,middleRegs,finalGprs,
        kernelRegs] at hr ⊢
      grind
    · simpa only [hu15,hu16] using htm
    · simpa only [hu15,hu16] using htv

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Paired
open VG.Proof.MlKem.AArch64 (Keep)

def entryRegs : List Reg := [.x0,.x1,.x2,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]

/-- Whole entry, including argument remapping, saved vectors, all inverse
and response iterations, combined result, and ABI restoration. -/
theorem pairCode_ok {s : State}
    (ha : EntryAccess s) (ht : PairedTable.Words s.mem (s.syms "VG_MLDSA_INV_PAIR"))
    (hdw : (⟨s.syms "VG_MLDSA_INV_PAIR",4096⟩:Region).Disjoint ⟨s.gpr .x4,2048⟩)
    (hds : (⟨s.syms "VG_MLDSA_INV_PAIR",4096⟩:Region).Disjoint ⟨s.gpr .x4+BitVec.ofNat 64 2048,128⟩)
    (hdd : (⟨s.syms "VG_MLDSA_INV_PAIR",4096⟩:Region).Disjoint ⟨s.gpr .x2,2048⟩)
    (hsd : (⟨s.gpr .x4+BitVec.ofNat 64 2048,128⟩:Region).Disjoint ⟨s.gpr .x2,2048⟩)
    (haux : ∀off,off+16≤2048 → InRegions (s.rd++s.wr) (s.gpr .x3+BitVec.ofNat 64 off) 16) :
    WP isa code s fun t =>
      ∃a u,Arguments s a ∧ Frame [⟨s.gpr .x4+BitVec.ofNat 64 2048,128⟩] s.mem a.mem ∧
        Prepared a u ∧ CheckSetup a u ∧ Keep entryRegs s t ∧
        let d := finalPassData (s.gpr .x4) (s.gpr .x2) (s.gpr .x3) (constantsAt u) (dataAt u) 8
        t.mem=d.mem ∧ t.gpr .x0=Response.hintFinishValue d.count d.flags := by
  refine WP.seq (WP.mono (prolog_ok s ha.save) fun a ⟨hk,args,hta,_,hs,hframe⟩ => ?_)
  have ht' : PairedTable.Words a.mem (a.gpr .x1) := by
    rw [hta]
    exact tableWords_frame ht hframe (by simpa only [List.mem_singleton,forall_eq] using hds)
  have hs' : Saved a.mem (a.gpr .x0) s.v := by rw [args.work]; exact hs
  refine WP.mono (checkKernel_ok (CallFrame.ofKeepWide hk) hs' (ha.kernel hk args hta)
    ht' ?_ ?_ ?_ ?_) fun t ⟨u,hu,hc,hkt,hm,hv⟩ => ?_
  · simpa only [hta,args.work] using hdw
  · simpa only [hta,args.data] using hdd
  · simpa only [args.work,args.data] using hsd
  · simpa only [hk.rd,hk.wr,args.aux] using haux
  · refine ⟨a,u,args,hframe,hu,hc,hkt.mono (by decide),?_,?_⟩
    · simpa only [args.work,args.data,args.aux] using hm
    · simpa only [args.work,args.data,args.aux] using hv

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)

theorem entryKeep_abi {s t : State} (h : Keep entryRegs s t) : abiPreserved s t := by
  refine ⟨?_,h.sp,h.vcs⟩
  intro r hr
  apply h.gpr r
  simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

/-! ### `MlDsa.AArch64.Optimized.PairedLowKernel`, which only this module used -/

section

/-! ## `PairedLowKernel` -/

@[expose] public section

/-! ## `PairedLowAccess` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Impl.MlDsa.AArch64.Optimized.Paired

private theorem accessRegion {p : Addr} {len : Nat} {rs : List Region}
    (h : (⟨p,len⟩:Region)∈rs) {off : Nat} (ho : off+16≤len) (hl : len<2^64) :
    InRegions rs (p+BitVec.ofNat 64 off) 16 :=
  ⟨_,h,Offset.contains_base p ho (by omega_arith)⟩

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end

end

end

/-! ## `PairedLowAllFields` -/

@[expose] public section

/-! ## `PairedLowEntryState` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Paired
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlKem.AArch64 (Keep)

theorem bound_sub_one (w : BitVec 32) (hw : 1≤w.toNat) :
    w-1=BitVec.ofNat 32 (w.toNat-1) := by
  have h := BitVec.ofNat_sub_ofNat_of_le (w:=32) w.toNat 1 (by decide) hw
  simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.ofNat_eq_ofNat] using h

theorem bound_width (w : BitVec 32) (hw : 1≤w.toNat) :
    w+(w-1)=BitVec.ofNat 32 (2*w.toNat-1) := by
  rw [bound_sub_one w hw]
  have he : w=BitVec.ofNat 32 w.toNat := by simp
  conv => lhs; lhs; rw [he]
  rw [←BitVec.ofNat_add]
  congr 1
  omega_using []

end VG.Proof.MlDsa.AArch64.Optimized.Paired

end
