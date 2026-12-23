module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejFourStep
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Small
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Sha3.AArch64.Sums
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.AArch64.Simd

/-! ### `MlDsa.AArch64.Optimized.ResidentRejWideValue`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.ResidentRejFrame`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64

/-- Register-only matrix-parser fragments carry both GPR and vector frames. -/
structure ProbeFrame (gs : List Reg) (vs : List VReg) (s t : State) : Prop where
  only : Only gs s t
  vectors : ∀r,r∉vs → t.v r=s.v r

namespace ProbeFrame

theorem trans {gs gs' vs vs'} {s t u : State}
    (h : ProbeFrame gs vs s t) (h' : ProbeFrame gs' vs' t u) :
    ProbeFrame (gs++gs') (vs++vs') s u :=
  ⟨h.only.trans h'.only,fun r hr => (h'.vectors r (fun hm => hr (List.mem_append_right _ hm))).trans
    (h.vectors r (fun hm => hr (List.mem_append_left _ hm)))⟩

theorem mono {gs gs' vs vs'} {s t : State} (h : ProbeFrame gs vs s t)
    (hg : ∀r∈gs,r∈gs') (hv : ∀r∈vs,r∈vs') : ProbeFrame gs' vs' s t :=
  ⟨h.only.mono hg,fun r hr => h.vectors r (fun hm => hr (hv r hm))⟩

theorem ofVector {vs : List VReg} {s t : State} (h : VChg vs s t)
    (hv : ∀r∈preservedV,r∉vs) : ProbeFrame [] vs s t :=
  ⟨⟨fun _ _ => by rw [h.gpr],h.mem,h.rd,h.wr,h.sp,
    fun r hr => by rw [h.v r (hv r hr)]⟩,h.v⟩

theorem ofScalar {gs : List Reg} {s t : State} (h : Only gs s t)
    (hv : t.v=s.v) : ProbeFrame gs [] s t := ⟨h,fun _ _ => congrFun hv _⟩

end ProbeFrame
end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

end

/-! ## Sixteen candidates -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

abbrev wideVectors : List VReg := [.v0,.v1,.v2,.v20,.v16,.v17,.v18,.v19]

def quarterValues (s : State) (j : Nat) : BitVec 128 :=
 candidates (s.mem.read (s.gpr .x2+BitVec.ofNat 64 (12*j)) 16) (s.v .v4)

/-- Words under the candidates' mask do not depend on their top bytes. -/
theorem masked_eq {x y mask : BitVec 128} (hm : ∀e<4,vword mask e=0x7fffff)
    (h : ∀e<4,∀b<3,vbyte x (4*e+b)=vbyte y (4*e+b)) : x &&& mask=y &&& mask := by
  apply VG.AArch64.vec_ext
  intro e he
  rw [vword,vword,BitVec.extractLsb'_and,BitVec.extractLsb'_and]
  change vword x e &&& vword mask e=vword y e &&& vword mask e
  rw [hm e he]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and]
  by_cases hb : i<23
  · have hh := congrArg (fun x : BitVec 8 => x.getLsbD (i%8)) (h e he (i/8) (by omega_using [hb]))
    simp only [vbyte,BitVec.getLsbD_extractLsb',show i%8<8 by omega_using [],decide_true,Bool.true_and,
      show 8*(4*e+i/8)+i%8=32*e+i by omega_using []] at hh
    simp only [vword,BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,hh]
  · have hm : (0x7fffff : BitVec 32).getLsbD i=false := by
      rw [show (0x7fffff : BitVec 32)=BitVec.ofNat 32 (2^23-1) from rfl]
      simp only [BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one,hb,decide_false,Bool.and_false]
    simp only [hm,Bool.and_false]

/-- The bytes that the low three of each word of an index vector select. -/
theorem wideIndex_byte {k : Nat} (hk : k=1 ∨ k=2 ∨ k=3) {e b : Nat} (he : e<4) (hb : b<3) :
    (vbyte (wideIndex k) (4*e+b)).toNat=3*e+b+4*k := by
  have h : ∀k∈[1,2,3],∀e<4,∀b<3,(vbyte (wideIndex k) (4*e+b)).toNat=3*e+b+4*k := by decide +kernel
  exact h k (by simpa using hk) e he b hb

/-- A lookup whose low three bytes of each word are those of the candidates from `a`. -/
theorem lookup_candidates {m : Mem} {a : Addr} {x mask : BitVec 128} (hm : ∀e<4,vword mask e=0x7fffff)
    (h : ∀e<4,∀b<3,vbyte x (4*e+b)=m (a+BitVec.ofNat 64 (3*e+b))) :
    x &&& mask=candidates (m.read a 16) mask := by
  refine masked_eq hm fun e he b hb => ?_
  rw [h e he b hb,gather_byte m a (by omega_using [he,hb]),ite_eq_left (by omega_using [hb]),
    show 3*((4*e+b)/4)+(4*e+b)%4=3*e+b by omega_using [hb]]

/-- Byte `i` of a lookup in one register. -/
theorem vbyte_tbl1 {t x : BitVec 128} {i k : Nat} (hi : i<16) (hk : (vbyte x i).toNat=k) (hk' : k<16) :
    vbyte (ofVBytes fun i => if (vbyte x i).toNat<16 then vbyte t (vbyte x i).toNat else 0) i=vbyte t k := by
  rw [vbyte_ofVBytes _ hi,hk,ite_eq_left hk']

/-- Byte `i` of a lookup in two registers. -/
theorem vbyte_tbl2 {v : VReg → BitVec 128} {n : VReg} {x o : BitVec 128} {i k : Nat} (hi : i<16)
    (hk : (vbyte x i).toNat=k) (hk' : k<32) :
    vbyte (ofVBytes fun i => if (vbyte x i).toNat<16*2 then tableByte v n (vbyte x i).toNat
      else if false then vbyte o i else 0) i=if k<16 then vbyte (v n) k else vbyte (v n.succ) (k-16) := by
  rw [vbyte_ofVBytes _ hi,hk,ite_eq_left hk',tableByte]
  by_cases h : k<16
  · rw [ite_eq_left h,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]; rfl
  · rw [ite_eq_right h,show k/16=1 by omega_using [h,hk'],show k%16=k-16 by omega_using [h,hk']]; rfl

/-- What the mask of a candidate that is not below `q` leaves in `x6`. -/
def rejected (a b c d modulus : BitVec 128) : BitVec 64 :=
  let f (x : BitVec 128) := VArr.s4.map2 (fun w x y => if VCmpOp.hs.test x y then BitVec.allOnes w else 0) x modulus
  let r := (f a ||| f b) ||| (f c ||| f d)
  vdword r 0 ||| vdword r 1

/-- Exact sixteen-candidate probe: three loads, four lookups and one
horizontal reduction. No input-dependent memory access occurs. -/
theorem wideTry_ok {s : State} (hc : Constants s)
    (hr : ∀j<3,InRegions (s.rd++s.wr) (s.gpr .x2+BitVec.ofNat 64 (16*j)) 16) :
    WP isa (.block wideTry) s fun t =>
      ProbeFrame [.x6,.x7] wideVectors s t ∧
      (∀j<4,t.v wideRegs[j]! = quarterValues s j) ∧
      t.gpr .x6=rejected (quarterValues s 0) (quarterValues s 1) (quarterValues s 2) (quarterValues s 3)
        (s.v .v5) := by
  have zero (p : Addr) : p+BitVec.ofNat 64 0=p := BitVec.add_zero p
  have byte (j : Nat) {i : Nat} (hi : i<16) : vbyte (s.mem.read (s.gpr .x2+BitVec.ofNat 64 (16*j)) 16) i=
      s.mem (s.gpr .x2+BitVec.ofNat 64 (16*j+i)) := by
    rw [vbyte,Mem.extractLsb'_read _ _ hi,Offset.add_add]
  have value (j : Nat) {x : BitVec 128}
      (h : ∀e<4,∀b<3,vbyte x (4*e+b)=s.mem (s.gpr .x2+BitVec.ofNat 64 (12*j+(3*e+b)))) :
      x &&& s.v .v4=quarterValues s j :=
    lookup_candidates hc.mask fun e he b hb => by rw [h e he b hb,Offset.add_add]
  have h0 := hr 0 (by decide)
  have h1 := hr 1 (by decide)
  refine Small.wp_ldpq (a := s.gpr .x2) (by decide) (zero _) (by simpa only [Nat.mul_zero,zero] using h0) h1
    fun a ha a0 a1 => ?_
  refine wp_ldrq (a := s.gpr .x2+BitVec.ofNat 64 32) (by decide) (by rw [ha.gpr])
    (by rw [ha.rd,ha.wr]; exact hr 2 (by decide)) fun b hb => ?_
  have hab := ha.trans hb.chg
  have b0 : b.v .v0=s.mem.read (s.gpr .x2+BitVec.ofNat 64 (16*0)) 16 := by
    rw [hb.other .v0 (by decide),a0,Nat.mul_zero,zero]
  have b1 : b.v .v1=s.mem.read (s.gpr .x2+BitVec.ofNat 64 (16*1)) 16 := by
    rw [hb.other .v1 (by decide),a1]
  have b2 : b.v .v2=s.mem.read (s.gpr .x2+BitVec.ofNat 64 (16*2)) 16 := by rw [hb.v,ha.mem]
  refine wp_vop (d := .v16) rfl fun c1 k1 => wp_vop (d := .v17) (by simp only [reduceVOpEval]; rfl) fun c2 k2 =>
    wp_vop (d := .v18) (by simp only [reduceVOpEval]; rfl) fun c3 k3 => wp_vop (d := .v19) rfl fun c4 k4 => ?_
  have m16 : c4.v .v16 &&& s.v .v4=quarterValues s 0 := by
    rw [k4.other .v16 (by decide),k3.other .v16 (by decide),k2.other .v16 (by decide),k1.v,
      hab.v .v3 (by decide),hc.index,b0]
    rfl
  have m17 : c4.v .v17 &&& s.v .v4=quarterValues s 1 := by
    refine value 1 fun e he b' hb' => ?_
    rw [k4.other .v17 (by decide),k3.other .v17 (by decide),k2.v,
      k1.other .v21 (by decide),hab.v .v21 (by decide),hc.wide.2.2,
      vbyte_tbl2 (by omega_using [he,hb']) (wideIndex_byte (k := 3) (by decide) he hb') (by omega_using [he,hb']),
      show VReg.v0.succ=.v1 from rfl,k1.other .v0 (by decide),k1.other .v1 (by decide),b0,b1]
    split
    · rename_i h
      rw [byte 0 h]
      exact congrArg (fun n => s.mem (s.gpr .x2+BitVec.ofNat 64 n)) (by omega_using [])
    · rename_i h
      rw [byte 1 (by omega_using [he,hb'])]
      exact congrArg (fun n => s.mem (s.gpr .x2+BitVec.ofNat 64 n)) (by omega_using [h])
  have m18 : c4.v .v18 &&& s.v .v4=quarterValues s 2 := by
    refine value 2 fun e he b' hb' => ?_
    have k12 := k1.chg.trans k2.chg
    rw [k4.other .v18 (by decide),k3.v,
      k12.v .v22 (by decide),hab.v .v22 (by decide),hc.wide.2.1,
      vbyte_tbl2 (by omega_using [he,hb']) (wideIndex_byte (k := 2) (by decide) he hb') (by omega_using [he,hb']),
      show VReg.v1.succ=.v2 from rfl,k12.v .v1 (by decide),k12.v .v2 (by decide),b1,b2]
    split
    · rename_i h
      rw [byte 1 h]
      exact congrArg (fun n => s.mem (s.gpr .x2+BitVec.ofNat 64 n)) (by omega_using [])
    · rename_i h
      rw [byte 2 (by omega_using [he,hb'])]
      exact congrArg (fun n => s.mem (s.gpr .x2+BitVec.ofNat 64 n)) (by omega_using [h])
  have k13 := (k1.chg.trans k2.chg).trans k3.chg
  have m19 : c4.v .v19 &&& s.v .v4=quarterValues s 3 := by
    refine value 3 fun e he b' hb' => ?_
    rw [k4.v,k13.v .v23 (by decide),hab.v .v23 (by decide),hc.wide.1,
      vbyte_tbl1 (by omega_using [he,hb']) (wideIndex_byte (k := 1) (by decide) he hb') (by omega_using [he,hb']),
      k13.v .v2 (by decide),b2,byte 2 (by omega_using [he,hb'])]
    exact congrArg (fun n => s.mem (s.gpr .x2+BitVec.ofNat 64 n)) (by omega_using [])
  have k14 := k13.trans k4.chg
  have h4 : c4.v .v4=s.v .v4 := by rw [k14.v .v4 (by decide),hab.v .v4 (by decide)]
  have h5 : c4.v .v5=s.v .v5 := by rw [k14.v .v5 (by decide),hab.v .v5 (by decide)]
  refine wp_vop (d := .v16) rfl fun d1 l1 => wp_vop (d := .v17) rfl fun d2 l2 =>
    wp_vop (d := .v18) rfl fun d3 l3 => wp_vop (d := .v19) rfl fun d4 l4 => ?_
  have v16 : d4.v .v16=quarterValues s 0 := by
    rw [l4.other .v16 (by decide),l3.other .v16 (by decide),l2.other .v16 (by decide),l1.v,h4]; exact m16
  have v17 : d4.v .v17=quarterValues s 1 := by
    rw [l4.other .v17 (by decide),l3.other .v17 (by decide),l2.v,l1.other .v17 (by decide),
      l1.other .v4 (by decide),h4]
    exact m17
  have v18 : d4.v .v18=quarterValues s 2 := by
    have l12 := l1.chg.trans l2.chg
    rw [l4.other .v18 (by decide),l3.v,l12.v .v18 (by decide),l12.v .v4 (by decide),h4]; exact m18
  have l13 := (l1.chg.trans l2.chg).trans l3.chg
  have v19 : d4.v .v19=quarterValues s 3 := by
    rw [l4.v,l13.v .v19 (by decide),l13.v .v4 (by decide),h4]; exact m19
  have l14 := l13.trans l4.chg
  have v5 : d4.v .v5=s.v .v5 := by rw [l14.v .v5 (by decide),h5]
  refine wp_vop (d := .v0) rfl fun e1 n1 => wp_vop (d := .v1) rfl fun e2 n2 =>
    wp_vop (d := .v2) rfl fun e3 n3 => wp_vop (d := .v20) rfl fun e4 n4 => ?_
  have n12 := n1.chg.trans n2.chg
  have n13 := n12.trans n3.chg
  have w0 := n1.v
  have w1 := n2.v
  have w2 := n3.v
  have w20 := n4.v
  rw [v16,v5] at w0
  rw [n1.other .v17 (by decide),n1.other .v5 (by decide),v17,v5] at w1
  rw [n12.v .v18 (by decide),n12.v .v5 (by decide),v18,v5] at w2
  rw [n13.v .v19 (by decide),n13.v .v5 (by decide),v19,v5] at w20
  refine wp_vop (d := .v0) rfl fun f1 o1 => wp_vop (d := .v2) rfl fun f2 o2 =>
    wp_vop (d := .v0) rfl fun f3 o3 => ?_
  have hv : f3.v .v0=((e1.v .v0 ||| e2.v .v1) ||| (e3.v .v2 ||| e4.v .v20)) := by
    rw [o3.v,o2.other .v0 (by decide),o2.v,o1.v,o1.other .v2 (by decide),o1.other .v20 (by decide),
      n4.other .v0 (by decide),n4.other .v1 (by decide),n4.other .v2 (by decide),
      n3.other .v0 (by decide),n3.other .v1 (by decide),n2.other .v0 (by decide)]
  have no := (n13.trans n4.chg).trans ((o1.chg.trans o2.chg).trans o3.chg)
  have hall := ((hab.trans k14).trans l14).trans no
  let g1 := f3.write .x .x6 (vdword (f3.v .v0) 0)
  let g2 := g1.write .x .x7 (vdword (f3.v .v0) 1)
  let g3 := g2.write .x .x6 (vdword (f3.v .v0) 0 ||| vdword (f3.v .v0) 1)
  have hg : Only [.x6,.x7] f3 g3 := ((only_write f3 .x .x6 _).trans
    ((only_write g1 .x .x7 _).trans (only_write g2 .x .x6 _))).mono (by decide)
  refine WP.cons (s' := g1) rfl (WP.cons (s' := g2) rfl (WP.cons (s' := g3) ?_ (WP.block_nil_iff.mpr ?_)))
  · refine congrArg some (congrArg (State.write g2 .x .x6) ?_)
    simp only [g1,g2,State.read,State.write,ite_true,BitVec.setWidth_eq,reduceCtorEq,ite_false]
  refine ⟨((ProbeFrame.ofVector hall (by decide)).trans (ProbeFrame.ofScalar hg rfl)).mono
    (by decide) (by decide),?_,?_⟩
  · intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega_using [hj]) with rfl | rfl | rfl | rfl
    · exact (no.v .v16 (by decide)).trans v16
    · exact (no.v .v17 (by decide)).trans v17
    · exact (no.v .v18 (by decide)).trans v18
    · exact (no.v .v19 (by decide)).trans v19
  · have h6 : g3.gpr .x6=vdword (f3.v .v0) 0 ||| vdword (f3.v .v0) 1 := by
      simp only [g3,State.write,ite_true,BitVec.setWidth_eq]
    rw [h6,hv,w0,w1,w2,w20]
    rfl

theorem rejected_zero {a b c d modulus : BitVec 128} (hq : ∀e<4,vword modulus e=8380417) :
    rejected a b c d modulus=0 ↔
      ∀e<4,(vword a e).toNat<8380417 ∧ (vword b e).toNat<8380417 ∧ (vword c e).toNat<8380417 ∧
        (vword d e).toNat<8380417 := by
  have dw (x : BitVec 128) (i : Nat) {j : Nat} (hj : j<2) :
      (vdword x i).extractLsb' (32*j) 32=vword x (2*i+j) := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    simp only [vdword,vword,BitVec.getLsbD_extractLsb',hb,decide_true,Bool.true_and,
      show 32*j+b<64 by omega_using [hj,hb]]
    exact congrArg _ (by omega_using [])
  have zero64 (x y : BitVec 64) : x ||| y=0 ↔ x=0 ∧ y=0 := BitVec.or_eq_zero_iff
  have zero32 (x y : BitVec 32) : x ||| y=0 ↔ x=0 ∧ y=0 := BitVec.or_eq_zero_iff
  have halves (r : BitVec 128) : vdword r 0 ||| vdword r 1=0 ↔ ∀e<4,vword r e=0 := by
    rw [zero64]
    constructor
    · rintro ⟨h0,h1⟩ e he
      have hd : ∀i<2,vdword r i=0 := fun i hi => by
        rcases (show i=0 ∨ i=1 by omega_using [hi]) with rfl | rfl
        · exact h0
        · exact h1
      rw [show e=2*(e/2)+e%2 by omega_using [],← dw r _ (by omega_using []),hd _ (by omega_using [he])]
      exact BitVec.extractLsb'_zero
    · intro h
      have hr : r=0 := VG.AArch64.vec_ext fun e he => by rw [h e he]; exact BitVec.extractLsb'_zero.symm
      rw [hr]
      exact ⟨BitVec.extractLsb'_zero,BitVec.extractLsb'_zero⟩
  have or_word (x y : BitVec 128) (e : Nat) : vword (x ||| y) e=vword x e ||| vword y e := BitVec.extractLsb'_or
  have test (x : BitVec 32) : (if VCmpOp.hs.test x 8380417 then BitVec.allOnes 32 else 0)=0 ↔ x.toNat<8380417 := by
    have ht : VCmpOp.hs.test x 8380417=decide (8380417≤x.toNat) := rfl
    rw [ht]
    by_cases h : 8380417≤x.toNat
    · simp only [h,decide_true,ite_true]
      exact ⟨fun h' => absurd h' (by decide),fun h' => absurd h (Nat.not_le.mpr h')⟩
    · simp only [h,decide_false,Bool.false_eq_true,ite_false,true_iff]
      omega_using [h]
  rw [rejected,halves]
  refine forall_congr' fun e => forall_congr' fun he => ?_
  simp only [or_word,zero32,VG.AArch64.vword_map2 _ _ _ he,hq e he,test,and_assoc]

/-- The branch flag is zero exactly when all sixteen candidates
are acceptable; no rejected value can enter the vector-store path. -/
theorem wideMask_all {s : State} (hc : Constants s) :
    rejected (quarterValues s 0) (quarterValues s 1) (quarterValues s 2) (quarterValues s 3) (s.v .v5)=0 ↔
      ∀e<4,∀j<4,candidate s.mem (s.gpr .x2+BitVec.ofNat 64 (12*j+3*e))<8380417 := by
  rw [rejected_zero hc.modulus]
  refine forall_congr' fun e => forall_congr' fun he => ?_
  have hv (j : Nat) : (vword (quarterValues s j) e).toNat=
      candidate s.mem (s.gpr .x2+BitVec.ofNat 64 (12*j+3*e)) := by
    rw [quarterValues,candidates_word _ _ _ he (hc.mask e he),Offset.add_add]
  rw [hv,hv,hv,hv]
  constructor
  · rintro ⟨h0,h1,h2,h3⟩ j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega_using [hj]) with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro h; exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

end

/-! ### `MlDsa.AArch64.Optimized.ResidentRejWideChoice`, which only this module used -/

section

/-! ## From `ResidentRejWideStore.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.Sample
open VG.Spec.MlDsa (Zq q)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

def widePrefix (v : VReg → BitVec 128) (L : List Zq) : Nat → List Zq
 | 0 => L
 | n+1 => widePrefix v L n ++ fourValues (v wideRegs[n]!)

theorem widePrefix_length (v : VReg → BitVec 128) (L : List Zq) (n : Nat) :
    (widePrefix v L n).length=L.length+4*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [widePrefix,List.length_append,fourValues,List.length_cons,List.length_nil,ih]; omega_using []

/-- The four vector writes preserve the accepted prefix and append precisely
sixteen candidates, without changing pointers until all stores are complete. -/
theorem wideStores_ok (n : Nat) (hn : n≤4) {s : State} {p : Addr} {L : List Zq}
    (hst : Stored s.mem p L) (hsize : L.length+4*n≤256)
    (h3 : s.gpr .x3=coeffAddr p L.length)
    (hv : ∀j<n,∀e<4,(vword (s.v wideRegs[j]!) e).toNat<q)
    (hw : ∀j<n,InRegions s.wr (s.gpr .x3+BitVec.ofNat 64 (16*j)) 16) :
    WP isa (.block ((List.range n).map (fun j => .strq wideRegs[j]! .x3 (16*j)))) s fun t =>
      Keep [] s t ∧ t.v=s.v ∧ Frame [polyR p] s.mem t.mem ∧
      Stored t.mem p (widePrefix s.v L n) := by
  induction n with
  | zero => exact WP.block_nil_iff.mpr ⟨Keep.refl _ _,rfl,Frame.refl _ _,hst⟩
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_cons,List.map_nil,WP.block_append_iff]
    refine WP.mono (ih (by omega_using [hn]) (by omega_using [hsize]) (fun j hj => hv j (by omega_using [hj]))
      (fun j hj => hw j (by omega_using [hj]))) fun a ⟨ha,hav,haf,has⟩ => ?_
    have hp : a.gpr .x3+BitVec.ofNat 64 (16*n)=coeffAddr p (widePrefix s.v L n).length := by
      rw [ha.get .x3,h3,widePrefix_length,coeffAddr,coeffAddr,Offset.add_add]
      congr 2 <;> omega_using []
    refine wp_strq (a := coeffAddr p (widePrefix s.v L n).length)
      (by constructor <;> omega_arith) hp (by rw [←hp,ha.wr,ha.get .x3]; exact hw n (by omega_using []))
      fun t ht => wp_nil ?_
    refine ⟨(ha.trans ht.keep).mono (by simp),?_,?_,?_⟩
    · rw [ht.v,hav]
    · rw [ht.mem]
      exact haf.write (List.mem_singleton_self _) _ (Offset.contains_base p
        (by rw [widePrefix_length]; omega_using [hsize]) (by rw [widePrefix_length]; omega_using [hsize]))
    · rw [ht.mem,widePrefix,hav]
      apply stored_append_four has (by rw [widePrefix_length]; omega_using [hsize]) rfl
      intro e he
      have hh := hv n (by omega_using []) e he
      rcases (show e=0 ∨ e=1 ∨ e=2 ∨ e=3 by omega_using [he]) with rfl | rfl | rfl | rfl
      all_goals exact (Nat.mod_eq_of_lt hh).symm

/-- Pointer updates following the four stores agree with sixteen accepted
scalar candidates. -/
theorem wideAccept_ok {s : State} {p : Addr} {L : List Zq}
    (hst : Stored s.mem p L) (hsize : L.length+16≤256)
    (h3 : s.gpr .x3=coeffAddr p L.length)
    (h4 : (s.gpr .x4).toNat=256-L.length)
    (hv : ∀j<4,∀e<4,(vword (s.v wideRegs[j]!) e).toNat<q)
    (hw : ∀j<4,InRegions s.wr (s.gpr .x3+BitVec.ofNat 64 (16*j)) 16) :
    WP isa (.block wideAccept) s fun t =>
      Keep [.x3,.x4] s t ∧ t.v=s.v ∧ Frame [polyR p] s.mem t.mem ∧
      t.gpr .x3=coeffAddr p (widePrefix s.v L 4).length ∧
      (t.gpr .x4).toNat=256-(widePrefix s.v L 4).length ∧
      Stored t.mem p (widePrefix s.v L 4) := by
  rw [wideAccept,WP.block_append_iff]
  refine WP.mono (wideStores_ok 4 (by decide) hst hsize h3 hv hw)
    fun a ⟨ha,hav,haf,has⟩ => ?_
  refine WP.mono (WP.keepV (Q := fun t =>
    Keep [.x3,.x4] s t ∧ Frame [polyR p] s.mem t.mem ∧
    t.gpr .x3=coeffAddr p (widePrefix s.v L 4).length ∧
    (t.gpr .x4).toNat=256-(widePrefix s.v L 4).length ∧
    Stored t.mem p (widePrefix s.v L 4))
    (by decide) (wp_addImm (by decide) fun b hb eb =>
    wp_subImm (by decide) fun t ht et => wp_nil ?_)) ?_
  · refine ⟨((ha.trans hb.keep).trans ht.keep).mono (by simp),?_,?_,?_,?_⟩
    · rw [ht.mem,hb.mem]; exact haf
    · rw [ht.get .x3,eb,ha.get .x3,h3,widePrefix_length,coeffAddr,coeffAddr,Offset.add_add]
      congr 1
    · rw [et,hb.get .x4,ha.get .x4,BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      rw [h4,widePrefix_length]
      omega_using [hsize]
    · rw [ht.mem,hb.mem]; exact has
  · intro t ⟨⟨hk,hf,hp,hc,hs⟩,hv'⟩
    exact ⟨hk,hv'.trans hav,hf,hp,hc,hs⟩

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ## From `ResidentRejWideChoice.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.Sample
open VG.Spec.MlDsa (Zq q)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

def wideLanes : List (VReg×Nat) :=
 (List.range 16).map fun j => (wideRegs[j/4]!,j%4)

theorem wideLanes_mem {r : VReg} {e : Nat} (h : (r,e)∈wideLanes) :
    ∃j<4,r=wideRegs[j]! ∧ e<4 := by
  obtain ⟨k,hk,he⟩ := List.mem_map.mp h
  have hk16 := List.mem_range.mp hk
  cases he
  exact ⟨k/4,by omega_using [hk16],rfl,by omega_using []⟩

theorem wideLanes_all {v : VReg → BitVec 128} {L : List Zq}
    (h : ∀j<4,∀e<4,(vword (v wideRegs[j]!) e).toNat<q) :
    laneFold v wideLanes L=widePrefix v L 4 := by
  rw [laneFold_all _ _ (by
    intro r e hr
    obtain ⟨j,hj,rfl,he⟩ := wideLanes_mem hr
    exact h j hj e he)]
  have hh : wideLanes.map (fun (r,e) => Fin.ofNat q (vword (v r) e).toNat)=
      fourValues (v .v16)++fourValues (v .v17)++fourValues (v .v18)++fourValues (v .v19) := rfl
  rw [hh]
  simp only [widePrefix,List.append_assoc]
  rfl

/-- All sixteen fast stores and the rejection fallback preserve the same
ordered accepted sequence. -/
theorem wideChoice_ok {s : State} {p : Addr} {L : List Zq}
    (hz : ∀j<4,∀e<4,(vword (s.v wideRegs[j]!) e).toNat<2^23)
    (hf : s.gpr .x6=0 ↔ ∀j<4,∀e<4,(vword (s.v wideRegs[j]!) e).toNat<q)
    (h9 : (s.gpr .x9).toNat=q) (h3 : s.gpr .x3=coeffAddr p L.length)
    (h4 : (s.gpr .x4).toNat=256-L.length) (hL : L.length+16≤256)
    (hst : Stored s.mem p L)
    (hw : ∀i<256,InRegions s.wr (coeffAddr p i) 4)
    (hw16 : ∀j<4,InRegions s.wr (s.gpr .x3+BitVec.ofNat 64 (16*j)) 16) :
    WP isa (.ite (.zero .x .x6) (.block wideAccept) (.block wideReject)) s fun t =>
      Keep fallbackRegs s t ∧ t.v=s.v ∧ Frame [polyR p] s.mem t.mem ∧
      t.gpr .x3=coeffAddr p (laneFold s.v wideLanes L).length ∧
      (t.gpr .x4).toNat=256-(laneFold s.v wideLanes L).length ∧
      Stored t.mem p (laneFold s.v wideLanes L) := by
  by_cases he : s.gpr .x6=0
  · have ha := hf.mp he
    refine WP.ite true (by rw [eval_zero,he]; rfl) (fun _ => ?_) (fun h => Bool.noConfusion h)
    rw [wideLanes_all ha]
    refine WP.mono (wideAccept_ok hst hL h3 h4 ha hw16) fun t ⟨hk,hv,hf,hp,hc,hs⟩ =>
      ⟨hk.mono (by decide),hv,hf,hp,hc,hs⟩
  · refine WP.ite false (by rw [eval_zero,show (s.gpr .x6 == 0)=false from beq_eq_false_iff_ne.mpr he])
      (fun h => Bool.noConfusion h) (fun _ => ?_)
    have hcode : wideReject=lanesCode wideLanes := rfl
    rw [hcode]
    exact lanes_ok wideLanes (by
      intro r e hr
      obtain ⟨j,hj,rfl,he'⟩ := wideLanes_mem hr
      exact ⟨he',hz j hj e he'⟩) h9 h3 h4 hL hst hw

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

end

end


@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.Sample
open VG.Proof.MlDsa.AArch64.Sample.RejNtt (acc)
open VG.Spec.MlDsa (Zq q)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

def candidateFold (m : Mem) (p : Addr) (n : Nat) (L : List Zq) : List Zq :=
 ((List.range n).map (fun j => candidate m (p+BitVec.ofNat 64 (3*j)))).foldl acc L

theorem laneFold_map (v : VReg → BitVec 128) (rs : List (VReg×Nat)) (L : List Zq) :
    laneFold v rs L=(rs.map fun (r,e) => (vword (v r) e).toNat).foldl acc L := by
  induction rs generalizing L with
  | nil => rfl
  | cons re rs ih => exact ih _

/-- The wide probe consumes sixteen consecutive candidates with precisely
the scalar acceptance order, including every rejected candidate. -/
theorem wideStep_ok {s : State} {p : Addr} {L : List Zq}
    (hc : Constants s)
    (hr : ∀j<3,InRegions (s.rd++s.wr) (s.gpr .x2+BitVec.ofNat 64 (16*j)) 16)
    (h3 : s.gpr .x3=coeffAddr p L.length)
    (h4 : (s.gpr .x4).toNat=256-L.length) (hL : L.length+16≤256)
    (hst : Stored s.mem p L)
    (hw : ∀i<256,InRegions s.wr (coeffAddr p i) 4)
    (hw16 : ∀j<4,InRegions s.wr (s.gpr .x3+BitVec.ofNat 64 (16*j)) 16) :
    WP isa (.seq (.block wideTry)
      (.ite (.zero .x .x6) (.block wideAccept) (.block wideReject))) s fun t =>
      Keep (([.x6,.x7] : List Reg)++fallbackRegs) s t ∧
      Frame [polyR p] s.mem t.mem ∧ Constants t ∧
      t.gpr .x3=coeffAddr p (candidateFold s.mem (s.gpr .x2) 16 L).length ∧
      (t.gpr .x4).toNat=256-(candidateFold s.mem (s.gpr .x2) 16 L).length ∧
      Stored t.mem p (candidateFold s.mem (s.gpr .x2) 16 L) := by
  refine WP.seq (WP.mono (wideTry_ok hc hr) fun a ⟨ha,hv,hflag⟩ => ?_)
  have hval (j : Nat) (hj : j<4) (e : Nat) (he : e<4) :
      (vword (a.v wideRegs[j]!) e).toNat=
        candidate s.mem (s.gpr .x2+BitVec.ofNat 64 (12*j+3*e)) := by
    rw [hv j hj]
    unfold quarterValues
    rw [candidates_word _ _ _ he (hc.mask e he),Offset.add_add]
  have hbound (j : Nat) (hj : j<4) (e : Nat) (he : e<4) :
      (vword (a.v wideRegs[j]!) e).toNat<2^23 := by
    rw [hval j hj e he]; exact candidate_bound _ _
  have hbranch : a.gpr .x6=0 ↔ ∀j<4,∀e<4,(vword (a.v wideRegs[j]!) e).toNat<q := by
    rw [hflag,wideMask_all hc]
    constructor
    · intro h j hj e he; rw [hval j hj e he]; exact h e he j hj
    · intro h e he j hj; rw [←hval j hj e he]; exact h j hj e he
  have hresult : laneFold a.v wideLanes L=candidateFold s.mem (s.gpr .x2) 16 L := by
    rw [laneFold_map,wideLanes,List.map_map,candidateFold]
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj16 := List.mem_range.mp hj
    dsimp only [Function.comp_apply]
    rw [hval (j/4) (by omega_using [hj16]) (j%4) (by omega_using [])]
    rw [show 12*(j/4)+3*(j%4)=3*j by omega_using []]
  refine WP.mono (wideChoice_ok (p := p) (L := L) hbound hbranch
    (by rw [ha.only.get .x9]; exact hc.qreg)
    (by rw [ha.only.get .x3]; exact h3) (by rw [ha.only.get .x4]; exact h4) hL
    (by rw [ha.only.mem]; exact hst)
    (fun i hi => by rw [ha.only.wr]; exact hw i hi)
    (fun j hj => by rw [ha.only.wr,ha.only.get .x3]; exact hw16 j hj))
    fun t ⟨ht,hvec,hframe,hp,hcount,hstored⟩ => ?_
  rw [hresult] at hp hcount hstored
  refine ⟨ha.only.keep.trans ht,by rw [←ha.only.mem]; exact hframe,?_,hp,hcount,hstored⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [hvec,ha.vectors .v3 (by decide)]; exact hc.index
  · rw [hvec,ha.vectors .v21 (by decide),ha.vectors .v22 (by decide),ha.vectors .v23 (by decide)]
    exact hc.wide
  · intro e he; rw [hvec,ha.vectors .v4 (by decide)]; exact hc.mask e he
  · intro e he; rw [hvec,ha.vectors .v5 (by decide)]; exact hc.modulus e he
  · rw [ht.get .x12,ha.only.get .x12]; exact hc.ones
  · rw [ht.get .x9,ha.only.get .x9]; exact hc.qreg

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
