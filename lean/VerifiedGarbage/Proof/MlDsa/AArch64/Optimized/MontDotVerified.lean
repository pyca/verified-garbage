module

import all Init.Data.Nat.Bitwise.Basic
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.MontDot
public import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.DotCallTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.DotField
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ProductLoad
public import VerifiedGarbage.Proof.MlDsa.Arith.Mem
public import VerifiedGarbage.Proof.MlDsa.FusedInverseContract
public import VerifiedGarbage.Proof.MlDsa.MontgomeryContract
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Taint
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.HighPackInit
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseSetup
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Representation
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseFrame
import VerifiedGarbage.Proof.MlKem.AArch64.Common
meta import Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.MontDot

/-!
# ML-DSA: the contract of Montgomery-scaled dot products

Not trusted: the contracts that the proofs of internal functions (`Rust.Internal`),
which only verified code calls, are of, and that the proofs of their callers
compose. Only the callers' contracts, in `Spec/`, are trusted.
-/

@[expose] public section

namespace VG.Proof.MlDsa

open VG.Spec VG.Spec.MlDsa

/-- A Montgomery-scaled sum, signed and within `q`, for the caller's inverse transform. -/
def montDotSig (count : Nat) : Sig where
  params := [("out",.array true .u32 256),("a",.array false .u32 (256*count)),
    ("b",.array false .u32 (256*count))]

def montDotContract {M : ISA} (A : Abi M) (count : Nat) (stack : Nat := 0) : Contract M :=
  (montDotSig count).contract A
    (pre := fun _out a b m =>
      RowReduced count m a ∧ (∀j<count,LazyReduced m (b+BitVec.ofNat 64 (1024*j))))
    (post := fun out a b m m' _ => SignedReduced m' out 1 ∧ signedPolyAt m' out=
      ((dotNTT
        (fun j=>signedPolyAt m (a+BitVec.ofNat 64 (1024*j)))
        (fun j=>signedPolyAt m (b+BitVec.ofNat 64 (1024*j))) count).map (· * montgomeryRInv)))
    (writeArgs := true) (stack := stack)

end VG.Proof.MlDsa

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.MontDot
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized (dotLoad)
open VG.Impl.MlDsa.AArch64.Optimized.MontDot (setup body dot)
open VG.Proof.MlKem.AArch64 (Keep wp_vop wp_scalar wp_strq)
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.AArch64.Arith (pR)
open VG.Proof.MlDsa.AArch64.Arith.Neon
open VG.Proof.MlDsa.AArch64.Optimized.Response (StepKeep)

/-! ## The registers and one step -/

theorem move_ok (s : State) :
    WP isa (.block [VG.Impl.MlKem.AArch64.mov .x13 .x1,VG.Impl.MlKem.AArch64.mov .x14 .x2]) s fun t =>
      (t.gpr .x13=s.gpr .x1 ∧ t.gpr .x14=s.gpr .x2 ∧ t.mem=s.mem) ∧ Keep [.x13,.x14] s t := by
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv:=rfl)
  unfold VG.Impl.MlKem.AArch64.mov
  arun

theorem counter_ok (s : State) : WP isa (.block [.movz .x .x12 64 0]) s fun t =>
    ((t.gpr .x12=BitVec.ofNat 64 64 ∧ t.mem=s.mem) ∧ Keep [.x12] s t) ∧ t.v=s.v := by
  apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv := rfl)
  arun

theorem setup_ok (s : State) : WP isa (.block setup) s fun t =>
    Keep [.x9,.x10,.x12,.x13,.x14] s t ∧ t.mem=s.mem ∧ t.gpr .x12=BitVec.ofNat 64 64 ∧
      t.gpr .x13=s.gpr .x1 ∧ t.gpr .x14=s.gpr .x2 ∧ ProductConstants t := by
  unfold setup
  rw [WP.block_append_iff]
  refine WP.mono (move_ok s) fun u ⟨⟨h13,h14,hum⟩,hku⟩ => ?_
  change WP isa (.block (VG.Impl.MlDsa.AArch64.Arith.movW .x10 58728449 ++
    Instr.vop (.dup .s4 .v30 .x10)::
      (VG.Impl.MlDsa.AArch64.Optimized.HighPack.vc .v31 8380417++[.movz .x .x12 64 0]))) u _
  refine wp_scalar (by rfl) (VG.Proof.MlDsa.AArch64.Arith.movW_ok .x10 _ u)
    fun a ⟨⟨ha,hm⟩,hk⟩ hv => ?_
  refine wp_vop (d:=.v30) rfl fun b hb => ?_
  rw [WP.block_append_iff]
  refine WP.mono (HighPack.vc_ok b .v31 8380417) fun c hc => ?_
  refine WP.mono (counter_ok c) fun t ⟨⟨⟨h12,htm⟩,htk⟩,htv⟩ => ?_
  have k : Keep [.x9,.x10,.x12] u t :=
    (((hk.trans hb.chg.keep).trans (Inverse.constKeep_keep hc.1 (by decide))).trans htk).mono
  refine ⟨(hku.trans k).mono,htm.trans (hc.1.mem.trans (hb.mem.trans (hm.trans hum))),h12,
    (k.get .x13).trans h13,(k.get .x14).trans h14,?_,?_⟩
  · rw [htv,hc.2]; rfl
  · rw [htv,hc.1.vec .v30 (by decide),hb.v,ha]
    rfl

theorem body_ok {n : Nat} (hn : 0<n) (hn8 : n≤8) {s : State} (hc : ProductConstants s)
    (hr : ∀k<n,InRegions (s.rd++s.wr) (s.gpr .x13+BitVec.ofNat 64 (1024*k)) 16 ∧
      InRegions (s.rd++s.wr) (s.gpr .x14+BitVec.ofNat 64 (1024*k)) 16)
    (hw : InRegions s.wr (s.gpr .x0) 16) :
    WP isa (.block (body n)) s fun t=>
      ∃v,t.mem=s.mem.write (s.gpr .x0) 16 v ∧
      (∀e<4,vword v e=dotResult s n 0 e) ∧ ProductConstants t ∧
      t.gpr .x0=s.gpr .x0+16 ∧ t.gpr .x13=s.gpr .x13+16 ∧ t.gpr .x14=s.gpr .x14+16 ∧
      t.gpr .x12=s.gpr .x12-1 ∧ Keep [.x0,.x12,.x13,.x14] s t := by
  unfold body
  refine dotLoad_ok hn (d:=.v16) (by decide) (by decide) (by decide) hc (off:=0)
    (fun k hk=>⟨by omega_using [],by omega_using [hn8, hk]⟩)
    (fun k hk=>by simpa only [Nat.add_zero] using hr k hk) fun a hA ca hv=>?_
  refine wp_strq (by decide) rfl (by simpa only [hA.wr,hA.gpr,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using hw) fun b hB=>?_
  have hk : StepKeep [.v16,.v17,.v18,.v19,.v20,.v16] s b :=
    (StepKeep.ofChg hA (by decide)).trans (StepKeep.ofMem hB)
  have hm : b.mem=s.mem.write (s.gpr .x0) 16 (a.v .v16) := by
    simp only [hB.mem,hA.mem,hA.gpr,BitVec.add_zero]
  have scalar : WP isa (.block [.addImm .x .x0 .x0 16,.addImm .x .x13 .x13 16,
      .addImm .x .x14 .x14 16,.subImm .x .x12 .x12 1]) b fun u=>
      u.mem=b.mem ∧ u.v=b.v ∧ u.gpr .x0=b.gpr .x0+16 ∧ u.gpr .x13=b.gpr .x13+16 ∧
      u.gpr .x14=b.gpr .x14+16 ∧ u.gpr .x12=b.gpr .x12-1 := by
    arun [State.write,BitVec.ofNat_eq_ofNat]
  refine WP.mono (VG.Proof.MlDsa.AArch64.Arith.WP.keep [.x0,.x12,.x13,.x14] scalar (by decide))
    fun u ⟨⟨hum,huv,h0,h1,h2,h12⟩,ku⟩=>?_
  refine ⟨a.v .v16,hum.trans hm,hv,?_,?_,?_,?_,?_,(hk.keep.trans ku).mono⟩
  · exact ⟨by rw [huv,hk.vec .v31 (by decide)];exact hc.qv,
      by rw [huv,hk.vec .v30 (by decide)];exact hc.qiv⟩
  · simpa only [hk.keep.get .x0] using h0
  · simpa only [hk.keep.get .x13] using h1
  · simpa only [hk.keep.get .x14] using h2
  · simpa only [hk.keep.get .x12] using h12

/-! ## The loop -/

structure Inv (s₀ : State) (v : Nat→BitVec 32) (i : Nat) (s : State) : Prop where
  x0 : s.gpr .x0=coeffAddr (s₀.gpr .x0) (4*i)
  x13 : s.gpr .x13=coeffAddr (s₀.gpr .x1) (4*i)
  x14 : s.gpr .x14=coeffAddr (s₀.gpr .x2) (4*i)
  consts : ProductConstants s
  keep : Keep [.x0,.x9,.x10,.x12,.x13,.x14] s₀ s
  frame : Frame [pR (s₀.gpr .x0)] s₀.mem s.mem
  coeff : ∀k<4*i,k<256 → coeffAt s.mem (s₀.gpr .x0) k=v k

theorem inv_step {s₀ s t : State} {v : Nat→BitVec 32} {i : Nat}
    (hi : i<64) (h : Inv s₀ v i s) {x : BitVec 128}
    (hm : t.mem=s.mem.write (s.gpr .x0) 16 x) (hx : ∀e<4,vword x e=v (4*i+e))
    (hc : ProductConstants t) (h0 : t.gpr .x0=s.gpr .x0+16)
    (h1 : t.gpr .x13=s.gpr .x13+16) (h2 : t.gpr .x14=s.gpr .x14+16)
    (hk : Keep [.x0,.x12,.x13,.x14] s t) : Inv s₀ v (i+1) t where
  x0 := by rw [h0,h.x0];simpa only [Nat.mul_add,Nat.mul_one,BitVec.ofNat_eq_ofNat] using coeffAddr_add (s₀.gpr .x0) (4*i) 4
  x13 := by rw [h1,h.x13];simpa only [Nat.mul_add,Nat.mul_one,BitVec.ofNat_eq_ofNat] using coeffAddr_add (s₀.gpr .x1) (4*i) 4
  x14 := by rw [h2,h.x14];simpa only [Nat.mul_add,Nat.mul_one,BitVec.ofNat_eq_ofNat] using coeffAddr_add (s₀.gpr .x2) (4*i) 4
  consts := hc
  keep := (h.keep.trans hk).mono
  frame := by
    rw [hm,h.x0]
    exact h.frame.write (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
  coeff k hk hk' := by
    rw [hm,h.x0,coeffAt_write16 _ _ (by omega_arith) _ hk']
    by_cases he : 4*i≤k ∧ k<4*i+4
    · rw [ite_eq_left he,hx (k-4*i) (by omega_arith)]
      exact congrArg v (by omega_arith)
    · rw [ite_eq_right he,h.coeff k (by omega_arith) hk']

/-- Each source polynomial is immutable and disjoint from the output. -/
structure Pre (n : Nat) (s : State) : Prop where
  output : pR (s.gpr .x0)∈s.wr
  input : ∀r∈[Reg.x1,.x2],∀j<n,InRegions (s.rd++s.wr) (s.gpr r+BitVec.ofNat 64 (1024*j)) 1024
  apart : ∀r∈[Reg.x1,.x2],∀j<n,(pR (s.gpr r+BitVec.ofNat 64 (1024*j))).Disjoint (pR (s.gpr .x0))
  row : RowReduced n s.mem (s.gpr .x1)
  lazy : ∀j<n,LazyReduced s.mem (s.gpr .x2+BitVec.ofNat 64 (1024*j))

def inputWord (s : State) (r : Reg) (j k : Nat) : BitVec 32 :=
  coeffAt s.mem (s.gpr r+BitVec.ofNat 64 (1024*j)) k

private theorem cursor (p : Addr) (i j : Nat) :
    coeffAddr p (4*i)+BitVec.ofNat 64 (1024*j)=coeffAddr (p+BitVec.ofNat 64 (1024*j)) (4*i) := by
  simp only [coeffAddr,BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 (4*(4*i)))]

theorem input_current {s₀ s : State} {v : Nat→BitVec 32} {i n : Nat} (hi : i<64)
    (hp : Pre n s₀) (h : Inv s₀ v i s) {r c : Reg} (hr : r∈[Reg.x1,.x2])
    (ha : s.gpr c=coeffAddr (s₀.gpr r) (4*i)) {j e : Nat}
    (hj : j<n) (he : e<4) : dotInput s c 0 j e=inputWord s₀ r j (4*i+e) := by
  unfold dotInput inputWord
  rw [Nat.add_zero,ha,cursor,VG.Proof.MlDsa.AArch64.Arith.Neon.vword_read16 _ _ he,coeffAddr_add,← coeffAt_eq]
  exact coeffAt_frame h.frame (by intro r' hr';have hh:=List.mem_singleton.mp hr';subst r';exact hp.apart r hr j hj) (by change 4*i+e<256;omega_arith)

theorem reads {s₀ s : State} {v : Nat→BitVec 32} {i n : Nat} (hi : i<64)
    (hp : Pre n s₀) (h : Inv s₀ v i s) {r c : Reg} (hr : r∈[Reg.x1,.x2])
    (ha : s.gpr c=coeffAddr (s₀.gpr r) (4*i)) {j : Nat}
    (hj : j<n) : InRegions (s.rd++s.wr) (s.gpr c+BitVec.ofNat 64 (1024*j)) 16 := by
  rw [h.keep.rd,h.keep.wr,ha,cursor]
  exact VG.CallLay.inRegions_sub (off:=4*(4*i)) (l:=16) (hp.input r hr j hj) (by omega_arith) (by omega_arith)

def result (s : State) (n k : Nat) : BitVec 32 :=
  signedDot (fun j=>inputWord s .x1 j k) (fun j=>inputWord s .x2 j k) n

theorem run_ok {n : Nat} (hn : 0<n) (hn8 : n≤8) (s₀ : State) (hp : Pre n s₀) :
    WP isa (dot n) s₀ (Inv s₀ (result s₀ n) 64) := by
  unfold dot
  refine WP.seq (WP.mono (setup_ok s₀) fun s ⟨hk,hm,hcnt,h13,h14,hc⟩=>?_)
  have hs : Inv s₀ (result s₀ n) 0 s :=
    ⟨by rw [hk.get .x0];simp [coeffAddr],by rw [h13];simp [coeffAddr],by rw [h14];simp [coeffAddr],
      hc,hk.mono,by rw [hm];exact Frame.refl _ _,fun k hk=>absurd hk (Nat.not_lt_zero _)⟩
  refine VG.Proof.MlDsa.AArch64.Arith.wp_countdown (cnt:=.x12) (N:=64)
    (by decide) (by decide) (Inv s₀ _) (fun i hi s h _=>?_) hs hcnt
  have hw : InRegions s.wr (s.gpr .x0) 16 := by
    rw [h.keep.wr,h.x0]
    exact ⟨_,hp.output,Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
  refine WP.mono (body_ok hn hn8 h.consts (fun j hj=>⟨reads hi hp h (r:=.x1) (by simp) h.x13 hj,
    reads hi hp h (r:=.x2) (by simp) h.x14 hj⟩) hw) fun t ⟨x,hm,hx,hc,h0,h1,h2,h12,hk⟩=>?_
  refine ⟨inv_step hi h hm ?_ hc h0 h1 h2 hk,h12⟩
  intro e he
  rw [hx e he]
  exact signedDot_congr _ _ _ _ n (fun j hj=>input_current hi hp h (r:=.x1) (by simp) h.x13 hj he)
    (fun j hj=>input_current hi hp h (r:=.x2) (by simp) h.x14 hj he)

/-! ## The contract -/

def value (s : State) (n : Nat) : Poly :=
  (dotNTT (fun j=>signedPolyAt s.mem (s.gpr .x1+BitVec.ofNat 64 (1024*j)))
    (fun j=>signedPolyAt s.mem (s.gpr .x2+BitVec.ofNat 64 (1024*j))) n).map (· * montgomeryRInv)

theorem output_ok {s₀ s : State} {n : Nat} (hn : n≤8) (hp : Pre n s₀)
    (h : Inv s₀ (result s₀ n) 64 s) :
    SignedReduced s.mem (s₀.gpr .x0) 1 ∧ signedPolyAt s.mem (s₀.gpr .x0)=value s₀ n := by
  have words {i : Nat} (hi : i<Spec.MlDsa.n) := Inverse.rowWords hp.row hp.lazy hi
  constructor
  · intro i hi
    rw [h.coeff i hi hi]
    have hb := signedDot_bound _ _ hn (words hi)
    rw [Int.one_mul]
    exact ⟨hb.1,Int.le_of_lt hb.2⟩
  · apply ext_getElem!
    intro i hi
    rw [signedPolyAt_get _ _ hi,h.coeff i hi hi]
    exact signedDot_field _ _ _ _ hn (words hi) hi
      (fun k _ => (signedPolyAt_get _ _ hi).symm) (fun k _ => (signedPolyAt_get _ _ hi).symm)

def contract (n : Nat) : Contract isa where
  pre := Pre n
  post s t := SignedReduced t.mem (s.gpr .x0) 1 ∧ signedPolyAt t.mem (s.gpr .x0)=value s n
  pub s t := (∀r∈[Reg.x0,.x1,.x2],s.gpr r=t.gpr r) ∧ s.sp=t.sp

theorem pre {n : Nat} (hn : n≤8) {s : State} (h : (montDotContract abi n).pre s) : Pre n s := by
  sig_pre [montDotContract,montDotSig,abi,argRegs,stackBelow] at h
  have he : 256*n*4=1024*n := by omega_arith
  rw [he] at h
  obtain ⟨hr,hw,ha,hb,_,_,_,hpa,hpb⟩ := h
  refine ⟨by rw [hw];simp [pR],?_,?_,hpa,hpb⟩
  · intro r hr' j hj
    apply VG.CallLay.inRegions_sub (n:=1024*n) (off:=1024*j) (l:=1024)
    · refine ⟨⟨s.gpr r,1024*n⟩,?_,by simp [Region.Contains]⟩
      rw [hr]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr'
      rcases hr' with rfl|rfl <;> simp
    · omega_arith
    · omega_arith
  · intro r hr' j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr'
    rcases hr' with rfl|rfl
    · exact ha.symm.sub_left (Offset.sub_base _ (by omega_arith))
    · exact hb.symm.sub_left (Offset.sub_base _ (by omega_arith))

theorem correct {n : Nat} (hc : n=4∨n=5∨n=6∨n=7∨n=8) (s : State) (hp : (contract n).pre s) :
    ∃tr t,Exec isa (dot n) s tr t ∧
      abiPreserved s t ∧ (contract n).post s t := by
  obtain ⟨tr,t,he,hi⟩ := run_ok (by omega_arith) (by omega_arith) s hp
  refine ⟨tr,t,he,?_,output_ok (by omega_arith) hp hi⟩
  rcases hc with rfl|rfl|rfl|rfl|rfl
  all_goals exact VG.Proof.MlKem.AArch64.abi_of rfl (by decide +kernel) he (by decide +kernel)

def sat (n : Nat) : State where
  gpr r := if r=.x0 then 4096 else if r=.x1 then 16384 else if r=.x2 then 32768 else 0
  sp := 131072
  mem := fun _=>0
  rd := [⟨16384,1024*n⟩,⟨32768,1024*n⟩]
  wr := [⟨4096,1024⟩]

theorem sat_pre {n : Nat} (hn : n≤8) : (montDotContract abi n).pre (sat n) := by
  sig_pre [montDotContract,montDotSig,abi,argRegs,stackBelow,sat]
  have he : 256*n*4=1024*n := by omega_using []
  rw [he]
  refine ⟨rfl,?_,?_,by decide,?_,?_,?_,?_⟩
  · exact Region.disjoint_of_sep (by simp [Region.sep];omega_using [hn])
  · exact Region.disjoint_of_sep (by simp [Region.sep];omega_using [hn])
  · simp;omega_using [hn]
  · simp;omega_using [hn]
  · refine rowReduced_of_canonical fun j hj i hi=>?_
    simp [coeffAt,Mem.readW,Mem.read,VG.Spec.MlDsa.q]
  · intro j hj
    refine SignedReduced.mono (signedReduced_of_canonical fun i hi=>?_) (by decide)
    simp [coeffAt,Mem.readW,Mem.read,VG.Spec.MlDsa.q]

theorem pub {n : Nat} {s t : State} (h : (montDotContract abi n).pub s t) : (contract n).pub s t := by
  sig_pub [montDotContract,montDotSig,abi,argRegs] at h
  refine ⟨?_,h.1⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem ct {n : Nat} (hc : n=4∨n=5∨n=6∨n=7∨n=8) : ConstantTime isa (contract n).pre (contract n).pub (dot n) := by
  rcases hc with rfl|rfl|rfl|rfl|rfl
  all_goals
    exact VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.x0,.x1,.x2])
      (fun _ _ _ _ h=>VG.Proof.MlKem.AArch64.agree_of h.2 h.1) (by taint_decide)

theorem verified {n : Nat} (hc : n=4∨n=5∨n=6∨n=7∨n=8) : Verified target (dot n) (montDotContract abi n) := by
  refine Verified.of_correct (correct hc) (ct hc)
    {pre:=fun _ h=>pre (by omega_using [hc]) h,post:=?_,pub:=fun _ _ _ _ h=>pub h,sat:=⟨sat n,sat_pre (by omega_using [hc])⟩}
  intro s t _ h
  sig_post [montDotContract,montDotSig,abi,argRegs]
  exact h
end VG.Proof.MlDsa.AArch64.Optimized.MontDot

end
