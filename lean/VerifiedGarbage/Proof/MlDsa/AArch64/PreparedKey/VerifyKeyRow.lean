module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Inverse
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.InverseTable
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.MontDot
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.W1
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Copy
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Verify
public import VerifiedGarbage.Impl.MlDsa.AArch64.Verify.Optimized
public import VerifiedGarbage.Impl.MlDsa.AArch64.Verify.Verify
public import VerifiedGarbage.Impl.Sha3.AArch64.Sha3.Vector
public import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Call
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseStaticCore
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MontDotVerified
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Representation
public import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.ReadCache
public import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Arith
public import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Basic
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRoots
public import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Compute
public import VerifiedGarbage.Proof.MlDsa.Arith.Mem
public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
public import VerifiedGarbage.Proof.MlDsa.Contract
public import VerifiedGarbage.Proof.MlDsa.HighPackContract
public import VerifiedGarbage.Proof.MlDsa.MontgomeryContract
public import VerifiedGarbage.TCB.AArch64.Target
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.AddSubVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseMemoryCorrect
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseSpecPre
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTableWords
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttCall
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttCallTiming
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.W1
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.LazyInv
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCalls
import VerifiedGarbage.Proof.MlDsa.Arith.DotSum
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.Verify.Mem
import VerifiedGarbage.Proof.MlKem.AArch64.Common
import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Proof.Sha3.AArch64.Instances
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Inverse
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintSym

/-! ## MlDsa.AArch64.Verify.OptimizedState -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.Verify (zHat w1Row vRho)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.MlDsa.AArch64.Call (Ptr)

/-- Canonical before the forward transform; unreduced after it. -/
def Stored (done : Bool) (m : Mem) (a : Addr) (f : Poly) : Prop :=
  if done then LazyPolyIs m a f else PolyIs m a f

theorem stored_keep {S : Nat} {rbs wbs : List (Reg×Nat)} {s t : State}
    (L : Lay S rbs wbs s) {ws : List (Ptr×Nat)} {p : Ptr} {f : Poly} {done : Bool}
    (hp : PPostB S s t ws) (hc : keepB rbs wbs ws p 1024=true)
    (h : Stored done s.mem (pa s p) f) : Stored done t.mem (pa t p) f := by
  cases done
  · exact L.keepPoly hp hc h
  · exact Sign.keepLazyPoly L hp hc h

/-- Where the samplers and the commitment's hash are: the first `e` entries of `Â` sampled, with those of row `b + i`
where row `i` (of 3) goes, and the hash's state at the beginning of `scratch` after `d` blocks, if `blocks = some d`. -/
structure VCur where
  b : Nat
  e : Nat
  blocks : Option Nat

/-- The state at `a` has absorbed the first `d ≥ 1` blocks of the commitment's hash, which the first `r` rows have
written. -/
def Hashed (p : Params) (σ : State) (r d : Nat) (m : Mem) (b a : Addr) : Prop :=
  64+w1Len p*r≥136*d ∧ 1≤d ∧
    VG.Spec.Sha3.stateAt m a=VG.Spec.Sha3.absorb 136 (vMu σ ++ bytesAt m b (136*d-64))

/-- The original verification semantics, with representation-specific bounds
and immutable root-table contents tracked independently. -/
structure SC (p : Params) (S : Nat) (u : VCur) (σ : State) (h : List (Vector Bool n))
    (A' : Nat→Nat→Poly) (c0 : Poly) (q : Bool) (j : Nat) (cn : Bool) (r : Nat) (s : State) : Prop where
  vc : VC p σ s
  roots : Sign.StaticRoots S s
  hh : hintOf p σ=some h
  hint : HintIs s.mem (pa s (hP p 0)) p.k h
  nok : normOk p σ p.ℓ
  gd : Gd p u.e σ A' c0 q
  base : u.b≤r
  room : u.e≤p.ℓ*(u.b+3)
  a : σ.gpr .x22=0→∀r'<p.k,r≤r'→∀c<p.ℓ,p.ℓ*r'+c<u.e→PolyIs s.mem (pa s (gP p (p.ℓ*(r'-u.b)+c))) (A' r' c)
  key : σ.gpr .x22≠0→∀r'<p.k,∀c<p.ℓ,A' r' c=Sign.aF maxBounds.rejNTT (vRho (vPk p σ)) r' c
  z : ∀i<p.ℓ,Stored (decide (i<j)) s.mem (pa s (zP p i))
    (if i<j then zHat p (vSig p σ) i else toRq (zOf p σ i))
  c : cn=false→PolyIs s.mem (pa s (cP p)) c0
  nc : cn=true→LazyPolyIs s.mem (pa s (nP p)) (sub zero (ntt c0))
  rows : ∀r'<r,bytesAt s.mem (pa s (rowP p r')) (w1Len p)=
    simpleBitPack (w1Row p (vPk p σ) (vSig p σ) A' (ntt c0) h r') (w1Max p)
  x24 : s.gpr .x24=flag (q=true)
  hash : ∀d,u.blocks=some d→Hashed p σ r d s.mem (pa s (bP p)) (pa s (VG.Impl.MlDsa.AArch64.Call.sc 0))

theorem Hashed.mono {p : Params} {σ : State} {r r' d : Nat} {m : Mem} {b a : Addr} (h : Hashed p σ r d m b a)
    (hr : r≤r') : Hashed p σ r' d m b a :=
  ⟨Nat.le_trans h.1 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _),h.2⟩

abbrev SCx (p : Params) (S : Nat) (u : VCur) (j : Nat) (cn : Bool) (r : Nat) (σ s : State) : Prop :=
  ∃h A' c0 q, SC p S u σ h A' c0 q j cn r s

/-- A write apart from the hash's state and the rows it has absorbed keeps it. -/
theorem hashed_keep {p : Params} {S : Nat} {rbs wbs : List (Reg×Nat)} {σ s t : State} (L : Lay S rbs wbs s)
    {ws : List (Ptr×Nat)} {a : Nat} {r d : Nat} (hP : PPostB S s t ws)
    (hb : keepB rbs wbs ws (bP p) (w1Len p*r)=true) (ha : keepB rbs wbs ws (VG.Impl.MlDsa.AArch64.Call.sc a) 200=true)
    (h : Hashed p σ r d s.mem (pa s (bP p)) (pa s (VG.Impl.MlDsa.AArch64.Call.sc a))) :
    Hashed p σ r d t.mem (pa t (bP p)) (pa t (VG.Impl.MlDsa.AArch64.Call.sc a)) := by
  obtain ⟨h1,h2,h3⟩ := h
  have hl : 136*d-64≤w1Len p*r := by omega_using [h1]
  refine ⟨h1,h2,?_⟩
  rw [← Proof.MlKem.bytesAt_take _ _ hl,L.keepBytes hP hb,Proof.MlKem.bytesAt_take _ _ hl,← h3,
    hP.pa (L.keepBs ha)]
  exact Proof.Sha3.AArch64.Instances.stateAt_frame hP.frame (L.fdisj ha)

theorem SC.pos {p : Params} {S : Nat} {u : VCur} {σ : State} {h : List (Vector Bool n)}
    {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {j r : Nat} {cn : Bool} {s : State}
    (hs : SC p S u σ h A' c0 q j cn r s) : r=u.b+(r-u.b) := (Nat.add_sub_cancel' hs.base).symm

/-- A row with sampled entries is one of the three from `b` on. -/
theorem pos3 {p : Params} {b e r c : Nat} (he : e≤p.ℓ*(b+3)) (h : p.ℓ*r+c<e) : r-b<3 := by
  have h' : p.ℓ*r<p.ℓ*(b+3) := by omega_using [he,h]
  have := Nat.lt_of_mul_lt_mul_left h'
  omega_using [this]

theorem SC.keep₀ {p : Params} (hF : VFacts p) {S : Nat} {u : VCur} {σ : State} (hp : vPre p S σ)
    {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {i j r : Nat} {cn : Bool}
    {s t : State} (hs : SC p S u σ h A' c0 q j cn r s) {ws : List (Ptr×Nat)} {N : Nat} (hN : N≤scL p σ)
    (hi : r=u.b+i) (hP : PPostB S s t ws) (hc : SCChk₀ p N i r ws)
    (hcp : cn=false→keepB (vR p) (vN N) ws (cP p) 1024=true)
    (hn : cn=true→keepB (vR p) (vN N) ws (nP p) 1024=true) (hy : t.syms=s.syms)
    (hw : ∀w∈ws,inB (vN N) w.1 w.2=true) (h24 : t.gpr .x24=s.gpr .x24)
    (hz : u.blocks=none∨keepB (vR p) (vN N) ws (VG.Impl.MlDsa.AArch64.Call.sc 0) 200=true) :
    SC p S u σ h A' c0 q j cn r t := by
  have L := hs.vc.layN hF hp hN
  exact ⟨hs.vc.stepN hF hp hN hP hc.vc,hs.roots.step_layout L hP hy hw,hs.hh,
    L.keepHint hP hc.hint hs.hint,hs.nok,hs.gd,hs.base,hs.room,
    fun h0 r' hr' hl c hcc he=>(hs.vc.layF hF hp h0).keepPoly hP (hc.a (r'-u.b) (pos3 hs.room he) (by omega_using [hl,hi]) c hcc)
      (hs.a h0 r' hr' hl c hcc he),hs.key,
    fun i hi=>stored_keep L hP (hc.z i hi) (hs.z i hi),fun h=>L.keepPoly hP (hcp h) (hs.c h),
    fun h=>Sign.keepLazyPoly L hP (hn h) (hs.nc h),
    fun r' hr'=>by rw [L.keepBytes hP (hc.rows r' hr')];exact hs.rows r' hr',
    by rw [h24];exact hs.x24,fun d hd=>hashed_keep L hP hc.pre
      (hz.resolve_left fun h=>by rw [h] at hd;cases hd) (hs.hash d hd)⟩

theorem SC.keepG {p : Params} (hF : VFacts p) {S : Nat} {u : VCur} {σ : State} (hp : vPre p S σ)
    {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {i j r : Nat}
    {s t : State} (hs : SC p S u σ h A' c0 q j true r s) {ws : List (Ptr×Nat)} {N : Nat} (hN : N≤scL p σ)
    (hi : r=u.b+i) (hP : PPostB S s t ws) (hc : SCChk p N i r ws) (hy : t.syms=s.syms)
    (hw : ∀w∈ws,inB (vN N) w.1 w.2=true) (h24 : t.gpr .x24=s.gpr .x24)
    (hz : u.blocks=none∨keepB (vR p) (vN N) ws (VG.Impl.MlDsa.AArch64.Call.sc 0) 200=true) :
    SC p S u σ h A' c0 q j true r t :=
  hs.keep₀ hF hp hN hi hP hc.toSCChk₀ (fun h=>nomatch h) (fun _=>hc.nc) hy hw h24 hz

/-- `SC.keepG` of a piece that writes apart from the part for the sampled entries. -/
theorem SC.keep {p : Params} (hF : VFacts p) {S : Nat} {u : VCur} {σ : State} (hp : vPre p S σ)
    {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {i j r : Nat}
    {s t : State} (hs : SC p S u σ h A' c0 q j true r s) {ws : List (Ptr×Nat)}
    (hi : r=u.b+i) (hP : PPostB S s t ws) (hc : SCChk p (scrLen p) i r ws) (hy : t.syms=s.syms)
    (hw : ∀w∈ws,inB (vW p) w.1 w.2=true) (h24 : t.gpr .x24=s.gpr .x24)
    (hz : u.blocks=none∨keepB (vR p) (vW p) ws (VG.Impl.MlDsa.AArch64.Call.sc 0) 200=true) :
    SC p S u σ h A' c0 q j true r t :=
  hs.keepG hF hp (scrLen_scL p σ) hi hP hc hy hw h24 hz

/-- `SC.keepG` of a piece that runs only without a matrix key. -/
theorem SC.keepF {p : Params} (hF : VFacts p) {S : Nat} {u : VCur} {σ : State} (hp : vPre p S σ)
    {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {i j r : Nat}
    {s t : State} (h0 : σ.gpr .x22=0) (hs : SC p S u σ h A' c0 q j true r s) {ws : List (Ptr×Nat)}
    (hi : r=u.b+i) (hP : PPostB S s t ws) (hc : SCChk p (fullLen p) i r ws) (hy : t.syms=s.syms)
    (hw : ∀w∈ws,inB (vF p) w.1 w.2=true) (h24 : t.gpr .x24=s.gpr .x24)
    (hz : u.blocks=none∨keepB (vR p) (vF p) ws (VG.Impl.MlDsa.AArch64.Call.sc 0) 200=true) :
    SC p S u σ h A' c0 q j true r t :=
  hs.keepG hF hp (Nat.le_of_eq (scL_zero h0).symm) hi hP hc hy hw h24 hz

end VG.Proof.MlDsa.AArch64.Verify.Optimized

end

/-! ## MlDsa.AArch64.Optimized.InverseTiming -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Inverse

/-- The static wrapper overwrites x1 with the public immutable table address;
its unused scratch argument has no influence on the trace. -/
theorem staticCode_ct : ConstantTime isa (fun _ => True)
    (Taint.AgreeS ["VG_MLDSA_INV_FOLDED"] (Taint.ofRegs [.x0])) staticCode :=
  VG.Taint.constantTime (A := taintS ["VG_MLDSA_INV_FOLDED"]) (Taint.ofRegs [.x0])
    (fun _ _ _ _ h => h) (by taint_decide)

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

/-! ## From `InverseContract.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.Inverse

def inverseK : Contract isa where
  pre s := tableRegion (s.syms "VG_MLDSA_INV_FOLDED")∈s.rd++s.wr ∧
    outputRegion (s.gpr .x0)∈s.wr ∧
    (tableRegion (s.syms "VG_MLDSA_INV_FOLDED")).Disjoint (outputRegion (s.gpr .x0)) ∧
    InverseTable.Artifact s.mem (s.syms "VG_MLDSA_INV_FOLDED") ∧ SignedReduced s.mem (s.gpr .x0) 1
  post s t := PolyIs t.mem (s.gpr .x0) (montgomeryNttInv (signedPolyAt s.mem (s.gpr .x0)))
  pub s t := s.gpr .x0=t.gpr .x0 ∧ s.sp=t.sp ∧
    s.syms "VG_MLDSA_INV_FOLDED"=t.syms "VG_MLDSA_INV_FOLDED"

theorem inverse_ct : ConstantTime isa inverseK.pre inverseK.pub staticCode := by
  intro s t tr₁ tr₂ s' t' _ _ hp he₁ he₂
  apply staticCode_ct s t tr₁ tr₂ s' t' trivial trivial ?_ he₁ he₂
  refine ⟨VG.Proof.MlKem.AArch64.agree_of hp.2.1 ?_,?_⟩
  · intro r hr
    have he : r=.x0 := by simpa only [List.mem_singleton] using hr
    subst r; exact hp.1
  · intro name hn
    have he : name="VG_MLDSA_INV_FOLDED" := by simpa only [List.mem_singleton] using hn
    subst name; exact hp.2.2

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

/-! ## From `InverseVerified.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.Inverse

theorem inverse_correct (s : State) (hp : inverseK.pre s) :
    ∃ trace t, Exec isa staticCode s trace t ∧ abiPreserved s t ∧ inverseK.post s t := by
  obtain ⟨htr,hw,hsep,ht,hred⟩ := hp
  obtain ⟨tr,t,he,hk,_,_,hm⟩ := staticCode_words_ok ht htr hw hsep
  have hv := inverseMem_field (m := s.mem) (p := s.gpr .x0) ⟨hred,rfl⟩
  rw [← hm] at hv
  exact ⟨tr,t,he,coreKeep_abi hk,hv⟩

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

end

/-! ### `MlDsa.AArch64.Verify.OptimizedRowStart`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Proof.MlDsa.AArch64.Optimized

theorem row_le {p : Params} {r : Nat} (hr : r<p.k) : p.ℓ*r+p.ℓ≤p.k*p.ℓ := by
  have hm:=Nat.mul_le_mul_left p.ℓ (show r+1≤p.k by omega_using [hr])
  rw [Nat.mul_succ,Nat.mul_comm p.ℓ p.k] at hm
  exact hm

theorem pos_le {p : Params} {i : Nat} (hi : i<3) : p.ℓ*i+p.ℓ≤3*p.ℓ := by
  have hm:=Nat.mul_le_mul_left p.ℓ (show i+1≤3 from hi)
  rw [Nat.mul_succ,Nat.mul_comm p.ℓ 3] at hm
  exact hm

theorem unpack_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p)
    {u : VCur} {σ s : State} (hp : vPre p S σ) {h : List (Vector Bool n)} {A' : Nat→Nat→Poly}
    {c0 : Poly} {q : Bool} {i r : Nat} (hr : r<p.k) (hi : i<3) (hri : r=u.b+i)
    (h0 : σ.gpr .x22=0) (hs : SC p S u σ h A' c0 q p.ℓ true r s) :
    WP isa (unpackT1At P (.x25,32+320*r) (tP p i)) s fun t=>
      SC p S u σ h A' c0 q p.ℓ true r t ∧ PolyIs t.mem (pa t (tP p i)) (rU p σ r) := by
  have L:=hs.vc.layF hF hp h0
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=full_eq p;have hpk:=hF.pk;have hrow:=pos_le hi (p:=p)
  have hc : rwChk (vR p) (vF p) (.x25,32+320*r) 320 (tP p i) 1024=true := by unfold rwChk;vlay
  refine WP.mono_syms (t1At_ok hP.s64 hP.unpackT1 L hc) fun t ⟨hb,h24,hv⟩ hy=>?_
  refine ⟨hs.keepF hF hp h0 hri hb (by scchks hF (Nat.le_of_lt hr)) hy
    (fun w hm=>by obtain rfl:=List.mem_singleton.mp hm;vlay) h24 (.inr (by vlayd)),?_⟩
  rw [hs.vc.pkSlice (by rw [hF.pk];omega_using [hr])] at hv
  rw [hb.pa (show Reg.x26∈keptRegs by decide)]
  exact hv

theorem nttT_ok {p : Params} (hF : VFacts p) {S : Nat} {u : VCur} {σ s : State} (hp : vPre p S σ)
    {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {i r : Nat} (hr : r<p.k) (hi : i<3) (hri : r=u.b+i)
    (h0 : σ.gpr .x22=0) (hs : SC p S u σ h A' c0 q p.ℓ true r s)
    (ht : PolyIs s.mem (pa s (tP p i)) (rU p σ r)) :
    WP isa (Impl.MlDsa.AArch64.Verify.Optimized.forward (tP p i)) s fun t=>
      SC p S u σ h A' c0 q p.ℓ true r t ∧
      LazyPolyIs t.mem (pa t (tP p i)) (Proof.MlDsa.Verify.t1Hat (vPk p σ) r) := by
  have L:=hs.vc.layF hF hp h0
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=full_eq p;have hrow:=pos_le hi (p:=p)
  have rd : inB (vR p++vF p) (tP p i) 1024=true := by vlayd
  have wr : inB (vF p) (tP p i) 1024=true := by vlayd
  refine WP.mono_syms (Sign.lazyNttAt_layout L rd wr
    ⟨hs.roots.nttTableAt (L.inW wr),hs.roots.forward.readable⟩ ht.1)
    fun t ⟨hb,h24,hv⟩ hy=>?_
  refine ⟨hs.keepF hF hp h0 hri hb (by scchks hF (Nat.le_of_lt hr)) hy
    (fun w hm=>by obtain rfl:=List.mem_singleton.mp hm;exact wr) h24 (.inr (by vlayd)),?_⟩
  rw [hb.pa (show Reg.x26∈keptRegs by decide)]
  rw [ht.2] at hv
  exact hv

end VG.Proof.MlDsa.AArch64.Verify.Optimized

end

end

/-! ### `MlDsa.AArch64.Verify.OptimizedDot`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.MontDotCallTiming`, which this module and modules that import it used -/

section

/-! ## From `MontDotCall.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.MontDot
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg callAt)
open VG.Impl.MlDsa.AArch64.Optimized.MontDot (dot)
open VG.Proof.MlDsa.Arith (polyRegion)

theorem callee (S : Nat) {count : Nat} (hc : count=4∨count=5∨count=6∨count=7∨count=8) : CalleeOk S (dot count) (montDotContract abi count) :=
  CalleeOk.of_ct (verified hc).1 (verified hc).2.1 (by rcases hc with rfl|rfl|rfl|rfl|rfl <;> lit_decide) (fun _ _ h => h) (Nat.zero_le _)

abbrev args (out a b : Ptr) : List (Reg × Arg) :=
  [(.x0,.ptr out),(.x1,.ptr a),(.x2,.ptr b)]

def family (p : Addr) (n : Nat) : Region := ⟨p,1024*n⟩

structure Ready (count : Nat) (out a b : Ptr) (s : State) : Prop where
  outFit : (pa s out).toNat+1024≤2^64
  aFit : (pa s a).toNat+1024*count≤2^64
  bFit : (pa s b).toNat+1024*count≤2^64
  outA : (polyRegion (pa s out)).Disjoint (family (pa s a) count)
  outB : (polyRegion (pa s out)).Disjoint (family (pa s b) count)
  rowA : RowReduced count s.mem (pa s a)
  lazyB : ∀j<count,LazyReduced s.mem (pa s b+BitVec.ofNat 64 (1024*j))
  readable : Covers [family (pa s a) count,family (pa s b) count,polyRegion (pa s out)] (s.rd++s.wr)
  writable : Covers [polyRegion (pa s out)] s.wr

theorem at_pre {s s1 : State} {count : Nat} {out a b : Ptr}
    (h : Ready count out a b s) (h1 : Args (args out a b) s s1) :
    (montDotContract abi count).pre
      (s1.callEntry.withRegions [family (pa s a) count,family (pa s b) count] [polyRegion (pa s out)]) := by
  sig_pre [montDotContract,montDotSig,abi,argRegs]
  simp only [Args.r0 h1,Args.r1 h1,Args.r2 h1,Args.mem h1,Arg.val]
  have he : 256*count*4=1024*count := by omega_using []
  rw [he]
  exact ⟨rfl,trivial,h.outA,h.outB,h.outFit,h.aFit,h.bFit,h.rowA,h.lazyB⟩

theorem args_ok {out a b : Ptr}
    (ho : (Arg.ptr out).Ok) (ha : (Arg.ptr a).Ok) (hb : (Arg.ptr b).Ok) :
    ∀x∈args out a b,x.2.Ok ∧ x.1∈argRegs := by
  simp only [args,List.mem_cons,List.not_mem_nil,or_false]
  intro x hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨ho,by simp⟩
  · exact ⟨ha,by simp⟩
  · exact ⟨hb,by simp⟩

theorem at_ok {S : Nat} (hS : S<2^64) {count : Nat} (hc : count=4∨count=5∨count=6∨count=7∨count=8) {nm : String} {s : State} {out a b : Ptr}
    (ho : (Arg.ptr out).Ok) (ha : (Arg.ptr a).Ok) (hb : (Arg.ptr b).Ok)
    (h : Ready count out a b s) :
    WP isa (callAt nm (dot count) (args out a b)) s fun t =>
      Post S s t [polyRegion (pa s out)] ∧
      SmallPolyIs t.mem (pa s out) ((dotNTT (fun j=>signedPolyAt s.mem (pa s a+BitVec.ofNat 64 (1024*j)))
        (fun j=>signedPolyAt s.mem (pa s b+BitVec.ofNat 64 (1024*j))) count).map (·*montgomeryRInv)) := by
  refine WP.mono (callAtSyms_ok hS (callee S hc) (args_ok ho ha hb) (by simp)
    (fun s1 h1 _=>at_pre h h1) h.readable h.writable) fun t ⟨hP,s1,h1,hq⟩ => ⟨hP,?_⟩
  sig_post [montDotContract,montDotSig,abi,argRegs] at hq
  rw [Args.r0 h1,Args.r1 h1,Args.r2 h1,Args.mem h1] at hq
  exact hq
end VG.Proof.MlDsa.AArch64.Optimized.MontDot

end

/-! ## From `MontDotCallTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.MontDot
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg callAt)
open VG.Impl.MlDsa.AArch64.Optimized.MontDot (dot)
open VG.Proof.MlDsa.Arith (polyRegion)

theorem at_tr {S : Nat} {count : Nat} (hc : count=4∨count=5∨count=6∨count=7∨count=8) {nm : String} {out a b : Ptr}
    (ho : (Arg.ptr out).Ok) (ha : (Arg.ptr a).Ok) (hb : (Arg.ptr b).Ok)
    {Q : State → State → Prop}
    (hQ : ∀x z,Q x z → Ready count out a b x ∧ Ready count out a b z ∧
      pa x out=pa z out ∧ pa x a=pa z a ∧ pa x b=pa z b ∧ x.sp=z.sp) :
    RelCT isa Q (callAt nm (dot count) (args out a b)) fun _ _=>True := by
  refine callAtSyms_tr (callee S hc) (args_ok ho ha hb) (by simp)
    fun x z x1 z1 hp h1 h2 _ _ => ?_
  obtain ⟨rx,rz,eo,ea,eb,esp⟩ := hQ x z hp
  refine ⟨[family (pa x a) count,family (pa x b) count],[polyRegion (pa x out)],
    at_pre rx h1,?_,?_,rx.readable,rx.writable,?_,?_⟩
  · rw [eo,ea,eb]; exact at_pre rz h2
  · sig_pub [montDotContract,montDotSig,abi,argRegs]
    rw [Args.r0 h1,Args.r0 h2,Args.r1 h1,Args.r1 h2,Args.r2 h1,Args.r2 h2,Args.sp h1,Args.sp h2]
    exact ⟨esp,eo,ea,eb⟩
  · rw [eo,ea,eb]; exact rz.readable
  · rw [eo]; exact rz.writable
end VG.Proof.MlDsa.AArch64.Optimized.MontDot

end

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call (Ptr)
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.Verify (zHat dotAcc foldl_dot)

abbrev Diff (p : Params) (σ : State) (A' : Nat→Nat→Poly) (c0 : Poly) (r : Nat) : Poly :=
  sub (rDot p σ A' r) (multiplyNTT (ntt c0) (Proof.MlDsa.Verify.t1Hat (vPk p σ) r))

private theorem poly_addr (s : State) (b j : Nat) :
    pa s (VG.Impl.MlDsa.AArch64.Call.sc (oP (b+j)))=
    pa s (VG.Impl.MlDsa.AArch64.Call.sc (oP b))+BitVec.ofNat 64 (1024*j) := by
  simp only [pa,oP,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

private theorem poly_addr' (s : State) (r : Nat) {p : Params} (j : Nat) :
    pa s (tP p r)+BitVec.ofNat 64 (1024*(j+1))=pa s (gP p (p.ℓ*r+j)) := by
  have he : 4096+1024*(4+p.k+p.ℓ+(p.ℓ*r+j))=4096+1024*(3+p.k+p.ℓ)+1024*(p.ℓ*r)+1024*(j+1) := by omega_using []
  simp only [pa,oP,he,BitVec.ofNat_add,BitVec.add_assoc]

/-- At `a`, what the row's product takes: `t̂`, then the row's entries of `Â`. -/
def RowAt (p : Params) (σ : State) (A' : Nat→Nat→Poly) (r : Nat) (m : Mem) (a : Addr) : Prop :=
  LazyPolyIs m a (Proof.MlDsa.Verify.t1Hat (vPk p σ) r) ∧
    ∀j<p.ℓ,PolyIs m (a+BitVec.ofNat 64 (1024*(j+1))) (A' r j)

theorem RowAt.reduced {p : Params} {σ : State} {A' : Nat→Nat→Poly} {r : Nat} {m : Mem} {a : Addr}
    (h : RowAt p σ A' r m a) : RowReduced (p.ℓ+1) m a := by
  refine rowReduced_of h.1.bound fun j hj hn => ?_
  cases j with
  | zero => exact absurd rfl hn
  | succ j => exact (h.2 j (Nat.lt_of_succ_lt_succ hj)).1

theorem RowAt.value {p : Params} {σ : State} {A' : Nat→Nat→Poly} {r : Nat} {m : Mem} {a : Addr}
    (h : RowAt p σ A' r m a) : ∀j<p.ℓ+1,signedPolyAt m (a+BitVec.ofNat 64 (1024*j))=
      (match j with | 0 => Proof.MlDsa.Verify.t1Hat (vPk p σ) r | j+1 => A' r j) := by
  intro j hj
  cases j with
  | zero => simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h.1.value
  | succ j => exact (LazyPolyIs.of_canonical (h.2 j (Nat.lt_of_succ_lt_succ hj))).value

/-- The sampled row, after `t̂`. -/
theorem SC.rowAt {p : Params} {S : Nat} {u : VCur} {σ s : State}
    {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {i r : Nat} (hr : r<p.k) (hri : r=u.b+i)
    (hs : SC p S u σ h A' c0 q p.ℓ true r s) (h0 : σ.gpr .x22=0) (he : p.ℓ*r+p.ℓ≤u.e)
    (ht : LazyPolyIs s.mem (pa s (tP p i)) (Proof.MlDsa.Verify.t1Hat (vPk p σ) r)) :
    RowAt p σ A' r s.mem (pa s (tP p i)) := by
  refine ⟨ht,fun j hj => ?_⟩
  rw [poly_addr']
  have hv := hs.a h0 r hr (Nat.le_refl _) j hj (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) he)
  rwa [show r-u.b=i by omega_using [hri]] at hv

/-- `NTT(-c)` and `ẑ`, the other factors of a row's products. -/
theorem dot_terms {p : Params} {S : Nat} {u : VCur} {σ s : State}
    {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {r : Nat}
    (hs : SC p S u σ h A' c0 q p.ℓ true r s) :
    ∀j<p.ℓ+1,LazyPolyIs s.mem (pa s (nP p)+BitVec.ofNat 64 (1024*j))
      (match j with | 0 => sub zero (ntt c0) | j+1 => zHat p (vSig p σ) j) := by
  intro j hj
  cases j with
  | zero => simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using hs.nc rfl
  | succ j =>
    have hj : j<p.ℓ := by omega_using [hj]
    have hv:=hs.z j hj
    simp only [Stored,decide_eq_true_eq.mpr hj,↓reduceIte,ite_eq_left hj] at hv
    have he : 2+p.k+j=(1+p.k)+(j+1) := by omega_using []
    change LazyPolyIs s.mem (pa s (VG.Impl.MlDsa.AArch64.Call.sc (oP (2+p.k+j)))) _ at hv
    rwa [he,poly_addr] at hv

theorem dot_count {p : Params} (hF : VFacts p) : p.ℓ+1=4∨p.ℓ+1=5∨p.ℓ+1=6∨p.ℓ+1=7∨p.ℓ+1=8 := by
  have := hF.l; omega_using [this]

/-- Where a row may be: in memory that is read, apart from the product's. -/
structure RowMem (p : Params) (a : Ptr) (s : State) : Prop where
  reg : a.1∈keptRegs
  fit : (pa s a).toNat+1024*(p.ℓ+1)≤2^64
  apart : (Proof.MlDsa.Arith.polyRegion (pa s (wP p))).Disjoint (MontDot.family (pa s a) (p.ℓ+1))
  readable : Covers [MontDot.family (pa s a) (p.ℓ+1)] (s.rd++s.wr)

theorem rowMem_sampled {p : Params} (hF : VFacts p) {S i : Nat} {s : State} (hi : i<3)
    (L : Lay S (vR p) (vF p) s) : RowMem p (tP p i) s := by
  have ra : inB (vR p++vF p) (tP p i) (1024*(p.ℓ+1))=true := by
    have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=full_eq p;vlayd
  exact ⟨show Reg.x26∈keptRegs by decide,L.nwp ra,L.disj (by
    have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=full_eq p;vlayd),L.cR ra⟩

theorem dot_ready {p : Params} (hF : VFacts p) {S : Nat} {u : VCur} {σ s : State} (hp : vPre p S σ)
    {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {r : Nat} {a : Ptr}
    (hs : SC p S u σ h A' c0 q p.ℓ true r s) (ha : RowMem p a s) (ht : RowAt p σ A' r s.mem (pa s a)) :
    MontDot.Ready (p.ℓ+1) (wP p) a (nP p) s := by
  have L := hs.vc.lay hF hp
  have ro : inB (vR p++vW p) (wP p) 1024=true := by vlayd
  have rb : inB (vR p++vW p) (nP p) (1024*(p.ℓ+1))=true := by vlayd
  have wo : inB (vW p) (wP p) 1024=true := by vlayd
  exact ⟨L.nwp ro,ha.fit,L.nwp rb,ha.apart,L.disj (by vlayd),
    ht.reduced,fun j hj=>(dot_terms hs j hj).bound,
    Covers.cons ha.readable (Covers.cons (L.cR rb) (L.cR ro)),L.cW wo⟩

theorem dotAt_ok {p : Params} (hF : VFacts p) {S : Nat} {u : VCur} {σ s : State} (hp : vPre p S σ)
    {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {r : Nat} {a : Ptr} (hr : r<p.k)
    (hs : SC p S u σ h A' c0 q p.ℓ true r s) (ha : RowMem p a s) (ht : RowAt p σ A' r s.mem (pa s a)) :
    WP isa (Impl.MlDsa.AArch64.Verify.Optimized.dotAt p a) s fun t=>
      SC p S u σ h A' c0 q p.ℓ true r t ∧
      SmallPolyIs t.mem (pa t (wP p)) (Arith.Montgomery.scale montgomeryRInv (Diff p σ A' c0 r)) := by
  have L := hs.vc.lay hF hp
  have hsc:=hF.scr
  have x26 : Reg.x26∈keptRegs := by decide
  refine WP.mono_syms (MontDot.at_ok L.s64 (dot_count hF) (ptr_ok x26) (ptr_ok ha.reg)
    (ptr_ok x26) (dot_ready hF hp hs ha ht)) fun t ⟨hP,hv⟩ hy=>?_
  have hb : PPostB S s t [(wP p,1024)] := hP.b
  refine ⟨hs.keep hF hp hs.pos hb (by scchks hF (Nat.le_of_lt hr)) hy
    (fun w hm=>by obtain rfl:=List.mem_singleton.mp hm;vlayd)
    (hP.cs .x24 (by decide) (by decide)) (.inr (by vlayd)),?_⟩
  rw [hb.pa x26]
  rw [Arith.dotNTT_congr ht.value (fun j hj=>(dot_terms hs j hj).value),
    Arith.dotNTT_head,Arith.add_mul_neg] at hv
  have he : dotNTT (fun j=>A' r j) (fun j=>zHat p (vSig p σ) j) p.ℓ=rDot p σ A' r :=
    foldl_dot ..
  rw [he] at hv
  exact hv

end VG.Proof.MlDsa.AArch64.Verify.Optimized

end

end

/-! ### `MlDsa.AArch64.Verify.OptimizedHintPack`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.UseHintPackCallTiming`, which this module and modules that import it used -/

section

/-! ## From `UseHintPackCall.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.UseHintPack
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg callAt)
open VG.Impl.MlDsa.AArch64.Optimized.W1 (useHintPack)
open VG.Proof.MlDsa.Arith (polyRegion)

theorem callee (S : Nat) {g : Nat} (hg : VG.Proof.MlDsa.AArch64.Round.IsG g) : CalleeOk S useHintPack (useHintPackContract g abi) :=
  CalleeOk.of_ct (W1.useHintPack_verified hg).1 (W1.useHintPack_verified hg).2.1 (by lit_decide) (fun _ _ h => h) (Nat.zero_le _)

abbrev args (out a b : Ptr) (g : Nat) : List (Reg × Arg) :=
  [(.x0,.ptr out),(.x1,.ptr a),(.x2,.ptr b),(.x3,.imm g)]

abbrev packLen (g : Nat) := 32*bitlen ((q-1)/(2*g)-1)

structure CallReady (out a b : Ptr) (g : Nat) (s : State) : Prop where
  outFit : (pa s out).toNat+packLen g≤2^64
  aFit : (pa s a).toNat+1024≤2^64
  bFit : (pa s b).toNat+1024≤2^64
  outA : (⟨pa s out,packLen g⟩ : Region).Disjoint (polyRegion (pa s a))
  outB : (⟨pa s out,packLen g⟩ : Region).Disjoint (polyRegion (pa s b))
  gamma : VG.Proof.MlDsa.AArch64.Round.IsG g
  canonical : Reduced s.mem (pa s b)
  hint : ∀ i < n, (coeffAt s.mem (pa s a) i).toNat ≤ 1
  readable : Covers [polyRegion (pa s a),polyRegion (pa s b),⟨pa s out,packLen g⟩] (s.rd++s.wr)
  writable : Covers [⟨pa s out,packLen g⟩] s.wr

theorem at_pre {s s1 : State} {out a b : Ptr} {g : Nat}
    (h : CallReady out a b g s) (h1 : Args (args out a b g) s s1) :
    (useHintPackContract g abi).pre
      (s1.callEntry.withRegions [polyRegion (pa s a),polyRegion (pa s b)] [⟨pa s out,packLen g⟩]) := by
  sig_pre [useHintPackContract,useHintPackSig,abi,argRegs]
  simp only [Args.r0 h1,Args.r1 h1,Args.r2 h1,Args.r3 h1,Args.mem h1,Arg.val]
  have hg : ((BitVec.ofNat 64 g).setWidth 32).toNat=g := by
    rcases h.gamma with rfl|rfl <;> decide
  rw [hg]
  exact ⟨trivial,trivial,h.outA,h.outB,h.outFit,h.aFit,h.bFit,rfl,
    VG.Proof.MlDsa.AArch64.Round.mem_of_isG h.gamma,h.canonical,h.hint⟩

theorem args_ok {out a b : Ptr} {g : Nat}
    (ho : (Arg.ptr out).Ok) (ha : (Arg.ptr a).Ok) (hb : (Arg.ptr b).Ok) :
    ∀x∈args out a b g,x.2.Ok ∧ x.1∈argRegs := by
  simp only [args,List.mem_cons,List.not_mem_nil,or_false]
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨ho,by simp⟩
  · exact ⟨ha,by simp⟩
  · exact ⟨hb,by simp⟩
  · exact ⟨trivial,by simp⟩

theorem at_ok {S : Nat} (hS : S<2^64) {nm : String} {s : State} {out a b : Ptr} {g : Nat}
    (ho : (Arg.ptr out).Ok) (ha : (Arg.ptr a).Ok) (hb : (Arg.ptr b).Ok)
    (h : CallReady out a b g s) :
    WP isa (callAt nm useHintPack (args out a b g)) s fun t =>
      VG.Proof.MlDsa.AArch64.Post S s t [⟨pa s out,packLen g⟩] ∧
      Spec.Sha3.bytesAt t.mem (pa s out) (packLen g)=
        simpleBitPack (Vector.zipWith (fun hj wj=>(useHint g hj wj).toNat)
          ((hintAt s.mem (pa s a) 1).headD (Vector.replicate n false)) (polyAt s.mem (pa s b)))
          ((q-1)/(2*g)-1) := by
  refine WP.mono (callAtSyms_ok hS (callee S h.gamma) (args_ok ho ha hb) (by simp)
    (fun s1 h1 _=>at_pre h h1) h.readable h.writable) fun t ⟨hP,s1,h1,hq⟩ => ⟨hP,?_⟩
  sig_post [useHintPackContract,useHintPackSig,abi,argRegs] at hq
  rw [Args.r0 h1,Args.r1 h1,Args.r2 h1,Args.mem h1] at hq
  exact hq
end VG.Proof.MlDsa.AArch64.Optimized.UseHintPack

end

/-! ## From `UseHintPackCallTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.UseHintPack
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg callAt)
open VG.Impl.MlDsa.AArch64.Optimized.W1 (useHintPack)
open VG.Proof.MlDsa.Arith (polyRegion)

theorem at_tr {S : Nat} {nm : String} {out a b : Ptr} {g : Nat} (hg : VG.Proof.MlDsa.AArch64.Round.IsG g)
    (ho : (Arg.ptr out).Ok) (ha : (Arg.ptr a).Ok) (hb : (Arg.ptr b).Ok)
    {Q : State → State → Prop}
    (hQ : ∀x z,Q x z → CallReady out a b g x ∧ CallReady out a b g z ∧
      pa x out=pa z out ∧ pa x a=pa z a ∧ pa x b=pa z b ∧ x.sp=z.sp) :
    RelCT isa Q (callAt nm useHintPack (args out a b g)) fun _ _=>True := by
  refine callAtSyms_tr (callee S hg) (args_ok ho ha hb) (by simp)
    fun x z x1 z1 hp h1 h2 _ _ => ?_
  obtain ⟨rx,rz,eo,ea,eb,esp⟩ := hQ x z hp
  refine ⟨[polyRegion (pa x a),polyRegion (pa x b)],[⟨pa x out,packLen g⟩],
    at_pre rx h1,?_,?_,rx.readable,rx.writable,?_,?_⟩
  · rw [eo,ea,eb]; exact at_pre rz h2
  · sig_pub [useHintPackContract,useHintPackSig,abi,argRegs]
    rw [Args.r0 h1,Args.r0 h2,Args.r1 h1,Args.r1 h2,Args.r2 h1,Args.r2 h2,Args.r3 h1,Args.r3 h2,Args.sp h1,Args.sp h2]
    exact ⟨esp,eo,ea,eb,rfl⟩
  · rw [eo,ea,eb]; exact rz.readable
  · rw [eo]; exact rz.writable
end VG.Proof.MlDsa.AArch64.Optimized.UseHintPack

end

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.Verify (wRow w1Row)

theorem hintPack_ok {p : Params} (hF : VFacts p) {S : Nat} {u : VCur} {σ s : State} (hp : vPre p S σ)
    {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {r : Nat} (hr : r<p.k)
    (hs : SC p S u σ h A' c0 q p.ℓ true r s)
    (hw : PolyIs s.mem (pa s (wP p)) (wRow p (vPk p σ) (vSig p σ) A' (ntt c0) r)) :
    WP isa (Impl.MlDsa.AArch64.Verify.Optimized.hintPack p r) s (SC p S u σ h A' c0 q p.ℓ true (r+1)) := by
  have L:=hs.vc.lay hF hp
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
  have hrow : w1Len p*r+w1Len p≤p.k*w1Len p := by
    rw [←Nat.mul_succ,Nat.mul_comm p.k];exact Nat.mul_le_mul_left _ hr
  have hkw:=hF.w1
  have ro : inB (vR p++vW p) (rowP p r) (w1Len p)=true := by
    rcases hF.wl with he|he <;> vlay [he]
  have ra : inB (vR p++vW p) (hP p r) 1024=true := by vlayd
  have rb : inB (vR p++vW p) (wP p) 1024=true := by vlayd
  have wo : inB (vW p) (rowP p r) (w1Len p)=true := by
    rcases hF.wl with he|he <;> vlay [he]
  have plen : UseHintPack.packLen p.γ₂=w1Len p := rfl
  have ready : UseHintPack.CallReady (rowP p r) (hP p r) (wP p) p.γ₂ s :=
    ⟨L.nwp ro,L.nwp ra,L.nwp rb,
      L.disj (by rw [plen];rcases hF.wl with he|he <;> vlay [he]),
      L.disj (by rw [plen];rcases hF.wl with he|he <;> vlay [he]),
      Round.isG_of_mem hF.g2.1,hw.1,hintRow_pa p s r ▸ Proof.MlDsa.Verify.hint_le hs.hint hr,
      Covers.cons (L.cR ra) (Covers.cons (L.cR rb) (L.cR ro)),L.cW wo⟩
  refine WP.mono_syms (UseHintPack.at_ok L.s64 (ptr_ok (L.ptrBs ro)) (ptr_ok (L.ptrBs ra))
    (ptr_ok (L.ptrBs rb)) ready) fun t ⟨hp',hv⟩ hy=>?_
  have hb : PPostB S s t [(rowP p r,w1Len p)] := hp'.b
  have ht := hs.keep hF hp hs.pos hb (by scchks hF (Nat.le_of_lt hr)) hy
    (fun w hm=>by obtain rfl:=List.mem_singleton.mp hm;exact wo)
    (hp'.cs .x24 (by decide) (by decide)) (.inr (by rcases hF.wl with he|he <;> vlay [he]))
  refine ⟨ht.vc,ht.roots,ht.hh,ht.hint,ht.nok,ht.gd,Nat.le_succ_of_le ht.base,ht.room,fun h0 r' hr' hl=>ht.a h0 r' hr' (Nat.le_of_succ_le hl),ht.key,ht.z,ht.c,ht.nc,
    fun j hj=>?_,ht.x24,
    fun d hd=>(ht.hash d hd).mono (Nat.le_succ r)⟩
  rcases (by omega_using [hj] : j<r∨j=r) with hj'|rfl
  · exact ht.rows j hj'
  · rw [hb.pa (L.ptrBs ro)]
    rw [hintRow_pa p s j,Proof.MlDsa.Verify.hintAt_row hs.hint hr,hw.2] at hv
    exact hv

end VG.Proof.MlDsa.AArch64.Verify.Optimized

end

end

/-! ### `MlDsa.AArch64.Verify.OptimizedRowEnd`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.InverseSingleCall`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg callAt)
open VG.Impl.MlDsa.AArch64.Optimized.Inverse

/-- Internal call contract for the same verified kernel. Its execution never
accesses the unused scratch argument of the separately emitted public helper. -/
theorem inverseSingle_callee (S : Nat) : CalleeOk S staticCode inverseK :=
  CalleeOk.of_ct inverse_correct inverse_ct (by lit_decide) (fun _ _ h => h) (Nat.zero_le _)

abbrev inverseSingleArgs (f : Ptr) : List (Reg × Arg) := [(.x0,.ptr f)]

structure InverseSingleReady (f : Ptr) (s : State) : Prop where
  held : InverseTable.Artifact s.mem (s.syms "VG_MLDSA_INV_FOLDED")
  apart : (tableRegion (s.syms "VG_MLDSA_INV_FOLDED")).Disjoint (outputRegion (pa s f))
  reduced : SignedReduced s.mem (pa s f) 1
  readable : Covers [tableRegion (s.syms "VG_MLDSA_INV_FOLDED"),outputRegion (pa s f)] (s.rd++s.wr)
  writable : Covers [outputRegion (pa s f)] s.wr

theorem inverseSingle_pre {s s1 : State} {f : Ptr}
    (h : InverseSingleReady f s) (h1 : Args (inverseSingleArgs f) s s1)
    (hy : s1.syms=s.syms) :
    inverseK.pre (s1.callEntry.withRegions [tableRegion (s.syms "VG_MLDSA_INV_FOLDED")]
      [outputRegion (pa s f)]) := by
  change tableRegion (s1.syms "VG_MLDSA_INV_FOLDED") ∈
      [tableRegion (s.syms "VG_MLDSA_INV_FOLDED"),outputRegion (pa s f)] ∧
    outputRegion (s1.callEntry.gpr .x0) ∈ [outputRegion (pa s f)] ∧
    (tableRegion (s1.syms "VG_MLDSA_INV_FOLDED")).Disjoint (outputRegion (s1.callEntry.gpr .x0)) ∧
    InverseTable.Artifact s1.mem (s1.syms "VG_MLDSA_INV_FOLDED") ∧
    SignedReduced s1.mem (s1.callEntry.gpr .x0) 1
  rw [show s1.callEntry.gpr .x0=s1.gpr .x0 from rfl,Args.r0 h1,Args.mem h1,hy]
  exact ⟨by simp,by exact List.mem_singleton.mpr rfl,h.apart,h.held,h.reduced⟩

theorem inverseSingleArgs_ok {f : Ptr} (hf : (Arg.ptr f).Ok) :
    ∀x∈inverseSingleArgs f,x.2.Ok ∧ x.1∈argRegs := by
  intro x hx
  have he : x=(.x0,.ptr f) := by simpa only [inverseSingleArgs,List.mem_singleton] using hx
  subst x
  exact ⟨hf,by simp⟩

theorem inverseSingleAt_ok {S : Nat} (hS : S<2^64) {nm : String} {s : State} {f : Ptr}
    (hf : (Arg.ptr f).Ok) (h : InverseSingleReady f s) :
    WP isa (callAt nm staticCode (inverseSingleArgs f)) s fun t =>
      Post S s t [outputRegion (pa s f)] ∧
      PolyIs t.mem (pa s f) (montgomeryNttInv (signedPolyAt s.mem (pa s f))) := by
  refine WP.mono (callAtSyms_ok hS (inverseSingle_callee S) (inverseSingleArgs_ok hf) (by simp)
    (fun s1 h1 hy=>inverseSingle_pre h h1 hy) h.readable h.writable)
    fun t ⟨hP,s1,h1,hq⟩ => ⟨hP,?_⟩
  change PolyIs t.mem (s1.callEntry.gpr .x0)
    (montgomeryNttInv (signedPolyAt s1.mem (s1.callEntry.gpr .x0))) at hq
  rw [show s1.callEntry.gpr .x0=s1.gpr .x0 from rfl,Args.r0 h1,Args.mem h1] at hq
  exact hq
end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.Arith.Montgomery

theorem inverse_ok {p : Params} (hF : VFacts p) {S : Nat} {u : VCur} {σ s : State} (hp : vPre p S σ)
    {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {r : Nat} (hr : r<p.k)
    (hs : SC p S u σ h A' c0 q p.ℓ true r s)
    (hw : SmallPolyIs s.mem (pa s (wP p)) (scale montgomeryRInv (Diff p σ A' c0 r))) :
    WP isa (Impl.MlDsa.AArch64.Verify.Optimized.inverse (wP p)) s fun t=>
      SC p S u σ h A' c0 q p.ℓ true r t ∧
      PolyIs t.mem (pa t (wP p)) (Proof.MlDsa.Verify.wRow p (vPk p σ) (vSig p σ) A' (ntt c0) r) := by
  have L:=hs.vc.lay hF hp
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
  have rd : inB (vR p++vW p) (wP p) 1024=true := by vlayd
  have wr : inB (vW p) (wP p) 1024=true := by vlayd
  have held : InverseTable.Artifact s.mem (s.syms "VG_MLDSA_INV_FOLDED") := by
    intro j hj
    have eq (xs : List (BitVec 64)) (j : Nat) (hj : j<xs.length) : xs.getD j 0=xs[j]! := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some,getElem!_pos xs j hj]
    exact (hs.roots.inverse.held j hj).trans (eq _ _ (by rw [InverseTable.expandedWords_length];exact hj))
  have ready : Inverse.InverseSingleReady (wP p) s :=
    ⟨held,hs.roots.inverse.apart_write (L.inW wr),hw.1,
      Covers.cons hs.roots.inverse.readable (L.cR rd),L.cW wr⟩
  refine WP.mono_syms (Inverse.inverseSingleAt_ok L.s64 (ptr_ok (L.ptrBs rd)) ready)
    fun t ⟨hp',hv⟩ hy=>?_
  have hb : PPostB S s t [(wP p,1024)] := hp'.b
  refine ⟨hs.keep hF hp hs.pos hb (by scchks hF (Nat.le_of_lt hr)) hy
    (fun w hm=>by obtain rfl:=List.mem_singleton.mp hm;exact wr)
    (hp'.cs .x24 (by decide) (by decide)) (.inr (by vlayd)),?_⟩
  rw [hb.pa (L.ptrBs rd)]
  rw [hw.2,inv_cancel] at hv
  exact hv

end VG.Proof.MlDsa.AArch64.Verify.Optimized

end

end

-- separate module: keeps cached-row contracts independent of the private verification composition that consumes them.

@[expose] public section

/-! ## VerifyCopy -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen VG.Proof.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.Optimized

/-- The rows of the public matrix key at `x21`. -/
abbrev PublicCache (p : Params) (S : Nat) (σ s : State) : Prop :=
  ReadCache (MatrixOk p (VG.Proof.MlDsa.Verify.vRho (vPk p σ))) (p.k * (p.ℓ + 1)) S
    (rowF p (fun r => VG.Proof.MlDsa.Verify.t1Hat (vPk p σ) r)
      (Sign.aF maxBounds.rejNTT (VG.Proof.MlDsa.Verify.vRho (vPk p σ)))) s

theorem rowP_addr {p : Params} (s : State) (r j : Nat) :
    pa s (Impl.MlDsa.AArch64.PreparedKey.rowP p r 0) + BitVec.ofNat 64 (1024 * j) =
      pa s (.x21, 1024 * ((p.ℓ + 1) * r + j)) := by
  have he : 1024 * ((p.ℓ + 1) * r + j) = 1024 * ((p.ℓ + 1) * r + 0) + 1024 * j := by omega_using []
  simp only [pa, he, BitVec.ofNat_add, BitVec.add_assoc]

theorem rowMem_key {p : Params} (hF : VFacts p) {S r : Nat} {σ s : State} (hr : r < p.k)
    (L : Lay S (vR p) (vW p) s) (cache : PublicCache p S σ s) :
    Verify.Optimized.RowMem p (Impl.MlDsa.AArch64.PreparedKey.rowP p r 0) s := by
  have wo : inB (vW p) (wP p) 1024 = true := by
    have hk := hF.k; have hl := hF.l; have hkl := hF.kl; have hsc := hF.scr; vlayd
  have hi : (p.ℓ + 1) * r + (p.ℓ + 1) ≤ p.k * (p.ℓ + 1) := rowIdx_lt hr (Nat.lt_succ_self _)
  have small := cache.small
  have hle : 1024 * ((p.ℓ + 1) * r + 0) + 1024 * (p.ℓ + 1) ≤ 1024 * (p.k * (p.ℓ + 1)) := by omega_using [hi]
  have hsub : Region.Sub ⟨pa s (Impl.MlDsa.AArch64.PreparedKey.rowP p r 0), 1024 * (p.ℓ + 1)⟩
      ⟨s.gpr .x21, 1024 * (p.k * (p.ℓ + 1))⟩ := Offset.sub_base _ hle
  refine ⟨show Reg.x21 ∈ keptRegs by decide, ?_, ((cache.apart_write (L.inW wo)).sub_left hsub).symm,
    Covers.one (inRegions_sub (cache.readable _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩) hle
      (by omega_using [small, hle]))⟩
  · have hf := cache.fit
    have := BitVec.toNat_add (s.gpr .x21) (BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r + 0)))
    have hm := Nat.mod_le ((s.gpr .x21).toNat + (BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r + 0))).toNat) (2 ^ 64)
    have ho : (BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r + 0))).toNat ≤ 1024 * ((p.ℓ + 1) * r + 0) := Nat.mod_le _ _
    change (s.gpr .x21 + BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r + 0))).toNat + _ ≤ _
    rw [this]
    omega_using [hf, hm, ho, hle]

theorem rowAt_key {p : Params} {S r : Nat} {u : Verify.Optimized.VCur} {σ s : State} (hr : r < p.k)
    {h : List (Vector Bool n)} {A : Nat → Nat → Poly} {c0 : Poly} {q : Bool}
    (hs : Verify.Optimized.SC p S u σ h A c0 q p.ℓ true r s) (h1 : σ.gpr .x22 ≠ 0)
    (cache : PublicCache p S σ s) :
    Verify.Optimized.RowAt p σ A r s.mem (pa s (Impl.MlDsa.AArch64.PreparedKey.rowP p r 0)) := by
  constructor
  · have hv := cache.values _ (rowIdx_lt hr (Nat.succ_pos _))
    rw [rowF_zero] at hv
    exact LazyPolyIs.of_canonical hv
  · intro j hj
    have hv := cache.values _ (rowIdx_lt hr (Nat.succ_lt_succ hj))
    rw [rowP_addr]
    rw [rowF_succ p _ _ r hj, ← hs.key h1 r hr j hj] at hv
    exact hv

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## VerifyKeyRow -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen VG.Proof.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.Optimized

theorem keyRow_optimized
    {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p)
    {u : Verify.Optimized.VCur} {σ s : State} (hp : vPre p S σ) {h : List (Vector Bool n)} {A : Nat → Nat → Poly}
    {c0 : Poly} {q : Bool} {i r : Nat} (hr : r < p.k) (hi : i < 3) (hri : r = u.b + i)
    (hs : Verify.Optimized.SC p S u σ h A c0 q p.ℓ true r s)
    (he : σ.gpr .x22 = 0 → p.ℓ * r + p.ℓ ≤ u.e)
    (cache : s.gpr .x22 ≠ 0 → PublicCache p S σ s) :
    WP isa (Impl.MlDsa.AArch64.PreparedKey.Verify.keyRow P p i r) s fun t =>
      Verify.Optimized.SC p S u σ h A c0 q p.ℓ true r t ∧
      SmallPolyIs t.mem (pa t (wP p)) (Arith.Montgomery.scale montgomeryRInv (Verify.Optimized.Diff p σ A c0 r)) := by
  have hx := hs.vc.top.cs .x22 (by decide)
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.keyRow
  refine WP.ite (M := isa) (s.gpr .x22 != 0) rfl (fun hn => ?_) (fun hn => ?_)
  · have hn := bne_iff_ne.mp hn
    have hc := cache hn
    exact Verify.Optimized.dotAt_ok hF hp hr hs (rowMem_key hF hr (hs.vc.lay hF hp) hc)
      (rowAt_key hr hs (by rwa [← hx]) hc)
  · have hn : σ.gpr .x22 = 0 := by rw [← hx]; simpa using hn
    refine WP.seq (WP.mono (Verify.Optimized.unpack_ok hP hF hp hr hi hri hn hs) fun t ⟨ht, hv⟩ => ?_)
    refine WP.seq (WP.mono (Verify.Optimized.nttT_ok hF hp hr hi hri hn ht hv) fun t ⟨ht, hv⟩ => ?_)
    exact Verify.Optimized.dotAt_ok hF hp hr ht (Verify.Optimized.rowMem_sampled hF hi (ht.vc.layF hF hp hn))
      (ht.rowAt hr hri hn (he hn) hv)

theorem row_optimized
    {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p)
    {u : Verify.Optimized.VCur} {σ s : State} (hp : vPre p S σ) {h : List (Vector Bool n)} {A : Nat → Nat → Poly}
    {c0 : Poly} {q : Bool} {i r : Nat} (hr : r < p.k) (hi : i < 3) (hri : r = u.b + i)
    (hrow : 16 * (Impl.MlDsa.AArch64.PreparedKey.Verify.row P p i r).aarch64Depth ≤ S)
    (hs : Verify.Optimized.SC p S u σ h A c0 q p.ℓ true r s)
    (he : σ.gpr .x22 = 0 → p.ℓ * r + p.ℓ ≤ u.e)
    (cache : s.gpr .x22 ≠ 0 → PublicCache p S σ s) :
    WP isa (Impl.MlDsa.AArch64.PreparedKey.Verify.row P p i r) s fun t =>
      Verify.Optimized.SC p S u σ h A c0 q p.ℓ true (r + 1) t ∧
      (t.gpr .x22 ≠ 0 → PublicCache p S σ t) := by
  have main : WP isa (Impl.MlDsa.AArch64.PreparedKey.Verify.row P p i r) s
      (Verify.Optimized.SC p S u σ h A c0 q p.ℓ true (r + 1)) := by
    unfold Impl.MlDsa.AArch64.PreparedKey.Verify.row
    refine WP.seq (WP.mono (keyRow_optimized hP hF hp hr hi hri hs he cache) fun t ⟨ht, hw⟩ => ?_)
    refine WP.seq (WP.mono (Verify.Optimized.inverse_ok hF hp hr ht hw)
      fun t ⟨ht, hw⟩ => ?_)
    exact Verify.Optimized.hintPack_ok hF hp hr ht hw
  exact WP.optionalCache main cache hrow hP.s64
    (fun t ht => (ht.vc.top.cs .x21 (by decide)).trans (hs.vc.top.cs .x21 (by decide)).symm)
    (fun t ht => (ht.vc.top.cs .x22 (by decide)).trans (hs.vc.top.cs .x22 (by decide)).symm)

/-- The verification core, with the static root tables of its transforms. -/
def verifyCoreK (p : Params) : Contract isa where
  pre s := vPre p 80 s ∧ Sign.StaticRoots 80 s ∧
    (s.gpr .x22 ≠ 0 → PublicCache p 80 s s)
  post := (verifyContract p abi 80).post
  pub x y := vPub p 80 x y ∧
    (x.syms "VG_MLDSA_NTT_EXPANDED" = y.syms "VG_MLDSA_NTT_EXPANDED" ∧
      x.syms "VG_MLDSA_INV_FOLDED" = y.syms "VG_MLDSA_INV_FOLDED") ∧ SameIn [.x21, .x22] x y

end VG.Proof.MlDsa.AArch64.PreparedKey
