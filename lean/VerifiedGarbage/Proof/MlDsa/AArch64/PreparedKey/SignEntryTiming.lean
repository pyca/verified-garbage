module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Common
public import VerifiedGarbage.Impl.MlDsa.AArch64.Call
public import VerifiedGarbage.Impl.MlDsa.AArch64.Message
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.CachedVerify
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.MatrixMask
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Sign
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Verify
public import VerifiedGarbage.Impl.MlDsa.AArch64.Verify.Optimized
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Base
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Lay
public import VerifiedGarbage.Proof.MlDsa.AArch64.Message.Depth
public import VerifiedGarbage.Proof.MlDsa.AArch64.Message.Layout
public import VerifiedGarbage.Proof.MlDsa.AArch64.Message.OptimizedPre
public import VerifiedGarbage.Proof.MlDsa.AArch64.Message.VerifyCall
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BallResident
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseRun
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTraversal
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Traversal
public import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.Entry
public import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.FrameTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.SignRest
public import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.VerifyKeyRow
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.CachedVerified
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Inst
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Inv
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedDecodeTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedMasks
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedLoopEndTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedPairedSignTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedSat
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedSignTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedRoots
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedRootsTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseLCT
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRoots
public import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Compute
public import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Final
public import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Samp
public import VerifiedGarbage.Proof.MlDsa.PreparedKeyContract
public import VerifiedGarbage.Proof.MlDsa.Sign.Iter
public import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
public import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Lit
public import VerifiedGarbage.Spec.MlDsa
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.Prims
import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Copy
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.Depth
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.Framework.AArch64.StackScratch
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Blocks
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Blocks
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Call3
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Inst
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp3
import VerifiedGarbage.Proof.MlDsa.AArch64.Message.Hash
import VerifiedGarbage.Proof.MlDsa.AArch64.Message.HashMu
import VerifiedGarbage.Proof.MlDsa.AArch64.Message.SignCorrect
import VerifiedGarbage.Proof.MlDsa.AArch64.Message.VerifyCT
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.AddSubVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseSpecPre
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTableWords
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MatrixMask
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttCallTiming
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttCall
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttOutVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedTableMemory
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.RootedCachedVerifyCT
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.RootedCachedVerifyPre
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.RootedCachedVerifySat
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TableWords
import VerifiedGarbage.Proof.MlDsa.Local
import VerifiedGarbage.Proof.Sha3.AArch64.Link
import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.Verified
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCalls
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedArtifactDepth
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedRootsExec
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.SignCT
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRootsEntry
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRootsExecution
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRootsFrame
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Three
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Verified
import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Lay
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
import VerifiedGarbage.Proof.MlDsa.Verify.Final
import VerifiedGarbage.Proof.MlDsa.Verify.Mem
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.AArch64.Variant
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Base
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Frag
meta import VerifiedGarbage.TCB.Code
meta import VerifiedGarbage.TCB.AArch64.Isa

/-! ### `MlDsa.AArch64.Message.OptimizedVerifyRoots`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Message.OptimizedVerify
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign (StaticRoots signRootConsts)
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Impl.MlDsa.AArch64.Message
open Message.Optimized (rootRegions)

theorem verify_pre_extend {p : Params} {s : State}
    (h : (verifyContract p abi 80).pre (s.withRegions
      [⟨s.gpr .x0,p.pkLen⟩,⟨s.gpr .x1,64⟩,⟨s.gpr .x2,p.sigLen⟩] s.wr))
    (hr : StaticRoots 80 s)
    (hd : s.rd=[⟨s.gpr .x0,p.pkLen⟩,⟨s.gpr .x1,64⟩,⟨s.gpr .x2,p.sigLen⟩]++rootRegions s) :
    (verifyContract p (abi.withConsts signRootConsts) 80).pre s := by
  sig_pre [verifyContract,verifySig,abi,argRegs,List.range,List.range.loop] at h
  sig_pre [verifyContract,verifySig,abi,argRegs,Abi.withConsts,
    VG.Proof.MlDsa.AArch64.Sign.signRootConsts_eq,Abi.constRegions,Abi.constsHeld,
    TableConstants.staticNttWords_length,InverseTable.expandedWords_length,stackBelow,
    List.range,List.range.loop]
  obtain ⟨sp,wr,d1,d2,d3,k1,k2,k3,k4,n1,n2,n3,n4⟩ := h
  exact ⟨sp,by rw [hd]; rfl,hr.forward.held,hr.inverse.held,hr.forward.fit,hr.forward.writable,
    hr.forward.stack,hr.inverse.fit,hr.inverse.writable,hr.inverse.stack,hr.forward.aligned,hr.inverse.aligned,by rw [hd]; rfl,
    wr,d1,d2,d3,k1,k2,k3,k4,n1,n2,n3,n4⟩

end VG.Proof.MlDsa.AArch64.Message.OptimizedVerify

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign (Ok3 StaticRoots signRootConsts)
open VG.Proof.MlDsa.AArch64.Optimized

def baseSat (p : Params) : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x3000 | .x2 => 0x3200 | .x3 => 0x10000
    | _ => 0
  sp := 0x80000
  mem _ := 0
  rd := [⟨0x1000,p.pkLen⟩,⟨0x3000,64⟩,⟨0x3200,p.sigLen⟩]
  wr := [⟨0x10000,KeyGen.scrLen p⟩]

def verifySatWith (p : Params) (m : Mem) : State :=
  { baseSat p with
    mem := m
    syms := fun name=>if name="VG_MLDSA_NTT_EXPANDED" then 1048576 else 1052480
    rd := (baseSat p).rd++[⟨1048576,3904⟩,⟨1052480,3904⟩] }

theorem verifySatWith_roots (p : Params) (hp : Ok3 p) (m : Mem)
    (hf : ∀j<488,m.readW (1048576+BitVec.ofNat 64 (8*j)) 64=
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD j 0)
    (hi : ∀j<488,m.readW (1052480+BitVec.ofNat 64 (8*j)) 64=
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD j 0) :
    StaticRoots 80 (verifySatWith p m) := by
  -- The tables' addresses as numerals first: in a term that holds `p` and `m` the kernel adds
  -- 3904 to an address, and takes its remainder by 64, in unary.
  have ef : (verifySatWith p m).syms "VG_MLDSA_NTT_EXPANDED" = 1048576 := rfl
  have ei : (verifySatWith p m).syms "VG_MLDSA_INV_FOLDED" = 1052480 := rfl
  refine ⟨⟨hf,by rw [ef]; decide,?_,?_,?_,by rw [ef]; decide⟩,
    ⟨hi,by rw [ei]; decide,?_,?_,?_,by rw [ei]; decide⟩⟩
  · apply Covers.one
    exact ⟨⟨1048576,3904⟩,by simp [verifySatWith],Region.contains_self _ _⟩
  · rcases hp with rfl|rfl|rfl
    all_goals dsimp [verifySatWith,baseSat]
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
    all_goals exact Region.disjoint_of_sep (by decide +kernel)
  · exact Region.disjoint_of_sep (by dsimp [verifySatWith,baseSat]; decide)
  · apply Covers.one
    exact ⟨⟨1052480,3904⟩,by simp [verifySatWith],Region.contains_self _ _⟩
  · rcases hp with rfl|rfl|rfl
    all_goals dsimp [verifySatWith,baseSat]
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
    all_goals exact Region.disjoint_of_sep (by decide +kernel)
  · exact Region.disjoint_of_sep (by dsimp [verifySatWith,baseSat]; decide)

theorem verifySatWith_pre (p : Params) (hp : Ok3 p) (m : Mem)
    (hf : ∀j<488,m.readW (1048576+BitVec.ofNat 64 (8*j)) 64=
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD j 0)
    (hi : ∀j<488,m.readW (1052480+BitVec.ofNat 64 (8*j)) 64=
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD j 0) :
    (verifyContract p (abi.withConsts signRootConsts) 80).pre (verifySatWith p m) := by
  apply Message.OptimizedVerify.verify_pre_extend ?_ (verifySatWith_roots p hp m hf hi) rfl
  have hb : (verifyContract p abi 80).pre (baseSat p) := by
    rcases hp with rfl|rfl|rfl
    all_goals sig_sat_check [verifyContract,verifySig,abi,argRegs,baseSat,List.range,List.range.loop]
  sig_pre [verifyContract,verifySig,abi,argRegs,List.range,List.range.loop] at hb ⊢
  exact hb

end VG.Proof.MlDsa.AArch64.Verify.Optimized

end

/-! ## MlDsa.AArch64.Verify.OptimizedTimingBase -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa

def RootPair (p : Params) (S : Nat) (I : State → State → Prop) (x y : State) : Prop :=
  VR p S I x y ∧ Sign.RootSymbolsEq x y

theorem rootPair_progress {p : Params} {S : Nat} {I J : State → State → Prop} {c : Prog isa}
    (hw : ∀σ s,vPre p S σ → I σ s → WP isa c s (J σ))
    (ht : RelCT isa (RootPair p S I) c fun _ _=>True) :
    RelCT isa (RootPair p S I) c (RootPair p S J) := by
  intro x y tx ty u v hr ex ey
  obtain ⟨he,_⟩ := ht _ _ _ _ _ _ hr ex ey
  obtain ⟨⟨σ,τ,hσ,hτ,pub,ix,iy⟩,et⟩ := hr
  obtain ⟨_,u',eu,ju⟩ := hw σ x hσ ix
  obtain ⟨_,v',ev,jv⟩ := hw τ y hτ iy
  obtain ⟨_,rfl⟩ := Exec.det ex eu
  obtain ⟨_,rfl⟩ := Exec.det ey ev
  refine ⟨he,⟨σ,τ,hσ,hτ,pub,ju,jv⟩,?_⟩
  simpa only [Sign.RootSymbolsEq,VG.AArch64.Exec.syms eu,VG.AArch64.Exec.syms ev] using et

abbrev SCx (p : Params) (S j : Nat) (cn : Bool) (r : Nat) (σ s : State) : Prop :=
  ∃h A' c0 q, SC p S σ h A' c0 q j cn r s

end VG.Proof.MlDsa.AArch64.Verify.Optimized

end

/-! ### `MlDsa.AArch64.Verify.OptimizedSelected`, which only this module used -/

section

/-! ### `MlDsa.AArch64.Verify.OptimizedNtt`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.Verify.Optimized
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.KeyGen (ifp ifn)

theorem nttZ_ok {p : Params} (hF : VFacts p) {S : Nat} {σ s : State} (hp : vPre p S σ)
    {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {i : Nat} (hi : i<p.ℓ)
    (hs : SC p S σ h A' c0 q i false 0 s) :
    WP isa (forward (zP p i)) s (SC p S σ h A' c0 q (i+1) false 0) := by
  obtain L := hs.vc.lay hF hp
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
  obtain hz := hs.z i hi
  simp only [Stored,decide_eq_false_iff_not.mpr (Nat.lt_irrefl i),Bool.false_eq_true,↓reduceIte,
    ifn (Nat.lt_irrefl i)] at hz
  obtain hr : inB (vR p++vW p) (zP p i) 1024=true := by vlayd
  obtain hw : inB (vW p) (zP p i) 1024=true := by vlayd
  refine WP.mono_syms (Sign.positiveNttAt_layout L hr hw
    ⟨hs.roots.nttTableAt (L.inW hw),hs.roots.forward.readable⟩ hz.1)
    fun t ⟨hP,x',hv⟩ hy=>?_
  refine ⟨hs.vc.step hF hp hP (by unfold vcChk;vlay),
    hs.roots.step_layout L hP hy (fun w hm=>by obtain rfl:=List.mem_singleton.mp hm;exact hw),
    hs.hh,L.keepHint hP (by vlayd) hs.hint,hs.nok,hs.gd,
    fun r' hr' hl' c hc'=>L.keepPoly hP (by have := ar_lt hr' hc';vlay) (hs.a r' hr' hl' c hc'),
    fun i' hi'=>?_,L.keepPoly hP (by vlayd) hs.c,fun h=>absurd h Bool.false_ne_true,
    fun _ h=>absurd h (Nat.not_lt_zero _),x'.trans hs.x24⟩
  by_cases he : i'=i
  · subst i'
    simp only [Stored,decide_eq_true_eq.mpr (Nat.lt_succ_self i),↓reduceIte]
    rw [ifp (Nat.lt_succ_self i),hP.pa (show Reg.x26∈keptRegs by decide)]
    rw [hz.2] at hv
    exact hv
  · have hv' := stored_keep L hP (by vlayd) (hs.z i' hi')
    obtain hh : (i'<i+1)=(i'<i) := propext (by omega_using [he])
    simpa only [hh] using hv'

section
variable {p : Params} (hF : VFacts p) {S : Nat} {σ s : State} (hp : vPre p S σ)
  {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool}
  (hs : SC p S σ h A' c0 q p.ℓ false 0 s)
include hF hp hs

/-- A write to `NTT(-c)` before it is needed. -/
theorem SC.keepN {t : State} (hP : PPostB S s t [(nP p,1024)]) (hy : t.syms=s.syms)
    (h24 : t.gpr .x24=s.gpr .x24) : SC p S σ h A' c0 q p.ℓ false 0 t :=
  hs.keep₀ hF hp hP (SCChk₀.n hF) (fun h=>absurd h Bool.false_ne_true) hy
    (fun w hm=>by
      have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
      obtain rfl:=List.mem_singleton.mp hm;vlayd) h24

theorem zeroN_ok : WP isa (zeroN p) s fun t=>
    SC p S σ h A' c0 q p.ℓ false 0 t ∧ PolyIs t.mem (pa t (nP p)) zero := by
  have L := hs.vc.lay hF hp
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
  have hr : inB (vR p++vW p) (nP p) 1024=true := by vlayd
  have hw : inB (vW p) (nP p) 1024=true := by vlayd
  refine WP.mono_syms (Q:=fun t=>PPostB S s t [(nP p,1024)] ∧ t.gpr .x24=s.gpr .x24 ∧
      PolyIs t.mem (pa s (nP p)) zero) ?_ fun t ⟨hP,h24,hz⟩ hy=>
    ⟨hs.keepN hF hp hP hy h24,by rw [hP.pa (show Reg.x26∈keptRegs by decide)];exact hz⟩
  unfold zeroN
  refine WP.seq (Proof.MlKem.AArch64.wp_movz fun u o e=>Proof.MlKem.AArch64.wp_nil ?_)
  have P₁ : PPostB S s u [] := postB_of_keep o.keep (by decide) (by rw [o.mem];exact Frame.refl _ _)
  have h0 : (u.gpr .x0).setWidth 32=0 := by rw [e];rfl
  refine WP.mono (mask_ok (L.post P₁) hw hr (.inl h0)) fun t ⟨P₂,k,hc⟩=>?_
  refine ⟨P₁.trans P₂ (fun w hm=>by obtain rfl:=List.mem_singleton.mp hm;exact (show Reg.x26∈keptRegs by decide))
    (fun _ h=>absurd h List.not_mem_nil) (fun _ h=>h),(k.get .x24).trans (o.get .x24),?_⟩
  rw [←P₁.pa (show Reg.x26∈keptRegs by decide)]
  exact Proof.MlDsa.Verify.polyIs_zero fun i hi=>by
    rw [hc i hi,ifn (by rw [h0];decide)]

theorem subtract_ok (hz : PolyIs s.mem (pa s (nP p)) zero) :
    WP isa (subtract p) s fun t=>
      SC p S σ h A' c0 q p.ℓ false 0 t ∧ PolyIs t.mem (pa t (nP p)) (sub zero c0) := by
  have L := hs.vc.lay hF hp
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
  have hc : accChk (vR p) (vW p) (nP p) (cP p)=true := by unfold accChk;vlay
  have C : CalleeOk S (Impl.MlDsa.AArch64.Optimized.AddSub.code true) (subContract abi S) :=
    CalleeOk.of_verified L.s64 AddSub.sub_verified (Nat.zero_le _) (Nat.zero_le _) (by lit_decide)
  refine WP.mono_syms (accAt_ok (op:=sub) L.s64 C L hc hz.1 hs.c.1) fun t ⟨hP,h24,hv⟩ hy=>
    ⟨hs.keepN hF hp hP hy h24,?_⟩
  rw [hP.pa (show Reg.x26∈keptRegs by decide),←hs.c.2,←hz.2]
  exact hv

theorem nttN_ok (hz : PolyIs s.mem (pa s (nP p)) (sub zero c0)) :
    WP isa (forward (nP p)) s (SC p S σ h A' c0 q p.ℓ true 0) := by
  have L := hs.vc.lay hF hp
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
  have hr : inB (vR p++vW p) (nP p) 1024=true := by vlayd
  have hw : inB (vW p) (nP p) 1024=true := by vlayd
  refine WP.mono_syms (Sign.positiveNttAt_layout L hr hw
    ⟨hs.roots.nttTableAt (L.inW hw),hs.roots.forward.readable⟩ hz.1)
    fun t ⟨hP,h24,hv⟩ hy=>?_
  have H := hs.keepN hF hp hP hy h24
  refine ⟨H.vc,H.roots,H.hh,H.hint,H.nok,H.gd,H.a,H.z,H.c,fun _=>?_,H.rows,H.x24⟩
  rw [hz.2,Arith.Montgomery.ntt_neg] at hv
  rw [hP.pa (show Reg.x26∈keptRegs by decide)]
  exact hv

end

end VG.Proof.MlDsa.AArch64.Verify.Optimized

end

end

/-! ### `MlDsa.AArch64.Verify.OptimizedRowReady`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.Verify (wRow)
open VG.Proof.MlDsa.Arith.Montgomery
theorem inverse_ready {p : Params} (hF : VFacts p) {S : Nat} {σ s : State} (hp : vPre p S σ)
    {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {r : Nat} (_hr : r<p.k)
    (hs : SC p S σ h A' c0 q p.ℓ true r s)
    (hw : PolyIs s.mem (pa s (wP p)) (scale montgomeryRInv (Diff p σ A' c0 r))) :
    Inverse.InverseSingleReady (wP p) s := by
  have L:=hs.vc.lay hF hp
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
  obtain rd : inB (vR p++vW p) (wP p) 1024=true := by vlayd
  obtain wr : inB (vW p) (wP p) 1024=true := by vlayd
  obtain held : InverseTable.Artifact s.mem (s.syms "VG_MLDSA_INV_FOLDED") := by
    intro j hj
    have eq (xs : List (BitVec 64)) (j : Nat) (hj : j<xs.length) : xs.getD j 0=xs[j]! := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some,getElem!_pos xs j hj]
    exact (hs.roots.inverse.held j hj).trans (eq _ _ (by rw [InverseTable.expandedWords_length];exact hj))
  obtain ready : Inverse.InverseSingleReady (wP p) s :=
    ⟨held,hs.roots.inverse.apart_write (L.inW wr),hw.1,
      Covers.cons hs.roots.inverse.readable (L.cR rd),L.cW wr⟩
  exact ready

theorem hintPack_ready {p : Params} (hF : VFacts p) {S : Nat} {σ s : State} (hp : vPre p S σ)
    {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {r : Nat} (hr : r<p.k)
    (hs : SC p S σ h A' c0 q p.ℓ true r s)
    (hw : PolyIs s.mem (pa s (wP p)) (wRow p (vPk p σ) (vSig p σ) A' (ntt c0) r)) :
    UseHintPack.CallReady (rowP p r) (hP p r) (wP p) p.γ₂ s := by
  have L:=hs.vc.lay hF hp
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
  obtain hrow : w1Len p*r+w1Len p≤p.k*w1Len p := by
    rw [←Nat.mul_succ,Nat.mul_comm p.k];exact Nat.mul_le_mul_left _ hr
  have hkw:=hF.w1
  obtain ro : inB (vR p++vW p) (rowP p r) (w1Len p)=true := by
    rcases hF.wl with he|he <;> vlay [he]
  obtain ra : inB (vR p++vW p) (hP p r) 1024=true := by vlayd
  obtain rb : inB (vR p++vW p) (wP p) 1024=true := by vlayd
  obtain wo : inB (vW p) (rowP p r) (w1Len p)=true := by
    rcases hF.wl with he|he <;> vlay [he]
  have plen : UseHintPack.packLen p.γ₂=w1Len p := rfl
  obtain ready : UseHintPack.CallReady (rowP p r) (hP p r) (wP p) p.γ₂ s :=
    ⟨L.nwp ro,L.nwp ra,L.nwp rb,
      L.disj (by rw [plen];rcases hF.wl with he|he <;> vlay [he]),
      L.disj (by rw [plen];rcases hF.wl with he|he <;> vlay [he]),
      Round.isG_of_mem hF.g2.1,hw.1,hintRow_pa p s r ▸ Proof.MlDsa.Verify.hint_le hs.hint hr,
      Covers.cons (L.cR ra) (Covers.cons (L.cR rb) (L.cR ro)),L.cW wo⟩
  exact ready

end VG.Proof.MlDsa.AArch64.Verify.Optimized

end

end

/-! ### `MlDsa.AArch64.Verify.OptimizedFinish`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
variable {keccak : VG.Proof.Sha3.AArch64.Permutation}
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.Call (Ptr sc Arg glue callAt setB and24 seqR movV lea)
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt Bounds minBounds rejNTTPoly sampleInBall simpleBitPack verifyMu normRq normR)
open VG.Proof.MlDsa (polyAt Reduced PolyIs HintIs)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.KeyGen (ifp ifn)
open VG.Proof.MlDsa.Verify (w1Row aSeed)

/-- Final digest while preserving the optimized representation invariant. -/
abbrev SCH (p : Params) (S : Nat) (σ s : State) : Prop :=
  ∃ h A' c0 q, SC p S σ h A' c0 q p.ℓ true p.k s ∧
    bytesAt s.mem (pa s (sc oCT)) p.ctildeLen=Spec.MlDsa.H (vMu σ ++ w1Enc p σ h A' c0) p.ctildeLen

theorem rows_bytes {S : Nat} {p : Params} {σ : State} {h : List (Vector Bool Spec.MlDsa.n)} {A' : Nat → Nat → Poly} {c0 : Poly}
    {q : Bool} {s : State} (hs : SC p S σ h A' c0 q p.ℓ true p.k s) :
    Proof.MlKem.AArch64.pbytes s ⟨.x26, oP (p.k * p.ℓ + 0), p.k * w1Len p⟩ = w1Enc p σ h A' c0 := by
  show bytesAt s.mem (s.gpr .x26 + BitVec.ofNat 64 (oP (p.k * p.ℓ + 0))) (p.k * w1Len p) = _
  rw [show p.k * w1Len p = w1Len p * p.k from Nat.mul_comm _ _, Proof.MlDsa.KeyGen.bytesAt_pieces]
  exact flatMap_congr' fun r hr => hs.rows r (List.mem_range.mp hr)

theorem hash_vpiece {S : Nat} (hstk : 64 ≤ S) (hSl : S < 2 ^ 64) {p : Params} (hF : VFacts p) :
    VPiece p S (SCx p S p.ℓ true p.k) (SCH p S) ((shake256With keccak.callee) (hIns p) [⟨.x26, oCT, p.ctildeLen⟩]) := by
  refine ⟨fun σ s hp ⟨h, A', c0, q, hs⟩ => ?_, vrel_of (Q := VTwo p S) (hash_taint hF.mem fun x y h => h.bases)
    fun _ _ _ _ p₁ p₂ pub ⟨_, _, _, _, h₁⟩ ⟨_, _, _, _, h₂⟩ => vc_two hF p₁ p₂ pub h₁.vc h₂.vc⟩
  obtain L := hs.vc.lay hF hp
  refine WP.mono_syms (shake_ok hstk hSl L (by simp) (hash_chk hF)) fun s' ⟨hP', x', ho⟩ hy => ⟨h, A', c0, q, ?_, ?_⟩
  · exact hs.keep hF hp hP' (by scchks hF (Nat.le_refl _)) hy (by
      intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl
      all_goals have := hF.ct.2;have := hF.scr;have := hF.k;have := hF.l;have := hF.kl
      all_goals vlay) x'
  · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at ho
    rw [hP'.pa (show Reg.x26 ∈ keptRegs by decide), ho, rows_bytes hs]
    refine congrArg (Spec.MlDsa.H · p.ctildeLen) (congrArg (· ++ _) ?_)
    show bytesAt s.mem (s.gpr .x26 + BitVec.ofNat 64 oMV) 64 = _
    exact hs.vc.mu

/-! ## The comparison -/

theorem cmp_vpiece {S : Nat} {p : Params} (hF : VFacts p) :
    VPiece p S (SCH p S) (VFin p) (cmpAnd (sc oCT) (.x27, 0) p.ctildeLen) := by
  refine ⟨fun σ s hp ⟨h, A', c0, q, hs, hH⟩ => ?_, vrel_of (Q := VTwo p S) (cmp_taint hF.mem fun x y h => h.bases)
    fun _ _ _ _ p₁ p₂ pub ⟨_, _, _, _, h₁, _⟩ ⟨_, _, _, _, h₂, _⟩ => vc_two hF p₁ p₂ pub h₁.vc h₂.vc⟩
  obtain L := hs.vc.lay hF hp
  have := hF.ct.2; have := hF.sig; have := hF.scr; have := hF.k; have := hF.l; have := hF.kl
  refine WP.mono (cmpAnd_ok L (by omega_arith) (by omega_arith) (by vlayd) (by vlayd)) fun s' ⟨hP', x'⟩ => ⟨?_, ?_⟩
  · exact hs.vc.step hF hp hP' (by unfold vcChk; vlayd)
  · rw [hH, ctOf_eq hF hs.vc, hs.x24] at x'
    obtain e : s'.gpr .x24 = flag (q = true ∧ Spec.MlDsa.H (vMu σ ++ w1Enc p σ h A' c0) p.ctildeLen = ctOf p σ) := by
      rw [x', and_flag (P := q = true)
        (Q := Spec.MlDsa.H (vMu σ ++ w1Enc p σ h A' c0) p.ctildeLen = ctOf p σ) _ (by split <;> rfl)]
    obtain ⟨hA1, hA0⟩ := hs.gd
    cases q with
    | false =>
      refine .inr ⟨by rw [e]; exact ifn (fun h => Bool.false_ne_true h.1) _ _, ?_⟩
      rcases hA0 rfl with ⟨r, hr, c, hc, hn'⟩ | hn'
      · show verifyMu p minBounds _ _ _ ≠ some true
        rw [Proof.MlDsa.Verify.verifyMu_rej_none minBounds _ _ hs.hh hr hc hn']; nofun
      · show verifyMu p minBounds _ _ _ ≠ some true
        rw [Proof.MlDsa.Verify.verifyMu_ball_none minBounds _ _ hs.hh (Option.map_eq_none_iff.mp hn')]; nofun
    | true =>
      obtain ⟨hA, hB⟩ := hA1 rfl
      obtain ⟨nA, hnA⟩ := Proof.MlDsa.Verify.common_bound (P := fun r n => ∀ c < p.ℓ,
          rejNTTPoly n (aSeed (vPk p σ) r c) = some (A' r c))
        (fun _ _ _ hle h c hc => Proof.MlDsa.Verify.rejNTTPoly_mono hle (h c hc)) p.k fun r hr =>
          Proof.MlDsa.Verify.common_bound (P := fun c n => rejNTTPoly n (aSeed (vPk p σ) r c) = some (A' r c))
            (fun _ _ _ hle h => Proof.MlDsa.Verify.rejNTTPoly_mono hle h) p.ℓ fun c hc =>
              let ⟨b, hb⟩ := hA r hr c hc; ⟨b.rejNTT, hb⟩
      obtain ⟨bB, hbB⟩ := hB
      obtain ⟨cc, hcc, hcc'⟩ := Option.map_eq_some_iff.mp hbB
      have hl : h.length = p.k := hs.hint.1
      obtain ev := Proof.MlDsa.Verify.verifyMu_rows p ⟨0, 0, nA, bB.ball⟩ (vPk p σ) (vMu σ) (vSig p σ) hs.hh hl hnA
        hcc
      rw [decide_eq_true ((Proof.MlDsa.Verify.normR_vZ_iff hF.g1.2.1 p hF.g1.1 _).mpr hs.nok), hcc', Bool.true_and,
        ← hF.g2.2] at ev
      by_cases hE : Spec.MlDsa.H (vMu σ ++ w1Enc p σ h A' c0) p.ctildeLen = ctOf p σ
      · exact .inl ⟨by rw [e]; exact ifp (show true = true ∧ _ from ⟨rfl, hE⟩) _ _, ⟨_, ev.trans (congrArg some (beq_iff_eq.mpr hE.symm))⟩⟩
      · exact .inr ⟨by rw [e]; exact ifn (fun h : true = true ∧ _ => hE h.2) _ _,
          false_ne (ev.trans (congrArg some (beq_eq_false_iff_ne.mpr (Ne.symm hE))))⟩

/-- Final hashing and comparison use no transformed z/c representation. -/
theorem finish_vpiece {S : Nat} (hstk : 64 ≤ S) (hS : S<2^64) {p : Params} (hF : VFacts p) :
    VPiece p S (SCx p S p.ℓ true p.k) (VFin p)
      (.seq (shake256With keccak.callee (hIns p) [⟨.x26,oCT,p.ctildeLen⟩])
        (cmpAnd (sc oCT) (.x27,0) p.ctildeLen)) :=
  (hash_vpiece hstk hS hF).seq (cmp_vpiece hF)

end VG.Proof.MlDsa.AArch64.Verify.Optimized

end

end

section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
variable {keccak : VG.Proof.Sha3.AArch64.Permutation}
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.Call (Ptr sc Arg glue callAt setB and24 seqR movV lea)
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Spec.MlDsa (Params)

/-- The final phase preserves public table addresses even though its semantic
postcondition no longer needs table contents. -/
theorem finish_rootPair {S : Nat} (hstk : 64 ≤ S) (hS : S<2^64) {p : Params} (hF : VFacts p) :
    RelCT isa (RootPair p S (SCx p S p.ℓ true p.k))
      (.seq (shake256With keccak.callee (hIns p) [⟨.x26,oCT,p.ctildeLen⟩])
        (cmpAnd (sc oCT) (.x27,0) p.ctildeLen))
      (RootPair p S (VFin p)) := by
  obtain h := finish_vpiece (keccak:=keccak) hstk hS hF
  exact rootPair_progress h.ok (RelCT.mono h.tr (fun _ _ h=>h.1) (fun _ _ _=>trivial))

end VG.Proof.MlDsa.AArch64.Verify.Optimized

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Verify/OptimizedNttTiming.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.Verify.Optimized
open VG.Proof.MlDsa.AArch64.KeyGen VG.Proof.MlDsa.AArch64.Optimized
open VG.Impl.MlDsa.AArch64.Call (Ptr)

theorem forward_ready {p : Params} (hF : VFacts p) {S : Nat} {σ s : State}
    (hp : vPre p S σ) {a : Ptr} (hc : VC p σ s) (roots : Sign.StaticRoots S s)
    (hr : inB (vR p++vW p) a 1024=true) (hw : inB (vW p) a 1024=true)
    (red : Reduced s.mem (pa s a)) : NttCallReady a s := by
  obtain L := hc.lay hF hp
  exact ⟨L.nwp hr,roots.nttTableAt (L.inW hw),red,
    Covers.cons roots.forward.readable (L.cR hr),L.cW hw⟩

theorem nttZ_tr {p : Params} (hF : VFacts p) {S i : Nat} (hi : i<p.ℓ) :
    RelCT isa (RootPair p S (SCx p S i false 0)) (forward (zP p i))
      (RootPair p S (SCx p S (i+1) false 0)) := by
  refine rootPair_progress (fun σ s hp ⟨h,A,c,q,hs⟩=>
    WP.mono (nttZ_ok hF hp hi hs) fun _ ht=>⟨h,A,c,q,ht⟩) ?_
  unfold forward
  apply positiveNttAt_tr (S := S) (ptr_ok (show Reg.x26∈keptRegs from by decide))
  intro x y hh
  obtain ⟨⟨σ,τ,hσ,hτ,pub,⟨h,A,c,q,hx⟩,⟨h',A',c',q',hy⟩⟩,et⟩ := hh
  obtain H := vc_two hF hσ hτ pub hx.vc hy.vc
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
  obtain hr : inB (vR p++vW p) (zP p i) 1024=true := by vlayd
  obtain hw : inB (vW p) (zP p i) 1024=true := by vlayd
  have red {σ s : State} {h A c q} (hs : SC p S σ h A c q i false 0 s) :
      Reduced s.mem (pa s (zP p i)) := by
    have hz:=hs.z i hi
    simp only [Stored,decide_eq_false_iff_not.mpr (Nat.lt_irrefl i),Bool.false_eq_true,↓reduceIte] at hz
    exact hz.1
  exact ⟨forward_ready hF hσ hx.vc hx.roots hr hw (red hx),
    forward_ready hF hτ hy.vc hy.roots hr hw (red hy),
    H.same.pa (show Reg.x26∈bases from by decide),H.same.2,et.1⟩

/-- `nP` holds `f` of the challenge's polynomial. -/
abbrev NegI (p : Params) (S : Nat) (f : Poly → Poly) (σ s : State) : Prop :=
  ∃h A c q,SC p S σ h A c q p.ℓ false 0 s ∧ PolyIs s.mem (pa s (nP p)) (f c)

theorem zeroN_taint : ∀ j < 80, (taint.check (AArch64.Taint.ofRegs [.x26])
    (.seq (.block [.movz .x .x0 0 0]) (mask (VG.Impl.MlDsa.AArch64.Call.sc (oP j))))
    (VG.Taint.hintOf taint (AArch64.Taint.ofRegs [.x26])
      (.seq (.block [.movz .x .x0 0 0]) (mask (VG.Impl.MlDsa.AArch64.Call.sc 0))))).isSome = true := by
  decide +kernel

theorem negC_tr {p : Params} (hF : VFacts p) {S : Nat} (hS : S<2^64) :
    RelCT isa (RootPair p S (SCx p S p.ℓ false 0)) (negC p)
      (RootPair p S (SCx p S p.ℓ true 0)) := by
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
  refine RelCT.seq (R:=RootPair p S (NegI p S fun _=>zero)) ?_
    (RelCT.seq (R:=RootPair p S (NegI p S fun c=>sub zero c)) ?_ ?_)
  · refine rootPair_progress (fun σ s hp ⟨h,A,c,q,hs⟩=>
      WP.mono (zeroN_ok hF hp hs) fun _ ht=>⟨h,A,c,q,ht⟩) ?_
    refine taintRel [.x26] (fun x y hh=>?_) (zeroN_taint (p.k*p.ℓ+(1+p.k)) (by omega_using [hk,hl,hkl]))
    obtain ⟨⟨σ,τ,hσ,hτ,pub,⟨h,A,c,q,hx⟩,⟨h',A',c',q',hy⟩⟩,_⟩ := hh
    exact (vc_two hF hσ hτ pub hx.vc hy.vc).x26
  · refine rootPair_progress (fun σ s hp ⟨h,A,c,q,hs,hz⟩=>
      WP.mono (subtract_ok hF hp hs hz) fun _ ht=>⟨h,A,c,q,ht⟩) ?_
    have hc : accChk (vR p) (vW p) (nP p) (cP p)=true := by unfold accChk;vlay
    have C : CalleeOk S (Impl.MlDsa.AArch64.Optimized.AddSub.code true) (subContract abi S) :=
      CalleeOk.of_verified hS AddSub.sub_verified (Nat.zero_le _) (Nat.zero_le _) (by lit_decide)
    apply accAt_tr (op:=sub) C (vOk p) hc
    intro x y hh
    obtain ⟨⟨σ,τ,hσ,hτ,pub,⟨h,A,c,q,hx,zx⟩,⟨h',A',c',q',hy,zy⟩⟩,_⟩:=hh
    have H:=vc_two hF hσ hτ pub hx.vc hy.vc
    exact ⟨H.lx,H.ly,⟨zx.1,hx.c.1⟩,⟨zy.1,hy.c.1⟩,H.same⟩
  · refine rootPair_progress (fun σ s hp ⟨h,A,c,q,hs,hz⟩=>
      WP.mono (nttN_ok hF hp hs hz) fun _ ht=>⟨h,A,c,q,ht⟩) ?_
    unfold forward
    apply positiveNttAt_tr (S := S) (ptr_ok (show Reg.x26∈keptRegs from by decide))
    intro x y hh
    obtain ⟨⟨σ,τ,hσ,hτ,pub,⟨h,A,c,q,hx,zx⟩,⟨h',A',c',q',hy,zy⟩⟩,et⟩ := hh
    have H := vc_two hF hσ hτ pub hx.vc hy.vc
    have hr : inB (vR p++vW p) (nP p) 1024=true := by vlayd
    have hw : inB (vW p) (nP p) 1024=true := by vlayd
    exact ⟨forward_ready hF hσ hx.vc hx.roots hr hw zx.1,
      forward_ready hF hτ hy.vc hy.roots hr hw zy.1,
      H.same.pa (show Reg.x26∈bases from by decide),H.same.2,et.1⟩
end VG.Proof.MlDsa.AArch64.Verify.Optimized
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Verify/OptimizedRowState.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.Optimized VG.Proof.MlDsa.Arith.Montgomery

abbrev RowData (p : Params) (σ : State) (A : Nat→Nat→Poly) (c : Poly) (r stage : Nat) (s : State) : Prop :=
  match stage with
  | 0 => PolyIs s.mem (pa s (tP p r)) (rU p σ r)
  | 1 => PosPolyIs s.mem (pa s (tP p r)) (Proof.MlDsa.Verify.t1Hat (vPk p σ) r)
  | 2 => PolyIs s.mem (pa s (wP p)) (scale montgomeryRInv (Diff p σ A c r))
  | _ => PolyIs s.mem (pa s (wP p)) (Proof.MlDsa.Verify.wRow p (vPk p σ) (vSig p σ) A (ntt c) r)

abbrev RowI (p : Params) (S r stage : Nat) (σ s : State) : Prop :=
  ∃h A c q,SC p S σ h A c q p.ℓ true r s ∧ RowData p σ A c r stage s

end VG.Proof.MlDsa.AArch64.Verify.Optimized
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Verify/OptimizedPiece.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Call

structure Piece (p : Params) (S : Nat) (I J : State → State → Prop) (c : Prog isa) : Prop where
  ok : ∀ σ s, vPre p S σ → I σ s → WP isa c s (J σ)
  tr : RelCT isa (RootPair p S I) c fun _ _ => True

theorem Piece.of_vpiece {p : Params} {S : Nat} {I J : State→State→Prop} {c : Prog isa}
    (h : VPiece p S I J c) : Piece p S I J c :=
  ⟨h.ok, h.tr.mono (fun _ _ h=>h.1) (fun _ _ h=>h)⟩

end VG.Proof.MlDsa.AArch64.Verify.Optimized
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Verify/OptimizedSamplesRoots.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Proof.MlDsa.AArch64.Sign (StaticRoots)
open VG.Proof.MlDsa.AArch64.Verify.Optimized (RootPair rootPair_progress)

/-- A bounded phase retains the immutable transform roots without making
any sampled coefficients or SHAKE states public. -/
theorem rooted_piece {p : Params} {S : Nat} {I J : State→State→Prop} {c : Prog isa}
    (h : VPiece p S I J c) (hd : 16*c.aarch64Depth≤S) (hS : S<2^64) :
    VPiece p S (fun σ s=>I σ s ∧ StaticRoots S s) (fun σ s=>J σ s ∧ StaticRoots S s) c := by
  refine ⟨fun σ s hp hs=>hs.2.phase hd hS (h.ok σ s hp hs.1),?_⟩
  exact RelCT.mono h.tr
    (fun _ _ ⟨σ,τ,hσ,hτ,pub,ix,iy⟩=>⟨σ,τ,hσ,hτ,pub,ix.1,iy.1⟩)
    (fun _ _ _=>trivial)

end VG.Proof.MlDsa.AArch64.Verify.Optimized
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Verify/OptimizedVectors.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.Call (seqR)
open VG.Proof.MlDsa.AArch64.KeyGen

theorem vb_sc {p : Params} {S : Nat} {σ s : State} (h : VB p σ s) (ht : Sign.StaticRoots S s) :
    SCx p S 0 false 0 σ s := by
  obtain ⟨hh,A,c,q,hs⟩:=Verify.vb_sc h
  refine ⟨hh,A,c,q,hs.vc,ht,hs.hh,hs.hint,hs.nok,hs.gd,fun r' hr' _=>hs.a r' hr',?_,hs.c,
    fun h=>absurd h Bool.false_ne_true,hs.rows,hs.x24⟩
  intro i hi
  simpa only [Stored,Nat.not_lt_zero,decide_false,Bool.false_eq_true,↓reduceIte] using hs.z i hi

theorem nttZ_vector_ok {p : Params} (hF : VFacts p) {S : Nat} {σ s : State} (hp : vPre p S σ)
    (hs : SCx p S 0 false 0 σ s) :
    WP isa (seqR (fun i=>Impl.MlDsa.AArch64.Verify.Optimized.forward (zP p i)) 0 p.ℓ) s
      (SCx p S p.ℓ false 0 σ) := by
  simpa only [Nat.zero_add] using seqR_ok (I:=fun i=>SCx p S i false 0 σ) p.ℓ 0
    (fun i _ hi s ⟨h,A,c,q,hs⟩=>WP.mono (nttZ_ok hF hp (by omega) hs)
      fun t ht=>⟨h,A,c,q,ht⟩) s hs

theorem nttZ_vector_tr {p : Params} (hF : VFacts p) {S : Nat} :
    RelCT isa (RootPair p S (SCx p S 0 false 0))
      (seqR (fun i=>Impl.MlDsa.AArch64.Verify.Optimized.forward (zP p i)) 0 p.ℓ)
      (RootPair p S (SCx p S p.ℓ false 0)) := by
  simpa only [Nat.zero_add] using seqR_tr (Q:=fun i=>RootPair p S (SCx p S i false 0)) p.ℓ 0 fun i _ hi=>nttZ_tr hF (by omega)

end VG.Proof.MlDsa.AArch64.Verify.Optimized
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Optimized/InverseSingleCallTiming.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg callAt)
open VG.Impl.MlDsa.AArch64.Optimized.Inverse

theorem inverseSingleAt_tr {S : Nat} {nm : String} {f : Ptr}
    (hf : (Arg.ptr f).Ok) {Q : State → State → Prop}
    (hQ : ∀x y,Q x y → InverseSingleReady f x ∧ InverseSingleReady f y ∧
      pa x f=pa y f ∧ x.sp=y.sp ∧
      x.syms "VG_MLDSA_INV_FOLDED"=y.syms "VG_MLDSA_INV_FOLDED") :
    RelCT isa Q (callAt nm staticCode (inverseSingleArgs f)) fun _ _=>True := by
  refine callAtSyms_tr (inverseSingle_callee S) (inverseSingleArgs_ok hf) (by simp)
    fun x y x1 y1 hp h1 h2 hy1 hy2=>?_
  obtain ⟨rx,ry,ef,esp,et⟩ := hQ x y hp
  refine ⟨[tableRegion (x.syms "VG_MLDSA_INV_FOLDED")],[outputRegion (pa x f)],
    inverseSingle_pre rx h1 hy1,?_,?_,rx.readable,rx.writable,?_,?_⟩
  · rw [ef,et]; exact inverseSingle_pre ry h2 hy2
  · change x1.callEntry.gpr .x0=y1.callEntry.gpr .x0 ∧ x1.sp=y1.sp ∧
      x1.syms "VG_MLDSA_INV_FOLDED"=y1.syms "VG_MLDSA_INV_FOLDED"
    rw [show x1.callEntry.gpr .x0=x1.gpr .x0 from rfl,show y1.callEntry.gpr .x0=y1.gpr .x0 from rfl,Args.r0 h1,Args.r0 h2,
      Args.sp h1,Args.sp h2,hy1,hy2]
    exact ⟨ef,esp,et⟩
  · rw [ef,et]; exact ry.readable
  · rw [ef]; exact ry.writable
end VG.Proof.MlDsa.AArch64.Optimized.Inverse
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Verify/OptimizedRowArithmeticTiming.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen VG.Proof.MlDsa.AArch64.Optimized

theorem inverse_tr {p : Params} (hF : VFacts p) {S r : Nat} (hr : r<p.k) :
    RelCT isa (RootPair p S (RowI p S r 2)) (Impl.MlDsa.AArch64.Verify.Optimized.inverse (wP p))
      (RootPair p S (RowI p S r 3)) := by
  refine rootPair_progress (fun σ s hp ⟨h,A,c,q,hs,hw⟩=>
    WP.mono (inverse_ok hF hp hr hs hw) fun _ hv=>⟨h,A,c,q,hv⟩) ?_
  unfold Impl.MlDsa.AArch64.Verify.Optimized.inverse
  apply Inverse.inverseSingleAt_tr (S:=S) (ptr_ok (show Reg.x26∈keptRegs from by decide))
  intro x y hh
  obtain ⟨⟨σ,τ,hσ,hτ,pub,⟨h,A,c,q,hx,wx⟩,⟨h',A',c',q',hy,wy⟩⟩,et⟩:=hh
  have H:=vc_two hF hσ hτ pub hx.vc hy.vc
  exact ⟨inverse_ready hF hσ hr hx wx,inverse_ready hF hτ hr hy wy,
    H.same.pa (show Reg.x26∈bases from by decide),H.same.2,et.2⟩
end VG.Proof.MlDsa.AArch64.Verify.Optimized
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Verify/OptimizedDotTiming.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.Verify (zHat dotAcc foldl_dot)

theorem dot_tr {p : Params} (hF : VFacts p) {S r : Nat} (hr : r<p.k) :
    RelCT isa (RootPair p S (RowI p S r 1)) (Impl.MlDsa.AArch64.Verify.Optimized.dot p r)
      (RootPair p S (RowI p S r 2)) := by
  refine rootPair_progress (fun σ s hp ⟨h,A,c,q,hs,ht⟩=>
    WP.mono (dot_ok hF hp hr hs ht) fun _ hv=>⟨h,A,c,q,hv⟩) ?_
  unfold Impl.MlDsa.AArch64.Verify.Optimized.dot
  apply MontDot.at_tr (S:=S) (dot_count hF) (ptr_ok (show Reg.x26∈keptRegs from by decide))
    (ptr_ok (show Reg.x26∈keptRegs from by decide)) (ptr_ok (show Reg.x26∈keptRegs from by decide))
  intro x y hh
  obtain ⟨⟨σ,τ,hσ,hτ,pub,⟨h,A,c,q,hx,tx⟩,⟨h',A',c',q',hy,ty⟩⟩,_⟩ := hh
  have H:=vc_two hF hσ hτ pub hx.vc hy.vc
  exact ⟨dot_ready hF hσ hr hx tx,dot_ready hF hτ hr hy ty,
    H.same.pa (show Reg.x26∈bases from by decide),H.same.pa (show Reg.x26∈bases from by decide),
    H.same.pa (show Reg.x26∈bases from by decide),H.same.2⟩
end VG.Proof.MlDsa.AArch64.Verify.Optimized
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Verify/OptimizedRowStartTiming.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen VG.Proof.MlDsa.AArch64.Optimized

theorem unpack_tr {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p)
    {r : Nat} (hr : r<p.k) :
    RelCT isa (RootPair p S (SCx p S p.ℓ true r)) (unpackT1At P (.x25,32+320*r) (tP p r))
      (RootPair p S (RowI p S r 0)) := by
  refine rootPair_progress (fun σ s hp ⟨h,A,c,q,hs⟩=>
    WP.mono (unpack_ok hP hF hp hr hs) fun _ ht=>⟨h,A,c,q,ht⟩) ?_
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr;have hpk:=hF.pk
  obtain hc : rwChk (vR p) (vW p) (.x25,32+320*r) 320 (tP p r) 1024=true := by
    have hrow:=row_le hr;unfold rwChk;vlay
  apply t1At_tr hP.unpackT1 (vOk p) hc
  intro x y hh
  obtain ⟨⟨σ,τ,hσ,hτ,pub,⟨h,A,c,q,hx⟩,⟨h',A',c',q',hy⟩⟩,_⟩:=hh
  have H:=vc_two hF hσ hτ pub hx.vc hy.vc
  exact ⟨H.lx,H.ly,H.same⟩

theorem nttT_tr {p : Params} (hF : VFacts p) {S r : Nat} (hr : r<p.k) :
    RelCT isa (RootPair p S (RowI p S r 0)) (Impl.MlDsa.AArch64.Verify.Optimized.forward (tP p r))
      (RootPair p S (RowI p S r 1)) := by
  refine rootPair_progress (fun σ s hp ⟨h,A,c,q,hs,ht⟩=>
    WP.mono (nttT_ok hF hp hr hs ht) fun _ hv=>⟨h,A,c,q,hv⟩) ?_
  unfold Impl.MlDsa.AArch64.Verify.Optimized.forward
  apply positiveNttAt_tr (S:=S) (ptr_ok (show Reg.x26∈keptRegs from by decide))
  intro x y hh
  obtain ⟨⟨σ,τ,hσ,hτ,pub,⟨h,A,c,q,hx,tx⟩,⟨h',A',c',q',hy,ty⟩⟩,et⟩:=hh
  have H:=vc_two hF hσ hτ pub hx.vc hy.vc
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
  have hrow:=row_le hr
  obtain rd : inB (vR p++vW p) (tP p r) 1024=true := by vlayd
  obtain wr : inB (vW p) (tP p r) 1024=true := by vlayd
  exact ⟨forward_ready hF hσ hx.vc hx.roots rd wr tx.1,
    forward_ready hF hτ hy.vc hy.roots rd wr ty.1,
    H.same.pa (show Reg.x26∈bases from by decide),H.same.2,et.1⟩
end VG.Proof.MlDsa.AArch64.Verify.Optimized
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Verify/OptimizedRowTiming.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen VG.Proof.MlDsa.AArch64.Optimized

theorem hintPack_tr {p : Params} (hF : VFacts p) {S r : Nat} (hr : r<p.k) :
    RelCT isa (RootPair p S (RowI p S r 3)) (Impl.MlDsa.AArch64.Verify.Optimized.hintPack p r)
      (RootPair p S (SCx p S p.ℓ true (r+1))) := by
  refine rootPair_progress (fun σ s hp ⟨h,A,c,q,hs,hw⟩=>
    WP.mono (hintPack_ok hF hp hr hs hw) fun _ hv=>⟨h,A,c,q,hv⟩) ?_
  unfold Impl.MlDsa.AArch64.Verify.Optimized.hintPack
  apply UseHintPack.at_tr (S:=S) (Round.isG_of_mem hF.g2.1)
    (ptr_ok (show Reg.x26∈keptRegs from by decide))
    (ptr_ok (show Reg.x26∈keptRegs from by decide)) (ptr_ok (show Reg.x26∈keptRegs from by decide))
  intro x y hh
  obtain ⟨⟨σ,τ,hσ,hτ,pub,⟨h,A,c,q,hx,wx⟩,⟨h',A',c',q',hy,wy⟩⟩,_⟩:=hh
  have H:=vc_two hF hσ hτ pub hx.vc hy.vc
  exact ⟨hintPack_ready hF hσ hr hx wx,hintPack_ready hF hτ hr hy wy,
    H.same.pa (show Reg.x26∈bases from by decide),H.same.pa (show Reg.x26∈bases from by decide),
    H.same.pa (show Reg.x26∈bases from by decide),H.same.2⟩

end VG.Proof.MlDsa.AArch64.Verify.Optimized
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Verify/OptimizedBody.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.Call (seqR)
open VG.Proof.MlDsa.AArch64.KeyGen VG.Proof.MlDsa.AArch64.Message
open VG.Proof.MlDsa.KeyGen (ifn)
variable {keccak : Proof.Sha3.AArch64.Permutation}

theorem hint_depth {P : Prims} {S : Nat} (hP : PrimsOk P S) (p : Params) :
    16*(hint P p).aarch64Depth≤S := by
  obtain hh : DLe (S/16) P.hintUnpack := ⟨by have := hP.hintUnpack.fd; omega, hP.hintUnpack.nd⟩
  obtain hd : DLe (S/16) (hint P p) := by unfold hint;dle_tac
  have := hd.le;omega

theorem hint_noDit {P : Prims} {S : Nat} (hP : PrimsOk P S) (p : Params)  :
    (hint P p).all (fun i => !i.touchesDit) = true := by
  obtain hh : DLe (S/16) P.hintUnpack := ⟨by have := hP.hintUnpack.fd; omega, hP.hintUnpack.nd⟩
  obtain hd : DLe (S/16) (hint P p) := by unfold hint;dle_tac
  exact hd.nd

theorem zOne_depth {P : Prims} {S : Nat} (hP : PrimsOk P S) (p : Params) (i : Nat) :
    16*(zOne P p i).aarch64Depth≤S := by
  obtain hb : DLe (S/16) P.bitUnpack := ⟨by have := hP.bitUnpack.fd; omega, hP.bitUnpack.nd⟩
  obtain hn : DLe (S/16) P.normLt := ⟨by have := hP.normLt.fd; omega, hP.normLt.nd⟩
  obtain hd : DLe (S/16) (zOne P p i) := by unfold zOne;dle_tac
  have := hd.le;omega

theorem zOne_noDit {P : Prims} {S : Nat} (hP : PrimsOk P S) (p : Params) (i : Nat)  :
    (zOne P p i).all (fun i => !i.touchesDit) = true := by
  obtain hb : DLe (S/16) P.bitUnpack := ⟨by have := hP.bitUnpack.fd; omega, hP.bitUnpack.nd⟩
  obtain hn : DLe (S/16) P.normLt := ⟨by have := hP.normLt.fd; omega, hP.normLt.nd⟩
  obtain hd : DLe (S/16) (zOne P p i) := by unfold zOne;dle_tac
  exact hd.nd

end VG.Proof.MlDsa.AArch64.Verify.Optimized
end

end

/-! # Shared prepared-key verification proof composition -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen VG.Proof.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.Optimized

def CachedVRel (p : Params) (S : Nat) (I : State → State → Prop) (x y : State) : Prop :=
  Verify.Optimized.RootPair p S
    (fun σ s => I σ s ∧ (s.gpr .x22 ≠ 0 → PublicCache p S σ s)) x y ∧
    SameIn [.x21, .x22] x y

theorem cached_v_progress {p : Params} {S : Nat} {I J : State → State → Prop} {code : Prog isa}
    (hi : ∀ σ s, I σ s → VG.Proof.MlDsa.AArch64.KeyGen.Top σ s)
    (hj : ∀ σ s, J σ s → VG.Proof.MlDsa.AArch64.KeyGen.Top σ s)
    (hw : ∀ σ s, vPre p S σ → I σ s → (s.gpr .x22 ≠ 0 → PublicCache p S σ s) →
      WP isa code s fun t => J σ t ∧ (t.gpr .x22 ≠ 0 → PublicCache p S σ t))
    (ht : RelCT isa (CachedVRel p S I) code fun _ _ => True) :
    RelCT isa (CachedVRel p S I) code (CachedVRel p S J) := by
  intro x y tx ty u v h ex ey
  obtain trace := (ht _ _ _ _ _ _ h ex ey).1
  obtain ⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, roots⟩, hm⟩ := h
  obtain ⟨_, u', eu, hu⟩ := hw σ x ps hx.1 hx.2
  obtain ⟨_, v', ev, hv⟩ := hw τ y pt hy.1 hy.2
  obtain ⟨_, rfl⟩ := Exec.det ex eu
  obtain ⟨_, rfl⟩ := Exec.det ey ev
  refine ⟨trace, ⟨⟨σ, τ, ps, pt, pub, hu, hv⟩, ?_⟩, ?_⟩
  · simpa only [VG.Proof.MlDsa.AArch64.Sign.RootSymbolsEq,
      VG.AArch64.Exec.syms ex, VG.AArch64.Exec.syms ey] using roots
  · refine ⟨fun r hr => ?_, by rw [(hj _ _ hu.1).sp, (hj _ _ hv.1).sp,
      ← (hi _ _ hx.1).sp, ← (hi _ _ hy.1).sp, hm.2]⟩
    obtain hk : r ∈ VG.Proof.MlDsa.AArch64.KeyGen.untouched := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> decide
    rw [(hj _ _ hu.1).cs r hk, (hj _ _ hv.1).cs r hk,
      ← (hi _ _ hx.1).cs r hk, ← (hi _ _ hy.1).cs r hk, hm.1 r hr]

theorem cached_v_lift {p : Params} {S : Nat} {I J : State → State → Prop} {code : Prog isa}
    (hi : ∀ σ s, I σ s → VG.Proof.MlDsa.AArch64.KeyGen.Top σ s)
    (hj : ∀ σ s, J σ s → VG.Proof.MlDsa.AArch64.KeyGen.Top σ s)
    (hw : ∀ σ s, vPre p S σ → I σ s → WP isa code s (J σ))
    (ht : RelCT isa (Verify.Optimized.RootPair p S I) code fun _ _ => True)
    (hd : 16 * code.aarch64Depth ≤ S) (hS : S < 2 ^ 64) :
    RelCT isa (CachedVRel p S I) code (CachedVRel p S J) := by
  apply cached_v_progress hi hj
  · intro σ s hp hs hc
    exact WP.optionalCache (hw σ s hp hs) hc hd hS
      (fun t ht => ((hj _ _ ht).cs .x21 (by decide)).trans ((hi _ _ hs).cs .x21 (by decide)).symm)
      (fun t ht => ((hj _ _ ht).cs .x22 (by decide)).trans ((hi _ _ hs).cs .x22 (by decide)).symm)
  · refine RelCT.mono ht ?_ (fun _ _ h => h)
    rintro x y ⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, roots⟩, _⟩
    exact ⟨⟨σ, τ, ps, pt, pub, hx.1, hy.1⟩, roots⟩

theorem optimized_row_top {p : Params} {S r stage : Nat} {σ s : State}
    (h : Verify.Optimized.RowI p S r stage σ s) : VG.Proof.MlDsa.AArch64.KeyGen.Top σ s := by
  obtain ⟨_, _, _, _, h, _⟩ := h
  exact h.vc.top

theorem optimized_sc_top {p : Params} {S j r : Nat} {cn : Bool} {σ s : State}
    (h : Verify.Optimized.SCx p S j cn r σ s) : VG.Proof.MlDsa.AArch64.KeyGen.Top σ s := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact h.vc.top

theorem keyRow_optimized_tr
    {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p)
    {r : Nat} (hr : r < p.k)
    (hd : 16 * (Impl.MlDsa.AArch64.PreparedKey.Verify.keyRow P p r).aarch64Depth ≤ S) :
    RelCT isa (CachedVRel p S (Verify.Optimized.SCx p S p.ℓ true r))
      (Impl.MlDsa.AArch64.PreparedKey.Verify.keyRow P p r)
      (CachedVRel p S (Verify.Optimized.RowI p S r 1)) := by
  refine cached_v_progress (fun _ _ h => optimized_sc_top h) (fun _ _ h => optimized_row_top h) ?_ ?_
  · intro σ s hp hs cache
    obtain ⟨h, A, c0, q, state⟩ := hs
    obtain main := WP.mono (keyRow_optimized hP hF hp hr state cache)
      fun t ht => (show Verify.Optimized.RowI p S r 1 σ t from ⟨h, A, c0, q, ht⟩)
    exact WP.optionalCache main cache hd hP.s64
      (fun t ht => ((optimized_row_top ht).cs .x21 (by decide)).trans (state.vc.top.cs .x21 (by decide)).symm)
      (fun t ht => ((optimized_row_top ht).cs .x22 (by decide)).trans (state.vc.top.cs .x22 (by decide)).symm)
  · unfold Impl.MlDsa.AArch64.PreparedKey.Verify.keyRow
    refine RelCT.ite ?_ ?_ ?_
    · intro x y h
      change some (x.gpr .x22 != 0) = some (y.gpr .x22 != 0)
      rw [h.2.1 .x22 (by simp)]
    · apply RelCT.mono (copy_cache_tr _ _) ?_ (fun _ _ _ => trivial)
      rintro x y ⟨⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, _⟩, hm⟩, _⟩
      obtain ⟨_, _, _, _, ix⟩ := hx.1
      obtain ⟨_, _, _, _, iy⟩ := hy.1
      obtain layout := vc_two hF ps pt pub ix.vc iy.vc
      refine ⟨fun r hr => ?_, layout.same.2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hm.1 .x21 (by simp)
      · exact layout.same.1 .x26 (by decide)
    · have old := RelCT.seq (Verify.Optimized.unpack_tr hP hF hr) (Verify.Optimized.nttT_tr hF hr)
      apply RelCT.mono old ?_
        (fun _ _ _ => trivial)
      rintro x y ⟨⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, roots⟩, _⟩, _⟩
      exact ⟨⟨σ, τ, ps, pt, pub, hx.1, hy.1⟩, roots⟩

theorem row_optimized_tr
    {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p)
    {r : Nat} (hr : r < p.k)
    (hkey : 16 * (Impl.MlDsa.AArch64.PreparedKey.Verify.keyRow P p r).aarch64Depth ≤ S)
    (hrow : 16 * (Impl.MlDsa.AArch64.PreparedKey.Verify.row P p r).aarch64Depth ≤ S) :
    RelCT isa (CachedVRel p S (Verify.Optimized.SCx p S p.ℓ true r))
      (Impl.MlDsa.AArch64.PreparedKey.Verify.row P p r)
      (CachedVRel p S (Verify.Optimized.SCx p S p.ℓ true (r + 1))) := by
  refine cached_v_progress (fun _ _ h => optimized_sc_top h) (fun _ _ h => optimized_sc_top h) ?_ ?_
  · intro σ s hp hs cache
    obtain ⟨h, A, c0, q, state⟩ := hs
    exact WP.mono (row_optimized hP hF hp hr hrow state cache)
      fun t ht => ⟨⟨h, A, c0, q, ht.1⟩, ht.2⟩
  · unfold Impl.MlDsa.AArch64.PreparedKey.Verify.row
    refine RelCT.seq (keyRow_optimized_tr hP hF hr hkey) ?_
    refine RelCT.mono (RelCT.seq (Verify.Optimized.dot_tr (S := S) hF hr)
      (RelCT.seq (Verify.Optimized.inverse_tr hF hr) (Verify.Optimized.hintPack_tr hF hr)))
      ?_ (fun _ _ _ => trivial)
    rintro x y ⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, roots⟩, _⟩
    exact ⟨⟨σ, τ, ps, pt, pub, hx.1, hy.1⟩, roots⟩

theorem forward_dle (a : Impl.MlDsa.AArch64.Call.Ptr) :
    Message.DLe 5 (Impl.MlDsa.AArch64.Verify.Optimized.forward a) := by
  obtain hp := Message.DLe.of_fd (VG.Proof.MlDsa.AArch64.Optimized.positiveNtt_callee 16).fd
    (VG.Proof.MlDsa.AArch64.Optimized.positiveNtt_callee 16).nd
  unfold Impl.MlDsa.AArch64.Verify.Optimized.forward
  dle_tac

theorem negC_dle (p : Params) : Message.DLe 5 (Impl.MlDsa.AArch64.Verify.Optimized.negC p) := by
  obtain hf := forward_dle (nP p)
  obtain hm := Message.DLe.mask (d := 1)
  obtain hminus : Message.DLe 5 (Impl.MlDsa.AArch64.Optimized.AddSub.code true) := by
    unfold Impl.MlDsa.AArch64.Optimized.AddSub.code
    dle_tac
  unfold Impl.MlDsa.AArch64.Verify.Optimized.negC
  dle_tac

theorem keyRow_dle {P : Prims}
    (hP : PrimsOk P 80) (p : Params) (r : Nat) :
    Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Verify.keyRow P p r) := by
  obtain hc : Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.copy (tP p r) (.x21, 1024 * r) 1024) := by
    unfold Impl.MlDsa.AArch64.PreparedKey.copy
    split <;> dle_tac
  obtain hu := Message.DLe.of_fd hP.unpackT1.fd hP.unpackT1.nd
  obtain hf := forward_dle (tP p r)
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.keyRow
  dle_tac

theorem row_dle {P : Prims}
    (hP : PrimsOk P 80) (p : Params) (r : Nat) :
    Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Verify.row P p r) := by
  obtain hk := keyRow_dle hP p r
  obtain hinv := Message.DLe.of_fd (VG.Proof.MlDsa.AArch64.Optimized.Inverse.inverseSingle_callee 16).fd
    (VG.Proof.MlDsa.AArch64.Optimized.Inverse.inverseSingle_callee 16).nd
  obtain hdot : Message.DLe 5 (Impl.MlDsa.AArch64.Optimized.MontDot.dot (p.ℓ+1)) := by
    unfold Impl.MlDsa.AArch64.Optimized.MontDot.dot
    dle_tac
  obtain hpack : Message.DLe 5 Impl.MlDsa.AArch64.Optimized.W1.useHintPack := by
    unfold Impl.MlDsa.AArch64.Optimized.W1.useHintPack
      Impl.MlDsa.AArch64.Round.zext Impl.MlDsa.AArch64.Round.onGamma
      Impl.MlDsa.AArch64.Optimized.W1.code
    dle_tac
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.row
  dle_tac

structure CachePiece (p : Params) (S : Nat) (I J : State → State → Prop) (code : Prog isa) : Prop where
  ok : ∀ σ s, vPre p S σ → I σ s → (s.gpr .x22 ≠ 0 → PublicCache p S σ s) →
    WP isa code s fun t => J σ t ∧ (t.gpr .x22 ≠ 0 → PublicCache p S σ t)
  tr : RelCT isa (CachedVRel p S I) code (CachedVRel p S J)

theorem CachePiece.seq {p : Params} {S : Nat} {I J K : State → State → Prop} {a b : Prog isa}
    (ha : CachePiece p S I J a) (hb : CachePiece p S J K b) : CachePiece p S I K (.seq a b) :=
  ⟨fun σ s hp hs hc => WP.seq (WP.mono (ha.ok σ s hp hs hc)
    fun t ht => hb.ok σ t hp ht.1 ht.2), RelCT.seq ha.tr hb.tr⟩

theorem CachePiece.of_old {p : Params} {S : Nat} {I J : State → State → Prop} {code : Prog isa}
    (hi : ∀ σ s, I σ s → VG.Proof.MlDsa.AArch64.KeyGen.Top σ s)
    (hj : ∀ σ s, J σ s → VG.Proof.MlDsa.AArch64.KeyGen.Top σ s)
    (hw : ∀ σ s, vPre p S σ → I σ s → WP isa code s (J σ))
    (ht : RelCT isa (Verify.Optimized.RootPair p S I) code fun _ _ => True)
    (hd : 16 * code.aarch64Depth ≤ S) (hS : S < 2 ^ 64) : CachePiece p S I J code :=
  ⟨fun σ s hp hs hc => WP.optionalCache (hw σ s hp hs) hc hd hS
    (fun t ht => ((hj _ _ ht).cs .x21 (by decide)).trans ((hi _ _ hs).cs .x21 (by decide)).symm)
    (fun t ht => ((hj _ _ ht).cs .x22 (by decide)).trans ((hi _ _ hs).cs .x22 (by decide)).symm),
    cached_v_lift hi hj hw ht hd hS⟩

theorem CachePiece.mono {p : Params} {S : Nat} {I J I' J' : State → State → Prop} {code : Prog isa}
    (h : CachePiece p S I J code)
    (hi : ∀ σ s, I' σ s → I σ s) (hj : ∀ σ s, J σ s → J' σ s) : CachePiece p S I' J' code := by
  refine ⟨fun σ s hp hs hc => WP.mono (h.ok σ s hp (hi σ s hs) hc)
    (fun t ht => ⟨hj σ t ht.1, ht.2⟩), RelCT.mono h.tr ?_ ?_⟩
  · rintro x y ⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, roots⟩, hm⟩
    exact ⟨⟨⟨σ, τ, ps, pt, pub, ⟨hi _ _ hx.1, hx.2⟩, ⟨hi _ _ hy.1, hy.2⟩⟩, roots⟩, hm⟩
  · rintro x y ⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, roots⟩, hm⟩
    exact ⟨⟨⟨σ, τ, ps, pt, pub, ⟨hj _ _ hx.1, hx.2⟩, ⟨hj _ _ hy.1, hy.2⟩⟩, roots⟩, hm⟩

theorem CachePiece.seqR {p : Params} {S : Nat} {f : Nat → Prog isa}
    {I : Nat → State → State → Prop} :
    ∀ n a, (∀ k, a ≤ k → k < a + n → CachePiece p S (I k) (I (k + 1)) (f k)) →
      CachePiece p S (I a) (I (a + n)) (Impl.MlDsa.AArch64.Call.seqR f a n)
  | 0, a, _ => by
    simp only [Impl.MlDsa.AArch64.Call.seqR, Nat.add_zero]
    exact ⟨fun _ _ _ hs hc => WP.block_nil ⟨hs, hc⟩, RelCT.block_nil (fun _ _ h => h)⟩
  | n + 1, a, h => by
    obtain tail := CachePiece.seqR n (a + 1) (fun k h1 h2 => h k (by omega) (by omega))
    rw [show a + 1 + n = a + (n + 1) by omega] at tail
    exact (h a (Nat.le_refl _) (by omega)).seq tail

theorem dle_first {a b : Prog isa} (h : Message.DLe 5 (.seq a b)) : Message.DLe 5 a :=
  ⟨(Nat.max_le.mp h.le).1, by have := h.nd; simp only [Code.all, Bool.and_eq_true] at this; exact this.1⟩

theorem depth16 {code : Prog isa} (h : Message.DLe 5 code) : 16 * code.aarch64Depth ≤ 80 := by
  simpa using Nat.mul_le_mul_left 16 h.le

theorem finish_dle (v : Proof.Sha3.AArch64.Permutation) (p : Params) :
    Message.DLe 5 (.seq (shake256With v.callee (hIns p) [⟨.x26, oCT, p.ctildeLen⟩])
      (cmpAnd (Impl.MlDsa.AArch64.Call.sc oCT) (.x27, 0) p.ctildeLen)) := by
  obtain ⟨ha, hp, hs⟩ := Message.keccak_dle v
  dle_tac

theorem compute_optimized_piece (v : Proof.Sha3.AArch64.Permutation)
    {P : Prims} (hP : PrimsOk P 80) {p : Params} (hF : VFacts p) :
    CachePiece p 80 (fun σ s => VB p σ s ∧ Sign.StaticRoots 80 s) (VFin p)
      (Impl.MlDsa.AArch64.PreparedKey.Verify.compute v.callee P p) := by
  have hf := forward_dle
  obtain hvec := Message.DLe.seqR (fun i => hf (zP p i)) 0 p.ℓ
  have hneg : Message.DLe 5 (Impl.MlDsa.AArch64.Verify.Optimized.negC p) := negC_dle p
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.compute
  refine CachePiece.seq (J := Verify.Optimized.SCx p 80 p.ℓ false 0) ?_
    (CachePiece.seq (J := Verify.Optimized.SCx p 80 p.ℓ true 0) ?_
      (CachePiece.seq (J := Verify.Optimized.SCx p 80 p.ℓ true p.k) ?_ ?_))
  · apply CachePiece.of_old (fun _ _ h => h.1.vz.vc.top) (fun _ _ h => optimized_sc_top h)
      (fun σ s hp hs => Verify.Optimized.nttZ_vector_ok hF hp (Verify.Optimized.vb_sc hs.1 hs.2))
      ?_ (depth16 hvec) (by decide)
    exact RelCT.mono (Verify.Optimized.nttZ_vector_tr hF)
      (fun _ _ ⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, roots⟩ =>
        ⟨⟨σ, τ, ps, pt, pub, Verify.Optimized.vb_sc hx.1 hx.2,
          Verify.Optimized.vb_sc hy.1 hy.2⟩, roots⟩) (fun _ _ _ => trivial)
  · apply CachePiece.of_old (fun _ _ h => optimized_sc_top h) (fun _ _ h => optimized_sc_top h)
      (fun σ s hp ⟨h, A, c0, q, state⟩ => WP.seq (WP.mono (Verify.Optimized.zeroN_ok hF hp state)
        fun _ h₁ => WP.seq (WP.mono (Verify.Optimized.subtract_ok hF hp h₁.1 h₁.2) fun _ h₂ =>
          WP.mono (Verify.Optimized.nttN_ok hF hp h₂.1 h₂.2) fun t ht => ⟨h, A, c0, q, ht⟩)))
      (RelCT.mono (Verify.Optimized.negC_tr hF (by decide)) (fun _ _ h => h) (fun _ _ _ => trivial))
      (depth16 hneg) (by decide)
  · simpa only [Nat.zero_add] using CachePiece.seqR (I := fun r => Verify.Optimized.SCx p 80 p.ℓ true r)
      p.k 0 (fun r _ hr => (show CachePiece p 80
        (Verify.Optimized.SCx p 80 p.ℓ true r) (Verify.Optimized.SCx p 80 p.ℓ true (r + 1))
        (Impl.MlDsa.AArch64.PreparedKey.Verify.row P p r) from
        ⟨fun σ s hp ⟨h, A, c0, q, state⟩ cache => WP.mono
          (row_optimized hP hF hp (by omega)
            (depth16 (row_dle hP p r)) state cache)
          (fun t ht => ⟨⟨h, A, c0, q, ht.1⟩, ht.2⟩),
          row_optimized_tr hP hF (by omega)
            (depth16 (keyRow_dle hP p r)) (depth16 (row_dle hP p r))⟩))
  · exact CachePiece.of_old (fun _ _ h => optimized_sc_top h) (fun _ _ h => h.1.top)
      (Verify.Optimized.finish_vpiece (keccak := v) (by decide) (by decide) hF).ok
      (RelCT.mono (Verify.Optimized.finish_rootPair (keccak := v) (by decide) (by decide) hF)
        (fun _ _ h => h) (fun _ _ _ => trivial)) (depth16 (finish_dle v p)) (by decide)
theorem CachePiece.ifOk {p : Params} {S : Nat} {I J : State → State → Prop} {code : Prog isa}
    {T : State → Prop} [DecidablePred T]
    (hi : ∀ σ s, I σ s → VG.Proof.MlDsa.AArch64.KeyGen.Top σ s)
    (hj : ∀ σ s, J σ s → VG.Proof.MlDsa.AArch64.KeyGen.Top σ s)
    (hx : ∀ σ s, vPre p S σ → I σ s → s.gpr .x24 = if T σ then 1 else 0)
    (hT : ∀ σ τ, vPre p S σ → vPre p S τ → vPub p S σ τ → (T σ ↔ T τ))
    (ht : CachePiece p S (fun σ s => I σ s ∧ T σ) J code)
    (he : ∀ σ s, vPre p S σ → I σ s → ¬ T σ → J σ s) :
    CachePiece p S I J (Impl.MlDsa.AArch64.KeyGen.ifOk code) := by
  have ev (σ s : State) (hp : vPre p S σ) (hs : I σ s) :
      isa.eval (.nonzero .x .x24) s = some (decide (T σ)) := by
    change some (s.gpr .x24 != 0) = some (decide (T σ))
    rw [hx σ s hp hs]
    by_cases h : T σ <;> simp [h]
  obtain hw : ∀ σ s, vPre p S σ → I σ s → (s.gpr .x22 ≠ 0 → PublicCache p S σ s) →
      WP isa (Impl.MlDsa.AArch64.KeyGen.ifOk code) s fun t => J σ t ∧ (t.gpr .x22 ≠ 0 → PublicCache p S σ t) := by
    intro σ s hp hs hc
    unfold Impl.MlDsa.AArch64.KeyGen.ifOk
    exact WP.ite (decide (T σ)) (ev σ s hp hs)
      (fun hb => ht.ok σ s hp ⟨hs, of_decide_eq_true hb⟩ hc)
      (fun hb => WP.block_nil ⟨he σ s hp hs (of_decide_eq_false hb), hc⟩)
  refine ⟨hw, cached_v_progress hi hj hw ?_⟩
  unfold Impl.MlDsa.AArch64.KeyGen.ifOk
  refine RelCT.ite ?_ ?_ (RelCT.block_nil (fun _ _ _ => trivial))
  · rintro x y ⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, roots⟩, hm⟩
    rw [ev σ x ps hx.1, ev τ y pt hy.1, decide_eq_decide.mpr (hT σ τ ps pt pub)]
  · refine RelCT.mono ht.tr ?_ (fun _ _ _ => trivial)
    rintro x y ⟨⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, roots⟩, hm⟩, hflag⟩
    rw [ev σ x ps hx.1] at hflag
    obtain tx : T σ := of_decide_eq_true (Option.some.inj hflag)
    obtain ty : T τ := (hT σ τ ps pt pub).mp tx
    exact ⟨⟨⟨σ, τ, ps, pt, pub, ⟨⟨hx.1, tx⟩, hx.2⟩, ⟨⟨hy.1, ty⟩, hy.2⟩⟩, roots⟩, hm⟩

theorem CachePiece.of_piece {p : Params} {I J : State → State → Prop} {code : Prog isa}
    (hi : ∀ σ s, I σ s → VG.Proof.MlDsa.AArch64.KeyGen.Top σ s)
    (hj : ∀ σ s, J σ s → VG.Proof.MlDsa.AArch64.KeyGen.Top σ s)
    (h : Verify.Optimized.Piece p 80 I J code) (hd : 16 * code.aarch64Depth ≤ 80) :
    CachePiece p 80 I J code := CachePiece.of_old hi hj h.ok h.tr hd (by decide)

theorem samples_dle {P : Prims} (hP : PrimsOk P 80) (p : Params) :
    Message.DLe 5 (Impl.MlDsa.AArch64.Verify.samples P p) := by
  obtain hr := Message.DLe.of_fd hP.rejNtt.fd hP.rejNtt.nd
  obtain hr4 := Message.DLe.of_fd hP.rej3.fd hP.rej3.nd
  obtain hb := Message.DLe.of_fd hP.ball.fd hP.ball.nd
  unfold Impl.MlDsa.AArch64.Verify.samples
  dle_tac

/-- The samples, with the root tables kept. -/
theorem samples_piece {P : Prims} (hP : PrimsOk P 80) {p : Params} (hF : VFacts p) :
    CachePiece p 80 (fun σ s => (Z0 p p.ℓ σ s ∧ normOk p σ p.ℓ) ∧ Sign.StaticRoots 80 s)
      (fun σ s => VB p σ s ∧ Sign.StaticRoots 80 s)
      (Impl.MlDsa.AArch64.Verify.samples P p) :=
  CachePiece.of_piece (fun _ _ h => h.1.1.1.vc.top)
    (fun _ _ h => h.1.vz.vc.top) (Verify.Optimized.Piece.of_vpiece
      (Optimized.rooted_piece (Verify.samples_vpiece hP hF) (depth16 (samples_dle hP p)) hP.s64))
    (depth16 (samples_dle hP p))

theorem body_piece (v : Proof.Sha3.AArch64.Permutation)
    {P : Prims} (hP : PrimsOk P 80) {p : Params} (hF : VFacts p) :
    CachePiece p 80 (fun σ s => (VC p σ s ∧ s.gpr .x24 = 1) ∧ Sign.StaticRoots 80 s)
      (VFin p) (Impl.MlDsa.AArch64.PreparedKey.Verify.body v.callee P p) := by
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.body
  refine CachePiece.seq (CachePiece.of_piece (fun _ _ h => h.1.1.top)
    (fun _ _ h => h.1.1.top) (Verify.Optimized.Piece.of_vpiece
      (Optimized.rooted_piece (Verify.hint_vpiece hP hF)
        (Verify.Optimized.hint_depth hP p) hP.s64)) (Verify.Optimized.hint_depth hP p))
    (CachePiece.ifOk (T := fun σ => (hintOf p σ).isSome = true)
      (fun _ _ h => h.1.1.top) (fun _ _ h => h.1.top) (fun _ _ _ h => h.1.2.1)
      (fun _ _ _ _ pub => by rw [hintOf, hintOf, (vPub_eq pub).2.2.2.1]) ?_ ?_)
  · refine CachePiece.seq (J := fun σ s => Z0 p p.ℓ σ s ∧ Sign.StaticRoots 80 s) ?_
      (CachePiece.ifOk (T := fun σ => normOk p σ p.ℓ)
        (fun _ _ h => h.1.1.vc.top) (fun _ _ h => h.1.top)
        (fun _ _ _ h => h.1.2)
        (fun _ _ _ _ pub => by simp only [normOk, zOf, (vPub_eq pub).2.2.2.1]) ?_ ?_)
    · refine CachePiece.mono (CachePiece.seqR
        (I := fun j σ s => Z0 p j σ s ∧ Sign.StaticRoots 80 s) p.ℓ 0
        (fun j _ hj => CachePiece.of_piece (fun _ _ h => h.1.1.vc.top)
          (fun _ _ h => h.1.1.vc.top) (Verify.Optimized.Piece.of_vpiece
            (Optimized.rooted_piece (Verify.zOne_vpiece hP hF (by omega))
              (Verify.Optimized.zOne_depth hP p j) hP.s64)) (Verify.Optimized.zOne_depth hP p j))) ?_ ?_
      · intro σ s ⟨⟨⟨hv, hx, hH⟩, roots⟩, ht⟩
        refine ⟨⟨⟨hv, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩, ?_⟩, roots⟩
        · obtain ⟨hh, e⟩ := Option.isSome_iff_exists.mp ht
          exact ⟨hh, e, hH hh e⟩
        · rw [hx]
          exact flag_congr (iff_of_true ht (Verify.normOk_zero p σ))
      · intro _ _ h; simpa only [Nat.zero_add] using h
    · refine CachePiece.mono ((samples_piece hP hF).seq (compute_optimized_piece v hP hF)) ?_
        (fun _ _ h => h)
      intro _ _ ⟨⟨hz, roots⟩, hn⟩
      exact ⟨⟨hz, hn⟩, roots⟩
    · intro σ s _ ⟨h, _⟩ hn
      refine ⟨h.1.vc, .inr ⟨by rw [h.2]; exact VG.Proof.MlDsa.KeyGen.ifn hn _ _, ?_⟩⟩
      obtain ⟨hh, e, _⟩ := h.1.hint
      exact Proof.MlDsa.Verify.verifyMu_norm minBounds _ _ e
        (by rw [Proof.MlDsa.Verify.normR_vZ_iff hF.g1.2.1 p hF.g1.1]; exact hn)
  · intro σ s _ ⟨h, _⟩ hn
    refine ⟨h.1, .inr ⟨by rw [h.2.1]; exact VG.Proof.MlDsa.KeyGen.ifn hn _ _, ?_⟩⟩
    show verifyMu p minBounds _ _ _ ≠ some true
    rw [Proof.MlDsa.Verify.verifyMu_hint_none minBounds _ _ (Option.not_isSome_iff_eq_none.mp hn)]
    nofun

public theorem verify_core_correct (v : Proof.Sha3.AArch64.Permutation) {p : Params} (hp3 : Sign.Ok3 p)
    (σ : State) (hpre : (verifyCoreK p).pre σ) :
    ∃ tr t, Exec isa (Impl.MlDsa.AArch64.PreparedKey.Verify.core v.callee (primsWith v.callee) p) σ tr t ∧
      abiPreserved σ t ∧ (verifyCoreK p).post σ t := by
  obtain hP := KeyGen.prims_okWith (keccak := v)
  obtain hF := vfacts hp3
  have hp := hpre.1
  have cache := hpre.2.2
  obtain main : WP isa (Impl.MlDsa.AArch64.PreparedKey.Verify.core v.callee (primsWith v.callee) p) σ
      fun t => abiPreserved σ t ∧ (verifyContract p abi 80).post σ t := by
    unfold Impl.MlDsa.AArch64.PreparedKey.Verify.core
    have pro := WP.optionalCache
      ((Optimized.rooted_piece (Verify.pro_vpiece hF) (by change 0 ≤ 80; decide) hP.s64).ok
        σ σ hp ⟨rfl, hpre.2.1⟩) cache (Nat.zero_le _) hP.s64
      (fun t ht => ht.1.1.top.cs .x21 (by decide))
      (fun t ht => ht.1.1.top.cs .x22 (by decide))
    refine WP.seq (WP.mono pro fun t ⟨ht, hc⟩ => ?_)
    refine WP.seq (WP.mono ((body_piece v hP hF).ok σ t hp ht hc)
      fun u hu => ?_)
    exact (Verify.epi_vpiece hF).ok σ u hp hu.1
  obtain ⟨tr, t, he, hp⟩ := main
  exact ⟨tr, t, he, hp⟩

def CoreRel (p : Params) (x y : State) : Prop :=
  (verifyCoreK p).pre x ∧ (verifyCoreK p).pre y ∧ (verifyCoreK p).pub x y

theorem same_cache_metadata {σ τ x y : State} (hx : VG.Proof.MlDsa.AArch64.KeyGen.Top σ x)
    (hy : VG.Proof.MlDsa.AArch64.KeyGen.Top τ y) (h : SameIn [.x21, .x22] σ τ) :
    SameIn [.x21, .x22] x y := by
  refine ⟨fun r hr => ?_, by rw [hx.sp, hy.sp, h.2]⟩
  obtain hk : r ∈ VG.Proof.MlDsa.AArch64.KeyGen.untouched := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  rw [hx.cs r hk, hy.cs r hk, h.1 r hr]

theorem pro_optimized_tr (v : Proof.Sha3.AArch64.Permutation)
    {p : Params} (hF : VFacts p) :
    RelCT isa (CoreRel p) (.block (Impl.MlDsa.AArch64.Verify.muIn ++ pro))
      (CachedVRel p 80 (fun σ s => (VC p σ s ∧ s.gpr .x24 = 1) ∧ Sign.StaticRoots 80 s)) := by
  intro x y tx ty u w ⟨hx, hy, pub⟩ ex ey
  obtain hP := KeyGen.prims_okWith (keccak := v)
  obtain trace := ((Verify.pro_vpiece hF).tr _ _ _ _ _ _
    ⟨x, y, hx.1, hy.1, pub.1, rfl, rfl⟩ ex ey).1
  have wx := WP.optionalCache
    ((Optimized.rooted_piece (Verify.pro_vpiece hF) (by change 0 ≤ 80; decide) hP.s64).ok
      x x hx.1 ⟨rfl, hx.2.1⟩) hx.2.2 (Nat.zero_le _) hP.s64
    (fun t ht => ht.1.1.top.cs .x21 (by decide)) (fun t ht => ht.1.1.top.cs .x22 (by decide))
  have wy := WP.optionalCache
    ((Optimized.rooted_piece (Verify.pro_vpiece hF) (by change 0 ≤ 80; decide) hP.s64).ok
      y y hy.1 ⟨rfl, hy.2.1⟩) hy.2.2 (Nat.zero_le _) hP.s64
    (fun t ht => ht.1.1.top.cs .x21 (by decide)) (fun t ht => ht.1.1.top.cs .x22 (by decide))
  obtain ⟨_, u', eu, hu⟩ := wx
  obtain ⟨_, w', ew, hw⟩ := wy
  obtain ⟨_, rfl⟩ := Exec.det ex eu
  obtain ⟨_, rfl⟩ := Exec.det ey ew
  refine ⟨trace, ⟨⟨x, y, hx.1, hy.1, pub.1, hu, hw⟩, ?_⟩,
    same_cache_metadata hu.1.1.1.top hw.1.1.1.top pub.2.2⟩
  have symbols := pub.2.1
  simpa only [Sign.RootSymbolsEq, VG.AArch64.Exec.syms ex, VG.AArch64.Exec.syms ey] using symbols

public theorem verify_core_ct (v : Proof.Sha3.AArch64.Permutation) {p : Params} (hp3 : Sign.Ok3 p) :
    ConstantTime isa (verifyCoreK p).pre (verifyCoreK p).pub
      (Impl.MlDsa.AArch64.PreparedKey.Verify.core v.callee (primsWith v.callee) p) := by
  obtain hP := KeyGen.prims_okWith (keccak := v)
  obtain hF := vfacts hp3
  obtain trace : RelCT isa (CoreRel p)
      (Impl.MlDsa.AArch64.PreparedKey.Verify.core v.callee (primsWith v.callee) p) (fun _ _ => True) := by
    unfold Impl.MlDsa.AArch64.PreparedKey.Verify.core
    refine RelCT.seq (pro_optimized_tr v hF)
      (RelCT.seq (body_piece v hP hF).tr ?_)
    refine RelCT.mono (Verify.epi_vpiece (S := 80) hF).tr ?_ (fun _ _ _ => trivial)
    rintro x y ⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, _⟩, _⟩
    exact ⟨σ, τ, ps, pt, pub, hx.1, hy.1⟩
  intro x y tx ty u w hx hy pub ex ey
  exact (trace _ _ _ _ _ _ ⟨hx, hy, pub⟩ ex ey).1

public theorem verify_core_dle (v : Proof.Sha3.AArch64.Permutation) (p : Params) :
    Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Verify.core v.callee (primsWith v.callee) p) := by
  obtain hP := KeyGen.prims_okWith (keccak := v)
  obtain hvec := Message.DLe.seqR (fun i => forward_dle (zP p i)) 0 p.ℓ
  obtain hforward := negC_dle p
  obtain hrows := Message.DLe.seqR (fun r => row_dle hP p r) 0 p.k
  obtain hfinish := finish_dle v p
  obtain hcomp : Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Verify.compute v.callee (primsWith v.callee) p) := by
    unfold Impl.MlDsa.AArch64.PreparedKey.Verify.compute
    exact Message.DLe.seq hvec (Message.DLe.seq hforward (Message.DLe.seq hrows hfinish))
  obtain hhint := Message.DLe.of_fd (Verify.Optimized.hint_depth hP p) (Verify.Optimized.hint_noDit hP p)
  obtain hz := Message.DLe.seqR (fun i => Message.DLe.of_fd (Verify.Optimized.zOne_depth hP p i)
    (Verify.Optimized.zOne_noDit hP p i)) 0 p.ℓ
  obtain hsamples := samples_dle hP p
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.core Impl.MlDsa.AArch64.PreparedKey.Verify.body
  dle_tac

end VG.Proof.MlDsa.AArch64.PreparedKey

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify.OptimizedSelected
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Verify.Optimized

/-- The ABI of verification: with the static root tables of its transforms. -/
def selectedAbi : Abi isa :=
  abi.withConsts Sign.signRootConsts

end VG.Proof.MlDsa.AArch64.Verify.OptimizedSelected

end

end

/-! ### `MlDsa.AArch64.Sign.OptimizedPairedSelectedTiming`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

theorem selectedPairedChecks_tr {p : Params} (hp : Ok3 p) :
    PairedChecksCT p 80 (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p) := by
  intro t ht
  apply positivePairedChecks_tr hp (ksChk_ok hp) (by decide) (by decide) fun _ _ he=>leq_ct he ht
  intro σ τ he hs ht'
  exact leq_prefixAgree (paramsOk hp) he ht hs ht'

end VG.Proof.MlDsa.AArch64.Sign

end

end

/-! ### `MlDsa.AArch64.Sign.PairedSignSat`, which only this module used -/

section

/-! ## From `PairedRootsPre.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Optimized

theorem pairedRoots_pre {p : Params} {S : Nat} {s : State} (hS : 0<S)
    (hk : (signK p S).pre s) (hr : StaticRoots S s) (rp : PairedRoots S s)
    (hrd : s.rd=[⟨s.gpr .x0,p.skLen⟩,⟨s.gpr .x1,64⟩,⟨s.gpr .x2,32⟩] ++
      [⟨s.syms "VG_MLDSA_NTT_EXPANDED",3904⟩,⟨s.syms "VG_MLDSA_INV_FOLDED",3904⟩,⟨s.syms "VG_MLDSA_INV_PAIR",4096⟩]) :
    (signContractT p (abi.withConsts pairedSignRootConsts) S).pre s := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hS)
  dsimp only [signK,scrLen] at hk
  rw [Nat.mul_comm 8 (scratchWords p)] at hk
  sig_split hk
  rename_i _ hw d1 d2 d3 d4 d5 d6 d7 k1 k2 k3 k4 k5 n1 n2 n3 n4 n5
  have hsp := hk
  sig_pre [signContractT,signSig,abi,argRegs,Abi.withConsts,pairedSignRootConsts_eq,
    nttConsts_eq,Inverse.inverseConsts_eq,Abi.constRegions,Abi.constsHeld,
    TableConstants.staticNttWords_length,InverseTable.expandedWords_length,PairedTable.expandedWords_length,stackBelow]
  refine ⟨hsp,?_,hr.forward.held,hr.inverse.held,rp.held,hr.forward.fit,hr.forward.writable,
    hr.forward.stack,hr.inverse.fit,hr.inverse.writable,hr.inverse.stack,rp.fit,rp.writable,rp.stack,hr.forward.aligned,hr.inverse.aligned,rp.aligned,?_,hw,
    d1,d2,d3,d4,d5,d6,d7,k1,k2,k3,k4,k5,n1,n2,n3,n4,n5⟩
  · rw [hrd]; rfl
  · rw [hrd]; rfl

end VG.Proof.MlDsa.AArch64.Sign

end

/-! ## From `PairedSignSat.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Optimized

def pairedSignSatWith (p : Params) (m : Mem) : State :=
  { signSat p with
    mem := m
    syms := fun name=>if name="VG_MLDSA_NTT_EXPANDED" then 1048576 else if name="VG_MLDSA_INV_FOLDED" then 1052480 else 1056384
    rd := (signSat p).rd++[⟨1048576,3904⟩,⟨1052480,3904⟩,⟨1056384,4096⟩] }

theorem pairedSignSatWith_pre (p : Params) (hp : Ok3 p) (m : Mem)
    (hf : ∀j<488,m.readW (1048576+BitVec.ofNat 64 (8*j)) 64=
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD j 0)
    (hi : ∀j<488,m.readW (1052480+BitVec.ofNat 64 (8*j)) 64=
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD j 0)
    (hr : ∀j<512,m.readW (1056384+BitVec.ofNat 64 (8*j)) 64=
      Impl.MlDsa.AArch64.Optimized.Paired.expandedWords.getD j 0) :
    (signContractT p (abi.withConsts pairedSignRootConsts) signStack).pre (pairedSignSatWith p m) := by
  apply pairedRoots_pre (by decide)
  · rcases hp with rfl|rfl|rfl
    all_goals dsimp [signK,scrLen,pairedSignSatWith,signSat]
    all_goals refine ⟨List.subset_append_left _ _, ?_⟩
    all_goals sig_and_intros
    all_goals first | rfl | exact Region.disjoint_of_sep (by decide) | decide
  · refine ⟨⟨hf,by dsimp [pairedSignSatWith]; decide,?_,?_,by dsimp [pairedSignSatWith,signSat]; exact Region.disjoint_of_sep (by decide),
        by rw [show (pairedSignSatWith p m).syms "VG_MLDSA_NTT_EXPANDED" = 1048576 from rfl]; decide⟩,
      ⟨hi,by dsimp [pairedSignSatWith]; decide,?_,?_,by dsimp [pairedSignSatWith,signSat]; exact Region.disjoint_of_sep (by decide),
        by rw [show (pairedSignSatWith p m).syms "VG_MLDSA_INV_FOLDED" = 1052480 from rfl]; decide⟩⟩
    · apply Covers.one
      exact ⟨⟨1048576,3904⟩,by simp [pairedSignSatWith],Region.contains_self _ _⟩
    · rcases hp with rfl|rfl|rfl
      all_goals dsimp [pairedSignSatWith,signSat]
      all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      all_goals sig_and_intros
      all_goals first | rfl | exact Region.disjoint_of_sep (by decide)
    · apply Covers.one
      exact ⟨⟨1052480,3904⟩,by simp [pairedSignSatWith],Region.contains_self _ _⟩
    · rcases hp with rfl|rfl|rfl
      all_goals dsimp [pairedSignSatWith,signSat]
      all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      all_goals sig_and_intros
      all_goals first | rfl | exact Region.disjoint_of_sep (by decide)
  · refine ⟨hr,by dsimp [pairedSignSatWith]; decide,?_,?_,by dsimp [pairedSignSatWith,signSat]; exact Region.disjoint_of_sep (by decide),
      by rw [show (pairedSignSatWith p m).syms "VG_MLDSA_INV_PAIR" = 1056384 from rfl]; decide⟩
    · apply Covers.one
      exact ⟨⟨1056384,4096⟩,by simp [pairedSignSatWith],Region.contains_self _ _⟩
    · rcases hp with rfl|rfl|rfl
      all_goals dsimp [pairedSignSatWith,signSat]
      all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      all_goals sig_and_intros
      all_goals first | rfl | exact Region.disjoint_of_sep (by decide)
  · rfl

private theorem joined_three (F I P : List (BitVec 64)) (hf : F.length=488) (hi : I.length=488)
    (hp : P.length=512) :
    (∀j<488,(constMem 1048576 (F++I++P)).readW (1048576+BitVec.ofNat 64 (8*j)) 64=F.getD j 0) ∧
    (∀j<488,(constMem 1048576 (F++I++P)).readW (1052480+BitVec.ofNat 64 (8*j)) 64=I.getD j 0) ∧
    (∀j<512,(constMem 1048576 (F++I++P)).readW (1056384+BitVec.ofNat 64 (8*j)) 64=P.getD j 0) := by
  obtain hl : (F++I++P).length=1488 := by simp only [List.length_append,hf,hi,hp]
  constructor
  · intro j hj
    rw [constMem_held _ _ (by rw [hl]; decide) j (by rw [hl]; omega_using [hj])]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simp [hf,hi]; omega_using [hj] : j<(F++I).length),
      List.getElem?_append_left (by omega_using [hf, hj] : j<F.length)]
  · constructor
    · intro j hj
      obtain ha : (1052480+BitVec.ofNat 64 (8*j) : Addr)=1048576+BitVec.ofNat 64 (8*(488+j)) := by
        rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
      rw [ha,constMem_held _ _ (by rw [hl]; decide) (488+j) (by rw [hl]; omega_using [hj])]
      simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simp [hf,hi]; omega_using [hj] : 488+j<(F++I).length),
        List.getElem?_append_right (by omega_using [hf] : F.length≤488+j),hf,Nat.add_sub_cancel_left]
    · intro j hj
      obtain ha : (1056384+BitVec.ofNat 64 (8*j) : Addr)=1048576+BitVec.ofNat 64 (8*(976+j)) := by
        rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
      rw [ha,constMem_held _ _ (by rw [hl]; decide) (976+j) (by rw [hl]; omega_using [hj])]
      simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp [hf,hi] : (F++I).length≤976+j),
        List.length_append,hf,hi,show 488+488=976 from rfl,Nat.add_sub_cancel_left]

def pairedSignSat (p : Params) : State := pairedSignSatWith p
  (constMem 1048576 (Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords++
    Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords++Impl.MlDsa.AArch64.Optimized.Paired.expandedWords))

theorem pairedSign_sat {p : Params} (hp : Ok3 p) :
    (signContractT p (abi.withConsts pairedSignRootConsts) signStack).pre (pairedSignSat p) := by
  obtain ⟨hf,hi,hr⟩ := joined_three _ _ _ TableConstants.staticNttWords_length
    InverseTable.expandedWords_length PairedTable.expandedWords_length
  exact pairedSignSatWith_pre p hp _ hf hi hr

end VG.Proof.MlDsa.AArch64.Sign

end

end

end

@[expose] public section

/-! ## SignCore -/
namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

theorem selectedPairedSignLoop_tr (v : Proof.Sha3.AArch64.Permutation)
    {p : Params} (hp : Ok3 p) :
    RelCT isa (PairedRS p 80 (LeakEq p 0) (PositiveIK p 80))
      (Impl.MlDsa.AArch64.Sign.Optimized.signLoopWith v.callee (primsWith v.callee) p
        (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p)) (PositiveOX p 80) := by
  apply pairedSignLoop_tr (keccak:=v) (prims_okWith (keccak:=v)) hp (selectedPairedChecks_tr hp)
  · have hd := (Message.pairedCommit_dle v hp).le
    change 16 * _ ≤ 80
    omega_using [hd]
  · have hd := (Message.pairedBall_dle v p).le
    change 16 * _ ≤ 80
    omega_using [hd]

end VG.Proof.MlDsa.AArch64.Sign

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Sign

theorem core_correct (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p)
    (σ : State) (hpre : (signK p 80).pre σ) (roots : StaticRoots 80 σ) (rp : PairedRoots 80 σ)
    (hcache : σ.gpr .x22 ≠ 0 → SecretCache p 80 σ σ) :
    ∃ tr t, Exec isa (Impl.MlDsa.AArch64.PreparedKey.Sign.core v.callee (primsWith v.callee) p) σ tr t ∧
      abiPreserved σ t ∧ (signK p 80).post σ t := by
  obtain hc := allChk_ok hp
  simp only [allChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hf⟩ := hc
  simp only [fChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hf
  obtain ⟨hsv, _⟩ := hf
  obtain main : WP isa (Impl.MlDsa.AArch64.PreparedKey.Sign.core v.callee (primsWith v.callee) p) σ
      fun t => abiPreserved σ t ∧ ∃ u, FS p 80 σ u ∧ t.gpr .x0 = u.gpr .x24 ∧ t.mem = u.mem := by
    change WP isa (.seq (.block pro) (.seq (expandA (primsWith v.callee) p)
      (.seq (ifOk (.seq (Impl.MlDsa.AArch64.PreparedKey.Sign.initialization v.callee (primsWith v.callee) p)
        (.seq (selectedLoop v p) (ifOk (Optimized.output (primsWith v.callee) p))))) (.block epi)))) σ _
    refine WP.seq (WP.mono (WP.optionalCache
      (paired_prologue hp (by decide) hpre roots rp) hcache (Nat.zero_le _) (by decide)
      (fun t ht => ht.1.1.1.top.cs .x21 (by decide))
      (fun t ht => ht.1.1.1.top.cs .x22 (by decide)))
      fun s1 ⟨⟨⟨h1, hflag⟩, r1⟩, c1⟩ => ?_)
    refine WP.seq (WP.mono (WP.optionalCache (WP.pairedRoots
      (rooted_expandA_ok (prims_okWith (keccak := v)) hp ha h1 hflag) r1 (expandA_depth (prims_okWith (keccak := v)) p) (by decide))
      c1 (expandA_depth (prims_okWith (keccak := v)) p) (by decide)
      (fun t ht => (ht.1.1.st.top.cs .x21 (by decide)).trans (h1.1.top.cs .x21 (by decide)).symm)
      (fun t ht => (ht.1.1.st.top.cs .x22 (by decide)).trans (h1.1.top.cs .x22 (by decide)).symm))
      fun s2 ⟨⟨⟨h2, hr2⟩, r2⟩, c2⟩ => ?_)
    refine WP.seq (WP.mono (show WP isa (ifOk (.seq
      (Impl.MlDsa.AArch64.PreparedKey.Sign.initialization v.callee (primsWith v.callee) p)
      (.seq (selectedLoop v p) (ifOk (Optimized.output (primsWith v.callee) p))))) s2 (FS p 80 σ) from ?_)
      fun s4 h4 => ?_)
    · unfold ifOk
      refine ifOkElse_ok (fun hn => ?_) fun hz => ?_
      · have hflag := x24_one h2.r01 hn
        obtain ⟨ok, fam⟩ := h2.ok hflag
        exact rest_ok v hp ⟨h2.st, ok, fam⟩ hr2 r2 c2
      · have hzero := x24_zero h2.r01 hz
        exact WP.block_nil ⟨h2.st, .inl hzero,
          fun hflag => absurd (hflag.symm.trans hzero) (by decide), fun _ => signMu_min_A (h2.bad hzero)⟩
    · exact WP.mono (epi_ok h4.st.top fun k hk => h4.st.lay.inR (hsv k hk))
        fun t ⟨habi, hret, hmem⟩ => ⟨habi, s4, h4, hret, hmem⟩
  obtain ⟨tr, t, he, habi, u, hu, hret, hmem⟩ := main
  refine ⟨tr, t, he, habi, ?_⟩
  obtain e23 : pa u (.x23, 0) = σ.gpr .x3 := by
    rw [pa, hu.st.top.regs (.x23, .x3) (by decide), BitVec.add_zero]
  show Outcome _ _ _
  rcases hu.r01 with h0 | h1
  · exact .inr ⟨by rw [hret, h0]; rfl, hu.bad h0⟩
  · exact .inl ⟨by rw [hret, h1]; rfl, maxBounds, by rw [hmem, ← e23]; exact hu.ok h1⟩

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignCorrect -/
/-! ## SignCoreDepth -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Message
open VG.Impl.MlDsa.AArch64.Sign

theorem selectedLoop_dle (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p) :
    DLe 5 (selectedLoop v p) := by
  unfold selectedLoop
  split
  · exact Three.signLoop_dle hp
  split
  · rename_i hpair
    simp only [Bool.and_eq_true] at hpair
    obtain hk : p.k ≠ 4 := bne_iff_ne.mp hpair.2
    obtain hp' : p = mlDsa65 ∨ p = mlDsa87 := by
      rcases hp with h44 | h65 | h87
      · subst p; exact absurd rfl hk
      · exact .inl h65
      · exact .inr h87
    exact cachedSignLoop_dle v hp'
  · exact pairedSignLoop_dle v hp

theorem core_dle (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p) :
    DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Sign.core v.callee (primsWith v.callee) p) := by
  obtain he : DLe 5 (expandA (primsWith v.callee) p) := .of_fd (expandA_depth (prims_okWith (keccak := v)) p) (expandA_noDit (prims_okWith (keccak := v)) p)
  obtain hl := selectedLoop_dle v hp
  obtain hi := initialization_dle v hp
  have hout : DLe 5 (ifOk (Optimized.output (primsWith v.callee) p)) := .ite (output_dle v p) (.block _ rfl)
  change DLe 5 (.seq (.block pro) (.seq (expandA (primsWith v.callee) p)
    (.seq (ifOk (.seq (Impl.MlDsa.AArch64.PreparedKey.Sign.initialization v.callee (primsWith v.callee) p)
      (.seq (selectedLoop v p) (ifOk (Optimized.output (primsWith v.callee) p))))) (.block epi))))
  exact .seq (.block _ (by lit_decide)) (.seq he (.seq (.ite (.seq hi (.seq hl hout)) (.block _ rfl))
    (.block _ (by lit_decide))))

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignEntry -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Optimized

def signingMetadata (s : State) : State :=
  (s.write .x .x21 (s.gpr .x5)).write .x .x22 (s.gpr .x6)

theorem shared_sign_input {p : Params} (hp : Ok3 p) {s : State}
    (h : (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 112).pre s) :
    (signK p 112).pre s ∧ StaticRoots 112 s ∧ PairedRoots 112 s ∧
      (s.gpr .x6 ≠ 0 → SecretCache p 112 s (signingMetadata s)) := by
  sig_pre [signWithCacheContract, signWithCacheSig, signSig, abi, argRegs, Abi.withConsts,
    pairedSignRootConsts_eq, nttConsts_eq, Inverse.inverseConsts_eq,
    Abi.constRegions, Abi.constsHeld, TableConstants.staticNttWords_length,
    InverseTable.expandedWords_length, PairedTable.expandedWords_length, stackBelow] at h
  obtain ⟨hsp, hdrop, hf, hi, hpair, hff, hfw, hfs, hif, hiw, his, hpf, hpw, hps,
    hfa, hia, hpa, htake, hwr, d1, d2, d3, d4, d5, d6, d7, dc1, dc2,
    k1, k2, k3, k4, k5, kc, n1, n2, n3, n4, n5, _nc, hcache⟩ := h
  obtain hrd : s.rd = [⟨s.gpr .x0, p.skLen⟩, ⟨s.gpr .x1, 64⟩, ⟨s.gpr .x2, 32⟩,
      ⟨s.gpr .x5, (s.gpr .x6).toNat⟩] ++
      [⟨s.syms "VG_MLDSA_NTT_EXPANDED", 3904⟩, ⟨s.syms "VG_MLDSA_INV_FOLDED", 3904⟩,
        ⟨s.syms "VG_MLDSA_INV_PAIR", 4096⟩] := by
    rw [← List.take_append_drop (s.rd.length - 3) s.rd, htake, hdrop]
  refine ⟨?_, ⟨⟨hf, hff, ?_, hfw, hfs, hfa⟩, ⟨hi, hif, ?_, hiw, his, hia⟩⟩,
    ⟨hpair, hpf, ?_, hpw, hps, hpa⟩, ?_⟩
  · have hsub : [⟨s.gpr .x0, p.skLen⟩, ⟨s.gpr .x1, 64⟩, ⟨s.gpr .x2, 32⟩] ⊆ s.rd := by
      intro R hR
      rw [hrd]
      exact List.mem_append_left _ (List.mem_append_left _ hR)
    dsimp only [signK, scrLen]
    rw [Nat.mul_comm 8 (scratchWords p)]
    exact ⟨hsub, hwr, d1, d2, d3, d4, d5, d6, d7, k1, k2, k3, k4, k5,
      n1, n2, n3, n4, n5, hsp⟩
  · apply Covers.one
    refine ⟨⟨s.syms "VG_MLDSA_NTT_EXPANDED", 3904⟩, ?_, Region.contains_self _ _⟩
    rw [hrd]
    simp
  · apply Covers.one
    refine ⟨⟨s.syms "VG_MLDSA_INV_FOLDED", 3904⟩, ?_, Region.contains_self _ _⟩
    rw [hrd]
    simp
  · apply Covers.one
    refine ⟨⟨s.syms "VG_MLDSA_INV_PAIR", 4096⟩, ?_, Region.contains_self _ _⟩
    rw [hrd]
    simp
  · intro hne
    rcases hcache with hz | ⟨hlen, hvalues⟩
    · exact absurd hz hne
    change (s.gpr .x6).toNat = 1024 * (p.ℓ + 2 * p.k) at hlen
    obtain e21 : (signingMetadata s).gpr .x21 = s.gpr .x5 := by simp [signingMetadata, State.write]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rcases hp with rfl | rfl | rfl <;> decide
    · rw [e21, ← hlen]
      apply Covers.one
      refine ⟨⟨s.gpr .x5, (s.gpr .x6).toNat⟩, ?_, Region.contains_self _ _⟩
      change _ ∈ s.rd ++ s.wr
      rw [hrd]
      simp
    · intro R hR
      change R ∈ s.wr at hR
      rw [hwr] at hR
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
      rw [e21, ← hlen]
      rcases hR with rfl | rfl
      exacts [dc1.symm, dc2.symm]
    · rw [e21, ← hlen]
      exact kc.symm
    · intro i hii
      rw [pa, e21]
      exact hvalues i hii

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignFrames -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign

theorem cache_reframe {count S T : Nat} {f : Nat → Poly} {s t : State} {W : List Region}
    (h : ReadCache count S f s) (hf : Frame W s.mem t.mem)
    (hd : ∀ R ∈ W, (⟨s.gpr .x21, 1024 * count⟩ : Region).Disjoint R)
    (h21 : t.gpr .x21 = s.gpr .x21) (hr : t.rd = s.rd) (hw : t.wr = s.wr)
    (hst : Region.Sub (below t.sp T) (below s.sp S)) : ReadCache count T f t := by
  refine ⟨h.small, ?_, ?_, ?_, ?_⟩
  · simpa only [h21, hr, hw] using h.readable
  · simpa only [h21, hw] using h.writable
  · rw [h21]
    exact h.stack.sub_right hst
  · intro i hi
    simp only [pa, h21]
    exact VG.Proof.MlDsa.Verify.polyIs_frame hf
      (fun R hR => (hd R hR).sub_left (h.slice_sub hi)) (h.values i hi)

theorem staticTable_reframe {S T : Nat} {name : String} {words : List (BitVec 64)}
    {s t : State} {W : List Region} (h : StaticTable S name words s)
    (hf : Frame W s.mem t.mem) (hd : ∀ R ∈ W, (⟨s.syms name, 3904⟩ : Region).Disjoint R)
    (hr : t.rd = s.rd) (hw : t.wr = s.wr) (hy : t.syms = s.syms)
    (hst : Region.Sub (below t.sp T) (below s.sp S)) : StaticTable T name words t := by
  refine ⟨?_, by simpa only [hy] using h.fit, ?_, ?_, ?_, by simpa only [hy] using h.aligned⟩
  · intro i hi
    rw [hy, hf.readW (r := ⟨s.syms name, 3904⟩)
      (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])) hd (by decide)]
    exact h.held i hi
  · simpa only [hy, hr, hw] using h.readable
  · simpa only [hy, hw] using h.writable
  · rw [hy]
    exact h.stack.sub_right hst

theorem pairedRoots_reframe {S T : Nat} {s t : State} {W : List Region} (h : PairedRoots S s)
    (hf : Frame W s.mem t.mem)
    (hd : ∀ R ∈ W, (⟨s.syms "VG_MLDSA_INV_PAIR", 4096⟩ : Region).Disjoint R)
    (hr : t.rd = s.rd) (hw : t.wr = s.wr) (hy : t.syms = s.syms)
    (hst : Region.Sub (below t.sp T) (below s.sp S)) : PairedRoots T t := by
  refine ⟨?_, by simpa only [hy] using h.fit, ?_, ?_, ?_, by simpa only [hy] using h.aligned⟩
  · intro i hi
    rw [hy, hf.readW (r := ⟨s.syms "VG_MLDSA_INV_PAIR", 4096⟩)
      (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])) hd (by decide)]
    exact h.held i hi
  · simpa only [hy, hr, hw] using h.readable
  · simpa only [hy, hw] using h.writable
  · rw [hy]
    exact h.stack.sub_right hst

def signInner (s : State) : State := pushState .x22 (pushState .x21 s)

theorem signInner_sp (s : State) : (signInner s).sp = s.sp - 32 := by
  simp only [signInner, pushState, BitVec.sub_sub]
  rfl

theorem signInner_frame (s : State) : Frame [below s.sp 32] s.mem (signInner s).mem := by
  obtain h1 : Frame [below s.sp 32] s.mem (pushState .x21 s).mem :=
    Frame.write (r := below s.sp 32) (Frame.refl _ _) (by simp) _
      (below_frame_contains s.sp 16 (by decide))
  refine Frame.write (r := below s.sp 32) h1 (by simp) _ ?_
  change (below s.sp 32).Contains ((s.sp - 16) - 16) 8
  rw [BitVec.sub_sub]
  change (below s.sp 32).Contains (s.sp - 32) 8
  simp [Region.Contains]

theorem metadata_setup (s : State) :
    WP isa (.block [.addImm .x .x21 .x5 0, .addImm .x .x22 .x6 0]) s fun t =>
      VG.Proof.MlKem.AArch64.Only [.x21, .x22] s t ∧
      t.gpr .x21 = s.gpr .x5 ∧ t.gpr .x22 = s.gpr .x6 := by
  open VG.Proof.MlKem.AArch64 in
  refine wp_addImm (by decide) fun u hu h21 => wp_addImm (by decide) fun t ht h22 => wp_nil ?_
  exact ⟨(hu.trans ht).mono (by simp), by rw [ht.get .x21, h21, BitVec.add_zero],
    by rw [h22, BitVec.add_zero, hu.get .x6]⟩

theorem sign_frame_guards {p : Params} {σ s : State} (pre : (signK p 112).pre σ)
    {offset : Nat} (ho : offset ≤ 32) (hw : s.wr = σ.wr)
    (hsp : s.sp = σ.sp - BitVec.ofNat 64 offset) :
    16 ≤ s.sp.toNat ∧ ∀ R ∈ s.wr, Region.Disjoint ⟨s.sp - 16, 16⟩ R := by
  obtain ⟨_, hwr, _, _, _, _, _, _, _, _, _, _, k4, k5, _, _, _, _, _, hstack⟩ := pre
  obtain hsub : Region.Sub (⟨s.sp - 16, 16⟩ : Region) (below σ.sp 112) := by
    obtain h1 := below_below σ.sp offset 16
    obtain h2 := below_sub (sp := σ.sp) (a := 16 + offset) (b := 112) (by omega_using [ho]) (by decide)
    rw [hsp]
    exact fun a ha => h2 a (h1 a ha)
  refine ⟨?_, ?_⟩
  · rw [hsp, toNat_sub_ofNat' (by omega_using [ho, hstack])]
    omega_using [ho, hstack]
  · intro R hR
    rw [hw, hwr] at hR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    exacts [k4.sub_left hsub, k5.sub_left hsub]

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignSetup -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign

theorem setup_sign_inputs {p : Params} (hp : Ok3 p) {σ s : State}
    (hpre : (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 112).pre σ)
    (hs : VG.Proof.MlKem.AArch64.Only [.x21, .x22] (signInner σ) s)
    (h21 : s.gpr .x21 = σ.gpr .x5) (h22 : s.gpr .x22 = σ.gpr .x6)
    (hy : s.syms = σ.syms) :
    (signK p 80).pre s ∧ StaticRoots 80 s ∧ PairedRoots 80 s ∧
      (s.gpr .x22 ≠ 0 → SecretCache p 80 s s) ∧
      skOf p s = skOf p σ ∧ muOf s = muOf σ ∧ rndOf s = rndOf σ ∧ s.gpr .x3 = σ.gpr .x3 := by
  obtain ⟨pre, roots, paired, cached⟩ := shared_sign_input hp hpre
  obtain e0 : s.gpr .x0 = σ.gpr .x0 := hs.get .x0
  obtain e1 : s.gpr .x1 = σ.gpr .x1 := hs.get .x1
  obtain e2 : s.gpr .x2 = σ.gpr .x2 := hs.get .x2
  obtain e3 : s.gpr .x3 = σ.gpr .x3 := hs.get .x3
  obtain e4 : s.gpr .x4 = σ.gpr .x4 := hs.get .x4
  have er : s.rd = σ.rd := hs.rd
  have ew : s.wr = σ.wr := hs.wr
  obtain esp : s.sp = σ.sp - 32 := hs.sp.trans (signInner_sp σ)
  obtain hframe : Frame [below σ.sp 32] σ.mem s.mem := by
    rw [hs.mem]
    exact signInner_frame σ
  obtain hsmall : Region.Sub (below σ.sp 32) (below σ.sp 112) := below_sub (by decide) (by decide)
  obtain hstack : Region.Sub (below s.sp 80) (below σ.sp 112) := by
    rw [esp]
    exact below_below σ.sp 32 80
  obtain ⟨hrd, hwr, d1, d2, d3, d4, d5, d6, d7, k1, k2, k3, k4, k5,
    n1, n2, n3, n4, n5, hsp⟩ := pre
  obtain hkey : skOf p s = skOf p σ := by
    rw [skOf, skOf, e0]
    exact MlKem.bytesAt_frame hframe (fun R hR => by
      obtain rfl := List.mem_singleton.mp hR
      exact (k1.sub_left hsmall).symm) (by omega_using [n1])
  obtain hmu : muOf s = muOf σ := by
    rw [muOf, muOf, e1]
    exact MlKem.bytesAt_frame hframe (fun R hR => by
      obtain rfl := List.mem_singleton.mp hR
      exact (k2.sub_left hsmall).symm) (by decide)
  obtain hrnd : rndOf s = rndOf σ := by
    rw [rndOf, rndOf, e2]
    exact MlKem.bytesAt_frame hframe (fun R hR => by
      obtain rfl := List.mem_singleton.mp hR
      exact (k3.sub_left hsmall).symm) (by decide)
  refine ⟨?_, ?_, ?_, ?_, hkey, hmu, hrnd, e3⟩
  · dsimp only [signK]
    rw [er, ew, e0, e1, e2, e3, e4]
    refine ⟨hrd, hwr, d1, d2, d3, d4, d5, d6, d7,
      k1.sub_left hstack, k2.sub_left hstack, k3.sub_left hstack,
      k4.sub_left hstack, k5.sub_left hstack, n1, n2, n3, n4, n5, ?_⟩
    rw [esp]
    change 80 ≤ (σ.sp - BitVec.ofNat 64 32).toNat
    rw [toNat_sub_ofNat' (by omega_using [hsp])]
    omega_using [hsp]
  · exact ⟨staticTable_reframe roots.forward hframe (fun R hR => by
        obtain rfl := List.mem_singleton.mp hR
        exact roots.forward.stack.sub_right hsmall) er ew hy hstack,
      staticTable_reframe roots.inverse hframe (fun R hR => by
        obtain rfl := List.mem_singleton.mp hR
        exact roots.inverse.stack.sub_right hsmall) er ew hy hstack⟩
  · exact pairedRoots_reframe paired hframe (fun R hR => by
      obtain rfl := List.mem_singleton.mp hR
      exact paired.stack.sub_right hsmall) er ew hy hstack
  · intro hn
    obtain hn' : σ.gpr .x6 ≠ 0 := by rwa [h22] at hn
    obtain hc := cached hn'
    obtain e21 : s.gpr .x21 = (signingMetadata σ).gpr .x21 := by
      simpa [signingMetadata, State.write] using h21
    obtain hc' : SecretCache p 80 σ s := cache_reframe hc hframe (fun R hR => by
      obtain rfl := List.mem_singleton.mp hR
      exact hc.stack.sub_right hsmall) e21 er ew hstack
    change ReadCache (p.ℓ + 2 * p.k) 80
      (fun i => (preparedSecretPolys p (skOf p s))[i]!) s
    rw [hkey]
    exact hc'

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignCorrect -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign

theorem common_frame_bounds {d : Nat} (hd : d ≤ 5) :
    16 * (d + 1) + 16 < 2 ^ 64 ∧ 16 * d + 16 < 2 ^ 64 := by omega_using [hd]

theorem withCacheMain_correct (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p)
    (σ : State) (hpre : (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 112).pre σ) :
    ∃ tr t, Exec isa (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain v.callee (primsWith v.callee) p) σ tr t ∧
      abiPreserved σ t ∧ (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 112).post σ t := by
  obtain pre := (shared_sign_input hp hpre).1
  obtain hd := common_frame_bounds (core_dle v hp).le
  obtain g0 := sign_frame_guards (s := σ) pre (offset := 0) (by decide) rfl (by simp)
  obtain g1 := sign_frame_guards (s := pushState .x21 σ) pre (offset := 16) (by decide) rfl rfl
  obtain main : WP isa (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain v.callee (primsWith v.callee) p) σ
      fun t => abiPreserved σ t ∧ (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 112).post σ t := by
    unfold Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain
    refine WP.saving g0.1 g0.2 ?_ (by
      simpa only [Impl.StackScratch.AArch64.saving, Code.aarch64Depth, Instr.frameUnits, Nat.zero_max, Nat.max_zero] using hd.1)
    refine WP.saving g1.1 g1.2 ?_ (by
      simpa only [Impl.StackScratch.AArch64.saving, Code.aarch64Depth, Instr.frameUnits, Nat.zero_max, Nat.max_zero] using hd.2)
    refine WP.seq (WP.mono_syms (metadata_setup (signInner σ)) fun s ⟨hs, h21, h22⟩ hy => ?_)
    obtain ⟨hcore, roots, paired, cache, hkey, hmu, hrnd, e3⟩ :=
      setup_sign_inputs hp hpre hs h21 h22 hy
    obtain ⟨tr, t, he, habi, hpost⟩ := core_correct v hp s hcore roots paired cache
    refine ⟨tr, t, he, fun m₁ u₁ f₁ m₀ u₀ f₀ => ⟨⟨?_, rfl, ?_⟩, ?_⟩⟩
    · intro r hr
      by_cases e21 : r = .x21
      · subst r; simp [State.write]
      by_cases e22 : r = .x22
      · subst r; simp [State.write]
      simp only [State.write, e21, e22, ite_false]
      rw [habi.1 r hr, hs.get r (by simp [e21, e22])]
      rfl
    · intro r hr
      exact (habi.2.2 r hr).trans (hs.vcs r hr)
    · change Outcome (fun b => signMu p b (skOf p s) (muOf s) (rndOf s))
        ((t.gpr .x0).setWidth 32) (VG.Spec.Sha3.bytesAt t.mem (s.gpr .x3) p.sigLen) at hpost
      rw [hkey, hmu, hrnd, e3] at hpost
      obtain F : Frame [below σ.sp 32] t.mem m₀ :=
        (f₁.sub (slot_sub (offset := 16) (N := 32) (by decide) (by decide) rfl)).trans
          (f₀.sub (slot_sub (offset := 0) (N := 32) (by decide) (by decide) (by simp)))
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, k4, _, _, _, _, _, _, _⟩ := pre
      rw [← Proof.MlKem.bytesAt_frame F (fun R hR => by
          simp only [List.mem_singleton] at hR; subst hR
          exact (k4.sub_left (below_sub (by decide) (by decide))).symm)
        (by rcases hp with rfl | rfl | rfl <;> decide)] at hpost
      sig_post [signWithCacheContract, signWithCacheSig, signSig, abi, argRegs, Abi.withConsts]
      simpa [skOf, muOf, rndOf, State.write] using hpost
  obtain ⟨tr, t, he, habi, hpost⟩ := main
  exact ⟨tr, t, he, habi, hpost⟩

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignCopyTiming -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call (seqR)
open VG.Impl.MlDsa.AArch64.Sign

theorem restoreT0_tr (p : Params) :
    RelCT isa (SameIn [.x21, .x26])
      (Impl.MlDsa.AArch64.PreparedKey.Sign.restoreT0 p) (SameIn [.x21, .x26]) :=
  seqR_tr (Q := fun _ => SameIn [.x21, .x26]) p.k 0 (fun _ _ _ => copy_cache_tr _ _)

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignInitTiming -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Sign
variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

def CachedIM (p : Params) (S : Nat) (σ s : State) : Prop :=
  IM p S σ s ∧ StaticRoots S s ∧ (s.gpr .x22 ≠ 0 → SecretCache p S σ s)

def CachedInitRel (p : Params) (S : Nat) (E : State → State → Prop) (x y : State) : Prop :=
  RootRS p S E (CachedIM p S) x y ∧ SameIn [.x21, .x22] x y

theorem cachedTables_tr {S : Nat} {p : Params} (hp : Ok3 p) (hstk : 80 ≤ S) {E : State → State → Prop} :
    RelCT isa (CachedInitRel p S E) (secretTables p) fun x y =>
      RootRS p S E (CachedID p S) x y ∧ SameIn [.x21, .x22] x y := by
  intro x y tx ty x' y' h ex ey
  have ht := secretTables_tr (S := S) (E := E) (dChk_ok hp) _ _ _ _ _ _
    ⟨h.1.1.mono (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1, by intro j hj; omega, by intro j hj; omega,
      by intro j hj; omega⟩), h.1.2⟩ ex ey
  obtain ⟨σ, τ, hs, ht', hpub, he, hx, hy⟩ := h.1.1
  obtain ⟨_, u, eu, hu⟩ := cachedTables_ok hp hstk hx.1 hx.2.1 hx.2.2
  obtain ⟨_, v, ev, hv⟩ := cachedTables_ok hp hstk hy.1 hy.2.1 hy.2.2
  obtain ⟨_, rfl⟩ := Exec.det ex eu
  obtain ⟨_, rfl⟩ := Exec.det ey ev
  refine ⟨ht.1, ⟨⟨σ, τ, hs, ht', hpub, he, hu, hv⟩, ht.2.2⟩, fun r hr => ?_, (lrel_of hpub hu.1.im.st hv.1.im.st).sp⟩
  have hk : r ∈ untouched := by revert r; decide
  rw [hu.1.im.st.top.cs r hk, hv.1.im.st.top.cs r hk, ← hx.1.st.top.cs r hk, ← hy.1.st.top.cs r hk]
  exact h.2.1 r hr

theorem initialization_tr {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : Ok3 p) (hstk : 80 ≤ S) {E : State → State → Prop} :
    RelCT isa (CachedInitRel p S E)
      (Impl.MlDsa.AArch64.PreparedKey.Sign.initialization keccak.callee P p)
      (RootRS p S E (PositiveIK p S)) := by
  unfold Impl.MlDsa.AArch64.PreparedKey.Sign.initialization
  refine RelCT.seq (cachedTables_tr hp hstk) (RelCT.seq (R := RootRS p S E (PositiveID p S · p.ℓ p.k p.k))
    (RelCT.ite ?_ ?_ ?_) (positiveSeed_tr hP hp))
  · intro x y h
    change some (x.gpr .x22 != 0) = some (y.gpr .x22 != 0)
    rw [h.2.1 .x22 (by simp)]
  · intro x y tx ty x' y' h ex ey
    obtain ⟨⟨hr, hm⟩, hflag⟩ := h
    obtain ⟨σ, τ, hs, ht, hpub, he, hx, hy⟩ := hr.1
    obtain hxflag : x.gpr .x22 ≠ 0 := by
      change some (x.gpr .x22 != 0) = some true at hflag
      exact bne_iff_ne.mp (Option.some.inj hflag)
    obtain hyflag : y.gpr .x22 ≠ 0 := by rw [← hm.1 .x22 (by simp)]; exact hxflag
    obtain layout := lrel_of hpub hx.1.im.st hy.1.im.st
    obtain hbases : SameIn [.x21, .x26] x y := by
      refine ⟨fun r hr' => ?_, layout.sp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact hm.1 .x21 (by simp)
      · exact layout.regs .x26 (by decide)
    obtain trace := (restoreT0_tr p _ _ _ _ _ _ hbases ex ey).1
    obtain ⟨_, u, eu, hu⟩ := restoreT0_ok (dChk_ok hp) hx.1 (hx.2 hxflag)
    obtain ⟨_, v, ev, hv⟩ := restoreT0_ok (dChk_ok hp) hy.1 (hy.2 hyflag)
    obtain ⟨_, rfl⟩ := Exec.det ex eu
    obtain ⟨_, rfl⟩ := Exec.det ey ev
    exact ⟨trace, ⟨σ, τ, hs, ht, hpub, he, hu, hv⟩, by
      simpa only [RootSymbolsEq, VG.AArch64.Exec.syms ex, VG.AArch64.Exec.syms ey] using hr.2⟩
  · exact RelCT.mono (decodeT0_tr hP (dChk_ok hp))
      (fun _ _ h => ⟨h.1.1.1.mono (fun _ _ he => he) (fun _ _ hi => hi.1), h.1.1.2⟩) (fun _ _ h => h)

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignRestTiming -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Sign

theorem selectedLoop_tr (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p) :
    RelCT isa (PairedRS p 80 (LeakEq p 0) (PositiveIK p 80))
      (selectedLoop v p) (PositiveOX p 80) := by
  unfold selectedLoop
  split
  · apply Three.signLoop_tr (prims_okWith (keccak := v)) hp (by decide)
    · have hd := (Three.commit_dle (keccak := v) hp).le
      change 16 * _ ≤ 80
      omega_using [hd]
    · have hd := (Message.pairedBall_dle v p).le
      change 16 * _ ≤ 80
      omega_using [hd]
  split
  · rename_i hpair
    simp only [Bool.and_eq_true] at hpair
    obtain hk : p.k ≠ 4 := bne_iff_ne.mp hpair.2
    obtain hp' : p = mlDsa65 ∨ p = mlDsa87 := by
      rcases hp with h44 | h65 | h87
      · subst p; exact absurd rfl hk
      · exact .inl h65
      · exact .inr h87
    apply Cached.signLoop_tr (prims_okWith (keccak := v)) hp' (by decide)
    · have hd := (Message.cachedCommit_dle v hp').le
      change 16 * _ ≤ 80
      omega_using [hd]
    · have hd := (Message.pairedBall_dle v p).le
      change 16 * _ ≤ 80
      omega_using [hd]
  · exact selectedPairedSignLoop_tr v hp

theorem afterInitialization_tr (v : VG.Proof.Sha3.AArch64.Permutation)
    {p : Params} (hp : Ok3 p) :
    RelCT isa (PairedRS p 80 (LeakEq p 0) (PositiveIK p 80))
      (.seq (selectedLoop v p) (ifOk (Optimized.output (primsWith v.callee) p)))
      (RootRS p 80 (LeakEq p 0) (FS p 80)) := by
  refine liftPairedForgetR
    (fun _ _ _ h rp => afterInitialization_ok v hp h rp) ?_
  refine RelCT.seq (selectedLoop_tr v hp) ?_
  unfold ifOk
  refine ifOkElse_tr (fun x y h => by rw [h.2.1])
    (RelCT.mono (optimizedOutput_tr (prims_okWith (keccak := v)) hp
      (lo := -(q : Int) + 1) (hi := (q : Int) - 1) (by omega_using []) (by omega_using [])
      (E := fun _ _ => True)) ?_ (fun _ _ h => h))
    (RelCT.mono nil_tr (fun _ _ h => h) (fun _ _ _ => trivial))
  rintro x y ⟨⟨⟨⟨σ, τ, ps, pt, pub, _, hx, hy⟩, _⟩, eq, hj⟩, hne⟩
  obtain ex := x24_one hx.r01 hne
  obtain ey : y.gpr .x24 = 1 := eq ▸ ex
  obtain ⟨_, f, fx, fy⟩ := hj ex
  exact ⟨⟨σ, τ, ps, pt, pub, trivial, hx.conversion ex, hy.conversion ey⟩, f, fx, fy⟩

def CachedPairedInitRel (p : Params) (x y : State) : Prop :=
  WithPaired 80 (CachedInitRel p 80 (LeakEq p 0)) x y

theorem rest_tr (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p) :
    RelCT isa (CachedPairedInitRel p)
      (.seq (Impl.MlDsa.AArch64.PreparedKey.Sign.initialization v.callee (primsWith v.callee) p)
        (.seq (selectedLoop v p) (ifOk (Optimized.output (primsWith v.callee) p))))
      (RootRS p 80 (LeakEq p 0) (FS p 80)) := by
  obtain hd : 16 * (Impl.MlDsa.AArch64.PreparedKey.Sign.initialization v.callee
      (primsWith v.callee) p).aarch64Depth ≤ 80 := by
    have := (initialization_dle v hp).le
    omega_using [this]
  refine RelCT.seq (R := PairedRS p 80 (LeakEq p 0) (PositiveIK p 80)) ?_
    (afterInitialization_tr v hp)
  exact RelCT.mono
    (withPaired_tr hd (by decide) (initialization_tr (keccak := v) (prims_okWith (keccak := v)) hp (by decide)))
    (fun _ _ h => h) (fun _ _ h => PairedRS.of_root h.1 h.2.1 h.2.2.1 h.2.2.2)

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignPrefixTiming -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Sign

def CachedCorePre (p : Params) (s : State) : Prop :=
  (signK p 80).pre s ∧ StaticRoots 80 s ∧ (s.gpr .x22 ≠ 0 → SecretCache p 80 s s)

def CachedCorePub (p : Params) (x y : State) : Prop :=
  (signK p 80).pub x y ∧ RootSymbolsEq x y ∧ SameIn [.x21, .x22] x y

def CachedProRel (p : Params) (x y : State) : Prop :=
  RR p 80 (fun σ s => (RootedSt p 80 σ s ∧ s.gpr .x24 = 1) ∧
    (s.gpr .x22 ≠ 0 → SecretCache p 80 σ s)) RootSymbolsEq x y ∧ SameIn [.x21, .x22] x y

def CachedRARel (p : Params) (x y : State) : Prop :=
  RR p 80 (fun σ s => (IA p 80 σ (p.k * p.ℓ) s ∧ StaticRoots 80 s) ∧
    (s.gpr .x22 ≠ 0 → SecretCache p 80 σ s))
    (fun x y => x.gpr .x24 = y.gpr .x24 ∧ RootSymbolsEq x y) x y ∧ SameIn [.x21, .x22] x y

theorem cachedPro_tr {p : Params} (hp : Ok3 p) :
    RelCT isa (fun x y => CachedCorePre p x ∧ CachedCorePre p y ∧ CachedCorePub p x y)
      (.block pro) (CachedProRel p) := by
  intro x y tx ty x' y' ⟨hx, hy, pub⟩ ex ey
  obtain trace := positivePro_tr hp _ _ _ _ _ _
    ⟨hx.1, hy.1, pub.1, hx.2.1, hy.2.1, pub.2.1⟩ ex ey
  obtain wx := WP.optionalCache (rooted_prologue hp hx.1 hx.2.1) hx.2.2 (Nat.zero_le _) (by decide)
    (fun t ht => ht.1.1.top.cs .x21 (by decide))
    (fun t ht => ht.1.1.top.cs .x22 (by decide))
  obtain wy := WP.optionalCache (rooted_prologue hp hy.1 hy.2.1) hy.2.2 (Nat.zero_le _) (by decide)
    (fun t ht => ht.1.1.top.cs .x21 (by decide))
    (fun t ht => ht.1.1.top.cs .x22 (by decide))
  obtain ⟨_, u, eu, hu⟩ := wx
  obtain ⟨_, v, ev, hv⟩ := wy
  obtain ⟨_, rfl⟩ := Exec.det ex eu
  obtain ⟨_, rfl⟩ := Exec.det ey ev
  refine ⟨trace.1, ⟨⟨x, y, hx.1, hy.1, pub.1, hu, hv⟩, trace.2.2⟩, ?_⟩
  refine ⟨fun r hr => ?_, by rw [hu.1.1.1.top.sp, hv.1.1.1.top.sp, pub.2.2.2]⟩
  obtain hk : r ∈ untouched := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  rw [hu.1.1.1.top.cs r hk, hv.1.1.1.top.cs r hk, pub.2.2.1 r hr]

theorem cachedExpansion_tr (v : VG.Proof.Sha3.AArch64.Permutation)
    {p : Params} (hp : Ok3 p) :
    RelCT isa (CachedProRel p) (expandA (primsWith v.callee) p) (CachedRARel p) := by
  intro x y tx ty x' y' h ex ey
  obtain old := h.1.mono (fun _ _ h => h.1) (fun he => he)
  obtain trace := positiveExpand_tr (prims_okWith (keccak := v)) hp _ _ _ _ _ _ old ex ey
  obtain ⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, re⟩ := h.1
  obtain wx := WP.optionalCache (rooted_expandA_ok (prims_okWith (keccak := v)) hp (aChk_ok hp) hx.1.1 hx.1.2)
    hx.2 (expandA_depth (prims_okWith (keccak := v)) p) (by decide)
    (fun t ht => (ht.1.st.top.cs .x21 (by decide)).trans (hx.1.1.1.top.cs .x21 (by decide)).symm)
    (fun t ht => (ht.1.st.top.cs .x22 (by decide)).trans (hx.1.1.1.top.cs .x22 (by decide)).symm)
  obtain wy := WP.optionalCache (rooted_expandA_ok (prims_okWith (keccak := v)) hp (aChk_ok hp) hy.1.1 hy.1.2)
    hy.2 (expandA_depth (prims_okWith (keccak := v)) p) (by decide)
    (fun t ht => (ht.1.st.top.cs .x21 (by decide)).trans (hy.1.1.1.top.cs .x21 (by decide)).symm)
    (fun t ht => (ht.1.st.top.cs .x22 (by decide)).trans (hy.1.1.1.top.cs .x22 (by decide)).symm)
  obtain ⟨_, u, eu, hu⟩ := wx
  obtain ⟨_, w, ew, hw⟩ := wy
  obtain ⟨_, rfl⟩ := Exec.det ex eu
  obtain ⟨_, rfl⟩ := Exec.det ey ew
  refine ⟨trace.1, ⟨⟨σ, τ, ps, pt, pub, hu, hw⟩, trace.2.1.2, ?_⟩, ?_⟩
  · simpa only [RootSymbolsEq, VG.AArch64.Exec.syms ex, VG.AArch64.Exec.syms ey] using re
  · refine ⟨fun r hr => ?_, by rw [hu.1.1.st.top.sp, hw.1.1.st.top.sp,
      ← hx.1.1.1.top.sp, ← hy.1.1.1.top.sp, h.2.2]⟩
    obtain hk : r ∈ untouched := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> decide
    rw [hu.1.1.st.top.cs r hk, hw.1.1.st.top.cs r hk,
      ← hx.1.1.1.top.cs r hk, ← hy.1.1.1.top.cs r hk, h.2.1 r hr]

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignCoreTiming -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Sign

theorem core_ct (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p) :
    ConstantTime isa (fun s => CachedCorePre p s ∧ PairedRoots 80 s)
      (fun x y => CachedCorePub p x y ∧
        x.syms "VG_MLDSA_INV_PAIR" = y.syms "VG_MLDSA_INV_PAIR")
      (Impl.MlDsa.AArch64.PreparedKey.Sign.core v.callee (primsWith v.callee) p) := by
  obtain trace : RelCT isa
      (WithPaired 80 (fun x y => CachedCorePre p x ∧ CachedCorePre p y ∧ CachedCorePub p x y))
      (Impl.MlDsa.AArch64.PreparedKey.Sign.core v.callee (primsWith v.callee) p)
      (fun _ _ => True) := by
    change RelCT isa _ (.seq (.block pro) (.seq (expandA (primsWith v.callee) p)
      (.seq (ifOk (.seq
        (Impl.MlDsa.AArch64.PreparedKey.Sign.initialization v.callee (primsWith v.callee) p)
        (.seq (selectedLoop v p) (ifOk (Optimized.output (primsWith v.callee) p)))))
        (.block epi)))) _
    refine RelCT.seq (withPaired_tr (Nat.zero_le _) (by decide) (cachedPro_tr hp))
      (RelCT.seq (withPaired_tr (expandA_depth (prims_okWith (keccak := v)) p) (by decide) (cachedExpansion_tr v hp)) ?_)
    refine RelCT.seq (R := LRel 80 (sgR p) (sgW p)) ?_
      (lrel_tr (fun _ _ h => h) (by taint_decide))
    unfold ifOk
    refine ifOkElse_tr (P := WithPaired 80 (CachedRARel p))
      (fun _ _ h => by rw [h.1.1.2.1])
      (RelCT.mono (rest_tr v hp) ?_ (fun _ _ h => h.1.lrel (fun _ _ h => h.st)))
      (RelCT.mono nil_tr (fun _ _ h => h) ?_)
    · rintro x y ⟨⟨⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, eq, re⟩, hm⟩, px, py, pe⟩, hne⟩
      obtain ex := x24_one hx.1.1.r01 hne
      obtain ey : y.gpr .x24 = 1 := eq ▸ ex
      obtain ⟨ox, fx⟩ := hx.1.1.ok ex
      obtain ⟨oy, fy⟩ := hy.1.1.ok ey
      exact ⟨⟨⟨⟨σ, τ, ps, pt, pub, pub_leq pub (expandA_max ox) (expandA_max oy),
        ⟨⟨hx.1.1.st, ox, fx⟩, hx.1.2, hx.2⟩,
        ⟨⟨hy.1.1.st, oy, fy⟩, hy.1.2, hy.2⟩⟩, re⟩, hm⟩, px, py, pe⟩
    · intro _ _ h
      exact h.1.1.1.lrel (fun _ _ h => h.1.1.st)
  intro x y tx ty x' y' hx hy pub ex ey
  exact (trace _ _ _ _ _ _ ⟨⟨hx.1, hy.1, pub.1⟩, hx.2, hy.2, pub.2⟩ ex ey).1

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignKernel -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign

def cachedCoreK (p : Params) : Contract isa where
  pre s := CachedCorePre p s ∧ PairedRoots 80 s
  post := (signK p 80).post
  pub x y := CachedCorePub p x y ∧
    x.syms "VG_MLDSA_INV_PAIR" = y.syms "VG_MLDSA_INV_PAIR"

theorem cachedCore_correct (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p)
    (s : State) (h : (cachedCoreK p).pre s) :
    ∃ tr t, Exec isa (Impl.MlDsa.AArch64.PreparedKey.Sign.core v.callee (primsWith v.callee) p)
      s tr t ∧ abiPreserved s t ∧ (cachedCoreK p).post s t :=
  core_correct v hp s h.1.1 h.1.2.1 h.2 h.1.2.2

theorem core_trace_narrow (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p)
    {s : State} {rd wr : List Region} (hpre : (cachedCoreK p).pre (s.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr)
    {tr : List Leak} {t : State}
    (he : Exec isa (Impl.MlDsa.AArch64.PreparedKey.Sign.core v.callee (primsWith v.callee) p) s tr t) :
    ∃ u, Exec isa (Impl.MlDsa.AArch64.PreparedKey.Sign.core v.callee (primsWith v.callee) p)
      (s.withRegions rd wr) tr u :=
  trace_narrow (cachedCore_correct v hp) hpre hc hw he

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignEntryTiming -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign

def signPushed (s : State) : State := pushed .x22 (pushed .x21 s)

theorem signPushed_wr_cover (s : State) : Covers s.wr (signPushed s).wr :=
  (push_wr_cover .x21 s).trans (push_wr_cover .x22 (pushed .x21 s))

theorem sign_setup_narrow {σ s : State}
    (h : VG.Proof.MlKem.AArch64.Only [.x21, .x22] (signPushed σ) s) :
    VG.Proof.MlKem.AArch64.Only [.x21, .x22] (signInner σ) (s.withRegions σ.rd σ.wr) :=
  ⟨h.gpr, h.mem, rfl, rfl, h.sp, h.vcs⟩

def SharedSignRel (p : Params) (x y : State) : Prop :=
  (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 112).pre x ∧
  (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 112).pre y ∧
  (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 112).pub x y

theorem setup_sign_pub {p : Params} (hp : Ok3 p) {σ τ x y : State}
    (h : SharedSignRel p σ τ)
    (hx : VG.Proof.MlKem.AArch64.Only [.x21, .x22] (signPushed σ) x)
    (hy : VG.Proof.MlKem.AArch64.Only [.x21, .x22] (signPushed τ) y)
    (x21 : x.gpr .x21 = σ.gpr .x5) (x22 : x.gpr .x22 = σ.gpr .x6)
    (y21 : y.gpr .x21 = τ.gpr .x5) (y22 : y.gpr .x22 = τ.gpr .x6)
    (xs : x.syms = σ.syms) (ys : y.syms = τ.syms) :
    (cachedCoreK p).pub (x.withRegions σ.rd σ.wr) (y.withRegions τ.rd τ.wr) := by
  obtain nx := setup_sign_inputs hp h.1 (sign_setup_narrow hx) x21 x22 xs
  obtain ny := setup_sign_inputs hp h.2.1 (sign_setup_narrow hy) y21 y22 ys
  have pub := h.2.2
  sig_pub [signWithCacheContract, signWithCacheSig, signSig, abi, argRegs,
    Abi.withConsts, pairedSignRootConsts_eq] at pub
  obtain ⟨hsp, hf, hi, hp', hb, h0, h1, h2, h3, h4, h5, h6⟩ := pub
  obtain esp : x.sp = y.sp := by
    rw [hx.sp, hy.sp]
    change (σ.sp - 16) - 16 = (τ.sp - 16) - 16
    rw [hsp]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, esp, ?_⟩
    · exact (hx.get .x0).trans (h0.trans (hy.get .x0).symm)
    · exact (hx.get .x1).trans (h1.trans (hy.get .x1).symm)
    · exact (hx.get .x2).trans (h2.trans (hy.get .x2).symm)
    · exact (hx.get .x3).trans (h3.trans (hy.get .x3).symm)
    · exact (hx.get .x4).trans (h4.trans (hy.get .x4).symm)
    · change signLeak p (skOf p _) (muOf _) (rndOf _) = signLeak p (skOf p _) (muOf _) (rndOf _)
      rw [nx.2.2.2.2.1, nx.2.2.2.2.2.1, nx.2.2.2.2.2.2.1,
        ny.2.2.2.2.1, ny.2.2.2.2.2.1, ny.2.2.2.2.2.2.1]
      exact hb
  · simpa only [RootSymbolsEq, State.withRegions, xs, ys] using And.intro hf hi
  · refine ⟨fun r hr => ?_, esp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact x21.trans (h5.trans y21.symm)
    · exact x22.trans (h6.trans y22.symm)
  · simpa only [State.withRegions, xs, ys] using hp'

theorem withCacheMain_ct (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p) :
    ConstantTime isa (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 112).pre
      (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 112).pub
      (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain v.callee (primsWith v.callee) p) := by
  obtain hs : ∀ x y, SharedSignRel p x y → x.sp = y.sp := by
    intro x y h
    have pub := h.2.2
    sig_pub [signWithCacheContract, signWithCacheSig, signSig, abi, argRegs,
      Abi.withConsts, pairedSignRootConsts_eq] at pub
    exact pub.1
  obtain trace : RelCT isa (SharedSignRel p)
      (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain v.callee (primsWith v.callee) p)
      (fun _ _ => True) := by
    unfold Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain
    refine frame_tr hs (frame_tr (pushRel_sp hs) (R := fun _ _ => True) ?_)
    intro a b ta tb a' b' h ex ey
    rcases h with ⟨a1, b1, ⟨σ, τ, h, rfl, rfl⟩, rfl, rfl⟩
    cases ex with
    | seq ax bx =>
      cases ey with
      | seq ay by' =>
        have pub := h.2.2
        sig_pub [signWithCacheContract, signWithCacheSig, signSig, abi, argRegs,
          Abi.withConsts, pairedSignRootConsts_eq] at pub
        obtain ⟨hsp, _, _, _, _, _, _, _, _, _, h5, h6⟩ := pub
        obtain ht : RelCT isa (fun x y => AArch64.Taint.Agree (AArch64.Taint.ofRegs [.x5, .x6]) x y)
            (.block [.addImm .x .x21 .x5 0, .addImm .x .x22 .x6 0]) (fun _ _ => True) :=
          taintRel [.x5, .x6] (fun _ _ h => ⟨h.1, fun r hr => h.2 r (AArch64.Taint.mem_ofRegs.mpr hr)⟩) (by taint_decide)
        obtain agree : AArch64.Taint.Agree (AArch64.Taint.ofRegs [.x5, .x6])
            (signPushed σ) (signPushed τ) := by
          refine ⟨?_, fun r hr => ?_⟩
          · change (σ.sp - 16) - 16 = (τ.sp - 16) - 16
            rw [hsp]
          · simp only [AArch64.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            exacts [h5, h6]
        obtain hmeta := (ht _ _ _ _ _ _ agree ax ay).1
        obtain ⟨_, x, exx, hx, x21, x22⟩ := metadata_setup (signPushed σ)
        obtain ⟨_, y, eyy, hy, y21, y22⟩ := metadata_setup (signPushed τ)
        obtain exeq := (Exec.det ax exx).2
        obtain eyeq := (Exec.det ay eyy).2
        rw [exeq] at ax bx
        rw [eyeq] at ay by'
        obtain xs0 := VG.AArch64.Exec.syms ax
        have xs : x.syms = σ.syms := xs0
        obtain ys0 := VG.AArch64.Exec.syms ay
        have ys : y.syms = τ.syms := ys0
        obtain nx := setup_sign_inputs hp h.1 (sign_setup_narrow hx) x21 x22 xs
        obtain ny := setup_sign_inputs hp h.2.1 (sign_setup_narrow hy) y21 y22 ys
        obtain rx : Covers (σ.rd ++ σ.wr) (x.rd ++ x.wr) := by
          rw [hx.rd, hx.wr]
          exact Covers.append (Covers.refl _) (signPushed_wr_cover σ)
        obtain ry : Covers (τ.rd ++ τ.wr) (y.rd ++ y.wr) := by
          rw [hy.rd, hy.wr]
          exact Covers.append (Covers.refl _) (signPushed_wr_cover τ)
        obtain wx : Covers σ.wr x.wr := by rw [hx.wr]; exact signPushed_wr_cover σ
        obtain wy : Covers τ.wr y.wr := by rw [hy.wr]; exact signPushed_wr_cover τ
        obtain px : (cachedCoreK p).pre (x.withRegions σ.rd σ.wr) :=
          ⟨⟨nx.1, nx.2.1, nx.2.2.2.1⟩, nx.2.2.1⟩
        obtain py : (cachedCoreK p).pre (y.withRegions τ.rd τ.wr) :=
          ⟨⟨ny.1, ny.2.1, ny.2.2.2.1⟩, ny.2.2.1⟩
        obtain ⟨u, eu⟩ := core_trace_narrow v hp px rx wx bx
        obtain ⟨w, ew⟩ := core_trace_narrow v hp py ry wy by'
        obtain hp' := setup_sign_pub hp h hx hy x21 x22 y21 y22
          xs ys
        obtain hc := core_ct v hp _ _ _ _ _ _ px py hp' eu ew
        exact ⟨by rw [hmeta, hc], trivial⟩
  intro x y tx ty x' y' hx hy hpub ex ey
  exact (trace _ _ _ _ _ _ ⟨hx, hy, hpub⟩ ex ey).1

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Optimized

def sharedSignSatWith (p : Params) (m : Mem) : State :=
  { pairedSignSatWith p m with
    rd := (signSat p).rd ++ [⟨0, 0⟩] ++ (pairedSignSatWith p m).rd.drop 3 }

theorem sharedSignSatWith_pre (p : Params) (hp : Ok3 p) (m : Mem)
    {W : Nat} (hW : W = 112 ∨ W = 128)
    (hf : ∀ j < 488, m.readW (1048576 + BitVec.ofNat 64 (8 * j)) 64 =
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD j 0)
    (hi : ∀ j < 488, m.readW (1052480 + BitVec.ofNat 64 (8 * j)) 64 =
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD j 0)
    (hr : ∀ j < 512, m.readW (1056384 + BitVec.ofNat 64 (8 * j)) 64 =
      Impl.MlDsa.AArch64.Optimized.Paired.expandedWords.getD j 0) :
    (signWithCacheContract p (abi.withConsts pairedSignRootConsts) W).pre (sharedSignSatWith p m) := by
  obtain old := pairedSignSatWith_pre p hp m hf hi hr
  have held : Abi.constsHeld m (fun name =>
      if name = "VG_MLDSA_NTT_EXPANDED" then 1048576 else
      if name = "VG_MLDSA_INV_FOLDED" then 1052480 else 1056384) pairedSignRootConsts := old.1.2.2.1
  obtain regions : Abi.constRegions (fun name =>
      if name = "VG_MLDSA_NTT_EXPANDED" then 1048576 else
      if name = "VG_MLDSA_INV_FOLDED" then 1052480 else 1056384) pairedSignRootConsts =
      [⟨1048576, 3904⟩, ⟨1052480, 3904⟩, ⟨1056384, 4096⟩] := by
    rw [pairedSignRootConsts_eq]
    simp only [Abi.constRegions, List.map_cons, List.map_nil,
      TableConstants.staticNttWords_length, InverseTable.expandedWords_length,
      PairedTable.expandedWords_length]
    rfl
  rcases hp with rfl | rfl | rfl <;> rcases hW with rfl | rfl
  all_goals
    apply Sig.contract_pre_of_check (sig := signWithCacheSig _)
      (A := abi.withConsts pairedSignRootConsts) (writeArgs := true) (stack := _)
    · simp only [Sig.check, sharedSignSatWith, pairedSignSatWith, signSat,
        pairedSignRootConsts_eq, Abi.withConsts, abi, signWithCacheSig, signSig]
      simp only [Sig.words, Param.words, ArgWord.bits, IntTy.bits,
        List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.length_cons, List.length_nil]
      simp only [VG.AArch64.argRegs, List.length_cons, List.length_nil,
        Nat.reduceAdd, show (7 : Nat) ≤ 8 by decide, ↓reduceIte]
      simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil]
      dsimp only [Sig.bufs, Sig.lists, Sig.alignedBufs, Elem.size]
      rfl
    · change (_ ≤ (524288#64).toNat ∧ _ ∧ _ ∧ _ ∧ _) ∧ _
      refine ⟨⟨by decide, ?_, held, ?_, ?_⟩, Or.inl rfl⟩
      all_goals
        simp only [sharedSignSatWith, pairedSignSatWith, signSat, abi, regions, stackBelow, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq]
        sig_and_intros
        all_goals first | rfl | exact Region.disjoint_of_sep (by decide) | decide +kernel

theorem sharedSign_sat {p : Params} (hp : Ok3 p) {W : Nat} (hW : W = 112 ∨ W = 128) :
    ∃ s, (signWithCacheContract p (abi.withConsts pairedSignRootConsts) W).pre s := by
  obtain old := pairedRoots_entry (by decide) (pairedSign_sat hp)
  exact ⟨sharedSignSatWith p (pairedSignSat p).mem,
    sharedSignSatWith_pre p hp _ hW old.2.1.forward.held old.2.1.inverse.held old.2.2.held⟩

theorem withCacheMain_verified (v : VG.Proof.Sha3.AArch64.Permutation) (p : Params) (hp : Ok3 p) :
    Verified AArch64.target
      (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain v.callee (primsWith v.callee) p)
      (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 112) :=
  ⟨withCacheMain_correct v hp, withCacheMain_ct v hp, sharedSign_sat hp (.inl rfl)⟩

theorem withCache_verified (v : VG.Proof.Sha3.AArch64.Permutation) (p : Params) (hp : Ok3 p) :
    Verified AArch64.target
      (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache v.callee (primsWith v.callee) p)
      (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 128) :=
  Proof.Sha3.AArch64.Verified.linkL (FrameAbi.abi.withConsts _) (signWithCache_local p _) (Nat.le_of_ble_eq_true rfl) _
    (withCacheMain_verified v p hp) (sharedSign_sat hp (.inr rfl))

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Verify

def verifyingMetadata (s : State) : State :=
  (s.write .x .x21 (s.gpr .x4)).write .x .x22 (s.gpr .x5)

theorem publicCache_metadata {p : Params} {S : Nat} {s : State} (hp : Sign.Ok3 p)
    (hlen : (s.gpr .x5).toNat = 1024 * p.k)
    (hr : Covers [⟨s.gpr .x4, (s.gpr .x5).toNat⟩] (s.rd ++ s.wr))
    (hw : ∀ R ∈ s.wr, (⟨s.gpr .x4, (s.gpr .x5).toNat⟩ : Region).Disjoint R)
    (hs : (⟨s.gpr .x4, (s.gpr .x5).toNat⟩ : Region).Disjoint (below s.sp S))
    (hv : CachedPublicPolys p s.mem (s.gpr .x4) (vPk p s)) :
    PublicCache p S s (verifyingMetadata s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases hp with rfl | rfl | rfl <;> decide
  · simpa [verifyingMetadata, State.write, hlen] using hr
  · simpa [verifyingMetadata, State.write, hlen] using hw
  · simpa [verifyingMetadata, State.write, hlen] using hs
  · intro i hi
    obtain hpoly := hv i hi
    rw [VG.Proof.MlDsa.PreparedKey.public_poly p (vPk p s) hi] at hpoly
    simpa [verifyingMetadata, State.write, pa, n] using hpoly

theorem shared_verify_optimized_input {p : Params} (hp : Sign.Ok3 p) {s : State}
    (h : (verifyWithCacheContract p (abi.withConsts Sign.signRootConsts) 112).pre s) :
    vPre p 112 s ∧ Sign.StaticRoots 112 s ∧
      (s.gpr .x5 ≠ 0 → PublicCache p 112 s (verifyingMetadata s)) := by
  sig_pre [verifyWithCacheContract, verifyWithCacheSig, verifySig, abi, VG.AArch64.argRegs,
    Abi.withConsts, Sign.signRootConsts_eq, Abi.constRegions, Abi.constsHeld,
    VG.Proof.MlDsa.AArch64.Optimized.TableConstants.staticNttWords_length,
    VG.Proof.MlDsa.AArch64.Optimized.InverseTable.expandedWords_length, stackBelow] at h
  obtain ⟨hsp, hd, hf, hi, hff, hfw, hfs, hif, hiw, his, hfa, hia, ht, hwr,
    d1, d2, d3, dc, k1, k2, k3, k4, kc, n1, n2, n3, n4, _nc, hcache⟩ := h
  obtain hrd : s.rd = [⟨s.gpr .x0, p.pkLen⟩, ⟨s.gpr .x1, 64⟩, ⟨s.gpr .x2, p.sigLen⟩,
      ⟨s.gpr .x4, (s.gpr .x5).toNat⟩] ++
      [⟨s.syms "VG_MLDSA_NTT_EXPANDED", 3904⟩, ⟨s.syms "VG_MLDSA_INV_FOLDED", 3904⟩] := by
    rw [← List.take_append_drop (s.rd.length - 2) s.rd, ht, hd]
  refine ⟨⟨?_, ?_⟩, ⟨⟨hf, hff, ?_, hfw, hfs, hfa⟩, ⟨hi, hif, ?_, hiw, his, hia⟩⟩, ?_⟩
  · sig_pre [verifyContract, verifySig, abi, VG.AArch64.argRegs]
    exact ⟨hsp, rfl, hwr, d1, d2, d3, k1, k2, k3, k4, n1, n2, n3, n4⟩
  · intro R hR
    rw [hrd]
    simp only [vInputs, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl <;> simp
  · apply Covers.one
    exact ⟨⟨s.syms "VG_MLDSA_NTT_EXPANDED", 3904⟩,
      List.mem_append_left _ (by rw [hrd]; simp), Region.contains_self _ _⟩
  · apply Covers.one
    exact ⟨⟨s.syms "VG_MLDSA_INV_FOLDED", 3904⟩,
      List.mem_append_left _ (by rw [hrd]; simp), Region.contains_self _ _⟩
  · intro hn
    rcases hcache with hz | ⟨hlen, hv⟩
    · exact absurd hz hn
    change (s.gpr .x5).toNat = 1024 * p.k at hlen
    apply publicCache_metadata hp hlen ?_ ?_ kc.symm hv
    · apply Covers.one
      exact ⟨⟨s.gpr .x4, (s.gpr .x5).toNat⟩,
        List.mem_append_left _ (by rw [hrd]; simp), Region.contains_self _ _⟩
    · intro R hR
      rw [hwr] at hR
      obtain rfl := List.mem_singleton.mp hR
      exact dc.symm

theorem shared_verify_input {p : Params} (hp : Sign.Ok3 p)
    {s : State} (h : (verifyWithCacheContract p (Verify.OptimizedSelected.selectedAbi) 112).pre s) :
    vPre p 112 s ∧ Sign.StaticRoots 112 s ∧
      (s.gpr .x5 ≠ 0 → PublicCache p 112 s (verifyingMetadata s)) :=
  shared_verify_optimized_input hp h

theorem verify_metadata_setup (s : State) :
    WP isa (.block [.addImm .x .x21 .x4 0, .addImm .x .x22 .x5 0]) s fun t =>
      VG.Proof.MlKem.AArch64.Only [.x21, .x22] s t ∧
      t.gpr .x21 = s.gpr .x4 ∧ t.gpr .x22 = s.gpr .x5 := by
  open VG.Proof.MlKem.AArch64 in
  refine wp_addImm (by decide) fun u hu h21 => wp_addImm (by decide) fun t ht h22 => wp_nil ?_
  exact ⟨(hu.trans ht).mono (by simp), by rw [ht.get .x21, h21, BitVec.add_zero],
    by rw [h22, BitVec.add_zero, hu.get .x5]⟩

theorem setup_verify_inputs {p : Params} (hp : Sign.Ok3 p)
    {σ s : State} (hpre : (verifyWithCacheContract p (Verify.OptimizedSelected.selectedAbi) 112).pre σ)
    (hs : VG.Proof.MlKem.AArch64.Only [.x21, .x22] (signInner σ) s)
    (h21 : s.gpr .x21 = σ.gpr .x4) (h22 : s.gpr .x22 = σ.gpr .x5) (hy : s.syms = σ.syms) :
    (verifyCoreK p).pre s ∧ vPk p s = vPk p σ ∧
      vMu s = vMu σ ∧ vSig p s = vSig p σ := by
  obtain ⟨pre, roots, cached⟩ := shared_verify_input hp hpre
  obtain e0 : s.gpr .x0 = σ.gpr .x0 := hs.get .x0
  obtain e1 : s.gpr .x1 = σ.gpr .x1 := hs.get .x1
  obtain e2 : s.gpr .x2 = σ.gpr .x2 := hs.get .x2
  obtain e3 : s.gpr .x3 = σ.gpr .x3 := hs.get .x3
  have er : s.rd = σ.rd := hs.rd
  have ew : s.wr = σ.wr := hs.wr
  obtain esp : s.sp = σ.sp - 32 := hs.sp.trans (signInner_sp σ)
  obtain hframe : Frame [below σ.sp 32] σ.mem s.mem := by rw [hs.mem]; exact signInner_frame σ
  obtain hsmall : Region.Sub (below σ.sp 32) (below σ.sp 112) := below_sub (by decide) (by decide)
  obtain hstack : Region.Sub (below s.sp 80) (below σ.sp 112) := by
    rw [esp]
    exact below_below σ.sp 32 80
  have p0 := pre.1
  sig_pre [verifyContract, verifySig, abi, VG.AArch64.argRegs] at p0
  obtain ⟨hsp, _, hwr, d1, d2, d3, k1, k2, k3, k4, n1, n2, n3, n4⟩ := p0
  obtain hpk : vPk p s = vPk p σ := by
    rw [vPk, vPk, e0]
    exact MlKem.bytesAt_frame hframe (fun R hR => by
      obtain rfl := List.mem_singleton.mp hR
      exact (k1.sub_left hsmall).symm) (by rcases hp with rfl | rfl | rfl <;> decide)
  obtain hmu : vMu s = vMu σ := by
    rw [vMu, vMu, e1]
    exact MlKem.bytesAt_frame hframe (fun R hR => by
      obtain rfl := List.mem_singleton.mp hR
      exact (k2.sub_left hsmall).symm) (by decide)
  obtain hsig : vSig p s = vSig p σ := by
    rw [vSig, vSig, e2]
    exact MlKem.bytesAt_frame hframe (fun R hR => by
      obtain rfl := List.mem_singleton.mp hR
      exact (k3.sub_left hsmall).symm) (by rcases hp with rfl | rfl | rfl <;> decide)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hpk, hmu, hsig⟩
  · sig_pre [verifyContract, verifySig, abi, VG.AArch64.argRegs]
    rw [ew, e0, e1, e2, e3]
    refine ⟨?_, (by simp only [vInputs, e0, e1, e2]), hwr, d1, d2, d3, k1.sub_left hstack, k2.sub_left hstack,
      k3.sub_left hstack, k4.sub_left hstack, n1, n2, n3, n4⟩
    rw [esp]
    change 80 ≤ (σ.sp - BitVec.ofNat 64 32).toNat
    rw [toNat_sub_ofNat' (by omega_using [hsp])]
    omega_using [hsp]
  · intro R hR
    rw [er]
    apply pre.2 R
    simpa only [vInputs, e0, e1, e2] using hR
  · have hr := roots
    exact ⟨staticTable_reframe hr.forward hframe (fun R hR => by
        obtain rfl := List.mem_singleton.mp hR
        exact hr.forward.stack.sub_right hsmall) er ew hy hstack,
      staticTable_reframe hr.inverse hframe (fun R hR => by
        obtain rfl := List.mem_singleton.mp hR
        exact hr.inverse.stack.sub_right hsmall) er ew hy hstack⟩
  · intro hn
    obtain hc := cached (show σ.gpr .x5 ≠ 0 by rwa [h22] at hn)
    obtain e21 : s.gpr .x21 = (verifyingMetadata σ).gpr .x21 := by
      simpa [verifyingMetadata, State.write] using h21
    obtain hc' : PublicCache p 80 σ s := cache_reframe hc hframe (fun R hR => by
      obtain rfl := List.mem_singleton.mp hR
      exact hc.stack.sub_right hsmall) e21 er ew hstack
    change ReadCache p.k 80 (fun r => VG.Proof.MlDsa.Verify.t1Hat (vPk p s) r) s
    rw [hpk]
    exact hc'

theorem verify_frame_guards {p : Params} {σ s : State} (pre : vPre p 112 σ)
    {offset : Nat} (ho : offset ≤ 32) (hw : s.wr = σ.wr)
    (hsp : s.sp = σ.sp - BitVec.ofNat 64 offset) :
    16 ≤ s.sp.toNat ∧ ∀ R ∈ s.wr, Region.Disjoint ⟨s.sp - 16, 16⟩ R := by
  have hp := pre.1
  sig_pre [verifyContract, verifySig, abi, VG.AArch64.argRegs] at hp
  obtain ⟨hstack, _, hwr, _, _, _, _, _, _, k4, _, _, _, _⟩ := hp
  obtain hsub : Region.Sub (⟨s.sp - 16, 16⟩ : Region) (below σ.sp 112) := by
    obtain h1 := below_below σ.sp offset 16
    obtain h2 := below_sub (sp := σ.sp) (a := 16 + offset) (b := 112) (by omega_using [ho]) (by decide)
    rw [hsp]
    exact fun a ha => h2 a (h1 a ha)
  refine ⟨?_, ?_⟩
  · rw [hsp, toNat_sub_ofNat' (by omega_using [ho, hstack])]
    omega_using [ho, hstack]
  · intro R hR
    rw [hw, hwr] at hR
    obtain rfl := List.mem_singleton.mp hR
    exact k4.sub_left hsub

theorem verify_withCacheMain_correct (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Sign.Ok3 p)
    (σ : State) (hpre : (verifyWithCacheContract p (Verify.OptimizedSelected.selectedAbi) 112).pre σ) :
    ∃ tr t, Exec isa (Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain v.callee
      (VG.Impl.MlDsa.AArch64.KeyGen.primsWith v.callee) p) σ tr t ∧ abiPreserved σ t ∧
      (verifyWithCacheContract p (Verify.OptimizedSelected.selectedAbi) 112).post σ t := by
  obtain pre := (shared_verify_input hp hpre).1
  obtain hd := common_frame_bounds (verify_core_dle v p).le
  obtain g0 := verify_frame_guards (s := σ) pre (offset := 0) (by decide) rfl (by simp)
  obtain g1 := verify_frame_guards (s := pushState .x21 σ) pre (offset := 16) (by decide) rfl rfl
  obtain main : WP isa (Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain v.callee
      (VG.Impl.MlDsa.AArch64.KeyGen.primsWith v.callee) p) σ
      fun t => abiPreserved σ t ∧ (verifyWithCacheContract p (Verify.OptimizedSelected.selectedAbi) 112).post σ t := by
    unfold Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain
    refine WP.saving g0.1 g0.2 ?_ (by
      simpa only [Impl.StackScratch.AArch64.saving, Code.aarch64Depth, Instr.frameUnits, Nat.zero_max, Nat.max_zero] using hd.1)
    refine WP.saving g1.1 g1.2 ?_ (by
      simpa only [Impl.StackScratch.AArch64.saving, Code.aarch64Depth, Instr.frameUnits, Nat.zero_max, Nat.max_zero] using hd.2)
    refine WP.seq (WP.mono_syms (verify_metadata_setup (signInner σ)) fun s ⟨hs, h21, h22⟩ hy => ?_)
    obtain ⟨hcore, hpk, hmu, hsig⟩ := setup_verify_inputs hp hpre hs h21 h22 hy
    obtain ⟨tr, t, he, habi, hpost⟩ := verify_core_correct v hp s hcore
    refine ⟨tr, t, he, fun _ _ _ _ _ _ => ⟨⟨?_, rfl, ?_⟩, ?_⟩⟩
    · intro r hr
      by_cases e21 : r = .x21
      · subst r; simp [State.write]
      by_cases e22 : r = .x22
      · subst r; simp [State.write]
      simp only [State.write, e21, e22, ite_false]
      rw [habi.1 r hr, hs.get r (by simp [e21, e22])]
      rfl
    · intro r hr
      exact (habi.2.2 r hr).trans (hs.vcs r hr)
    · change ((t.gpr .x0).setWidth 32 = 1 ∧ ∃ b, verifyMu p b (vPk p s) (vMu s) (vSig p s) = some true) ∨
        ((t.gpr .x0).setWidth 32 = 0 ∧ verifyMu p minBounds (vPk p s) (vMu s) (vSig p s) ≠ some true) at hpost
      rw [hpk, hmu, hsig] at hpost
      have hab : Verify.OptimizedSelected.selectedAbi = abi.withConsts Sign.signRootConsts := rfl
      rw [hab]
      sig_post [verifyWithCacheContract, verifyWithCacheSig, verifySig, abi, VG.AArch64.argRegs,
        Abi.withConsts, Sign.signRootConsts_eq]
      simpa [vPk, vMu, vSig, State.write] using hpost
  obtain ⟨tr, t, he, habi, hpost⟩ := main
  exact ⟨tr, t, he, habi, hpost⟩

theorem shared_verify_pub {p : Params} {x y : State}
    (h : (verifyWithCacheContract p (Verify.OptimizedSelected.selectedAbi) 112).pub x y) :
    vPub p 112 x y ∧ (x.gpr .x4 = y.gpr .x4 ∧ x.gpr .x5 = y.gpr .x5) ∧ Sign.RootSymbolsEq x y := by
  have hab : Verify.OptimizedSelected.selectedAbi = abi.withConsts Sign.signRootConsts := rfl
  rw [hab] at h
  sig_pub_keep [verifyWithCacheContract, verifyWithCacheSig, verifySig, abi, VG.AArch64.argRegs,
    Abi.withConsts, Sign.signRootConsts_eq] at h
  obtain ⟨hsp, hd, hf, hi, hb, h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ⟨h4, h5⟩, ⟨hf, hi⟩⟩
  sig_pub [vPub, verifyContract, verifySig, abi, VG.AArch64.argRegs]
  exact ⟨hsp, hd, hb, h0, h1, h2, h3⟩

def SharedVerifyRel (p : Params) (x y : State) : Prop :=
  (verifyWithCacheContract p (Verify.OptimizedSelected.selectedAbi) 112).pre x ∧
  (verifyWithCacheContract p (Verify.OptimizedSelected.selectedAbi) 112).pre y ∧
  (verifyWithCacheContract p (Verify.OptimizedSelected.selectedAbi) 112).pub x y

theorem setup_verify_pub {p : Params} (hp : Sign.Ok3 p)
    {σ τ x y : State} (h : SharedVerifyRel p σ τ)
    (hx : VG.Proof.MlKem.AArch64.Only [.x21, .x22] (signPushed σ) x)
    (hy : VG.Proof.MlKem.AArch64.Only [.x21, .x22] (signPushed τ) y)
    (x21 : x.gpr .x21 = σ.gpr .x4) (x22 : x.gpr .x22 = σ.gpr .x5)
    (y21 : y.gpr .x21 = τ.gpr .x4) (y22 : y.gpr .x22 = τ.gpr .x5)
    (xs : x.syms = σ.syms) (ys : y.syms = τ.syms) (dx : x.dit = σ.dit) (dy : y.dit = τ.dit) :
    (verifyCoreK p).pub (x.withRegions σ.rd σ.wr) (y.withRegions τ.rd τ.wr) := by
  obtain nx := setup_verify_inputs hp h.1 (sign_setup_narrow hx) x21 x22 xs
  obtain ny := setup_verify_inputs hp h.2.1 (sign_setup_narrow hy) y21 y22 ys
  obtain ⟨pub, ⟨h4, h5⟩, roots⟩ := shared_verify_pub h.2.2
  obtain ⟨hsp, hpk, hmu, hsig, h0, h1, h2, h3⟩ := vPub_eq pub
  obtain esp : x.sp = y.sp := by
    rw [hx.sp, hy.sp]
    change (σ.sp - 16) - 16 = (τ.sp - 16) - 16
    rw [hsp]
  refine ⟨?_, ?_, ?_⟩
  · sig_pub [vPub, verifyContract, verifySig, abi, VG.AArch64.argRegs]
    refine ⟨esp, dx.trans ((vPub_dit pub).trans dy.symm), ?_, ?_, ?_, ?_, ?_⟩
    · change leakBytes (vPk p _ ++ vMu _ ++ vSig p _) = leakBytes (vPk p _ ++ vMu _ ++ vSig p _)
      have xpk : vPk p x = vPk p σ := nx.2.1
      have xmu : vMu x = vMu σ := nx.2.2.1
      have xsig : vSig p x = vSig p σ := nx.2.2.2
      have ypk : vPk p y = vPk p τ := ny.2.1
      have ymu : vMu y = vMu τ := ny.2.2.1
      have ysig : vSig p y = vSig p τ := ny.2.2.2
      rw [xpk, xmu, xsig, ypk, ymu, ysig, hpk, hmu, hsig]
    · exact (hx.get .x0).trans (h0.trans (hy.get .x0).symm)
    · exact (hx.get .x1).trans (h1.trans (hy.get .x1).symm)
    · exact (hx.get .x2).trans (h2.trans (hy.get .x2).symm)
    · exact (hx.get .x3).trans (h3.trans (hy.get .x3).symm)
  · simpa only [Sign.RootSymbolsEq, State.withRegions, xs, ys] using roots
  · refine ⟨fun r hr => ?_, esp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact x21.trans (h4.trans y21.symm)
    · exact x22.trans (h5.trans y22.symm)

theorem verify_withCacheMain_ct (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Sign.Ok3 p) :
    ConstantTime isa (verifyWithCacheContract p (Verify.OptimizedSelected.selectedAbi) 112).pre
      (verifyWithCacheContract p (Verify.OptimizedSelected.selectedAbi) 112).pub
      (Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain v.callee (Impl.MlDsa.AArch64.KeyGen.primsWith v.callee) p) := by
  obtain hs : ∀ x y, SharedVerifyRel p x y → x.sp = y.sp := by
    intro x y h
    exact (vPub_eq (shared_verify_pub h.2.2).1).1
  obtain trace : RelCT isa (SharedVerifyRel p)
      (Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain v.callee (Impl.MlDsa.AArch64.KeyGen.primsWith v.callee) p)
      (fun _ _ => True) := by
    unfold Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain
    refine frame_tr hs (frame_tr (pushRel_sp hs) (R := fun _ _ => True) ?_)
    intro a b ta tb a' b' h ex ey
    rcases h with ⟨a1, b1, ⟨σ, τ, h, rfl, rfl⟩, rfl, rfl⟩
    cases ex with
    | seq ax bx =>
      cases ey with
      | seq ay by' =>
        obtain pub := shared_verify_pub h.2.2
        obtain hsp := (vPub_eq pub.1).1
        have h5 := pub.2.1.1
        have h6 := pub.2.1.2
        obtain ht : RelCT isa (fun x y => AArch64.Taint.Agree (AArch64.Taint.ofRegs [.x4, .x5]) x y)
            (.block [.addImm .x .x21 .x4 0, .addImm .x .x22 .x5 0]) (fun _ _ => True) :=
          taintRel [.x4, .x5] (fun _ _ h => ⟨h.1, fun r hr => h.2 r (AArch64.Taint.mem_ofRegs.mpr hr)⟩) (by taint_decide)
        obtain agree : AArch64.Taint.Agree (AArch64.Taint.ofRegs [.x4, .x5])
            (signPushed σ) (signPushed τ) := by
          refine ⟨?_, fun r hr => ?_⟩
          · change (σ.sp - 16) - 16 = (τ.sp - 16) - 16
            rw [hsp]
          · simp only [AArch64.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            exacts [h5, h6]
        obtain hmeta := (ht _ _ _ _ _ _ agree ax ay).1
        obtain ⟨_, x, exx, hx, x21, x22⟩ := verify_metadata_setup (signPushed σ)
        obtain ⟨_, y, eyy, hy, y21, y22⟩ := verify_metadata_setup (signPushed τ)
        obtain exeq := (Exec.det ax exx).2
        obtain eyeq := (Exec.det ay eyy).2
        rw [exeq] at ax bx
        rw [eyeq] at ay by'
        obtain xs0 := VG.AArch64.Exec.syms ax
        have xs : x.syms = σ.syms := xs0
        obtain ys0 := VG.AArch64.Exec.syms ay
        have ys : y.syms = τ.syms := ys0
        obtain nx := setup_verify_inputs hp h.1 (sign_setup_narrow hx) x21 x22 xs
        obtain ny := setup_verify_inputs hp h.2.1 (sign_setup_narrow hy) y21 y22 ys
        obtain rx : Covers (σ.rd ++ σ.wr) (x.rd ++ x.wr) := by
          rw [hx.rd, hx.wr]
          exact Covers.append (Covers.refl _) (signPushed_wr_cover σ)
        obtain ry : Covers (τ.rd ++ τ.wr) (y.rd ++ y.wr) := by
          rw [hy.rd, hy.wr]
          exact Covers.append (Covers.refl _) (signPushed_wr_cover τ)
        obtain wx : Covers σ.wr x.wr := by rw [hx.wr]; exact signPushed_wr_cover σ
        obtain wy : Covers τ.wr y.wr := by rw [hy.wr]; exact signPushed_wr_cover τ
        have px : (verifyCoreK p).pre (x.withRegions σ.rd σ.wr) := nx.1
        have py : (verifyCoreK p).pre (y.withRegions τ.rd τ.wr) := ny.1
        obtain ⟨u, eu⟩ := trace_narrow (verify_core_correct v hp) px rx wx bx
        obtain ⟨w, ew⟩ := trace_narrow (verify_core_correct v hp) py ry wy by'
        obtain hp' := setup_verify_pub hp h hx hy x21 x22 y21 y22
          xs ys (by have := Exec.dit (c := .block [.addImm .x .x21 .x4 0, .addImm .x .x22 .x5 0]) (by decide) ax; exact this)
          (by have := Exec.dit (c := .block [.addImm .x .x21 .x4 0, .addImm .x .x22 .x5 0]) (by decide) ay; exact this)
        obtain hc := verify_core_ct v hp _ _ _ _ _ _ px py hp' eu ew
        exact ⟨by rw [hmeta, hc], trivial⟩
  intro x y tx ty x' y' hx hy hpub ex ey
  exact (trace _ _ _ _ _ _ ⟨hx, hy, hpub⟩ ex ey).1

def sharedVerifySatWith (p : Params) (m : Mem) : State :=
  { Verify.Optimized.verifySatWith p m with
    rd := (Verify.Optimized.baseSat p).rd ++ [⟨0, 0⟩] ++ (Verify.Optimized.verifySatWith p m).rd.drop 3 }

theorem sharedVerifySatWith_pre (p : Params) (hp : Sign.Ok3 p) (m : Mem)
    {W : Nat} (hW : W = 112 ∨ W = 128)
    (hf : ∀ j < 488, m.readW (1048576 + BitVec.ofNat 64 (8 * j)) 64 =
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD j 0)
    (hi : ∀ j < 488, m.readW (1052480 + BitVec.ofNat 64 (8 * j)) 64 =
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD j 0) :
    (verifyWithCacheContract p (abi.withConsts Sign.signRootConsts) W).pre (sharedVerifySatWith p m) := by
  obtain old := Verify.Optimized.verifySatWith_pre p hp m hf hi
  have held : Abi.constsHeld m (fun name =>
      if name = "VG_MLDSA_NTT_EXPANDED" then 1048576 else 1052480) Sign.signRootConsts := old.1.2.2.1
  obtain regions : Abi.constRegions (fun name =>
      if name = "VG_MLDSA_NTT_EXPANDED" then 1048576 else 1052480) Sign.signRootConsts =
      [⟨1048576, 3904⟩, ⟨1052480, 3904⟩] := by
    rw [Sign.signRootConsts_eq]
    simp only [Abi.constRegions, List.map_cons, List.map_nil,
      VG.Proof.MlDsa.AArch64.Optimized.TableConstants.staticNttWords_length, VG.Proof.MlDsa.AArch64.Optimized.InverseTable.expandedWords_length]
    rfl
  rcases hp with rfl | rfl | rfl <;> rcases hW with rfl | rfl
  all_goals
    apply Sig.contract_pre_of_check (sig := verifyWithCacheSig _)
      (A := abi.withConsts Sign.signRootConsts) (writeArgs := true) (stack := _)
    · simp only [Sig.check, sharedVerifySatWith, Verify.Optimized.verifySatWith, Verify.Optimized.baseSat,
        Sign.signRootConsts_eq, Abi.withConsts, abi, verifyWithCacheSig, verifySig]
      simp only [Sig.words, Param.words, ArgWord.bits, IntTy.bits,
        List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.length_cons, List.length_nil]
      simp only [VG.AArch64.argRegs, List.length_cons, List.length_nil,
        Nat.reduceAdd, show (6 : Nat) ≤ 8 by decide, ↓reduceIte]
      simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil]
      dsimp only [Sig.bufs, Sig.lists, Sig.alignedBufs, Elem.size]
      rfl
    · change (_ ≤ (524288#64).toNat ∧ _ ∧ _ ∧ _ ∧ _) ∧ _
      refine ⟨⟨by decide, ?_, held, ?_, ?_⟩, Or.inl rfl⟩
      all_goals
        simp only [sharedVerifySatWith, Verify.Optimized.verifySatWith, Verify.Optimized.baseSat,
          abi, regions, stackBelow, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        sig_and_intros
        all_goals first | rfl | exact Region.disjoint_of_sep (by decide) | decide +kernel

theorem shared_verify_sat {p : Params} (hp : Sign.Ok3 p) {W : Nat} (hW : W = 112 ∨ W = 128) :
    ∃ s, (verifyWithCacheContract p (Verify.OptimizedSelected.selectedAbi) W).pre s := by
  have hab : Verify.OptimizedSelected.selectedAbi = abi.withConsts Sign.signRootConsts := rfl
  rw [hab]
  obtain roots := (Sign.pairedRoots_entry (by decide) (Sign.pairedSign_sat hp)).2.1
  exact ⟨sharedVerifySatWith p (Sign.pairedSignSat p).mem,
    sharedVerifySatWith_pre p hp _ hW roots.forward.held roots.inverse.held⟩

theorem verify_withCacheMain_verified (v : VG.Proof.Sha3.AArch64.Permutation) (p : Params) (hp : Sign.Ok3 p) :
    Verified AArch64.target (Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain v.callee
      (VG.Impl.MlDsa.AArch64.KeyGen.primsWith v.callee) p)
      (verifyWithCacheContract p (Verify.OptimizedSelected.selectedAbi) 112) :=
  ⟨verify_withCacheMain_correct v hp, verify_withCacheMain_ct v hp, shared_verify_sat hp (.inl rfl)⟩

theorem verify_withCache_verified (v : VG.Proof.Sha3.AArch64.Permutation) (p : Params) (hp : Sign.Ok3 p) :
    Verified AArch64.target (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache v.callee
      (VG.Impl.MlDsa.AArch64.KeyGen.primsWith v.callee) p)
      (verifyWithCacheContract p (Verify.OptimizedSelected.selectedAbi) 128) :=
  Proof.Sha3.AArch64.Verified.linkL (FrameAbi.abi.withConsts _) (verifyWithCache_local p _) (Nat.le_of_ble_eq_true rfl) _
    (verify_withCacheMain_verified v p hp) (shared_verify_sat hp (.inr rfl))

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## Ordinary and prepared operation entry points -/

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlKem.AArch64
open VG.Impl.MlDsa.AArch64.Call (lea movV)

def operationSetup (p : Params) (sign prepared : Bool) : List Instr :=
  if sign then
    if prepared then lea .x5 .x0 p.skLen ++ movV .x6 (1024 * (p.ℓ + 2 * p.k))
    else [.addImm .x .x5 .x0 0] ++ movV .x6 0
  else
    if prepared then lea .x4 .x0 p.pkLen ++ movV .x5 (1024 * p.k)
    else [.addImm .x .x4 .x0 0] ++ movV .x5 0

theorem movV_noWriteDit {d : Reg} (h29 : d ≠ .x29) (v : Nat) : ∀ i ∈ movV d v, i.writesDit = false := by
  intro i hi
  unfold movV Impl.Tbl.AArch64.const64 at hi
  (repeat' split at hi) <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;>
    rcases hi with rfl | rfl | rfl | rfl <;> cases d <;> first | rfl | exact absurd rfl h29

theorem lea_noWriteDit {d : Reg} (h29 : d ≠ .x29) (b : Reg) (off : Nat) : ∀ i ∈ lea d b off, i.writesDit = false := by
  intro i hi
  unfold lea at hi
  split at hi
  · simp only [List.mem_singleton] at hi; subst hi; cases d <;> first | rfl | exact absurd rfl h29
  · rcases List.mem_append.mp hi with hi | hi
    · exact movV_noWriteDit h29 off i hi
    · simp only [List.mem_singleton] at hi; subst hi; cases d <;> first | rfl | exact absurd rfl h29

/-- The setup never writes PSTATE.DIT (`Exec.dit`). -/
theorem operationSetup_noWriteDit (p : Params) (sign prepared : Bool) :
    (Code.block (operationSetup p sign prepared) : Prog isa).all (fun i => !i.writesDit) = true := by
  simp only [Code.all, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  intro i hi
  unfold operationSetup at hi
  split at hi <;> split at hi <;> rcases List.mem_append.mp hi with hi | hi
  all_goals first
    | exact lea_noWriteDit (by decide) _ _ i hi
    | exact movV_noWriteDit (by decide) _ i hi
    | (simp only [List.mem_singleton] at hi; subst hi; rfl)

theorem operationSetup_ok (p : Params) (sign prepared : Bool) (s : State) :
    WP isa (.block (operationSetup p sign prepared)) s fun t =>
      Only (if sign then [.x5, .x6] else [.x4, .x5]) s t ∧
      t.gpr (if sign then .x5 else .x4) = s.gpr .x0 +
        BitVec.ofNat 64 (if prepared then (if sign then p.skLen else p.pkLen) else 0) ∧
      t.gpr (if sign then .x6 else .x5) = BitVec.ofNat 64
        (if prepared then 1024 * (if sign then p.ℓ + 2 * p.k else p.k) else 0) := by
  cases sign <;> cases prepared
  all_goals simp only [operationSetup, Bool.false_eq_true, ↓reduceIte]
  · refine wp_addImm (by decide) fun u hu h4 => movV_ok .x5 0 fun t ht h5 => wp_nil ?_
    exact ⟨(hu.trans ht).mono (by simp), by rw [ht.get .x4, h4], h5⟩
  · refine lea_ok (by decide) p.pkLen fun u hu h4 => ?_
    rw [← List.append_nil (movV .x5 (1024 * p.k))]
    refine movV_ok .x5 (1024 * p.k) fun t ht h5 => wp_nil ?_
    exact ⟨(hu.trans ht).mono (by simp), by rw [ht.get .x4, h4], h5⟩
  · refine wp_addImm (by decide) fun u hu h5 => movV_ok .x6 0 fun t ht h6 => wp_nil ?_
    exact ⟨(hu.trans ht).mono (by simp), by rw [ht.get .x5, h5], h6⟩
  · refine lea_ok (by decide) p.skLen fun u hu h5 => ?_
    rw [← List.append_nil (movV .x6 (1024 * (p.ℓ + 2 * p.k)))]
    refine movV_ok .x6 (1024 * (p.ℓ + 2 * p.k)) fun t ht h6 => wp_nil ?_
    exact ⟨(hu.trans ht).mono (by simp), by rw [ht.get .x5, h5], h6⟩

theorem sign_withCacheMain_dle (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params}
    (hp : Sign.Ok3 p) : Message.DLe 7
      (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain v.callee (Sign.primsWith v.callee) p) := by
  obtain hd := (core_dle v hp).le
  exact ⟨by simpa only [Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain, Impl.StackScratch.AArch64.saving, Nat.max_zero,
    Code.aarch64Depth, Nat.zero_max, Instr.frameUnits] using Nat.add_le_add_right hd 2, by
    simp only [Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain, Impl.StackScratch.AArch64.saving, Code.all, (core_dle v hp).nd, Bool.and_true]
    rfl⟩

theorem verify_withCacheMain_dle (v : VG.Proof.Sha3.AArch64.Permutation) (p : Params) : Message.DLe 7
      (Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain v.callee
        (VG.Impl.MlDsa.AArch64.KeyGen.primsWith v.callee) p) := by
  obtain hd := (verify_core_dle v p).le
  exact ⟨by simpa only [Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain, Impl.StackScratch.AArch64.saving, Nat.max_zero,
    Code.aarch64Depth, Nat.zero_max, Instr.frameUnits] using Nat.add_le_add_right hd 2, by
    simp only [Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain, Impl.StackScratch.AArch64.saving, Code.all, (verify_core_dle v p).nd,
      Bool.and_true]
    rfl⟩

theorem link_dle {fr : Impl.Frame.AArch64.Frames} {c : Prog isa} (h : Message.DLe 7 c) : Message.DLe 8 (Impl.Sha3.AArch64.link fr c) :=
  ⟨by have := h.le; rw [Proof.Sha3.AArch64.depth_link]; split <;> omega_using [this],
    (Proof.Sha3.AArch64.noDit_link fr c).trans h.nd⟩

theorem sign_withCache_dle (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params}
    (hp : Sign.Ok3 p) : Message.DLe 8
      (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache v.callee (Sign.primsWith v.callee) p) :=
  link_dle (sign_withCacheMain_dle v hp)

theorem verify_withCache_dle (v : VG.Proof.Sha3.AArch64.Permutation) (p : Params) : Message.DLe 8
      (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache v.callee
        (VG.Impl.MlDsa.AArch64.KeyGen.primsWith v.callee) p) :=
  link_dle (verify_withCacheMain_dle v p)

theorem prepared_public_cache_frame {p : Params} {m m' : Mem} {key : Addr} {W : List Region}
    (h : PreparedPublicKey p m key) (hf : Frame W m m')
    (hd : ∀ R ∈ W, (⟨key, preparedPublicKeyBytes p⟩ : Region).Disjoint R)
    (hb : preparedPublicKeyBytes p < 2 ^ 32) :
    CachedPublicPolys p m' (key + BitVec.ofNat 64 p.pkLen)
      (VG.Spec.Sha3.bytesAt m' key p.pkLen) := by
  obtain hs : Region.Sub (⟨key, p.pkLen⟩ : Region) ⟨key, preparedPublicKeyBytes p⟩ :=
    Region.sub_prefix (by simp only [preparedPublicKeyBytes]; omega_using [])
  obtain hk := VG.Proof.MlKem.bytesAt_frame hf (fun R hR => (hd R hR).sub_left hs)
    (by simp only [preparedPublicKeyBytes] at hb; omega_using [hb])
  intro i hi
  change PolyIs m' ((key + BitVec.ofNat 64 p.pkLen) + BitVec.ofNat 64 (4 * n * i)) _
  rw [VG.Offset.add_add, hk]
  exact VG.Proof.MlDsa.Verify.polyIs_frame hf (fun R hR => (hd R hR).sub_left
    (by
      change Region.Sub ⟨key + BitVec.ofNat 64 (p.pkLen + 4 * n * i), 1024⟩ _
      apply VG.Offset.sub_base key
      simp only [preparedPublicKeyBytes, n]
      omega_using [hi])) (VG.Proof.MlDsa.preparedPublicKey_iff.1 h i hi)

theorem prepared_secret_cache_frame {p : Params} {m m' : Mem} {key : Addr} {W : List Region}
    (h : PreparedSecretKey p m key) (hf : Frame W m m')
    (hd : ∀ R ∈ W, (⟨key, preparedSecretKeyBytes p⟩ : Region).Disjoint R)
    (hb : preparedSecretKeyBytes p < 2 ^ 32) :
    CachedSecretPolys p m' (key + BitVec.ofNat 64 p.skLen)
      (VG.Spec.Sha3.bytesAt m' key p.skLen) := by
  obtain hs : Region.Sub (⟨key, p.skLen⟩ : Region) ⟨key, preparedSecretKeyBytes p⟩ :=
    Region.sub_prefix (by simp only [preparedSecretKeyBytes]; omega_using [])
  obtain hk := VG.Proof.MlKem.bytesAt_frame hf (fun R hR => (hd R hR).sub_left hs)
    (by simp only [preparedSecretKeyBytes] at hb; omega_using [hb])
  intro i hi
  change PolyIs m' ((key + BitVec.ofNat 64 p.skLen) + BitVec.ofNat 64 (4 * n * i)) _
  rw [VG.Offset.add_add, hk]
  exact VG.Proof.MlDsa.Verify.polyIs_frame hf (fun R hR => (hd R hR).sub_left
    (by
      change Region.Sub ⟨key + BitVec.ofNat 64 (p.skLen + 4 * n * i), 1024⟩ _
      apply VG.Offset.sub_base key
      simp only [preparedSecretKeyBytes, n]
      omega_using [hi])) (VG.Proof.MlDsa.preparedSecretKey_iff.1 h i hi)

def verifyEntryRd (p : Params) (s : State) : List Region :=
  [⟨s.gpr .x0, p.pkLen⟩, ⟨s.gpr .x1, 64⟩, ⟨s.gpr .x2, p.sigLen⟩,
    ⟨s.gpr .x4, (s.gpr .x5).toNat⟩]

theorem empty_disjoint (a : Addr) (r : Region) : (⟨a, 0⟩ : Region).Disjoint r := by
  intro x hx _
  simp only [Region.Contains] at hx
  omega_using [hx]

theorem verify_empty_pre {p : Params} {σ s : State}
    (pre : (verifyContract p abi 144).pre σ)
    (o : Linked [.x4, .x5] σ s)
    (h4 : s.gpr .x4 = σ.gpr .x0) (h5 : s.gpr .x5 = 0) :
    (verifyWithCacheContract p abi 128).pre
      (s.callEntry.withRegions (verifyEntryRd p s) σ.wr) := by
  sig_pre [verifyContract, verifySig, abi, VG.AArch64.argRegs] at pre
  sig_split pre
  rename_i sp rd wr d1 d2 d3 k1 k2 k3 k4 n1 n2 n3
  have n4 := pre
  obtain e0 : s.gpr .x0 = σ.gpr .x0 := o.get .x0 (by decide)
  obtain e1 : s.gpr .x1 = σ.gpr .x1 := o.get .x1 (by decide)
  obtain e2 : s.gpr .x2 = σ.gpr .x2 := o.get .x2 (by decide)
  obtain e3 : s.gpr .x3 = σ.gpr .x3 := o.get .x3 (by decide)
  have esp : s.sp = σ.sp - 16 := o.sp
  obtain ks : Region.Sub (below s.sp 128) (below σ.sp 144) := by
    rw [esp]
    exact below_below σ.sp 16 128
  obtain sn : 128 ≤ s.sp.toNat := by
    rw [esp]
    change 128 ≤ (σ.sp - BitVec.ofNat 64 16).toNat
    rw [toNat_sub_ofNat' (by omega_using [sp])]
    omega_using [sp]
  sig_pre [verifyWithCacheContract, verifyWithCacheSig, verifySig, abi, VG.AArch64.argRegs]
  simp only [verifyEntryRd, h4, h5,
    e0, e1, e2, e3, show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
  exact ⟨sn, True.intro, wr, d1, d2, d3, (empty_disjoint _ _).symm,
    k1.sub_left ks, k2.sub_left ks, k3.sub_left ks, k4.sub_left ks,
    (empty_disjoint _ _).symm, n1, n2, n3, n4,
    by have := (σ.gpr .x0).isLt; omega_using [], Or.inl True.intro⟩

theorem verify_prepared_pre {p : Params} (hp : Sign.Ok3 p) {σ s : State}
    (pre : (preparedVerifyContract p abi 144).pre σ)
    (o : Linked [.x4, .x5] σ s)
    (h4 : s.gpr .x4 = σ.gpr .x0 + BitVec.ofNat 64 p.pkLen)
    (h5 : s.gpr .x5 = BitVec.ofNat 64 (1024 * p.k)) :
    (verifyWithCacheContract p abi 128).pre
      (s.callEntry.withRegions (verifyEntryRd p s) σ.wr) := by
  sig_pre [preparedVerifyContract, preparedVerifySig, abi, VG.AArch64.argRegs] at pre
  sig_split pre
  rename_i sp rd wr d1 d2 d3 k1 k2 k3 k4 n1 n2 n3 n4
  have cached := pre
  obtain hb : preparedPublicKeyBytes p < 2 ^ 32 := by
    rcases hp with rfl | rfl | rfl <;> decide
  have hn : n = 256 := rfl
  obtain small : 1024 * p.k < 2 ^ 64 := by rcases hp with rfl | rfl | rfl <;> decide
  obtain e0 : s.gpr .x0 = σ.gpr .x0 := o.get .x0 (by decide)
  obtain e1 : s.gpr .x1 = σ.gpr .x1 := o.get .x1 (by decide)
  obtain e2 : s.gpr .x2 = σ.gpr .x2 := o.get .x2 (by decide)
  obtain e3 : s.gpr .x3 = σ.gpr .x3 := o.get .x3 (by decide)
  have esp : s.sp = σ.sp - 16 := o.sp
  obtain ks : Region.Sub (below s.sp 128) (below σ.sp 144) := by
    rw [esp]
    exact below_below σ.sp 16 128
  obtain keyPrefix : Region.Sub (⟨σ.gpr .x0, p.pkLen⟩ : Region)
      ⟨σ.gpr .x0, preparedPublicKeyBytes p⟩ := Region.sub_prefix (by
    simp only [preparedPublicKeyBytes]; omega_using [])
  obtain suffix : Region.Sub (⟨σ.gpr .x0 + BitVec.ofNat 64 p.pkLen, 1024 * p.k⟩ : Region)
      ⟨σ.gpr .x0, preparedPublicKeyBytes p⟩ := Offset.sub_base _ (by
    simp only [preparedPublicKeyBytes, hn]; omega_using [])
  obtain sn : 128 ≤ s.sp.toNat := by
    rw [esp]
    change 128 ≤ (σ.sp - BitVec.ofNat 64 16).toNat
    rw [toNat_sub_ofNat' (by omega_using [sp])]
    omega_using [sp]
  obtain cache : CachedPublicPolys p s.mem (σ.gpr .x0 + BitVec.ofNat 64 p.pkLen)
      (Spec.Sha3.bytesAt s.mem (σ.gpr .x0) p.pkLen) := by
    apply prepared_public_cache_frame cached (W := [below σ.sp 16]) ?_ ?_ hb
    · exact o.frame
    · intro R hR
      obtain rfl := List.mem_singleton.mp hR
      exact (k1.sub_left (below_sub (by decide) (by decide))).symm
  obtain nkey : (σ.gpr .x0).toNat + p.pkLen ≤ 2 ^ 64 := by
    simp only [preparedPublicKeyBytes] at n1
    omega_using [n1]
  obtain nsuffix : (σ.gpr .x0 + BitVec.ofNat 64 p.pkLen).toNat + 1024 * p.k ≤ 2 ^ 64 := by
    obtain bound : (σ.gpr .x0 + BitVec.ofNat 64 p.pkLen).toNat ≤
        (σ.gpr .x0).toNat + p.pkLen := by
      rw [Offset.toNat_add_ofNat]
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left (Nat.mod_le _ _) _)
    simp only [preparedPublicKeyBytes, hn] at n1
    omega_using [bound, n1]
  sig_pre [verifyWithCacheContract, verifyWithCacheSig, verifySig, abi, VG.AArch64.argRegs]
  simp only [verifyEntryRd, h4, h5,
    e0, e1, e2, e3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  refine ⟨sn, True.intro, wr, d1.sub_left keyPrefix, d2, d3,
    (d1.sub_left suffix).symm, (k1.sub_left ks).sub_right keyPrefix,
    k2.sub_left ks, k3.sub_left ks, k4.sub_left ks,
    (k1.sub_left ks).sub_right suffix, nkey, n2, n3, n4, nsuffix, Or.inr ⟨?_, cache⟩⟩
  rw [hn]

def signEntryRd (p : Params) (s : State) : List Region :=
  [⟨s.gpr .x0, p.skLen⟩, ⟨s.gpr .x1, 64⟩, ⟨s.gpr .x2, 32⟩,
    ⟨s.gpr .x5, (s.gpr .x6).toNat⟩]

theorem sign_empty_pre {p : Params} {σ s : State}
    (pre : (signContract p abi 144).pre σ)
    (o : Linked [.x5, .x6] σ s)
    (h5 : s.gpr .x5 = σ.gpr .x0) (h6 : s.gpr .x6 = 0) :
    (signWithCacheContract p abi 128).pre
      (s.callEntry.withRegions (signEntryRd p s) σ.wr) := by
  sig_pre [signContract, signSig, abi, VG.AArch64.argRegs] at pre
  sig_split pre
  rename_i sp rd wr d1 d2 d3 d4 d5 d6 d7 k1 k2 k3 k4 k5 n1 n2 n3 n4
  have n5 := pre
  obtain e0 : s.gpr .x0 = σ.gpr .x0 := o.get .x0 (by decide)
  obtain e1 : s.gpr .x1 = σ.gpr .x1 := o.get .x1 (by decide)
  obtain e2 : s.gpr .x2 = σ.gpr .x2 := o.get .x2 (by decide)
  obtain e3 : s.gpr .x3 = σ.gpr .x3 := o.get .x3 (by decide)
  obtain e4 : s.gpr .x4 = σ.gpr .x4 := o.get .x4 (by decide)
  have esp : s.sp = σ.sp - 16 := o.sp
  obtain ks : Region.Sub (below s.sp 128) (below σ.sp 144) := by
    rw [esp]
    exact below_below σ.sp 16 128
  obtain sn : 128 ≤ s.sp.toNat := by
    rw [esp]
    change 128 ≤ (σ.sp - BitVec.ofNat 64 16).toNat
    rw [toNat_sub_ofNat' (by omega_using [sp])]
    omega_using [sp]
  sig_pre [signWithCacheContract, signWithCacheSig, signSig, abi, VG.AArch64.argRegs]
  simp only [signEntryRd, h5, h6, e0, e1, e2, e3, e4,
    show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
  exact ⟨sn, True.intro, wr, d1, d2, d3, d4, d5, d6, d7,
    (empty_disjoint _ _).symm, (empty_disjoint _ _).symm,
    k1.sub_left ks, k2.sub_left ks, k3.sub_left ks, k4.sub_left ks, k5.sub_left ks,
    (empty_disjoint _ _).symm, n1, n2, n3, n4, n5,
    by have := (σ.gpr .x0).isLt; omega_using [], Or.inl True.intro⟩

theorem sign_prepared_pre {p : Params} (hp : Sign.Ok3 p) {σ s : State}
    (pre : (preparedSignContract p abi 144).pre σ)
    (o : Linked [.x5, .x6] σ s)
    (h5 : s.gpr .x5 = σ.gpr .x0 + BitVec.ofNat 64 p.skLen)
    (h6 : s.gpr .x6 = BitVec.ofNat 64 (1024 * (p.ℓ + 2 * p.k))) :
    (signWithCacheContract p abi 128).pre
      (s.callEntry.withRegions (signEntryRd p s) σ.wr) := by
  sig_pre [preparedSignContract, preparedSignSig, abi, VG.AArch64.argRegs] at pre
  sig_split pre
  rename_i sp rd wr d1 d2 d3 d4 d5 d6 d7 k1 k2 k3 k4 k5 n1 n2 n3 n4 n5
  have cached := pre
  obtain hb : preparedSecretKeyBytes p < 2 ^ 32 := by
    rcases hp with rfl | rfl | rfl <;> decide
  have hn : n = 256 := rfl
  obtain small : 1024 * (p.ℓ + 2 * p.k) < 2 ^ 64 := by rcases hp with rfl | rfl | rfl <;> decide
  obtain e0 : s.gpr .x0 = σ.gpr .x0 := o.get .x0 (by decide)
  obtain e1 : s.gpr .x1 = σ.gpr .x1 := o.get .x1 (by decide)
  obtain e2 : s.gpr .x2 = σ.gpr .x2 := o.get .x2 (by decide)
  obtain e3 : s.gpr .x3 = σ.gpr .x3 := o.get .x3 (by decide)
  obtain e4 : s.gpr .x4 = σ.gpr .x4 := o.get .x4 (by decide)
  have esp : s.sp = σ.sp - 16 := o.sp
  obtain ks : Region.Sub (below s.sp 128) (below σ.sp 144) := by
    rw [esp]
    exact below_below σ.sp 16 128
  obtain keyPrefix : Region.Sub (⟨σ.gpr .x0, p.skLen⟩ : Region)
      ⟨σ.gpr .x0, preparedSecretKeyBytes p⟩ := Region.sub_prefix (by
    simp only [preparedSecretKeyBytes]; omega_using [])
  obtain suffix : Region.Sub (⟨σ.gpr .x0 + BitVec.ofNat 64 p.skLen, 1024 * (p.ℓ + 2 * p.k)⟩ : Region)
      ⟨σ.gpr .x0, preparedSecretKeyBytes p⟩ := Offset.sub_base _ (by
    simp only [preparedSecretKeyBytes, hn]; omega_using [])
  obtain sn : 128 ≤ s.sp.toNat := by
    rw [esp]
    change 128 ≤ (σ.sp - BitVec.ofNat 64 16).toNat
    rw [toNat_sub_ofNat' (by omega_using [sp])]
    omega_using [sp]
  obtain cache : CachedSecretPolys p s.mem (σ.gpr .x0 + BitVec.ofNat 64 p.skLen)
      (Spec.Sha3.bytesAt s.mem (σ.gpr .x0) p.skLen) := by
    apply prepared_secret_cache_frame cached (W := [below σ.sp 16]) ?_ ?_ hb
    · exact o.frame
    · intro R hR
      obtain rfl := List.mem_singleton.mp hR
      exact (k1.sub_left (below_sub (by decide) (by decide))).symm
  obtain nkey : (σ.gpr .x0).toNat + p.skLen ≤ 2 ^ 64 := by
    simp only [preparedSecretKeyBytes] at n1
    omega_using [n1]
  obtain nsuffix : (σ.gpr .x0 + BitVec.ofNat 64 p.skLen).toNat + 1024 * (p.ℓ + 2 * p.k) ≤ 2 ^ 64 := by
    obtain bound : (σ.gpr .x0 + BitVec.ofNat 64 p.skLen).toNat ≤
        (σ.gpr .x0).toNat + p.skLen := by
      rw [Offset.toNat_add_ofNat]
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left (Nat.mod_le _ _) _)
    simp only [preparedSecretKeyBytes, hn] at n1
    omega_using [bound, n1]
  sig_pre [signWithCacheContract, signWithCacheSig, signSig, abi, VG.AArch64.argRegs]
  simp only [signEntryRd, h5, h6, e0, e1, e2, e3, e4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  refine ⟨sn, True.intro, wr, d1.sub_left keyPrefix, d2.sub_left keyPrefix,
    d3, d4, d5, d6, d7, (d1.sub_left suffix).symm, (d2.sub_left suffix).symm,
    (k1.sub_left ks).sub_right keyPrefix, k2.sub_left ks, k3.sub_left ks,
    k4.sub_left ks, k5.sub_left ks, (k1.sub_left ks).sub_right suffix,
    nkey, n2, n3, n4, n5, nsuffix, Or.inr ⟨?_, cache⟩⟩
  rw [hn]

def rawVerifyK (p : Params) (prepared : Bool) (A : Abi isa) (W : Nat := 144) : Contract isa :=
  if prepared then preparedVerifyContract p A W else verifyContract p A W

def rawVerifyBytes (p : Params) (prepared : Bool) : Nat :=
  if prepared then preparedPublicKeyBytes p else p.pkLen

theorem verify_entry_layout {p : Params} {prepared : Bool} {σ : State}
    (pre : (rawVerifyK p prepared abi).pre σ) :
    144 ≤ σ.sp.toNat ∧
    σ.rd = [⟨σ.gpr .x0, rawVerifyBytes p prepared⟩, ⟨σ.gpr .x1, 64⟩, ⟨σ.gpr .x2, p.sigLen⟩] ∧
    σ.wr = [⟨σ.gpr .x3, scratchWords p * 8⟩] ∧
    (below σ.sp 144).Disjoint ⟨σ.gpr .x0, rawVerifyBytes p prepared⟩ ∧
    (below σ.sp 144).Disjoint ⟨σ.gpr .x1, 64⟩ ∧
    (below σ.sp 144).Disjoint ⟨σ.gpr .x2, p.sigLen⟩ ∧
    (below σ.sp 144).Disjoint ⟨σ.gpr .x3, scratchWords p * 8⟩ := by
  cases prepared
  all_goals
    simp only [rawVerifyK, rawVerifyBytes, Bool.false_eq_true, ↓reduceIte] at pre ⊢
    sig_pre [verifyContract, verifySig, preparedVerifyContract, preparedVerifySig,
      abi, VG.AArch64.argRegs] at pre
    exact ⟨pre.1, pre.2.1, pre.2.2.1, pre.2.2.2.2.2.2.1,
      pre.2.2.2.2.2.2.2.1, pre.2.2.2.2.2.2.2.2.1, pre.2.2.2.2.2.2.2.2.2.1⟩

theorem verify_entry_pre {p : Params} (hp : Sign.Ok3 p) {prepared : Bool} {σ s : State}
    (pre : (rawVerifyK p prepared abi).pre σ)
    (o : Linked [.x4, .x5] σ s)
    (h4 : s.gpr .x4 = σ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.pkLen else 0))
    (h5 : s.gpr .x5 = BitVec.ofNat 64 (if prepared then 1024 * p.k else 0)) :
    (verifyWithCacheContract p abi 128).pre
      (s.callEntry.withRegions (verifyEntryRd p s) σ.wr) := by
  cases prepared
  · exact verify_empty_pre pre o (by simpa using h4) h5
  · exact verify_prepared_pre hp pre o h4 h5

theorem verify_entry_covers {p : Params} {prepared : Bool} {σ s : State}
    (pre : (rawVerifyK p prepared abi).pre σ)
    (o : Linked [.x4, .x5] σ s)
    (h4 : s.gpr .x4 = σ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.pkLen else 0))
    (h5 : s.gpr .x5 = BitVec.ofNat 64 (if prepared then 1024 * p.k else 0)) :
    Covers (verifyEntryRd p s ++ σ.wr) (s.rd ++ s.wr) := by
  obtain layout := verify_entry_layout pre
  obtain e0 : s.gpr .x0 = σ.gpr .x0 := o.get .x0 (by decide)
  obtain e1 : s.gpr .x1 = σ.gpr .x1 := o.get .x1 (by decide)
  obtain e2 : s.gpr .x2 = σ.gpr .x2 := o.get .x2 (by decide)
  apply Covers.append
  · apply Covers.of_sub
    intro R hR
    simp only [verifyEntryRd, List.mem_cons, List.not_mem_nil, or_false] at hR
    rw [o.rd, layout.2.1]
    rcases hR with rfl | rfl | rfl | rfl
    · refine ⟨⟨σ.gpr .x0, rawVerifyBytes p prepared⟩, by simp, 0, ?_, ?_⟩
      · simpa using e0
      · cases prepared <;> simp [rawVerifyBytes, preparedPublicKeyBytes]
    · exact ⟨⟨σ.gpr .x1, 64⟩, by simp, 0, by simpa using e1, Nat.le_refl _⟩
    · exact ⟨⟨σ.gpr .x2, p.sigLen⟩, by simp, 0, by simpa using e2, by change 0 + p.sigLen ≤ p.sigLen; omega_using []⟩
    · refine ⟨⟨σ.gpr .x0, rawVerifyBytes p prepared⟩, by simp,
        (if prepared then p.pkLen else 0), h4, ?_⟩
      rw [h5]
      cases prepared
      · change 0 + (0 : BitVec 64).toNat ≤ p.pkLen
        exact Nat.zero_le _
      · have hm : (BitVec.ofNat 64 (1024 * p.k)).toNat ≤ 1024 * p.k := Nat.mod_le _ _
        simp only [rawVerifyBytes, ↓reduceIte, preparedPublicKeyBytes, n]
        omega_using [hm]
  · rw [o.wr]
    exact Covers.refl _

theorem save_input_bytes {σ : State} {m : Mem} (hm : Frame [below σ.sp 16] σ.mem m) {key : Addr} {len : Nat}
    (hd : (below σ.sp 144).Disjoint ⟨key, len⟩) (hb : len ≤ 2 ^ 64) :
    Spec.Sha3.bytesAt m key len = Spec.Sha3.bytesAt σ.mem key len := by
  apply VG.Proof.MlKem.bytesAt_frame hm ?_ hb
  intro R hR
  obtain rfl := List.mem_singleton.mp hR
  exact (hd.sub_left (below_sub (by decide) (by decide))).symm

theorem operation_call_bounds {code : Prog isa} (hd : Message.DLe 8 code) :
    16 * code.aarch64Depth + 16 < 2 ^ 64 ∧ 16 * code.aarch64Depth < 2 ^ 64 := by
  have bound := hd.le
  omega_using [bound]

theorem verify_entry_snapshots {p : Params} (hp : Sign.Ok3 p) {prepared : Bool} {σ s : State}
    (pre : (rawVerifyK p prepared abi).pre σ)
    (o : Linked [.x4, .x5] σ s) :
    Spec.Sha3.bytesAt s.mem (s.gpr .x0) p.pkLen = Spec.Sha3.bytesAt σ.mem (σ.gpr .x0) p.pkLen ∧
    Spec.Sha3.bytesAt s.mem (s.gpr .x1) 64 = Spec.Sha3.bytesAt σ.mem (σ.gpr .x1) 64 ∧
    Spec.Sha3.bytesAt s.mem (s.gpr .x2) p.sigLen = Spec.Sha3.bytesAt σ.mem (σ.gpr .x2) p.sigLen := by
  obtain layout := verify_entry_layout pre
  obtain e0 : s.gpr .x0 = σ.gpr .x0 := o.get .x0 (by decide)
  obtain e1 : s.gpr .x1 = σ.gpr .x1 := o.get .x1 (by decide)
  obtain e2 : s.gpr .x2 = σ.gpr .x2 := o.get .x2 (by decide)
  obtain keySub : Region.Sub (⟨σ.gpr .x0, p.pkLen⟩ : Region)
      ⟨σ.gpr .x0, rawVerifyBytes p prepared⟩ := Region.sub_prefix (by
    cases prepared <;> simp [rawVerifyBytes, preparedPublicKeyBytes])
  obtain keyB : p.pkLen ≤ 2 ^ 64 := by rcases hp with rfl | rfl | rfl <;> decide
  obtain sigB : p.sigLen ≤ 2 ^ 64 := by rcases hp with rfl | rfl | rfl <;> decide
  simp only [e0, e1, e2]
  exact ⟨save_input_bytes o.frame (layout.2.2.2.1.sub_right keySub) keyB,
    save_input_bytes o.frame layout.2.2.2.2.1 (by decide), save_input_bytes o.frame layout.2.2.2.2.2.1 sigB⟩

theorem verify_entry_pub {p : Params} (hp : Sign.Ok3 p) {prepared : Bool} {σ τ x y : State}
    (px : (rawVerifyK p prepared abi).pre σ) (py : (rawVerifyK p prepared abi).pre τ)
    (pub : (rawVerifyK p prepared abi).pub σ τ)
    (ox : Linked [.x4, .x5] σ x)
    (oy : Linked [.x4, .x5] τ y)
    (x4 : x.gpr .x4 = σ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.pkLen else 0))
    (x5 : x.gpr .x5 = BitVec.ofNat 64 (if prepared then 1024 * p.k else 0))
    (y4 : y.gpr .x4 = τ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.pkLen else 0))
    (y5 : y.gpr .x5 = BitVec.ofNat 64 (if prepared then 1024 * p.k else 0))
    (dx : x.dit = σ.dit) (dy : y.dit = τ.dit) :
    (verifyWithCacheContract p abi 128).pub
      (x.callEntry.withRegions (verifyEntryRd p x) σ.wr)
      (y.callEntry.withRegions (verifyEntryRd p y) τ.wr) := by
  obtain hd : σ.dit = τ.dit := by
    cases prepared
    all_goals
      simp only [rawVerifyK, Bool.false_eq_true, ↓reduceIte] at pub
      sig_pub_keep [verifyContract, verifySig, preparedVerifyContract, preparedVerifySig,
        abi, VG.AArch64.argRegs] at pub
      exact pub.2.1
  obtain snapsX := verify_entry_snapshots hp px ox
  obtain snapsY := verify_entry_snapshots hp py oy
  obtain base : σ.sp = τ.sp ∧
      leakBytes (Spec.Sha3.bytesAt σ.mem (σ.gpr .x0) p.pkLen ++
        Spec.Sha3.bytesAt σ.mem (σ.gpr .x1) 64 ++ Spec.Sha3.bytesAt σ.mem (σ.gpr .x2) p.sigLen) =
      leakBytes (Spec.Sha3.bytesAt τ.mem (τ.gpr .x0) p.pkLen ++
        Spec.Sha3.bytesAt τ.mem (τ.gpr .x1) 64 ++ Spec.Sha3.bytesAt τ.mem (τ.gpr .x2) p.sigLen) ∧
      σ.gpr .x0 = τ.gpr .x0 ∧ σ.gpr .x1 = τ.gpr .x1 ∧ σ.gpr .x2 = τ.gpr .x2 ∧ σ.gpr .x3 = τ.gpr .x3 := by
    cases prepared
    all_goals
      simp only [rawVerifyK, Bool.false_eq_true, ↓reduceIte] at pub
      sig_pub [verifyContract, verifySig, preparedVerifyContract, preparedVerifySig,
        abi, VG.AArch64.argRegs] at pub
      exact pub
  sig_pub [verifyWithCacheContract, verifyWithCacheSig, verifySig, abi, VG.AArch64.argRegs]
  refine ⟨?_, dx.trans (hd.trans dy.symm), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ox.sp, oy.sp]
    exact congrArg (· - 16) base.1
  · rw [snapsX.1, snapsX.2.1, snapsX.2.2, snapsY.1, snapsY.2.1, snapsY.2.2]
    exact base.2.1
  · exact (ox.get .x0 (by decide)).trans (base.2.2.1.trans (oy.get .x0 (by decide)).symm)
  · exact (ox.get .x1 (by decide)).trans (base.2.2.2.1.trans (oy.get .x1 (by decide)).symm)
  · exact (ox.get .x2 (by decide)).trans (base.2.2.2.2.1.trans (oy.get .x2 (by decide)).symm)
  · exact (ox.get .x3 (by decide)).trans (base.2.2.2.2.2.trans (oy.get .x3 (by decide)).symm)
  · rw [x4, y4, base.2.2.1]
  · rw [x5, y5]

theorem operationSetup_tr {p : Params} (hp : Sign.Ok3 p) (sign prepared : Bool) :
    RelCT isa (SameIn [.x0]) (.block (operationSetup p sign prepared)) (fun _ _ => True) := by
  apply taintRel [.x0] (hc := .block []) (fun _ _ h => ⟨h.2, h.1⟩)
  rcases hp with rfl | rfl | rfl <;> cases sign <;> cases prepared <;>
    simp only [operationSetup, Bool.false_eq_true, ↓reduceIte] <;> taint_decide

theorem verify_entry_bases {p : Params} {prepared : Bool} {x y : State}
    (h : (rawVerifyK p prepared abi).pub x y) : SameIn [.x0] x y := by
  cases prepared
  all_goals
    simp only [rawVerifyK, Bool.false_eq_true, ↓reduceIte] at h
    sig_pub [verifyContract, verifySig, preparedVerifyContract, preparedVerifySig,
      abi, VG.AArch64.argRegs] at h
    exact ⟨fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact h.2.2.1, h.1⟩

def rawVerifySat (p : Params) (prepared : Bool) (m : Mem) : State where
  gpr r := match r with | .x0 => 0x10000 | .x1 => 0x20000 | .x2 => 0x30000 | .x3 => 0x40000 | _ => 0
  sp := 0x1000000
  mem := m
  rd := [⟨0x10000, rawVerifyBytes p prepared⟩, ⟨0x20000, 64⟩, ⟨0x30000, p.sigLen⟩]
  wr := [⟨0x40000, scratchWords p * 8⟩]

theorem raw_verify_sat_pre {p : Params} (hp : Sign.Ok3 p) {m : Mem} {W : Nat} (hW : W = 144 ∨ W = 224)
    (prepared : Bool) (cache : prepared = true → PreparedPublicKey p m 0x10000) :
    (rawVerifyK p prepared abi W).pre (rawVerifySat p prepared m) := by
  cases prepared
  · rcases hp with rfl | rfl | rfl <;> rcases hW with rfl | rfl
    all_goals
      simp only [rawVerifyK, Bool.false_eq_true, ↓reduceIte]
      sig_pre [verifyContract, verifySig, abi, VG.AArch64.argRegs]
      simp only [rawVerifyBytes, Bool.false_eq_true, ↓reduceIte]
      sig_and_intros
      all_goals first | rfl | exact Region.disjoint_of_sep (by decide) | decide +kernel
  · have cached := cache rfl
    rcases hp with rfl | rfl | rfl <;> rcases hW with rfl | rfl
    all_goals
      simp only [rawVerifyK, ↓reduceIte]
      sig_pre [preparedVerifyContract, preparedVerifySig, abi, VG.AArch64.argRegs]
      simp only [rawVerifyBytes, ↓reduceIte]
      sig_and_intros
      all_goals first | exact cached | rfl | exact Region.disjoint_of_sep (by decide) | decide +kernel

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## Restoring constant-table preconditions at shared calls -/

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.AArch64.Sign

theorem sign_cache_pre_extend {p : Params} {s : State}
    (h : (signWithCacheContract p abi 128).pre (s.withRegions (signEntryRd p s) s.wr))
    (hr : StaticRoots 128 s) (rp : PairedRoots 128 s)
    (hd : s.rd = signEntryRd p s ++
      [⟨s.syms "VG_MLDSA_NTT_EXPANDED",3904⟩,⟨s.syms "VG_MLDSA_INV_FOLDED",3904⟩,
        ⟨s.syms "VG_MLDSA_INV_PAIR",4096⟩]) :
    (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 128).pre s := by
  sig_pre [signWithCacheContract, signWithCacheSig, signSig, abi, VG.AArch64.argRegs] at h
  sig_pre [signWithCacheContract, signWithCacheSig, signSig, abi, VG.AArch64.argRegs,
    Abi.withConsts, pairedSignRootConsts_eq, Abi.constRegions, Abi.constsHeld,
    TableConstants.staticNttWords_length, InverseTable.expandedWords_length,
    PairedTable.expandedWords_length, stackBelow]
  obtain ⟨sp, _rd, wr, d1, d2, d3, d4, d5, d6, d7, dc1, dc2,
    k1, k2, k3, k4, k5, kc, n1, n2, n3, n4, n5, nc, cache⟩ := h
  exact ⟨sp,by rw [hd]; rfl,hr.forward.held,hr.inverse.held,rp.held,
    hr.forward.fit,hr.forward.writable,hr.forward.stack,hr.inverse.fit,hr.inverse.writable,
    hr.inverse.stack,rp.fit,rp.writable,rp.stack,hr.forward.aligned,hr.inverse.aligned,
    rp.aligned,by rw [hd]; rfl,wr,d1,d2,d3,d4,d5,d6,d7,dc1,dc2,
    k1,k2,k3,k4,k5,kc,n1,n2,n3,n4,n5,nc,cache⟩

theorem verify_cache_pre_extend {p : Params} {s : State}
    (h : (verifyWithCacheContract p abi 128).pre (s.withRegions (verifyEntryRd p s) s.wr))
    (hr : StaticRoots 128 s)
    (hd : s.rd = verifyEntryRd p s ++
      [⟨s.syms "VG_MLDSA_NTT_EXPANDED",3904⟩,⟨s.syms "VG_MLDSA_INV_FOLDED",3904⟩]) :
    (verifyWithCacheContract p (abi.withConsts signRootConsts) 128).pre s := by
  sig_pre [verifyWithCacheContract, verifyWithCacheSig, verifySig, abi, VG.AArch64.argRegs] at h
  sig_pre [verifyWithCacheContract, verifyWithCacheSig, verifySig, abi, VG.AArch64.argRegs,
    Abi.withConsts, signRootConsts_eq, Abi.constRegions, Abi.constsHeld,
    TableConstants.staticNttWords_length, InverseTable.expandedWords_length, stackBelow]
  obtain ⟨sp, _rd, wr, d1, d2, d3, dc, k1, k2, k3, k4, kc, n1, n2, n3, n4, nc, cache⟩ := h
  exact ⟨sp,by rw [hd]; rfl,hr.forward.held,hr.inverse.held,hr.forward.fit,
    hr.forward.writable,hr.forward.stack,hr.inverse.fit,hr.inverse.writable,
    hr.inverse.stack,hr.forward.aligned,hr.inverse.aligned,by rw [hd]; rfl,
    wr,d1,d2,d3,dc,k1,k2,k3,k4,kc,n1,n2,n3,n4,nc,cache⟩
end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlKem.AArch64 (Only)

theorem operation_static_roots {R : List Reg} {σ s : State}
    (h : StaticRoots 144 σ) (o : Linked R σ s) (hy : s.syms = σ.syms) :
    StaticRoots 128 s := by
  obtain stackSub : Region.Sub (below s.sp 128) (below σ.sp 144) := by
    rw [o.sp]
    exact below_below σ.sp 16 128
  have pass {nm : String} {ws : List (BitVec 64)} (ht : StaticTable 144 nm ws σ) :
      StaticTable 128 nm ws s := by
    apply staticTable_reframe ht o.frame ?_ o.rd o.wr hy stackSub
    intro T hT
    obtain rfl := List.mem_singleton.mp hT
    exact ht.stack.sub_right (below_sub (by decide) (by decide))
  exact ⟨pass h.forward, pass h.inverse⟩

theorem operation_paired_roots {R : List Reg} {σ s : State}
    (h : PairedRoots 144 σ) (o : Linked R σ s) (hy : s.syms = σ.syms) :
    PairedRoots 128 s := by
  obtain stackSub : Region.Sub (below s.sp 128) (below σ.sp 144) := by
    rw [o.sp]
    exact below_below σ.sp 16 128
  apply pairedRoots_reframe h o.frame ?_ o.rd o.wr hy stackSub
  intro T hT
  obtain rfl := List.mem_singleton.mp hT
  exact h.stack.sub_right (below_sub (by decide) (by decide))

theorem operation_table_reborrow {S : Nat} {nm : String} {ws : List (BitVec 64)}
    {s : State} {rd wr : List Region} (h : StaticTable S nm ws s)
    (hm : (⟨s.syms nm, 3904⟩ : Region) ∈ rd) (hw : Covers wr s.wr) :
    StaticTable S nm ws (s.callEntry.withRegions rd wr) := by
  refine ⟨h.held, h.fit, ?_, ?_, h.stack, h.aligned⟩
  · exact Covers.one ⟨⟨s.syms nm, 3904⟩, List.mem_append_left _ hm, Region.contains_self _ _⟩
  · intro T hT
    exact h.apart_write (hw T.base T.len ⟨T, hT, Region.contains_self _ _⟩)

theorem operation_pair_reborrow {S : Nat} {s : State} {rd wr : List Region}
    (h : PairedRoots S s) (hm : (⟨s.syms "VG_MLDSA_INV_PAIR", 4096⟩ : Region) ∈ rd)
    (hw : Covers wr s.wr) : PairedRoots S (s.callEntry.withRegions rd wr) := by
  refine ⟨h.held, h.fit, ?_, ?_, h.stack, h.aligned⟩
  · exact Covers.one ⟨⟨s.syms "VG_MLDSA_INV_PAIR", 4096⟩,
      List.mem_append_left _ hm, Region.contains_self _ _⟩
  · intro T hT
    exact h.apart_write (hw T.base T.len ⟨T, hT, Region.contains_self _ _⟩)

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Optimized

def rawVerifyRd (p : Params) (prepared : Bool) (s : State) : List Region :=
  [⟨s.gpr .x0, rawVerifyBytes p prepared⟩, ⟨s.gpr .x1, 64⟩, ⟨s.gpr .x2, p.sigLen⟩]

def verifyRootRd (s : State) : List Region :=
  [⟨s.syms "VG_MLDSA_NTT_EXPANDED", 3904⟩, ⟨s.syms "VG_MLDSA_INV_FOLDED", 3904⟩]

theorem raw_verify_constants {p : Params} {prepared : Bool} {σ : State}
    (pre : (rawVerifyK p prepared (abi.withConsts signRootConsts)).pre σ) :
    (rawVerifyK p prepared abi).pre (σ.withRegions (rawVerifyRd p prepared σ) σ.wr) ∧
    StaticRoots 144 σ ∧ σ.rd = rawVerifyRd p prepared σ ++ verifyRootRd σ := by
  cases prepared
  all_goals
    simp only [rawVerifyK, Bool.false_eq_true, ↓reduceIte] at pre ⊢
    sig_pre [verifyContract, verifySig, preparedVerifyContract, preparedVerifySig,
      abi, VG.AArch64.argRegs, Abi.withConsts, signRootConsts_eq, Abi.constRegions,
      Abi.constsHeld, TableConstants.staticNttWords_length,
      InverseTable.expandedWords_length, stackBelow] at pre
    obtain ⟨sp, hd, hf, hi, hff, hfw, hfs, hif, hiw, his, hfa, hia, ht, hw,
      d1, d2, d3, k1, k2, k3, k4, n1, n2, n3, tail⟩ := pre
    obtain rd := (List.take_append_drop (σ.rd.length - 2) σ.rd).symm
    rw [ht, hd] at rd
    refine ⟨?_, ⟨⟨hf, hff, ?_, hfw, hfs, hfa⟩, ⟨hi, hif, ?_, hiw, his, hia⟩⟩, rd⟩
    · sig_pre [verifyContract, verifySig, preparedVerifyContract, preparedVerifySig,
        abi, VG.AArch64.argRegs]
      exact ⟨sp, rfl, hw, d1, d2, d3, k1, k2, k3, k4, n1, n2, n3, tail⟩
    · apply Covers.one
      exact ⟨⟨σ.syms "VG_MLDSA_NTT_EXPANDED", 3904⟩,
        List.mem_append_left _ (by rw [rd]; simp), Region.contains_self _ _⟩
    · apply Covers.one
      exact ⟨⟨σ.syms "VG_MLDSA_INV_FOLDED", 3904⟩,
        List.mem_append_left _ (by rw [rd]; simp), Region.contains_self _ _⟩

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlKem.AArch64 (Only)

theorem operation_reset_rd {R : List Reg} {σ s : State}
    (o : Linked R σ s) (rd : List Region) :
    Linked R (σ.withRegions rd σ.wr) (s.withRegions rd σ.wr) :=
  ⟨o.gpr, o.frame, rfl, rfl, o.sp, o.vcs⟩

theorem verify_entry_constants_pre {p : Params} (hp : Ok3 p) {prepared : Bool} {σ s : State}
    (pre : (rawVerifyK p prepared (abi.withConsts signRootConsts)).pre σ)
    (o : Linked [.x4, .x5] σ s) (hy : s.syms = σ.syms)
    (h4 : s.gpr .x4 = σ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.pkLen else 0))
    (h5 : s.gpr .x5 = BitVec.ofNat 64 (if prepared then 1024 * p.k else 0)) :
    (verifyWithCacheContract p (abi.withConsts signRootConsts) 128).pre
      (s.callEntry.withRegions (verifyEntryRd p s ++ verifyRootRd s) σ.wr) := by
  obtain resources := raw_verify_constants pre
  obtain ob := operation_reset_rd o (rawVerifyRd p prepared σ)
  obtain base := verify_entry_pre hp resources.1 ob h4 h5
  obtain roots := operation_static_roots resources.2.1 o hy
  obtain hw : Covers σ.wr s.wr := by rw [o.wr]; exact Covers.refl _
  obtain ntt : (⟨s.syms "VG_MLDSA_NTT_EXPANDED", 3904⟩ : Region) ∈
      verifyEntryRd p s ++ verifyRootRd s := by simp [verifyRootRd]
  obtain inv : (⟨s.syms "VG_MLDSA_INV_FOLDED", 3904⟩ : Region) ∈
      verifyEntryRd p s ++ verifyRootRd s := by simp [verifyRootRd]
  obtain borrowed : StaticRoots 128
      (s.callEntry.withRegions (verifyEntryRd p s ++ verifyRootRd s) σ.wr) :=
    ⟨operation_table_reborrow roots.forward ntt hw,
      operation_table_reborrow roots.inverse inv hw⟩
  apply verify_cache_pre_extend ?_ borrowed rfl
  simpa only [State.callEntry_withRegions, State.withRegions_withRegions,
    verifyEntryRd, State.withRegions_gpr, State.withRegions_wr,
    State.callEntry_gpr _ (r := .x0) (by decide),
    State.callEntry_gpr _ (r := .x1) (by decide),
    State.callEntry_gpr _ (r := .x2) (by decide),
    State.callEntry_gpr _ (r := .x4) (by decide),
    State.callEntry_gpr _ (r := .x5) (by decide)] using base

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlKem.AArch64 (Only)

theorem verify_entry_constants_covers {p : Params} {prepared : Bool} {σ s : State}
    (pre : (rawVerifyK p prepared (abi.withConsts signRootConsts)).pre σ)
    (o : Linked [.x4, .x5] σ s) (hy : s.syms = σ.syms)
    (h4 : s.gpr .x4 = σ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.pkLen else 0))
    (h5 : s.gpr .x5 = BitVec.ofNat 64 (if prepared then 1024 * p.k else 0)) :
    Covers ((verifyEntryRd p s ++ verifyRootRd s) ++ σ.wr) (s.rd ++ s.wr) := by
  obtain resources := raw_verify_constants pre
  obtain ob := operation_reset_rd o (rawVerifyRd p prepared σ)
  obtain base := verify_entry_covers resources.1 ob h4 h5
  obtain lift : Covers (rawVerifyRd p prepared σ ++ σ.wr) (s.rd ++ s.wr) := by
    rw [o.rd, o.wr]
    change Covers (rawVerifyRd p prepared σ ++ σ.wr) (σ.rd ++ σ.wr)
    apply Covers.append
    · apply Covers.of_mem
      intro T hT
      rw [resources.2.2]
      exact List.mem_append_left _ hT
    · exact Covers.refl _
  obtain baseRead : Covers (verifyEntryRd p s) (s.rd ++ s.wr) := by
    intro a n ⟨T, hT, hC⟩
    apply lift a n
    exact base a n ⟨T, List.mem_append_left _ hT, hC⟩
  obtain rootRead : Covers (verifyRootRd s) (s.rd ++ s.wr) := by
    apply Covers.left
    apply Covers.of_mem
    intro T hT
    rw [o.rd, resources.2.2]
    apply List.mem_append_right
    simpa only [verifyRootRd, hy] using hT
  exact Covers.append_left (Covers.append_left baseRead rootRead)
    (Covers.right (by rw [o.wr]; exact Covers.refl _))

theorem verify_entry_constants_correct {p : Params} (hp : Sign.Ok3 p) {fr : Impl.Frame.AArch64.Frames} {name : String}
    {code : Prog isa} (hv : ∀ σ, (verifyWithCacheContract p (abi.withConsts signRootConsts) 128).pre σ →
      ∃ tr t, Exec isa code σ tr t ∧ abiPreserved σ t ∧
        (verifyWithCacheContract p (abi.withConsts signRootConsts) 128).post σ t)
    (hd : Message.DLe 8 code) (prepared : Bool) (σ : State)
    (pre : (rawVerifyK p prepared (abi.withConsts signRootConsts)).pre σ) :
    ∃ tr t, Exec isa (Impl.MlDsa.AArch64.PreparedKey.Verify.entry fr name code p prepared) σ tr t ∧
      abiPreserved σ t ∧ (rawVerifyK p prepared (abi.withConsts signRootConsts)).post σ t := by
  obtain layout := verify_entry_layout (raw_verify_constants pre).1
  obtain depth := (operation_call_bounds hd).1
  obtain guard : ∀ R ∈ σ.rd ++ σ.wr, (below σ.sp 16).Disjoint R := by
    have resources := raw_verify_constants pre
    have hw : σ.wr = [⟨σ.gpr .x3, scratchWords p * 8⟩] := layout.2.2.1
    have hs : (below σ.sp 16).Sub (below σ.sp 144) := below_sub (by decide) (by decide)
    intro R hR
    rw [resources.2.2, hw] at hR
    simp only [rawVerifyRd, verifyRootRd, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl
    · exact layout.2.2.2.1.sub_left hs
    · exact layout.2.2.2.2.1.sub_left hs
    · exact layout.2.2.2.2.2.1.sub_left hs
    · exact resources.2.1.forward.stack.symm.sub_left hs
    · exact resources.2.1.inverse.stack.symm.sub_left hs
    · exact layout.2.2.2.2.2.2.sub_left hs
  obtain main : WP isa (Impl.MlDsa.AArch64.PreparedKey.Verify.entry fr name code p prepared) σ
      fun t => abiPreserved σ t ∧ (rawVerifyK p prepared (abi.withConsts signRootConsts)).post σ t := by
    unfold Impl.MlDsa.AArch64.PreparedKey.Verify.entry
    refine Proof.Sha3.AArch64.WP.linkFrame (Nat.le_trans (by decide) layout.1) guard (fun q m hm => ?_) (by
      simpa only [Code.aarch64Depth, Nat.zero_max] using depth)
    change WP isa (.seq (.block (operationSetup p false prepared)) (.call name code)) (Proof.Sha3.AArch64.entered σ q m) _
    refine WP.seq (WP.mono_syms (operationSetup_ok p false prepared _) fun s hs sy => ?_)
    have o := (Linked.enter hm).only hs.1
    obtain hc := verify_entry_constants_covers pre o sy hs.2.1 hs.2.2
    obtain hcpre := verify_entry_constants_pre hp pre o sy hs.2.1 hs.2.2
    obtain hw : Covers σ.wr s.wr := by rw [o.wr]; exact Covers.refl _
    refine WP.callFV hv hcpre hc hw (fun t hr ht hsp hf hcs hvs post s' L => ?_) (operation_call_bounds hd).2
    refine ⟨⟨L.kept (p := q) (m := m) fun r hR h30 => ?_, L.sp, fun r hR => ?_⟩, ?_⟩
    · exact (hcs r hR h30).trans (hs.1.get r (by revert hR h30; cases r <;> decide))
    · rw [L.v]
      exact (hvs r hR).trans (o.vcs r hR)
    · have e0 : s.gpr .x0 = σ.gpr .x0 := o.get .x0 (by decide)
      obtain e1 : s.gpr .x1 = σ.gpr .x1 := o.get .x1 (by decide)
      obtain e2 : s.gpr .x2 = σ.gpr .x2 := o.get .x2 (by decide)
      obtain keySub : Region.Sub (⟨σ.gpr .x0, p.pkLen⟩ : Region)
          ⟨σ.gpr .x0, rawVerifyBytes p prepared⟩ := Region.sub_prefix (by
        cases prepared <;> simp [rawVerifyBytes, preparedPublicKeyBytes])
      obtain keyB : p.pkLen ≤ 2 ^ 64 := by rcases hp with rfl | rfl | rfl <;> decide
      obtain sigB : p.sigLen ≤ 2 ^ 64 := by rcases hp with rfl | rfl | rfl <;> decide
      obtain key := save_input_bytes o.frame (layout.2.2.2.1.sub_right keySub) keyB
      obtain mu := save_input_bytes o.frame (key := σ.gpr .x1) layout.2.2.2.2.1 (by decide)
      obtain sig := save_input_bytes o.frame (key := σ.gpr .x2) layout.2.2.2.2.2.1 sigB
      sig_post [verifyWithCacheContract, verifyWithCacheSig, verifySig, abi, VG.AArch64.argRegs, Abi.withConsts] at post
      simp only [e0, e1, e2, key, mu, sig] at post
      cases prepared
      all_goals
        simp only [rawVerifyK, Bool.false_eq_true, ↓reduceIte]
        sig_post [verifyContract, verifySig, preparedVerifyContract, preparedVerifySig,
          abi, VG.AArch64.argRegs, Abi.withConsts]
        rw [L.gpr .x0 (by decide) (by decide)]
        exact post
  obtain ⟨tr, t, he, habi, hpost⟩ := main
  exact ⟨tr, t, he, habi, hpost⟩

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlKem.AArch64 (Only)

theorem raw_verify_constants_pub {p : Params} {prepared : Bool} {x y : State}
    (h : (rawVerifyK p prepared (abi.withConsts signRootConsts)).pub x y) :
    (rawVerifyK p prepared abi).pub
      (x.withRegions (rawVerifyRd p prepared x) x.wr)
      (y.withRegions (rawVerifyRd p prepared y) y.wr) ∧
    x.syms "VG_MLDSA_NTT_EXPANDED" = y.syms "VG_MLDSA_NTT_EXPANDED" ∧
    x.syms "VG_MLDSA_INV_FOLDED" = y.syms "VG_MLDSA_INV_FOLDED" := by
  cases prepared
  all_goals
    simp only [rawVerifyK, Bool.false_eq_true, ↓reduceIte] at h ⊢
    sig_pub_keep [verifyContract, verifySig, preparedVerifyContract, preparedVerifySig,
      abi, VG.AArch64.argRegs, Abi.withConsts, signRootConsts_eq] at h
    obtain ⟨sp, hd, hf, hi, leak, h0, h1, h2, h3⟩ := h
    refine ⟨?_, hf, hi⟩
    sig_pub [verifyContract, verifySig, preparedVerifyContract, preparedVerifySig,
      abi, VG.AArch64.argRegs]
    exact ⟨sp, hd, leak, h0, h1, h2, h3⟩

theorem verify_entry_constants_pub {p : Params} (hp : Ok3 p) {prepared : Bool} {σ τ x y : State}
    (px : (rawVerifyK p prepared (abi.withConsts signRootConsts)).pre σ)
    (py : (rawVerifyK p prepared (abi.withConsts signRootConsts)).pre τ)
    (pub : (rawVerifyK p prepared (abi.withConsts signRootConsts)).pub σ τ)
    (ox : Linked [.x4, .x5] σ x)
    (oy : Linked [.x4, .x5] τ y)
    (sx : x.syms = σ.syms) (sy : y.syms = τ.syms)
    (x4 : x.gpr .x4 = σ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.pkLen else 0))
    (x5 : x.gpr .x5 = BitVec.ofNat 64 (if prepared then 1024 * p.k else 0))
    (y4 : y.gpr .x4 = τ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.pkLen else 0))
    (y5 : y.gpr .x5 = BitVec.ofNat 64 (if prepared then 1024 * p.k else 0))
    (dx : x.dit = σ.dit) (dy : y.dit = τ.dit) :
    (verifyWithCacheContract p (abi.withConsts signRootConsts) 128).pub
      (x.callEntry.withRegions (verifyEntryRd p x ++ verifyRootRd x) σ.wr)
      (y.callEntry.withRegions (verifyEntryRd p y ++ verifyRootRd y) τ.wr) := by
  obtain pub0 := raw_verify_constants_pub pub
  obtain base := verify_entry_pub hp (raw_verify_constants px).1 (raw_verify_constants py).1
    pub0.1 (operation_reset_rd ox _) (operation_reset_rd oy _) x4 x5 y4 y5 dx dy
  sig_pub_keep [verifyWithCacheContract, verifyWithCacheSig, verifySig, abi, VG.AArch64.argRegs] at base
  sig_pub [verifyWithCacheContract, verifyWithCacheSig, verifySig, abi, VG.AArch64.argRegs,
    Abi.withConsts, signRootConsts_eq]
  obtain ⟨sp, hd, leak, h0, h1, h2, h3, h4, h5⟩ := base
  exact ⟨sp, hd, by simpa only [sx, sy] using pub0.2.1,
    by simpa only [sx, sy] using pub0.2.2, leak, h0, h1, h2, h3, h4, h5⟩

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlKem.AArch64 (Only)

def RawVerifyConstRel (p : Params) (prepared : Bool) (x y : State) : Prop :=
  (rawVerifyK p prepared (abi.withConsts signRootConsts)).pre x ∧
  (rawVerifyK p prepared (abi.withConsts signRootConsts)).pre y ∧
  (rawVerifyK p prepared (abi.withConsts signRootConsts)).pub x y

def VerifyConstCallRel (p : Params) (prepared : Bool) (x y : State) : Prop :=
  ∃ σ τ, RawVerifyConstRel p prepared σ τ ∧
    LinkedW [.x4, .x5] σ x ∧ LinkedW [.x4, .x5] τ y ∧
    x.gpr .x4 = σ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.pkLen else 0) ∧
    x.gpr .x5 = BitVec.ofNat 64 (if prepared then 1024 * p.k else 0) ∧
    y.gpr .x4 = τ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.pkLen else 0) ∧
    y.gpr .x5 = BitVec.ofNat 64 (if prepared then 1024 * p.k else 0) ∧
    x.syms = σ.syms ∧ y.syms = τ.syms ∧ x.dit = σ.dit ∧ y.dit = τ.dit

def VerifySetupOut (p : Params) (prepared : Bool) (s t : State) : Prop :=
  (Only [.x4, .x5] s t ∧
    t.gpr .x4 = s.gpr .x0 + BitVec.ofNat 64 (if prepared then p.pkLen else 0) ∧
    t.gpr .x5 = BitVec.ofNat 64 (if prepared then 1024 * p.k else 0)) ∧ t.syms = s.syms

theorem verify_setup_syms_ok (p : Params) (prepared : Bool) (s : State) :
    WP isa (.block (operationSetup p false prepared)) s (VerifySetupOut p prepared s) := by
  exact WP.mono_syms (operationSetup_ok p false prepared s) (fun _ h hy => ⟨h, hy⟩)

theorem operation_region_syms (s : State) (rd wr : List Region) :
    (s.withRegions rd wr).syms = s.syms := rfl

theorem verify_entry_constants_ct {p : Params} (hp : Ok3 p) {fr : Impl.Frame.AArch64.Frames} {name : String} {code : Prog isa}
    (hv : ∀ σ, (verifyWithCacheContract p (abi.withConsts signRootConsts) 128).pre σ →
      ∃ tr t, Exec isa code σ tr t ∧ abiPreserved σ t ∧
        (verifyWithCacheContract p (abi.withConsts signRootConsts) 128).post σ t)
    (hct : ConstantTime isa (verifyWithCacheContract p (abi.withConsts signRootConsts) 128).pre
      (verifyWithCacheContract p (abi.withConsts signRootConsts) 128).pub code) (prepared : Bool) :
    ConstantTime isa (rawVerifyK p prepared (abi.withConsts signRootConsts)).pre
      (rawVerifyK p prepared (abi.withConsts signRootConsts)).pub
      (Impl.MlDsa.AArch64.PreparedKey.Verify.entry fr name code p prepared) := by
  obtain hs : ∀ x y, RawVerifyConstRel p prepared x y → x.sp = y.sp :=
    fun _ _ h => (verify_entry_bases (raw_verify_constants_pub h.2.2).1).2
  obtain trace : RelCT isa (RawVerifyConstRel p prepared)
      (Impl.MlDsa.AArch64.PreparedKey.Verify.entry fr name code p prepared) (fun _ _ => True) := by
    unfold Impl.MlDsa.AArch64.PreparedKey.Verify.entry
    refine linkFrame_tr hs ?_
    change RelCT isa (LinkRel (RawVerifyConstRel p prepared))
      (.seq (.block (operationSetup p false prepared)) (.call name code)) (fun _ _ => True)
    refine RelCT.seq (R := VerifyConstCallRel p prepared) (RelCT.postDep
      (RelCT.mono (operationSetup_tr hp false prepared) (fun x y h => ?_) (fun _ _ _ => trivial))
      (fun x y _ => ⟨WP.dit (operationSetup_noWriteDit _ _ _) (verify_setup_syms_ok p prepared x),
        WP.dit (operationSetup_noWriteDit _ _ _) (verify_setup_syms_ok p prepared y)⟩)
      (fun x y x' y' h hx hy => ?_)) ?_
    · obtain ⟨σ, τ, h, ⟨lx, -, -⟩, ly, -, -⟩ := h
      refine ⟨fun r hr => ?_, lx.narrow.sp.trans ((congrArg (· - 16) (hs σ τ h)).trans ly.narrow.sp.symm)⟩
      obtain rfl := List.mem_singleton.mp hr
      exact (lx.narrow.get .x0 (by decide)).trans
        (((verify_entry_bases (raw_verify_constants_pub h.2.2).1).1 .x0 hr).trans (ly.narrow.get .x0 (by decide)).symm)
    · obtain ⟨σ, τ, h, ⟨lx, sx, dx⟩, ly, sy, dy⟩ := h
      exact ⟨σ, τ, h, lx.only hx.1.1.1, ly.only hy.1.1.1,
        hx.1.1.2.1.trans (congrArg (· + _) (lx.narrow.get .x0 (by decide))), hx.1.1.2.2,
        hy.1.1.2.1.trans (congrArg (· + _) (ly.narrow.get .x0 (by decide))), hy.1.1.2.2,
        hx.1.2.trans sx, hy.1.2.trans sy, hx.2.trans dx, hy.2.trans dy⟩
    · apply RelCT.callEx hv hct
      rintro x y ⟨σ, τ, h, ox, oy, x4, x5, y4, y5, sx, sy, dx, dy⟩
      obtain nx := ox.narrow
      obtain ny := oy.narrow
      refine ⟨verifyEntryRd p x ++ verifyRootRd x, σ.wr,
        verifyEntryRd p y ++ verifyRootRd y, τ.wr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have px := verify_entry_constants_pre hp h.1 nx sx x4 x5
        simpa only [State.callEntry_withRegions, State.withRegions_withRegions,
          verifyEntryRd, verifyRootRd, State.withRegions_gpr, operation_region_syms] using px
      · have py := verify_entry_constants_pre hp h.2.1 ny sy y4 y5
        simpa only [State.callEntry_withRegions, State.withRegions_withRegions,
          verifyEntryRd, verifyRootRd, State.withRegions_gpr, operation_region_syms] using py
      · have pub := verify_entry_constants_pub hp h.1 h.2.1 h.2.2 nx ny sx sy x4 x5 y4 y5 dx dy
        simpa only [State.callEntry_withRegions, State.withRegions_withRegions,
          verifyEntryRd, verifyRootRd, State.withRegions_gpr, operation_region_syms] using pub
      · have cover := verify_entry_constants_covers h.1 nx sx x4 x5
        change Covers ((verifyEntryRd p x ++ verifyRootRd x) ++ σ.wr) (σ.rd ++ σ.wr) at cover
        exact cover.trans ox.cover
      · exact ox.coverW
      · have cover := verify_entry_constants_covers h.2.1 ny sy y4 y5
        change Covers ((verifyEntryRd p y ++ verifyRootRd y) ++ τ.wr) (τ.rd ++ τ.wr) at cover
        exact cover.trans oy.cover
      · exact oy.coverW
  intro x y tx ty x' y' hx hy hpub ex ey
  exact (trace x y tx ty x' y' ⟨hx, hy, hpub⟩ ex ey).1

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## Prepared verification entries have satisfiable layouts -/

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Optimized

def prepWithTables (p : Params) (m : Mem) : State where
  gpr r := match r with | .x0 => 0x1000 | .x1 => 0x10000 | .x2 => 0x200000 | _ => 0
  sp := 0x1000000
  mem := m
  rd := [⟨0x1000, p.pkLen⟩]
  wr := [⟨0x10000, preparedPublicKeyBytes p⟩, ⟨0x200000, 1024⟩]

theorem prepWithTables_pre {p : Params} (hp : Ok3 p) (m : Mem) :
    (preparePublicKeyContract p abi 80).pre (prepWithTables p m) := by
  rcases hp with rfl | rfl | rfl
  all_goals
    sig_pre [preparePublicKeyContract, preparePublicKeySig, abi, VG.AArch64.argRegs]
    sig_and_intros
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide +kernel

theorem prepare_public_depth {p : Params} (hp : Ok3 p) :
    (Impl.MlDsa.AArch64.PreparedKey.preparePublic p).aarch64Depth ≤ 5 := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem public_preparation_preserves_roots {p : Params} (hp : Ok3 p) {m : Mem} {t : State}
    {tr : List Leak}
    (he : Exec isa (Impl.MlDsa.AArch64.PreparedKey.preparePublic p) (prepWithTables p m) tr t)
    {base : Addr} (hb : base = 1048576 ∨ base = 1052480) :
    ∀ i < 488, t.mem.readW (base + BitVec.ofNat 64 (8 * i)) 64 =
      m.readW (base + BitVec.ofNat 64 (8 * i)) 64 := by
  obtain depth := prepare_public_depth hp
  obtain bound : 16 * (Impl.MlDsa.AArch64.PreparedKey.preparePublic p).aarch64Depth < 2 ^ 64 := by omega_using [depth]
  obtain frame := Exec.frameSp he bound
  intro i hi
  apply frame.readW (r := ⟨base, 3904⟩)
    (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])) ?_ (by decide)
  intro R hR
  simp only [prepWithTables, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · rcases hp with rfl | rfl | rfl <;> rcases hb with rfl | rfl
    all_goals exact Region.disjoint_of_sep (by decide)
  · rcases hb with rfl | rfl
    all_goals exact Region.disjoint_of_sep (by decide)
  · have hs : Region.Sub (below (0x1000000 : Addr)
        (16 * (Impl.MlDsa.AArch64.PreparedKey.preparePublic p).aarch64Depth))
        (below (0x1000000 : Addr) 80) := below_sub (by omega_using [depth]) (by decide)
    apply Region.Disjoint.sub_right _ hs
    rcases hb with rfl | rfl
    all_goals exact Region.disjoint_of_sep (by decide)
theorem raw_verify_pre_extend {p : Params} {prepared : Bool} {W : Nat} (hW : W = 144 ∨ W = 224) {s : State}
    (h : (rawVerifyK p prepared abi W).pre (s.withRegions (rawVerifyRd p prepared s) s.wr))
    (hr : StaticRoots W s) (hd : s.rd = rawVerifyRd p prepared s ++ verifyRootRd s) :
    (rawVerifyK p prepared (abi.withConsts signRootConsts) W).pre s := by
  rcases hW with rfl | rfl <;> cases prepared
  all_goals
    simp only [rawVerifyK, Bool.false_eq_true, ↓reduceIte] at h ⊢
    sig_pre [verifyContract, verifySig, preparedVerifyContract, preparedVerifySig,
      abi, VG.AArch64.argRegs] at h
    sig_pre [verifyContract, verifySig, preparedVerifyContract, preparedVerifySig,
      abi, VG.AArch64.argRegs, Abi.withConsts, signRootConsts_eq,
      Abi.constRegions, Abi.constsHeld, TableConstants.staticNttWords_length,
      InverseTable.expandedWords_length, stackBelow]
    obtain ⟨sp, _rd, wr, d1, d2, d3, k1, k2, k3, k4, n1, n2, n3, tail⟩ := h
    exact ⟨sp,by rw [hd]; rfl,hr.forward.held,hr.inverse.held,hr.forward.fit,
      hr.forward.writable,hr.forward.stack,hr.inverse.fit,hr.inverse.writable,
      hr.inverse.stack,hr.forward.aligned,hr.inverse.aligned,by rw [hd]; rfl,
      wr,d1,d2,d3,k1,k2,k3,k4,n1,n2,n3,tail⟩

def rawVerifyConstSat (p : Params) (prepared : Bool) (m : Mem) : State :=
  { rawVerifySat p prepared m with
    syms := fun name => if name = "VG_MLDSA_NTT_EXPANDED" then 1048576 else 1052480
    rd := (rawVerifySat p prepared m).rd ++ [⟨1048576,3904⟩,⟨1052480,3904⟩] }

theorem rawVerifyConstSat_roots (p : Params) (hp : Ok3 p) (prepared : Bool) (m : Mem)
    {W : Nat} (hW : W = 144 ∨ W = 224)
    (hf : ∀ i < 488, m.readW (1048576 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD i 0)
    (hi : ∀ i < 488, m.readW (1052480 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD i 0) :
    StaticRoots W (rawVerifyConstSat p prepared m) := by
  refine ⟨⟨hf, by dsimp [rawVerifyConstSat]; decide, ?_, ?_,
      by rcases hW with rfl | rfl <;>
        (apply Region.disjoint_of_sep; dsimp [rawVerifyConstSat, rawVerifySat]; decide),
      by rw [show (rawVerifyConstSat p prepared m).syms "VG_MLDSA_NTT_EXPANDED" = 1048576 from rfl]; decide⟩,
    ⟨hi, by dsimp [rawVerifyConstSat]; decide, ?_, ?_,
      by rcases hW with rfl | rfl <;>
        (apply Region.disjoint_of_sep; dsimp [rawVerifyConstSat, rawVerifySat]; decide),
      by rw [show (rawVerifyConstSat p prepared m).syms "VG_MLDSA_INV_FOLDED" = 1052480 from rfl]; decide⟩⟩
  · apply Covers.one
    exact ⟨⟨1048576,3904⟩, by simp [rawVerifyConstSat], Region.contains_self _ _⟩
  · rcases hp with rfl | rfl | rfl
    all_goals
      simp only [rawVerifyConstSat, rawVerifySat, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq]
      exact Region.disjoint_of_sep (by decide)
  · apply Covers.one
    exact ⟨⟨1052480,3904⟩, by simp [rawVerifyConstSat], Region.contains_self _ _⟩
  · rcases hp with rfl | rfl | rfl
    all_goals
      simp only [rawVerifyConstSat, rawVerifySat, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq]
      exact Region.disjoint_of_sep (by decide)

theorem rawVerifyConstSat_pre {p : Params} (hp : Ok3 p) (prepared : Bool) (m : Mem)
    {W : Nat} (hW : W = 144 ∨ W = 224)
    (hf : ∀ i < 488, m.readW (1048576 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD i 0)
    (hi : ∀ i < 488, m.readW (1052480 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD i 0)
    (cache : prepared = true → PreparedPublicKey p m 0x10000) :
    (rawVerifyK p prepared (abi.withConsts signRootConsts) W).pre
      (rawVerifyConstSat p prepared m) := by
  apply raw_verify_pre_extend hW ?_ (rawVerifyConstSat_roots p hp prepared m hW hf hi) rfl
  obtain base := raw_verify_sat_pre hp hW prepared cache
  cases prepared
  all_goals
    simp only [rawVerifyK, Bool.false_eq_true, ↓reduceIte] at base ⊢
    sig_pre [verifyContract, verifySig, preparedVerifyContract, preparedVerifySig,
      abi, VG.AArch64.argRegs] at base ⊢
    exact base

theorem raw_verify_constants_sat {p : Params} (hp : Ok3 p) (prepared : Bool) {W : Nat} (hW : W = 144 ∨ W = 224) :
    ∃ s, (rawVerifyK p prepared (abi.withConsts signRootConsts) W).pre s := by
  obtain roots := (pairedRoots_entry (by decide) (pairedSign_sat hp)).2.1
  let m := (pairedSignSat p).mem
  have hf : ∀ i < 488, m.readW (1048576 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD i 0 := roots.forward.held
  have hi : ∀ i < 488, m.readW (1052480 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD i 0 := roots.inverse.held
  cases prepared
  · exact ⟨rawVerifyConstSat p false m,
      rawVerifyConstSat_pre hp false m hW hf hi (by intro h; cases h)⟩
  · obtain ⟨_, t, he, _, post⟩ := public_correct hp (prepWithTables p m) (prepWithTables_pre hp m)
    sig_post [preparePublicKeyContract, preparePublicKeySig, abi, VG.AArch64.argRegs] at post
    have cache : PreparedPublicKey p t.mem 0x10000 := post.2
    obtain forward := public_preparation_preserves_roots hp he (base := 1048576) (.inl rfl)
    obtain inverse := public_preparation_preserves_roots hp he (base := 1052480) (.inr rfl)
    exact ⟨rawVerifyConstSat p true t.mem,
      rawVerifyConstSat_pre hp true t.mem hW (fun i hi' => (forward i hi').trans (hf i hi'))
        (fun i hi' => (inverse i hi').trans (hi i hi')) (fun _ => cache)⟩

theorem constants_verify_entry_verified {p : Params} (hp : Ok3 p) {fr : Impl.Frame.AArch64.Frames} {name : String} {code : Prog isa}
    (hv : Verified target code (verifyWithCacheContract p (abi.withConsts signRootConsts) 128))
    (hd : Message.DLe 8 code) (prepared : Bool) :
    Verified target (Impl.MlDsa.AArch64.PreparedKey.Verify.entry fr name code p prepared)
      (rawVerifyK p prepared (abi.withConsts signRootConsts)) :=
  ⟨verify_entry_constants_correct hp hv.1 hd prepared,
    verify_entry_constants_ct hp hv.1 hv.2.1 prepared, raw_verify_constants_sat hp prepared (.inl rfl)⟩
end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa

theorem verify_entry_verified (v : Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Sign.Ok3 p)
    (name : String) (prepared : Bool) :
    Verified target
      (Impl.MlDsa.AArch64.PreparedKey.Verify.entry v.callee.frames name
        (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache v.callee
          (VG.Impl.MlDsa.AArch64.KeyGen.primsWith v.callee) p) p prepared)
      (rawVerifyK p prepared (Verify.OptimizedSelected.selectedAbi)) := by
  obtain shared := verify_withCache_verified v p hp
  obtain depth := verify_withCache_dle v p
  have habi : Verify.OptimizedSelected.selectedAbi = abi.withConsts Sign.signRootConsts := rfl
  rw [habi] at shared ⊢
  exact constants_verify_entry_verified hp shared depth prepared

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlKem.AArch64 (Only)

def rawSignK (p : Params) (prepared : Bool) (A : Abi isa) : Contract isa :=
  if prepared then preparedSignContract p A 144 else signContract p A 144

def rawSignBytes (p : Params) (prepared : Bool) : Nat :=
  if prepared then preparedSecretKeyBytes p else p.skLen

def rawSignRd (p : Params) (prepared : Bool) (s : State) : List Region :=
  [⟨s.gpr .x0, rawSignBytes p prepared⟩, ⟨s.gpr .x1, 64⟩, ⟨s.gpr .x2, 32⟩]

def signRootRd (s : State) : List Region :=
  [⟨s.syms "VG_MLDSA_NTT_EXPANDED",3904⟩, ⟨s.syms "VG_MLDSA_INV_FOLDED",3904⟩,
    ⟨s.syms "VG_MLDSA_INV_PAIR",4096⟩]

theorem sign_entry_layout {p : Params} {prepared : Bool} {σ : State}
    (pre : (rawSignK p prepared abi).pre σ) :
    144 ≤ σ.sp.toNat ∧ σ.rd = rawSignRd p prepared σ ∧
    σ.wr = [⟨σ.gpr .x3, p.sigLen⟩, ⟨σ.gpr .x4, scratchWords p * 8⟩] ∧
    (below σ.sp 144).Disjoint ⟨σ.gpr .x0, rawSignBytes p prepared⟩ ∧
    (below σ.sp 144).Disjoint ⟨σ.gpr .x1, 64⟩ ∧
    (below σ.sp 144).Disjoint ⟨σ.gpr .x2, 32⟩ ∧
    (below σ.sp 144).Disjoint ⟨σ.gpr .x3, p.sigLen⟩ ∧
    (below σ.sp 144).Disjoint ⟨σ.gpr .x4, scratchWords p * 8⟩ := by
  cases prepared
  all_goals
    simp only [rawSignK, rawSignRd, rawSignBytes, Bool.false_eq_true, ↓reduceIte] at pre ⊢
    sig_pre [signContract, signSig, preparedSignContract, preparedSignSig,
      abi, VG.AArch64.argRegs] at pre
    obtain ⟨sp, rd, wr, _, _, _, _, _, _, _, k1, k2, k3, k4, k5, _⟩ := pre
    exact ⟨sp, rd, wr, k1, k2, k3, k4, k5⟩

theorem sign_entry_pre {p : Params} (hp : Ok3 p) {prepared : Bool} {σ s : State}
    (pre : (rawSignK p prepared abi).pre σ)
    (o : Linked [.x5, .x6] σ s)
    (h5 : s.gpr .x5 = σ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.skLen else 0))
    (h6 : s.gpr .x6 = BitVec.ofNat 64 (if prepared then 1024 * (p.ℓ + 2 * p.k) else 0)) :
    (signWithCacheContract p abi 128).pre
      (s.callEntry.withRegions (signEntryRd p s) σ.wr) := by
  cases prepared
  · exact sign_empty_pre pre o (by simpa using h5) h6
  · exact sign_prepared_pre hp pre o h5 h6

theorem raw_sign_constants {p : Params} {prepared : Bool} {σ : State}
    (pre : (rawSignK p prepared (abi.withConsts pairedSignRootConsts)).pre σ) :
    (rawSignK p prepared abi).pre (σ.withRegions (rawSignRd p prepared σ) σ.wr) ∧
    StaticRoots 144 σ ∧ PairedRoots 144 σ ∧ σ.rd = rawSignRd p prepared σ ++ signRootRd σ := by
  cases prepared
  all_goals
    simp only [rawSignK, Bool.false_eq_true, ↓reduceIte] at pre ⊢
    sig_pre [signContract, signSig, preparedSignContract, preparedSignSig,
      abi, VG.AArch64.argRegs, Abi.withConsts, pairedSignRootConsts_eq,
      Abi.constRegions, Abi.constsHeld, TableConstants.staticNttWords_length,
      InverseTable.expandedWords_length, PairedTable.expandedWords_length, stackBelow] at pre
    obtain ⟨sp, hd, hf, hi, hp', hff, hfw, hfs, hif, hiw, his, hpf, hpw, hps,
      hfa, hia, hpa, ht, hw, d1, d2, d3, d4, d5, d6, d7,
      k1, k2, k3, k4, k5, n1, n2, n3, n4, tail⟩ := pre
    obtain rd := (List.take_append_drop (σ.rd.length - 3) σ.rd).symm
    rw [ht, hd] at rd
    refine ⟨?_, ⟨⟨hf, hff, ?_, hfw, hfs, hfa⟩, ⟨hi, hif, ?_, hiw, his, hia⟩⟩,
      ⟨hp', hpf, ?_, hpw, hps, hpa⟩, rd⟩
    · sig_pre [signContract, signSig, preparedSignContract, preparedSignSig,
        abi, VG.AArch64.argRegs]
      exact ⟨sp, rfl, hw, d1, d2, d3, d4, d5, d6, d7,
        k1, k2, k3, k4, k5, n1, n2, n3, n4, tail⟩
    · apply Covers.one
      exact ⟨⟨σ.syms "VG_MLDSA_NTT_EXPANDED",3904⟩,
        List.mem_append_left _ (by rw [rd]; simp), Region.contains_self _ _⟩
    · apply Covers.one
      exact ⟨⟨σ.syms "VG_MLDSA_INV_FOLDED",3904⟩,
        List.mem_append_left _ (by rw [rd]; simp), Region.contains_self _ _⟩
    · apply Covers.one
      exact ⟨⟨σ.syms "VG_MLDSA_INV_PAIR",4096⟩,
        List.mem_append_left _ (by rw [rd]; simp), Region.contains_self _ _⟩

theorem sign_entry_constants_pre {p : Params} (hp : Ok3 p) {prepared : Bool} {σ s : State}
    (pre : (rawSignK p prepared (abi.withConsts pairedSignRootConsts)).pre σ)
    (o : Linked [.x5, .x6] σ s) (hy : s.syms = σ.syms)
    (h5 : s.gpr .x5 = σ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.skLen else 0))
    (h6 : s.gpr .x6 = BitVec.ofNat 64 (if prepared then 1024 * (p.ℓ + 2 * p.k) else 0)) :
    (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 128).pre
      (s.callEntry.withRegions (signEntryRd p s ++ signRootRd s) σ.wr) := by
  obtain resources := raw_sign_constants pre
  obtain ob := operation_reset_rd o (rawSignRd p prepared σ)
  obtain base := sign_entry_pre hp resources.1 ob h5 h6
  obtain roots := operation_static_roots resources.2.1 o hy
  obtain pair := operation_paired_roots resources.2.2.1 o hy
  obtain hw : Covers σ.wr s.wr := by rw [o.wr]; exact Covers.refl _
  obtain borrowed : StaticRoots 128
      (s.callEntry.withRegions (signEntryRd p s ++ signRootRd s) σ.wr) :=
    ⟨operation_table_reborrow roots.forward (by simp [signRootRd]) hw,
      operation_table_reborrow roots.inverse (by simp [signRootRd]) hw⟩
  obtain paired : PairedRoots 128
      (s.callEntry.withRegions (signEntryRd p s ++ signRootRd s) σ.wr) :=
    operation_pair_reborrow pair (by simp [signRootRd]) hw
  apply sign_cache_pre_extend ?_ borrowed paired rfl
  simpa only [State.callEntry_withRegions, State.withRegions_withRegions,
    signEntryRd, State.withRegions_gpr, State.withRegions_wr,
    State.callEntry_gpr _ (r := .x0) (by decide), State.callEntry_gpr _ (r := .x1) (by decide),
    State.callEntry_gpr _ (r := .x2) (by decide), State.callEntry_gpr _ (r := .x5) (by decide),
    State.callEntry_gpr _ (r := .x6) (by decide)] using base

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlKem.AArch64 (Only)

theorem sign_entry_covers {p : Params} {prepared : Bool} {σ s : State}
    (pre : (rawSignK p prepared abi).pre σ)
    (o : Linked [.x5, .x6] σ s)
    (h5 : s.gpr .x5 = σ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.skLen else 0))
    (h6 : s.gpr .x6 = BitVec.ofNat 64 (if prepared then 1024 * (p.ℓ + 2 * p.k) else 0)) :
    Covers (signEntryRd p s ++ σ.wr) (s.rd ++ s.wr) := by
  obtain layout := sign_entry_layout pre
  obtain e0 : s.gpr .x0 = σ.gpr .x0 := o.get .x0 (by decide)
  obtain e1 : s.gpr .x1 = σ.gpr .x1 := o.get .x1 (by decide)
  obtain e2 : s.gpr .x2 = σ.gpr .x2 := o.get .x2 (by decide)
  apply Covers.append
  · apply Covers.of_sub
    intro R hR
    simp only [signEntryRd, List.mem_cons, List.not_mem_nil, or_false] at hR
    rw [o.rd, layout.2.1, rawSignRd]
    rcases hR with rfl | rfl | rfl | rfl
    · refine ⟨⟨σ.gpr .x0, rawSignBytes p prepared⟩, by simp, 0, ?_, ?_⟩
      · simpa using e0
      · cases prepared <;> simp [rawSignBytes, preparedSecretKeyBytes]
    · exact ⟨⟨σ.gpr .x1, 64⟩, by simp, 0, by simpa using e1, Nat.le_refl _⟩
    · exact ⟨⟨σ.gpr .x2, 32⟩, by simp, 0, by simpa using e2, by change 0 + 32 ≤ 32; omega_using []⟩
    · refine ⟨⟨σ.gpr .x0, rawSignBytes p prepared⟩, by simp,
        (if prepared then p.skLen else 0), h5, ?_⟩
      rw [h6]
      cases prepared
      · change 0 + (0 : BitVec 64).toNat ≤ p.skLen
        exact Nat.zero_le _
      · have hm : (BitVec.ofNat 64 (1024 * (p.ℓ + 2 * p.k))).toNat ≤ 1024 * (p.ℓ + 2 * p.k) := Nat.mod_le _ _
        simp only [rawSignBytes, ↓reduceIte, preparedSecretKeyBytes, n]
        omega_using [hm]
  · rw [o.wr]
    exact Covers.refl _

theorem sign_entry_snapshots {p : Params} (hp : Sign.Ok3 p) {prepared : Bool} {σ s : State}
    (pre : (rawSignK p prepared abi).pre σ)
    (o : Linked [.x5, .x6] σ s) :
    Spec.Sha3.bytesAt s.mem (s.gpr .x0) p.skLen = Spec.Sha3.bytesAt σ.mem (σ.gpr .x0) p.skLen ∧
    Spec.Sha3.bytesAt s.mem (s.gpr .x1) 64 = Spec.Sha3.bytesAt σ.mem (σ.gpr .x1) 64 ∧
    Spec.Sha3.bytesAt s.mem (s.gpr .x2) 32 = Spec.Sha3.bytesAt σ.mem (σ.gpr .x2) 32 := by
  obtain layout := sign_entry_layout pre
  obtain e0 : s.gpr .x0 = σ.gpr .x0 := o.get .x0 (by decide)
  obtain e1 : s.gpr .x1 = σ.gpr .x1 := o.get .x1 (by decide)
  obtain e2 : s.gpr .x2 = σ.gpr .x2 := o.get .x2 (by decide)
  obtain keySub : Region.Sub (⟨σ.gpr .x0, p.skLen⟩ : Region)
      ⟨σ.gpr .x0, rawSignBytes p prepared⟩ := Region.sub_prefix (by
    cases prepared <;> simp [rawSignBytes, preparedSecretKeyBytes])
  obtain keyB : p.skLen ≤ 2 ^ 64 := by rcases hp with rfl | rfl | rfl <;> decide
  obtain sigB : 32 ≤ 2 ^ 64 := by rcases hp with rfl | rfl | rfl <;> decide
  simp only [e0, e1, e2]
  exact ⟨save_input_bytes o.frame (layout.2.2.2.1.sub_right keySub) keyB,
    save_input_bytes o.frame layout.2.2.2.2.1 (by decide), save_input_bytes o.frame layout.2.2.2.2.2.1 sigB⟩

theorem sign_entry_constants_covers {p : Params} {prepared : Bool} {σ s : State}
    (pre : (rawSignK p prepared (abi.withConsts pairedSignRootConsts)).pre σ)
    (o : Linked [.x5, .x6] σ s) (hy : s.syms = σ.syms)
    (h5 : s.gpr .x5 = σ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.skLen else 0))
    (h6 : s.gpr .x6 = BitVec.ofNat 64 (if prepared then 1024 * (p.ℓ + 2 * p.k) else 0)) :
    Covers ((signEntryRd p s ++ signRootRd s) ++ σ.wr) (s.rd ++ s.wr) := by
  obtain resources := raw_sign_constants pre
  obtain ob := operation_reset_rd o (rawSignRd p prepared σ)
  obtain base := sign_entry_covers resources.1 ob h5 h6
  obtain lift : Covers (rawSignRd p prepared σ ++ σ.wr) (s.rd ++ s.wr) := by
    rw [o.rd, o.wr]
    change Covers (rawSignRd p prepared σ ++ σ.wr) (σ.rd ++ σ.wr)
    apply Covers.append
    · apply Covers.of_mem
      intro T hT
      rw [resources.2.2.2]
      exact List.mem_append_left _ hT
    · exact Covers.refl _
  obtain baseRead : Covers (signEntryRd p s) (s.rd ++ s.wr) := by
    intro a n ⟨T, hT, hC⟩
    apply lift a n
    exact base a n ⟨T, List.mem_append_left _ hT, hC⟩
  obtain rootRead : Covers (signRootRd s) (s.rd ++ s.wr) := by
    apply Covers.left
    apply Covers.of_mem
    intro T hT
    rw [o.rd, resources.2.2.2]
    apply List.mem_append_right
    simpa only [signRootRd, hy] using hT
  exact Covers.append_left (Covers.append_left baseRead rootRead)
    (Covers.right (by rw [o.wr]; exact Covers.refl _))

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign

theorem sign_entry_correct {p : Params} (hp : Ok3 p) {fr : Impl.Frame.AArch64.Frames} {name : String}
    {code : Prog isa} (hv : ∀ σ, (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 128).pre σ →
      ∃ tr t, Exec isa code σ tr t ∧ abiPreserved σ t ∧
        (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 128).post σ t)
    (hd : Message.DLe 8 code) (prepared : Bool) (σ : State)
    (pre : (rawSignK p prepared (abi.withConsts pairedSignRootConsts)).pre σ) :
    ∃ tr t, Exec isa (Impl.MlDsa.AArch64.PreparedKey.Sign.entry fr name code p prepared) σ tr t ∧
      abiPreserved σ t ∧ (rawSignK p prepared (abi.withConsts pairedSignRootConsts)).post σ t := by
  obtain resources := raw_sign_constants pre
  obtain layout := sign_entry_layout resources.1
  obtain depth := (operation_call_bounds hd).1
  obtain guard : ∀ R ∈ σ.rd ++ σ.wr, (below σ.sp 16).Disjoint R := by
    have hw : σ.wr = [⟨σ.gpr .x3, p.sigLen⟩, ⟨σ.gpr .x4, scratchWords p * 8⟩] := layout.2.2.1
    have hs : (below σ.sp 16).Sub (below σ.sp 144) := below_sub (by decide) (by decide)
    intro R hR
    rw [resources.2.2.2, hw] at hR
    simp only [rawSignRd, signRootRd, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact layout.2.2.2.1.sub_left hs
    · exact layout.2.2.2.2.1.sub_left hs
    · exact layout.2.2.2.2.2.1.sub_left hs
    · exact resources.2.1.forward.stack.symm.sub_left hs
    · exact resources.2.1.inverse.stack.symm.sub_left hs
    · exact resources.2.2.1.stack.symm.sub_left hs
    · exact layout.2.2.2.2.2.2.1.sub_left hs
    · exact layout.2.2.2.2.2.2.2.sub_left hs
  obtain main : WP isa (Impl.MlDsa.AArch64.PreparedKey.Sign.entry fr name code p prepared) σ
      fun t => abiPreserved σ t ∧ (rawSignK p prepared (abi.withConsts pairedSignRootConsts)).post σ t := by
    unfold Impl.MlDsa.AArch64.PreparedKey.Sign.entry
    refine Proof.Sha3.AArch64.WP.linkFrame (Nat.le_trans (by decide) layout.1) guard (fun q m hm => ?_) (by
      simpa only [Code.aarch64Depth, Nat.zero_max] using depth)
    change WP isa (.seq (.block (operationSetup p true prepared)) (.call name code)) (Proof.Sha3.AArch64.entered σ q m) _
    refine WP.seq (WP.mono_syms (operationSetup_ok p true prepared _) fun s hs sy => ?_)
    have o := (Linked.enter hm).only hs.1
    obtain hc := sign_entry_constants_covers pre o sy hs.2.1 hs.2.2
    obtain hcpre := sign_entry_constants_pre hp pre o sy hs.2.1 hs.2.2
    obtain hw : Covers σ.wr s.wr := by rw [o.wr]; exact Covers.refl _
    refine WP.callFV hv hcpre hc hw (fun t hr ht hsp hf hcs hvs post s' L => ?_) (operation_call_bounds hd).2
    refine ⟨⟨L.kept (p := q) (m := m) fun r hR h30 => ?_, L.sp, fun r hR => ?_⟩, ?_⟩
    · exact (hcs r hR h30).trans (hs.1.get r (by revert hR h30; cases r <;> decide))
    · rw [L.v]
      exact (hvs r hR).trans (o.vcs r hR)
    · have ob := operation_reset_rd o (rawSignRd p prepared σ)
      obtain snaps := sign_entry_snapshots hp resources.1 ob
      have sk : Spec.Sha3.bytesAt s.mem (s.gpr .x0) p.skLen = Spec.Sha3.bytesAt σ.mem (σ.gpr .x0) p.skLen := snaps.1
      have mu : Spec.Sha3.bytesAt s.mem (s.gpr .x1) 64 = Spec.Sha3.bytesAt σ.mem (σ.gpr .x1) 64 := snaps.2.1
      have rnd : Spec.Sha3.bytesAt s.mem (s.gpr .x2) 32 = Spec.Sha3.bytesAt σ.mem (σ.gpr .x2) 32 := snaps.2.2
      obtain e3 : s.gpr .x3 = σ.gpr .x3 := o.get .x3 (by decide)
      sig_post [signWithCacheContract, signWithCacheSig, signSig, abi, VG.AArch64.argRegs, Abi.withConsts] at post
      rw [sk, mu, rnd, e3] at post
      rw [← Proof.MlKem.bytesAt_frame L.mem (fun R hR => by
          simp only [List.mem_singleton] at hR; subst hR
          exact (layout.2.2.2.2.2.2.1.sub_left (below_sub (by decide) (by decide))).symm)
        (by rcases hp with rfl | rfl | rfl <;> decide)] at post
      cases prepared
      all_goals
        simp only [rawSignK, Bool.false_eq_true, ↓reduceIte]
        sig_post [signContract, signSig, preparedSignContract, preparedSignSig,
          abi, VG.AArch64.argRegs, Abi.withConsts]
        rw [L.gpr .x0 (by decide) (by decide)]
        exact post
  obtain ⟨tr, t, he, habi, hpost⟩ := main
  exact ⟨tr, t, he, habi, hpost⟩

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlKem.AArch64 (Only)

theorem sign_entry_base_pub {p : Params} (hp : Ok3 p) {prepared : Bool} {σ τ x y : State}
    (px : (rawSignK p prepared abi).pre σ) (py : (rawSignK p prepared abi).pre τ)
    (pub : (rawSignK p prepared abi).pub σ τ)
    (ox : Linked [.x5, .x6] σ x)
    (oy : Linked [.x5, .x6] τ y)
    (x5 : x.gpr .x5 = σ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.skLen else 0))
    (x6 : x.gpr .x6 = BitVec.ofNat 64 (if prepared then 1024 * (p.ℓ + 2 * p.k) else 0))
    (y5 : y.gpr .x5 = τ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.skLen else 0))
    (y6 : y.gpr .x6 = BitVec.ofNat 64 (if prepared then 1024 * (p.ℓ + 2 * p.k) else 0))
    (dx : x.dit = σ.dit) (dy : y.dit = τ.dit) :
    (signWithCacheContract p abi 128).pub
      (x.callEntry.withRegions (signEntryRd p x) σ.wr)
      (y.callEntry.withRegions (signEntryRd p y) τ.wr) := by
  obtain hd : σ.dit = τ.dit := by
    cases prepared
    all_goals
      simp only [rawSignK, Bool.false_eq_true, ↓reduceIte] at pub
      sig_pub_keep [signContract, signSig, preparedSignContract, preparedSignSig, abi,
        VG.AArch64.argRegs] at pub
      exact pub.2.1
  obtain snapsX := sign_entry_snapshots hp px ox
  obtain snapsY := sign_entry_snapshots hp py oy
  obtain base : σ.sp = τ.sp ∧
      signLeak p (Spec.Sha3.bytesAt σ.mem (σ.gpr .x0) p.skLen)
        (Spec.Sha3.bytesAt σ.mem (σ.gpr .x1) 64) (Spec.Sha3.bytesAt σ.mem (σ.gpr .x2) 32) =
      signLeak p (Spec.Sha3.bytesAt τ.mem (τ.gpr .x0) p.skLen)
        (Spec.Sha3.bytesAt τ.mem (τ.gpr .x1) 64) (Spec.Sha3.bytesAt τ.mem (τ.gpr .x2) 32) ∧
      σ.gpr .x0 = τ.gpr .x0 ∧ σ.gpr .x1 = τ.gpr .x1 ∧ σ.gpr .x2 = τ.gpr .x2 ∧
      σ.gpr .x3 = τ.gpr .x3 ∧ σ.gpr .x4 = τ.gpr .x4 := by
    cases prepared
    all_goals
      simp only [rawSignK, Bool.false_eq_true, ↓reduceIte] at pub
      sig_pub [signContract, signSig, preparedSignContract, preparedSignSig, abi, VG.AArch64.argRegs] at pub
      exact pub
  sig_pub [signWithCacheContract, signWithCacheSig, signSig, abi, VG.AArch64.argRegs]
  refine ⟨?_, dx.trans (hd.trans dy.symm), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ox.sp, oy.sp]
    exact congrArg (· - 16) base.1
  · rw [snapsX.1, snapsX.2.1, snapsX.2.2, snapsY.1, snapsY.2.1, snapsY.2.2]
    exact base.2.1
  · exact (ox.get .x0 (by decide)).trans (base.2.2.1.trans (oy.get .x0 (by decide)).symm)
  · exact (ox.get .x1 (by decide)).trans (base.2.2.2.1.trans (oy.get .x1 (by decide)).symm)
  · exact (ox.get .x2 (by decide)).trans (base.2.2.2.2.1.trans (oy.get .x2 (by decide)).symm)
  · exact (ox.get .x3 (by decide)).trans (base.2.2.2.2.2.1.trans (oy.get .x3 (by decide)).symm)
  · exact (ox.get .x4 (by decide)).trans (base.2.2.2.2.2.2.trans (oy.get .x4 (by decide)).symm)
  · rw [x5, y5, base.2.2.1]
  · rw [x6, y6]

theorem raw_sign_constants_pub {p : Params} {prepared : Bool} {x y : State}
    (h : (rawSignK p prepared (abi.withConsts pairedSignRootConsts)).pub x y) :
    (rawSignK p prepared abi).pub
      (x.withRegions (rawSignRd p prepared x) x.wr)
      (y.withRegions (rawSignRd p prepared y) y.wr) ∧
    x.syms "VG_MLDSA_NTT_EXPANDED" = y.syms "VG_MLDSA_NTT_EXPANDED" ∧
    x.syms "VG_MLDSA_INV_FOLDED" = y.syms "VG_MLDSA_INV_FOLDED" ∧
    x.syms "VG_MLDSA_INV_PAIR" = y.syms "VG_MLDSA_INV_PAIR" := by
  cases prepared
  all_goals
    simp only [rawSignK, Bool.false_eq_true, ↓reduceIte] at h ⊢
    sig_pub_keep [signContract, signSig, preparedSignContract, preparedSignSig,
      abi, VG.AArch64.argRegs, Abi.withConsts, pairedSignRootConsts_eq] at h
    obtain ⟨sp, hd, hf, hi, hp', leak, h0, h1, h2, h3, h4⟩ := h
    refine ⟨?_, hf, hi, hp'⟩
    sig_pub [signContract, signSig, preparedSignContract, preparedSignSig,
      abi, VG.AArch64.argRegs]
    exact ⟨sp, hd, leak, h0, h1, h2, h3, h4⟩

theorem sign_entry_pub {p : Params} (hp : Ok3 p) {prepared : Bool} {σ τ x y : State}
    (px : (rawSignK p prepared (abi.withConsts pairedSignRootConsts)).pre σ)
    (py : (rawSignK p prepared (abi.withConsts pairedSignRootConsts)).pre τ)
    (pub : (rawSignK p prepared (abi.withConsts pairedSignRootConsts)).pub σ τ)
    (ox : Linked [.x5, .x6] σ x)
    (oy : Linked [.x5, .x6] τ y)
    (sx : x.syms = σ.syms) (sy : y.syms = τ.syms)
    (x5 : x.gpr .x5 = σ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.skLen else 0))
    (x6 : x.gpr .x6 = BitVec.ofNat 64 (if prepared then 1024 * (p.ℓ + 2 * p.k) else 0))
    (y5 : y.gpr .x5 = τ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.skLen else 0))
    (y6 : y.gpr .x6 = BitVec.ofNat 64 (if prepared then 1024 * (p.ℓ + 2 * p.k) else 0))
    (dx : x.dit = σ.dit) (dy : y.dit = τ.dit) :
    (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 128).pub
      (x.callEntry.withRegions (signEntryRd p x ++ signRootRd x) σ.wr)
      (y.callEntry.withRegions (signEntryRd p y ++ signRootRd y) τ.wr) := by
  obtain pub0 := raw_sign_constants_pub pub
  obtain base := sign_entry_base_pub hp (raw_sign_constants px).1 (raw_sign_constants py).1
    pub0.1 (operation_reset_rd ox _) (operation_reset_rd oy _) x5 x6 y5 y6 dx dy
  sig_pub_keep [signWithCacheContract, signWithCacheSig, signSig, abi, VG.AArch64.argRegs] at base
  sig_pub [signWithCacheContract, signWithCacheSig, signSig, abi, VG.AArch64.argRegs,
    Abi.withConsts, pairedSignRootConsts_eq]
  obtain ⟨sp, hd, leak, h0, h1, h2, h3, h4, h5, h6⟩ := base
  exact ⟨sp, hd, by simpa only [sx, sy] using pub0.2.1,
    by simpa only [sx, sy] using pub0.2.2.1, by simpa only [sx, sy] using pub0.2.2.2,
    leak, h0, h1, h2, h3, h4, h5, h6⟩

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlKem.AArch64 (Only)

theorem sign_entry_bases {p : Params} {prepared : Bool} {x y : State}
    (h : (rawSignK p prepared abi).pub x y) : SameIn [.x0] x y := by
  cases prepared
  all_goals
    simp only [rawSignK, Bool.false_eq_true, ↓reduceIte] at h
    sig_pub [signContract, signSig, preparedSignContract, preparedSignSig,
      abi, VG.AArch64.argRegs] at h
    exact ⟨fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact h.2.2.1, h.1⟩

def RawSignEntryRel (p : Params) (prepared : Bool) (x y : State) : Prop :=
  (rawSignK p prepared (abi.withConsts pairedSignRootConsts)).pre x ∧
  (rawSignK p prepared (abi.withConsts pairedSignRootConsts)).pre y ∧
  (rawSignK p prepared (abi.withConsts pairedSignRootConsts)).pub x y

def SignEntryCallRel (p : Params) (prepared : Bool) (x y : State) : Prop :=
  ∃ σ τ, RawSignEntryRel p prepared σ τ ∧
    LinkedW [.x5, .x6] σ x ∧ LinkedW [.x5, .x6] τ y ∧
    x.gpr .x5 = σ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.skLen else 0) ∧
    x.gpr .x6 = BitVec.ofNat 64 (if prepared then 1024 * (p.ℓ + 2 * p.k) else 0) ∧
    y.gpr .x5 = τ.gpr .x0 + BitVec.ofNat 64 (if prepared then p.skLen else 0) ∧
    y.gpr .x6 = BitVec.ofNat 64 (if prepared then 1024 * (p.ℓ + 2 * p.k) else 0) ∧
    x.syms = σ.syms ∧ y.syms = τ.syms ∧ x.dit = σ.dit ∧ y.dit = τ.dit

def SignEntrySetupOut (p : Params) (prepared : Bool) (s t : State) : Prop :=
  (Only [.x5, .x6] s t ∧
    t.gpr .x5 = s.gpr .x0 + BitVec.ofNat 64 (if prepared then p.skLen else 0) ∧
    t.gpr .x6 = BitVec.ofNat 64 (if prepared then 1024 * (p.ℓ + 2 * p.k) else 0)) ∧ t.syms = s.syms

theorem sign_entry_setup_syms_ok (p : Params) (prepared : Bool) (s : State) :
    WP isa (.block (operationSetup p true prepared)) s (SignEntrySetupOut p prepared s) := by
  exact WP.mono_syms (operationSetup_ok p true prepared s) (fun _ h hy => ⟨h, hy⟩)

theorem sign_entry_ct {p : Params} (hp : Ok3 p) {fr : Impl.Frame.AArch64.Frames} {name : String} {code : Prog isa}
    (hv : ∀ σ, (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 128).pre σ →
      ∃ tr t, Exec isa code σ tr t ∧ abiPreserved σ t ∧
        (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 128).post σ t)
    (hct : ConstantTime isa (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 128).pre
      (signWithCacheContract p (abi.withConsts pairedSignRootConsts) 128).pub code) (prepared : Bool) :
    ConstantTime isa (rawSignK p prepared (abi.withConsts pairedSignRootConsts)).pre
      (rawSignK p prepared (abi.withConsts pairedSignRootConsts)).pub
      (Impl.MlDsa.AArch64.PreparedKey.Sign.entry fr name code p prepared) := by
  obtain hs : ∀ x y, RawSignEntryRel p prepared x y → x.sp = y.sp :=
    fun _ _ h => (sign_entry_bases (raw_sign_constants_pub h.2.2).1).2
  obtain trace : RelCT isa (RawSignEntryRel p prepared)
      (Impl.MlDsa.AArch64.PreparedKey.Sign.entry fr name code p prepared) (fun _ _ => True) := by
    unfold Impl.MlDsa.AArch64.PreparedKey.Sign.entry
    refine linkFrame_tr hs ?_
    change RelCT isa (LinkRel (RawSignEntryRel p prepared))
      (.seq (.block (operationSetup p true prepared)) (.call name code)) (fun _ _ => True)
    refine RelCT.seq (R := SignEntryCallRel p prepared) (RelCT.postDep
      (RelCT.mono (operationSetup_tr hp true prepared) (fun x y h => ?_) (fun _ _ _ => trivial))
      (fun x y _ => ⟨WP.dit (operationSetup_noWriteDit _ _ _) (sign_entry_setup_syms_ok p prepared x),
        WP.dit (operationSetup_noWriteDit _ _ _) (sign_entry_setup_syms_ok p prepared y)⟩)
      (fun x y x' y' h hx hy => ?_)) ?_
    · obtain ⟨σ, τ, h, ⟨lx, -, -⟩, ly, -, -⟩ := h
      refine ⟨fun r hr => ?_, lx.narrow.sp.trans ((congrArg (· - 16) (hs σ τ h)).trans ly.narrow.sp.symm)⟩
      obtain rfl := List.mem_singleton.mp hr
      exact (lx.narrow.get .x0 (by decide)).trans
        (((sign_entry_bases (raw_sign_constants_pub h.2.2).1).1 .x0 hr).trans (ly.narrow.get .x0 (by decide)).symm)
    · obtain ⟨σ, τ, h, ⟨lx, sx, dx⟩, ly, sy, dy⟩ := h
      exact ⟨σ, τ, h, lx.only hx.1.1.1, ly.only hy.1.1.1,
        hx.1.1.2.1.trans (congrArg (· + _) (lx.narrow.get .x0 (by decide))), hx.1.1.2.2,
        hy.1.1.2.1.trans (congrArg (· + _) (ly.narrow.get .x0 (by decide))), hy.1.1.2.2,
        hx.1.2.trans sx, hy.1.2.trans sy, hx.2.trans dx, hy.2.trans dy⟩
    · apply RelCT.callEx hv hct
      rintro x y ⟨σ, τ, h, ox, oy, x5, x6, y5, y6, sx, sy, dx, dy⟩
      obtain nx := ox.narrow
      obtain ny := oy.narrow
      refine ⟨signEntryRd p x ++ signRootRd x, σ.wr,
        signEntryRd p y ++ signRootRd y, τ.wr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have px := sign_entry_constants_pre hp h.1 nx sx x5 x6
        simpa only [State.callEntry_withRegions, State.withRegions_withRegions,
          signEntryRd, signRootRd, State.withRegions_gpr, operation_region_syms] using px
      · have py := sign_entry_constants_pre hp h.2.1 ny sy y5 y6
        simpa only [State.callEntry_withRegions, State.withRegions_withRegions,
          signEntryRd, signRootRd, State.withRegions_gpr, operation_region_syms] using py
      · have pub := sign_entry_pub hp h.1 h.2.1 h.2.2 nx ny sx sy x5 x6 y5 y6 dx dy
        simpa only [State.callEntry_withRegions, State.withRegions_withRegions,
          signEntryRd, signRootRd, State.withRegions_gpr, operation_region_syms] using pub
      · have cover := sign_entry_constants_covers h.1 nx sx x5 x6
        change Covers ((signEntryRd p x ++ signRootRd x) ++ σ.wr) (σ.rd ++ σ.wr) at cover
        exact cover.trans ox.cover
      · exact ox.coverW
      · have cover := sign_entry_constants_covers h.2.1 ny sy y5 y6
        change Covers ((signEntryRd p y ++ signRootRd y) ++ τ.wr) (τ.rd ++ τ.wr) at cover
        exact cover.trans oy.cover
      · exact oy.coverW
  intro x y tx ty x' y' hx hy hpub ex ey
  exact (trace x y tx ty x' y' ⟨hx, hy, hpub⟩ ex ey).1

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## Prepared signing entries have satisfiable layouts -/

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Optimized

def prepSecretWithTables (p : Params) (m : Mem) : State where
  gpr r := match r with | .x0 => 0x1000 | .x1 => 0x10000 | .x2 => 0x200000 | _ => 0
  sp := 0x1000000
  mem := m
  rd := [⟨0x1000, p.skLen⟩]
  wr := [⟨0x10000, preparedSecretKeyBytes p⟩, ⟨0x200000,1024⟩]

theorem prepSecretWithTables_pre {p : Params} (hp : Ok3 p) (m : Mem) :
    (prepareSecretKeyContract p abi 80).pre (prepSecretWithTables p m) := by
  rcases hp with rfl | rfl | rfl
  all_goals
    sig_pre [prepareSecretKeyContract, prepareSecretKeySig, abi, VG.AArch64.argRegs]
    sig_and_intros
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide +kernel

theorem prepare_secret_depth {p : Params} (hp : Ok3 p) :
    (Impl.MlDsa.AArch64.PreparedKey.prepareSecret p).aarch64Depth ≤ 5 := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem secret_preparation_preserves_roots {p : Params} (hp : Ok3 p) {m : Mem} {t : State}
    {tr : List Leak}
    (he : Exec isa (Impl.MlDsa.AArch64.PreparedKey.prepareSecret p) (prepSecretWithTables p m) tr t)
    {base : Addr} (hb : base = 1048576 ∨ base = 1052480 ∨ base = 1056384) :
    ∀ i < 512, t.mem.readW (base + BitVec.ofNat 64 (8 * i)) 64 =
      m.readW (base + BitVec.ofNat 64 (8 * i)) 64 := by
  obtain depth := prepare_secret_depth hp
  obtain bound : 16 * (Impl.MlDsa.AArch64.PreparedKey.prepareSecret p).aarch64Depth < 2 ^ 64 := by omega_using [depth]
  obtain frame := Exec.frameSp he bound
  intro i hi
  apply frame.readW (r := ⟨base,4096⟩)
    (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])) ?_ (by decide)
  intro R hR
  simp only [prepSecretWithTables, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · rcases hp with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals exact Region.disjoint_of_sep (by decide)
  · rcases hb with rfl | rfl | rfl
    all_goals exact Region.disjoint_of_sep (by decide)
  · have hs : Region.Sub (below (0x1000000 : Addr)
        (16 * (Impl.MlDsa.AArch64.PreparedKey.prepareSecret p).aarch64Depth))
        (below (0x1000000 : Addr) 80) := below_sub (by omega_using [depth]) (by decide)
    apply Region.Disjoint.sub_right _ hs
    rcases hb with rfl | rfl | rfl
    all_goals exact Region.disjoint_of_sep (by decide)

def rawSignSat (p : Params) (prepared : Bool) (m : Mem) : State where
  gpr r := match r with
    | .x0 => 0x10000 | .x1 => 0x20000 | .x2 => 0x30000 | .x3 => 0x40000 | .x4 => 0x400000 | _ => 0
  sp := 0x1000000
  mem := m
  rd := [⟨0x10000, rawSignBytes p prepared⟩, ⟨0x20000,64⟩, ⟨0x30000,32⟩]
  wr := [⟨0x40000,p.sigLen⟩,⟨0x400000,scratchWords p * 8⟩]

theorem raw_sign_sat_pre {p : Params} (hp : Ok3 p) {m : Mem}
    (prepared : Bool) (cache : prepared = true → PreparedSecretKey p m 0x10000) :
    (rawSignK p prepared abi).pre (rawSignSat p prepared m) := by
  cases prepared
  · rcases hp with rfl | rfl | rfl
    all_goals
      simp only [rawSignK, Bool.false_eq_true, ↓reduceIte]
      sig_pre [signContract, signSig, abi, VG.AArch64.argRegs]
      simp only [rawSignBytes, Bool.false_eq_true, ↓reduceIte]
      sig_and_intros
      all_goals first | exact Region.disjoint_of_sep (by decide) | decide +kernel
  · have cached := cache rfl
    rcases hp with rfl | rfl | rfl
    all_goals
      simp only [rawSignK, ↓reduceIte]
      sig_pre [preparedSignContract, preparedSignSig, abi, VG.AArch64.argRegs]
      simp only [rawSignBytes, ↓reduceIte]
      sig_and_intros
      all_goals first | exact cached | exact Region.disjoint_of_sep (by decide) | decide +kernel

theorem raw_sign_pre_extend {p : Params} {prepared : Bool} {s : State}
    (h : (rawSignK p prepared abi).pre (s.withRegions (rawSignRd p prepared s) s.wr))
    (hr : StaticRoots 144 s) (rp : PairedRoots 144 s)
    (hd : s.rd = rawSignRd p prepared s ++ signRootRd s) :
    (rawSignK p prepared (abi.withConsts pairedSignRootConsts)).pre s := by
  cases prepared
  all_goals
    simp only [rawSignK, Bool.false_eq_true, ↓reduceIte] at h ⊢
    sig_pre [signContract, signSig, preparedSignContract, preparedSignSig,
      abi, VG.AArch64.argRegs] at h
    sig_pre [signContract, signSig, preparedSignContract, preparedSignSig,
      abi, VG.AArch64.argRegs, Abi.withConsts, pairedSignRootConsts_eq,
      Abi.constRegions, Abi.constsHeld, TableConstants.staticNttWords_length,
      InverseTable.expandedWords_length, PairedTable.expandedWords_length, stackBelow]
    obtain ⟨sp, _rd, wr, d1, d2, d3, d4, d5, d6, d7,
      k1, k2, k3, k4, k5, n1, n2, n3, n4, tail⟩ := h
    exact ⟨sp,by rw [hd]; rfl,hr.forward.held,hr.inverse.held,rp.held,
      hr.forward.fit,hr.forward.writable,hr.forward.stack,hr.inverse.fit,
      hr.inverse.writable,hr.inverse.stack,rp.fit,rp.writable,rp.stack,
      hr.forward.aligned,hr.inverse.aligned,rp.aligned,by rw [hd]; rfl,
      wr,d1,d2,d3,d4,d5,d6,d7,k1,k2,k3,k4,k5,n1,n2,n3,n4,tail⟩

def rawSignConstSat (p : Params) (prepared : Bool) (m : Mem) : State :=
  { rawSignSat p prepared m with
    syms := fun name => if name = "VG_MLDSA_NTT_EXPANDED" then 1048576 else
      if name = "VG_MLDSA_INV_FOLDED" then 1052480 else 1056384
    rd := (rawSignSat p prepared m).rd ++ [⟨1048576,3904⟩,⟨1052480,3904⟩,⟨1056384,4096⟩] }

theorem rawSignConstSat_roots (p : Params) (hp : Ok3 p) (prepared : Bool) (m : Mem)
    (hf : ∀ i < 488, m.readW (1048576 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD i 0)
    (hi : ∀ i < 488, m.readW (1052480 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD i 0)
    (hp' : ∀ i < 512, m.readW (1056384 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Paired.expandedWords.getD i 0) :
    StaticRoots 144 (rawSignConstSat p prepared m) ∧ PairedRoots 144 (rawSignConstSat p prepared m) := by
  obtain forward : StaticTable 144 "VG_MLDSA_NTT_EXPANDED"
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords (rawSignConstSat p prepared m) := by
    refine ⟨hf, by dsimp [rawSignConstSat]; decide, ?_, ?_,
      by apply Region.disjoint_of_sep; dsimp [rawSignConstSat,rawSignSat]; decide,
      by rw [show (rawSignConstSat p prepared m).syms "VG_MLDSA_NTT_EXPANDED" = 1048576 from rfl]; decide⟩
    · exact Covers.one ⟨⟨1048576,3904⟩, by simp [rawSignConstSat], Region.contains_self _ _⟩
    · rcases hp with rfl | rfl | rfl
      all_goals
        simp only [rawSignConstSat,rawSignSat,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
        exact ⟨Region.disjoint_of_sep (by decide),Region.disjoint_of_sep (by decide)⟩
  obtain inverse : StaticTable 144 "VG_MLDSA_INV_FOLDED"
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords (rawSignConstSat p prepared m) := by
    refine ⟨hi, by dsimp [rawSignConstSat]; decide, ?_, ?_,
      by apply Region.disjoint_of_sep; dsimp [rawSignConstSat,rawSignSat]; decide,
      by rw [show (rawSignConstSat p prepared m).syms "VG_MLDSA_INV_FOLDED" = 1052480 from rfl]; decide⟩
    · exact Covers.one ⟨⟨1052480,3904⟩, by simp [rawSignConstSat], Region.contains_self _ _⟩
    · rcases hp with rfl | rfl | rfl
      all_goals
        simp only [rawSignConstSat,rawSignSat,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
        exact ⟨Region.disjoint_of_sep (by decide),Region.disjoint_of_sep (by decide)⟩
  obtain pair : PairedRoots 144 (rawSignConstSat p prepared m) := by
    refine ⟨hp', by dsimp [rawSignConstSat]; decide, ?_, ?_,
      by apply Region.disjoint_of_sep; dsimp [rawSignConstSat,rawSignSat]; decide,
      by rw [show (rawSignConstSat p prepared m).syms "VG_MLDSA_INV_PAIR" = 1056384 from rfl]; decide⟩
    · exact Covers.one ⟨⟨1056384,4096⟩, by simp [rawSignConstSat], Region.contains_self _ _⟩
    · rcases hp with rfl | rfl | rfl
      all_goals
        simp only [rawSignConstSat,rawSignSat,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
        exact ⟨Region.disjoint_of_sep (by decide),Region.disjoint_of_sep (by decide)⟩
  exact ⟨⟨forward,inverse⟩,pair⟩

theorem rawSignConstSat_pre {p : Params} (hp : Ok3 p) (prepared : Bool) (m : Mem)
    (hf : ∀ i < 488, m.readW (1048576 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD i 0)
    (hi : ∀ i < 488, m.readW (1052480 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD i 0)
    (hp' : ∀ i < 512, m.readW (1056384 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Paired.expandedWords.getD i 0)
    (cache : prepared = true → PreparedSecretKey p m 0x10000) :
    (rawSignK p prepared (abi.withConsts pairedSignRootConsts)).pre
      (rawSignConstSat p prepared m) := by
  obtain roots := rawSignConstSat_roots p hp prepared m hf hi hp'
  apply raw_sign_pre_extend ?_ roots.1 roots.2 rfl
  obtain base := raw_sign_sat_pre hp prepared cache
  cases prepared
  all_goals
    simp only [rawSignK,Bool.false_eq_true,↓reduceIte] at base ⊢
    sig_pre [signContract,signSig,preparedSignContract,preparedSignSig,
      abi,VG.AArch64.argRegs] at base ⊢
    exact base

theorem raw_sign_sat {p : Params} (hp : Ok3 p) (prepared : Bool) :
    ∃ s, (rawSignK p prepared (abi.withConsts pairedSignRootConsts)).pre s := by
  obtain roots := pairedRoots_entry (by decide) (pairedSign_sat hp)
  let m := (pairedSignSat p).mem
  have hf : ∀ i < 488, m.readW (1048576 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD i 0 := roots.2.1.forward.held
  have hi : ∀ i < 488, m.readW (1052480 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD i 0 := roots.2.1.inverse.held
  have hp' : ∀ i < 512, m.readW (1056384 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Paired.expandedWords.getD i 0 := roots.2.2.held
  cases prepared
  · exact ⟨rawSignConstSat p false m,
      rawSignConstSat_pre hp false m hf hi hp' (by intro h; cases h)⟩
  · obtain ⟨_,t,he,_,post⟩ := secret_correct hp (prepSecretWithTables p m) (prepSecretWithTables_pre hp m)
    sig_post [prepareSecretKeyContract,prepareSecretKeySig,abi,VG.AArch64.argRegs] at post
    have cache : PreparedSecretKey p t.mem 0x10000 := post.2
    obtain forward := secret_preparation_preserves_roots hp he (base := 1048576) (.inl rfl)
    obtain inverse := secret_preparation_preserves_roots hp he (base := 1052480) (.inr (.inl rfl))
    obtain pair := secret_preparation_preserves_roots hp he (base := 1056384) (.inr (.inr rfl))
    exact ⟨rawSignConstSat p true t.mem,
      rawSignConstSat_pre hp true t.mem
        (fun i hi' => (forward i (by omega_using [hi'])).trans (hf i hi'))
        (fun i hi' => (inverse i (by omega_using [hi'])).trans (hi i hi'))
        (fun i hi' => (pair i hi').trans (hp' i hi')) (fun _ => cache)⟩

theorem sign_entry_verified (v : Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p)
    (name : String) (prepared : Bool) :
    Verified target
      (Impl.MlDsa.AArch64.PreparedKey.Sign.entry v.callee.frames name
        (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache v.callee (primsWith v.callee) p) p prepared)
      (rawSignK p prepared (abi.withConsts pairedSignRootConsts)) :=
  ⟨sign_entry_correct hp (withCache_verified v p hp).1 (sign_withCache_dle v hp) prepared,
    sign_entry_ct hp (withCache_verified v p hp).1 (withCache_verified v p hp).2.1 prepared,
    raw_sign_sat hp prepared⟩
end VG.Proof.MlDsa.AArch64.PreparedKey
