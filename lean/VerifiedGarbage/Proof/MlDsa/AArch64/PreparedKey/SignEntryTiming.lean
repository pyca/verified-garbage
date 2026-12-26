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
public import VerifiedGarbage.Proof.Framework.AArch64.VerifiedLr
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
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseLCT
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRoots
public import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Compute
public import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Final
public import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Samp
public import VerifiedGarbage.Proof.MlDsa.Sign.Iter
public import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
public import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Lit
public import VerifiedGarbage.Spec.MlDsa
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejTwo
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.LazyInv
import VerifiedGarbage.Proof.MlKem.AArch64.Shared
import VerifiedGarbage.Proof.MlKem.AArch64.HashProof
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
import VerifiedGarbage.Proof.Sha3.AArch64.Instances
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
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.RootedCachedVerifyCT
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.RootedCachedVerifyPre
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.RootedCachedVerifySat
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TableWords
import VerifiedGarbage.Proof.Framework.EntryLocal
import VerifiedGarbage.Proof.Sha3.AArch64.Link
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCommitmentTiming
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCalls
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedArtifactDepth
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
meta import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.VerifyKeyRow
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Final
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Base
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Frag
meta import VerifiedGarbage.TCB.Code
meta import VerifiedGarbage.TCB.AArch64.Isa

/-! ### `MlDsa.AArch64.Message.OptimizedVerifyRoots`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Message.OptimizedVerify
open VG.Impl.Frame.AArch64 (Frames)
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
open VG.Impl.Frame.AArch64 (Frames)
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
  wr := [⟨0x10000,Verify.scrLen p⟩]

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

/-! ## The entries of the matrix, sampled between rows, and ML-DSA-87's last two beside the commitment's hash -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.PreparedKey.Verify (Beside early oSt hashStart hashFive hashRest lastP lastSeeds lastTwo triple single triples)
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Proof.MlDsa.Verify (w1Row aSeed)
open VG.Proof.MlDsa (coeffAt polyAt Reduced PolyIs poly4 seed4)
open VG.Proof.MlDsa.KeyGen (ifp ifn masked_one masked_zero)
open VG.Spec.Sha3 (bytesAt stateAt)
open VG.Proof.MlKem.AArch64 (pbytes)

variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

theorem beside_eq {p : Params} (hF : VFacts p) (hb : Beside p) : p=mlDsa87 := by
  rcases hF.mem with rfl|rfl|rfl
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · rfl

/-- A piece that writes `ws` keeps what `SC` says after the transform of `-c`, with `e` entries of `Â`, whose rows from `b`
on are there. -/
structure SCChkE (p : Params) (b e r : Nat) (ws : List (Ptr×Nat)) : Prop where
  vc : vcChk p ws=true
  hint : keepB (vR p) (vW p) ws (hP p 0) (1024*p.k)=true
  a : ∀r'<p.k,r≤r'→∀c<p.ℓ,p.ℓ*r'+c<e→keepB (vR p) (vW p) ws (aP (p.ℓ*(r'-b)+c)) 1024=true
  z : ∀i<p.ℓ,keepB (vR p) (vW p) ws (zP p i) 1024=true
  nc : keepB (vR p) (vW p) ws (nP p) 1024=true
  pre : keepB (vR p) (vW p) ws (bP p) (w1Len p*r)=true
  rows : ∀r'<r,keepB (vR p) (vW p) ws (rowP p r') (w1Len p)=true
  wr : ∀w∈ws,inB (vW p) w.1 w.2=true

theorem SCChk.toE {p : Params} {b e r : Nat} {ws : List (Ptr×Nat)} (H : SCChk p 0 r ws) (he : e≤p.ℓ*(b+3))
    (hw : ∀w∈ws,inB (vW p) w.1 w.2=true) : SCChkE p b e r ws :=
  ⟨H.vc,H.hint,fun r' _ _ c hc hl=>H.a (r'-b) (pos3 he hl) (Nat.zero_le _) c hc,H.z,H.nc,H.pre,H.rows,hw⟩

theorem SCChkE.append {p : Params} {b e r : Nat} {ws₁ ws₂ : List (Ptr×Nat)} (h₁ : SCChkE p b e r ws₁)
    (h₂ : SCChkE p b e r ws₂) : SCChkE p b e r (ws₁++ws₂) :=
  ⟨vcChk_append h₁.vc h₂.vc,keepB_append h₁.hint h₂.hint,
    fun r' hr' hl c hc he=>keepB_append (h₁.a r' hr' hl c hc he) (h₂.a r' hr' hl c hc he),
    fun i hi=>keepB_append (h₁.z i hi) (h₂.z i hi),keepB_append h₁.nc h₂.nc,keepB_append h₁.pre h₂.pre,
    fun r' hr'=>keepB_append (h₁.rows r' hr') (h₂.rows r' hr'),fun w hw=>(List.mem_append.mp hw).elim (h₁.wr w) (h₂.wr w)⟩

theorem at_pos {l b r c e g : Nat} (hb : b≤r) (hg : e=l*b+g) (h : l*r+c<e) : l*(r-b)+c<g := by
  have : l*r=l*b+l*(r-b) := by rw [← Nat.mul_add,Nat.add_sub_cancel' hb]
  omega_using [this,hg,h]

/-- A write to `scratch` after the entries before `e`, of which the last is at `g - 1`, and apart from the hint, `-c`,
`z` and the rows of `w′₁`. -/
theorem SCChkE.x26 {p : Params} (hF : VFacts p) {b e r g o n : Nat} (hr : r≤p.k) (hbr : b≤r) (hg : e=p.ℓ*b+g)
    (h1 : SV+120≤o) (h2 : o+n≤oP 0 ∨ oP g≤o) (h3 : o+n≤oP (3*p.ℓ) ∨ oP (3*p.ℓ+(2+p.k+p.ℓ))≤o)
    (h5 : o+n≤scrLen p) (h6 : g≤3*p.ℓ) : SCChkE p b e r [((.x26,o),n)] := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  have hs := scr_eq p
  have hi : inB (vR p++vW p) (.x26,o) n=true := (vinB_x26 p o n).trans (decide_eq_true h5)
  have bx : ∀{o' l : Nat},o'+l≤scrLen p→(o'+l≤o ∨ o+n≤o')→
      keepB (vR p) (vW p) [((.x26,o),n)] (.x26,o') l=true := fun h=>vkeepB_one_same h h5
  have hw : w1Len p*r≤1024 := by
    have := Nat.mul_le_mul_left (w1Len p) hr; rw [Nat.mul_comm (w1Len p) p.k] at this; have := hF.w1; omega_arith
  simp only [SV,oP] at h1 h2 h3
  refine ⟨?_,bx ?_ ?_,fun r' hr' hl' c hc he=>bx ?_ ?_,fun j hj=>bx ?_ ?_,bx ?_ ?_,bx ?_ ?_,fun r' hr'=>bx ?_ ?_,
    fun w hw=>by obtain rfl := List.mem_singleton.mp hw;exact (vinB_x26W p o n).trans (decide_eq_true h5)⟩
  · simp only [vcChk,Bool.and_eq_true]
    exact ⟨⟨⟨bx (by rw [hs];simp only [SV];omega_arith) (by simp only [SV];omega_arith),
      vkeepB_one_diff (by decide) ((vinB_x25 p 0 _).trans (decide_eq_true (Nat.le_of_eq (Nat.zero_add _)))) hi⟩,
      bx (by rw [hs];simp only [oMV];omega_arith) (by simp only [oMV];omega_arith)⟩,
      vkeepB_one_diff (by decide) ((vinB_x27 p 0 _).trans (decide_eq_true (Nat.le_of_eq (Nat.zero_add _)))) hi⟩
  all_goals simp only [oP]
  · rw [hs];omega_arith
  · omega_arith
  · have := at_pos (Nat.le_trans hbr hl') hg he;rw [hs];omega_arith
  · have := at_pos (Nat.le_trans hbr hl') hg he;omega_arith
  · rw [hs];omega_arith
  · omega_arith
  · rw [hs];omega_arith
  · omega_arith
  · rw [hs];omega_arith
  · omega_arith
  · have := Nat.mul_le_mul_left (w1Len p) (show r'+1≤r from hr');rw [Nat.mul_succ] at this;rw [hs];omega_arith
  · have := Nat.mul_le_mul_left (w1Len p) (show r'+1≤r from hr');rw [Nat.mul_succ] at this;omega_arith

theorem SC.keepE {p : Params} (hF : VFacts p) {S : Nat} {u : VCur} {σ : State} (hp : vPre p S σ)
    {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {j r : Nat}
    {s t : State} (hs : SC p S u σ h A' c0 q j true r s) {ws : List (Ptr×Nat)}
    (hP : PPostB S s t ws) (hc : SCChkE p u.b u.e r ws) (hy : t.syms=s.syms) (h24 : t.gpr .x24=s.gpr .x24)
    (hz : u.blocks=none∨keepB (vR p) (vW p) ws (sc 0) 200=true) :
    SC p S u σ h A' c0 q j true r t := by
  have L := hs.vc.lay hF hp
  exact ⟨hs.vc.step hF hp hP hc.vc,hs.roots.step_layout L hP hy hc.wr,hs.hh,
    L.keepHint hP hc.hint hs.hint,hs.nok,hs.gd,hs.base,hs.room,
    fun h0 r' hr' hl c hcc he=>L.keepPoly hP (hc.a r' hr' hl c hcc he) (hs.a h0 r' hr' hl c hcc he),hs.key,
    fun i hi=>stored_keep L hP (hc.z i hi) (hs.z i hi),(fun h=>nomatch h),
    fun h=>Sign.keepLazyPoly L hP hc.nc (hs.nc h),
    fun r' hr'=>by rw [L.keepBytes hP (hc.rows r' hr')];exact hs.rows r' hr',
    by rw [h24];exact hs.x24,fun d hd=>hashed_keep L hP hc.pre
      (hz.resolve_left fun h=>by rw [h] at hd;cases hd) (hs.hash d hd)⟩

section
variable {p : Params} {S : Nat} {u : VCur} {σ s : State} {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly}
  {q : Bool} {j r : Nat} {cn : Bool}

/-- The hash's state, known or not. -/
theorem SC.withHash (hs : SC p S u σ h A' c0 q j cn r s) (o : Option Nat)
    (ho : ∀d,o=some d→Hashed p σ r d s.mem (pa s (bP p)) (pa s (sc 0))) : SC p S ⟨u.b,u.e,o⟩ σ h A' c0 q j cn r s :=
  ⟨hs.vc,hs.roots,hs.hh,hs.hint,hs.nok,hs.gd,hs.base,hs.room,hs.a,hs.key,hs.z,hs.c,hs.nc,hs.rows,hs.x24,ho⟩

theorem SC.drop (hs : SC p S u σ h A' c0 q j cn r s) : SC p S ⟨u.b,u.e,none⟩ σ h A' c0 q j cn r s :=
  hs.withHash none fun _ h=>nomatch h

/-- With a key's matrix, no entry is sampled. -/
theorem SC.withE (hs : SC p S u σ h A' c0 q j cn r s) (h0 : σ.gpr .x22≠0) (e : Nat)
    (he : e≤p.ℓ*(u.b+3)) : SC p S ⟨u.b,e,u.blocks⟩ σ h A' c0 q j cn r s :=
  ⟨hs.vc,hs.roots,hs.hh,hs.hint,hs.nok,
    ⟨fun hq=>⟨fun r hr c hc _=>(hs.gd.1 hq).1 r hr c hc fun h=>absurd h h0,(hs.gd.1 hq).2⟩,hs.gd.2⟩,
    hs.base,he,fun h=>absurd h h0,hs.key,hs.z,hs.c,hs.nc,hs.rows,hs.x24,hs.hash⟩

/-- Once the entries sampled are those of the rows computed, the next ones can take their place. -/
theorem SC.rebase (hs : SC p S u σ h A' c0 q j cn r s) (he : u.e≤p.ℓ*r) :
    SC p S ⟨r,u.e,u.blocks⟩ σ h A' c0 q j cn r s :=
  ⟨hs.vc,hs.roots,hs.hh,hs.hint,hs.nok,hs.gd,Nat.le_refl _,Nat.le_trans he (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)),
    fun _ _ _ hr' c _ hc=>absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left p.ℓ hr') (Nat.le_add_right _ c))
      (Nat.lt_of_lt_of_le hc he)) (Nat.lt_irrefl _),hs.key,hs.z,hs.c,hs.nc,hs.rows,hs.x24,hs.hash⟩

end

/-! ## The hash's blocks -/

theorem hash_ws {p : Params} (hF : VFacts p) {b e r : Nat} (hr : r≤p.k) (he : e≤p.ℓ*(b+3)) :
    SCChkE p b e r [(sc 0,200),(sc 200,640)] := by
  refine SCChk.toE (by scchks hF hr) he ?_
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl <;> vlayd

/-- The first of the rows whose entries are beside the hash. -/
abbrev lastB (p : Params) : Nat := 3*(p.k/3)

theorem hashed_more {p : Params} {σ : State} {r d m : Nat} {s t : State} (hd : 1≤d)
    (hr : 136*(d+m)≤64+w1Len p*r) (hb : bytesAt t.mem (pa t (bP p)) (w1Len p*r)=bytesAt s.mem (pa s (bP p)) (w1Len p*r))
    {a : Addr} (hs : stateAt t.mem a=VG.Spec.Sha3.absorb 136 ((vMu σ ++ bytesAt s.mem (pa s (bP p)) (136*d-64)) ++
      bytesAt s.mem (pa s (bP p)+BitVec.ofNat 64 (136*d-64)) (136*m))) :
    Hashed p σ r (d+m) t.mem (pa t (bP p)) a := by
  refine ⟨hr,by omega_using [hd],hs.trans ?_⟩
  have hl : 136*(d+m)-64≤w1Len p*r := by omega_using [hr]
  rw [← Proof.MlKem.bytesAt_take _ _ hl,hb,Proof.MlKem.bytesAt_take _ _ hl,List.append_assoc,
    show 136*(d+m)-64=136*d-64+136*m by omega_using [hd],Proof.MlKem.bytesAt_add]

theorem Hashed.len {p : Params} {σ : State} {r d : Nat} {m : Mem} {b a : Addr} (h : Hashed p σ r d m b a) :
    (vMu σ ++ bytesAt m b (136*d-64)).length%136=0 := by
  have h1 := h.2.1
  rw [List.length_append,Proof.MlKem.bytesAt_length,Proof.MlKem.bytesAt_length]
  omega_using [h1]

section
variable {S : Nat} (hstk : 64≤S) (hS : S<2^64) {p : Params} (hF : VFacts p) (hb : Beside p)
include hstk hS hF hb

theorem hashStart_vpiece {e : Nat} : VPiece p S (SCx p S ⟨lastB p,e,none⟩ p.ℓ true (p.k-1)) (SCx p S ⟨lastB p,e,some 1⟩ p.ℓ true (p.k-1))
    (hashStart keccak.callee p) := by
  refine ⟨fun σ s hp ⟨h,A,c,q,hs⟩=>?_,vrel_of (Q:=VTwo p S) ?_
    fun _ _ _ _ p₁ p₂ pub ⟨_,_,_,_,h₁⟩ ⟨_,_,_,_,h₂⟩=>vc_two hF p₁ p₂ pub h₁.vc h₂.vc⟩
  · have L := hs.vc.lay hF hp
    unfold hashStart
    refine WP.mono_syms (absorbs0_ok hstk hS L (st:=0) (wk:=200) (by decide) (by decide)
      (out:=⟨.x26,oCT,p.ctildeLen⟩) (by obtain rfl := beside_eq hF hb;decide) ?_) fun t ⟨hP,h24,hv⟩ hy=>?_
    · simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,List.length_append,
        pbytes,Proof.MlKem.bytesAt_length]
    have hc := hash_ws hF (Nat.sub_le p.k 1) hs.room
    refine ⟨h,A,c,q,(hs.keepE hF hp hP hc hy h24 (.inl rfl)).withHash (some 1) ?_⟩
    rintro _ ⟨⟩
    have hl : 136*1-64≤w1Len p*(p.k-1) := by obtain rfl := beside_eq hF hb;decide
    refine ⟨by obtain rfl := beside_eq hF hb;decide,Nat.le_refl _,?_⟩
    rw [sc_pa hP,hv,← Proof.MlKem.bytesAt_take _ _ hl,L.keepBytes hP hc.pre,Proof.MlKem.bytesAt_take _ _ hl,← hs.vc.mu]
    simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
  · obtain rfl := beside_eq hF hb
    obtain ⟨hint,hh⟩ := keccak.mldsaVerifyStartTaint
    exact VectorTaint.relRegs bases (fun x y h=>h.bases) hh

theorem hashFive_vpiece {e : Nat} : VPiece p S (fun σ s=>SCx p S ⟨lastB p,e,some 1⟩ p.ℓ true (p.k-1) σ s ∧ σ.gpr .x22≠0)
    (SCx p S ⟨lastB p,p.k*p.ℓ,some 6⟩ p.ℓ true (p.k-1)) (hashFive keccak.callee p) := by
  refine ⟨fun σ s hp ⟨⟨h,A,c,q,hs⟩,h0⟩=>?_,vrel_of (Q:=VTwo p S) ?_
    fun _ _ _ _ p₁ p₂ pub ⟨⟨_,_,_,_,h₁⟩,_⟩ ⟨⟨_,_,_,_,h₂⟩,_⟩=>vc_two hF p₁ p₂ pub h₁.vc h₂.vc⟩
  · have L := hs.vc.lay hF hp
    have H := hs.hash 1 rfl
    unfold hashFive
    refine WP.mono_syms (absorbs_ok hstk hS L (st:=0) (wk:=200) (by decide) (by decide)
      (out:=⟨.x26,oCT,p.ctildeLen⟩) (by obtain rfl := beside_eq hF hb;decide) H.2.2 H.len ?_) fun t ⟨hP,h24,hv⟩ hy=>?_
    · have := H.len
      rw [List.length_append]
      simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,
        pbytes,Proof.MlKem.bytesAt_length]
      omega_using [this]
    have hc := hash_ws hF (Nat.sub_le p.k 1) hs.room
    refine ⟨h,A,c,q,((hs.drop.keepE hF hp hP hc hy h24 (.inl rfl)).withE h0 _ (by obtain rfl := beside_eq hF hb;exact (by decide : mlDsa87.k*mlDsa87.ℓ≤mlDsa87.ℓ*(lastB mlDsa87+3)))).withHash (some 6) ?_⟩
    rintro _ ⟨⟩
    refine hashed_more (d:=1) (m:=5) (Nat.le_refl _) (by obtain rfl := beside_eq hF hb;decide) (L.keepBytes hP hc.pre) ?_
    rw [sc_pa hP,hv]
    simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
    rw [show pa s (bP p)+BitVec.ofNat 64 (136*1-64)=pa s (sc ((bP p).2+72)) from sc_add _ _ _]
  · obtain rfl := beside_eq hF hb
    obtain ⟨hint,hh⟩ := keccak.mldsaVerifyFiveTaint
    exact VectorTaint.relRegs bases (fun x y h=>h.bases) hh

end

/-! ## The last two entries -/

/-- Between the pieces of the samplers: `f` of the state too, and no matrix in the key. -/
abbrev SampI (p : Params) (S : Nat) (u : VCur) (r : Nat) (f : State→State→Prop) (σ s : State) : Prop :=
  ∃h A c q,SC p S u σ h A c q p.ℓ true r s ∧ σ.gpr .x22=0 ∧ f σ s

abbrev LastI (p : Params) (S : Nat) (u : VCur) (f : State→State→Prop) (σ s : State) : Prop := SampI p S u (p.k-1) f σ s

/-- `ρ` at the seed, and in the first `j` seeds of the three-at-a-time sampler. -/
abbrev LastRho (p : Params) (j : Nat) (σ s : State) : Prop :=
  bytesAt s.mem (pa s (sc oSA)) 32=(vPk p σ).take 32 ∧
    ∀k<j,bytesAt s.mem (pa s (sc (oSA4+34*k))) 32=(vPk p σ).take 32

/-- The seeds of `m` entries from `e` on. -/
abbrev SeedsAt (p : Params) (e m : Nat) (σ s : State) : Prop :=
  ∀k<m,bytesAt s.mem (pa s (sc (oSA4+34*k))) 34=seedOf p σ (e+k)

/-- The hash's state, after `d` blocks, at `scratch + o`. -/
abbrev HashAt (p : Params) (o d : Nat) (σ s : State) : Prop :=
  Hashed p σ (p.k-1) d s.mem (pa s (bP p)) (pa s (sc o))

theorem samp_two {p : Params} (hF : VFacts p) {S r : Nat} {u : VCur} {f : State→State→Prop} {σ₁ σ₂ x y : State}
    (p₁ : vPre p S σ₁) (p₂ : vPre p S σ₂) (pub : vPub p S σ₁ σ₂) (h₁ : SampI p S u r f σ₁ x) (h₂ : SampI p S u r f σ₂ y) :
    VTwo p S x y := by
  obtain ⟨_,_,_,_,h₁,_⟩ := h₁
  obtain ⟨_,_,_,_,h₂,_⟩ := h₂
  exact vc_two hF p₁ p₂ pub h₁.vc h₂.vc

/-- A copy of the hash's state. -/
theorem copyState_ok {S : Nat} {rbs wbs : List (Reg×Nat)} {s : State} (L : Lay S rbs wbs s) {a b : Nat}
    (ha : inB (rbs++wbs) (sc a) 200=true) (hb : inB wbs (sc b) 200=true) (hd : sepB rbs wbs (sc a) 200 (sc b) 200=true) :
    WP isa (.block (VG.Impl.MlDsa.AArch64.PreparedKey.Verify.copyState a b)) s fun t=>PPostB S s t [(sc b,200)] ∧ t.gpr .x24=s.gpr .x24 ∧
      stateAt t.mem (pa s (sc b))=stateAt s.mem (pa s (sc a)) := by
  unfold VG.Impl.MlDsa.AArch64.PreparedKey.Verify.copyState
  rw [List.append_assoc]
  refine lea_ok (by decide) _ fun s₁ h₁ e₁=>lea_ok (by decide) _ fun s₂ h₂ e₂=>?_
  have h₁₂ := h₁.trans h₂
  refine WP.mono (Proof.MlDsa.AArch64.Optimized.ResidentRej.Two.copy25_ok (by decide) (by decide)
    (a:=pa s (sc a)) (b:=pa s (sc b)) ((h₂.get .x9).trans e₁) (by rw [e₂,h₁.get .x26])
    (fun o k hk=>?_) (fun o k hk=>?_) (L.disj hd)) fun t ⟨k₂,f,e⟩=>
      ⟨postB_of_keep (h₁₂.keep.trans k₂) (by decide) (by rw [h₁₂.mem] at f;exact f),
        (h₁₂.keep.trans k₂).get .x24,by rw [e,h₁₂.mem]⟩
  · rw [h₁₂.rd,h₁₂.wr]
    exact L.cR ha _ _ ⟨_,List.mem_singleton_self _,Offset.contains_base _ (by omega) (by omega)⟩
  · rw [h₁₂.wr]
    exact L.cW hb _ _ ⟨_,List.mem_singleton_self _,Offset.contains_base _ (by omega) (by omega)⟩

local macro "chke " hF:term:max hb:term:max : tactic => `(tactic| (
  rw [beside_eq $hF $hb]
  constructor <;> decide +kernel))

section
variable {S : Nat} {p : Params} (hF : VFacts p) {u : VCur} {r : Nat} (hr : r≤p.k)
include hF hr

theorem rho_vpiece : VPiece p S (SampI p S u r fun _ _=>True) (SampI p S u r (LastRho p 0))
    (.block (Impl.MlKem.AArch64.copy32 .x25 0 .x26 oSA)) := by
  refine ⟨fun σ s hp ⟨h,A,c,q,hs,h0,_⟩=>?_,vrel_of (Q:=VTwo p S) ?_ fun _ _ _ _=>samp_two hF⟩
  · have L := hs.vc.lay hF hp
    refine WP.mono_syms (copyP_ok L (dst:=sc oSA) (src:=(.x25,0)) (by vlayd)) fun t ⟨hP,hk,hv⟩ hy=>?_
    have hc : SCChkE p u.b u.e r [(sc oSA,32)] := SCChk.toE (by simp only [oSA];scchks hF hr) hs.room fun w hw=>by
      obtain rfl := List.mem_singleton.mp hw;vlayd
    refine ⟨h,A,c,q,hs.keepE hF hp hP hc hy (hk.get .x24) (.inr (by vlayd)),h0,?_,fun _ h=>absurd h (Nat.not_lt_zero _)⟩
    rw [sc_pa hP,hv,hs.vc.pkSlice (by rw [hF.pk];omega_using []),List.drop_zero]
  · exact taintRel bases (fun _ _ h=>h.bases) (by taint_decide)

theorem copy_vpiece {m : Nat} (hm : m=2∨m=3) : VPiece p S (SampI p S u r (LastRho p 0)) (SampI p S u r (LastRho p m))
    (.block ((List.range m).flatMap copySeed)) := by
  refine ⟨fun σ s hp hs=>?_,vrel_of (Q:=VTwo p S) ?_ fun _ _ _ _=>samp_two hF⟩
  · refine wp_range_flatMap (M:=isa) (N:=m) (fun j t=>SampI p S u r (LastRho p j) σ t) ?_
      m (Nat.le_refl _) s hs
    intro j s hj ⟨h,A,c,q,hs,h0,ha,hd⟩
    have hj3 : j<3 := by omega_using [hj,hm]
    have L := hs.vc.lay hF hp
    refine WP.mono_syms (copySeed_generic L (by vlayd) (by clear hj hm;vlayd) (by clear hj hm;vlayd)) fun t ⟨hP,hk,hv⟩ hy=>?_
    have hc : SCChkE p u.b u.e r [(sc (oSA4+34*j),32)] := SCChk.toE (by
        simp only [oSA4];scchks hF hr) hs.room fun w hw=>by
      obtain rfl := List.mem_singleton.mp hw;clear hj hm;vlayd
    refine ⟨h,A,c,q,hs.keepE hF hp hP hc hy (hk.get .x24) (.inr (by clear hj hm;vlayd)),h0,?_,fun k hk=>?_⟩
    · rw [L.keepBytes hP (by clear hj hm;vlayd)];exact ha
    · by_cases he : k=j
      · subst k
        rw [sc_pa hP,hv,ha]
      · have hk3 : k<3 := by omega_using [hk,hj3]
        rw [L.keepBytes hP (by clear hj hm hk;vlayd)]
        exact hd k (by omega_using [hk,he])
  · rcases hm with rfl|rfl <;> exact taintRel [.x26] (fun _ _ h=>h.x26) (by taint_decide)

theorem idx_vpiece {e m : Nat} (hm : m≤3) (he : e<56) : VPiece p S (SampI p S u r (LastRho p m))
    (SampI p S u r fun σ s=>LastRho p m σ s ∧ SeedsAt p e m σ s) (setIdx3 p.ℓ e) := by
  refine ⟨fun σ s hp ⟨h,A,c,q,hs,h0,ha,hd⟩=>?_,vrel_of (Q:=VTwo p S)
    (taintRel [.x26] (fun _ _ h=>h.x26) (slots_taint p.ℓ e)) fun _ _ _ _=>samp_two hF⟩
  have L := hs.vc.lay hF hp
  refine WP.mono_syms (setIdx3_ok L (by vlayd) p.ℓ e) fun t ⟨hP,hk,hi⟩ hy=>?_
  have hc : SCChkE p u.b u.e r idxWs := SCChk.toE (by
      simp only [idxWs,List.range,List.range.loop,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
        oIdx,Nat.mul_zero];scchks hF hr) hs.room (by vlayd)
  have rho : ∀k<m,bytesAt t.mem (pa t (sc (oSA4+34*k))) 32=(vPk p σ).take 32 := fun k hk=>by
    have hk3 := Nat.lt_of_lt_of_le hk hm
    rw [L.keepBytes hP (by clear hk hm;vlayd)];exact hd k hk
  refine ⟨h,A,c,q,hs.keepE hF hp hP hc hy (hk.get .x24) (.inr (by vlayd)),h0,
    ⟨by rw [L.keepBytes hP (by vlayd)];exact ha,rho⟩,fun k hk=>?_⟩
  have hk3 := Nat.lt_of_lt_of_le hk hm
  have b := hi k hk3
  rw [idxBytes_ok p.ℓ (by vlayd) e he k hk3,← sc_pa hP] at b
  rw [bytes34,rho k hk,sc_add,seedOf,aSeed,integerToBytes_one,integerToBytes_one,List.append_assoc]
  exact congrArg (_ ++ ·) b

end

section
variable {S : Nat} {p : Params} (hF : VFacts p) (hb : Beside p)
include hF hb

theorem lastMove_vpiece : VPiece p S (LastI p S ⟨lastB p,early p,some 1⟩ (SeedsAt p (early p) 2))
    (LastI p S ⟨lastB p,early p,none⟩ fun σ s=>SeedsAt p (early p) 2 σ s ∧ HashAt p (oSt p) 1 σ s) (.block (VG.Impl.MlDsa.AArch64.PreparedKey.Verify.copyState 0 (oSt p))) := by
  refine ⟨fun σ s hp ⟨h,A,c,q,hs,h0,hd⟩=>?_,vrel_of (Q:=VTwo p S) ?_ fun _ _ _ _=>samp_two hF⟩
  · have L := hs.vc.lay hF hp
    refine WP.mono_syms (copyState_ok L (a:=0) (b:=oSt p) (by vlayd) (by vlayd) (by vlayd)) fun t ⟨hP,h24,hv⟩ hy=>?_
    have hc : SCChkE p (lastB p) (early p) (p.k-1) [(sc (oSt p),200)] := by chke hF hb
    obtain ⟨H1,H2,H3⟩ := hs.hash 1 rfl
    refine ⟨h,A,c,q,hs.drop.keepE hF hp hP hc hy h24 (.inl rfl),h0,fun k hk=>?_,H1,H2,?_⟩
    · rw [L.keepBytes hP (by vlayd)];exact hd k hk
    · have hl : 136*1-64≤w1Len p*(p.k-1) := by omega_using [H1]
      rw [sc_pa hP,hv,H3,← Proof.MlKem.bytesAt_take _ _ hl,← L.keepBytes hP hc.pre,Proof.MlKem.bytesAt_take _ _ hl]
  · obtain rfl := beside_eq hF hb
    exact taintRel [.x26] (fun _ _ h=>h.x26) (by taint_decide)

theorem lastBack_vpiece {d : Nat} : VPiece p S (LastI p S ⟨lastB p,p.k*p.ℓ,none⟩ (HashAt p (oSt p) d))
    (SCx p S ⟨lastB p,p.k*p.ℓ,some d⟩ p.ℓ true (p.k-1)) (.block (VG.Impl.MlDsa.AArch64.PreparedKey.Verify.copyState (oSt p) 0)) := by
  refine ⟨fun σ s hp ⟨h,A,c,q,hs,h0,H1,H2,H3⟩=>?_,vrel_of (Q:=VTwo p S) ?_ fun _ _ _ _=>samp_two hF⟩
  · have L := hs.vc.lay hF hp
    refine WP.mono_syms (copyState_ok L (a:=oSt p) (b:=0) (by vlayd) (by vlayd) (by vlayd)) fun t ⟨hP,h24,hv⟩ hy=>?_
    have hc : SCChkE p (lastB p) (p.k*p.ℓ) (p.k-1) [(sc 0,200)] := by chke hF hb
    refine ⟨h,A,c,q,(hs.keepE hF hp hP hc hy h24 (.inl rfl)).withHash (some d) ?_⟩
    rintro _ ⟨⟩
    have hl : 136*d-64≤w1Len p*(p.k-1) := by omega_using [H1]
    refine ⟨H1,H2,?_⟩
    rw [sc_pa hP,hv,H3,← Proof.MlKem.bytesAt_take _ _ hl,← L.keepBytes hP hc.pre,Proof.MlKem.bytesAt_take _ _ hl]
  · obtain rfl := beside_eq hF hb
    exact taintRel [.x26] (fun _ _ h=>h.x26) (by taint_decide)

end

theorem dotAcc_congr {p : Params} {sg : List Byte} {A B : Nat→Nat→Poly} {r : Nat} : ∀{j : Nat},
    (∀c<j,A r c=B r c)→Proof.MlDsa.Verify.dotAcc p sg A r j=Proof.MlDsa.Verify.dotAcc p sg B r j
  | 0,_=>rfl
  | j+1,h=>by
    rw [Proof.MlDsa.Verify.dotAcc,Proof.MlDsa.Verify.dotAcc,dotAcc_congr fun c hc=>h c (Nat.lt_succ_of_lt hc),
      h j (Nat.lt_succ_self j)]

theorem w1Row_congr {p : Params} {pk sg : List Byte} {A B : Nat→Nat→Poly} {ch : Poly} {h : List (Vector Bool n)}
    {r : Nat} (e : ∀c<p.ℓ,A r c=B r c) : w1Row p pk sg A ch h r=w1Row p pk sg B ch h r := by
  rw [w1Row,w1Row,Proof.MlDsa.Verify.wRow,Proof.MlDsa.Verify.wRow,dotAcc_congr e]

/-- The next `n` entries of `Â` sampled, from the one at `g` on, and masked by the sampler's result `x`. -/
theorem SC.advance {p : Params} (hF : VFacts p) {S : Nat} {o : Option Nat} {b g : Nat} {σ : State} (hp : vPre p S σ)
    {h : List (Vector Bool Spec.MlDsa.n)} {A : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {j e n r : Nat} {s t : State}
    (h0 : σ.gpr .x22=0) (he : e+n≤p.k*p.ℓ) (hrm : e+n≤p.ℓ*(b+3)) (hg : e=p.ℓ*b+g)
    (hr : p.ℓ*r≤e) (hs : SC p S ⟨b,e,o⟩ σ h A c0 q j true r s)
    {seed : Nat→List Byte}
    (sd : ∀k<n,seed k=seedOf p σ (e+k)) {ws : List (Ptr×Nat)} (hP : PPostB S s t ws)
    (hc : SCChkE p b e r ws) (hy : t.syms=s.syms) {m : Mem} {x : BitVec 64} (hx : x.setWidth 32=0 ∨ x.setWidth 32=1)
    (h24 : t.gpr .x24=((s.gpr .x24).setWidth 32 &&& x.setWidth 32).setWidth 64)
    (hco : ∀k<n,∀i<256,coeffAt t.mem (poly4 (pa s (aP g)) k) i=
      if x.setWidth 32=1 then coeffAt m (poly4 (pa s (aP g)) k) i else 0)
    (hred : x.setWidth 32=1→∀k<n,Reduced m (poly4 (pa s (aP g)) k))
    (hout : (x.setWidth 32=1 ∧ ∀k<n,∃b : Bounds,rejNTTPoly b.rejNTT (seed k)=
        some (polyAt m (poly4 (pa s (aP g)) k))) ∨
      (x.setWidth 32=0 ∧ ∃k<n,rejNTTPoly minBounds.rejNTT (seed k)=none)) :
    ∃A' q',SC p S ⟨b,e+n,none⟩ σ h A' c0 q' j true r t := by
  have L := hs.vc.lay hF hp
  have hl := hF.l
  have e3 : ∀k,pa t (aP (g+k))=poly4 (pa s (aP g)) k := fun k=>by rw [pa_poly4,sc_pa hP]
  obtain ⟨A',eA⟩ : ∃A' : Nat→Nat→Poly,A'=fun r c=>if p.ℓ*r+c<e then A r c else polyAt t.mem (pa t (aP (p.ℓ*(r-b)+c))) :=
    ⟨_,rfl⟩
  have old : ∀{r' c},p.ℓ*r'+c<e→A' r' c=A r' c := fun hx=>by rw [eA];exact ifp hx _ _
  have new : ∀{r' c k},p.ℓ*r'+c=e+k→p.ℓ*(r'-b)+c=g+k→A' r' c=polyAt t.mem (poly4 (pa s (aP g)) k) := fun {r' c k} hk hk'=>by
    rw [eA];simp only [hk,hk',ifn (Nat.not_lt.mpr (Nat.le_add_right e k)),e3]
  have split : ∀{r' c},c<p.ℓ→¬p.ℓ*r'+c<e→p.ℓ*r'+c<e+n→∃k<n,p.ℓ*r'+c=e+k ∧ p.ℓ*(r'-b)+c=g+k := fun {r' c} hc' hlt hlt'=>by
    have h1 : p.ℓ*r<p.ℓ*(r'+1) := by rw [Nat.mul_succ];omega_using [hr,hc',hlt]
    have h2 : b≤r' := Nat.le_trans hs.base (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h1))
    have h3 : p.ℓ*r'=p.ℓ*b+p.ℓ*(r'-b) := by rw [← Nat.mul_add,Nat.add_sub_cancel' h2]
    exact ⟨p.ℓ*r'+c-e,by omega_using [hlt',hlt],by omega_using [hlt],by omega_using [hlt,h3,hg]⟩
  refine ⟨A',q && (x.setWidth 32==1),hs.vc.step hF hp hP hc.vc,hs.roots.step_layout L hP hy hc.wr,hs.hh,
    L.keepHint hP hc.hint hs.hint,hs.nok,⟨fun hq=>?_,fun hq=>?_⟩,hs.base,hrm,fun _ r' hr' hl' c hc' hlt'=>?_,fun h=>absurd h0 h,
    fun i hi=>stored_keep L hP (hc.z i hi) (hs.z i hi),(fun h=>nomatch h),
    fun h=>Sign.keepLazyPoly L hP hc.nc (hs.nc h),fun r' hr'=>?_,?_,fun _ h=>nomatch h⟩
  · simp only [Bool.and_eq_true,beq_iff_eq] at hq
    refine ⟨fun r' hr' c hc' hlt'=>?_,(hs.gd.1 hq.1).2⟩
    by_cases hlt : p.ℓ*r'+c<e
    · rw [old hlt];exact (hs.gd.1 hq.1).1 r' hr' c hc' fun _=>hlt
    · obtain ⟨k,hk,ek,ek'⟩ := split hc' hlt (hlt' h0)
      rcases hout with ⟨_,hb⟩|⟨hz,_⟩
      · obtain ⟨b,hb⟩ := hb k hk
        exact ⟨b,by rw [new ek ek',(masked_one hq.2 (hco k hk)).1,← seedOf_ar p σ hc',ek,← sd k hk];exact hb⟩
      · rw [hq.2] at hz;exact absurd hz (by decide)
  · cases hqq : q
    · exact hs.gd.2 hqq
    · rw [hqq] at hq
      simp only [Bool.true_and,beq_eq_false_iff_ne,ne_eq] at hq
      rcases hout with ⟨h1,_⟩|⟨_,k,hk,hn⟩
      · exact absurd h1 hq
      · have hl0 : 0<p.ℓ := by omega_using [hl]
        refine .inl ⟨(e+k)/p.ℓ,Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm];omega_using [he,hk]),(e+k)%p.ℓ,
          Nat.mod_lt _ hl0,?_⟩
        rw [← seedOf_ar p σ (Nat.mod_lt _ hl0),Nat.div_add_mod,← sd k hk];exact hn
  · by_cases hlt : p.ℓ*r'+c<e
    · rw [old hlt];exact L.keepPoly hP (hc.a r' hr' hl' c hc' hlt) (hs.a h0 r' hr' hl' c hc' hlt)
    · obtain ⟨k,hk,ek,ek'⟩ := split hc' hlt hlt'
      rw [new ek ek',ek',e3]
      refine ⟨?_,rfl⟩
      by_cases h1 : x.setWidth 32=1
      · exact (masked_one h1 (hco k hk)).2 (hred h1 k hk)
      · exact (masked_zero h1 (hco k hk)).1
  · rw [L.keepBytes hP (hc.rows r' hr'),hs.rows r' hr']
    refine congrArg (Spec.MlDsa.simpleBitPack · _) (w1Row_congr fun c hc'=>(old ?_).symm)
    have := Nat.mul_le_mul_left p.ℓ (show r'+1≤r from hr')
    rw [Nat.mul_succ] at this
    omega_using [this,hc',hr]
  · rw [h24,hs.x24,and_flag _ (Q:=x.setWidth 32=1) (by rcases hx with h|h <;> rw [h] <;> decide)]
    exact flag_congr (by simp)

/-! ## Entries sampled where those of earlier rows were -/

/-- What sampling `n` entries at `g` writes. -/
theorem samp_ws {p : Params} (hF : VFacts p) {b e r g n : Nat} (hr : r≤p.k) (hbr : b≤r) (hg : e=p.ℓ*b+g)
    (hn : g+n≤3*p.ℓ) (hn3 : n≤3) : SCChkE p b e r [(aP g,1024*n)] := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl; have hs := scr_eq p
  refine SCChkE.x26 hF hr hbr hg ?_ ?_ ?_ ?_ (by omega_using [hn]) <;> simp only [oP,SV]
  · omega_arith
  · omega_arith
  · omega_arith
  · rw [hs];omega_arith

section
variable {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p) {b e r g : Nat} (hr : r≤p.k)
  (hg : e=p.ℓ*b+g) (hre : p.ℓ*r≤e)
include hP hF hr hg hre

theorem triple_vpiece (hn : g+3≤3*p.ℓ) (hke : e+3≤p.k*p.ℓ) :
    VPiece p S (SampI p S ⟨b,e,none⟩ r (LastRho p 3)) (SampI p S ⟨b,e+3,none⟩ r (LastRho p 3)) (triple P p g e) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl; have hsc := scr_eq p
  have hg21 : g≤18 := by omega_using [hn,hl]
  have hc : rej3Chk (vR p) (vW p) (sc oSA4) (aP g) (sc (oRV p))=true := by unfold rej3Chk;vlay
  have he : e<56 := by omega_using [hke,hkl]
  have sd : ∀{σ s : State},SeedsAt p e 3 σ s→∀k<3,seed4 s.mem (pa s (sc oSA4)) k=seedOf p σ (e+k) := fun {σ s} h k hk=>by
    unfold seed4
    rw [show pa s (sc oSA4)+BitVec.ofNat 64 (34*k)=pa s (sc (oSA4+34*k)) from sc_add _ _ _]
    exact h k hk
  unfold triple
  refine (idx_vpiece hF hr (Nat.le_refl 3) he).seq ⟨fun σ s hp ⟨h,A,c,q,hs,h0,hrho,hd⟩=>?_,vrel_of (Q:=fun x y=>VTwo p S x y ∧
      bytesAt x.mem (pa x (sc oSA4)) 102=bytesAt y.mem (pa y (sc oSA4)) 102) ?_
      (fun σ₁ σ₂ x y p₁ p₂ pub h₁ h₂=>⟨samp_two hF p₁ p₂ pub h₁ h₂,?_⟩)⟩
  · have L := hs.vc.lay hF hp
    refine WP.of_syms (WP.seq (WP.mono (rej3At_ok hP.s64 hP.rej3 L hc) fun s2 ⟨hP2,h24,hred,hout⟩=>?_))
    have L2 := L.post hP2
    have hr01 : (s2.gpr .x0).setWidth 32=0 ∨ (s2.gpr .x0).setWidth 32=1 := by
      rcases hout with ⟨h1,_⟩|⟨h0,_⟩
      exacts [.inr h1,.inl h0]
    refine WP.seq (WP.mono (and24_ok s2) fun s20 ⟨h20,e24⟩=>?_)
    have hP20 : PPostB S s2 s20 [] := postB_of_keep h20.keep (by decide) (by rw [h20.mem];exact Frame.refl _ _)
    have L20 := L2.post hP20
    have hr20 : (s20.gpr .x0).setWidth 32=0 ∨ (s20.gpr .x0).setWidth 32=1 := by rw [h20.get .x0];exact hr01
    refine WP.mono (mask3_ok L20 (a:=aP g) (by vlay) (by vlay) hr20) fun s3 ⟨hP3,k3,hco⟩ hy=>?_
    have hP13 := PPostB.app hP2 (PPostB.app hP20 hP3 (sc_bases _ (by simp))) (sc_bases _ (by simp))
    have e2 : pa s2 (aP g)=pa s (aP g) := sc_pa hP2 _
    have e20 : pa s20 (aP g)=pa s2 (aP g) := sc_pa hP20 _
    rw [h20.get .x0,e20,e2,h20.mem] at hco
    have hco3 : ∀k<3,∀i<256,coeffAt s3.mem (poly4 (pa s (aP g)) k) i=
        if (s2.gpr .x0).setWidth 32=1 then coeffAt s2.mem (poly4 (pa s (aP g)) k) i else 0 :=
      fun k hk i hi=>by rw [coeffAt_poly4,coeffAt_poly4];exact hco _ (by omega_using [hk,hi])
    have hW : SCChkE p b e r ([(aP g,3072),(sc (oRV p),8192)]++([]++[(aP g,3072)])) := by
      have h1 := samp_ws hF hr hs.base hg hn (Nat.le_refl 3)
      refine (SCChkE.append (ws₁:=[_]) h1 ?_).append h1
      refine SCChkE.x26 hF hr hs.base hg ?_ ?_ ?_ ?_ (by omega_using [hn]) <;> simp only [oP,SV,oRV]
      · omega_arith
      · omega_arith
      · omega_arith
      · rw [hsc];omega_arith
    obtain ⟨A',q',h'⟩ := SC.advance hF hp h0 (n:=3) hke (by rw [hg,Nat.mul_add];omega_using [hn]) hg hre hs (sd hd) hP13 hW hy hr01
      (by rw [k3.get .x24,e24,h24]) hco3 hred hout
    refine ⟨h,A',c,q',h',h0,?_,fun k hk=>?_⟩
    · rw [L.keepBytes hP13 (by vlay)];exact hrho.1
    · rw [L.keepBytes hP13 (by vlay)];exact hrho.2 k hk
  · have ok := fun x (L : Lay S (vR p) (vW p) x)=>WP.mono (rej3At_ok hP.s64 hP.rej3 L hc)
      fun _ h=>(⟨_,h.1⟩ : ∃W,PostB S x _ W)
    exact RelCT.seq (postDepQ (F:=fun x x'=>∃W,PostB S x x' W)
      (rej3At_tr hP.rej3 hP.rej3Ret (vOk p) hc (fun _ _ h=>⟨h.1.lx,h.1.ly,h.2,h.1.same⟩))
      (fun x y h=>⟨ok x h.1.lx,ok y h.1.ly⟩) fun _ _ _ _ h ⟨_,hx⟩ ⟨_,hy⟩ hr=>⟨⟨by rw [hx.sp,hy.sp];exact h.1.x26.1,fun r hr=>by
        simp only [List.mem_singleton] at hr;subst hr
        rw [hx.bs .x26 (by decide),hy.bs .x26 (by decide)];exact h.1.x26.2 _ (List.mem_singleton_self _)⟩,hr⟩)
      (mask3_tr (by omega_using [hg21]))
  · have three : ∀{σ s : State},SeedsAt p e 3 σ s→bytesAt s.mem (pa s (sc oSA4)) 102=
        seedOf p σ (e+0)++seedOf p σ (e+1)++seedOf p σ (e+2) := fun {σ s} h=>by
      have b : ∀k<3,bytesAt s.mem (pa s (sc oSA4)+BitVec.ofNat 64 (34*k)) 34=seedOf p σ (e+k) := fun k hk=>sd h k hk
      have b0 := b 0 (by decide)
      rw [show 34*0=0 from rfl,VG.Proof.MlKem.AArch64.ptr_zero] at b0
      rw [bytes102,b0,b 1 (by decide),b 2 (by decide)]
    obtain ⟨_,_,_,_,_,_,_,d₁⟩ := h₁
    obtain ⟨_,_,_,_,_,_,_,d₂⟩ := h₂
    rw [three d₁,three d₂]
    simp only [seedOf,(vPub_eq pub).2.1]

theorem single_vpiece (hn : g+1≤3*p.ℓ) (hke : e+1≤p.k*p.ℓ) :
    VPiece p S (SampI p S ⟨b,e,none⟩ r (LastRho p 3)) (SampI p S ⟨b,e+1,none⟩ r fun _ _=>True) (single P p g e) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl; have hsc := scr_eq p
  have hg21 : g≤20 := by omega_using [hn,hl]
  have hq : e/p.ℓ<p.k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm];exact hke)
  have hm : e%p.ℓ<p.ℓ := Nat.mod_lt _ (by omega_using [hl])
  have hc : rejNttChk (vR p) (vW p) (sc oSA) (aP g) (sc oSS)=true := by unfold rejNttChk;vlay
  unfold single sampled
  refine (VPiece.seq (J:=SampI p S ⟨b,e,none⟩ r fun σ s=>bytesAt s.mem (pa s (sc oSA)) 34=seedOf p σ e)
    ⟨fun σ s hp ⟨h,A,c,q,hs,h0,hrho,_⟩=>?_,vrel_of (Q:=VTwo p S) (taintRel [.x26] (fun _ _ h=>h.x26)
      (setIJ_taint _ (by omega_using [hl,hm]) _ (by omega_using [hk,hq]))) fun _ _ _ _=>samp_two hF⟩
    ⟨fun σ s hp ⟨h,A,c,q,hs,h0,hd⟩=>?_,vrel_of (Q:=fun x y=>VTwo p S x y ∧
      bytesAt x.mem (pa x (sc oSA)) 34=bytesAt y.mem (pa y (sc oSA)) 34) ?_
      (fun σ₁ σ₂ x y p₁ p₂ pub h₁ h₂=>⟨samp_two hF p₁ p₂ pub h₁ h₂,?_⟩)⟩)
  · have L := hs.vc.lay hF hp
    refine WP.mono_syms (vsetTwo_ok L (o:=oSA+32) (a:=e%p.ℓ) (b:=e/p.ℓ) (by decide) (by vlayd) (by vlayd))
      fun t ⟨hP,hk,hv⟩ hy=>?_
    have hc : SCChkE p b e r [(sc (oSA+32),1),(sc (oSA+32+1),1)] := SCChk.toE (by
        simp only [oSA];scchks hF hr) hs.room (by vlayd)
    refine ⟨h,A,c,q,hs.keepE hF hp hP hc hy (hk.get .x24) (.inl rfl),h0,?_⟩
    show bytesAt t.mem (pa t (sc oSA)) 34=seedOf p σ e
    rw [bytes34,L.keepBytes hP (by vlayd),hrho,sc_add,sc_pa hP,hv,seedOf,aSeed,integerToBytes_one,integerToBytes_one,
      List.append_assoc]
    rfl
  · have L := hs.vc.lay hF hp
    refine WP.of_syms (WP.seq (WP.mono (rejNttCall_ok (name:="vg_mldsa_rej_ntt_poly"++P.suffix) hP.s64 hP.rejNtt L hc)
      fun s2 ⟨hP2,h24,hred,hout⟩=>?_))
    have L2 := L.post hP2
    refine WP.mono (tail_ok L2 (a:=aP g) (by vlay) (by vlay) (Proof.MlDsa.KeyGen.outcome_01 hout)) fun s3 ⟨hP3,e24,hco⟩ hy=>?_
    have hP13 := PPostB.app hP2 hP3 (sc_bases _ (by simp))
    have e0 : ∀k<1,poly4 (pa s (aP g)) k=pa s (aP g) := fun k hk=>by
      rw [Nat.lt_one_iff.mp hk,poly4,Nat.mul_zero,VG.Proof.MlKem.AArch64.ptr_zero]
    rw [sc_pa hP2] at hco
    rw [h24] at e24
    have hW : SCChkE p b e r ([(aP g,1024),(sc oSS,2048)]++[(aP g,1024)]) := by
      have h1 := samp_ws hF hr hs.base hg hn (by decide : 1≤3)
      refine (SCChkE.append (ws₁:=[_]) h1 ?_).append h1
      refine SCChkE.x26 hF hr hs.base hg ?_ ?_ ?_ ?_ (by omega_using [hn]) <;> simp only [oP,SV,oSS]
      · omega_arith
      · omega_arith
      · omega_arith
      · rw [hsc];omega_arith
    obtain ⟨A',q',h'⟩ := SC.advance hF hp h0 (n:=1) hke (by rw [hg,Nat.mul_add];omega_using [hn]) hg hre hs
      (seed:=fun _=>bytesAt s.mem (pa s (sc oSA)) 34) (fun k hk=>by rw [Nat.lt_one_iff.mp hk];exact hd) hP13 hW hy
      (Proof.MlDsa.KeyGen.outcome_01 hout) e24 (fun k hk=>by rw [e0 k hk];exact hco)
      (fun h1 k hk=>by rw [e0 k hk];exact hred h1)
      (hout.imp (fun ⟨h1,b,hb⟩=>⟨h1,fun k hk=>⟨b,by rw [e0 k hk];exact hb⟩⟩) fun ⟨h1,hn⟩=>⟨h1,0,by decide,hn⟩)
    exact ⟨h,A',c,q',h',h0,trivial⟩
  · have ok := fun x (L : Lay S (vR p) (vW p) x)=>WP.mono (rejNttCall_ok (name:="vg_mldsa_rej_ntt_poly"++P.suffix)
      hP.s64 hP.rejNtt L hc) fun _ h=>(⟨_,h.1⟩ : ∃W,PostB S x _ W)
    exact RelCT.seq (postDepQ (F:=fun x x'=>∃W,PostB S x x' W)
      (rejNttCall_tr hP.rejNtt (vOk p) hc fun x y h=>⟨h.1.lx,h.1.ly,h.2,h.1.same⟩)
      (fun x y h=>⟨ok x h.1.lx,ok y h.1.ly⟩) fun _ _ _ _ h ⟨_,hx⟩ ⟨_,hy⟩ _=>⟨by rw [hx.sp,hy.sp];exact h.1.x26.1,fun r hr=>by
        simp only [List.mem_singleton] at hr;subst hr
        rw [hx.bs .x26 (by decide),hy.bs .x26 (by decide)];exact h.1.x26.2 _ (List.mem_singleton_self _)⟩)
      (taintRel [.x26] (fun _ _ h=>h) (vtail_taint g (by omega_using [hg21])))
  · obtain ⟨_,_,_,_,_,_,d₁⟩ := h₁
    obtain ⟨_,_,_,_,_,_,d₂⟩ := h₂
    rw [d₁,d₂,seedOf,seedOf,(vPub_eq pub).2.1]

end

/-- The `3 n` entries from row `b` on. -/
theorem triples_vpiece {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p) {b n : Nat} (hr : b≤p.k)
    (hn : n≤p.ℓ) (hke : p.ℓ*b+3*n≤p.k*p.ℓ) :
    VPiece p S (SampI p S ⟨b,p.ℓ*b,none⟩ b fun _ _=>True) (SampI p S ⟨b,p.ℓ*b+3*n,none⟩ b (LastRho p 3))
      (triples P p (p.ℓ*b) n) := by
  unfold triples
  refine (rho_vpiece hF hr).seq ((copy_vpiece hF hr (.inr rfl)).seq ?_)
  have := VPiece.seqR (p:=p) (S:=S) (f:=fun g=>triple P p (3*g) (p.ℓ*b+3*g))
    (I:=fun g=>SampI p S ⟨b,p.ℓ*b+3*g,none⟩ b (LastRho p 3)) n 0
    fun g _ hg=>triple_vpiece hP hF hr rfl (Nat.le_add_right _ _) (by omega_using [hg,hn]) (by omega_using [hg,hke])
  simpa only [Nat.zero_add,Nat.mul_zero,Nat.add_zero] using this

section
variable {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p) (hb : Beside p)
include hP hF hb

/-- The last two entries, beside five blocks of the hash. -/
theorem lastSample_vpiece : VPiece p S
    (LastI p S ⟨lastB p,early p,none⟩ fun σ s=>SeedsAt p (early p) 2 σ s ∧ HashAt p (oSt p) 1 σ s)
    (LastI p S ⟨lastB p,p.k*p.ℓ,none⟩ (HashAt p (oSt p) 6))
    (.seq (rej2AbsorbAt P (sc (oRV p)) (sc oSA4) (lastP p) (sc ((bP p).2+72)) 5)
      (.seq (.block and24) (maskPub (lastP p) 512))) := by
  have hc : rej2Chk (vR p) (vW p) (sc oSA4) (lastP p) (sc (oRV p)) (sc ((bP p).2+72)) 5=true := by
    obtain rfl := beside_eq hF hb;decide +kernel
  have sd : ∀{σ s : State},SeedsAt p (early p) 2 σ s→∀k<2,seed4 s.mem (pa s (sc oSA4)) k=seedOf p σ (early p+k) := fun {σ s} h k hk=>by
    unfold seed4
    rw [show pa s (sc oSA4)+BitVec.ofNat 64 (34*k)=pa s (sc (oSA4+34*k)) from sc_add _ _ _]
    exact h k hk
  refine ⟨fun σ s hp ⟨h,A,c,q,hs,h0,hd,H⟩=>?_,vrel_of (Q:=fun x y=>VTwo p S x y ∧
      bytesAt x.mem (pa x (sc oSA4)) 68=bytesAt y.mem (pa y (sc oSA4)) 68) ?_
      (fun σ₁ σ₂ x y p₁ p₂ pub h₁ h₂=>⟨samp_two hF p₁ p₂ pub h₁ h₂,?_⟩)⟩
  · have L := hs.vc.lay hF hp
    refine WP.of_syms (WP.seq (WP.mono (rej2AbsorbAt_ok hP.s64 hP.rej2 L hc (by decide) (by decide))
      fun u ⟨hP2,h24,⟨hred,hout⟩,hst⟩=>?_))
    have L2 := L.post hP2
    have hr : (u.gpr .x0).setWidth 32=0 ∨ (u.gpr .x0).setWidth 32=1 := by
      rcases hout with ⟨h1,_⟩|⟨h0,_⟩
      exacts [.inr h1,.inl h0]
    refine WP.mono (mask_tail_ok L2 (a:=lastP p) (n:=2) (by decide) (by decide)
      (by obtain rfl := beside_eq hF hb;decide +kernel) (by obtain rfl := beside_eq hF hb;decide +kernel) hr)
      fun t ⟨hP3,e24,hco⟩ hy=>?_
    rw [show pa u (lastP p)=pa s (lastP p) from sc_pa hP2 _] at hco
    rw [h24] at e24
    have hP13 := PPostB.app hP2 hP3 (sc_bases _ (by simp [lastP]))
    have hW : SCChkE p (lastB p) (early p) (p.k-1) ([(lastP p,2048),(sc (oRV p),8192)]++[(lastP p,64*(16*2))]) := by
      chke hF hb
    obtain ⟨A',q',h'⟩ := SC.advance hF hp h0 (n:=2) (by obtain rfl := beside_eq hF hb;decide)
      (by obtain rfl := beside_eq hF hb;decide) (g:=2*p.ℓ-2) (by obtain rfl := beside_eq hF hb;decide)
      (by obtain rfl := beside_eq hF hb;decide) hs (sd hd) hP13 hW hy hr e24 hco hred hout
    rw [show early p+2=p.k*p.ℓ by obtain rfl := beside_eq hF hb;decide] at h'
    refine ⟨h,A',c,q',h',h0,hashed_more (d:=1) (m:=5) (Nat.le_refl _) (by obtain rfl := beside_eq hF hb;decide)
      (L.keepBytes hP13 hW.pre) ?_⟩
    have hz : keepB (vR p) (vW p) [(lastP p,64*(16*2))] (sc (oSt p)) 200=true := by
      obtain rfl := beside_eq hF hb;decide +kernel
    have e1 : stateAt t.mem (pa t (sc (oSt p)))=stateAt u.mem (pa u (sc (oSt p))) := by
      rw [hP3.pa (L2.keepBs hz)]
      exact Proof.Sha3.AArch64.Instances.stateAt_frame hP3.frame (L2.fdisj hz)
    rw [show pa s (sc (oRV p))+4016=pa s (sc (oSt p)) from sc_add _ _ _] at hst
    rw [e1,sc_pa hP2,hst _ H.len H.2.2,show pa s (bP p)+BitVec.ofNat 64 (136*1-64)=pa s (sc ((bP p).2+72)) from sc_add _ _ _]
  · have ok := fun x (L : Lay S (vR p) (vW p) x)=>WP.mono (rej2AbsorbAt_ok hP.s64 hP.rej2 L hc (by decide) (by decide))
      fun _ h=>(⟨_,h.1⟩ : ∃W,PostB S x _ W)
    exact RelCT.seq (postDepQ (F:=fun x x'=>∃W,PostB S x x' W)
      (rej2AbsorbAt_tr hP.rej2 hP.rej2Ret (vOk p) hc (by decide) (by decide) (fun _ _ h=>⟨h.1.lx,h.1.ly,h.2,h.1.same⟩))
      (fun x y h=>⟨ok x h.1.lx,ok y h.1.ly⟩) fun _ _ _ _ h ⟨_,hx⟩ ⟨_,hy⟩ hr=>⟨⟨by rw [hx.sp,hy.sp];exact h.1.x26.1,fun r hr=>by
        simp only [List.mem_singleton] at hr;subst hr
        rw [hx.bs .x26 (by decide),hy.bs .x26 (by decide)];exact h.1.x26.2 _ (List.mem_singleton_self _)⟩,hr⟩)
      (maskPub_tr (by decide) (by obtain rfl := beside_eq hF hb;decide))
  · obtain ⟨_,_,_,_,_,_,d₁,_⟩ := h₁
    obtain ⟨_,_,_,_,_,_,d₂,_⟩ := h₂
    rw [show 68=34*1+34 from rfl,Proof.MlKem.bytesAt_add,Proof.MlKem.bytesAt_add,sc_add,sc_add,d₁ 1 (by decide),
      d₂ 1 (by decide)]
    have a₁ := d₁ 0 (by decide)
    have a₂ := d₂ 0 (by decide)
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at a₁ a₂ ⊢
    rw [a₁,a₂]
    simp only [seedOf,(vPub_eq pub).2.1]

theorem lastTwo_vpiece : VPiece p S (fun σ s=>SCx p S ⟨lastB p,early p,some 1⟩ p.ℓ true (p.k-1) σ s ∧ σ.gpr .x22=0)
    (SCx p S ⟨lastB p,p.k*p.ℓ,some 6⟩ p.ℓ true (p.k-1)) (lastTwo P p) :=
  .seq (.mono ((rho_vpiece hF (Nat.sub_le _ _)).seq ((copy_vpiece hF (Nat.sub_le _ _) (.inl rfl)).seq
      ((idx_vpiece hF (Nat.sub_le _ _) (by decide) (by obtain rfl := beside_eq hF hb;decide)).seq
      (.mono (lastMove_vpiece hF hb) (fun _ _ _ ⟨h,A,c,q,hs,h0,_,hd⟩=>⟨h,A,c,q,hs,h0,hd⟩) fun _ _ _ h=>h))))
      (fun _ _ _ ⟨⟨h,A,c,q,hs⟩,h0⟩=>⟨h,A,c,q,hs,h0,trivial⟩) fun _ _ _ h=>h)
    ((lastSample_vpiece hP hF hb).seq (lastBack_vpiece hF hb))

end

/-! ## The rest of the hash -/

/-- Final digest while preserving the optimized representation invariant. -/
abbrev SCH (p : Params) (S : Nat) (σ s : State) : Prop :=
  ∃h A' c0 q,SC p S ⟨lastB p,p.k*p.ℓ,none⟩ σ h A' c0 q p.ℓ true p.k s ∧
    bytesAt s.mem (pa s (sc oCT)) p.ctildeLen=Spec.MlDsa.H (vMu σ ++ w1Enc p σ h A' c0) p.ctildeLen

theorem rows_bytes {S : Nat} {p : Params} {u : VCur} {σ : State} {h : List (Vector Bool Spec.MlDsa.n)} {A' : Nat→Nat→Poly}
    {c0 : Poly} {q : Bool} {s : State} (hs : SC p S u σ h A' c0 q p.ℓ true p.k s) :
    pbytes s ⟨.x26,oP (3*p.ℓ+0),p.k*w1Len p⟩=w1Enc p σ h A' c0 := by
  show bytesAt s.mem (s.gpr .x26+BitVec.ofNat 64 (oP (3*p.ℓ+0))) (p.k*w1Len p)=_
  rw [show p.k*w1Len p=w1Len p*p.k from Nat.mul_comm _ _,Proof.MlDsa.KeyGen.bytesAt_pieces]
  exact flatMap_congr' fun r hr=>hs.rows r (List.mem_range.mp hr)

theorem hashRest_vpiece {S : Nat} (hstk : 64≤S) (hS : S<2^64) {p : Params} (hF : VFacts p) (hb : Beside p) :
    VPiece p S (SCx p S ⟨lastB p,p.k*p.ℓ,some 6⟩ p.ℓ true p.k) (SCH p S) (hashRest keccak.callee p) := by
  refine ⟨fun σ s hp ⟨h,A,c,q,hs⟩=>?_,vrel_of (Q:=VTwo p S) ?_
    fun _ _ _ _ p₁ p₂ pub ⟨_,_,_,_,h₁⟩ ⟨_,_,_,_,h₂⟩=>vc_two hF p₁ p₂ pub h₁.vc h₂.vc⟩
  · have L := hs.vc.lay hF hp
    have H := hs.hash 6 rfl
    unfold hashRest
    refine WP.mono_syms (shakeFrom_ok hstk hS L (st:=0) (wk:=200) (by decide) (by decide) (by simp)
      (by obtain rfl := beside_eq hF hb;decide) H.2.2 H.len) fun t ⟨hP,h24,hv⟩ hy=>?_
    have hc : SCChkE p (lastB p) (p.k*p.ℓ) p.k [(sc 0,200),(sc 200,640),pieceP ⟨.x26,oCT,p.ctildeLen⟩] := by chke hF hb
    refine ⟨h,A,c,q,hs.drop.keepE hF hp hP hc hy h24 (.inl rfl),?_⟩
    have hb' := rows_bytes hs
    have hw : 752≤p.k*w1Len p := by obtain rfl := beside_eq hF hb;decide
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hw
    rw [hm] at hb'
    rw [hP.pa (show Reg.x26∈keptRegs by decide),hv,← hb',List.append_assoc]
    refine congrArg (Spec.MlDsa.H · p.ctildeLen) (congrArg (vMu σ ++ ·) ?_)
    simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,pbytes]
    rw [hm,Nat.add_sub_cancel_left,Proof.MlKem.bytesAt_add]
    refine congrArg (bytesAt s.mem (s.gpr .x26+BitVec.ofNat 64 (oP (3*p.ℓ+0))) 752 ++ ·) ?_
    rw [show s.gpr .x26+BitVec.ofNat 64 ((bP p).2+752)=
      s.gpr .x26+BitVec.ofNat 64 (oP (3*p.ℓ+0))+BitVec.ofNat 64 752 from (sc_add s _ _).symm]
  · obtain rfl := beside_eq hF hb
    obtain ⟨hint,hh⟩ := keccak.mldsaVerifyRestTaint
    exact VectorTaint.relRegs bases (fun x y h=>h.bases) hh

end VG.Proof.MlDsa.AArch64.Verify.Optimized

end

/-! ## MlDsa.AArch64.Verify.OptimizedTimingBase -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
variable {u : VCur}
open VG.Impl.Frame.AArch64 (Frames)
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

end VG.Proof.MlDsa.AArch64.Verify.Optimized

end

/-! ### `MlDsa.AArch64.Verify.OptimizedSelected`, which only this module used -/

section

/-! ### `MlDsa.AArch64.Verify.OptimizedNtt`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
variable {u : VCur}
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.Verify.Optimized
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.KeyGen (ifp ifn)

theorem nttZ_ok {p : Params} (hF : VFacts p) {S : Nat} {σ s : State} (hp : vPre p S σ)
    {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {i : Nat} (hi : i<p.ℓ)
    (hs : SC p S u σ h A' c0 q i false 0 s) :
    WP isa (forward (zP p i)) s (SC p S u σ h A' c0 q (i+1) false 0) := by
  obtain L := hs.vc.lay hF hp
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
  obtain hz := hs.z i hi
  simp only [Stored,decide_eq_false_iff_not.mpr (Nat.lt_irrefl i),Bool.false_eq_true,↓reduceIte,
    ifn (Nat.lt_irrefl i)] at hz
  obtain hr : inB (vR p++vW p) (zP p i) 1024=true := by vlayd
  obtain hw : inB (vW p) (zP p i) 1024=true := by vlayd
  refine WP.mono_syms (Sign.lazyNttAt_layout L hr hw
    ⟨hs.roots.nttTableAt (L.inW hw),hs.roots.forward.readable⟩ hz.1)
    fun t ⟨hP,x',hv⟩ hy=>?_
  refine ⟨hs.vc.step hF hp hP (by unfold vcChk;vlay),
    hs.roots.step_layout L hP hy (fun w hm=>by obtain rfl:=List.mem_singleton.mp hm;exact hw),
    hs.hh,L.keepHint hP (by vlayd) hs.hint,hs.nok,hs.gd,hs.base,hs.room,
    fun h0 r' hr' hl' c hc' he=>L.keepPoly hP (by have := ar3 (pos3 hs.room he) hc';vlay) (hs.a h0 r' hr' hl' c hc' he),hs.key,
    fun i' hi'=>?_,fun h=>L.keepPoly hP (by vlayd) (hs.c h),fun h=>absurd h Bool.false_ne_true,
    fun _ h=>absurd h (Nat.not_lt_zero _),x'.trans hs.x24,fun d hd=>?_⟩
  rotate_left
  · obtain ⟨h1,h2,_⟩ := hs.hash d hd
    rw [Nat.mul_zero] at h1
    exact absurd h1 (by omega_using [h2])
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
  (hs : SC p S u σ h A' c0 q p.ℓ false 0 s)
include hF hp hs

/-- A write to `NTT(-c)` before it is needed. -/
theorem SC.keepN {t : State} (hP : PPostB S s t [(nP p,1024)]) (hy : t.syms=s.syms)
    (h24 : t.gpr .x24=s.gpr .x24) : SC p S u σ h A' c0 q p.ℓ false 0 t :=
  hs.keep₀ hF hp (i:=0) (Nat.le_zero.mp hs.base).symm hP (SCChk₀.n hF) (fun h=>absurd h Bool.false_ne_true) hy
    (fun w hm=>by
      have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
      obtain rfl:=List.mem_singleton.mp hm;vlayd) h24
    (.inr (by have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr;vlayd))

theorem zeroN_ok : WP isa (zeroN p) s fun t=>
    SC p S u σ h A' c0 q p.ℓ false 0 t ∧ PolyIs t.mem (pa t (nP p)) zero := by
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
      SC p S u σ h A' c0 q p.ℓ false 0 t ∧ PolyIs t.mem (pa t (nP p)) (sub zero c0) := by
  have L := hs.vc.lay hF hp
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
  have hc : accChk (vR p) (vW p) (nP p) (cP p)=true := by unfold accChk;vlay
  have C : CalleeOk S (Impl.MlDsa.AArch64.Optimized.AddSub.code true) (subContract abi S) :=
    CalleeOk.of_verified L.s64 AddSub.sub_verified (Nat.zero_le _) (Nat.zero_le _) (by lit_decide)
  refine WP.mono_syms (accAt_ok (op:=sub) L.s64 C L hc hz.1 (hs.c rfl).1) fun t ⟨hP,h24,hv⟩ hy=>
    ⟨hs.keepN hF hp hP hy h24,?_⟩
  rw [hP.pa (show Reg.x26∈keptRegs by decide),←(hs.c rfl).2,←hz.2]
  exact hv

theorem nttN_ok (hz : PolyIs s.mem (pa s (nP p)) (sub zero c0)) :
    WP isa (forward (nP p)) s (SC p S u σ h A' c0 q p.ℓ true 0) := by
  have L := hs.vc.lay hF hp
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
  have hr : inB (vR p++vW p) (nP p) 1024=true := by vlayd
  have hw : inB (vW p) (nP p) 1024=true := by vlayd
  refine WP.mono_syms (Sign.lazyNttAt_layout L hr hw
    ⟨hs.roots.nttTableAt (L.inW hw),hs.roots.forward.readable⟩ hz.1)
    fun t ⟨hP,h24,hv⟩ hy=>?_
  have H := hs.keepN hF hp hP hy h24
  refine ⟨H.vc,H.roots,H.hh,H.hint,H.nok,H.gd,H.base,H.room,H.a,H.key,H.z,(fun h=>nomatch h),fun _=>?_,H.rows,H.x24,H.hash⟩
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
variable {u : VCur}
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.Verify (wRow)
open VG.Proof.MlDsa.Arith.Montgomery
theorem inverse_ready {p : Params} (hF : VFacts p) {S : Nat} {σ s : State} (hp : vPre p S σ)
    {h : List (Vector Bool n)} {A' : Nat→Nat→Poly} {c0 : Poly} {q : Bool} {r : Nat} (_hr : r<p.k)
    (hs : SC p S u σ h A' c0 q p.ℓ true r s)
    (hw : SmallPolyIs s.mem (pa s (wP p)) (scale montgomeryRInv (Diff p σ A' c0 r))) :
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
    (hs : SC p S u σ h A' c0 q p.ℓ true r s)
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
variable {u : VCur}
open VG.Impl.Frame.AArch64 (Frames)
variable {keccak : VG.Proof.Sha3.AArch64.Permutation}
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.Call (Ptr sc Arg glue callAt setB and24 seqR movV lea)
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt Bounds minBounds rejNTTPoly sampleInBall simpleBitPack verifyMu normRq normR)
open VG.Proof.MlDsa (polyAt Reduced PolyIs HintIs)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.KeyGen (ifp ifn)
open VG.Proof.MlDsa.Verify (w1Row aSeed)

theorem hash_vpiece {S : Nat} (hstk : 64 ≤ S) (hSl : S < 2 ^ 64) {p : Params} (hF : VFacts p) :
    VPiece p S (SCx p S ⟨lastB p,p.k*p.ℓ,none⟩ p.ℓ true p.k) (SCH p S) ((shake256With keccak.callee) (hIns p) [⟨.x26, oCT, p.ctildeLen⟩]) := by
  refine ⟨fun σ s hp ⟨h, A', c0, q, hs⟩ => ?_, vrel_of (Q := VTwo p S) (hash_taint hF.mem fun x y h => h.bases)
    fun _ _ _ _ p₁ p₂ pub ⟨_, _, _, _, h₁⟩ ⟨_, _, _, _, h₂⟩ => vc_two hF p₁ p₂ pub h₁.vc h₂.vc⟩
  obtain L := hs.vc.lay hF hp
  refine WP.mono_syms (shake_ok hstk hSl L (by simp) (hash_chk hF)) fun s' ⟨hP', x', ho⟩ hy => ⟨h, A', c0, q, ?_, ?_⟩
  · exact hs.keep hF hp hs.pos hP' (by scchks hF (Nat.le_refl _)) hy (by
      intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl
      all_goals have := hF.ct.2;have := hF.scr;have := hF.k;have := hF.l;have := hF.kl
      all_goals vlay) x' (.inl rfl)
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
              let ⟨b, hb⟩ := hA r hr c hc fun _ => ar_lt hr hc; ⟨b.rejNTT, hb⟩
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

end VG.Proof.MlDsa.AArch64.Verify.Optimized

end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Verify/OptimizedNttTiming.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
variable {u : VCur}
open VG.Impl.Frame.AArch64 (Frames)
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
    RelCT isa (RootPair p S (SCx p S u i false 0)) (forward (zP p i))
      (RootPair p S (SCx p S u (i+1) false 0)) := by
  refine rootPair_progress (fun σ s hp ⟨h,A,c,q,hs⟩=>
    WP.mono (nttZ_ok hF hp hi hs) fun _ ht=>⟨h,A,c,q,ht⟩) ?_
  unfold forward
  apply lazyNttAt_tr (S := S) (ptr_ok (show Reg.x26∈keptRegs from by decide))
  intro x y hh
  obtain ⟨⟨σ,τ,hσ,hτ,pub,⟨h,A,c,q,hx⟩,⟨h',A',c',q',hy⟩⟩,et⟩ := hh
  obtain H := vc_two hF hσ hτ pub hx.vc hy.vc
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
  obtain hr : inB (vR p++vW p) (zP p i) 1024=true := by vlayd
  obtain hw : inB (vW p) (zP p i) 1024=true := by vlayd
  have red {σ s : State} {h A c q} (hs : SC p S u σ h A c q i false 0 s) :
      Reduced s.mem (pa s (zP p i)) := by
    have hz:=hs.z i hi
    simp only [Stored,decide_eq_false_iff_not.mpr (Nat.lt_irrefl i),Bool.false_eq_true,↓reduceIte] at hz
    exact hz.1
  exact ⟨forward_ready hF hσ hx.vc hx.roots hr hw (red hx),
    forward_ready hF hτ hy.vc hy.roots hr hw (red hy),
    H.same.pa (show Reg.x26∈bases from by decide),H.same.2,et.1⟩

/-- `nP` holds `f` of the challenge's polynomial. -/
abbrev NegI (p : Params) (S : Nat) (u : VCur) (f : Poly → Poly) (σ s : State) : Prop :=
  ∃h A c q,SC p S u σ h A c q p.ℓ false 0 s ∧ PolyIs s.mem (pa s (nP p)) (f c)

theorem zeroN_taint : ∀ j < 80, (taint.check (AArch64.Taint.ofRegs [.x26])
    (.seq (.block [.movz .x .x0 0 0]) (mask (VG.Impl.MlDsa.AArch64.Call.sc (oP j))))
    (VG.Taint.hintOf taint (AArch64.Taint.ofRegs [.x26])
      (.seq (.block [.movz .x .x0 0 0]) (mask (VG.Impl.MlDsa.AArch64.Call.sc 0))))).isSome = true := by
  decide +kernel

theorem negC_tr {p : Params} (hF : VFacts p) {S : Nat} (hS : S<2^64) :
    RelCT isa (RootPair p S (SCx p S u p.ℓ false 0)) (negC p)
      (RootPair p S (SCx p S u p.ℓ true 0)) := by
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
  refine RelCT.seq (R:=RootPair p S (NegI p S u fun _=>zero)) ?_
    (RelCT.seq (R:=RootPair p S (NegI p S u fun c=>sub zero c)) ?_ ?_)
  · refine rootPair_progress (fun σ s hp ⟨h,A,c,q,hs⟩=>
      WP.mono (zeroN_ok hF hp hs) fun _ ht=>⟨h,A,c,q,ht⟩) ?_
    refine taintRel [.x26] (fun x y hh=>?_) (zeroN_taint (3*p.ℓ+(1+p.k)) (by omega_using [hk,hl,hkl]))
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
    exact ⟨H.lx,H.ly,⟨zx.1,(hx.c rfl).1⟩,⟨zy.1,(hy.c rfl).1⟩,H.same⟩
  · refine rootPair_progress (fun σ s hp ⟨h,A,c,q,hs,hz⟩=>
      WP.mono (nttN_ok hF hp hs hz) fun _ ht=>⟨h,A,c,q,ht⟩) ?_
    unfold forward
    apply lazyNttAt_tr (S := S) (ptr_ok (show Reg.x26∈keptRegs from by decide))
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
variable {u : VCur}
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.Optimized VG.Proof.MlDsa.Arith.Montgomery

abbrev RowData (p : Params) (σ : State) (A : Nat→Nat→Poly) (c : Poly) (i r stage : Nat) (s : State) : Prop :=
  match stage with
  | 0 => PolyIs s.mem (pa s (tP p i)) (rU p σ r) ∧ σ.gpr .x22=0
  | 1 => LazyPolyIs s.mem (pa s (tP p i)) (Proof.MlDsa.Verify.t1Hat (vPk p σ) r) ∧ σ.gpr .x22=0
  | 2 => SmallPolyIs s.mem (pa s (wP p)) (scale montgomeryRInv (Diff p σ A c r))
  | _ => PolyIs s.mem (pa s (wP p)) (Proof.MlDsa.Verify.wRow p (vPk p σ) (vSig p σ) A (ntt c) r)

abbrev RowI (p : Params) (S : Nat) (u : VCur) (i r stage : Nat) (σ s : State) : Prop :=
  ∃h A c q,SC p S u σ h A c q p.ℓ true r s ∧ RowData p σ A c i r stage s

end VG.Proof.MlDsa.AArch64.Verify.Optimized
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Verify/OptimizedPiece.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
variable {u : VCur}
open VG.Impl.Frame.AArch64 (Frames)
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
variable {u : VCur}
open VG.Impl.Frame.AArch64 (Frames)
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
variable {u : VCur}
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.Call (seqR)
open VG.Proof.MlDsa.AArch64.KeyGen

/-- After the challenge's sampler, with the key's matrix, or none of it sampled yet. -/
theorem vb_sc {p : Params} {S : Nat} {σ s : State} (hs : VB p σ s) (ht : Sign.StaticRoots S s)
    (cache : s.gpr .x22≠0→PreparedKey.PublicCache p S σ s) : SCx p S ⟨0,0,none⟩ 0 false 0 σ s := by
  obtain ⟨h,hh,hH⟩ := hs.vz.hint
  obtain ⟨q,hq,h1,h0⟩ := hs.ok
  have hx := hs.vz.vc.top.cs .x22 (by decide)
  have hz : ∀i<p.ℓ,Stored (decide (i<0)) s.mem (pa s (zP p i))
      (if i<0 then Proof.MlDsa.Verify.zHat p (vSig p σ) i else toRq (zOf p σ i)) := fun i hi=>by
    simpa only [Stored,Nat.not_lt_zero,decide_false,Bool.false_eq_true,↓reduceIte] using hs.vz.z i hi
  exact ⟨h,Sign.aF maxBounds.rejNTT (Proof.MlDsa.Verify.vRho (vPk p σ)),polyAt s.mem (pa s (cP p)),q,
    ⟨hs.vz.vc,ht,hh,hH,hs.nok,⟨fun hq'=>⟨fun r hr c hc he=>⟨maxBounds,
        (cache (by rw [hx];exact fun h=>absurd (he h) (Nat.not_lt_zero _))).fact r hr c hc⟩,h1 hq'⟩,fun hq'=>.inr (h0 hq')⟩,
      Nat.le_refl _,Nat.zero_le _,fun _ _ _ _ _ _ h=>absurd h (Nat.not_lt_zero _),fun _ _ _ _ _=>rfl,hz,
      fun _=>⟨hs.redC,rfl⟩,fun h=>absurd h Bool.false_ne_true,fun _ h=>absurd h (Nat.not_lt_zero _),hq,
      fun _ h=>nomatch h⟩⟩

theorem nttZ_vector_ok {p : Params} (hF : VFacts p) {S : Nat} {σ s : State} (hp : vPre p S σ)
    (hs : SCx p S u 0 false 0 σ s) :
    WP isa (seqR (fun i=>Impl.MlDsa.AArch64.Verify.Optimized.forward (zP p i)) 0 p.ℓ) s
      (SCx p S u p.ℓ false 0 σ) := by
  simpa only [Nat.zero_add] using seqR_ok (I:=fun i=>SCx p S u i false 0 σ) p.ℓ 0
    (fun i _ hi s ⟨h,A,c,q,hs⟩=>WP.mono (nttZ_ok hF hp (by omega) hs)
      fun t ht=>⟨h,A,c,q,ht⟩) s hs

theorem nttZ_vector_tr {p : Params} (hF : VFacts p) {S : Nat} :
    RelCT isa (RootPair p S (SCx p S u 0 false 0))
      (seqR (fun i=>Impl.MlDsa.AArch64.Verify.Optimized.forward (zP p i)) 0 p.ℓ)
      (RootPair p S (SCx p S u p.ℓ false 0)) := by
  simpa only [Nat.zero_add] using seqR_tr (Q:=fun i=>RootPair p S (SCx p S u i false 0)) p.ℓ 0 fun i _ hi=>nttZ_tr hF (by omega)

end VG.Proof.MlDsa.AArch64.Verify.Optimized
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Optimized/InverseSingleCallTiming.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG.Impl.Frame.AArch64 (Frames)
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
variable {u : VCur}
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen VG.Proof.MlDsa.AArch64.Optimized

theorem inverse_tr {p : Params} (hF : VFacts p) {S i r : Nat} (hr : r<p.k) :
    RelCT isa (RootPair p S (RowI p S u i r 2)) (Impl.MlDsa.AArch64.Verify.Optimized.inverse (wP p))
      (RootPair p S (RowI p S u i r 3)) := by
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
variable {u : VCur}
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.Verify (zHat dotAcc foldl_dot)

theorem dotAt_tr {p : Params} (hF : VFacts p) {S r : Nat} {a : VG.Impl.MlDsa.AArch64.Call.Ptr}
    {Q : State→State→Prop}
    (hQ : ∀x y,Q x y→pa x a=pa y a∧∃σ τ,vPre p S σ∧vPre p S τ∧vPub p S σ τ∧
      (∃h A c q,SC p S u σ h A c q p.ℓ true r x∧RowMem p a x∧RowAt p σ A r x.mem (pa x a))∧
      ∃h A c q,SC p S u τ h A c q p.ℓ true r y∧RowMem p a y∧RowAt p τ A r y.mem (pa y a)) :
    RelCT isa Q (Impl.MlDsa.AArch64.Verify.Optimized.dotAt p a) fun _ _=>True := by
  unfold Impl.MlDsa.AArch64.Verify.Optimized.dotAt
  intro x y tx ty x' y' hq
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,_,hm,_⟩,_⟩ := hQ x y hq
  refine MontDot.at_tr (S:=S) (dot_count hF) (ptr_ok (show Reg.x26∈keptRegs from by decide))
    (ptr_ok hm.reg) (ptr_ok (show Reg.x26∈keptRegs from by decide)) (Q := Q) ?_ _ _ _ _ _ _ hq
  intro x y hh
  obtain ⟨ea,σ,τ,hσ,hτ,pub,⟨h,A,c,q,hx,mx,tx⟩,⟨h',A',c',q',hy,my,ty⟩⟩ := hQ x y hh
  have H:=vc_two hF hσ hτ pub hx.vc hy.vc
  exact ⟨dot_ready hF hσ hx mx tx,dot_ready hF hτ hy my ty,
    H.same.pa (show Reg.x26∈bases from by decide),ea,
    H.same.pa (show Reg.x26∈bases from by decide),H.same.2⟩

/-- A sampled row's product. -/
theorem dot_tr {p : Params} (hF : VFacts p) {S i r : Nat} (hr : r<p.k) (hi : i<3) (hri : r=u.b+i) (he : p.ℓ*r+p.ℓ≤u.e) :
    RelCT isa (RootPair p S (RowI p S u i r 1)) (Impl.MlDsa.AArch64.Verify.Optimized.dot p i) fun _ _=>True := by
  refine dotAt_tr (u:=u) (S:=S) (r:=r) hF fun x y hh=>?_
  obtain ⟨⟨σ,τ,hσ,hτ,pub,⟨h,A,c,q,hx,tx⟩,⟨h',A',c',q',hy,ty⟩⟩,_⟩ := hh
  have H:=vc_two hF hσ hτ pub hx.vc hy.vc
  exact ⟨H.same.pa (show Reg.x26∈bases from by decide),σ,τ,hσ,hτ,pub,
    ⟨h,A,c,q,hx,rowMem_sampled hF hi H.lx,hx.rowAt hr hri tx.2 he tx.1⟩,
    ⟨h',A',c',q',hy,rowMem_sampled hF hi H.ly,hy.rowAt hr hri ty.2 he ty.1⟩⟩
end VG.Proof.MlDsa.AArch64.Verify.Optimized
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Verify/OptimizedRowStartTiming.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
variable {u : VCur}
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen VG.Proof.MlDsa.AArch64.Optimized

theorem unpack_tr {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p)
    {i r : Nat} (hr : r<p.k) (hi : i<3) (hri : r=u.b+i) :
    RelCT isa (RootPair p S (fun σ s=>SCx p S u p.ℓ true r σ s∧σ.gpr .x22=0)) (unpackT1At P (.x25,32+320*r) (tP p i))
      (RootPair p S (RowI p S u i r 0)) := by
  refine rootPair_progress (fun σ s hp ⟨⟨h,A,c,q,hs⟩,h0⟩=>
    WP.mono (unpack_ok hP hF hp hr hi hri hs) fun _ ht=>⟨h,A,c,q,ht.1,ht.2,h0⟩) ?_
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr;have hpk:=hF.pk
  obtain hc : rwChk (vR p) (vW p) (.x25,32+320*r) 320 (tP p i) 1024=true := by
    have hrow:=pos_le hi (p:=p);unfold rwChk;vlay
  apply t1At_tr hP.unpackT1 (vOk p) hc
  intro x y hh
  obtain ⟨⟨σ,τ,hσ,hτ,pub,⟨⟨h,A,c,q,hx⟩,_⟩,⟨⟨h',A',c',q',hy⟩,_⟩⟩,_⟩:=hh
  have H:=vc_two hF hσ hτ pub hx.vc hy.vc
  exact ⟨H.lx,H.ly,H.same⟩

theorem nttT_tr {p : Params} (hF : VFacts p) {S i r : Nat} (hr : r<p.k) (hi : i<3) (hri : r=u.b+i) :
    RelCT isa (RootPair p S (RowI p S u i r 0)) (Impl.MlDsa.AArch64.Verify.Optimized.forward (tP p i))
      (RootPair p S (RowI p S u i r 1)) := by
  refine rootPair_progress (fun σ s hp ⟨h,A,c,q,hs,ht⟩=>
    WP.mono (nttT_ok hF hp hr hi hri hs ht.1) fun _ hv=>⟨h,A,c,q,hv.1,hv.2,ht.2⟩) ?_
  unfold Impl.MlDsa.AArch64.Verify.Optimized.forward
  apply lazyNttAt_tr (S:=S) (ptr_ok (show Reg.x26∈keptRegs from by decide))
  intro x y hh
  obtain ⟨⟨σ,τ,hσ,hτ,pub,⟨h,A,c,q,hx,tx⟩,⟨h',A',c',q',hy,ty⟩⟩,et⟩:=hh
  have H:=vc_two hF hσ hτ pub hx.vc hy.vc
  have hk:=hF.k;have hl:=hF.l;have hkl:=hF.kl;have hsc:=hF.scr
  have hrow:=pos_le hi (p:=p)
  obtain rd : inB (vR p++vW p) (tP p i) 1024=true := by vlayd
  obtain wr : inB (vW p) (tP p i) 1024=true := by vlayd
  exact ⟨forward_ready hF hσ hx.vc hx.roots rd wr tx.1.1,
    forward_ready hF hτ hy.vc hy.roots rd wr ty.1.1,
    H.same.pa (show Reg.x26∈bases from by decide),H.same.2,et.1⟩
end VG.Proof.MlDsa.AArch64.Verify.Optimized
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Verify/OptimizedRowTiming.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.Verify.Optimized
variable {u : VCur}
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Proof.MlDsa.AArch64.KeyGen VG.Proof.MlDsa.AArch64.Optimized

theorem hintPack_tr {p : Params} (hF : VFacts p) {S i r : Nat} (hr : r<p.k) :
    RelCT isa (RootPair p S (RowI p S u i r 3)) (Impl.MlDsa.AArch64.Verify.Optimized.hintPack p r)
      (RootPair p S (SCx p S u p.ℓ true (r+1))) := by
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
variable {u : VCur}
open VG.Impl.Frame.AArch64 (Frames)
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
variable {u : Verify.Optimized.VCur}
open VG.Impl.Frame.AArch64 (Frames)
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

theorem optimized_row_top {p : Params} {S i r stage : Nat} {σ s : State}
    (h : Verify.Optimized.RowI p S u i r stage σ s) : VG.Proof.MlDsa.AArch64.KeyGen.Top σ s := by
  obtain ⟨_, _, _, _, h, _⟩ := h
  exact h.vc.top

theorem optimized_sc_top {p : Params} {S j r : Nat} {cn : Bool} {σ s : State}
    (h : Verify.Optimized.SCx p S u j cn r σ s) : VG.Proof.MlDsa.AArch64.KeyGen.Top σ s := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact h.vc.top

theorem keyRow_optimized_tr
    {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p)
    {i r : Nat} (hr : r < p.k) (hi : i < 3) (hri : r = u.b + i) (he : p.ℓ * r + p.ℓ ≤ u.e)
    (hd : 16 * (Impl.MlDsa.AArch64.PreparedKey.Verify.keyRow P p i r).aarch64Depth ≤ S) :
    RelCT isa (CachedVRel p S (Verify.Optimized.SCx p S u p.ℓ true r))
      (Impl.MlDsa.AArch64.PreparedKey.Verify.keyRow P p i r)
      (CachedVRel p S (Verify.Optimized.RowI p S u i r 2)) := by
  refine cached_v_progress (fun _ _ h => optimized_sc_top h) (fun _ _ h => optimized_row_top h) ?_ ?_
  · intro σ s hp hs cache
    obtain ⟨h, A, c0, q, state⟩ := hs
    obtain main := WP.mono (keyRow_optimized hP hF hp hr hi hri state (fun _ => he) cache)
      fun t ht => (show Verify.Optimized.RowI p S u i r 2 σ t from ⟨h, A, c0, q, ht⟩)
    exact WP.optionalCache main cache hd hP.s64
      (fun t ht => ((optimized_row_top ht).cs .x21 (by decide)).trans (state.vc.top.cs .x21 (by decide)).symm)
      (fun t ht => ((optimized_row_top ht).cs .x22 (by decide)).trans (state.vc.top.cs .x22 (by decide)).symm)
  · unfold Impl.MlDsa.AArch64.PreparedKey.Verify.keyRow
    refine RelCT.ite ?_ ?_ ?_
    · intro x y h
      change some (x.gpr .x22 != 0) = some (y.gpr .x22 != 0)
      rw [h.2.1 .x22 (by simp)]
    · refine Verify.Optimized.dotAt_tr (u := u) (S := S) (r := r) hF ?_
      rintro x y ⟨⟨⟨⟨σ, τ, ps, pt, pub, ⟨⟨h, A, c, q, ix⟩, cx⟩, ⟨⟨h', A', c', q', iy⟩, cy⟩⟩, _⟩, hm⟩, hb⟩
      have hx : x.gpr .x22 ≠ 0 := bne_iff_ne.mp (Option.some.inj hb)
      have hy : y.gpr .x22 ≠ 0 := by rwa [← hm.1 .x22 (by simp)]
      have ex : σ.gpr .x22 ≠ 0 := by rwa [← ix.vc.top.cs .x22 (by decide)]
      have ey : τ.gpr .x22 ≠ 0 := by rwa [← iy.vc.top.cs .x22 (by decide)]
      refine ⟨?_, σ, τ, ps, pt, pub,
        ⟨h, A, c, q, ix, rowMem_key hF hr (ix.vc.lay hF ps) (cx hx), rowAt_key hr ix ex (cx hx)⟩,
        ⟨h', A', c', q', iy, rowMem_key hF hr (iy.vc.lay hF pt) (cy hy), rowAt_key hr iy ey (cy hy)⟩⟩
      simp only [pa]
      rw [hm.1 .x21 (by simp)]
    · have old := RelCT.seq (Verify.Optimized.unpack_tr hP hF hr hi hri)
        (RelCT.seq (Verify.Optimized.nttT_tr hF hr hi hri) (Verify.Optimized.dot_tr hF hr hi hri he))
      apply RelCT.mono old ?_ (fun _ _ _ => trivial)
      rintro x y ⟨⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, roots⟩, hm⟩, hb⟩
      have ex : x.gpr .x22 = 0 := bne_eq_false_iff_eq.mp (Option.some.inj hb)
      have ey : y.gpr .x22 = 0 := by rw [← hm.1 .x22 (by simp)]; exact ex
      exact ⟨⟨σ, τ, ps, pt, pub, ⟨hx.1, by rw [← (optimized_sc_top hx.1).cs .x22 (by decide)]; exact ex⟩,
        ⟨hy.1, by rw [← (optimized_sc_top hy.1).cs .x22 (by decide)]; exact ey⟩⟩, roots⟩

theorem row_optimized_tr
    {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hF : VFacts p)
    {i r : Nat} (hr : r < p.k) (hi : i < 3) (hri : r = u.b + i) (he : p.ℓ * r + p.ℓ ≤ u.e)
    (hkey : 16 * (Impl.MlDsa.AArch64.PreparedKey.Verify.keyRow P p i r).aarch64Depth ≤ S)
    (hrow : 16 * (Impl.MlDsa.AArch64.PreparedKey.Verify.row P p i r).aarch64Depth ≤ S) :
    RelCT isa (CachedVRel p S (Verify.Optimized.SCx p S u p.ℓ true r))
      (Impl.MlDsa.AArch64.PreparedKey.Verify.row P p i r)
      (CachedVRel p S (Verify.Optimized.SCx p S u p.ℓ true (r + 1))) := by
  refine cached_v_progress (fun _ _ h => optimized_sc_top h) (fun _ _ h => optimized_sc_top h) ?_ ?_
  · intro σ s hp hs cache
    obtain ⟨h, A, c0, q, state⟩ := hs
    exact WP.mono (row_optimized hP hF hp hr hi hri hrow state (fun _ => he) cache)
      fun t ht => ⟨⟨h, A, c0, q, ht.1⟩, ht.2⟩
  · unfold Impl.MlDsa.AArch64.PreparedKey.Verify.row
    refine RelCT.seq (keyRow_optimized_tr hP hF hr hi hri he hkey) ?_
    refine RelCT.mono (RelCT.seq (Verify.Optimized.inverse_tr (u := u) (S := S) (i := i) hF hr) (Verify.Optimized.hintPack_tr hF hr))
      ?_ (fun _ _ _ => trivial)
    rintro x y ⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, roots⟩, _⟩
    exact ⟨⟨σ, τ, ps, pt, pub, hx.1, hy.1⟩, roots⟩

theorem forward_dle (a : Impl.MlDsa.AArch64.Call.Ptr) :
    Message.DLe 5 (Impl.MlDsa.AArch64.Verify.Optimized.forward a) := by
  obtain hp := Message.DLe.of_fd (VG.Proof.MlDsa.AArch64.Optimized.lazyNtt_callee 16).fd
    (VG.Proof.MlDsa.AArch64.Optimized.lazyNtt_callee 16).nd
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

theorem dotAt_dle (p : Params) (a : Impl.MlDsa.AArch64.Call.Ptr) :
    Message.DLe 5 (Impl.MlDsa.AArch64.Verify.Optimized.dotAt p a) := by
  obtain hdot : Message.DLe 5 (Impl.MlDsa.AArch64.Optimized.MontDot.dot (p.ℓ+1)) := by
    unfold Impl.MlDsa.AArch64.Optimized.MontDot.dot
    dle_tac
  unfold Impl.MlDsa.AArch64.Verify.Optimized.dotAt
  dle_tac

theorem keyRow_dle {P : Prims}
    (hP : PrimsOk P 80) (p : Params) (i r : Nat) :
    Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Verify.keyRow P p i r) := by
  obtain hu := Message.DLe.of_fd hP.unpackT1.fd hP.unpackT1.nd
  obtain hf := forward_dle (tP p i)
  obtain hc := dotAt_dle p (Impl.MlDsa.AArch64.PreparedKey.rowP p r 0)
  obtain hs : Message.DLe 5 (Impl.MlDsa.AArch64.Verify.Optimized.dot p i) := dotAt_dle p (tP p i)
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.keyRow
  dle_tac

theorem row_dle {P : Prims}
    (hP : PrimsOk P 80) (p : Params) (i r : Nat) :
    Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Verify.row P p i r) := by
  obtain hk := keyRow_dle hP p i r
  obtain hinv := Message.DLe.of_fd (VG.Proof.MlDsa.AArch64.Optimized.Inverse.inverseSingle_callee 16).fd
    (VG.Proof.MlDsa.AArch64.Optimized.Inverse.inverseSingle_callee 16).nd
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
    (hi : ∀ σ s, I' σ s → (s.gpr .x22 ≠ 0 → PublicCache p S σ s) → I σ s) (hj : ∀ σ s, J σ s → J' σ s) :
    CachePiece p S I' J' code := by
  refine ⟨fun σ s hp hs hc => WP.mono (h.ok σ s hp (hi σ s hs hc) hc)
    (fun t ht => ⟨hj σ t ht.1, ht.2⟩), RelCT.mono h.tr ?_ ?_⟩
  · rintro x y ⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, roots⟩, hm⟩
    exact ⟨⟨⟨σ, τ, ps, pt, pub, ⟨hi _ _ hx.1 hx.2, hx.2⟩, ⟨hi _ _ hy.1 hy.2, hy.2⟩⟩, roots⟩, hm⟩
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

theorem hash_dle (v : Proof.Sha3.AArch64.Permutation) (p : Params) :
    Message.DLe 5 (shake256With v.callee (hIns p) [⟨.x26, oCT, p.ctildeLen⟩]) := by
  obtain ⟨ha, hp, hs⟩ := Message.keccak_dle v
  dle_tac

theorem cmp_dle (p : Params) :
    Message.DLe 5 (cmpAnd (Impl.MlDsa.AArch64.Call.sc oCT) (.x27, 0) p.ctildeLen) := by
  dle_tac

theorem hashStart_dle (v : Proof.Sha3.AArch64.Permutation) (p : Params) :
    Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Verify.hashStart v.callee p) := by
  obtain ⟨ha, hp, hs⟩ := Message.keccak_dle v
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.hashStart
  dle_tac

theorem hashFive_dle (v : Proof.Sha3.AArch64.Permutation) (p : Params) :
    Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Verify.hashFive v.callee p) := by
  obtain ⟨ha, hp, hs⟩ := Message.keccak_dle v
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.hashFive
  dle_tac

theorem hashRest_dle (v : Proof.Sha3.AArch64.Permutation) (p : Params) :
    Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Verify.hashRest v.callee p) := by
  obtain ⟨ha, hp, hs⟩ := Message.keccak_dle v
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.hashRest
  dle_tac

theorem copyState_dle (a b : Nat) :
    Message.DLe 5 (.block (Impl.MlDsa.AArch64.PreparedKey.Verify.copyState a b)) := by
  refine .block _ ?_
  simp only [Code.all, Impl.MlDsa.AArch64.PreparedKey.Verify.copyState, List.all_append,
    VG.Proof.MlDsa.AArch64.lea_noDit, Bool.true_and]
  decide

theorem lastTwo_dle {P : Prims} (hP : PrimsOk P 80) (p : Params) :
    Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Verify.lastTwo P p) := by
  obtain hr := Message.DLe.of_fd hP.rej2.fd hP.rej2.nd
  obtain h1 := copyState_dle 0 (Impl.MlDsa.AArch64.PreparedKey.Verify.oSt p)
  obtain h2 := copyState_dle (Impl.MlDsa.AArch64.PreparedKey.Verify.oSt p) 0
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.lastTwo Impl.MlDsa.AArch64.PreparedKey.Verify.lastSeeds
  refine .seq (.seq (.block _ (by decide)) (.seq (.block _ (by decide)) (.seq (.seq (.block _ ?_) ?_) h1)))
    (.seq (.seq ?_ (.seq (.block _ (by decide)) ?_)) h2)
  · unfold Impl.Tbl.AArch64.const64
    (repeat' split) <;> rfl
  · exact .call _ .idx
  · exact .seq (.block _ (VG.Proof.MlDsa.AArch64.glue_noDit _)) (.call _ hr)
  · unfold maskPub
    generalize aP _ = a
    dle_tac

theorem triple_dle {P : Prims} (hP : PrimsOk P 80) (p : Params) (x e : Nat) :
    Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Verify.triple P p x e) := by
  obtain hr3 := Message.DLe.of_fd hP.rej3.fd hP.rej3.nd
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.triple
  dle_tac

theorem triples_dle {P : Prims} (hP : PrimsOk P 80) (p : Params) (e n : Nat) :
    Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Verify.triples P p e n) :=
  .seq (.block _ (by decide)) (.seq (.block _ (by decide)) (.seqR (fun g => triple_dle hP p _ _) 0 _))

theorem single_dle {P : Prims} (hP : PrimsOk P 80) (p : Params) (x e : Nat) :
    Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Verify.single P p x e) := by
  obtain hr := Message.DLe.of_fd hP.rejNtt.fd hP.rejNtt.nd
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.single
  dle_tac

theorem unlessKey_dle {c : Prog isa} (h : Message.DLe 5 c) :
    Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Verify.unlessKey c) := .ite (.block _ rfl) h

theorem three_dle {P : Prims} (hP : PrimsOk P 80) (p : Params) (b : Nat) :
    Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Verify.three P p b) :=
  .seq (unlessKey_dle (triples_dle hP p _ _)) (.seqR (fun i => row_dle hP p i _) 0 _)

theorem rest_dle {P : Prims} (hP : PrimsOk P 80) (p : Params) :
    Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Verify.rest P p) := by
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.rest
  split
  · exact .block _ rfl
  · split
    · exact .seq (unlessKey_dle (triples_dle hP p _ _)) (row_dle hP p _ _)
    · exact .seq (unlessKey_dle (.seq (triples_dle hP p _ _) (single_dle hP p _ _))) (row_dle hP p _ _)

theorem commitment_dle (v : Proof.Sha3.AArch64.Permutation) {P : Prims} (hP : PrimsOk P 80) (p : Params) :
    Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Verify.commitment v.callee P p) := by
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.commitment
  refine .seq (.seqR (fun b => three_dle hP p b) 0 _) (.seq (rest_dle hP p) ?_)
  split
  · exact .seq (hashStart_dle v p)
      (.seq (.ite (hashFive_dle v p) (lastTwo_dle hP p)) (.seq (row_dle hP p _ _) (hashRest_dle v p)))
  · exact hash_dle v p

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

theorem ball_dle {P : Prims} (hP : PrimsOk P 80) (p : Params) :
    Message.DLe 5 (Impl.MlDsa.AArch64.Verify.ball P p) := by
  obtain hb := Message.DLe.of_fd hP.ball.fd hP.ball.nd
  unfold Impl.MlDsa.AArch64.Verify.ball
  dle_tac

/-- A choice by the key's flag. -/
theorem CachePiece.flag {p : Params} {S : Nat} {I J : State → State → Prop} {a b : Prog isa}
    (hi : ∀ σ s, I σ s → VG.Proof.MlDsa.AArch64.KeyGen.Top σ s)
    (hj : ∀ σ s, J σ s → VG.Proof.MlDsa.AArch64.KeyGen.Top σ s)
    (ha : CachePiece p S (fun σ s => I σ s ∧ σ.gpr .x22 ≠ 0) J a)
    (hb : CachePiece p S (fun σ s => I σ s ∧ σ.gpr .x22 = 0) J b) :
    CachePiece p S I J (.ite (.nonzero .x .x22) a b) := by
  have ok : ∀ σ s, vPre p S σ → I σ s → (s.gpr .x22 ≠ 0 → PublicCache p S σ s) →
      WP isa (.ite (.nonzero .x .x22) a b) s fun t => J σ t ∧ (t.gpr .x22 ≠ 0 → PublicCache p S σ t) := by
    intro σ s hp hs hc
    have e := (hi σ s hs).cs .x22 (by decide)
    refine WP.ite (M := isa) (s.gpr .x22 != 0) rfl (fun hn => ?_) (fun hn => ?_)
    · exact ha.ok σ s hp ⟨hs, by rw [← e]; exact bne_iff_ne.mp hn⟩ hc
    · exact hb.ok σ s hp ⟨hs, by rw [← e]; simpa using hn⟩ hc
  refine ⟨ok, cached_v_progress hi hj ok (RelCT.ite ?_ ?_ ?_)⟩
  · intro x y h
    change some (x.gpr .x22 != 0) = some (y.gpr .x22 != 0)
    rw [h.2.1 .x22 (by simp)]
  · refine RelCT.mono ha.tr ?_ (fun _ _ _ => trivial)
    rintro x y ⟨⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, roots⟩, hm⟩, hf⟩
    have ex : x.gpr .x22 ≠ 0 := bne_iff_ne.mp (Option.some.inj hf)
    have ey : y.gpr .x22 ≠ 0 := by rwa [← hm.1 .x22 (by simp)]
    exact ⟨⟨⟨σ, τ, ps, pt, pub, ⟨⟨hx.1, by rwa [← (hi _ _ hx.1).cs .x22 (by decide)]⟩, hx.2⟩,
      ⟨⟨hy.1, by rwa [← (hi _ _ hy.1).cs .x22 (by decide)]⟩, hy.2⟩⟩, roots⟩, hm⟩
  · refine RelCT.mono hb.tr ?_ (fun _ _ _ => trivial)
    rintro x y ⟨⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, roots⟩, hm⟩, hf⟩
    have ex : x.gpr .x22 = 0 := bne_eq_false_iff_eq.mp (Option.some.inj hf)
    have ey : y.gpr .x22 = 0 := by rw [← hm.1 .x22 (by simp)]; exact ex
    exact ⟨⟨⟨σ, τ, ps, pt, pub, ⟨⟨hx.1, by rw [← (hi _ _ hx.1).cs .x22 (by decide)]; exact ex⟩, hx.2⟩,
      ⟨⟨hy.1, by rw [← (hi _ _ hy.1).cs .x22 (by decide)]; exact ey⟩, hy.2⟩⟩, roots⟩, hm⟩

/-- A row of `w′₁`, whose entries of `Â` are there. -/
theorem row_piece {P : Prims} (hP : PrimsOk P 80) {p : Params} (hF : VFacts p) {i r : Nat}
    (hr : r < p.k) (hi : i < 3) (hri : r = u.b + i) (he : p.ℓ * r + p.ℓ ≤ u.e) :
    CachePiece p 80 (Verify.Optimized.SCx p 80 u p.ℓ true r) (Verify.Optimized.SCx p 80 u p.ℓ true (r + 1))
      (Impl.MlDsa.AArch64.PreparedKey.Verify.row P p i r) :=
  ⟨fun _ _ hp ⟨h, A, c0, q, state⟩ cache => WP.mono
    (row_optimized hP hF hp hr hi hri (depth16 (row_dle hP p i r)) state (fun _ => he) cache)
    (fun _ ht => ⟨⟨h, A, c0, q, ht.1⟩, ht.2⟩),
    row_optimized_tr hP hF hr hi hri he (depth16 (keyRow_dle hP p i r)) (depth16 (row_dle hP p i r))⟩

/-- A piece of the hash or the samplers, between rows. -/
theorem sc_piece {p : Params} {u' : Verify.Optimized.VCur} {r : Nat} {code : Prog isa}
    (h : VPiece p 80 (Verify.Optimized.SCx p 80 u p.ℓ true r) (Verify.Optimized.SCx p 80 u' p.ℓ true r) code)
    (hd : Message.DLe 5 code) :
    CachePiece p 80 (Verify.Optimized.SCx p 80 u p.ℓ true r) (Verify.Optimized.SCx p 80 u' p.ℓ true r) code :=
  CachePiece.of_piece (fun _ _ h => optimized_sc_top h) (fun _ _ h => optimized_sc_top h)
    (Verify.Optimized.Piece.of_vpiece h) (depth16 hd)

/-- Nothing to do. -/
theorem CachePiece.nil {p : Params} {S : Nat} {I J : State → State → Prop} (h : ∀ σ s, I σ s → J σ s) :
    CachePiece p S I J (.block []) :=
  ⟨fun σ s _ hs hc => WP.block_nil ⟨h σ s hs, hc⟩, RelCT.block_nil fun _ _ ⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, roots⟩, hm⟩ =>
    ⟨⟨⟨σ, τ, ps, pt, pub, ⟨h _ _ hx.1, hx.2⟩, ⟨h _ _ hy.1, hy.2⟩⟩, roots⟩, hm⟩⟩

/-- The entries sampled between rows, unless the key has them. -/
theorem unlessKey_piece {p : Params} {b e e' r : Nat} {f : State → State → Prop} {code : Prog isa}
    (h : VPiece p 80 (Verify.Optimized.SampI p 80 ⟨b, e, none⟩ r fun _ _ => True)
      (Verify.Optimized.SampI p 80 ⟨b, e', none⟩ r f) code) (hd : Message.DLe 5 code) (he : e' ≤ p.ℓ * (b + 3)) :
    CachePiece p 80 (Verify.Optimized.SCx p 80 ⟨b, e, none⟩ p.ℓ true r) (Verify.Optimized.SCx p 80 ⟨b, e', none⟩ p.ℓ true r)
      (Impl.MlDsa.AArch64.PreparedKey.Verify.unlessKey code) := by
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.unlessKey
  refine CachePiece.flag (fun _ _ h => optimized_sc_top h) (fun _ _ h => optimized_sc_top h)
    (CachePiece.nil fun σ s ⟨⟨h, A, c, q, hs⟩, h1⟩ => ⟨h, A, c, q, hs.withE h1 e' he⟩)
    (CachePiece.of_piece (fun _ _ h => optimized_sc_top h.1) (fun _ _ h => optimized_sc_top h)
      (Verify.Optimized.Piece.of_vpiece (VPiece.mono h (fun _ _ _ ⟨⟨h, A, c, q, hs⟩, h0⟩ => ⟨h, A, c, q, hs, h0, trivial⟩)
        fun _ _ _ ⟨h, A, c, q, hs, _⟩ => ⟨h, A, c, q, hs⟩)) (depth16 hd))

theorem three_piece {P : Prims} (hP : PrimsOk P 80) {p : Params} (hF : VFacts p) {b : Nat} (hb : 3 * b + 3 ≤ p.k) :
    CachePiece p 80 (Verify.Optimized.SCx p 80 ⟨3 * b, p.ℓ * (3 * b), none⟩ p.ℓ true (3 * b))
      (Verify.Optimized.SCx p 80 ⟨3 * (b + 1), p.ℓ * (3 * (b + 1)), none⟩ p.ℓ true (3 * (b + 1)))
      (Impl.MlDsa.AArch64.PreparedKey.Verify.three P p b) := by
  have e3 : p.ℓ * (3 * b) + 3 * p.ℓ = p.ℓ * (3 * (b + 1)) := by
    rw [Nat.mul_comm 3 p.ℓ, ← Nat.mul_add]; rfl
  have hk : p.ℓ * (3 * (b + 1)) ≤ p.k * p.ℓ := by rw [Nat.mul_comm p.k]; exact Nat.mul_le_mul_left _ (by omega_using [hb])
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.three
  refine CachePiece.seq (J := Verify.Optimized.SCx p 80 ⟨3 * b, p.ℓ * (3 * (b + 1)), none⟩ p.ℓ true (3 * b)) ?_
    (CachePiece.mono (CachePiece.seqR
      (I := fun i => Verify.Optimized.SCx p 80 ⟨3 * b, p.ℓ * (3 * (b + 1)), none⟩ p.ℓ true (3 * b + i)) 3 0
      fun i _ hi => row_piece hP hF (by omega_using [hb, hi]) (by omega_using [hi]) rfl ?_)
      (fun _ _ h _ => h) fun _ _ ⟨h, A, c, q, hs⟩ => ⟨h, A, c, q, hs.rebase (Nat.le_refl _)⟩)
  · have h := Verify.Optimized.triples_vpiece hP hF (b := 3 * b) (n := p.ℓ) (by omega_using [hb]) (Nat.le_refl _)
      (by rw [e3]; exact hk)
    rw [e3] at h
    exact unlessKey_piece h (triples_dle hP p _ _) (Nat.le_refl _)
  · show p.ℓ * (3 * b + i) + p.ℓ ≤ p.ℓ * (3 * (b + 1))
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega_using [hi])

theorem threes_piece {P : Prims} (hP : PrimsOk P 80) {p : Params} (hF : VFacts p) :
    CachePiece p 80 (Verify.Optimized.SCx p 80 ⟨0, 0, none⟩ p.ℓ true 0)
      (Verify.Optimized.SCx p 80 ⟨Verify.Optimized.lastB p, p.ℓ * Verify.Optimized.lastB p, none⟩ p.ℓ true (Verify.Optimized.lastB p))
      (Impl.MlDsa.AArch64.Call.seqR (Impl.MlDsa.AArch64.PreparedKey.Verify.three P p) 0 (p.k / 3)) := by
  simpa only [Nat.zero_add, Nat.mul_zero] using CachePiece.seqR
    (I := fun b => Verify.Optimized.SCx p 80 ⟨3 * b, p.ℓ * (3 * b), none⟩ p.ℓ true (3 * b)) (p.k / 3) 0
    fun b _ hb => three_piece hP hF (by omega_using [hb])

/-- The rows after whole threes. -/
theorem rest_piece {P : Prims} (hP : PrimsOk P 80) {p : Params} (hF : VFacts p) :
    CachePiece p 80
      (Verify.Optimized.SCx p 80 ⟨Verify.Optimized.lastB p, p.ℓ * Verify.Optimized.lastB p, none⟩ p.ℓ true (Verify.Optimized.lastB p))
      (if Impl.MlDsa.AArch64.PreparedKey.Verify.Beside p then
        Verify.Optimized.SCx p 80 ⟨Verify.Optimized.lastB p, Impl.MlDsa.AArch64.PreparedKey.Verify.early p, none⟩ p.ℓ true (p.k - 1)
       else Verify.Optimized.SCx p 80 ⟨Verify.Optimized.lastB p, p.k * p.ℓ, none⟩ p.ℓ true p.k)
      (Impl.MlDsa.AArch64.PreparedKey.Verify.rest P p) := by
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.rest
  rcases hF.mem with rfl | rfl | rfl
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    exact (unlessKey_piece (b := 3) (e := 12) (e' := 16) (r := 3)
      ((Verify.Optimized.triples_vpiece hP hF (b := 3) (n := 1) (by decide) (by decide) (by decide)).seq
        (Verify.Optimized.single_vpiece hP hF (b := 3) (e := 15) (r := 3) (g := 3) (by decide) rfl (by decide) (by decide) (by decide)))
      (.seq (triples_dle hP _ _ _) (single_dle hP _ _ _)) (by decide)).seq
      (row_piece hP hF (u := ⟨3, 16, none⟩) (i := 0) (r := 3) (by decide) (by decide) rfl (by decide))
  · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    exact CachePiece.nil fun _ _ h => h
  · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    exact (unlessKey_piece (b := 6) (e := 42) (e' := 54) (r := 6)
      (Verify.Optimized.triples_vpiece hP hF (b := 6) (n := 4) (by decide) (by decide) (by decide))
      (triples_dle hP _ _ _) (by decide)).seq
      (row_piece hP hF (u := ⟨6, 54, none⟩) (i := 0) (r := 6) (by decide) (by decide) rfl (by decide))

theorem commitment_piece (v : Proof.Sha3.AArch64.Permutation)
    {P : Prims} (hP : PrimsOk P 80) {p : Params} (hF : VFacts p) :
    CachePiece p 80 (Verify.Optimized.SCx p 80 ⟨0, 0, none⟩ p.ℓ true 0)
      (Verify.Optimized.SCH p 80) (Impl.MlDsa.AArch64.PreparedKey.Verify.commitment v.callee P p) := by
  have top : ∀ {σ₁ s₁}, Verify.Optimized.SCH p 80 σ₁ s₁ → VG.Proof.MlDsa.AArch64.KeyGen.Top σ₁ s₁ :=
    fun ⟨_, _, _, _, h, _⟩ => h.vc.top
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.commitment
  refine (threes_piece hP hF).seq ((rest_piece hP hF).seq ?_)
  split
  · next hb =>
    have ek : p.k - 1 + 1 = p.k := by have := hF.k; omega_using [this]
    refine
      (CachePiece.seq (sc_piece (Verify.Optimized.hashStart_vpiece (keccak := v) (by decide) (by decide) hF hb)
        (hashStart_dle v p))
      (CachePiece.seq (J := Verify.Optimized.SCx p 80 ⟨Verify.Optimized.lastB p, p.k * p.ℓ, some 6⟩ p.ℓ true (p.k - 1))
        (CachePiece.flag (fun _ _ h => optimized_sc_top h) (fun _ _ h => optimized_sc_top h)
          (CachePiece.of_piece (fun _ _ h => optimized_sc_top h.1) (fun _ _ h => optimized_sc_top h)
            (Verify.Optimized.Piece.of_vpiece (Verify.Optimized.hashFive_vpiece (keccak := v) (by decide) (by decide) hF hb))
            (depth16 (hashFive_dle v p)))
          (CachePiece.of_piece (fun _ _ h => optimized_sc_top h.1) (fun _ _ h => optimized_sc_top h)
            (Verify.Optimized.Piece.of_vpiece (Verify.Optimized.lastTwo_vpiece hP hF hb)) (depth16 (lastTwo_dle hP p))))
      (CachePiece.seq (J := Verify.Optimized.SCx p 80 ⟨Verify.Optimized.lastB p, p.k * p.ℓ, some 6⟩ p.ℓ true p.k) ?_
        (CachePiece.of_piece (fun _ _ h => optimized_sc_top h) (fun _ _ h => top h)
          (Verify.Optimized.Piece.of_vpiece (Verify.Optimized.hashRest_vpiece (keccak := v) (by decide) (by decide) hF hb))
          (depth16 (hashRest_dle v p))))))
    obtain h1 := row_piece (u := ⟨Verify.Optimized.lastB p, p.k * p.ℓ, some 6⟩) (i := 1) (r := p.k - 1) hP hF
      (by omega_using [ek]) (by decide) (by obtain rfl := Verify.Optimized.beside_eq hF hb; rfl)
      (Verify.Optimized.row_le (by omega_using [ek]))
    rw [ek] at h1
    exact h1
  · exact CachePiece.of_piece (fun _ _ h => optimized_sc_top h) (fun _ _ h => top h)
      (Verify.Optimized.Piece.of_vpiece (Verify.Optimized.hash_vpiece (keccak := v) (by decide) (by decide) hF))
      (depth16 (hash_dle v p))

theorem compute_optimized_piece (v : Proof.Sha3.AArch64.Permutation)
    {P : Prims} (hP : PrimsOk P 80) {p : Params} (hF : VFacts p) :
    CachePiece p 80 (Verify.Optimized.SCx p 80 ⟨0, 0, none⟩ 0 false 0) (VFin p)
      (Impl.MlDsa.AArch64.PreparedKey.Verify.compute v.callee P p) := by
  have hf := forward_dle
  obtain hvec := Message.DLe.seqR (fun i => hf (zP p i)) 0 p.ℓ
  have hneg : Message.DLe 5 (Impl.MlDsa.AArch64.Verify.Optimized.negC p) := negC_dle p
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.compute
  refine CachePiece.seq (J := Verify.Optimized.SCx p 80 ⟨0, 0, none⟩ p.ℓ false 0) ?_
    (CachePiece.seq (J := Verify.Optimized.SCx p 80 ⟨0, 0, none⟩ p.ℓ true 0) ?_
      (CachePiece.seq (commitment_piece v hP hF) ?_))
  · exact CachePiece.of_old (fun _ _ h => optimized_sc_top h) (fun _ _ h => optimized_sc_top h)
      (fun σ s hp hs => Verify.Optimized.nttZ_vector_ok hF hp hs)
      (RelCT.mono (Verify.Optimized.nttZ_vector_tr hF) (fun _ _ h => h) (fun _ _ _ => trivial))
      (depth16 hvec) (by decide)
  · apply CachePiece.of_old (fun _ _ h => optimized_sc_top h) (fun _ _ h => optimized_sc_top h)
      (fun σ s hp ⟨h, A, c0, q, state⟩ => WP.seq (WP.mono (Verify.Optimized.zeroN_ok hF hp state)
        fun _ h₁ => WP.seq (WP.mono (Verify.Optimized.subtract_ok hF hp h₁.1 h₁.2) fun _ h₂ =>
          WP.mono (Verify.Optimized.nttN_ok hF hp h₂.1 h₂.2) fun t ht => ⟨h, A, c0, q, ht⟩)))
      (RelCT.mono (Verify.Optimized.negC_tr hF (by decide)) (fun _ _ h => h) (fun _ _ _ => trivial))
      (depth16 hneg) (by decide)
  · exact CachePiece.of_piece (fun _ _ ⟨_, _, _, _, h, _⟩ => h.vc.top) (fun _ _ h => h.1.top)
      (Verify.Optimized.Piece.of_vpiece (Verify.Optimized.cmp_vpiece hF)) (depth16 (cmp_dle p))

/-- The challenge, with the root tables kept. -/
theorem ball_piece {P : Prims} (hP : PrimsOk P 80) {p : Params} (hF : VFacts p) :
    CachePiece p 80 (fun σ s => VB0 p σ s ∧ Sign.StaticRoots 80 s) (fun σ s => VB p σ s ∧ Sign.StaticRoots 80 s)
      (Impl.MlDsa.AArch64.Verify.ball P p) :=
  CachePiece.of_piece (fun _ _ h => h.1.1.1.vc.top) (fun _ _ h => h.1.vz.vc.top)
    (Verify.Optimized.Piece.of_vpiece (Optimized.rooted_piece (Verify.ball_vpiece hP hF)
      (depth16 (ball_dle hP p)) hP.s64)) (depth16 (ball_dle hP p))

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
      · intro σ s ⟨⟨⟨hv, hx, hH⟩, roots⟩, ht⟩ _
        refine ⟨⟨⟨hv, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩, ?_⟩, roots⟩
        · obtain ⟨hh, e⟩ := Option.isSome_iff_exists.mp ht
          exact ⟨hh, e, hH hh e⟩
        · rw [hx]
          exact flag_congr (iff_of_true ht (Verify.normOk_zero p σ))
      · intro _ _ h; simpa only [Nat.zero_add] using h
    · refine CachePiece.mono ((ball_piece hP hF).seq
        (CachePiece.mono (compute_optimized_piece v hP hF)
          (fun _ _ hs hc => Verify.Optimized.vb_sc hs.1 hs.2 hc) (fun _ _ h => h))) ?_
        (fun _ _ h => h)
      intro _ _ ⟨⟨hz, roots⟩, hn⟩ _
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
  obtain hcomp : Message.DLe 5 (Impl.MlDsa.AArch64.PreparedKey.Verify.compute v.callee (primsWith v.callee) p) := by
    unfold Impl.MlDsa.AArch64.PreparedKey.Verify.compute
    exact Message.DLe.seq hvec (Message.DLe.seq hforward (Message.DLe.seq (commitment_dle v hP p) (cmp_dle p)))
  obtain hhint := Message.DLe.of_fd (Verify.Optimized.hint_depth hP p) (Verify.Optimized.hint_noDit hP p)
  obtain hz := Message.DLe.seqR (fun i => Message.DLe.of_fd (Verify.Optimized.zOne_depth hP p i)
    (Verify.Optimized.zOne_noDit hP p i)) 0 p.ℓ
  obtain hsamples := ball_dle hP p
  unfold Impl.MlDsa.AArch64.PreparedKey.Verify.core Impl.MlDsa.AArch64.PreparedKey.Verify.body
  dle_tac

end VG.Proof.MlDsa.AArch64.PreparedKey

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify.OptimizedSelected
open VG.Impl.Frame.AArch64 (Frames)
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
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

theorem selectedPairedChecks_tr {p : Params} (hp : Ok3 p) :
    PairedChecksCT p 80 (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p) := by
  intro t ht
  apply lazyPairedChecks_tr hp (ksChk_ok hp) fun _ _ he=>leq_ct he ht
  intro σ τ he hs ht'
  exact leq_prefixAgree (paramsOk hp) he ht hs ht'

end VG.Proof.MlDsa.AArch64.Sign

end

end

@[expose] public section

/-! ## SignCore -/
namespace VG.Proof.MlDsa.AArch64.Sign
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

theorem selectedPairedSignLoop_tr (v : Proof.Sha3.AArch64.Permutation)
    {p : Params} (hp : Ok3 p) :
    RelCT isa (RootRS p 80 (LeakEq p 0) (LazyIK p 80))
      (Impl.MlDsa.AArch64.Sign.Optimized.signLoopWith v.callee (primsWith v.callee) p
        (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p)) (LazyOX p 80) := by
  exact pairedSignLoop_tr (keccak:=v) (prims_okWith (keccak:=v)) hp (selectedPairedChecks_tr hp)

end VG.Proof.MlDsa.AArch64.Sign

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Sign

theorem core_correct (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p)
    (σ : State) (hpre : (signK p 80).pre σ) (roots : StaticRoots 80 σ)
    (hcache : σ.gpr .x22 ≠ 0 → SecretCache p 80 σ σ) (e21 : σ.gpr .x21 = σ.gpr .x5) (e22 : σ.gpr .x22 = σ.gpr .x6) :
    ∃ tr t, Exec isa (Impl.MlDsa.AArch64.PreparedKey.Sign.core v.callee (primsWith v.callee) p) σ tr t ∧
      abiPreserved σ t ∧ (signK p 80).post σ t := by
  obtain hc := allChk_ok hp
  simp only [allChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hf⟩ := hc
  simp only [fChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hf
  obtain ⟨hsv, _⟩ := hf
  obtain main : WP isa (Impl.MlDsa.AArch64.PreparedKey.Sign.core v.callee (primsWith v.callee) p) σ
      fun t => abiPreserved σ t ∧ ∃ u, FS p 80 σ u ∧ t.gpr .x0 = u.gpr .x24 ∧ t.mem = u.mem := by
    change WP isa (.seq (.block pro) (.seq (Impl.MlDsa.AArch64.PreparedKey.Sign.matrix (primsWith v.callee) p)
      (.seq (ifOk (.seq (Impl.MlDsa.AArch64.PreparedKey.Sign.initialization v.callee p)
        (.seq (selectedLoop v p) (ifOk (Optimized.output (primsWith v.callee) p))))) (.block epi)))) σ _
    refine WP.seq (WP.mono (WP.optionalCache
      (rooted_prologue hp hpre roots) hcache (Nat.zero_le _) (by decide)
      (fun t ht => ht.1.1.top.cs .x21 (by decide))
      (fun t ht => ht.1.1.top.cs .x22 (by decide)))
      fun s1 ⟨⟨h1, hflag⟩, c1⟩ => ?_)
    refine WP.seq (WP.mono (matrix_ok (prims_okWith (keccak := v)) hp h1.1 h1.2 hflag
      ((h1.1.top.cs .x21 (by decide)).trans e21) ((h1.1.top.cs .x22 (by decide)).trans e22) c1) fun s2 ⟨h2, hr2⟩ => ?_)
    refine WP.seq (WP.mono (show WP isa (ifOk (.seq
      (Impl.MlDsa.AArch64.PreparedKey.Sign.initialization v.callee p)
      (.seq (selectedLoop v p) (ifOk (Optimized.output (primsWith v.callee) p))))) s2 (FS p 80 σ) from ?_)
      fun s4 h4 => ?_)
    · unfold ifOk
      refine ifOkElse_ok (fun hn => ?_) fun hz => ?_
      · have hflag := x24_one h2.r01 hn
        obtain ⟨ok, fam⟩ := h2.ok hflag
        exact rest_ok v hp ⟨h2.st, ok, h2.x21, h2.x22, fam⟩ hr2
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
open VG.Impl.Frame.AArch64 (Frames)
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
  obtain he := matrix_dle v p
  obtain hl := selectedLoop_dle v hp
  obtain hi := initialization_dle v hp
  have hout : DLe 5 (ifOk (Optimized.output (primsWith v.callee) p)) := .ite (output_dle v p) (.block _ rfl)
  change DLe 5 (.seq (.block pro) (.seq (Impl.MlDsa.AArch64.PreparedKey.Sign.matrix (primsWith v.callee) p)
    (.seq (ifOk (.seq (Impl.MlDsa.AArch64.PreparedKey.Sign.initialization v.callee p)
      (.seq (selectedLoop v p) (ifOk (Optimized.output (primsWith v.callee) p))))) (.block epi))))
  exact .seq (.block _ (by lit_decide)) (.seq he (.seq (.ite (.seq hi (.seq hl hout)) (.block _ rfl))
    (.block _ (by lit_decide))))

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignEntry -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Optimized

def signingMetadata (s : State) : State :=
  (s.write .x .x21 (s.gpr .x5)).write .x .x22 (s.gpr .x6)

theorem shared_sign_input {p : Params} (hp : Ok3 p) {s : State}
    (h : (signWithRowsContract p (abi.withConsts signRootConsts) 112).pre s) :
    (signK p 112).pre s ∧ (∀ R ∈ s.wr, (below s.sp 112).Disjoint R) ∧ StaticRoots 112 s ∧
      (s.gpr .x6 ≠ 0 → SecretCache p 112 s (signingMetadata s)) := by
  sig_pre [signWithRowsContract, signWithRowsSig, signSig, abi, argRegs, Abi.withConsts,
    signRootConsts_eq, nttConsts_eq, Inverse.inverseConsts_eq,
    Abi.constRegions, Abi.constsHeld, TableConstants.staticNttWords_length,
    InverseTable.expandedWords_length, stackBelow] at h
  obtain ⟨hsp, hdrop, hf, hi, hff, hfw, hfs, hif, hiw, his,
    hfa, hia, htake, hwr, d1, d2, d3, d4, d5, d6, d7, dc1, dc2,
    k1, k2, k3, k4, k5, kc, n1, n2, n3, n4, n5, nc, hcache⟩ := h
  obtain hrd : s.rd = [⟨s.gpr .x0, p.skLen⟩, ⟨s.gpr .x1, 64⟩, ⟨s.gpr .x2, 32⟩,
      ⟨s.gpr .x5, (s.gpr .x6).toNat⟩] ++
      [⟨s.syms "VG_MLDSA_NTT_EXPANDED", 3904⟩, ⟨s.syms "VG_MLDSA_INV_FOLDED", 3904⟩] := by
    rw [← List.take_append_drop (s.rd.length - 2) s.rd, htake, hdrop]
  refine ⟨?_, ?_, ⟨⟨hf, hff, ?_, hfw, hfs, hfa⟩, ⟨hi, hif, ?_, hiw, his, hia⟩⟩, ?_⟩
  rotate_left
  · intro R hR
    rw [hwr] at hR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    exacts [k4, k5]
  rotate_right
  · have hsub : [⟨s.gpr .x0, p.skLen⟩, ⟨s.gpr .x1, 64⟩, ⟨s.gpr .x2, 32⟩] ⊆ s.rd := by
      intro R hR
      rw [hrd]
      exact List.mem_append_left _ (List.mem_append_left _ hR)
    have hle : Region.Sub ⟨s.gpr .x4, scL p s⟩ ⟨s.gpr .x4, scratchWords p * 8⟩ :=
      Region.sub_prefix (by rw [Nat.mul_comm]; exact scL_le p s)
    refine ⟨hsub, ?_, d1, d2.sub_right hle, d3, d4.sub_right hle, d5, d6.sub_right hle, d7.sub_right hle,
      k1, k2, k3, k4, k5.sub_right hle, n1, n2, n3, n4,
      Nat.le_trans (Nat.add_le_add_left (by rw [Nat.mul_comm]; exact scL_le p s) _) n5, hsp⟩
    rw [hwr]
    refine Covers.of_sub fun R hR => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., 0, by simp, by simp⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), 0, by simp,
        by rw [Nat.zero_add, Nat.mul_comm (scratchWords p)]; exact scL_le p s⟩
  · apply Covers.one
    refine ⟨⟨s.syms "VG_MLDSA_NTT_EXPANDED", 3904⟩, ?_, Region.contains_self _ _⟩
    rw [hrd]
    simp
  · apply Covers.one
    refine ⟨⟨s.syms "VG_MLDSA_INV_FOLDED", 3904⟩, ?_, Region.contains_self _ _⟩
    rw [hrd]
    simp
  · intro hne
    rcases hcache with hz | ⟨hlen, hvalues⟩
    · exact absurd hz hne
    change (s.gpr .x6).toNat = 1024 * (p.k * (p.ℓ + 1)) at hlen
    obtain e21 : (signingMetadata s).gpr .x21 = s.gpr .x5 := by simp [signingMetadata, State.write]
    obtain ⟨hA, hv⟩ := rows_values hvalues
    refine ⟨hA, ?_, by rw [e21, ← hlen]; exact nc, ?_, ?_, ?_, ?_⟩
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
      exact (rowF_ext (fun r hr => MatrixKey.secret_poly p (skOf p s) hr) hii) ▸ hv i hii

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignFrames -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign

theorem SecretCache.of_sk {p : Params} {S : Nat} {σ τ s : State}
    (h : VG.Proof.MlDsa.AArch64.Sign.skOf p τ = VG.Proof.MlDsa.AArch64.Sign.skOf p σ) (hc : SecretCache p S σ s) :
    SecretCache p S τ s := by
  have aux : ∀ k k' : List Byte, k' = k →
      ReadCache (MatrixOk p (k.take 32)) (p.k * (p.ℓ + 1)) S
        (rowF p (VG.Proof.MlDsa.Sign.t0F p k) (VG.Proof.MlDsa.Sign.aF maxBounds.rejNTT (k.take 32))) s →
      ReadCache (MatrixOk p (k'.take 32)) (p.k * (p.ℓ + 1)) S
        (rowF p (VG.Proof.MlDsa.Sign.t0F p k') (VG.Proof.MlDsa.Sign.aF maxBounds.rejNTT (k'.take 32))) s := by
    rintro k _ rfl h
    exact h
  exact aux _ _ h hc

theorem cache_reframe {K : Prop} {count S T : Nat} {f : Nat → Poly} {s t : State} {W : List Region}
    (h : ReadCache K count S f s) (hf : Frame W s.mem t.mem)
    (hd : ∀ R ∈ W, (⟨s.gpr .x21, 1024 * count⟩ : Region).Disjoint R)
    (h21 : t.gpr .x21 = s.gpr .x21) (hr : t.rd = s.rd) (hw : t.wr = s.wr)
    (hst : Region.Sub (below t.sp T) (below s.sp S)) : ReadCache K count T f t := by
  refine ⟨h.fact, h.small, by rw [h21]; exact h.fit, ?_, ?_, ?_, ?_⟩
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

/-- A slot that a frame saves a register in, `offset` bytes below the entry's
stack pointer, is in the `N` bytes below it. -/
theorem slot_sub {σ s : State} {offset N : Nat} (ho : 16 + offset ≤ N) (hN : N < 2 ^ 64)
    (hsp : s.sp = σ.sp - BitVec.ofNat 64 offset) :
    ∀ R ∈ [(⟨s.sp - 16, 16⟩ : Region)], ∃ R' ∈ [below σ.sp N], Region.Sub R R' := by
  intro R hR
  simp only [List.mem_singleton] at hR
  subst hR
  refine ⟨_, List.mem_singleton_self _, fun a ha => ?_⟩
  have h1 := below_below σ.sp offset 16
  have h2 := below_sub (sp := σ.sp) (a := 16 + offset) (b := N) ho hN
  rw [hsp] at ha
  exact h2 a (h1 a ha)

def pushState (r : Reg) (s : State) : State :=
  {s with sp := s.sp - 16, mem := s.mem.write (s.sp - 16) 8 (s.gpr r)}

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

theorem sign_frame_guards {σ s : State} (hstack : 112 ≤ σ.sp.toNat) (hd : ∀ R ∈ σ.wr, (below σ.sp 112).Disjoint R)
    {offset : Nat} (ho : offset ≤ 32) (hw : s.wr = σ.wr)
    (hsp : s.sp = σ.sp - BitVec.ofNat 64 offset) :
    16 ≤ s.sp.toNat ∧ ∀ R ∈ s.wr, Region.Disjoint ⟨s.sp - 16, 16⟩ R := by
  obtain hsub : Region.Sub (⟨s.sp - 16, 16⟩ : Region) (below σ.sp 112) := by
    obtain h1 := below_below σ.sp offset 16
    obtain h2 := below_sub (sp := σ.sp) (a := 16 + offset) (b := 112) (by omega_using [ho]) (by decide)
    rw [hsp]
    exact fun a ha => h2 a (h1 a ha)
  refine ⟨?_, ?_⟩
  · rw [hsp, toNat_sub_ofNat' (by omega_using [ho, hstack])]
    omega_using [ho, hstack]
  · intro R hR
    rw [hw] at hR
    exact (hd R hR).sub_left hsub

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignSetup -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign

theorem setup_sign_inputs {p : Params} (hp : Ok3 p) {σ s : State}
    (hpre : (signWithRowsContract p (abi.withConsts signRootConsts) 112).pre σ)
    (hs : VG.Proof.MlKem.AArch64.Only [.x21, .x22] (signInner σ) s)
    (h21 : s.gpr .x21 = σ.gpr .x5) (h22 : s.gpr .x22 = σ.gpr .x6)
    (hy : s.syms = σ.syms) :
    (signK p 80).pre s ∧ StaticRoots 80 s ∧
      ((s.gpr .x22 ≠ 0 → SecretCache p 80 s s) ∧ s.gpr .x21 = s.gpr .x5 ∧ s.gpr .x22 = s.gpr .x6) ∧
      skOf p s = skOf p σ ∧ muOf s = muOf σ ∧ rndOf s = rndOf σ ∧ s.gpr .x3 = σ.gpr .x3 := by
  obtain ⟨pre, _, roots, cached⟩ := shared_sign_input hp hpre
  obtain e0 : s.gpr .x0 = σ.gpr .x0 := hs.get .x0
  obtain e1 : s.gpr .x1 = σ.gpr .x1 := hs.get .x1
  obtain e2 : s.gpr .x2 = σ.gpr .x2 := hs.get .x2
  obtain e3 : s.gpr .x3 = σ.gpr .x3 := hs.get .x3
  obtain e4 : s.gpr .x4 = σ.gpr .x4 := hs.get .x4
  have e6 : scL p s = scL p σ := by simp only [scL, hs.get .x6]; rfl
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
  refine ⟨?_, ?_, ⟨?_, h21.trans (hs.get .x5).symm, h22.trans (hs.get .x6).symm⟩, hkey, hmu, hrnd, e3⟩
  · dsimp only [signK]
    rw [er, ew, e6, e0, e1, e2, e3, e4]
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
  · intro hn
    obtain hn' : σ.gpr .x6 ≠ 0 := by rwa [h22] at hn
    obtain hc := cached hn'
    obtain e21 : s.gpr .x21 = (signingMetadata σ).gpr .x21 := by
      simpa [signingMetadata, State.write] using h21
    obtain hc' : SecretCache p 80 σ s := cache_reframe hc hframe (fun R hR => by
      obtain rfl := List.mem_singleton.mp hR
      exact hc.stack.sub_right hsmall) e21 er ew hstack
    exact SecretCache.of_sk hkey hc'

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignCorrect -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign

theorem common_frame_bounds {d : Nat} (hd : d ≤ 5) :
    16 * (d + 1) + 16 < 2 ^ 64 ∧ 16 * d + 16 < 2 ^ 64 := by omega_using [hd]

theorem withCacheMain_correct (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p)
    (σ : State) (hpre : (signWithRowsContract p (abi.withConsts signRootConsts) 112).pre σ) :
    ∃ tr t, Exec isa (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain v.callee (primsWith v.callee) p) σ tr t ∧
      abiPreserved σ t ∧ (signWithRowsContract p (abi.withConsts signRootConsts) 112).post σ t := by
  obtain ⟨pre, hwd, -, -⟩ := shared_sign_input hp hpre
  have hst : 112 ≤ σ.sp.toNat := pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain hd := common_frame_bounds (core_dle v hp).le
  obtain g0 := sign_frame_guards (s := σ) hst hwd (offset := 0) (by decide) rfl (by simp)
  obtain g1 := sign_frame_guards (s := pushState .x21 σ) hst hwd (offset := 16) (by decide) rfl rfl
  obtain main : WP isa (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain v.callee (primsWith v.callee) p) σ
      fun t => abiPreserved σ t ∧ (signWithRowsContract p (abi.withConsts signRootConsts) 112).post σ t := by
    unfold Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain
    refine WP.saving g0.1 g0.2 ?_ (by
      simpa only [Impl.StackScratch.AArch64.saving, Code.aarch64Depth, Instr.frameUnits, Nat.zero_max, Nat.max_zero] using hd.1)
    refine WP.saving g1.1 g1.2 ?_ (by
      simpa only [Impl.StackScratch.AArch64.saving, Code.aarch64Depth, Instr.frameUnits, Nat.zero_max, Nat.max_zero] using hd.2)
    refine WP.seq (WP.mono_syms (metadata_setup (signInner σ)) fun s ⟨hs, h21, h22⟩ hy => ?_)
    obtain ⟨hcore, roots, cache, hkey, hmu, hrnd, e3⟩ :=
      setup_sign_inputs hp hpre hs h21 h22 hy
    obtain ⟨tr, t, he, habi, hpost⟩ := core_correct v hp s hcore roots cache.1 cache.2.1 cache.2.2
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
      sig_post [signWithRowsContract, signWithRowsSig, signSig, abi, argRegs, Abi.withConsts]
      simpa [skOf, muOf, rndOf, State.write] using hpost
  obtain ⟨tr, t, he, habi, hpost⟩ := main
  exact ⟨tr, t, he, habi, hpost⟩

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignInitTiming -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Sign
variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

theorem initialization_tr {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : Ok3 p) {E : State → State → Prop} :
    RelCT isa (RootRS p S E fun σ s => IM p S σ s ∧ StaticRoots S s)
      (Impl.MlDsa.AArch64.PreparedKey.Sign.initialization keccak.callee p)
      (RootRS p S E (LazyIK p S)) := by
  unfold Impl.MlDsa.AArch64.PreparedKey.Sign.initialization
  exact RelCT.seq (RelCT.mono (secretTables_tr (dChk_ok hp))
    (fun _ _ h => ⟨h.1.mono (fun _ _ e => e) fun _ _ h => ⟨h.1, h.2, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, h.2⟩) (fun _ _ h => h))
    (lazySeed_tr hP hp)

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignRestTiming -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Sign

theorem selectedLoop_tr (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p) :
    RelCT isa (RootRS p 80 (LeakEq p 0) (LazyIK p 80))
      (selectedLoop v p) (LazyOX p 80) := by
  unfold selectedLoop
  split
  · exact Three.signLoop_tr (prims_okWith (keccak := v)) hp
  split
  · rename_i hpair
    simp only [Bool.and_eq_true] at hpair
    obtain hk : p.k ≠ 4 := bne_iff_ne.mp hpair.2
    obtain hp' : p = mlDsa65 ∨ p = mlDsa87 := by
      rcases hp with h44 | h65 | h87
      · subst p; exact absurd rfl hk
      · exact .inl h65
      · exact .inr h87
    exact Cached.signLoop_tr (prims_okWith (keccak := v)) hp'
  · exact selectedPairedSignLoop_tr v hp

theorem afterInitialization_tr (v : VG.Proof.Sha3.AArch64.Permutation)
    {p : Params} (hp : Ok3 p) :
    RelCT isa (RootRS p 80 (LeakEq p 0) (LazyIK p 80))
      (.seq (selectedLoop v p) (ifOk (Optimized.output (primsWith v.callee) p)))
      (RootRS p 80 (LeakEq p 0) (FS p 80)) := by
  refine liftRootR (fun _ _ _ h => afterInitialization_ok v hp h) ?_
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

theorem rest_tr (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p) :
    RelCT isa (RootRS p 80 (LeakEq p 0) fun σ s => IM p 80 σ s ∧ StaticRoots 80 s)
      (.seq (Impl.MlDsa.AArch64.PreparedKey.Sign.initialization v.callee p)
        (.seq (selectedLoop v p) (ifOk (Optimized.output (primsWith v.callee) p))))
      (RootRS p 80 (LeakEq p 0) (FS p 80)) :=
  RelCT.seq (initialization_tr (keccak := v) (prims_okWith (keccak := v)) hp) (afterInitialization_tr v hp)

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignPrefixTiming -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Sign

def CachedCorePre (p : Params) (s : State) : Prop :=
  (signK p 80).pre s ∧ StaticRoots 80 s ∧
    (s.gpr .x22 ≠ 0 → SecretCache p 80 s s) ∧ s.gpr .x21 = s.gpr .x5 ∧ s.gpr .x22 = s.gpr .x6

def CachedCorePub (p : Params) (x y : State) : Prop :=
  (signK p 80).pub x y ∧ RootSymbolsEq x y ∧ SameIn [.x21, .x22] x y

def CachedProRel (p : Params) (x y : State) : Prop :=
  RR p 80 (fun σ s => (RootedSt p 80 σ s ∧ s.gpr .x24 = 1) ∧
    (s.gpr .x22 ≠ 0 → SecretCache p 80 σ s) ∧ s.gpr .x21 = σ.gpr .x5 ∧ s.gpr .x22 = σ.gpr .x6) RootSymbolsEq x y ∧ SameIn [.x21, .x22] x y

def CachedRARel (p : Params) (x y : State) : Prop :=
  RR p 80 (fun σ s => MA p 80 σ s ∧ StaticRoots 80 s)
    (fun x y => x.gpr .x24 = y.gpr .x24 ∧ RootSymbolsEq x y) x y

theorem cachedPro_tr {p : Params} (hp : Ok3 p) :
    RelCT isa (fun x y => CachedCorePre p x ∧ CachedCorePre p y ∧ CachedCorePub p x y)
      (.block pro) (CachedProRel p) := by
  intro x y tx ty x' y' ⟨hx, hy, pub⟩ ex ey
  obtain trace := lazyPro_tr hp _ _ _ _ _ _
    ⟨hx.1, hy.1, pub.1, hx.2.1, hy.2.1, pub.2.1⟩ ex ey
  obtain wx := WP.optionalCache (rooted_prologue hp hx.1 hx.2.1) hx.2.2.1 (Nat.zero_le _) (by decide)
    (fun t ht => ht.1.1.top.cs .x21 (by decide))
    (fun t ht => ht.1.1.top.cs .x22 (by decide))
  obtain wy := WP.optionalCache (rooted_prologue hp hy.1 hy.2.1) hy.2.2.1 (Nat.zero_le _) (by decide)
    (fun t ht => ht.1.1.top.cs .x21 (by decide))
    (fun t ht => ht.1.1.top.cs .x22 (by decide))
  obtain ⟨_, u, eu, hu⟩ := wx
  obtain ⟨_, v, ev, hv⟩ := wy
  obtain ⟨_, rfl⟩ := Exec.det ex eu
  obtain ⟨_, rfl⟩ := Exec.det ey ev
  refine ⟨trace.1, ⟨⟨x, y, hx.1, hy.1, pub.1,
    ⟨hu.1, hu.2, (hu.1.1.1.top.cs .x21 (by decide)).trans hx.2.2.2.1, (hu.1.1.1.top.cs .x22 (by decide)).trans hx.2.2.2.2⟩,
    ⟨hv.1, hv.2, (hv.1.1.1.top.cs .x21 (by decide)).trans hy.2.2.2.1, (hv.1.1.1.top.cs .x22 (by decide)).trans hy.2.2.2.2⟩⟩, trace.2.2⟩, ?_⟩
  refine ⟨fun r hr => ?_, by rw [hu.1.1.1.top.sp, hv.1.1.1.top.sp, pub.2.2.2]⟩
  obtain hk : r ∈ untouched := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  rw [hu.1.1.1.top.cs r hk, hv.1.1.1.top.cs r hk, pub.2.2.1 r hr]

theorem cachedExpansion_tr (v : VG.Proof.Sha3.AArch64.Permutation)
    {p : Params} (hp : Ok3 p) :
    RelCT isa (CachedProRel p) (Impl.MlDsa.AArch64.PreparedKey.Sign.matrix (primsWith v.callee) p)
      (CachedRARel p) := by
  intro x y tx ty x' y' h ex ey
  obtain ⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, re⟩ := h.1
  have h22 : x.gpr .x22 = y.gpr .x22 := h.2.1 .x22 (by simp)
  obtain ⟨_, u, eu, hu⟩ := matrix_ok (prims_okWith (keccak := v)) hp hx.1.1.1 hx.1.1.2 hx.1.2 hx.2.2.1 hx.2.2.2 hx.2.1
  obtain ⟨_, w, ew, hw⟩ := matrix_ok (prims_okWith (keccak := v)) hp hy.1.1.1 hy.1.1.2 hy.1.2 hy.2.2.1 hy.2.2.2 hy.2.1
  obtain ⟨_, rfl⟩ := Exec.det ex eu
  obtain ⟨_, rfl⟩ := Exec.det ey ew
  have trace : tx = ty ∧ x'.gpr .x24 = y'.gpr .x24 := by
    have hq : RelCT isa (CachedProRel p) (Impl.MlDsa.AArch64.PreparedKey.Sign.matrix (primsWith v.callee) p)
        fun x y => x.gpr .x24 = y.gpr .x24 := by
      unfold Impl.MlDsa.AArch64.PreparedKey.Sign.matrix
      refine RelCT.ite (fun x y h => ?_) ?_ ?_
      · change some (x.gpr .x22 != 0) = some (y.gpr .x22 != 0)
        rw [h.2.1 .x22 (by simp)]
      · refine RelCT.mono nil_tr (fun _ _ h => h) fun x y h => ?_
        obtain ⟨_, _, _, _, _, hx, hy⟩ := h.1.1.1
        rw [hx.1.2, hy.1.2]
      · refine RelCT.mono (lazyExpand_tr (prims_okWith (keccak := v)) hp) ?_ (fun _ _ h => h.1.2)
        rintro x y ⟨⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, hs⟩, _⟩, hf⟩
        have h0 : σ.gpr .x6 = 0 := by rw [← hx.2.2.2]; exact bne_eq_false_iff_eq.mp (Option.some.inj hf)
        exact ⟨⟨σ, τ, ps, pt, pub, ⟨hx.1.1, hx.1.2, h0⟩, ⟨hy.1.1, hy.1.2, pub.2.2.2.2.2.2.1.2 ▸ h0⟩⟩, hs⟩
    exact hq _ _ _ _ _ _ h ex ey
  refine ⟨trace.1, ⟨σ, τ, ps, pt, pub, hu, hw⟩, trace.2, ?_⟩
  simpa only [RootSymbolsEq, VG.AArch64.Exec.syms ex, VG.AArch64.Exec.syms ey] using re

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignCoreTiming -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Sign

theorem core_ct (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p) :
    ConstantTime isa (CachedCorePre p) (CachedCorePub p)
      (Impl.MlDsa.AArch64.PreparedKey.Sign.core v.callee (primsWith v.callee) p) := by
  obtain trace : RelCT isa
      (fun x y => CachedCorePre p x ∧ CachedCorePre p y ∧ CachedCorePub p x y)
      (Impl.MlDsa.AArch64.PreparedKey.Sign.core v.callee (primsWith v.callee) p)
      (fun _ _ => True) := by
    change RelCT isa _ (.seq (.block pro) (.seq (Impl.MlDsa.AArch64.PreparedKey.Sign.matrix (primsWith v.callee) p)
      (.seq (ifOk (.seq
        (Impl.MlDsa.AArch64.PreparedKey.Sign.initialization v.callee p)
        (.seq (selectedLoop v p) (ifOk (Optimized.output (primsWith v.callee) p)))))
        (.block epi)))) _
    refine RelCT.seq (cachedPro_tr hp) (RelCT.seq (cachedExpansion_tr v hp) ?_)
    refine RelCT.seq (R := LRel 80 (sgR p) (sgW p)) ?_
      (lrel_tr (fun _ _ h => h) (by taint_decide))
    unfold ifOk
    refine ifOkElse_tr (P := CachedRARel p)
      (fun _ _ h => by rw [h.2.1])
      (RelCT.mono (rest_tr v hp) ?_ (fun _ _ h => h.1.lrel (fun _ _ h => h.st)))
      (RelCT.mono nil_tr (fun _ _ h => h) ?_)
    · rintro x y ⟨⟨⟨σ, τ, ps, pt, pub, hx, hy⟩, eq, re⟩, hne⟩
      obtain ex := x24_one hx.1.r01 hne
      obtain ey : y.gpr .x24 = 1 := eq ▸ ex
      obtain ⟨ox, fx⟩ := hx.1.ok ex
      obtain ⟨oy, fy⟩ := hy.1.ok ey
      exact ⟨⟨σ, τ, ps, pt, pub, pub_leq pub (expandA_max ox) (expandA_max oy),
        ⟨⟨hx.1.st, ox, hx.1.x21, hx.1.x22, fx⟩, hx.2⟩, ⟨⟨hy.1.st, oy, hy.1.x21, hy.1.x22, fy⟩, hy.2⟩⟩, re⟩
    · intro _ _ h
      exact RR.lrel (fun _ _ h => h.1.st) h.1
  intro x y tx ty x' y' hx hy pub ex ey
  exact (trace _ _ _ _ _ _ ⟨hx, hy, pub⟩ ex ey).1

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignKernel -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign

def cachedCoreK (p : Params) : Contract isa where
  pre := CachedCorePre p
  post := (signK p 80).post
  pub := CachedCorePub p

theorem cachedCore_correct (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p)
    (s : State) (h : (cachedCoreK p).pre s) :
    ∃ tr t, Exec isa (Impl.MlDsa.AArch64.PreparedKey.Sign.core v.callee (primsWith v.callee) p)
      s tr t ∧ abiPreserved s t ∧ (cachedCoreK p).post s t :=
  core_correct v hp s h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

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
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign

/-- The bounds that `entry_local` leaves, which need the polynomials' degree. -/
local macro "bounds" : tactic => `(tactic| (
  have hn : Spec.MlDsa.n = 256 := rfl
  first
  | omega
  | (have hq := rowIdx_lt (by assumption) (Nat.succ_pos _)
     simp only [show ∀ x, 4 * Spec.MlDsa.n * x = 1024 * x from fun _ => rfl,
       Impl.MlDsa.AArch64.PreparedKey.rowBytes, Nat.add_zero] at *
     have hn : Spec.MlDsa.n = 256 := rfl
     omega)
  | (have hq := rowIdx_lt (by assumption) (Nat.succ_lt_succ (by assumption))
     simp only [show ∀ x, 4 * Spec.MlDsa.n * x = 1024 * x from fun _ => rfl,
       Impl.MlDsa.AArch64.PreparedKey.rowBytes, Nat.add_assoc, Nat.succ_eq_add_one] at *
     have hn : Spec.MlDsa.n = 256 := rfl
     omega)))

theorem signWithRows_local (p : Params) (A : Abi isa) :
    LocalContract A (signWithRowsSig p) fun n => signWithRowsContract p A n := by
  entry_local [signWithRowsSig, signSig]
  all_goals bounds

theorem verifyWithRows_local (p : Params) (A : Abi isa) :
    LocalContract A (verifyWithRowsSig p) fun n => verifyWithRowsContract p A n := by
  entry_local [verifyWithRowsSig, verifySig]
  all_goals bounds

def PushRel (r : Reg) (P : State → State → Prop) (a b : State) : Prop :=
  ∃ x y, P x y ∧ a = pushed r x ∧ b = pushed r y

theorem frame_tr {r : Reg} {body : Prog isa} {P R : State → State → Prop}
    (hsp : ∀ x y, P x y → x.sp = y.sp) (hbody : RelCT isa (PushRel r P) body R) :
    RelCT isa P (Impl.StackScratch.AArch64.saving r body) fun _ _ => True :=
  RelCT.saving hsp hbody

theorem pushRel_sp {r : Reg} {P : State → State → Prop}
    (hsp : ∀ x y, P x y → x.sp = y.sp) : ∀ x y, PushRel r P x y → x.sp = y.sp := by
  rintro _ _ ⟨x, y, h, rfl, rfl⟩
  exact congrArg (· - 16) (hsp x y h)

theorem push_wr_cover (r : Reg) (s : State) : Covers s.wr (pushed r s).wr :=
  Covers.of_mem fun _ hr => List.mem_cons_of_mem _ hr

def signPushed (s : State) : State := pushed .x22 (pushed .x21 s)

theorem signPushed_wr_cover (s : State) : Covers s.wr (signPushed s).wr :=
  (push_wr_cover .x21 s).trans (push_wr_cover .x22 (pushed .x21 s))

theorem sign_setup_narrow {σ s : State}
    (h : VG.Proof.MlKem.AArch64.Only [.x21, .x22] (signPushed σ) s) :
    VG.Proof.MlKem.AArch64.Only [.x21, .x22] (signInner σ) (s.withRegions σ.rd σ.wr) :=
  ⟨h.gpr, h.mem, rfl, rfl, h.sp, h.vcs⟩

def SharedSignRel (p : Params) (x y : State) : Prop :=
  (signWithRowsContract p (abi.withConsts signRootConsts) 112).pre x ∧
  (signWithRowsContract p (abi.withConsts signRootConsts) 112).pre y ∧
  (signWithRowsContract p (abi.withConsts signRootConsts) 112).pub x y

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
  sig_pub [signWithRowsContract, signWithRowsSig, signSig, abi, argRegs,
    Abi.withConsts, signRootConsts_eq] at pub
  obtain ⟨hsp, hf, hi, hb, h0, h1, h2, h3, h4, h5, h6⟩ := pub
  obtain esp : x.sp = y.sp := by
    rw [hx.sp, hy.sp]
    change (σ.sp - 16) - 16 = (τ.sp - 16) - 16
    rw [hsp]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, esp,
      ⟨(hx.get .x5).trans (h5.trans (hy.get .x5).symm), (hx.get .x6).trans (h6.trans (hy.get .x6).symm)⟩, ?_⟩
    · exact (hx.get .x0).trans (h0.trans (hy.get .x0).symm)
    · exact (hx.get .x1).trans (h1.trans (hy.get .x1).symm)
    · exact (hx.get .x2).trans (h2.trans (hy.get .x2).symm)
    · exact (hx.get .x3).trans (h3.trans (hy.get .x3).symm)
    · exact (hx.get .x4).trans (h4.trans (hy.get .x4).symm)
    · change signLeak p (skOf p _) (muOf _) (rndOf _) = signLeak p (skOf p _) (muOf _) (rndOf _)
      rw [nx.2.2.2.1, nx.2.2.2.2.1, nx.2.2.2.2.2.1, ny.2.2.2.1, ny.2.2.2.2.1, ny.2.2.2.2.2.1]
      exact hb
  · simpa only [RootSymbolsEq, State.withRegions, xs, ys] using And.intro hf hi
  · refine ⟨fun r hr => ?_, esp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact x21.trans (h5.trans y21.symm)
    · exact x22.trans (h6.trans y22.symm)

theorem withCacheMain_ct (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p) :
    ConstantTime isa (signWithRowsContract p (abi.withConsts signRootConsts) 112).pre
      (signWithRowsContract p (abi.withConsts signRootConsts) 112).pub
      (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain v.callee (primsWith v.callee) p) := by
  obtain hs : ∀ x y, SharedSignRel p x y → x.sp = y.sp := by
    intro x y h
    have pub := h.2.2
    sig_pub [signWithRowsContract, signWithRowsSig, signSig, abi, argRegs,
      Abi.withConsts, signRootConsts_eq] at pub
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
        sig_pub [signWithRowsContract, signWithRowsSig, signSig, abi, argRegs,
          Abi.withConsts, signRootConsts_eq] at pub
        obtain ⟨hsp, _, _, _, _, _, _, _, _, h5, h6⟩ := pub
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
          ⟨nx.1, nx.2.1, nx.2.2.1⟩
        obtain py : (cachedCoreK p).pre (y.withRegions τ.rd τ.wr) :=
          ⟨ny.1, ny.2.1, ny.2.2.1⟩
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
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Optimized

def sharedSignSatWith (p : Params) (m : Mem) : State :=
  { optimizedSignSatWith p m with
    rd := (signSat p).rd ++ [⟨0, 0⟩] ++ (optimizedSignSatWith p m).rd.drop 3 }

theorem sharedSignSatWith_pre (p : Params) (hp : Ok3 p) (m : Mem)
    {W : Nat} (hW : W = 112 ∨ W = 144)
    (hf : ∀ j < 488, m.readW (1048576 + BitVec.ofNat 64 (8 * j)) 64 =
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD j 0)
    (hi : ∀ j < 488, m.readW (1052480 + BitVec.ofNat 64 (8 * j)) 64 =
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD j 0) :
    (signWithRowsContract p (abi.withConsts signRootConsts) W).pre (sharedSignSatWith p m) := by
  obtain old := optimizedSignSatWith_pre p hp m hf hi
  have held : Abi.constsHeld m (fun name =>
      if name = "VG_MLDSA_NTT_EXPANDED" then 1048576 else 1052480) signRootConsts := old.1.2.2.1
  obtain regions : Abi.constRegions (fun name =>
      if name = "VG_MLDSA_NTT_EXPANDED" then 1048576 else 1052480) signRootConsts =
      [⟨1048576, 3904⟩, ⟨1052480, 3904⟩] := by
    rw [signRootConsts_eq]
    simp only [Abi.constRegions, List.map_cons, List.map_nil,
      TableConstants.staticNttWords_length, InverseTable.expandedWords_length]
    rfl
  rcases hp with rfl | rfl | rfl <;> rcases hW with rfl | rfl
  all_goals
    apply Sig.contract_pre_of_check (sig := signWithRowsSig _)
      (A := abi.withConsts signRootConsts) (writeArgs := true) (stack := _)
    · simp only [Sig.check, sharedSignSatWith, optimizedSignSatWith, signSat,
        signRootConsts_eq, Abi.withConsts, abi, signWithRowsSig, signSig]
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
        simp only [sharedSignSatWith, optimizedSignSatWith, signSat, abi, regions, stackBelow, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq]
        sig_and_intros
        all_goals first | rfl | exact Region.disjoint_of_sep (by decide) | decide +kernel

theorem sharedSign_sat {p : Params} (hp : Ok3 p) {W : Nat} (hW : W = 112 ∨ W = 144) :
    ∃ s, (signWithRowsContract p (abi.withConsts signRootConsts) W).pre s := by
  obtain roots := (staticRoots_entry (by decide) rfl (optimizedSign_sat hp)).2
  exact ⟨sharedSignSatWith p (optimizedSignSat p).mem,
    sharedSignSatWith_pre p hp _ hW roots.forward.held roots.inverse.held⟩

theorem withCacheMain_verified (v : VG.Proof.Sha3.AArch64.Permutation) (p : Params) (hp : Ok3 p) :
    Verified AArch64.target
      (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain v.callee (primsWith v.callee) p)
      (signWithRowsContract p (abi.withConsts signRootConsts) 112) :=
  ⟨withCacheMain_correct v hp, withCacheMain_ct v hp, sharedSign_sat hp (.inl rfl)⟩

theorem withCache_verified (v : VG.Proof.Sha3.AArch64.Permutation) (fr : Frames) (p : Params) (hp : Ok3 p) :
    Verified AArch64.target
      (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache fr v.callee (primsWith v.callee) p)
      (signWithRowsContract p (abi.withConsts signRootConsts) 144) :=
  Proof.Sha3.AArch64.Verified.framedDataL (FrameAbi.abi.withConsts _) (signWithRows_local p _) (Nat.le_of_ble_eq_true rfl) fr
    (withCacheMain_verified v p hp) (sharedSign_sat hp (.inr rfl))

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Verify

def verifyingMetadata (s : State) : State :=
  (s.write .x .x21 (s.gpr .x4)).write .x .x22 (s.gpr .x5)

theorem publicCache_metadata {p : Params} {S : Nat} {s : State} (hp : Sign.Ok3 p)
    (hlen : (s.gpr .x5).toNat = 1024 * (p.k * (p.ℓ + 1)))
    (hf : (s.gpr .x4).toNat + (s.gpr .x5).toNat ≤ 2 ^ 64)
    (hr : Covers [⟨s.gpr .x4, (s.gpr .x5).toNat⟩] (s.rd ++ s.wr))
    (hw : ∀ R ∈ s.wr, (⟨s.gpr .x4, (s.gpr .x5).toNat⟩ : Region).Disjoint R)
    (hs : (⟨s.gpr .x4, (s.gpr .x5).toNat⟩ : Region).Disjoint (below s.sp S))
    (hv : MatrixRows p (pkDecode p (vPk p s)).1 (preparedPublicPolys p (vPk p s)) s.mem (s.gpr .x4)) :
    PublicCache p S s (verifyingMetadata s) := by
  rw [MatrixKey.rho_public] at hv
  obtain ⟨hA, hv⟩ := rows_values hv
  refine ⟨hA, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hp with rfl | rfl | rfl <;> decide
  · simpa [verifyingMetadata, State.write, hlen] using hf
  · simpa [verifyingMetadata, State.write, hlen] using hr
  · simpa [verifyingMetadata, State.write, hlen] using hw
  · simpa [verifyingMetadata, State.write, hlen] using hs
  · intro i hi
    have hpoly := (rowF_ext (fun r hr => MatrixKey.public_poly p (vPk p s) hr) hi) ▸ hv i hi
    simpa [verifyingMetadata, State.write, pa, n, Verify.vRho] using hpoly

theorem shared_verify_optimized_input {p : Params} (hp : Sign.Ok3 p) {s : State}
    (h : (verifyWithRowsContract p (abi.withConsts Sign.signRootConsts) 112).pre s) :
    vPre p 112 s ∧ Sign.StaticRoots 112 s ∧
      (s.gpr .x5 ≠ 0 → PublicCache p 112 s (verifyingMetadata s)) := by
  sig_pre [verifyWithRowsContract, verifyWithRowsSig, verifySig, abi, VG.AArch64.argRegs,
    Abi.withConsts, Sign.signRootConsts_eq, Abi.constRegions, Abi.constsHeld,
    VG.Proof.MlDsa.AArch64.Optimized.TableConstants.staticNttWords_length,
    VG.Proof.MlDsa.AArch64.Optimized.InverseTable.expandedWords_length, stackBelow] at h
  obtain ⟨hsp, hd, hf, hi, hff, hfw, hfs, hif, hiw, his, hfa, hia, ht, hwr,
    d1, d2, d3, dc, k1, k2, k3, k4, kc, n1, n2, n3, n4, nc, hcache⟩ := h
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
    change (s.gpr .x5).toNat = 1024 * (p.k * (p.ℓ + 1)) at hlen
    apply publicCache_metadata hp hlen nc ?_ ?_ kc.symm hv
    · apply Covers.one
      exact ⟨⟨s.gpr .x4, (s.gpr .x5).toNat⟩,
        List.mem_append_left _ (by rw [hrd]; simp), Region.contains_self _ _⟩
    · intro R hR
      rw [hwr] at hR
      obtain rfl := List.mem_singleton.mp hR
      exact dc.symm

theorem shared_verify_input {p : Params} (hp : Sign.Ok3 p)
    {s : State} (h : (verifyWithRowsContract p (Verify.OptimizedSelected.selectedAbi) 112).pre s) :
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
    {σ s : State} (hpre : (verifyWithRowsContract p (Verify.OptimizedSelected.selectedAbi) 112).pre σ)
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
    simpa only [PublicCache, hpk] using hc'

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
    (σ : State) (hpre : (verifyWithRowsContract p (Verify.OptimizedSelected.selectedAbi) 112).pre σ) :
    ∃ tr t, Exec isa (Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain v.callee
      (VG.Impl.MlDsa.AArch64.KeyGen.primsWith v.callee) p) σ tr t ∧ abiPreserved σ t ∧
      (verifyWithRowsContract p (Verify.OptimizedSelected.selectedAbi) 112).post σ t := by
  obtain pre := (shared_verify_input hp hpre).1
  obtain hd := common_frame_bounds (verify_core_dle v p).le
  obtain g0 := verify_frame_guards (s := σ) pre (offset := 0) (by decide) rfl (by simp)
  obtain g1 := verify_frame_guards (s := pushState .x21 σ) pre (offset := 16) (by decide) rfl rfl
  obtain main : WP isa (Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain v.callee
      (VG.Impl.MlDsa.AArch64.KeyGen.primsWith v.callee) p) σ
      fun t => abiPreserved σ t ∧ (verifyWithRowsContract p (Verify.OptimizedSelected.selectedAbi) 112).post σ t := by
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
      sig_post [verifyWithRowsContract, verifyWithRowsSig, verifySig, abi, VG.AArch64.argRegs,
        Abi.withConsts, Sign.signRootConsts_eq]
      simpa [vPk, vMu, vSig, State.write] using hpost
  obtain ⟨tr, t, he, habi, hpost⟩ := main
  exact ⟨tr, t, he, habi, hpost⟩

theorem shared_verify_pub {p : Params} {x y : State}
    (h : (verifyWithRowsContract p (Verify.OptimizedSelected.selectedAbi) 112).pub x y) :
    vPub p 112 x y ∧ (x.gpr .x4 = y.gpr .x4 ∧ x.gpr .x5 = y.gpr .x5) ∧ Sign.RootSymbolsEq x y := by
  have hab : Verify.OptimizedSelected.selectedAbi = abi.withConsts Sign.signRootConsts := rfl
  rw [hab] at h
  sig_pub_keep [verifyWithRowsContract, verifyWithRowsSig, verifySig, abi, VG.AArch64.argRegs,
    Abi.withConsts, Sign.signRootConsts_eq] at h
  obtain ⟨hsp, hd, hf, hi, hb, h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ⟨h4, h5⟩, ⟨hf, hi⟩⟩
  sig_pub [vPub, verifyContract, verifySig, abi, VG.AArch64.argRegs]
  exact ⟨hsp, hd, hb, h0, h1, h2, h3⟩

def SharedVerifyRel (p : Params) (x y : State) : Prop :=
  (verifyWithRowsContract p (Verify.OptimizedSelected.selectedAbi) 112).pre x ∧
  (verifyWithRowsContract p (Verify.OptimizedSelected.selectedAbi) 112).pre y ∧
  (verifyWithRowsContract p (Verify.OptimizedSelected.selectedAbi) 112).pub x y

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
    ConstantTime isa (verifyWithRowsContract p (Verify.OptimizedSelected.selectedAbi) 112).pre
      (verifyWithRowsContract p (Verify.OptimizedSelected.selectedAbi) 112).pub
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
    {W : Nat} (hW : W = 112 ∨ W = 144)
    (hf : ∀ j < 488, m.readW (1048576 + BitVec.ofNat 64 (8 * j)) 64 =
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD j 0)
    (hi : ∀ j < 488, m.readW (1052480 + BitVec.ofNat 64 (8 * j)) 64 =
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD j 0) :
    (verifyWithRowsContract p (abi.withConsts Sign.signRootConsts) W).pre (sharedVerifySatWith p m) := by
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
    apply Sig.contract_pre_of_check (sig := verifyWithRowsSig _)
      (A := abi.withConsts Sign.signRootConsts) (writeArgs := true) (stack := _)
    · simp only [Sig.check, sharedVerifySatWith, Verify.Optimized.verifySatWith, Verify.Optimized.baseSat,
        Sign.signRootConsts_eq, Abi.withConsts, abi, verifyWithRowsSig, verifySig]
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

theorem shared_verify_sat {p : Params} (hp : Sign.Ok3 p) {W : Nat} (hW : W = 112 ∨ W = 144) :
    ∃ s, (verifyWithRowsContract p (Verify.OptimizedSelected.selectedAbi) W).pre s := by
  have hab : Verify.OptimizedSelected.selectedAbi = abi.withConsts Sign.signRootConsts := rfl
  rw [hab]
  obtain roots := (Sign.staticRoots_entry (by decide) rfl (Sign.optimizedSign_sat hp)).2
  exact ⟨sharedVerifySatWith p (Sign.optimizedSignSat p).mem,
    sharedVerifySatWith_pre p hp _ hW roots.forward.held roots.inverse.held⟩

theorem verify_withCacheMain_verified (v : VG.Proof.Sha3.AArch64.Permutation) (p : Params) (hp : Sign.Ok3 p) :
    Verified AArch64.target (Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain v.callee
      (VG.Impl.MlDsa.AArch64.KeyGen.primsWith v.callee) p)
      (verifyWithRowsContract p (Verify.OptimizedSelected.selectedAbi) 112) :=
  ⟨verify_withCacheMain_correct v hp, verify_withCacheMain_ct v hp, shared_verify_sat hp (.inl rfl)⟩

theorem verify_withCache_verified (v : VG.Proof.Sha3.AArch64.Permutation) (fr : Frames) (p : Params) (hp : Sign.Ok3 p) :
    Verified AArch64.target (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache fr v.callee
      (VG.Impl.MlDsa.AArch64.KeyGen.primsWith v.callee) p)
      (verifyWithRowsContract p (Verify.OptimizedSelected.selectedAbi) 144) :=
  Proof.Sha3.AArch64.Verified.framedDataL (FrameAbi.abi.withConsts _) (verifyWithRows_local p _) (Nat.le_of_ble_eq_true rfl) fr
    (verify_withCacheMain_verified v p hp) (shared_verify_sat hp (.inr rfl))

end VG.Proof.MlDsa.AArch64.PreparedKey
