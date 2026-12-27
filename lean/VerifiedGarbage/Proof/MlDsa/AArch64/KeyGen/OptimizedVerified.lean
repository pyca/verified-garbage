module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Common
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.Optimized
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedDot
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedNtt
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedPrims
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedRest
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedRow
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.MatrixMask
public import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Lay
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.RestRow
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp3
public import VerifiedGarbage.Proof.MlDsa.AArch64.Message.Depth
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BallResident
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.DotCallTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Representation
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejLit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRoots
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRootsEntry
public import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Samp
public import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
public import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Lit
public import VerifiedGarbage.Proof.Sha3.AArch64.Variant
public import VerifiedGarbage.Spec.MlDsa
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Blocks
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Call3
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Inst
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.OptimizedSat
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.OptimizedSecrets
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.EtaParse
import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.Copy
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseSpecPre
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTableWords
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MaskThree
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MatrixMask
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttCallTiming
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejTwo
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttOutVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TableWords
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.LazyInv
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCalls
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRootsExecution
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly
import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.AArch64.Instances
import VerifiedGarbage.Proof.Sha3.AArch64.Sums
import VerifiedGarbage.Proof.MlKem.AArch64.HashProof
import VerifiedGarbage.Proof.Framework.AArch64.InterleavePairs
import VerifiedGarbage.TCB.Axioms
import all Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp3
meta import Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.MlDsa.DecideAt
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Inst
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
meta import VerifiedGarbage.TCB.Axioms
meta import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.RestRow
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Representation
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.LazyInv
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BallResident
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejLit

/-! ## MlDsa.AArch64.KeyGen.OptimizedPrims -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen.Optimized
variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

theorem primitives_ok : PrimsOk (primitives keccak.callee) 80 :=
  prims_okWith (keccak := keccak)

end VG.Proof.MlDsa.AArch64.KeyGen.Optimized

end

/-! ## MlDsa.AArch64.KeyGen.OptimizedDepth -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen
open VG.Impl.MlDsa.AArch64.KeyGen.Optimized
open VG.Proof.MlDsa.AArch64.Message
variable (v : Proof.Sha3.AArch64.Permutation)

theorem row_dle {p : Spec.MlDsa.Params}
    (hp : p=Spec.MlDsa.mlDsa44∨p=Spec.MlDsa.mlDsa65∨p=Spec.MlDsa.mlDsa87) (r i : Nat) :
    DLe 5 (Impl.MlDsa.AArch64.KeyGen.Optimized.row p r i) := by
  have hr : DLe 5 Impl.MlDsa.AArch64.Optimized.RowPack.code := ⟨by decide +kernel, by lit_decide⟩
  have hd : DLe 5 (Impl.MlDsa.AArch64.Optimized.DotInverse.staticCode p.ℓ) := by
    rcases hp with rfl|rfl|rfl <;> exact ⟨by decide +kernel, by lit_decide⟩
  dle_tac

theorem prefix_dle {p : Spec.MlDsa.Params} (he : p.η=2∨p.η=4) : DLe 5 (prefixWith v.callee p) := by
  obtain ⟨ha,hp,hs⟩ := keccak_dle v
  have hm := DLe.of_fd (VG.Proof.MlDsa.AArch64.Optimized.MaskThree.callee 64 (by decide) v.callee.pairedSha3).fd
    (VG.Proof.MlDsa.AArch64.Optimized.MaskThree.callee 64 (by decide) v.callee.pairedSha3).nd
  have hb := DLe.of_fd (VG.Proof.MlDsa.AArch64.Optimized.EtaParse.callee 16).fd
    (VG.Proof.MlDsa.AArch64.Optimized.EtaParse.callee 16).nd
  have hk := DLe.of_fd (VG.Proof.MlDsa.AArch64.Optimized.EtaPack.callee he 16).fd
    (VG.Proof.MlDsa.AArch64.Optimized.EtaPack.callee he 16).nd
  unfold prefixWith secretsWith secretGroup secretTry
  dle_tac

theorem expA3_dle (p : Spec.MlDsa.Params) (r e : Nat) : DLe 5 (expA3 (primitives v.callee) p r e) := by
  have C := primitives_ok (keccak := v)
  have h3 := DLe.of_fd C.rej3.fd C.rej3.nd
  unfold expA3
  dle_tac

theorem expA2_dle (p : Spec.MlDsa.Params) (r e d n : Nat) : DLe 5 (expA2 (primitives v.callee) p r e d n) := by
  have C := primitives_ok (keccak := v)
  have h2 := DLe.of_fd C.rej2.fd C.rej2.nd
  unfold expA2
  dle_tac

theorem trHash_dle (p : Spec.MlDsa.Params) : DLe 5 (trHashWith v.callee p) := by
  obtain ⟨ha,hp,hs⟩ := keccak_dle v
  unfold trHashWith
  dle_tac

end VG.Proof.MlDsa.AArch64.KeyGen.Optimized

end

/-! ## MlDsa.AArch64.KeyGen.OptimizedEntry -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign (StaticRoots signRootConsts signRootConsts_eq)
open VG.Proof.MlDsa.AArch64.Optimized

/-- The optimized key generator uses the same immutable transform tables as
signing. Its ordinary buffer and leakage contract is unchanged. -/
theorem staticRoots_entry {p : Params} {S : Nat} {s : State}
    (hS : 0<S) (h : (keyGenContract p (abi.withConsts signRootConsts) S).pre s) :
    kgPre p S s ∧ StaticRoots S s := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hS)
  sig_pre [keyGenContract,keyGenSig,abi,argRegs,Abi.withConsts,signRootConsts_eq,
    nttConsts_eq,Inverse.inverseConsts_eq,Abi.constRegions,Abi.constsHeld,
    TableConstants.staticNttWords_length,InverseTable.expandedWords_length,stackBelow] at h
  obtain ⟨hsp,hd,hf,hi,hff,hfw,hfs,hif,hiw,his,hfa,hia,ht,hw,d1,d2,d3,d4,d5,d6,
    k1,k2,k3,k4,n1,n2,n3,n4⟩ := h
  have hrd : s.rd=[⟨s.gpr .x0,32⟩] ++
      [⟨s.syms "VG_MLDSA_NTT_EXPANDED",3904⟩,⟨s.syms "VG_MLDSA_INV_FOLDED",3904⟩] := by
    rw [← List.take_append_drop (s.rd.length-2) s.rd,ht,hd]
  refine ⟨⟨?_,by rw [hrd]; simp⟩,⟨⟨hf,hff,?_,hfw,hfs,hfa⟩,⟨hi,hif,?_,hiw,his,hia⟩⟩⟩
  · sig_pre [keyGenContract,keyGenSig,abi,argRegs,stackBelow]
    exact ⟨hsp,hw,d1,d2,d3,d4,d5,d6,k1,k2,k3,k4,n1,n2,n3,n4⟩
  · apply Covers.one
    refine ⟨⟨s.syms "VG_MLDSA_NTT_EXPANDED",3904⟩,?_,Region.contains_self _ _⟩
    rw [hrd]; simp
  · apply Covers.one
    refine ⟨⟨s.syms "VG_MLDSA_INV_FOLDED",3904⟩,?_,Region.contains_self _ _⟩
    rw [hrd]; simp

end VG.Proof.MlDsa.AArch64.KeyGen.Optimized

end

/-! ### `MlDsa.AArch64.KeyGen.OptimizedTimingBase`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64
open VG.Spec.MlDsa (Params)

/-- Immutable table addresses are public, while every polynomial value keeps
its original secrecy classification. -/
def TableEq (x y : State) : Prop :=
  x.syms "VG_MLDSA_NTT_EXPANDED"=y.syms "VG_MLDSA_NTT_EXPANDED" ∧
  x.syms "VG_MLDSA_INV_FOLDED"=y.syms "VG_MLDSA_INV_FOLDED"

def RootPair (p : Params) (S : Nat) (I : State → State → Prop) (x y : State) : Prop :=
  R p S (fun σ s => I σ s ∧ Sign.StaticRoots S s) x y ∧ TableEq x y

/-- Lift functional progress into the timing invariant without revealing any
additional input value. Symbol maps are preserved by execution semantics. -/
theorem rootPair_progress {p : Params} {S : Nat} {I J : State → State → Prop} {c : Prog isa}
    (hw : ∀σ s,kgPre p S σ → I σ s → Sign.StaticRoots S s →
      WP isa c s fun t => J σ t ∧ Sign.StaticRoots S t)
    (ht : RelCT isa (RootPair p S I) c fun _ _ => True) :
    RelCT isa (RootPair p S I) c (RootPair p S J) := by
  intro x y tx ty u v hr ex ey
  obtain ⟨he,_⟩ := ht _ _ _ _ _ _ hr ex ey
  obtain ⟨⟨σ,τ,hσ,hτ,pub,ix,iy⟩,et⟩ := hr
  obtain ⟨_,u',eu,ju⟩ := hw σ x hσ ix.1 ix.2
  obtain ⟨_,v',ev,jv⟩ := hw τ y hτ iy.1 iy.2
  obtain ⟨_,rfl⟩ := Exec.det ex eu
  obtain ⟨_,rfl⟩ := Exec.det ey ev
  refine ⟨he,⟨σ,τ,hσ,hτ,pub,ju,jv⟩,?_⟩
  simpa only [TableEq,VG.AArch64.Exec.syms eu,VG.AArch64.Exec.syms ev] using et

theorem rootPair_mono {p : Params} {S : Nat} {I J : State→State→Prop}
    (h : ∀σ s,I σ s→J σ s) {x y : State} (hr : RootPair p S I x y) : RootPair p S J x y := by
  obtain ⟨⟨σ,τ,hσ,hτ,pub,hx,hy⟩,et⟩ := hr
  exact ⟨⟨σ,τ,hσ,hτ,pub,⟨h _ _ hx.1,hx.2⟩,⟨h _ _ hy.1,hy.2⟩⟩,et⟩

/-- A piece of the function (`Piece`) that may use the immutable tables, and keeps them. -/
structure RPiece (p : Params) (S : Nat) (I J : State → State → Prop) (c : Prog isa) : Prop where
  ok : ∀ σ s, kgPre p S σ → I σ s → Sign.StaticRoots S s → WP isa c s fun t => J σ t ∧ Sign.StaticRoots S t
  tr : RelCT isa (RootPair p S I) c (RootPair p S J)

section
variable {p : Params} {S : Nat} {I J K : State → State → Prop}

theorem RPiece.of_tr {c : Prog isa}
    (ok : ∀ σ s, kgPre p S σ → I σ s → Sign.StaticRoots S s → WP isa c s fun t => J σ t ∧ Sign.StaticRoots S t)
    (tr : RelCT isa (RootPair p S I) c fun _ _ => True) : RPiece p S I J c := ⟨ok, rootPair_progress ok tr⟩

/-- A piece that uses no table keeps them, by its writes and the bounded call stack. -/
theorem RPiece.of {c : Prog isa} (h : Piece p S I J c) (hd : 16 * c.aarch64Depth ≤ S) (hS : S < 2 ^ 64) :
    RPiece p S I J c :=
  .of_tr (fun σ s hp hi roots => roots.phase hd hS (h.ok σ s hp hi))
    (RelCT.mono h.tr (fun _ _ ⟨⟨σ, τ, hσ, hτ, pub, hx, hy⟩, _⟩ => ⟨σ, τ, hσ, hτ, pub, hx.1, hy.1⟩) fun _ _ _ => trivial)

theorem RPiece.seq {c₁ c₂ : Prog isa} (h₁ : RPiece p S I J c₁) (h₂ : RPiece p S J K c₂) :
    RPiece p S I K (.seq c₁ c₂) :=
  ⟨fun σ s hp hi hr => WP.seq (WP.mono (h₁.ok σ s hp hi hr) fun t h => h₂.ok σ t hp h.1 h.2), h₁.tr.seq h₂.tr⟩

theorem RPiece.mono {I' J' : State → State → Prop} {c : Prog isa} (h : RPiece p S I J c) (hI : ∀ σ s, I' σ s → I σ s)
    (hJ : ∀ σ s, J σ s → J' σ s) : RPiece p S I' J' c :=
  ⟨fun σ s hp hi hr => WP.mono (h.ok σ s hp (hI σ s hi) hr) fun t ht => ⟨hJ σ t ht.1, ht.2⟩,
    RelCT.mono h.tr (fun _ _ => rootPair_mono hI) fun _ _ => rootPair_mono hJ⟩

theorem RPiece.seqR {f : Nat → Prog isa} {I : Nat → State → State → Prop} (n a : Nat)
    (h : ∀ k, a ≤ k → k < a + n → RPiece p S (I k) (I (k + 1)) (f k)) :
    RPiece p S (I a) (I (a + n)) (Impl.MlDsa.AArch64.Call.seqR f a n) :=
  ⟨fun σ s hp hi hr => seqR_ok (I := fun k t => I k σ t ∧ Sign.StaticRoots S t) n a
      (fun k h₁ h₂ t ht => (h k h₁ h₂).ok σ t hp ht.1 ht.2) s ⟨hi, hr⟩,
    seqR_tr (Q := fun k => RootPair p S (I k)) n a fun k h₁ h₂ => (h k h₁ h₂).tr⟩

end

end VG.Proof.MlDsa.AArch64.KeyGen.Optimized

end

end

/-! ### `MlDsa.AArch64.KeyGen.OptimizedRest`, which only this module used -/

section

/-! ### `MlDsa.AArch64.KeyGen.OptimizedRow`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.KeyGen.OptimizedDotValue`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.KeyGen.OptimizedDot`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen
open VG.Impl.MlDsa.AArch64.Call (Ptr sc)
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.AArch64.Optimized.Inverse

abbrev dotWrites (p : Params) (_i : Nat) : List (Ptr × Nat) := [(tP p,1024),(sc oSS,1024)]

def optimizedDotChk (p : Params) (r i : Nat) : Bool :=
  let o := tP p; let a := wP p r (p.ℓ*i); let b := sP 0; let z := sc oSS
  inB (kgR++kgW p) o 1024 && inB (kgR++kgW p) a (1024*p.ℓ) &&
  inB (kgR++kgW p) b (1024*p.ℓ) && inB (kgR++kgW p) z 1024 &&
  inB (kgW p) o 1024 && inB (kgW p) z 1024 &&
  sepB (kgR) (kgW p) o 1024 a (1024*p.ℓ) &&
  sepB (kgR) (kgW p) o 1024 b (1024*p.ℓ) &&
  sepB (kgR) (kgW p) o 1024 z 1024 &&
  sepB (kgR) (kgW p) a (1024*p.ℓ) z 1024 &&
  sepB (kgR) (kgW p) b (1024*p.ℓ) z 1024 && kcChk p (dotWrites p i)

theorem optimizedDotChk_ok {p : Params} (hp : PFacts p) {r i : Nat} (hr : r≤i) (hi : p.ℓ*(i+1) ≤ p.ℓ*r+14) :
    optimizedDotChk p r i=true := by
  have hl := hp.l; have hk := hp.k; have hkl := hp.kl; have hsc := kg_eq p
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hr
  have e : wP p r (p.ℓ*(r+q)) = sc (oP (p.ℓ+p.k+1+p.ℓ*q)) := by
    unfold wP; rw [Nat.mul_add,Nat.add_sub_cancel_left]
  have hq : p.ℓ*q+p.ℓ ≤ 14 := by rw [Nat.mul_succ,Nat.mul_add] at hi; omega_using [hi]
  unfold optimizedDotChk
  rw [e]
  dsimp only
  generalize p.ℓ*q = x at hq ⊢
  unfold kcChk dotWrites
  lay

theorem optimizedDotReady {p : Params} (hp : PFacts p) {S : Nat} {σ s : State} {r i : Nat}
    (hc : optimizedDotChk p r i=true) (hpre : kgPre p S σ) (hs : KC p σ s) (roots : Sign.StaticRoots S s)
    (ha : ∀j<p.ℓ,Reduced s.mem (pa s (wP p r (p.ℓ*i))+BitVec.ofNat 64 (1024*j)))
    (hb : ∀j<p.ℓ,LazyReduced s.mem (pa s (sP 0)+BitVec.ofNat 64 (1024*j))) :
    DotCallReady p.ℓ (tP p) (wP p r (p.ℓ*i)) (sP 0) (sc oSS) s := by
  simp only [optimizedDotChk,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ro,ra⟩,rb⟩,rz⟩,wo⟩,wz⟩,oa⟩,ob⟩,oz⟩,az⟩,bz⟩,_⟩ := hc
  have L := hs.lay hp hpre
  refine ⟨L.nwp ro,L.nwp ra,L.nwp rb,L.nwp rz,roots.inverse.held,roots.inverse.fit,?_,
    L.disj oa,L.disj ob,L.disj oz,L.disj az,L.disj bz,rowReduced_of_canonical ha,hb,?_,?_,roots.inverse.aligned⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact roots.inverse.apart_write (L.inW wo)
    · exact roots.inverse.apart_write (L.inW wz)
  · exact Covers.cons (L.cR ra) (Covers.cons (L.cR rb)
      (Covers.cons roots.inverse.readable (Covers.cons (L.cR ro) (L.cR rz))))
  · exact Covers.cons (L.cW wo) (L.cW wz)

/-- Fused row arithmetic preserves all polynomial families outside its two
write slots. The returned frame can be applied directly to Fam/PosFam. -/
theorem optimizedDot_ok {p : Params} {S : Nat} {σ s : State} {r i : Nat}
    (hp : PFacts p) (hc : optimizedDotChk p r i=true) (hpre : kgPre p S σ) (hs : KC p σ s) (roots : Sign.StaticRoots S s)
    (ha : ∀j<p.ℓ,Reduced s.mem (pa s (wP p r (p.ℓ*i))+BitVec.ofNat 64 (1024*j)))
    (hb : ∀j<p.ℓ,LazyReduced s.mem (pa s (sP 0)+BitVec.ofNat 64 (1024*j))) :
    WP isa (Impl.MlDsa.AArch64.KeyGen.Optimized.dotRow p r i) s fun t =>
      KC p σ t ∧ Sign.StaticRoots S t ∧ t.gpr .x24=s.gpr .x24 ∧ PPostB S s t (dotWrites p i) ∧
      PolyIs t.mem (pa t (tP p)) (nttInv (dotNTT
        (fun j => signedPolyAt s.mem (pa s (wP p r (p.ℓ*i))+BitVec.ofNat 64 (1024*j)))
        (fun j => signedPolyAt s.mem (pa s (sP 0)+BitVec.ofNat 64 (1024*j))) p.ℓ)) := by
  have ready := optimizedDotReady hp hc hpre hs roots ha hb
  simp only [optimizedDotChk,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ro,ra⟩,rb⟩,rz⟩,wo⟩,wz⟩,_⟩,_⟩,_⟩,_⟩,_⟩,st⟩ := hc
  have hn : p.ℓ=4 ∨ p.ℓ=5 ∨ p.ℓ=7 := by rcases hp.mem with rfl | rfl | rfl <;> decide
  have L := hs.lay hp hpre
  refine WP.mono_syms (dotAt_ok L.s64 hn (ptr_ok (L.ptrBs ro)) (ptr_ok (L.ptrBs ra))
    (ptr_ok (L.ptrBs rb)) (ptr_ok (L.ptrBs rz)) ready) fun t ⟨hP,hv⟩ hy => ?_
  have hpB : PPostB S s t (dotWrites p i) := hP.b
  refine ⟨hs.step hp hpre hpB st,roots.step_layout L hpB hy ?_,hP.cs .x24 (by decide) (by decide),hpB,?_⟩
  · intro w hw
    simp only [dotWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact wo
    · exact wz
  · rw [hpB.pa (L.ptrBs ro)]; exact hv

end VG.Proof.MlDsa.AArch64.KeyGen.Optimized

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Spec.MlDsa VG.Impl.MlDsa.AArch64.KeyGen
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.KeyGen (dotK)

private theorem poly_addr (s : State) (b j : Nat) :
    pa s (VG.Impl.MlDsa.AArch64.Call.sc (oP (b+j))) =
      pa s (VG.Impl.MlDsa.AArch64.Call.sc (oP b))+BitVec.ofNat 64 (1024*j) := by
  simp only [pa,oP,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

/-- The fused inverse consumes the lazy secret transforms directly. Its
canonical row is the same field sum as the scalar reference key generator. -/
theorem dotRow_value {p : Params} (hF : PFacts p) {S' : Nat} {σ s : State}
    (hp : kgPre p S' σ) {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {i : Nat}
    (hi : i<p.k) {c : Cur} (hr : c.r≤i) (he : p.ℓ*(i+1) ≤ c.e) (h : KR p c σ A S R p.ℓ i s)
    (roots : Sign.StaticRoots S' s) :
    WP isa (Impl.MlDsa.AArch64.KeyGen.Optimized.dotRow p c.r i) s fun t =>
      KR p c σ A S R p.ℓ i t ∧ Sign.StaticRoots S' t ∧
      PolyIs t.mem (pa t (tP p)) (nttInv (dotK p A S i p.ℓ)) := by
  have hA j (hj : j<p.ℓ) : PolyIs s.mem
      (pa s (wP p c.r (p.ℓ*i))+BitVec.ofNat 64 (1024*j)) (A (p.ℓ*i+j)) := by
    have hm := Nat.mul_le_mul_left p.ℓ hr
    have hv := h.aS _ (Nat.le_trans hm (Nat.le_add_right _ j)) (idx_e he hj)
    rw [← wP_poly4 hm] at hv
    exact hv
  have hB j (hj : j<p.ℓ) : LazyPolyIs s.mem
      (pa s (sP 0)+BitVec.ofNat 64 (1024*j)) (ntt (toRq (S j))) := by
    have hv := h.s1 j hj
    simp only [ite_eq_left hj] at hv
    rw [← Nat.zero_add j] at hv
    change LazyPolyIs s.mem (pa s (VG.Impl.MlDsa.AArch64.Call.sc (oP (0+j)))) (ntt (toRq (S (0+j)))) at hv
    rw [poly_addr] at hv
    simpa only [Nat.zero_add] using hv
  refine WP.mono (optimizedDot_ok hF (optimizedDotChk_ok hF hr (Nat.le_trans he h.hw.2)) hp h.kc roots
    (fun j hj => (hA j hj).1)
    (fun j hj => (hB j hj).bound)) fun t ⟨_,rt,h24,hP,hv⟩ => ?_
  have hc : KRChk p c i (dotWrites p i) := by
    have hk := hF.k; have hl := hF.l; have hs := hF.scr
    exact KRChk.append (ws₁ := [_])
      (KRChk.x26 hF h.hw.2 (Nat.le_of_lt hi) (by simp only [SV, oP]; omega_using []) (.inr (.inl ⟨Nat.le_refl _, by simp only [oP]; omega_using []⟩))
        (by rw [hs]; simp only [oP]; omega_using [hF.kl]) (fun k hk => .inl (by simp only [oSA4, oP]; omega_using [hk]))
        (.inr (.inr (by simp only [oTr, oR4, oP]; omega_using []))))
      (KRChk.x26 hF h.hw.2 (Nat.le_of_lt hi) (by simp only [SV, oSS]; omega_using [])
        (.inl (by simp only [oSS, oP]; omega_using [])) (by rw [hs]; simp only [oSS]; omega_using [])
        (fun k hk => .inl (by simp only [oSA4, oSS]; omega_using [hk]))
        (.inr (.inr (by simp only [oTr, oR4, oP, oSS]; omega_using []))))
  refine ⟨h.keep hF hp hP h24 hc,rt,?_⟩
  have he : dotNTT
      (fun j => signedPolyAt s.mem (pa s (wP p c.r (p.ℓ*i))+BitVec.ofNat 64 (1024*j)))
      (fun j => signedPolyAt s.mem (pa s (sP 0)+BitVec.ofNat 64 (1024*j))) p.ℓ = dotK p A S i p.ℓ := by
    unfold dotNTT dotK
    apply congrArg (List.foldl add zero)
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    dsimp only
    rw [(LazyPolyIs.of_canonical (hA j hj)).value,(hB j hj).value]
  simpa only [he] using hv

end VG.Proof.MlDsa.AArch64.KeyGen.Optimized

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.KeyGen (dotK tK t1K t0K)

section
variable {S' : Nat} {p : Params} (hF : PFacts p) {σ : State} (hp : kgPre p S' σ) {i : Nat} (hi : i < p.k)
include hF hp hi

/-- Row `i` of `t`, to `pk` and `sk`. -/
theorem pack_ok {c : Cur} {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {s : State}
    (h : KR p c σ A S R p.ℓ i s) (ht : tIs p (fun A S => nttInv (dotK p A S i p.ℓ)) A S s)
    (nm : String) :
    WP isa (Impl.MlDsa.AArch64.Call.callAt nm Impl.MlDsa.AArch64.Optimized.RowPack.code (Optimized.RowPack.callArgs (tP p) (sP (p.ℓ + i))
      (.x25, 32 + 320 * i) (.x27, oT0 p + 416 * i))) s (KR p c σ A S R p.ℓ (i + 1)) := by
  dsimp only [tIs] at ht
  have hS := h.s2 i hi
  refine WP.mono (Optimized.RowPack.call_ok (h.kc.lay hF hp) (pack_chk hF hi) nm ht.1 hS.1) fun s' ⟨hP', x', h1, h0⟩ => ?_
  have hk' := h.keep hF hp hP' x' (chk_pack hF h.hw.2 hi)
  refine ⟨hk'.kc, hk'.x24, hk'.he, hk'.hw, hk'.good, hk'.small, hk'.aS, hk'.s2, hk'.s1, hk'.pk0, hk'.sk0, hk'.sk1, hk'.packs,
    fun i' hi' => ?_, hk'.sa, fun d hd => ⟨Nat.le_trans (hk'.hs d hd).1 (by omega_using []), (hk'.hs d hd).2⟩⟩
  rcases (by omega_using [hi'] : i' < i ∨ i' = i) with hi' | rfl
  · exact hk'.rows i' hi'
  · have e : Optimized.RowPack.row s.mem (pa s (tP p)) (pa s (sP (p.ℓ + i'))) = tK p A S i' := by
      rw [Proof.MlDsa.KeyGen.tK, ← hS.2, ← ht.2]
    rw [hP'.pa (show Reg.x25 ∈ keptRegs by decide), hP'.pa (show Reg.x27 ∈ keptRegs by decide), h1, h0, e]
    exact ⟨rfl, rfl⟩

end

/-- One complete measured row, retaining lazy secret transforms and emitting
exactly the reference public and private key encodings. -/
theorem row_ok {S' : Nat} (hS' : S' < 2 ^ 64) {p : Params}
    (hF : PFacts p) {σ s : State} (hp : kgPre p S' σ) {i : Nat} (hi : i<p.k)
    {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {c : Cur} (hr : c.r≤i) (he : p.ℓ*(i+1) ≤ c.e)
    (h : KR p c σ A S R p.ℓ i s)
    (roots : Sign.StaticRoots S' s)
    (hd : 16*(Impl.MlDsa.AArch64.KeyGen.Optimized.row p c.r i).aarch64Depth≤S') :
    WP isa (Impl.MlDsa.AArch64.KeyGen.Optimized.row p c.r i) s fun t =>
      KR p c σ A S R p.ℓ (i+1) t ∧ Sign.StaticRoots S' t := by
  apply roots.phase hd hS'
  unfold Impl.MlDsa.AArch64.KeyGen.Optimized.row
  apply WP.seq
  refine WP.mono (dotRow_value hF hp hi hr he h roots) fun a ⟨ha,_,hv⟩ => ?_
  exact pack_ok hF hp hi ha hv _

end VG.Proof.MlDsa.AArch64.KeyGen.Optimized

end

end

/-! ### `MlDsa.AArch64.KeyGen.OptimizedNtt`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen
open VG.Impl.MlDsa.AArch64.KeyGen.Optimized
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt)
open VG.Proof.MlDsa.KeyGen (ifp ifn)

theorem nttSecret_ok {S' : Nat} {p : Params} (hF : PFacts p) {σ : State}
    (hp : kgPre p S' σ) {j : Nat} (hj : j < p.ℓ) {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {s : State}
    (h : KR p ⟨0, 0, none⟩ σ A S R j 0 s) (roots : Sign.StaticRoots S' s) :
    WP isa (nttSecret j) s fun t => KR p ⟨0, 0, none⟩ σ A S R (j+1) 0 t ∧ Sign.StaticRoots S' t := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := kg_eq p
  have L := h.kc.lay hF hp
  have hS := h.s1 j hj
  rw [ifn (Nat.lt_irrefl j)] at hS
  have hr : inB (kgR++kgW p) (sP j) 1024=true := by layd
  have hw : inB (kgW p) (sP j) 1024=true := by layd
  refine WP.mono_syms (Sign.lazyNttAt_layout L hr hw
    ⟨roots.nttTableAt (L.inW hw),roots.forward.readable⟩ hS.1)
    fun s' ⟨hP',x',hb⟩ hy => ?_
  refine ⟨?_,roots.step_layout L hP' hy (fun w hw' => by
    obtain rfl := List.mem_singleton.mp hw'
    exact hw)⟩
  have hlen : lenS p = 96 ∨ lenS p = 128 := hF.eta.imp And.right And.right
  exact ⟨h.kc.step hF hp hP' (by unfold kcChk; layd), x'.trans h.x24, h.he, h.hw, h.good,
    h.small, fun _ _ h => absurd h (Nat.not_lt_zero _),
    fun i hi => L.keepPoly hP' (by layd) (h.s2 i hi),
    fun j' hj' => if e : j' = j then by
        subst e; rw [ifp (Nat.lt_succ_self j'), hP'.pa (p := sP j') (show Reg.x26 ∈ keptRegs by decide), ← hS.2]
        exact hb
      else by
        have hv := h.s1 j' hj'
        by_cases hlt : j' < j
        · simp only [ite_eq_left hlt] at hv
          simp only [ite_eq_left (show j' < j+1 by omega_using [hlt])]
          exact Sign.keepLazyPoly L hP' (by layd) hv
        · simp only [ite_eq_right hlt] at hv
          simp only [ite_eq_right (show ¬ j' < j+1 by omega_using [e, hlt])]
          exact L.keepPoly hP' (by layd) hv,
    by rw [L.keepBytes hP' (by layd)]; exact h.pk0,
    by rw [L.keepBytes hP' (by layd)]; exact h.sk0,
    by rw [L.keepBytes hP' (by layd)]; exact h.sk1,
    fun r hr => by
      have : lenS p * r + lenS p ≤ lenS p * (p.ℓ + p.k) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega_using [hr])
      rw [L.keepBytes hP' (by rcases hlen with hlen | hlen <;> lay [hF.pk, hF.sk, hlen])]; exact h.packs r hr,
    fun _ h => absurd h (Nat.not_lt_zero _), h.sa.keep L hP' (fun k hk => by layd), fun _ h => nomatch h⟩

end VG.Proof.MlDsa.AArch64.KeyGen.Optimized

end

end

/-! ### `MlDsa.AArch64.KeyGen.OptimizedFinish`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen.Optimized
variable {keccak : VG.Proof.Sha3.AArch64.Permutation}
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen
open VG.Spec.MlDsa
open VG.Proof.MlDsa.KeyGen (dotK tK t1K t0K pkK skK)
open VG.Spec.Sha3 (bytesAt stateAt absorb)

theorem pk_bytes {p : Params} (hF : PFacts p) {σ : State} {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64}
    {c : Cur} {nj : Nat} {s : State} (h : KR p c σ A S R nj p.k s) :
    bytesAt s.mem (pa s (.x25, 0)) p.pkLen = pkK p A S (rhoOf p σ) := by
  have h0 : bytesAt s.mem (s.gpr .x25) 32 = rhoOf p σ := by rw [← pa_zero]; exact h.pk0
  rw [hF.pk, pa_zero, Proof.MlKem.bytesAt_add, h0,
    Proof.MlDsa.KeyGen.bytesAt_pieces s.mem (s.gpr .x25) 32 320 p.k, pkK, t1Max_eq]
  exact congrArg _ (flatMap_congr_mem fun i hi => (h.rows i (List.mem_range.mp hi)).1)

theorem sk_bytes {p : Params} (hF : PFacts p) {σ : State} {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64}
    {c : Cur} {nj : Nat} {s : State} (h : KR p c σ A S R nj p.k s)
    (htr : bytesAt s.mem (pa s (.x27, 64)) 64 = Spec.MlDsa.H (pkK p A S (rhoOf p σ)) 64) :
    bytesAt s.mem (pa s (.x27, 0)) p.skLen = skK p A S (rhoOf p σ) (kOf p σ) := by
  have h0 : bytesAt s.mem (s.gpr .x27) 32 = rhoOf p σ := by rw [← pa_zero]; exact h.sk0
  have h1 : bytesAt s.mem (s.gpr .x27 + BitVec.ofNat 64 32) 32 = kOf p σ := h.sk1
  have h2 : bytesAt s.mem (s.gpr .x27 + BitVec.ofNat 64 (32 + 32)) 64 = Spec.MlDsa.H (pkK p A S (rhoOf p σ)) 64 :=
    htr
  rw [hF.sk, oT0, show 128 = 32 + 32 + 64 from rfl, pa_zero, Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add,
    Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add, h0, h1, h2,
    Proof.MlDsa.KeyGen.bytesAt_pieces s.mem (s.gpr .x27) (32 + 32 + 64) (lenS p) (p.ℓ + p.k),
    ← oT0, Proof.MlDsa.KeyGen.bytesAt_pieces s.mem (s.gpr .x27) (oT0 p) 416 p.k, skK]
  rw [flatMap_congr_mem (g := fun r => bitPack (S r) p.η p.η) fun r hr => h.packs r (List.mem_range.mp hr),
    flatMap_congr_mem (g := fun i => bitPack (t0K p A S i) 4095 4096) fun i hi => (h.rows i (List.mem_range.mp hi)).2]
  rfl

/-! ## `tr = H(pk, 64)` -/

theorem absorb_none (m : Mem) (a : Addr) : absorb 136 (bytesAt m a (136 * 0)) = Spec.Sha3.zero := by
  simp only [Nat.mul_zero, bytesAt, List.range_zero, List.map_nil, absorb, List.length_nil, Nat.zero_div, List.foldl_nil]

theorem trStart_ok {p : Params} (hF : PFacts p) {S' : Nat} {s : State} (L : Lay S' kgR (kgW p) s) :
    WP isa (.block (trStart p)) s fun t => PPostB S' s t [(Impl.MlDsa.AArch64.Call.sc (oTr p), 200)] ∧
      t.gpr .x24 = s.gpr .x24 ∧ stateAt t.mem (pa t (Impl.MlDsa.AArch64.Call.sc (oTr p))) = Spec.Sha3.zero := by
  have hw : inB (kgW p) (Impl.MlDsa.AArch64.Call.sc (oTr p)) 200 = true := by
    have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := kg_eq p
    layd
  unfold trStart
  rw [List.append_assoc]
  refine lea_ok (by decide) _ fun s₁ h₁ e₁ => VG.Proof.MlKem.AArch64.wp_movz fun s₂ h₂ e₂ => ?_
  have k₂ := (h₁.trans h₂).keep
  obtain hin : ∀ k < 25, InRegions s₂.wr (pa s (Impl.MlDsa.AArch64.Call.sc (oTr p)) + BitVec.ofNat 64 (8 * k)) 8 := fun k hk => by
    rw [k₂.wr]
    exact L.cW hw _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩
  refine WP.mono (WP.preservedV (Interleave.WP.of_expand (Proof.MlKem.AArch64.zstores_ok (b := .x10) _ 25 (by decide)
    (by rw [e₂]; rfl) (by rw [h₂.get .x10, e₁]) hin)) (hc := by lit_decide))
    fun t ⟨⟨g, r, w, q, z, f⟩, hv⟩ => ?_
  have k : VG.Proof.MlKem.AArch64.Keep [.x10, .x9] s t :=
    ⟨fun r hr => by rw [g]; exact k₂.gpr r (by simpa using hr), r.trans k₂.rd, w.trans k₂.wr, q.trans k₂.sp,
      fun r hr => (hv r hr).trans (k₂.vcs r hr)⟩
  have hP : PPostB S' s t [(Impl.MlDsa.AArch64.Call.sc (oTr p), 200)] :=
    postB_of_keep k (by decide) (by rw [h₂.mem, h₁.mem] at f; exact f)
  refine ⟨hP, k.get .x24, ?_⟩
  rw [sc_pa hP]
  exact Proof.MlKem.AArch64.stateAt_zero' fun k hk => z k hk

/-- The state of the hash, all zeros: no blocks absorbed. -/
theorem trStart_piece {p : Params} (hF : PFacts p) {S' e nr : Nat} (hnr : nr ≤ p.k) :
    Piece p S' (KRx p ⟨e, nr, none⟩ p.ℓ nr) (KRx p ⟨e, nr, some 0⟩ p.ℓ nr) (.block (trStart p)) := by
  refine ⟨fun σ s hp ⟨A, S, R, h⟩ => ?_, rel_of (Q := Two p S') ?_
    fun _ _ _ _ p₁ p₂ pub ⟨_, _, _, h₁⟩ ⟨_, _, _, h₂⟩ => kc_two hF p₁ p₂ pub h₁.kc h₂.kc⟩
  · refine WP.mono (trStart_ok hF (h.kc.lay hF hp)) fun t ⟨hP, h24, hz⟩ => ⟨A, S, R, ?_⟩
    have hw := h.hw.2; have hkl := hF.kl
    have hc : KRChk p ⟨e, nr, none⟩ nr [(Impl.MlDsa.AArch64.Call.sc (oTr p), 200)] :=
      KRChk.x26 hF h.hw.2 hnr (.inr (by simp only [SV, oTr, oR4, oP]; omega_using []))
        (.inr (.inr (by simp only [oTr, oR4, oP]; dsimp only at hw ⊢; omega_using [hw])))
        (by rw [hF.scr]; simp only [oTr, oR4, oP]; omega_using [hkl])
        (fun k hk => .inl (by simp only [oSA4, oTr, oR4, oP]; omega_using [hk])) (.inl rfl)
    exact (h.keep hF hp hP h24 hc).withH (Nat.zero_le _) (hz.trans (absorb_none _ _).symm)
  · rcases hF.mem with rfl | rfl | rfl <;> exact taintRel [.x26] (fun x y h => h.x26) (by taint_decide)

/-- Everything but the hash, whose state is at the beginning of `scratch`. -/
abbrev KMoved (p : Params) (d : Nat) (σ s : State) : Prop :=
  ∃ A S R, KR p ⟨p.k * p.ℓ, p.k, none⟩ σ A S R p.ℓ p.k s ∧
    stateAt s.mem (pa s (Impl.MlDsa.AArch64.Call.sc 0)) = absorb 136 (bytesAt s.mem (pa s (.x25, 0)) (136 * d))

/-- A write to the sponge functions' part of `scratch`. -/
theorem chk_sponge {p : Params} (hF : PFacts p) {o n : Nat} (h : o + n ≤ 840) :
    KRChk p ⟨p.k * p.ℓ, p.k, none⟩ p.k [((.x26, o), n)] :=
  KRChk.x26 hF (by rw [Nat.mul_comm]; exact Nat.le_add_right _ _) (Nat.le_refl _) (.inl h) (.inl (by simp only [oP]; omega_using [h]))
    (by rw [hF.scr]; omega_using [h]) (fun k _ => .inr (by simp only [oSA4]; omega_using [h])) (.inl rfl)

theorem trMove_piece {p : Params} (hF : PFacts p) {S' d : Nat} :
    Piece p S' (KRx p ⟨p.k * p.ℓ, p.k, some d⟩ p.ℓ p.k) (KMoved p d) (.block (trMove p)) := by
  refine ⟨fun σ s hp ⟨A, S, R, h⟩ => ?_, rel_of (Q := Two p S') ?_
    fun _ _ _ _ p₁ p₂ pub ⟨_, _, _, h₁⟩ ⟨_, _, _, h₂⟩ => kc_two hF p₁ p₂ pub h₁.kc h₂.kc⟩
  · have L := h.kc.lay hF hp
    have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := kg_eq p
    unfold trMove
    refine lea_ok (by decide) _ fun s₁ h₁ e₁ => ?_
    refine WP.mono (Optimized.ResidentRej.Two.copy25_ok (by decide) (by decide)
      (a := pa s (Impl.MlDsa.AArch64.Call.sc (oTr p))) (b := pa s (Impl.MlDsa.AArch64.Call.sc 0)) e₁
      ((h₁.get .x26).trans (pa_zero s .x26).symm)
      (fun o k hk => ?_) (fun o k hk => ?_) (L.disj (p := Impl.MlDsa.AArch64.Call.sc (oTr p)) (q := Impl.MlDsa.AArch64.Call.sc 0) (by layd)))
      fun t ⟨k₂, f, e⟩ => ⟨A, S, R, ?_⟩
    · rw [h₁.rd, h₁.wr]
      exact L.cR (p := Impl.MlDsa.AArch64.Call.sc (oTr p)) (l := 200) (by layd) _ _
        ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩
    · rw [h₁.wr]
      exact L.cW (p := Impl.MlDsa.AArch64.Call.sc 0) (l := 200) (by layd) _ _
        ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩
    have hP : PPostB S' s t [(Impl.MlDsa.AArch64.Call.sc 0, 200)] :=
      postB_of_keep (h₁.keep.trans k₂) (by decide) (by rw [h₁.mem] at f; exact f)
    have hc := chk_sponge hF (o := 0) (n := 200) (by decide)
    obtain ⟨hd, hs⟩ := h.hs d rfl
    refine ⟨h.drop.keep hF hp hP ((h₁.keep.trans k₂).get .x24) hc, ?_⟩
    rw [sc_pa hP, e, h₁.mem, hs, ← Proof.MlKem.bytesAt_take _ _ hd, ← L.keepBytes hP hc.pks,
      Proof.MlKem.bytesAt_take _ _ hd]
  · rcases hF.mem with rfl | rfl | rfl <;> exact taintRel [.x26] (fun x y h => h.x26) (by taint_decide)

/-- At the end: the keys, but for the return. -/
abbrev KFin (p : Params) (σ s : State) : Prop :=
  ∃ A S R, KR p ⟨p.k * p.ℓ, p.k, none⟩ σ A S R p.ℓ p.k s ∧
    bytesAt s.mem (pa s (.x27, 64)) 64 = Spec.MlDsa.H (pkK p A S (rhoOf p σ)) 64

theorem trHash_piece {p : Params} (hF : PFacts p) {S' : Nat} (hstk : 64 ≤ S') (hSl : S' < 2 ^ 64)
    (hd : 136 * planBlocks p ≤ p.pkLen) :
    Piece p S' (KMoved p (planBlocks p)) (KFin p) ((trHashWith keccak.callee) p) := by
  refine ⟨fun σ s hp ⟨A, S, R, h, hs⟩ => ?_, rel_of (Q := Two p S') (trHash_taint hF.mem fun x y h => h.bases)
    fun _ _ _ _ p₁ p₂ pub ⟨_, _, _, h₁, _⟩ ⟨_, _, _, h₂, _⟩ => kc_two hF p₁ p₂ pub h₁.kc h₂.kc⟩
  have L := h.kc.lay hF hp
  unfold trHashWith
  refine WP.mono (shakeFrom_ok hstk hSl L (st := 0) (wk := 200) (by decide) (by decide) (by simp) (trHash_chk hF) hs
    (by rw [Proof.MlKem.bytesAt_length]; exact Nat.mul_mod_right _ _)) fun s' ⟨hP', x', ho⟩ => ⟨A, S, R, ?_, ?_⟩
  · have hc : KRChk p ⟨p.k * p.ℓ, p.k, none⟩ p.k [((.x26, 0), 200), ((.x26, 200), 640), ((.x27, 64), 64)] :=
      (chk_sponge hF (by decide)).append (ws₁ := [_]) ((chk_sponge hF (by decide)).append (ws₁ := [_])
        (KRChk.x27 hF h.hw.2 (Nat.le_refl _) (by decide) (.inl (by decide))
          (.inl (by simp only [oT0]; omega_using [])) (by rw [hF.sk, oT0]; omega_using [])))
    exact h.keep hF hp hP' x' hc
  · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at ho
    rw [hP'.pa (show Reg.x27 ∈ keptRegs by decide), ho, ← pk_bytes hF h]
    refine congrArg (Spec.MlDsa.H · 64) ?_
    have := Proof.MlKem.bytesAt_add s.mem (pa s (.x25, 0)) (136 * planBlocks p) (p.pkLen - 136 * planBlocks p)
    rw [Nat.add_sub_cancel' hd] at this
    rw [this, pa_zero]

theorem epi_piece {p : Params} (hF : PFacts p) {S' : Nat} :
    Piece p S' (KFin p) (fun σ s => abiPreserved σ s ∧ (Spec.MlDsa.keyGenContract p AArch64.abi S').post σ s)
      (.block epi) := by
  refine ⟨fun σ s hp ⟨A, S, R, h, htr⟩ => ?_, rel_of (Q := Two p S') (taintRel [.x26] (fun x y h => h.x26)
    (by taint_decide)) fun _ _ _ _ p₁ p₂ pub ⟨_, _, _, h₁, _⟩ ⟨_, _, _, h₂, _⟩ => kc_two hF p₁ p₂ pub h₁.kc h₂.kc⟩
  have L := h.kc.lay hF hp
  have hin : InRegions (s.rd ++ s.wr) (σ.gpr .x3 + BitVec.ofNat 64 SV) 48 := by
    have := L.inR (p := svP) (l := 48) (by have := scr_ge hF; lay)
    rwa [pa, h.kc.top.x26] at this
  refine WP.mono (epi_ok h.kc.top hin) fun s' ⟨ha, hr, hm⟩ => ⟨ha, ?_⟩
  sig_post [Spec.MlDsa.keyGenContract, Spec.MlDsa.keyGenSig, AArch64.abi, VG.AArch64.argRegs]
  have e26 : pa s (.x25, 0) = σ.gpr .x1 := by rw [pa_zero, h.kc.top.x25]
  have e27 : pa s (.x27, 0) = σ.gpr .x2 := by rw [pa_zero, h.kc.top.x27]
  rw [hr, h.x24, hm, ← e26, ← e27, pk_bytes hF h, sk_bytes hF h htr]
  exact outcome_of (by have := hF.l; omega_using [this]) h.good

end VG.Proof.MlDsa.AArch64.KeyGen.Optimized

end

end

end

/-! ## The matrix -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen
open VG.Impl.MlDsa.AArch64.Call
open VG.Spec.MlDsa (Params Poly IPoly rejNTTPoly rejBoundedPoly minBounds)
open VG.Spec.Sha3 (bytesAt stateAt absorb)
open VG.Proof.MlDsa (coeffAt polyAt Reduced PolyIs poly4 seed4)
open VG.Proof.MlDsa.KeyGen (seedA tK t1K t0K ifp ifn masked_one masked_zero)

theorem matrixCopy_ok {p : Params} (hF : PFacts p) {S : Nat} {σ s : State}
    (hp : kgPre p S σ) {j : Nat} (hj : j<3)
    (hs : KSamp p σ (p.ℓ+p.k) s) (hr : MatrixPrefixes p σ j s) :
    WP isa (.block (copySeed j)) s fun t => KSamp p σ (p.ℓ+p.k) t ∧ MatrixPrefixes p σ (j+1) t := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := kg_eq p
  have L := hs.k1.kc.lay hF hp
  refine WP.mono (copySeed_ok hF L hj) fun t ⟨ht,hkeep,hbytes⟩ => ?_
  refine ⟨hs.keep hF hp ht (by unfold k1Chk kcChk; layd)
    (fun _ _ => by layd) (hkeep.get .x24),?_⟩
  intro k hk
  by_cases hkj : k=j
  · subst k
    rw [sc_pa ht,hbytes,hs.k1.sa]
  · rw [L.keepBytes ht (by layd)]
    exact hr k (by omega_using [hk, hkj])

theorem matrixPrefixes_tr {Q : State → State → Prop}
    (hq : ∀x y,Q x y → x.sp=y.sp ∧ x.gpr .x26=y.gpr .x26) :
    RelCT isa Q (.block ((List.range 3).flatMap copySeed)) fun _ _ => True := by
  apply taintRel [.x26] (fun x y h => ⟨(hq x y h).1,?_⟩)
    (by taint_decide)
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact (hq x y h).2

theorem matrixPrefixes_piece {p : Params} (hF : PFacts p) {S : Nat} :
    Piece p S (KSamp p · (p.ℓ+p.k)) (fun σ s => KSamp p σ (p.ℓ+p.k) s ∧ MatrixPrefixes p σ 3 s)
      (.block ((List.range 3).flatMap copySeed)) := by
  refine ⟨fun σ s hp h => ?_,rel_of (Q := Two p S) ?_ ?_⟩
  · exact wp_range_flatMap (M := isa) (N := 3)
      (fun j t => KSamp p σ (p.ℓ+p.k) t ∧ MatrixPrefixes p σ j t)
      (fun j t hj ht => matrixCopy_ok hF hp hj ht.1 ht.2)
      3 (Nat.le_refl _) s ⟨h,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  · exact matrixPrefixes_tr fun x y h => ⟨h.same.2,h.same.1 .x26 (by decide)⟩
  · intro σ τ x y hp hq pub hx hy
    exact kc_two hF hp hq pub hx.k1.kc hy.k1.kc

/-- The seeds of the next entries. -/
theorem matrixIdx_ok {p : Params} (hF : PFacts p) {S' : Nat} {σ s : State} (hp : kgPre p S' σ) {c : Cur}
    (he : c.e<p.k*p.ℓ) {nr : Nat} (hnr : nr≤p.k) (h : KRx p c p.ℓ nr σ s) :
    WP isa (setIdx3 p.ℓ c.e) s fun t => KRx p c p.ℓ nr σ t ∧ Seeds p σ c.e 3 t := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := kg_eq p
  obtain ⟨A,S,R,h⟩ := h
  have L := h.kc.lay hF hp
  have hl' : p.ℓ ∈ [4,5,7] ∧ p.k*p.ℓ ≤ 56 := by layd
  refine WP.mono (setIdx3_ok L (by layd) p.ℓ c.e) fun t ⟨ht,hkeep,hb⟩ => ?_
  have hc : KRChk p c nr idxWs := by
    have one : ∀ j < 3, ∀ i < 2, KRChk p c nr [(sc (oIdx j+i),1)] := fun j hj i hi =>
      KRChk.x26 hF h.hw.2 hnr (by simp only [SV, oIdx]; omega_using [hj, hi]) (.inl (by simp only [oP, oIdx]; omega_using [hj, hi]))
        (by rw [hF.scr]; simp only [oIdx]; omega_using [hj, hi]) (fun k hk => by simp only [oSA4, oIdx]; omega_using [hj, hi, hk])
        (.inr (.inr (by simp only [oIdx, oTr, oR4, oP]; omega_using [hj, hi])))
    exact (one 0 (by decide) 0 (by decide)).append (ws₁ := [_]) ((one 0 (by decide) 1 (by decide)).append (ws₁ := [_])
      ((one 1 (by decide) 0 (by decide)).append (ws₁ := [_]) ((one 1 (by decide) 1 (by decide)).append (ws₁ := [_])
      ((one 2 (by decide) 0 (by decide)).append (ws₁ := [_]) (one 2 (by decide) 1 (by decide))))))
  have h' := h.keep hF hp ht (hkeep.get .x24) hc
  refine ⟨⟨A,S,R,h'⟩,fun k hk => ?_⟩
  have b := hb k hk
  rw [idxBytes_ok p.ℓ hl'.1 c.e (by omega_using [he,hl'.2]) k hk,← sc_pa ht] at b
  rw [bytes34,h'.sa k hk,sc_add,Proof.MlDsa.KeyGen.seedA_eq]
  exact congrArg (_ ++ ·) b

theorem matrixIdx_piece {p : Params} (hF : PFacts p) {S : Nat} {c : Cur} (he : c.e<p.k*p.ℓ) {nr : Nat} (hnr : nr≤p.k) :
    Piece p S (KRx p c p.ℓ nr) (fun σ s => KRx p c p.ℓ nr σ s ∧ Seeds p σ c.e 3 s) (setIdx3 p.ℓ c.e) := by
  refine ⟨fun _ _ hp h => matrixIdx_ok hF hp he hnr h,rel_of (Q := Two p S) ?_ ?_⟩
  · exact taintRel [.x26] (fun _ _ h => Two.x26 h) (slots_taint p.ℓ c.e)
  · intro σ τ x y hp hq pub ⟨_,_,_,hx⟩ ⟨_,_,_,hy⟩
    exact kc_two hF hp hq pub hx.kc hy.kc

/-- The next `n` entries of `Â`: from their sampler's outcome `x`, with what it wrote in `m`, and `t` after it is
masked. The rows so far are those of the new matrix, since their entries were there. -/
theorem KR.advance {p : Params} (hF : PFacts p) {S' : Nat} {σ : State} (hp : kgPre p S' σ) {e nr n : Nat}
    (hn : e+n≤p.k*p.ℓ) (hw : e+n≤p.ℓ*nr+14) {o : Option Nat} {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {s t : State}
    (h : KR p ⟨e,nr,o⟩ σ A S R p.ℓ nr s) (sd : Seeds p σ e n s) {ws : List (Ptr × Nat)} (hP : PPostB S' s t ws)
    (hc : KRChk p ⟨e,nr,none⟩ nr ws) {m : Mem} {x : BitVec 32} (hx : x=0 ∨ x=1)
    (h24 : t.gpr .x24=((s.gpr .x24).setWidth 32 &&& x).setWidth 64)
    (hco : ∀k<n,∀i<256,coeffAt t.mem (poly4 (pa s (wP p nr e)) k) i =
      if x=1 then coeffAt m (poly4 (pa s (wP p nr e)) k) i else 0)
    (hred : x=1 → ∀k<n,Reduced m (poly4 (pa s (wP p nr e)) k))
    (hout : (x=1 ∧ ∀k<n,∃b : Spec.MlDsa.Bounds,rejNTTPoly b.rejNTT (seed4 s.mem (pa s (sc oSA4)) k) =
        some (polyAt m (poly4 (pa s (wP p nr e)) k))) ∨
      (x=0 ∧ ∃k<n,rejNTTPoly minBounds.rejNTT (seed4 s.mem (pa s (sc oSA4)) k) = none)) :
    ∃ A' R', KR p ⟨e+n,nr,none⟩ σ A' S R' p.ℓ nr t := by
  have hl := hF.l
  have hnr : p.ℓ*nr≤e := h.hw.1
  have L := h.kc.lay hF hp
  have e3 : ∀k,pa t (wP p nr (e+k)) = poly4 (pa s (wP p nr e)) k := fun k => by
    rw [wP_poly4 hnr]; exact sc_pa hP _
  obtain ⟨A',eA⟩ : ∃ A' : Nat → Poly, A' = fun x => if x<e then A x else polyAt t.mem (pa t (wP p nr x)) := ⟨_,rfl⟩
  have old : ∀x<e,A' x=A x := fun x hx => by rw [eA]; exact ifp hx _ _
  have new : ∀k,A' (e+k)=polyAt t.mem (poly4 (pa s (wP p nr e)) k) := fun k => by
    rw [eA]; simp only [ifn (Nat.not_lt.mpr (Nat.le_add_right e k)),e3]
  have split : ∀{x},x<e+n → ¬x<e → ∃k<n,x=e+k := fun {x} hx hlt => ⟨x-e,by omega_using [hx,hlt],by omega_using [hlt]⟩
  have hG := h.good
  rw [← h.x24] at hG
  have h24' : t.gpr .x24 = if s.gpr .x24=1 ∧ x=1 then 1 else 0 := by
    rw [h24,Proof.MlDsa.KeyGen.and01 (good_01 hG) hx]
  have G : Good p σ (e+n) (p.ℓ+p.k) A' S (t.gpr .x24) := by
    rw [h24']
    rcases hG with ⟨h1,b,hb,hbS⟩ | ⟨h0,hn0⟩
    · rcases hout with ⟨ho,hb3⟩ | ⟨ho,k,hk,hn0⟩
      · obtain ⟨N,hN⟩ := bounds n hb3
        refine .inl ⟨by rw [ifp ⟨h1,ho⟩],{ b with rejNTT := max b.rejNTT N },fun y hy => ?_,hbS⟩
        dsimp only
        by_cases hlt : y<e
        · rw [old y hlt]
          exact Proof.MlDsa.KeyGen.rejNTTPoly_mono (Nat.le_max_left _ _) (hb y hlt)
        · obtain ⟨k,hk,rfl⟩ := split hy hlt
          rw [new,(masked_one ho (hco k hk)).1,← sd.eq hk]
          exact Proof.MlDsa.KeyGen.rejNTTPoly_mono (Nat.le_max_right _ _) (hN k hk)
      · rw [ifn (fun h => by rw [h.2] at ho; exact absurd ho (by decide))]
        rw [sd.eq hk] at hn0
        have hq : (e+k)/p.ℓ < p.k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm p.ℓ p.k]; omega_using [hn, hk])
        exact .inr ⟨rfl,Proof.MlDsa.KeyGen.keyGenInternal_none_A hq (Nat.mod_lt _ (by omega_using [hl])) hn0⟩
    · rw [ifn (fun h => by rw [h.1] at h0; exact absurd h0 (by decide))]
      exact .inr ⟨rfl,hn0⟩
  have kn := h.drop.keepR hF hp hP rfl (G.imp_left fun ⟨h1,b,hb,hbS⟩ => ⟨h1,b,fun x hx => by
    rw [← old x hx]; exact hb x (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)),hbS⟩) hc
  have hrow : ∀r<nr,tK p A' S r=tK p A S r := fun r hr => tK_congr fun j hj => old _ (idx_e
    (Nat.le_trans (Nat.mul_le_mul_left _ (show r+1≤nr from hr)) hnr) hj)
  refine ⟨A',t.gpr .x24,⟨kn.kc,rfl,hn,⟨Nat.le_trans hnr (Nat.le_add_right _ _),hw⟩,G,kn.small,fun y hy1 hy => ?_,kn.s2,kn.s1,kn.pk0,kn.sk0,kn.sk1,kn.packs,
    fun r hr => ?_,kn.sa,fun _ h => nomatch h⟩⟩
  · by_cases hlt : y<e
    · rw [old y hlt]; exact kn.aS y hy1 hlt
    · obtain ⟨k,hk,rfl⟩ := split hy hlt
      rw [new,e3]
      refine ⟨?_,rfl⟩
      by_cases h1 : x=1
      · exact (masked_one h1 (hco k hk)).2 (hred h1 k hk)
      · exact (masked_zero h1 (hco k hk)).1
  · have := kn.rows r hr
    unfold t1K t0K at this ⊢
    rw [hrow r hr]; exact this

/-- Where the next entries go. -/
theorem wP_next {p : Params} {e nr n : Nat} (hr : p.ℓ*nr≤e) (hw : e+n≤p.ℓ*nr+14) :
    ∃q,q<15-n ∧ wP p nr e = sc (oP (p.ℓ+p.k+1+q)) := ⟨e-p.ℓ*nr,by omega_using [hr,hw],rfl⟩

theorem chk_window {p : Params} (hF : PFacts p) {e n r nr : Nat} {h : Option Nat} (hr : p.ℓ*r≤e) (hw : e+n≤p.ℓ*r+14)
    (hnr : nr≤p.k) : KRChk p ⟨e,r,h⟩ nr [(wP p r e,1024*n)] := by
  have hkl := hF.kl
  unfold wP
  exact KRChk.x26 hF (Nat.le_trans (Nat.le_add_right _ _) hw) hnr (.inr (by simp only [SV, oP]; omega_using []))
    (.inr (.inr (Nat.le_refl _))) (by rw [hF.scr]; simp only [oP]; omega_using [hr,hw,hkl])
    (fun k hk => .inl (by simp only [oSA4, oP]; omega_using [hk]))
    (.inr (.inr (by simp only [oTr, oR4, oP]; omega_using [hr,hw])))

theorem wP_bases {p : Params} {nr e : Nat} (n : Nat) : ∀ w ∈ [(wP p nr e,n)],w.1.1 ∈ keptRegs := by
  intro w hw
  rw [List.mem_singleton.mp hw]
  exact (by decide : Reg.x26 ∈ keptRegs)

theorem chk_sampler {p : Params} (hF : PFacts p) {e nr : Nat} (hw : e≤p.ℓ*nr+14) (hnr : nr≤p.k) :
    KRChk p ⟨e,nr,none⟩ nr [(sc (oR4 p),8192)] := by
  have hkl := hF.kl
  exact KRChk.x26 hF hw hnr (.inr (by simp only [SV, oR4, oP]; omega_using []))
    (.inr (.inr (by simp only [oR4, oP]; omega_using [hw]))) (by rw [hF.scr]; simp only [oR4, oP]; omega_using [hkl])
    (fun k hk => .inl (by simp only [oSA4, oR4, oP]; omega_using [hk])) (.inl rfl)

section
variable {P : Prims} {S' : Nat} (hP : PrimsOk P S') {p : Params} (hF : PFacts p)
include hP hF

/-- Three entries, before the hash. -/
theorem matrixThree_piece {e nr : Nat} (he : e+3≤p.k*p.ℓ) (hnr : nr≤p.k) (hℓ : p.ℓ*nr≤e) (hw : e+3≤p.ℓ*nr+14) :
    Piece p S' (fun σ s => KRx p ⟨e,nr,none⟩ p.ℓ nr σ s ∧ Seeds p σ e 3 s) (KRx p ⟨e+3,nr,none⟩ p.ℓ nr)
      (.seq (rej3At P (sc (oR4 p)) (sc oSA4) (wP p nr e)) (.seq (.block and24) (mask3 (wP p nr e)))) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := kg_eq p
  obtain ⟨q,hq,ea⟩ := wP_next hℓ hw
  have hc : rej3Chk kgR (kgW p) (sc oSA4) (wP p nr e) (sc (oR4 p)) = true := by unfold rej3Chk; rw [ea]; layd
  refine ⟨fun σ s hp ⟨⟨A,S,R,h⟩,sd⟩ => ?_,rel_of (Q := fun x y => Two p S' x y ∧
      bytesAt x.mem (pa x (sc oSA4)) 102 = bytesAt y.mem (pa y (sc oSA4)) 102) ?_
      (fun _ _ _ _ hp hp' hq ⟨⟨_,_,_,h⟩,sd⟩ ⟨⟨_,_,_,h'⟩,sd'⟩ =>
        ⟨kc_two hF hp hp' hq h.kc h'.kc,Seeds.same (rho_pub hq) sd sd'⟩)⟩
  · have L := h.kc.lay hF hp
    refine WP.seq (WP.mono (rej3At_ok hP.s64 hP.rej3 L hc) fun u ⟨hP2,h24,hred,hout⟩ => ?_)
    have hr : (u.gpr .x0).setWidth 32=0 ∨ (u.gpr .x0).setWidth 32=1 := by
      rcases hout with ⟨h1,_⟩ | ⟨h0,_⟩
      exacts [.inr h1,.inl h0]
    refine WP.mono (mask_tail_ok (L.post hP2) (a := wP p nr e) (n := 3) (by decide) (by decide) (by rw [ea]; layd) (by rw [ea]; layd) hr)
      fun t ⟨hP3,e24,hco⟩ => ?_
    rw [show pa u (wP p nr e) = pa s (wP p nr e) from sc_pa hP2 _] at hco
    rw [h24] at e24
    obtain ⟨A',R',h'⟩ := KR.advance hF hp he hw h sd
      (PPostB.app hP2 hP3 (wP_bases _))
      (((chk_window hF hℓ hw hnr).append (ws₁ := [_]) (chk_sampler hF (Nat.le_trans (Nat.le_add_right _ _) hw)
        hnr)).append (ws₁ := [_,_]) (chk_window hF hℓ hw hnr)) hr e24 hco hred hout
    exact ⟨A',S,R',h'⟩
  · have ok := fun x (L : Lay S' kgR (kgW p) x) => WP.mono (rej3At_ok hP.s64 hP.rej3 L hc)
      fun _ h => (⟨_,h.1⟩ : ∃ W,PostB S' x _ W)
    exact RelCT.seq (postDepQ (F := fun x x' => ∃ W,PostB S' x x' W)
      (rej3At_tr hP.rej3 hP.rej3Ret (kgOk p) hc (fun _ _ h => ⟨h.1.lx,h.1.ly,h.2,h.1.same⟩))
      (fun x y h => ⟨ok x h.1.lx,ok y h.1.ly⟩) fun _ _ _ _ h ⟨_,hx⟩ ⟨_,hy⟩ hr => ⟨(h.1.post hx hy).x26,hr⟩)
      (show RelCT isa MaskPub (.seq (.block and24) (mask3 (wP p nr e))) fun _ _ => True by
        rw [ea]; exact mask3_tr (by omega_using [hq, hk, hl]))

theorem expA3_piece {e nr : Nat} (he : e+3≤p.k*p.ℓ) (hnr : nr≤p.k) (hℓ : p.ℓ*nr≤e) (hw : e+3≤p.ℓ*nr+14) :
    Piece p S' (KRx p ⟨e,nr,none⟩ p.ℓ nr) (KRx p ⟨e+3,nr,none⟩ p.ℓ nr) (expA3 P p nr e) :=
  Piece.seq (matrixIdx_piece hF (c := ⟨e,nr,none⟩) (by dsimp only; omega_using [he]) hnr)
    (matrixThree_piece hP hF he hnr hℓ hw)

/-- Two entries beside `n` blocks of `pk`, which the rows so far have written. -/
theorem matrixTwo_piece {e nr d n : Nat} (he : e+2≤p.k*p.ℓ) (hnr : nr≤p.k) (hℓ : p.ℓ*nr≤e) (hw : e+2≤p.ℓ*nr+14) (h1 : 1≤n) (h5 : n≤5)
    (hd : 136*(d+n)≤32+320*nr) :
    Piece p S' (fun σ s => KRx p ⟨e,nr,some d⟩ p.ℓ nr σ s ∧ Seeds p σ e 3 s) (KRx p ⟨e+2,nr,some (d+n)⟩ p.ℓ nr)
      (.seq (rej2AbsorbAt P (sc (oR4 p)) (sc oSA4) (wP p nr e) (.x25,136*d) n)
        (.seq (.block and24) (maskPub (wP p nr e) 512))) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := kg_eq p
  have hpk := hF.pk
  obtain ⟨q,hq,ea⟩ := wP_next hℓ hw
  have hc : rej2Chk kgR (kgW p) (sc oSA4) (wP p nr e) (sc (oR4 p)) (.x25,136*d) n = true := by
    have hdl : 136*d+n*136≤p.pkLen := by rw [hpk]; omega_using [hd, hnr]
    unfold rej2Chk; rw [ea]; lay [hdl]
  refine ⟨fun σ s hp ⟨⟨A,S,R,h⟩,sd⟩ => ?_,rel_of (Q := fun x y => Two p S' x y ∧
      bytesAt x.mem (pa x (sc oSA4)) 68 = bytesAt y.mem (pa y (sc oSA4)) 68) ?_
      (fun _ _ _ _ hp hp' hq ⟨⟨_,_,_,h⟩,sd⟩ ⟨⟨_,_,_,h'⟩,sd'⟩ =>
        ⟨kc_two hF hp hp' hq h.kc h'.kc,Seeds.same (n := 2) (rho_pub hq) (fun k hk => sd k (Nat.lt_succ_of_lt hk))
          fun k hk => sd' k (Nat.lt_succ_of_lt hk)⟩)⟩
  · have L := h.kc.lay hF hp
    refine WP.seq (WP.mono (rej2AbsorbAt_ok hP.s64 hP.rej2 L hc h1 h5) fun u ⟨hP2,h24,⟨hred,hout⟩,hst⟩ => ?_)
    have L2 := L.post hP2
    have hr : (u.gpr .x0).setWidth 32=0 ∨ (u.gpr .x0).setWidth 32=1 := by
      rcases hout with ⟨h1,_⟩ | ⟨h0,_⟩
      exacts [.inr h1,.inl h0]
    refine WP.mono (mask_tail_ok L2 (a := wP p nr e) (n := 2) (by decide) (by decide) (by rw [ea]; layd) (by rw [ea]; layd) hr)
      fun t ⟨hP3,e24,hco⟩ => ?_
    rw [show pa u (wP p nr e) = pa s (wP p nr e) from sc_pa hP2 _] at hco
    rw [h24] at e24
    have hP13 := PPostB.app hP2 hP3 (wP_bases _)
    have hW := ((chk_window hF hℓ hw hnr).append (ws₁ := [_]) (chk_sampler hF (Nat.le_trans (Nat.le_add_right _ _) hw)
        hnr)).append (ws₁ := [_,_]) (chk_window hF hℓ hw hnr)
    obtain ⟨A',R',h'⟩ := KR.advance hF hp he hw h (fun k hk => sd k (Nat.lt_succ_of_lt hk)) hP13 hW hr e24 hco hred hout
    refine ⟨A',S,R',h'.withH hd ?_⟩
    have hz : keepB kgR (kgW p) [(wP p nr e,64*(16*2))] (sc (oTr p)) 200 = true := by rw [ea]; layd
    have e1 : stateAt t.mem (pa t (sc (oTr p))) = stateAt u.mem (pa u (sc (oTr p))) := by
      rw [hP3.pa (L2.keepBs hz)]
      exact Proof.Sha3.AArch64.Instances.stateAt_frame hP3.frame (L2.fdisj hz)
    have ea : pa s (sc (oR4 p))+4016 = pa s (sc (oTr p)) := sc_add _ _ _
    rw [ea] at hst
    rw [e1,sc_pa hP2,hst _ (by rw [Proof.MlKem.bytesAt_length]; exact Nat.mul_mod_right _ _) (h.hs d rfl).2,
      ← Proof.MlKem.bytesAt_take _ _ hd,L.keepBytes hP13 hW.pks,Proof.MlKem.bytesAt_take _ _ hd,
      Nat.mul_add,Proof.MlKem.bytesAt_add,pa_zero]
  · have ok := fun x (L : Lay S' kgR (kgW p) x) => WP.mono (rej2AbsorbAt_ok hP.s64 hP.rej2 L hc h1 h5)
      fun _ h => (⟨_,h.1⟩ : ∃ W,PostB S' x _ W)
    exact RelCT.seq (postDepQ (F := fun x x' => ∃ W,PostB S' x x' W)
      (rej2AbsorbAt_tr hP.rej2 hP.rej2Ret (kgOk p) hc h1 h5 (fun _ _ h => ⟨h.1.lx,h.1.ly,h.2,h.1.same⟩))
      (fun x y h => ⟨ok x h.1.lx,ok y h.1.ly⟩) fun _ _ _ _ h ⟨_,hx⟩ ⟨_,hy⟩ hr => ⟨(h.1.post hx hy).x26,hr⟩)
      (show RelCT isa MaskPub (.seq (.block and24) (maskPub (wP p nr e) 512)) fun _ _ => True by
        rw [ea]; exact maskPub_tr (by decide) (by omega_using [hq, hk, hl]))

theorem expA2_piece {e nr d n : Nat} (he : e+2≤p.k*p.ℓ) (hnr : nr≤p.k) (hℓ : p.ℓ*nr≤e) (hw : e+2≤p.ℓ*nr+14) (h1 : 1≤n) (h5 : n≤5)
    (hd : 136*(d+n)≤32+320*nr) :
    Piece p S' (KRx p ⟨e,nr,some d⟩ p.ℓ nr) (KRx p ⟨e+2,nr,some (d+n)⟩ p.ℓ nr) (expA2 P p nr e d n) :=
  Piece.seq (matrixIdx_piece hF (c := ⟨e,nr,some d⟩) (by dsimp only; omega_using [he]) hnr)
    (matrixTwo_piece hP hF he hnr hℓ hw h1 h5 hd)

end

end VG.Proof.MlDsa.AArch64.KeyGen.Optimized

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/KeyGen/OptimizedRowPieces.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.KeyGen (dotK tK t1K t0K)

abbrev RowI (p : Params) (c : Cur) (i : Nat) (f : (Nat → Poly) → (Nat → IPoly) → State → Prop) (σ s : State) : Prop :=
  ∃ A S R, KR p c σ A S R p.ℓ i s ∧ f A S s

section
variable {S' : Nat} {p : Params} (hF : PFacts p) {i : Nat} (hi : i<p.k)
include hF hi

theorem pack_piece {c : Cur} (nm : String) : Piece p S' (RowI p c i (tIs p fun A S => nttInv (dotK p A S i p.ℓ)))
    (KRx p c p.ℓ (i + 1)) (Impl.MlDsa.AArch64.Call.callAt nm Impl.MlDsa.AArch64.Optimized.RowPack.code (Optimized.RowPack.callArgs (tP p)
      (sP (p.ℓ + i)) (.x25, 32 + 320 * i) (.x27, oT0 p + 416 * i))) := by
  refine ⟨fun _ _ hp ⟨A, S, R, h, ht⟩ => WP.mono (pack_ok hF hp hi h ht nm) fun _ h => ⟨A, S, R, h⟩, ?_⟩
  refine rel_of (Q := fun x y => Two p S' x y ∧
    (Reduced x.mem (pa x (tP p)) ∧ Reduced x.mem (pa x (sP (p.ℓ + i)))) ∧
    (Reduced y.mem (pa y (tP p)) ∧ Reduced y.mem (pa y (sP (p.ℓ + i))))) ?_
    fun _ _ _ _ p₁ p₂ pub ⟨_, _, _, h₁, t₁⟩ ⟨_, _, _, h₂, t₂⟩ =>
      ⟨kc_two hF p₁ p₂ pub h₁.kc h₂.kc, ⟨t₁.1, (h₁.s2 i hi).1⟩, ⟨t₂.1, (h₂.s2 i hi).1⟩⟩
  exact Optimized.RowPack.call_tr (kgOk p) (pack_chk hF hi) nm fun x y h => ⟨h.1.lx, h.1.ly, h.2.1, h.2.2, h.1.same⟩

end
end VG.Proof.MlDsa.AArch64.KeyGen.Optimized
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/KeyGen/OptimizedDotTiming.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Spec.MlDsa VG.Impl.MlDsa.AArch64.KeyGen
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG.Impl.MlDsa.AArch64.Call (Arg)
open VG.Proof.MlDsa.KeyGen (dotK)

private theorem slot_add (s : State) (b j : Nat) :
    pa s (VG.Impl.MlDsa.AArch64.Call.sc (oP (b+j))) =
      pa s (VG.Impl.MlDsa.AArch64.Call.sc (oP b))+BitVec.ofNat 64 (1024*j) := by
  simp only [pa,oP,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

theorem dotRow_ready {p : Params} (hF : PFacts p) {S' : Nat} {σ s : State} {c : Cur}
    (hp : kgPre p S' σ) {i : Nat} (hr : c.r≤i) (he : p.ℓ*(i+1) ≤ c.e)
    (h : KRx p c p.ℓ i σ s) (roots : Sign.StaticRoots S' s) :
    DotCallReady p.ℓ (tP p) (wP p c.r (p.ℓ*i)) (sP 0) (VG.Impl.MlDsa.AArch64.Call.sc oSS) s := by
  obtain ⟨A,T,R,h⟩ := h
  refine optimizedDotReady hF (optimizedDotChk_ok hF hr (Nat.le_trans he h.hw.2)) hp h.kc roots ?_ ?_
  · intro j hj
    have hm := Nat.mul_le_mul_left p.ℓ hr
    have hv := h.aS _ (Nat.le_trans hm (Nat.le_add_right _ j)) (idx_e he hj)
    rw [← wP_poly4 hm] at hv
    exact hv.1
  · intro j hj
    have hv := h.s1 j hj
    simp only [ite_eq_left hj] at hv
    rw [← Nat.zero_add j] at hv
    change LazyPolyIs s.mem (pa s (VG.Impl.MlDsa.AArch64.Call.sc (oP (0+j)))) (ntt (toRq (T (0+j)))) at hv
    rw [slot_add] at hv
    have hv' : LazyPolyIs s.mem (pa s (sP 0)+BitVec.ofNat 64 (1024*j)) (ntt (toRq (T j))) := by
      simpa only [Nat.zero_add] using hv
    exact hv'.bound

theorem dotRow_tr {p : Params} (hF : PFacts p) {S' : Nat} {i : Nat} {c : Cur} (hr : c.r≤i) (he : p.ℓ*(i+1) ≤ c.e) :
    RelCT isa (RootPair p S' (KRx p c p.ℓ i))
      (Impl.MlDsa.AArch64.KeyGen.Optimized.dotRow p c.r i) fun _ _=>True := by
  have hn : p.ℓ=4∨p.ℓ=5∨p.ℓ=7 := by rcases hF.mem with rfl|rfl|rfl <;> decide
  apply dotAt_tr (S:=S') hn
    (ptr_ok (show Reg.x26∈keptRegs from by decide))
    (ptr_ok (show Reg.x26∈keptRegs from by decide))
    (ptr_ok (show Reg.x26∈keptRegs from by decide))
    (ptr_ok (show Reg.x26∈keptRegs from by decide))
  rintro x y ⟨⟨σ,τ,hσ,hτ,pub,⟨hx,rx⟩,⟨hy,ry⟩⟩,et⟩
  obtain ⟨A,T,R,hx'⟩ := hx
  obtain ⟨B,U,V,hy'⟩ := hy
  have ht := kc_two hF hσ hτ pub hx'.kc hy'.kc
  exact ⟨dotRow_ready hF hσ hr he ⟨A,T,R,hx'⟩ rx,
    dotRow_ready hF hτ hr he ⟨B,U,V,hy'⟩ ry,
    ht.same.pa (show Reg.x26∈bases from by decide),ht.same.pa (show Reg.x26∈bases from by decide),ht.same.pa (show Reg.x26∈bases from by decide),ht.same.pa (show Reg.x26∈bases from by decide),
    ht.same.2,et.2⟩

theorem dotRow_relCT {p : Params} (hF : PFacts p) {S' : Nat} {i : Nat} (hi : i<p.k) {c : Cur} (hr : c.r≤i) (he : p.ℓ*(i+1) ≤ c.e) :
    RelCT isa (RootPair p S' (KRx p c p.ℓ i))
      (Impl.MlDsa.AArch64.KeyGen.Optimized.dotRow p c.r i)
      (RootPair p S' (RowI p c i (tIs p fun A T=>nttInv (dotK p A T i p.ℓ)))) := by
  apply rootPair_progress (ht:=dotRow_tr hF hr he)
  rintro σ s hp ⟨A,T,R,h⟩ roots
  exact WP.mono (dotRow_value hF hp hi hr he h roots) fun t ⟨ht,rt,hv⟩=>⟨⟨A,T,R,ht,hv⟩,rt⟩

end VG.Proof.MlDsa.AArch64.KeyGen.Optimized
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/KeyGen/OptimizedRowTiming.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Spec.MlDsa VG.Impl.MlDsa.AArch64.KeyGen

/-- A row whose entries of `Â` are there. -/
theorem row_piece {S' : Nat} (hS' : S' < 2 ^ 64) {p : Params} (hF : PFacts p) {i : Nat} (hi : i<p.k)
    {c : Cur} (hr : c.r≤i) (he : p.ℓ*(i+1) ≤ c.e) (hd : 16*(Impl.MlDsa.AArch64.KeyGen.Optimized.row p c.r i).aarch64Depth≤S') :
    RPiece p S' (KRx p c p.ℓ i) (KRx p c p.ℓ (i+1)) (Impl.MlDsa.AArch64.KeyGen.Optimized.row p c.r i) := by
  have hd' : (Impl.MlDsa.AArch64.KeyGen.Optimized.row p c.r i).aarch64Depth≤S'/16 :=
    (Nat.le_div_iff_mul_le (by decide : 0<16)).mpr (by simpa only [Nat.mul_comm] using hd)
  simp only [Impl.MlDsa.AArch64.KeyGen.Optimized.row,Code.aarch64Depth,Nat.max_le] at hd'
  have hrem := Nat.div_mul_le_self S' 16
  refine ⟨fun σ s hp ⟨A,S,R,h⟩ roots => WP.mono (row_ok hS' hF hp hi hr he h roots hd) fun t ht => ⟨⟨A,S,R,ht.1⟩,ht.2⟩, ?_⟩
  unfold Impl.MlDsa.AArch64.KeyGen.Optimized.row
  exact (dotRow_relCT hF hi hr he).seq (RPiece.of (pack_piece hF hi _) (Nat.le_trans (Nat.mul_le_mul_left 16 hd'.2) (by omega)) hS').tr

end VG.Proof.MlDsa.AArch64.KeyGen.Optimized
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/KeyGen/OptimizedNttTiming.lean`, which only this module imported.
section

section

namespace VG.Proof.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Spec.MlDsa VG.Impl.MlDsa.AArch64.KeyGen
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Impl.MlDsa.AArch64.Call (Arg)

theorem nttSecret_ready {p : Params} (hF : PFacts p) {S' : Nat} {σ s : State}
    (hp : kgPre p S' σ) {j : Nat} (hj : j<p.ℓ)
    (h : KRx p ⟨0,0,none⟩ j 0 σ s) (roots : Sign.StaticRoots S' s) :
    NttCallReady (sP j) s := by
  obtain ⟨A,T,R,h⟩ := h
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := kg_eq p
  have L := h.kc.lay hF hp
  have hr : inB (kgR++kgW p) (sP j) 1024=true := by layd
  have hw : inB (kgW p) (sP j) 1024=true := by layd
  have hv := h.s1 j hj
  simp only [ite_eq_right (Nat.lt_irrefl j)] at hv
  exact ⟨L.nwp hr,roots.nttTableAt (L.inW hw),hv.1,
    Covers.cons roots.forward.readable (L.cR hr),L.cW hw⟩

theorem nttSecret_tr {p : Params} (hF : PFacts p) {S' : Nat} {j : Nat} (hj : j<p.ℓ) :
    RelCT isa (RootPair p S' (KRx p ⟨0,0,none⟩ j 0))
      (Impl.MlDsa.AArch64.KeyGen.Optimized.nttSecret j) fun _ _ => True := by
  apply lazyNttAt_tr (S := S') (show (Arg.ptr (sP j)).Ok from ptr_ok (show Reg.x26∈keptRegs from by decide))
  rintro x y ⟨⟨σ,τ,hσ,hτ,pub,⟨hx,rx⟩,⟨hy,ry⟩⟩,et⟩
  obtain ⟨A,T,R,hx'⟩ := hx
  obtain ⟨B,U,V,hy'⟩ := hy
  have ht := kc_two hF hσ hτ pub hx'.kc hy'.kc
  exact ⟨nttSecret_ready hF hσ hj ⟨A,T,R,hx'⟩ rx,
    nttSecret_ready hF hτ hj ⟨B,U,V,hy'⟩ ry,
    ht.same.pa (show Reg.x26∈bases from by decide),ht.same.2,et.1⟩

theorem nttSecret_piece {p : Params} (hF : PFacts p) {S' : Nat} {j : Nat} (hj : j<p.ℓ) :
    RPiece p S' (KRx p ⟨0,0,none⟩ j 0) (KRx p ⟨0,0,none⟩ (j+1) 0) (Impl.MlDsa.AArch64.KeyGen.Optimized.nttSecret j) :=
  .of_tr (fun _ _ hp ⟨A,T,R,h⟩ roots => WP.mono (nttSecret_ok hF hp hj h roots) fun _ ht => ⟨⟨A,T,R,ht.1⟩,ht.2⟩)
    (nttSecret_tr hF hj)

end VG.Proof.MlDsa.AArch64.KeyGen.Optimized
end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen
open VG.Impl.MlDsa.AArch64.KeyGen.Optimized
open VG.Impl.MlDsa.AArch64.Call (sc seqR)
open VG.Spec.MlDsa (Params Poly IPoly)
open VG.Proof.MlDsa (PolyIs poly4)
open VG.Proof.MlDsa.KeyGen (ifp ifn)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.AArch64.Message (DLe)

/-! ## The entries that are left after some rows -/

theorem shift_dle (p : Params) (r n e : Nat) : DLe 5 (shift p r n e) := by
  unfold shift Impl.MlDsa.AArch64.PreparedKey.copy
  repeat' split
  all_goals dle_tac

section
variable {S' : Nat} {p : Params} (hF : PFacts p) {r n e : Nat} {h : Option Nat} (hr : r+n ≤ p.k) (h1 : p.ℓ*(r+n) ≤ e)
  (h2 : e ≤ p.ℓ*r+14) (h4 : n = 0 ∨ e ≤ p.ℓ*(r+n)+p.ℓ)
include hF hr h1 h2 h4

theorem shift_ok {σ : State} (hp : kgPre p S' σ) {s : State} (hK : KRx p ⟨e, r, h⟩ p.ℓ (r+n) σ s) :
    WP isa (shift p r n e) s (KRx p ⟨e, r+n, h⟩ p.ℓ (r+n) σ) := by
  obtain ⟨A, S, R, hR⟩ := hK
  have hs : p.ℓ*(r+n) = p.ℓ*r+p.ℓ*n := Nat.mul_add _ _ _
  unfold shift
  by_cases h0 : n = 0 ∨ e = p.ℓ*(r+n)
  · rw [ifp h0]
    refine WP.block_nil ⟨A, S, R, hR.kc, hR.x24, hR.he, ⟨h1, (by omega_using [hs, h2] : e ≤ p.ℓ*(r+n)+14)⟩, hR.good, hR.small,
      fun x h1' h2' => ?_, hR.s2, hR.s1, hR.pk0, hR.sk0, hR.sk1, hR.packs, hR.rows, hR.sa, hR.hs⟩
    rcases h0 with rfl | h0
    · exact hR.aS x h1' h2'
    · exact absurd h2' (by rw [h0]; exact Nat.not_lt.mpr h1')
  rw [ifn h0]
  have hl := hF.l; have hk := hF.k; have hkl := hF.kl; have hsc := kg_eq p
  have hnl : p.ℓ ≤ p.ℓ*n := Nat.le_mul_of_pos_right _ (by omega_using [h0])
  obtain ⟨L, hL⟩ : ∃ L, e = p.ℓ*(r+n)+L := ⟨e-p.ℓ*(r+n), by omega_using [h1]⟩
  have hL0 : 0 < L := by omega_using [h0, hL]
  have hLl : L ≤ p.ℓ*n := by omega_using [h4, h0, hL, hnl]
  have hw : p.ℓ*n+L ≤ 14 := by omega_using [h2, hL, hs]
  rw [show e-p.ℓ*(r+n) = L by omega_using [hL]]
  have hc := chk_window (e := p.ℓ*r) (n := L) (h := h) hF (Nat.le_refl _) (by omega_using [hw]) hr
  have Y := hR.kc.lay hF hp
  have pd : wP p r (p.ℓ*r) = sc (oP (p.ℓ+p.k+1)) := by
    unfold wP; exact congrArg (fun q => sc (oP (p.ℓ+p.k+1+q))) (Nat.sub_self _)
  have ps : wP p r (p.ℓ*(r+n)) = sc (oP (p.ℓ+p.k+1+p.ℓ*n)) := by
    unfold wP; exact congrArg (fun q => sc (oP (p.ℓ+p.k+1+q))) (by omega_using [hs])
  have hk' : PreparedKey.copyChk kgR (kgW p) (wP p r (p.ℓ*r)) (wP p r (p.ℓ*(r+n))) (1024*L) = true := by
    rw [pd, ps]
    generalize p.ℓ*n = x at hLl hw
    unfold PreparedKey.copyChk
    lay
  refine WP.mono (PreparedKey.copy_ok Y hk') fun s' ⟨hP, h24, hcp⟩ => ?_
  have h0' : KR p ⟨p.ℓ*r, r, h⟩ σ A S R p.ℓ (r+n) s := ⟨hR.kc, hR.x24, Nat.le_trans hR.hw.1 hR.he,
    ⟨Nat.le_refl _, Nat.le_add_right _ _⟩,
    hR.good.imp_left fun ⟨hv, b, hb, hbS⟩ => ⟨hv, b, fun x hx => hb x (Nat.lt_of_lt_of_le hx hR.hw.1), hbS⟩,
    hR.small, fun x a b => absurd b (Nat.not_lt.mpr a), hR.s2, hR.s1, hR.pk0, hR.sk0, hR.sk1, hR.packs, hR.rows, hR.sa, hR.hs⟩
  have kn := h0'.keep hF hp hP h24 hc
  refine ⟨A, S, R, kn.kc, kn.x24, hR.he, ⟨h1, (by omega_using [hs, h2] : e ≤ p.ℓ*(r+n)+14)⟩, hR.good, kn.small,
    fun x h1' h2' => ?_, kn.s2, kn.s1, kn.pk0, kn.sk0, kn.sk1, kn.packs, kn.rows, kn.sa, kn.hs⟩
  obtain ⟨j, rfl⟩ : ∃ j, x = p.ℓ*(r+n)+j := ⟨x-p.ℓ*(r+n), by omega_using [show p.ℓ*(r+n) ≤ x from h1']⟩
  have hj : j < L := by omega_using [show p.ℓ*(r+n)+j < e from h2', hL]
  have hm : p.ℓ*r ≤ p.ℓ*(r+n) := Nat.mul_le_mul_left _ (Nat.le_add_right r n)
  have ho := hR.aS (p.ℓ*(r+n)+j) (Nat.le_trans hm (Nat.le_add_right _ _)) h2'
  have ed : wP p (r+n) (p.ℓ*(r+n)+j) = wP p r (p.ℓ*r+j) := by
    unfold wP; exact congrArg (fun q => sc (oP (p.ℓ+p.k+1+q))) (by omega_using [])
  show PolyIs s'.mem (pa s' (wP p (r+n) (p.ℓ*(r+n)+j))) _
  rw [ed, show pa s' (wP p r (p.ℓ*r+j)) = pa s (wP p r (p.ℓ*r+j)) from sc_pa hP _, ← wP_poly4 (Nat.le_refl _)]
  rw [← wP_poly4 hm] at ho
  have hj' : 1024*j+1024 ≤ 1024*L := by omega_using [hj]
  exact Proof.MlDsa.PreparedKey.polyIs_of_copy (by
    unfold poly4
    rw [← Proof.MlKem.bytesAt_slice _ _ hj', ← Proof.MlKem.bytesAt_slice _ _ hj']
    exact congrArg (fun l : List Byte => List.take 1024 (List.drop (1024*j) l)) hcp) ho

theorem shift_piece : Piece p S' (KRx p ⟨e, r, h⟩ p.ℓ (r+n)) (KRx p ⟨e, r+n, h⟩ p.ℓ (r+n)) (shift p r n e) := by
  refine ⟨fun _ _ hp h => shift_ok hF hr h1 h2 h4 hp h, rel_of (Q := Two p S') ?_
    fun _ _ _ _ p₁ p₂ pub ⟨_, _, _, h₁⟩ ⟨_, _, _, h₂⟩ => kc_two hF p₁ p₂ pub h₁.kc h₂.kc⟩
  unfold shift
  by_cases h0 : n = 0 ∨ e = p.ℓ*(r+n)
  · rw [ifp h0]
    exact block_nomem_tr fun i hi _ => absurd hi List.not_mem_nil
  rw [ifn h0]
  exact taintRel [.x25, .x26, .x27] (fun x y h => h.bases) (PreparedKey.copyT (by decide) (by decide) _ _ _)

end

/-! ## The schedule -/

/-- The entries of a batch are in `Â`, and the blocks that it absorbs, if the hash has started, are written. -/
def kindOk (p : Params) (e r : Nat) : Option Nat → Batch.Kind → Bool
  | none, .three => decide (e+3 ≤ p.k*p.ℓ)
  | some d, .two m => decide (e+2 ≤ p.k*p.ℓ ∧ 1 ≤ m ∧ m ≤ 5 ∧ 136*(d+m) ≤ 32+320*r)
  | _, _ => false

/-- What a schedule must satisfy, with `e` entries of `Â`, `r` rows and `h` blocks absorbed, if the hash has started:
every batch samples entries that are in `Â` and fit, absorbs blocks of `pk` that are written, and is followed by rows
whose entries are there; and in the end there are `E` entries, `R` rows and `H` blocks. -/
def batchesOk (p : Params) (E R : Nat) (H : Option Nat) : List Batch → Nat → Nat → Option Nat → Bool
  | [], e, r, h => decide (e = E ∧ r = R ∧ h = H)
  | b :: l, e, r, h => decide (p.ℓ*r ≤ e ∧ r+b.n ≤ p.k ∧ e+b.kind.num ≤ p.ℓ*r+14 ∧ p.ℓ*(r+b.n) ≤ e+b.kind.num ∧
      (b.n = 0 ∨ e+b.kind.num ≤ p.ℓ*(r+b.n)+p.ℓ) ∧ kindOk p e r h b.kind = true) &&
      batchesOk p E R H l (e+b.kind.num) (r+b.n) (h.map (·+b.kind.blocks))

/-- The schedules are good. -/
theorem plan_ok {p : Params} (hF : PFacts p) : (rowsOf (plan p).first ≤ p.k ∧ 136*planBlocks p ≤ p.pkLen) ∧
    batchesOk p (entries (plan p).first) (rowsOf (plan p).first) none (plan p).first 0 0 none = true ∧
    batchesOk p (p.k*p.ℓ) p.k (some (planBlocks p)) (plan p).hash (entries (plan p).first) (rowsOf (plan p).first)
      (some 0) = true := by
  rcases hF.mem with rfl|rfl|rfl <;> decide

variable (v : Proof.Sha3.AArch64.Permutation)

theorem depth80 {c : Prog isa} (h : DLe 5 c) : 16*c.aarch64Depth ≤ 80 := Nat.mul_le_mul_left 16 h.le

theorem rows_piece {p : Params} (hF : PFacts p) {c : Cur} {n : Nat} (hr : c.r+n ≤ p.k) (he : p.ℓ*(c.r+n) ≤ c.e) :
    RPiece p 80 (KRx p c p.ℓ c.r) (KRx p c p.ℓ (c.r+n)) (seqR (row p c.r) c.r n) :=
  RPiece.seqR (I := fun i => KRx p c p.ℓ i) n c.r fun i h0 hi => row_piece (by decide) hF (by omega_using [hr, hi]) h0
    (Nat.le_trans (Nat.mul_le_mul_left _ (show i+1 ≤ c.r+n by omega_using [hi])) he) (depth80 (row_dle hF.mem c.r i))

theorem batches_piece {p : Params} (hF : PFacts p) {E R : Nat} {H : Option Nat} :
    ∀ (l : List Batch) {e r : Nat} {h : Option Nat}, batchesOk p E R H l e r h = true →
      RPiece p 80 (KRx p ⟨e, r, h⟩ p.ℓ r) (KRx p ⟨E, R, H⟩ p.ℓ R) (batches (primitives v.callee) p l e r (h.getD 0))
  | [], e, r, h, hB => by
    obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true hB
    exact .of ⟨fun _ _ _ h => WP.block_nil h, RelCT.block_nil fun _ _ _ => trivial⟩ (Nat.zero_le _) (by decide)
  | b :: l, e, r, h, hB => by
    rw [batchesOk, Bool.and_eq_true] at hB
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := of_decide_eq_true hB.1
    have hr : r ≤ p.k := Nat.le_trans (Nat.le_add_right _ _) h2
    have hN := batches_piece hF l hB.2
    have eN : (h.map (·+b.kind.blocks)).getD 0 = h.getD 0+b.kind.blocks := by
      obtain ⟨k, n⟩ := b
      cases h <;> cases k <;> first | rfl | exact absurd h6 Bool.false_ne_true
    rw [eN] at hN
    refine RPiece.seq (J := KRx p ⟨e+b.kind.num, r, h.map (·+b.kind.blocks)⟩ p.ℓ r) ?_
      ((rows_piece (c := ⟨e+b.kind.num, r, h.map (·+b.kind.blocks)⟩) hF h2 h4).seq
        ((RPiece.of (shift_piece hF h2 h4 h3 h5) (depth80 (shift_dle _ _ _ _)) (by decide)).seq hN))
    obtain ⟨k, n⟩ := b
    cases h <;> cases k
    · exact .of (expA3_piece primitives_ok hF (of_decide_eq_true h6) hr h1 h3) (depth80 (expA3_dle v p _ _)) (by decide)
    · exact absurd h6 Bool.false_ne_true
    · exact absurd h6 Bool.false_ne_true
    · obtain ⟨g1, g2, g3, g4⟩ := of_decide_eq_true h6
      exact .of (expA2_piece primitives_ok hF g1 hr h1 h3 g2 g3 g4) (depth80 (expA2_dle v p _ _ _ _)) (by decide)

theorem rest_piece {p : Params} (hF : PFacts p) :
    RPiece p 80 (fun σ s => KSamp p σ (p.ℓ+p.k) s ∧ MatrixPrefixes p σ 3 s) (KFin p)
      (restWith v.callee (primitives v.callee) p) := by
  obtain ⟨⟨hr, hb⟩, hB, hH⟩ := plan_ok hF
  unfold restWith
  refine (RPiece.of (copies_piece hF) (Nat.zero_le _) (by decide)).seq
    (RPiece.seq (J := KRx p ⟨0, 0, none⟩ p.ℓ 0) ?_ ((batches_piece v hF _ hB).seq
      ((RPiece.of (trStart_piece hF hr) (Nat.zero_le _) (by decide)).seq ((batches_piece v hF _ hH).seq
        ((RPiece.of (trMove_piece hF) (Nat.zero_le _) (by decide)).seq
          (RPiece.of (trHash_piece hF (by decide) (by decide) hb) (depth80 (trHash_dle v p)) (by decide)))))))
  have := RPiece.seqR (S := 80) (I := fun j => KRx p ⟨0, 0, none⟩ j 0) p.ℓ 0 fun j _ hj => nttSecret_piece hF (by omega_using [hj])
  simpa only [Nat.zero_add] using this

theorem prefix_piece {p : Params} (hF : PFacts p) :
    RPiece p 80 (fun σ s => s=σ) (fun σ s => KSamp p σ (p.ℓ+p.k) s ∧ MatrixPrefixes p σ 3 s) (prefixWith v.callee p) :=
  .of (Piece.seq (enter_piece hF) (Piece.seq (pro_piece hF) (Piece.seq (seeds_piece hF (by decide) (by decide))
    (Piece.seq ((secrets_piece v.callee hF 80 (by decide)).mono (fun _ _ _ h => KSamp.zero h.1 h.2) fun _ _ _ h => h)
      (matrixPrefixes_piece hF))))) (depth80 (prefix_dle v (eta24 hF))) (by decide)

/-- The selected key-generation computation retains the original outcome and
ABI. Immutable tables are the only additional entry resources. -/
theorem codeWith_ok {p : Params} (hF : PFacts p)
    {s : State} (hp : kgPre p 80 s) (roots : Sign.StaticRoots 80 s) :
    WP isa (codeWith v.callee (primitives v.callee) p) s fun t =>
      abiPreserved s t ∧ (Spec.MlDsa.keyGenContract p AArch64.abi 80).post s t :=
  WP.seq (WP.mono ((prefix_piece v hF).ok s s hp rfl roots) fun u hu =>
    WP.seq (WP.mono ((rest_piece v hF).ok s u hp hu.1 hu.2) fun w hw => (epi_piece hF).ok s w hp hw.1))

theorem codeWith_ct {p : Params} (hF : PFacts p) :
    ConstantTime isa (fun s => kgPre p 80 s ∧ Sign.StaticRoots 80 s)
      (fun s t => kgPub p 80 s t ∧ TableEq s t) (codeWith v.callee (primitives v.callee) p) := by
  have ht : RelCT isa (RootPair p 80 (fun σ s => s=σ))
      (codeWith v.callee (primitives v.callee) p) (fun _ _ => True) :=
    (prefix_piece v hF).tr.seq ((rest_piece v hF).tr.seq (RelCT.mono (epi_piece hF).tr
      (fun _ _ ⟨⟨σ,τ,hσ,hτ,pub,hx,hy⟩,_⟩ => ⟨σ,τ,hσ,hτ,pub,hx.1,hy.1⟩) fun _ _ h => h))
  intro s t tr ur s' t' hs ht' pub es et
  exact (ht _ _ _ _ _ _ ⟨⟨s,t,hs.1,ht'.1,pub.1,⟨rfl,hs.2⟩,⟨rfl,ht'.2⟩⟩,pub.2⟩ es et).1

end VG.Proof.MlDsa.AArch64.KeyGen.Optimized

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen.Optimized
open VG.Proof.MlDsa.AArch64.Sign (signRootConsts signRootConsts_eq)

theorem keyGen_verified (v : Proof.Sha3.AArch64.Permutation) {p : Params}
    (hp : p=mlDsa44∨p=mlDsa65∨p=mlDsa87) :
    Verified target (keyGenWith v.callee p) (keyGenContract p (abi.withConsts signRootConsts) 80) := by
  have hF := pfacts hp
  refine ⟨?_,?_,⟨keyGenSat p,keyGen_sat hp (.inl rfl)⟩⟩
  · intro s h
    obtain ⟨pre,roots⟩ := staticRoots_entry (by decide) h
    exact codeWith_ok v hF pre roots
  · intro s t tr ur s' t' hσ hτ pub es et
    have preσ := staticRoots_entry (by decide) hσ
    have preτ := staticRoots_entry (by decide) hτ
    have pb : kgPub p 80 s t ∧ TableEq s t := by
      sig_pub_keep [keyGenContract,keyGenSig,abi,argRegs,Abi.withConsts,signRootConsts_eq] at pub
      obtain ⟨hsp,hd,hf,hi,hb,h0,h1,h2,h3⟩ := pub
      refine ⟨?_,hf,hi⟩
      dsimp only [kgPub]
      sig_pub [keyGenContract,keyGenSig,abi,argRegs]
      exact ⟨hsp,hd,hb,h0,h1,h2,h3⟩
    exact codeWith_ct v hF s t tr ur s' t' preσ preτ pb es et

end VG.Proof.MlDsa.AArch64.KeyGen.Optimized
