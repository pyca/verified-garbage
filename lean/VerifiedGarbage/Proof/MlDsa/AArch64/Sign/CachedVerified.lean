module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedSignTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedPairedSignTiming
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedArtifactDepth
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.CachedLoop
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.CachedCommitmentCorrect
public import VerifiedGarbage.Proof.MlDsa.AArch64.Message.Depth
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseOCT
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCommitmentTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedChecksEnd
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedPairedChecksCorrect
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedRootsExec
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.SignCT
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import Std.Tactic.BVDecide.Normalize.Prop
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejVerified
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.TCB.Axioms
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedSignTiming
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedPairedSignTiming
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedArtifactDepth
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.CachedLoop
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.CachedCommitmentCorrect
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Message.Depth
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseOCT
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCommitmentTiming
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedChecksEnd
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedPairedChecksCorrect
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedRootsExec
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.SignCT
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
meta import VerifiedGarbage.Proof.Framework.AArch64.RelCT
meta import Std.Tactic.BVDecide.Normalize.Prop
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejVerified
meta import VerifiedGarbage.Proof.MlDsa.DecideAt
meta import VerifiedGarbage.TCB.Axioms
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedLoopEnd
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedPairedChecks
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedChallenge
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedPairedHints
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZ
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZCheck
import Mathlib.Tactic.FinCases
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedLoopEnd
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedPairedChecks
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedChallenge
meta import VerifiedGarbage.Proof.Framework.AArch64.Syms
meta import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZ
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedZCheck
meta import Mathlib.Tactic.FinCases
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRootsPrologue
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedRoots
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRoots
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Verified
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.InverseTable
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.PairedConsts
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedTableMemory
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTableWords
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TableWords
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseSpecPre
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttOutVerified
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRootsPrologue
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedRoots
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRoots
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Verified
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.InverseTable
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.PairedConsts
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PairedTableMemory
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTableWords
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TableWords
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseSpecPre
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttOutVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseA3CT
import VerifiedGarbage.Proof.MlKem.Bits
import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseA3CT
meta import VerifiedGarbage.Proof.MlKem.Bits
meta import VerifiedGarbage.Proof.MlKem.Mem
public import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BallResident
public import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Samp
public import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
public import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseA
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRootsExecution
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseA3
public import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Common
public import VerifiedGarbage.Spec.MlDsa
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Blocks
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Top
import VerifiedGarbage.Proof.MlDsa.Sign.Bounds
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Lit
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BallResident
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Lit
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Samp
meta import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
meta import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Lit
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseA
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRootsExecution
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseA3
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Common
meta import VerifiedGarbage.Spec.MlDsa
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Blocks
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Top
meta import VerifiedGarbage.Proof.MlDsa.Sign.Bounds

/-! ### `MlDsa.AArch64.Sign.PairedRootsPrologue`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Sign.PairedRootsEntry`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Optimized

/-- The ordinary signer contract gains only its three immutable artifact tables. -/
def pairedSignRootConsts := VG.Impl.MlDsa.AArch64.Optimized.Ntt.nttConsts ++
  VG.Impl.MlDsa.AArch64.Optimized.Inverse.inverseConsts ++ VG.Impl.MlDsa.AArch64.Optimized.Paired.pairedConsts

theorem pairedSignRootConsts_eq : pairedSignRootConsts=[
    ("VG_MLDSA_NTT_EXPANDED",VG.Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords),
    ("VG_MLDSA_INV_FOLDED",VG.Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords),
    ("VG_MLDSA_INV_PAIR",VG.Impl.MlDsa.AArch64.Optimized.Paired.expandedWords)] := rfl

theorem pairedRoots_entry {p : Params} {S : Nat} {s : State}
    (hS : 0<S) (h : (signContractT p (abi.withConsts pairedSignRootConsts) S).pre s) :
    (signK p S).pre s ∧ StaticRoots S s ∧ PairedRoots S s := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hS)
  sig_pre [signContractT,signSig,abi,argRegs,Abi.withConsts,pairedSignRootConsts_eq,
    nttConsts_eq,
    Inverse.inverseConsts_eq,
    Abi.constRegions,Abi.constsHeld,TableConstants.staticNttWords_length,InverseTable.expandedWords_length,PairedTable.expandedWords_length,stackBelow] at h
  obtain ⟨hsp,hd,hf,hi,hpair,hff,hfw,hfs,hif,hiw,his,hpf,hpw,hps,hfa,hia,hpa,ht,hw,d1,d2,d3,d4,d5,d6,d7,
    k1,k2,k3,k4,k5,n1,n2,n3,n4,n5⟩ := h
  have hrd : s.rd=[⟨s.gpr .x0,p.skLen⟩,⟨s.gpr .x1,64⟩,⟨s.gpr .x2,32⟩] ++
      [⟨s.syms "VG_MLDSA_NTT_EXPANDED",3904⟩,⟨s.syms "VG_MLDSA_INV_FOLDED",3904⟩,⟨s.syms "VG_MLDSA_INV_PAIR",4096⟩] := by
    rw [← List.take_append_drop (s.rd.length-3) s.rd,ht,hd]
  refine ⟨?_,⟨⟨hf,hff,?_,hfw,hfs,hfa⟩,⟨hi,hif,?_,hiw,his,hia⟩⟩,⟨?_,hpf,?_,hpw,hps,hpa⟩⟩
  · have hsub : [⟨s.gpr .x0,p.skLen⟩,⟨s.gpr .x1,64⟩,⟨s.gpr .x2,32⟩]⊆s.rd := by
      rw [hrd]
      exact List.subset_append_left _ _
    dsimp only [signK,scrLen]
    rw [Nat.mul_comm 8 (scratchWords p)]
    exact ⟨hsub,hw,d1,d2,d3,d4,d5,d6,d7,k1,k2,k3,k4,k5,n1,n2,n3,n4,n5,hsp⟩
  · apply Covers.one
    refine ⟨⟨s.syms "VG_MLDSA_NTT_EXPANDED",3904⟩,?_,Region.contains_self _ _⟩
    rw [hrd]
    simp
  · apply Covers.one
    refine ⟨⟨s.syms "VG_MLDSA_INV_FOLDED",3904⟩,?_,Region.contains_self _ _⟩
    rw [hrd]
    simp

  · exact hpair
  · apply Covers.one
    refine ⟨⟨s.syms "VG_MLDSA_INV_PAIR",4096⟩,?_,Region.contains_self _ _⟩
    rw [hrd]
    simp

end VG.Proof.MlDsa.AArch64.Sign

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

theorem paired_prologue {p : Params} {S : Nat} {σ : State} (hp : Ok3 p) (hS : S<2^64)
    (h : (signK p S).pre σ) (hr : StaticRoots S σ) (rp : PairedRoots S σ) :
    WP isa (.block pro) σ fun s=>(RootedSt p S σ s ∧ s.gpr .x24=1) ∧ PairedRoots S s :=
  WP.pairedRoots (rooted_prologue hp h hr) rp (Nat.zero_le _) hS

end VG.Proof.MlDsa.AArch64.Sign

end

end

/-! ### `MlDsa.AArch64.Sign.CachedLoopConcrete`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Sign.CachedChecksBase`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign.CachedChecks
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr sc)

/-- What the parts of an attempt after its commitment write. -/
def checkWrites (p : Params) : List (List (Ptr × Nat)) :=
  [[],[(t1P,1024)],[(sc oONES,8)],[(sc oPS,244)],[(cP,1024)],[(sc oCNT,8)],[(sc oKAP,8)],[(cP,1024),(sc oPS,2048)]] ++
  (List.range (p.k-1)).map pairedHintWrites ++ (List.range p.ℓ).map (fun r=>[(yP p r,1024)]) ++
  (List.range p.k).map fun i=>[(wP p i,1024),(hP i,1024)]

/-- `f` survives an attempt's checks. -/
def Kept (p : Params) (f : State → Prop) : Prop :=
  ∀{S s t ws},ws∈checkWrites p → Lay S (sgR p) (sgW p) s → PPostB S s t ws → f s → f t

structure Roots (p : Params) (S : Nat) (f : State → Prop) (s : State) : Prop where
  roots : PairedRoots S s
  kept : Kept p f
  cache : f s

theorem Roots.step_layout {p : Params} {S : Nat} {f : State → Prop} {s t : State}
    {ws : List (Ptr × Nat)} (h : Roots p S f s) (L : Lay S (sgR p) (sgW p) s)
    (hp : PPostB S s t ws) (hy : t.syms=s.syms)
    (hw : ∀w∈ws,inB (sgW p) w.1 w.2=true)
    (hc : ws∈checkWrites p) : Roots p S f t :=
  ⟨h.roots.step_layout L hp hy hw,h.kept,h.kept hc L hp h.cache⟩

/-- What is in `C`, apart from all they write, survives the checks. -/
theorem kept_at {p : Params} {C : Ptr × Nat} (h : (checkWrites p).all (keepB (sgR p) (sgW p) · C.1 C.2)=true)
    {ws : List (Ptr × Nat)} (hw : ws∈checkWrites p) : keepB (sgR p) (sgW p) ws C.1 C.2=true :=
  List.all_eq_true.mp h ws hw

theorem mem_hintpair {p : Params} {i : Nat} (hi : i+1<p.k) : pairedHintWrites i∈checkWrites p :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (List.mem_range.mpr (by omega_using [hi])))))

theorem mem_z {p : Params} {r : Nat} (hr : r<p.ℓ) : [(yP p r,1024)]∈checkWrites p :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (f:=fun r=>[(yP p r,1024)]) (List.mem_range.mpr hr)))

theorem mem_low {p : Params} {i : Nat} (hi : i<p.k) : [(wP p i,1024),(hP i,1024)]∈checkWrites p :=
  List.mem_append_right _ (List.mem_map_of_mem (f:=fun i=>[(wP p i,1024),(hP i,1024)]) (List.mem_range.mpr hi))

theorem mem_fixed {p : Params} {ws : List (Ptr × Nat)}
    (h : ws∈([[],[(t1P,1024)],[(sc oONES,8)],[(sc oPS,244)],[(cP,1024)],[(sc oCNT,8)],[(sc oKAP,8)],
      [(cP,1024),(sc oPS,2048)]] : List (List (Ptr × Nat)))) : ws∈checkWrites p :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

end VG.Proof.MlDsa.AArch64.Sign.CachedChecks

end

end

/-! ### `MlDsa.AArch64.Sign.CachedLoopCorrect`, which only this module used -/

section

/-! ### `MlDsa.AArch64.Sign.CachedChecksBoundary`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign.CachedChecks
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc callAt)
open VG.Proof.MlDsa.AArch64.Optimized
variable {f : State → Prop}

theorem both {c : Prog isa} {s : State} {Q R : State → Prop}
    (h : WP isa c s Q) (g : WP isa c s R) : WP isa c s fun u=>Q u ∧ R u := by
  obtain ⟨t,u,e,q⟩ := h
  obtain ⟨t',u',e',r⟩ := g
  obtain ⟨_,rfl⟩ := Exec.det e e'
  exact ⟨t,u,e,q,r⟩

theorem challenge_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hp : Ok3 p) (roots : Roots p S f s) (h : PositiveIB p S σ t s)
    (h1 : (s.gpr .x0).setWidth 32=1) :
    WP isa (windowsAt cP) s fun u=>PositiveChallenge p S σ t u ∧ Roots p S f u := by
  refine both (positiveChallenge_ok hp h h1) ?_
  have hc := positiveChallengeChk_ok hp
  simp only [positiveChallengeChk,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hw,_⟩,_⟩,_⟩,hτ⟩ := hc
  obtain ⟨hf,hsampled⟩ := h.ok h1
  refine WP.mono_syms (windowsAt_ok h.c.masks.l.st.lay hw (chal_of hp hsampled) hτ hf)
    fun u ⟨hpu,_,_⟩ hy=>?_
  simp only [winChk,Bool.and_eq_true] at hw
  exact roots.step_layout h.c.masks.l.st.lay hpu hy (by simpa using hw.1.1.1)
    (mem_fixed (by simp))

theorem hintChallenge_rooted_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hp : Ok3 p) (roots : Roots p S f s) (h : PositiveIR p S σ t p.k s) :
    WP isa (callAt "vg_mldsa_ntt_positive" Impl.MlDsa.AArch64.Optimized.Ntt.staticNtt
      (positiveNttArgs cP)) s fun u=>PositiveIH p S σ t 0 u ∧ Roots p S f u := by
  refine both (hintChallenge_ok hp h) ?_
  have hc := hintChallengeChk_ok hp
  simp only [hintChallengeChk,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hr,hw⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hc
  have L := h.1.b.l.st.lay
  have ht : ForwardRoots s (pa s cP) :=
    ⟨h.1.b.l.k.d.roots.nttTableAt (L.inW hw),h.1.b.l.k.d.roots.forward.readable⟩
  refine WP.mono_syms (positiveNttAt_layout L hr hw ht h.1.b.c.1) fun u ⟨hpu,_,_⟩ hy=>?_
  exact roots.step_layout L hpu hy (by simpa using hw) (mem_fixed (by simp))

theorem init_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hp : Ok3 p) (hc : ksChk p=true) (roots : Roots p S f s)
    (h : PositiveChallenge p S σ t s) :
    WP isa (.block kInit) s fun u=>PositiveIZ p S σ t 0 u ∧ Roots p S f u := by
  refine both (positiveChecksInit_ok hp hc h) ?_
  refine ksChk_spec hc fun c4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>?_
  have hk := kwInitChk_ok hp
  simp only [kwInitChk,Bool.and_eq_true,decide_eq_true_eq] at hk
  have b : PositiveKW p S σ t s :=
    ⟨h.c.masks.l,h.ct,h.challenge,h.sampled,⟨chal_of hp h.sampled,hk.2⟩,h.win⟩
  rw [WP.block_append_iff]
  refine WP.mono_syms (positiveFlagInit s) fun u ⟨hu,_⟩ hsu=>?_
  have hpu : PPostB S s u [] := postB24 hu []
  have bu := b.step hpu hsu hk.1.1 (by simp)
  have ru := roots.step_layout b.l.st.lay hpu hsu (by simp) (mem_fixed (by simp))
  refine WP.mono_syms (setQ_ok bu.l.st.lay (by decide) (by decide) c4 (by decide))
    fun v ⟨hpv,_,_⟩ huv=>?_
  exact ru.step_layout bu.l.st.lay hpv huv
    (by rcases hp with rfl|rfl|rfl <;> decide) (mem_fixed (by simp))

theorem ones_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hc : ksChk p=true) (roots : Roots p S f s)
    (h : PositiveIH p S σ t p.k s) :
    WP isa (.block (onesOk p)) s fun u=>PositiveKO p S σ t u ∧ Roots p S f u := by
  refine both (positiveOnesOk_ok hc h) ?_
  refine ksChk_spec hc fun _ _ _ _ c8 _ _ _ _ _ _ _ _ _ _ _ hω _ _ _ _ _=>?_
  refine WP.mono_syms (onesOk_run p hω s (h.1.b.l.st.lay.inR c8))
    fun u ⟨⟨_,hm⟩,k⟩ hy=>?_
  have hpu : PPostB S s u [] := postB_of_keep k (by decide) (by rw [hm]; exact Frame.refl _ _)
  exact roots.step_layout h.1.b.l.st.lay hpu hy (by simp) (mem_fixed (by simp))

theorem branch_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hp : Ok3 p) (hc : ksChk p=true) (roots : Roots p S f s)
    (h : PositiveKO p S σ t s) :
    WP isa (ifOkElse (.block (setQ (sc oCNT) 1)) (.block (kapAdd p))) s fun u=>
      (PositiveEP p S σ t u ∨ PositiveEF p S σ t u) ∧ Roots p S f u := by
  refine both (positiveKBranch_ok hp hc h) ?_
  refine ksChk_spec hc fun _ _ _ _ _ c9 c10 _ _ _ _ _ _ _ _ _ _ hl _ _ _ c23=>?_
  have L := h.b.l.st.lay
  refine ifOkElse_ok (fun _=>?_) fun _=>?_
  · refine WP.mono_syms (setQ_ok L (by decide) (by decide) c9 (by decide)) fun u ⟨hpu,_,_⟩ hy=>?_
    exact roots.step_layout L hpu hy
      (by rcases hp with rfl|rfl|rfl <;> decide) (mem_fixed (by simp))
  · refine WP.mono_syms (kapAdd_ok p hl s (L.inW c10) (L.inR c23)) fun u ⟨hm,k⟩ hy=>?_
    have hf : Frame [⟨pa s (sc oKAP),8⟩] s.mem u.mem := by
      rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
    have hpu : PPostB S s u [(sc oKAP,8)] := postB_of_keep k (by decide) hf
    exact roots.step_layout L hpu hy
      (by rcases hp with rfl|rfl|rfl <;> decide) (mem_fixed (by simp))

/-- Early rejection preserves the look-ahead mask just like the final
rejection branch. -/
theorem reject_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hp : Ok3 p) (hc : ksChk p=true) (roots : Roots p S f s)
    (h : PositiveIL p S σ t s)
    (sampled : (sampleInBall p.τ maxBounds.ball (CTv p σ (p.ℓ*t))).isSome)
    (fail : ¬ PassV p σ (p.ℓ*t)) (flag : s.gpr .x24=0) :
    WP isa (.block (kapAdd p)) s fun u=>PositiveEF p S σ t u ∧ Roots p S f u := by
  refine both (positiveReject_ok hp hc h sampled fail flag) ?_
  refine ksChk_spec hc fun _ _ _ _ _ _ c10 _ _ _ _ _ _ _ _ _ _ hl _ _ _ c23=>?_
  have L := h.st.lay
  refine WP.mono_syms (kapAdd_ok p hl s (L.inW c10) (L.inR c23)) fun u ⟨hm,k⟩ hy=>?_
  have hf : Frame [⟨pa s (sc oKAP),8⟩] s.mem u.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hpu : PPostB S s u [(sc oKAP,8)] := postB_of_keep k (by decide) hf
  exact roots.step_layout L hpu hy
    (by rcases hp with rfl|rfl|rfl <;> decide) (mem_fixed (by simp))

end VG.Proof.MlDsa.AArch64.Sign.CachedChecks

end

end

/-! ### `MlDsa.AArch64.Sign.CachedChecksZVector`, which only this module used -/

section

/-! ## From `CachedChecksZ.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Sign.CachedChecks
variable {f : VG.AArch64.State → Prop}
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr sc)
open VG.Proof.MlDsa.AArch64.Optimized

end VG.Proof.MlDsa.AArch64.Sign.CachedChecks

end

/-! ## From `CachedChecksZVector.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.CachedChecks
variable {f : VG.AArch64.State → Prop}
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc)
open VG.Proof.MlDsa.AArch64.Optimized

theorem optimizedZ_rooted_ok {p : Params} {S : Nat} {σ s : State} {t r : Nat}
    (hp : Ok3 p) (hr : r<p.ℓ) (roots : Roots p S f s) (h : PositiveIZ p S σ t r s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.zR p r) s (fun u => PositiveIZ p S σ t (r+1) u ∧ Roots p S f u) := by
  have hc := optimizedZChk_ok hp r hr
  simp only [optimizedZChk,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hyr,hcr⟩,hyw⟩,hsep⟩,hb⟩,zp⟩,yp⟩,zz⟩,yz⟩,ze⟩,ye⟩,hwp⟩,hcs⟩ := hc
  obtain ⟨h,hflag⟩ := h
  unfold Impl.MlDsa.AArch64.Sign.Optimized.zR
  refine WP.seq (WP.mono_syms (challengeProduct_ok h.b hcs (h.b.l.k.d.s1 r hr)) fun a ⟨hpa,h24a,hprod⟩ hsa => ?_)
  have ra := roots.step_layout h.b.l.st.lay hpa hsa hwp (mem_fixed (by simp))
  have ha := h.step hpa hsa zp yp hwp
  have hy : PolyIs a.mem (pa a (yP p r)) (Yv p σ (p.ℓ*t) r) := by
    have hv := ha.y 0 (by omega_using [hr])
    simpa only [Nat.add_zero] using hv
  have hraw : RawPolyIs a.mem (pa a t1P)
      (nttInv (multiplyNTT (VG.Proof.MlDsa.Sign.chF (cV p σ (p.ℓ*t))) (S1v p σ r))) := by
    rw [hpa.pa (by decide)]; exact hprod
  have ready := addNormReady_layout ha.b.l.st.lay hyr hcr hyw hsep hy.1 hraw.1 hb.1 hb.2
  refine WP.seq (WP.mono_syms (addNormAt_field_layout ha.b.l.st.lay hyr hcr ready hy hraw)
    fun b ⟨hpb,h24b,hz,hret⟩ hsb => ?_)
  have rb := ra.step_layout ha.b.l.st.lay hpb hsb (by
    intro w hw; simp only [List.mem_singleton] at hw; subst w; exact hyw) (mem_z hr)
  have hz' : SignedPl b (yBase p+r) (Zv p σ (p.ℓ*t) r) (-(q:Int)+1) ((q:Int)-1) := by
    change SignedPolyIs b.mem (pa b (yP p r)) _ _ _
    rw [hpb.pa (ha.b.l.st.lay.ptrBs hyr)]
    exact hz
  simp only [zfam,Bool.and_eq_true] at zz
  have hbstate : PositiveIZb p S σ t (r+1) b :=
    ⟨ha.b.step hpb hsb zz.1.1.1 (by simpa using hyw),
      (ha.z.keep ha.b.l.st.lay hpb zz.1.1.2).snoc hz',
      (ha.y.shift hr).keep ha.b.l.st.lay hpb yz,
      ha.w.keep ha.b.l.st.lay hpb zz.1.2,(ha.b.l.st.lay.keepW hpb zz.2).trans ha.ones⟩
  refine WP.mono_syms (and24_ok b) fun c ⟨hkc,hflagc⟩ hsc => ?_
  have hpc : PPostB S b c [] := postB24 hkc []
  refine ⟨⟨hbstate.step hpc hsc ze ye (by simp),?_⟩,
    rb.step_layout hbstate.b.l.st.lay hpc hsc (by simp) (mem_fixed (by simp))⟩
  rw [hflagc,bit_and (h24b.trans (h24a.trans hflag)) hret]
  exact bit_congr forall_lt_succ

end VG.Proof.MlDsa.AArch64.Sign.CachedChecks

end

end

end

/-! ## From `CachedLoopFrame.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Sign.CachedChecks
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Sign
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc)
variable {f : State → Prop}

/-- Sampling writes only the challenge and SHAKE work buffers, retaining the
next iteration's cached odd mask even when sampling exhausts its bound. -/
theorem ball_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : Ok3 p) (hc : bChk p=true) {σ s : State} {t : Nat}
    (roots : Roots p S f s) (h : PositiveIC p S σ t s) :
    WP isa (ballAt P (cLen p) p.τ cP) s fun u=>PositiveIB p S σ t u ∧ Roots p S f u := by
  refine both (positiveBall_ok hP hp hc h) ?_
  simp only [bChk,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨c1,_⟩,_⟩,hbp⟩ := hc
  refine WP.mono_syms (ballCall_ok hP h.c.masks.l.st.lay hbp c1)
    fun u ⟨hpu,_,_,_,_⟩ hy=>?_
  exact roots.step_layout h.c.masks.l.st.lay hpu hy (challengeWrites_ok hp)
    (mem_fixed (by simp))

/-- The bounded-sampling failure path changes only the flag and loop counter. -/
theorem ballFailure_ok {S : Nat} {p : Params} (hp : Ok3 p) (hc : lChk p=true)
    {σ s : State} {t : Nat} (roots : Roots p S f s)
    (h : PositiveIB p S σ t s) (h0 : (s.gpr .x0).setWidth 32=0) :
    WP isa (.block (([.movz .x .x24 0 0] : List Instr)++setQ (sc oCNT) 1)) s fun u=>
      PositiveEB p S σ t u ∧ Roots p S f u := by
  refine both (positiveBallFailure_ok hp hc h h0) ?_
  simp only [lChk,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w1,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,k0⟩,_⟩,_⟩,_⟩ := hc
  have hz : WP isa (.block [.movz .x .x24 0 0]) s fun u=>
      VG.Proof.MlKem.AArch64.Only [.x24] s u ∧ u.gpr .x24=0 := by
    refine VG.Proof.MlKem.AArch64.wp_movz fun u hu hv=>VG.Proof.MlKem.AArch64.wp_nil ⟨hu,hv⟩
  rw [WP.block_append_iff]
  refine WP.mono_syms hz fun u ⟨hu,_⟩ hy=>?_
  have hpu : PPostB S s u [] := postB24 hu []
  have ku := h.c.masks.l.k.step hpu hy k0 (by simp)
  have ru := roots.step_layout h.c.masks.l.st.lay hpu hy (by simp) (mem_fixed (by simp))
  refine WP.mono_syms (setQ_ok ku.d.im.st.lay (by decide) (by decide) w1 (by decide))
    fun v ⟨hpv,_,_⟩ hyv=>?_
  exact ru.step_layout ku.d.im.st.lay hpv hyv
    (by rcases hp with rfl|rfl|rfl <;> decide) (mem_fixed (by simp))

/-- Counter decrement retains the cached polynomial on every loop outcome:
accepted, rejected, or bounded-sampling failure. -/
theorem decEnd_ok {S : Nat} {p : Params} (hp : Ok3 p) (hparam : ParamsOk p)
    (hc : lChk p=true) {σ s : State} {t : Nat} (roots : Roots p S f s)
    (h : PositiveEP p S σ t s ∨ PositiveEF p S σ t s ∨ PositiveEB p S σ t s) :
    WP isa (.block cntDec) s fun u=>PositiveLP p S σ t u ∧ Roots p S f u := by
  refine both (positiveDecEnd hp hparam hc h) ?_
  simp only [lChk,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w1,r1⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hc
  have hk : PositiveIK p S σ s := by rcases h with h|h|h <;> exact h.k
  have L := hk.d.im.st.lay
  refine WP.mono_syms (cntDec_ok s (L.inW w1) (L.inR r1)) fun u ⟨⟨hm,_⟩,k⟩ hy=>?_
  have hf : Frame [⟨pa s (sc oCNT),8⟩] s.mem u.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hpu : PPostB S s u [(sc oCNT,8)] := postB_of_keep k (by decide) hf
  exact roots.step_layout L hpu hy
    (by rcases hp with rfl|rfl|rfl <;> decide) (mem_fixed (by simp))

end VG.Proof.MlDsa.AArch64.Sign.CachedChecks

end

/-! ## From `CachedChecksLow.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.CachedChecks
variable {f : VG.AArch64.State → Prop}
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr sc)
open VG.Proof.MlDsa.AArch64.Optimized

theorem optimizedR0_rooted_ok {p : Params} {S : Nat} {σ s : State} {t i : Nat}
    (hp : Ok3 p) (hi : i<p.k) (roots : Roots p S f s) (h : PositiveIR p S σ t i s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.r0R p i) s (fun u=>PositiveIR p S σ t (i+1) u ∧ Roots p S f u) := by
  have hc := optimizedR0Chk_ok hp i hi
  simp only [optimizedR0Chk,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨cl,hgb⟩,rp⟩,wp⟩,rr⟩,wr⟩,re⟩,we⟩,hwp⟩,hcs⟩ := hc
  simp only [subLowNormChk,Bool.and_eq_true] at cl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hwr,hcr⟩,hlr⟩,hww⟩,hwl⟩,hwc⟩,hwo⟩,hco⟩,_⟩ := cl
  obtain ⟨h,hflag⟩ := h
  unfold Impl.MlDsa.AArch64.Sign.Optimized.r0R
  refine WP.seq (WP.mono_syms (challengeProduct_ok h.b hcs (h.b.l.k.d.s2 i hi)) fun a ⟨hpa,h24a,hprod⟩ hsa => ?_)
  have ra := roots.step_layout h.b.l.st.lay hpa hsa hwp (mem_fixed (by simp))
  have ha := h.step hpa hsa rp wp hwp
  have hw : PolyIs a.mem (pa a (wP p i)) (Wv p σ (p.ℓ*t) i) := by
    have hv := ha.w 0 (by omega_using [hi])
    simpa only [Nat.add_zero] using hv
  have hraw : RawPolyIs a.mem (pa a t1P) (nttInv (multiplyNTT
      (VG.Proof.MlDsa.Sign.chF (cV p σ (p.ℓ*t))) (S2v p σ i))) := by
    rw [hpa.pa (by decide)]; exact hprod
  have ready := subLowNormReady_layout ha.b.l.st.lay hwr hcr hlr hww hwl hwc hwo hco
    hw.1 hraw.1 hgb.1 hgb.2.1 hgb.2.2
  refine WP.seq (WP.mono_syms (subLowNormAt_field_layout ha.b.l.st.lay hwr hcr hlr ready hw hraw)
    fun b ⟨hpb,h24b,hhigh,hlow,hret⟩ hsb => ?_)
  have rb := ra.step_layout ha.b.l.st.lay hpb hsb
    (by simpa using And.intro hww hwl) (mem_low hi)
  have high' : NatPl b (wBase p+i) (WHighv p σ (p.ℓ*t) i) := by
    change NatPolyIs b.mem (pa b (wP p i)) _
    rw [hpb.pa (ha.b.l.st.lay.ptrBs hwr)]
    exact hhigh
  have low' : SignedPl b (5+i) (R0v p σ (p.ℓ*t) i) (-(p.γ₂:Int)) p.γ₂ := by
    change SignedPolyIs b.mem (pa b (hP i)) _ _ _
    rw [hpb.pa (ha.b.l.st.lay.ptrBs hlr)]
    exact hlow
  simp only [positiveRfam,Bool.and_eq_true] at rr
  have hbstate : PositiveIRb p S σ t (i+1) b :=
    ⟨ha.b.step hpb hsb rr.1.1.1.1 (by simpa using And.intro hww hwl),
      ha.z.keep ha.b.l.st.lay hpb rr.1.1.1.2,
      (ha.high.keep ha.b.l.st.lay hpb rr.1.1.2).snoc high',
      (ha.low.keep ha.b.l.st.lay hpb rr.1.2).snoc low',
      (ha.w.shift hi).keep ha.b.l.st.lay hpb wr,(ha.b.l.st.lay.keepW hpb rr.2).trans ha.ones⟩
  refine WP.mono_syms (and24_ok b) fun c ⟨hkc,hflagc⟩ hsc => ?_
  have hpc : PPostB S b c [] := postB24 hkc []
  refine ⟨⟨hbstate.step hpc hsc re we (by simp),?_⟩,
    rb.step_layout hbstate.b.l.st.lay hpc hsc (by simp) (mem_fixed (by simp))⟩
  rw [hflagc,bit_and (h24b.trans (h24a.trans hflag)) hret]
  exact bit_congr ⟨fun ⟨⟨a,b⟩,c⟩=>⟨a,forall_lt_succ.mp ⟨b,c⟩⟩,
    fun ⟨a,b⟩=>⟨⟨a,(forall_lt_succ.mpr b).1⟩,(forall_lt_succ.mpr b).2⟩⟩


end VG.Proof.MlDsa.AArch64.Sign.CachedChecks

end

/-! ## From `CachedChecksHints.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.CachedChecks
variable {f : VG.AArch64.State → Prop}
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc seqR)
open VG.Proof.MlDsa.AArch64.Optimized

theorem optimizedHint_pair_ok {p : Params} {S : Nat} {σ s : State} {t i : Nat}
    (hp : Ok3 p) (hi : i+1<p.k) (roots : Roots p S f s) (h : PositiveIH p S σ t i s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.hintPair p i) s fun u =>
      PositiveIH p S σ t (i+2) u ∧ Roots p S f u := by
  have hc := pairedHintChk_ok hp i (by omega_arith) hi
  simp only [pairedHintChk,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨kr,zr⟩,hr⟩,lr⟩,fr⟩,orr⟩,wr⟩,kf⟩,zf⟩,hf⟩,lf⟩,ff⟩,ir⟩,iw⟩,hg,hgpos,hk⟩ := hc
  unfold Impl.MlDsa.AArch64.Sign.Optimized.hintPair
  refine WP.seq (WP.mono_syms (pairedHintRow_ok hp hi roots.roots h) fun a ⟨hpa,h24,hint,hret⟩ hsa => ?_)
  obtain ⟨h,hflag⟩ := h
  have ra := roots.step_layout h.b.l.st.lay hpa hsa wr (mem_hintpair hi)
  have ba := h.b.step hpa hsa kr wr
  have za := h.z.keep h.b.l.st.lay hpa zr
  have higha := h.high.keep h.b.l.st.lay hpa hr
  have lowshift : SignedFam s (5+(i+2)) (p.k-(i+2))
      (fun j=>R0v p σ (p.ℓ*t) (i+2+j)) (-(p.γ₂:Int)) p.γ₂ := by
    intro j hj
    show SignedPl s (5+(i+2)+j) (R0v p σ (p.ℓ*t) (i+2+j)) _ _
    rw [show 5+(i+2)+j=5+i+(j+2) by omega_arith,show i+2+j=i+(j+2) by omega_arith]
    exact h.low (j+2) (by omega_arith)
  have lowa := lowshift.keep h.b.l.st.lay hpa lr
  have hints : ∀j<2,HintIs a.mem (pa a (hP (i+j))) 1 [Hv p σ (p.ℓ*t) (i+j)] := by
    intro j hj
    have hv := hintIs_pair hint hj
    rw [paired_pS_addr] at hv
    rw [hpa.pa (pS_bases _)]
    simpa only [Nat.add_assoc] using hv
  have hintsa : HFam a 5 (i+2) (Hv p σ (p.ℓ*t)) := by
    have old := HFam.keep h.b.l.st.lay hpa fr h.h
    have h0 := hints 0 (by decide)
    have h1 := hints 1 (by decide)
    simpa only [Nat.add_zero,Nat.add_assoc] using (old.snoc (by simpa only [Nat.add_zero] using h0)).snoc h1
  have onesa := (h.b.l.st.lay.keepW hpa orr).trans h.ones
  have hbound : onesSum (Hv p σ (p.ℓ*t)) i+hintOnes ((List.range 2).map fun j=>Hv p σ (p.ℓ*t) (i+j))<2^32 := by
    rw [onesSum_pair]
    have := onesSum_le (Hv p σ (p.ℓ*t)) (i+2)
    omega_arith
  refine WP.mono_syms (hintFinish_semantic (S:=S) a _ _ _ _ (ba.l.st.lay.inR ir)
    (ba.l.st.lay.inW iw) hbound onesa hret (h24.trans hflag)) fun b ⟨hpb,hmem,hflagb⟩ hsb => ?_
  have rb := ra.step_layout ba.l.st.lay hpb hsb (by simpa using iw) (mem_fixed (by simp))
  refine ⟨⟨⟨ba.step hpb hsb kf (by simpa using iw),za.keep ba.l.st.lay hpb zf,
    higha.keep ba.l.st.lay hpb hf,lowa.keep ba.l.st.lay hpb lf,
    HFam.keep ba.l.st.lay hpb ff hintsa,?_⟩,?_⟩,rb⟩
  · rw [hpb.pa (sc_bases _),hmem,Mem.readW_writeW_self64,onesSum_pair]
  · rw [hflagb]
    apply bit_congr
    rw [pairedZ_norm hgpos]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩; exact ⟨a,pairedZ_prefix.mp ⟨b,c⟩⟩
    · rintro ⟨a,b⟩; exact ⟨⟨a,(pairedZ_prefix.mpr b).1⟩,(pairedZ_prefix.mpr b).2⟩

theorem optimizedHint_paired_vector_ok {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (hp : Ok3 p) (roots : Roots p S f s) (h : PositiveIH p S σ t 0 s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.hintPairedVector p) s fun u =>
      PositiveIH p S σ t p.k u ∧ Roots p S f u := by
  unfold Impl.MlDsa.AArch64.Sign.Optimized.hintPairedVector
  have he : 2*(p.k/2)=p.k := by rcases hp with rfl|rfl|rfl <;> decide
  simpa only [Nat.zero_add,he] using seqR_ok
    (I:=fun j s=>PositiveIH p S σ t (2*j) s ∧ Roots p S f s) (p.k/2) 0
    (fun j _ hj s hs=>by simpa only [Nat.mul_add,Nat.mul_one] using
      optimizedHint_pair_ok hp (by omega_arith : 2*j+1<p.k) hs.2 hs.1) s ⟨by simpa using h,roots⟩

end VG.Proof.MlDsa.AArch64.Sign.CachedChecks

end

/-! ## From `CachedChecksCorrect.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.CachedChecks
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

/-- What an attempt leaves for the next is retained through every response and hint check.
The frame comes from each callee's actual writes, including its bounded work
area, rather than the overall signer's writable scratch region. -/
theorem checks_ok {p : Params} {S : Nat} {σ s : State} {t : Nat} {f : State → Prop}
    (hp : Ok3 p) (hc : ksChk p=true) (roots : PairedRoots S s)
    (h : PositiveIB p S σ t s) (h1 : (s.gpr .x0).setWidth 32=1)
    (kept : Kept p f) (cache : f s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p) s fun u=>
      (PositiveEP p S σ t u ∨ PositiveEF p S σ t u) ∧ PairedRoots S u ∧ f u := by
  unfold Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks
  refine WP.seq (WP.seq (WP.mono (challenge_ok hp ⟨roots,kept,cache⟩ h h1) fun a ha=>?_))
  refine WP.seq (WP.mono (init_ok hp hc ha.2 ha.1) fun b hb=>?_)
  refine WP.mono (seqOk_ok (I:=fun r u=>PositiveIZ p S σ t r u ∧ Roots p S f u) p.ℓ 0
    (fun r _ hr s h=>optimizedZ_rooted_ok hp (by omega_using [hr]) h.2 h.1) b hb) fun c ⟨nz,_,hnz,hz,hdz⟩=>?_
  rw [Nat.zero_add] at hnz hdz
  have zflag:=PositiveIZ.done hnz hz.1 hdz
  refine ifOkElse_ok (fun hzpass=>?_) fun hzfail=>?_
  · have he:nz=p.ℓ:=hdz.resolve_right hzpass
    subst he
    refine WP.seq (WP.mono (seqOk_ok (I:=fun r u=>PositiveIR p S σ t r u ∧ Roots p S f u) p.k 0
      (fun r _ hr s h=>optimizedR0_rooted_ok hp (by omega_using [hr]) h.2 h.1) c ⟨positiveIR_of_IZ hz.1,hz.2⟩)
      fun d ⟨nr,_,hnr,hr,hdr⟩=>?_)
    rw [Nat.zero_add] at hnr hdr
    have rflag:=PositiveIR.done hnr hr.1 hdr
    refine ifOkElse_ok (fun hrpass=>?_) fun hrfail=>?_
    · have he:nr=p.k:=hdr.resolve_right hrpass
      subst he
      refine WP.seq (WP.mono (hintChallenge_rooted_ok hp hr.2 hr.1) fun c' hc'=>?_)
      refine WP.seq (WP.mono (optimizedHint_paired_vector_ok hp hc'.2 hc'.1) fun e he=>?_)
      refine WP.seq (WP.mono (ones_ok hc he.2 he.1) fun a ha=>?_)
      exact WP.mono (branch_ok hp hc ha.2 ha.1) fun u hu=>⟨hu.1,hu.2.roots,hu.2.cache⟩
    · have flag : d.gpr .x24=0 := by
        rw [rflag]; exact bit_zero.mpr (fun h=>(bit_ne.mpr h) (by rw [←rflag]; exact hrfail))
      have fail : ¬ PassV p σ (p.ℓ*t) := by
        intro hpass
        exact (bit_ne.mpr (show ZOk p σ (p.ℓ*t) ∧ R0Ok p σ (p.ℓ*t) from ⟨hpass.1,hpass.2.1⟩))
          (by rw [←rflag]; exact hrfail)
      exact WP.mono (reject_ok hp hc hr.2 hr.1.1.b.l hr.1.1.b.sampled fail flag)
        fun _ hu=>⟨.inr hu.1,hu.2.roots,hu.2.cache⟩
  · have flag : c.gpr .x24=0 := by
      rw [zflag]; exact bit_zero.mpr (fun h=>(bit_ne.mpr h) (by rw [←zflag]; exact hzfail))
    have fail : ¬ PassV p σ (p.ℓ*t) := by
      intro hpass
      exact (bit_ne.mpr hpass.1) (by rw [←zflag]; exact hzfail)
    exact WP.mono (reject_ok hp hc hz.2 hz.1.1.b.l hz.1.1.b.sampled fail flag)
      fun _ hu=>⟨.inr hu.1,hu.2.roots,hu.2.cache⟩

end VG.Proof.MlDsa.AArch64.Sign.CachedChecks

end

/-! ## From `CachedLoopCorrect.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.Cached
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

/-- What attempt `t` at signing finds in memory, which the one before leaves for it. -/
structure Carry (p : Params) where
  held : State → Nat → State → Prop
  kept : ∀σ t,CachedChecks.Kept p (held σ t)
  congr : ∀{σ τ t s},rppOf p σ=rppOf p τ → held σ t s → held τ t s

/-- A commitment which takes what the attempt before left, and leaves it for the next. -/
def CommitCorrect (commit : Prog isa) (p : Params) (S : Nat) (C : Carry p) : Prop :=
  ∀σ s t,PositiveIL p S σ t s → PairedRoots S s → C.held σ t s →
    WP isa commit s fun u=>PositiveIC p S σ t u ∧ PairedRoots S u ∧ C.held σ (t+1) u

theorem iter_ok {commit : Prog isa} {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} {C : Carry p}
    (hp : Ok3 p) (hcommit : CommitCorrect commit p S C)
    {σ s : State} {t : Nat} (h : PositiveIL p S σ t s) (roots : PairedRoots S s) (held : C.held σ t s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Cached.iter commit P p (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p))
      s fun u=>PositiveLP p S σ t u ∧ PairedRoots S u ∧ C.held σ (t+1) u := by
  unfold Impl.MlDsa.AArch64.Sign.Cached.iter
  refine WP.seq (WP.mono (hcommit σ s t h roots held) fun a ⟨ha,ra,ca⟩=>?_)
  refine WP.seq (WP.mono (CachedChecks.ball_ok hP hp (bChk_ok hp) ⟨ra,C.kept σ (t+1),ca⟩ ha) fun b ⟨hball,rb⟩=>?_)
  refine WP.seq (WP.ite (M:=isa) _ (eval_w0 b) (fun he=>?_) fun he=>?_)
  · have h1 : (b.gpr .x0).setWidth 32=1 := by
      rcases hball.r01 with e|e
      · rw [e] at he; exact absurd he (by decide)
      · exact e
    refine WP.mono (CachedChecks.checks_ok hp (ksChk_ok hp) rb.roots hball h1 rb.kept rb.cache)
      fun u ⟨hu,ru,cu⟩=>?_
    exact WP.mono (CachedChecks.decEnd_ok hp (paramsOk hp) (lChk_ok hp) ⟨ru,rb.kept,cu⟩
      (hu.elim .inl (fun h=>.inr (.inl h)))) fun v hv=>⟨hv.1,hv.2.roots,hv.2.cache⟩
  · refine WP.mono (CachedChecks.ballFailure_ok hp (lChk_ok hp) rb hball (by simpa using he))
      fun u ⟨hu,ru⟩=>?_
    exact WP.mono (CachedChecks.decEnd_ok hp (paramsOk hp) (lChk_ok hp) ru (.inr (.inr hu)))
      fun v hv=>⟨hv.1,hv.2.roots,hv.2.cache⟩

/-- The attempts, each with what the one before left, kept through all checks and
the counter decrement. -/
theorem loop_ok {commit : Prog isa} {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} {C : Carry p}
    (hp : Ok3 p) (hcommit : CommitCorrect commit p S C)
    {σ s : State} (h : PositiveIL p S σ 0 s) (roots : PairedRoots S s) (held : C.held σ 0 s) :
    WP isa (.loop (Impl.MlDsa.AArch64.Sign.Cached.iter commit P p (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p))
      (.nonzero .x .x9)) s fun u=>PositiveXS p S σ u ∧ PairedRoots S u := by
  refine WP.loop (M:=isa)
    (fun n s=>∃t,n=814-t ∧ PositiveIL p S σ t s ∧ PairedRoots S s ∧ C.held σ t s)
    (fun n s ⟨t,hn,hs,rs,cs⟩=>?_) 814 s ⟨0,rfl,h,roots,held⟩
  refine WP.mono (iter_ok hP hp hcommit hs rs cs) fun u ⟨hu,ru,cu⟩=>?_
  rcases hu with ⟨hz,hi⟩|⟨hz,hx⟩
  · exact .inr ⟨by rw [eval_x9]; simpa using hz,814-(t+1),by have := hs.t_lt; omega_arith,
      t+1,rfl,hi,ru,cu⟩
  · exact .inl ⟨by rw [eval_x9,hz]; rfl,hx,ru⟩

end VG.Proof.MlDsa.AArch64.Sign.Cached

end

end

end


@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign.Cached
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

/-- The odd mask of the next attempt, which the first samples itself. -/
def oddMask {p : Params} (hp : Ok3 p) : Carry p where
  held σ t s := t=0 ∨ Mask p σ t s
  kept _ _ := fun hw L hP h=>h.imp id fun h=>L.keepPoly hP (CachedChecks.kept_at (C:=(t4P,1024)) (by rcases hp with rfl|rfl|rfl <;> decide) hw) h
  congr hr h := by simpa only [Mask,Yv,hr] using h

theorem commit_correct {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : p=mlDsa65 ∨ p=mlDsa87) (hp3 : Ok3 p)
    (hd : 16*(Impl.MlDsa.AArch64.Sign.Cached.commit P p).aarch64Depth≤S) :
    CommitCorrect (Impl.MlDsa.AArch64.Sign.Cached.commit P p) p S (oddMask hp3) := by
  intro σ s t h roots hm
  exact WP.mono (WP.pairedRoots (commit_ok hP hp h hm) roots hd hP.s64)
    fun u ⟨⟨hu,hm⟩,ru⟩=>⟨hu,ru,.inr hm⟩

theorem signLoop_concrete_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : p=mlDsa65 ∨ p=mlDsa87)
    (hd : 16*(Impl.MlDsa.AArch64.Sign.Cached.commit P p).aarch64Depth≤S)
    {σ s : State} (h : PositiveIK p S σ s) (roots : PairedRoots S s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Cached.signLoop P p (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p))
      s fun u=>PositiveXS p S σ u ∧ PairedRoots S u := by
  have hp3 : Ok3 p := by rcases hp with h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
  unfold Impl.MlDsa.AArch64.Sign.Cached.signLoop
  exact WP.seq (WP.mono (WP.pairedRoots (positiveLoopInit_ok (lChk_ok hp3) h) roots (Nat.zero_le _) hP.s64)
    fun a ⟨ha,ra⟩=>loop_ok hP hp3 (commit_correct hP hp hp3 hd) ha ra (.inl rfl))

end VG.Proof.MlDsa.AArch64.Sign.Cached

end

end

/-! ## From `CachedRestTiming.lean` -/

@[expose] public section

/-! ## From `CachedLoopCache.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.Cached
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

/-- What is held does not depend on the initial state that witnesses the key's
invariant: all of them have the same private mask seed. -/
def CacheHeld {p : Params} (C : Carry p) (S t : Nat) (s : State) : Prop :=
  ∀σ,PositiveIK p S σ s → C.held σ t s

theorem cacheHeld_of {p : Params} {C : Carry p} {S : Nat} {σ s : State} {t : Nat}
    (hk : PositiveIK p S σ s) (h : C.held σ t s) : CacheHeld C S t s :=
  fun _ hτ=>C.congr (hk.rpp.symm.trans hτ.rpp) h

theorem PositiveLP.key {p : Params} {S : Nat} {σ s : State} {t : Nat}
    (h : PositiveLP p S σ t s) : PositiveIK p S σ s := by
  rcases h with ⟨_,h⟩|⟨_,h⟩ <;> exact h.k

end VG.Proof.MlDsa.AArch64.Sign.Cached

end

/-! ## From `CachedDepth.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Message
open VG VG.AArch64

theorem cachedCommit_dle (v : Proof.Sha3.AArch64.Permutation)
    {p : Spec.MlDsa.Params} (hp3 : p=Spec.MlDsa.mlDsa65∨p=Spec.MlDsa.mlDsa87) :
    DLe 3 (Impl.MlDsa.AArch64.Sign.Cached.commit (Sign.primsWith v.callee) p) := by
  have C := Sign.prims_okWith (keccak := v)
  have hm := DLe.of_fd C.expandMask.fd C.expandMask.nd
  have hm2 := DLe.of_fd C.expandMaskPair.fd C.expandMaskPair.nd
  have hn : DLe 3 Impl.MlDsa.AArch64.Optimized.Ntt.outNtt := ⟨by decide +kernel, by lit_decide⟩
  have hd : DLe 3 (Impl.MlDsa.AArch64.Optimized.DotInverse.staticCode p.ℓ) := by
    rcases hp3 with rfl|rfl <;> exact ⟨by decide +kernel, by lit_decide⟩
  have hh : DLe 3 ((Sign.primsWith v.callee).highPack p.γ₂) := by
    rcases hp3 with rfl|rfl <;>
    (dsimp only [Sign.primsWith,Impl.MlDsa.AArch64.Optimized.W1.highPack]; dle_tac)
  have hc : DLe 3 Impl.MlDsa.AArch64.Sign.CommitTail.code := ⟨by decide +kernel, by lit_decide⟩
  unfold Impl.MlDsa.AArch64.Sign.Cached.commit
  dle_tac

theorem cachedSignLoop_dle (v : Proof.Sha3.AArch64.Permutation)
    {p : Spec.MlDsa.Params} (hp : p=Spec.MlDsa.mlDsa65∨p=Spec.MlDsa.mlDsa87) :
    DLe 3 (Impl.MlDsa.AArch64.Sign.Cached.signLoop (Sign.primsWith v.callee) p
      (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p)) := by
  have hc := cachedCommit_dle v hp
  have hb := pairedBall_dle v p
  have hk := pairedChecks_dle p
  unfold Impl.MlDsa.AArch64.Sign.Cached.signLoop Impl.MlDsa.AArch64.Sign.Cached.iter
  dle_tac

end VG.Proof.MlDsa.AArch64.Message

end

/-! ## From `CachedCorrect.lean` -/

/-! ## From `CachedHashTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.Cached
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call (callAt sc)
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Sign.Cached (hashArgs)

theorem hashCall_tr {p : Params} {S : Nat} {n : String} {c : Prog isa} {k : Contract isa} (C : CalleeOk S c k)
    {P : State → State → Prop}
    (hP : ∀ x y x1 y1, P x y → Args (hashArgs p) x x1 → Args (hashArgs p) y y1 → ∃ rd wr : List Region,
      k.pre (x1.callEntry.withRegions rd wr) ∧ k.pre (y1.callEntry.withRegions rd wr) ∧
      k.ditFree.pub (x1.callEntry.withRegions rd wr) (y1.callEntry.withRegions rd wr) ∧
      Covers (rd ++ wr) (x.rd ++ x.wr) ∧ Covers wr x.wr ∧
      Covers (rd ++ wr) (y.rd ++ y.wr) ∧ Covers wr y.wr) :
    RelCT isa P (callAt n c (hashArgs p)) fun _ _ => True :=
  RelCT.seq (RelCT.postDep (Q := fun x1 y1 => ∃ x y, P x y ∧ Args (hashArgs p) x x1 ∧ Args (hashArgs p) y y1)
      (block_nomem_tr (glue_nomem (hashArgs p))) (fun x y _ => ⟨hashGlue_ok p x, hashGlue_ok p y⟩)
      fun x y _ _ hp h1 h2 => ⟨x, y, hp, h1, h2⟩)
    (RelCT.mono (RelCT.exists_ (P := fun (a : List Region × List Region) (x1 y1 : State) =>
        k.pre (x1.callEntry.withRegions a.1 a.2) ∧ k.pre (y1.callEntry.withRegions a.1 a.2) ∧
        k.ditFree.pub (x1.callEntry.withRegions a.1 a.2) (y1.callEntry.withRegions a.1 a.2) ∧
        Covers (a.1 ++ a.2) (x1.rd ++ x1.wr) ∧ Covers a.2 x1.wr ∧
        Covers (a.1 ++ a.2) (y1.rd ++ y1.wr) ∧ Covers a.2 y1.wr)
      fun a => RelCT.call (k := k.ditFree) C.correct C.ct a.1 a.2 fun _ _ h => h)
      (fun x1 y1 ⟨x, y, hp, h1, h2⟩ => by
        obtain ⟨rd, wr, p₁, p₂, pub, c₁, w₁, c₂, w₂⟩ := hP x y x1 y1 hp h1 h2
        exact ⟨(rd, wr), p₁, p₂, pub, by rw [h1.2.rd, h1.2.wr]; exact c₁, by rw [h1.2.wr]; exact w₁,
          by rw [h2.2.rd, h2.2.wr]; exact c₂, by rw [h2.2.wr]; exact w₂⟩)
      fun _ _ h => h)

theorem hashRegions_eq {p : Params} {x y : State} (e : SameB x y) :
    hashReads p x=hashReads p y ∧ hashWrites p x=hashWrites p y := by
  simp only [hashReads,hashWrites]
  rw [e.pa (p:=(.x27,0)) (by decide),e.pa (p:=sc oW1) (by decide),
    e.pa (p:=sc oMS) (by decide),e.pa (p:=sc oCT) (by decide),
    e.pa (p:=t1P) (by decide),e.pa (p:=t4P) (by decide)]
  exact ⟨rfl,rfl⟩

theorem hashReady_tr {p : Params} (hp : p=mlDsa65 ∨ p=mlDsa87)
    {S : Nat} (hS : S<2^64) {P : State→State→Prop}
    (hP : ∀x y,P x y→Lay S (sgR p) (sgW p) x ∧ Lay S (sgR p) (sgW p) y ∧ SameB x y) :
    RelCT isa P (callAt "vg_mldsa_commit_tail"
      Impl.MlDsa.AArch64.Sign.CommitTail.code (hashArgs p))
      fun _ _=>True := by
  have C : CalleeOk S Impl.MlDsa.AArch64.Sign.CommitTail.code
      (commitTailContract abi (p.k*w1Len p) (cLen p) S) := by
    rcases hp with rfl|rfl
    · exact CommitTail.callee65 hS
    · exact CommitTail.callee87 hS
  refine hashCall_tr C fun x y x1 y1 hxy hx hy => ?_
  obtain ⟨Lx,Ly,e⟩ := hP x y hxy
  obtain ⟨hr,hw⟩ := hashRegions_eq (p:=p) e
  refine ⟨hashReads p x,hashWrites p x,hash_pre hp Lx hx,?_,?_,
    (hash_cov hp Lx).1,(hash_cov hp Lx).2,?_,?_⟩
  · rw [hr,hw]; exact hash_pre hp Ly hy
  · sig_pub [commitTailContract,commitTailSig,AArch64.abi,AArch64.argRegs]
    rw [hx.ptr (r:=.x0) (p:=(.x27,0)) (by simp [hashArgs]),
      hx.ptr (r:=.x1) (p:=sc oW1) (by simp [hashArgs]),
      hx.ptr (r:=.x2) (p:=sc oCT) (by simp [hashArgs]),
      hx.ptr (r:=.x3) (p:=t1P) (by simp [hashArgs]),
      hx.ptr (r:=.x4) (p:=sc oMS) (by simp [hashArgs]),
      hx.ptr (r:=.x6) (p:=t4P) (by simp [hashArgs]),hx.imm (r:=.x7) (v:=Impl.MlDsa.AArch64.Sign.CommitTail.permutations (p.k*w1Len p)) (by simp [hashArgs]),
      hy.ptr (r:=.x0) (p:=(.x27,0)) (by simp [hashArgs]),
      hy.ptr (r:=.x1) (p:=sc oW1) (by simp [hashArgs]),
      hy.ptr (r:=.x2) (p:=sc oCT) (by simp [hashArgs]),
      hy.ptr (r:=.x3) (p:=t1P) (by simp [hashArgs]),
      hy.ptr (r:=.x4) (p:=sc oMS) (by simp [hashArgs]),
      hy.ptr (r:=.x6) (p:=t4P) (by simp [hashArgs]),hy.imm (r:=.x7) (v:=Impl.MlDsa.AArch64.Sign.CommitTail.permutations (p.k*w1Len p)) (by simp [hashArgs]),Args.sp hx,Args.sp hy]
    exact ⟨e.2,e.pa (by decide),e.pa (by decide),e.pa (by decide),
      e.pa (by decide),e.pa (by decide),e.pa (by decide),rfl⟩
  · rw [hr,hw]; exact (hash_cov hp Ly).1
  · rw [hw]; exact (hash_cov hp Ly).2

end VG.Proof.MlDsa.AArch64.Sign.Cached

end

/-! ## From `CachedSignTiming.lean` -/

/-! ## From `CachedHashSetupTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.Cached
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc)

/-- Loading the nonce does not make its value public; only the scratch
address contributes to this straight-line block's trace. -/
theorem hashSetup_tr {p : Params} {S : Nat} {P : State→State→Prop}
    (hP : ∀x y,P x y→LRel S (sgR p) (sgW p) x y) :
    RelCT isa P (.block [.ldr .x .x9 .x26 oKAP,.addImm .x .x9 .x9 (2*p.ℓ-1)])
      fun _ _=>True :=
  lrel_tr (hc:=.block []) hP rfl

/-- The complete commitment-plus-cache call has no data-dependent trace. -/
theorem hash_tr {p : Params} (hp : p=mlDsa65 ∨ p=mlDsa87)
    {S : Nat} (hS : S<2^64) :
    RelCT isa (LRel S (sgR p) (sgW p)) (Impl.MlDsa.AArch64.Sign.Cached.hash p)
      fun _ _=>True := by
  have hp3 : Ok3 p := by rcases hp with rfl|rfl <;> simp [Ok3]
  have hr : inB (sgB p) (sc oKAP) 8=true := by rcases hp with rfl|rfl <;> decide
  have ht := seqL (p:=p) (D:=S) (I:=fun _=>True) (J:=fun _=>True)
    (hashSetup_tr (fun _ _ h=>h.1))
    (fun s L _=>WP.mono (hashSetup_run hp3 s (L.inR hr)) fun t ⟨hk,_⟩=>
      ⟨⟨[],postB_of_keep hk.keep (by decide) (by rw [hk.mem]; exact Frame.refl _ _)⟩,trivial⟩)
    (hashReady_tr hp hS (fun _ _ h=>⟨h.1.lx,h.1.ly,h.1.regs,h.1.sp⟩))
  exact RelCT.mono ht (fun _ _ h=>⟨h,trivial,trivial⟩) (fun _ _ h=>h)

end VG.Proof.MlDsa.AArch64.Sign.Cached

end

/-! ## From `CachedConcreteCorrect.lean` -/

/-! ## From `CachedCommitmentTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.Cached
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

/-- The cached digest call preserves the original strict signing relation while
producing both the current commitment and the next attempt's tail mask. -/
theorem hash_root_tr {p : Params} (hp : p=mlDsa65 ∨ p=mlDsa87)
    {S : Nat} (hS : S<2^64) {E : State→State→Prop} {t : Nat} :
    RelCT isa (RootRS p S E (PositiveICh p S · t p.k))
      (Impl.MlDsa.AArch64.Sign.Cached.hash p)
      (RootRS p S E fun σ s=>PositiveIC p S σ t s ∧ Mask p σ (t+1) s) := by
  apply liftRootT (fun _ _ h=>⟨h.c.masks.l.st,h.c.masks.l.k.d.roots⟩)
    (fun _ _ _ h=>hash_ok hp hS h)
  exact RelCT.mono (hash_tr hp hS) (fun _ _ h=>h.1) (fun _ _ h=>h)

/-- Cached commitment timing uses only the public attempt index; cached mask and
hash contents remain secret throughout the unchanged signing schedule. -/
theorem commit_tr {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : p=mlDsa65 ∨ p=mlDsa87) {E : State→State→Prop} {t : Nat} :
    RelCT isa (RootRS p S E fun σ s=>PositiveIL p S σ t s ∧ (t=0 ∨ Mask p σ t s))
      (Impl.MlDsa.AArch64.Sign.Cached.commit P p)
      (RootRS p S E fun σ s=>PositiveIC p S σ t s ∧ Mask p σ (t+1) s) := by
  have hp3 : Ok3 p := by
    rcases hp with h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  unfold Impl.MlDsa.AArch64.Sign.Cached.commit
  exact RelCT.seq (masks_tr hP hp) (RelCT.seq (positiveRows_tr hp3)
    (RelCT.seq (positivePackRows_tr hP hp3) (hash_root_tr hp (by have := hP.sl; omega_using [this]))))

end VG.Proof.MlDsa.AArch64.Sign.Cached

end

/-! ## From `CachedLoopTrace.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.Cached
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

theorem iter_trace {commit : Prog isa} {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} {C : Carry p}
    (hp : Ok3 p) {checks : Prog isa} (hchecks : PairedChecksCT p S checks)
    (hcommit : 16*commit.aarch64Depth≤S)
    (hball : 16*(ballAt P (cLen p) p.τ cP).aarch64Depth≤S) {t : Nat} (ht : t<814)
    (tr : RelCT isa (RootRS p S (LeakEq p t) fun σ s=>PositiveIL p S σ t s ∧ C.held σ t s) commit
      (RootRS p S (LeakEq p t) (PositiveIC p S · t))) :
    RelCT isa (PairedRS p S (LeakEq p t) fun σ s=>PositiveIL p S σ t s ∧ C.held σ t s)
      (Impl.MlDsa.AArch64.Sign.Cached.iter commit P p checks) (PairedIX p S t) := by
  unfold Impl.MlDsa.AArch64.Sign.Cached.iter
  have hct : RelCT isa
      (PairedRS p S (LeakEq p t) fun σ s=>PositiveIL p S σ t s ∧ C.held σ t s) commit
      (PairedRS p S (LeakEq p t) (PositiveIC p S · t)) :=
    RelCT.mono (paired_trace_frame hcommit hP.s64 tr)
      (fun _ _ h=>h) (fun _ _ h=>PairedRS.of_root h.1 h.2.1 h.2.2.1 h.2.2.2)
  refine RelCT.seq hct (RelCT.seq (pairedBall_step_tr hP hp ht hball) ?_)
  refine RelCT.seq (R:=fun x y=>
      (PairedRS p S (LeakEq p t) (fun σ s=>PositiveEP p S σ t s ∨ PositiveEF p S σ t s) x y ∧ True) ∨
      (PairedRS p S (LeakEq p t) (PositiveEB p S · t) x y ∧ True))
    (RelCT.ite ?_ ?_ ?_)
    (relOr (RelCT.mono (pairedEndPF_tr hp hP.s64) (fun _ _ h=>h.1) (fun _ _ h=>h))
      (RelCT.mono (pairedEndB_tr hp hP.s64) (fun _ _ h=>h.1) (fun _ _ h=>h)))
  · rintro x y ⟨_,he⟩; rw [eval_w0,eval_w0,he]
  · refine RelCT.mono (hchecks t ht) ?_ (fun _ _ h=>.inl ⟨h,trivial⟩)
    rintro x y ⟨⟨hr,eq⟩,hb⟩
    obtain ⟨⟨⟨σ,τ,ps,pt,pub,he,hx,hy⟩,rs⟩,rp⟩ := hr
    have h1 := x0_one hx.1.r01 hb
    exact ⟨⟨⟨σ,τ,ps,pt,pub,he,⟨⟨hx.1,h1⟩,hx.2⟩,⟨⟨hy.1,eq.symm.trans h1⟩,hy.2⟩⟩,rs⟩,rp⟩
  · have hf : RelCT isa (PairedRS p S (LeakEq p t) fun σ s=>PositiveIB p S σ t s ∧ (s.gpr .x0).setWidth 32=0)
        (.block (([.movz .x .x24 0 0] : List Instr)++setQ (VG.Impl.MlDsa.AArch64.Call.sc oCNT) 1))
        (PairedRS p S (LeakEq p t) (PositiveEB p S · t)) :=
      RelCT.mono (paired_trace_frame (Nat.zero_le _) hP.s64 (positiveBallFailure_tr hp (lChk_ok hp)))
        (fun _ _ h=>h) (fun _ _ h=>PairedRS.of_root h.1 h.2.1 h.2.2.1 h.2.2.2)
    refine RelCT.mono hf ?_ (fun _ _ h=>.inr ⟨h,trivial⟩)
    rintro x y ⟨⟨hr,eq⟩,hb⟩
    obtain ⟨⟨⟨σ,τ,ps,pt,pub,he,hx,hy⟩,rs⟩,rp⟩ := hr
    have h0 := x0_zero hb
    exact ⟨⟨⟨σ,τ,ps,pt,pub,he,⟨⟨hx.1,h0⟩,hx.2⟩,⟨⟨hy.1,eq.symm.trans h0⟩,hy.2⟩⟩,rs⟩,rp⟩

end VG.Proof.MlDsa.AArch64.Sign.Cached

end

/-! ## From `CachedLoopTiming.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign.Cached
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

/-- What is held is an invariant of each execution, not additional observable
information: the leakage relation is that of any attempt. -/
theorem iter_tr {commit : Prog isa} {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} {C : Carry p}
    (hp : Ok3 p) (h48 : 48 ≤ S) (hcommit : 16*commit.aarch64Depth≤S)
    (hball : 16*(ballAt P (cLen p) p.τ cP).aarch64Depth≤S) (ok : CommitCorrect commit p S C)
    {t : Nat} (ht : t<814)
    (tr : RelCT isa (RootRS p S (LeakEq p t) fun σ s=>PositiveIL p S σ t s ∧ C.held σ t s) commit
      (RootRS p S (LeakEq p t) (PositiveIC p S · t))) :
    RelCT isa (PairedRS p S (LeakEq p t) fun σ s=>PositiveIL p S σ t s ∧ C.held σ t s)
      (Impl.MlDsa.AArch64.Sign.Cached.iter commit P p (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p))
      (fun x y=>PairedIX p S t x y ∧ CacheHeld C S (t+1) x ∧ CacheHeld C S (t+1) y) := by
  have hchecks : PairedChecksCT p S (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p) := by
    intro t ht
    apply positivePairedChecks_tr hp (ksChk_ok hp) h48 hP.s64 fun _ _ he=>leq_ct he ht
    intro σ τ he hs ht'
    exact leq_prefixAgree (paramsOk hp) he ht hs ht'
  intro x y tx ty x' y' hr ex ey
  obtain ⟨eq,hi⟩ := iter_trace hP hp hchecks hcommit hball ht tr _ _ _ _ _ _ hr ex ey
  obtain ⟨σ,τ,_,_,_,_,hx,hy⟩ := hr.1.1
  obtain ⟨_,u,eu,hu,ru,cu⟩ := iter_ok hP hp ok hx.1.1 hx.2 hx.1.2
  obtain ⟨_,v,ev,hv,rv,cv⟩ := iter_ok hP hp ok hy.1.1 hy.2 hy.1.2
  obtain ⟨_,rfl⟩ := Exec.det ex eu
  obtain ⟨_,rfl⟩ := Exec.det ey ev
  exact ⟨eq,hi,cacheHeld_of (PositiveLP.key hu) cu,cacheHeld_of (PositiveLP.key hv) cv⟩

theorem loop_tr {commit : Prog isa} {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} {C : Carry p}
    (hp : Ok3 p) (h48 : 48 ≤ S) (hcommit : 16*commit.aarch64Depth≤S)
    (hball : 16*(ballAt P (cLen p) p.τ cP).aarch64Depth≤S) (ok : CommitCorrect commit p S C)
    (tr : ∀t,RelCT isa (RootRS p S (LeakEq p t) fun σ s=>PositiveIL p S σ t s ∧ C.held σ t s) commit
      (RootRS p S (LeakEq p t) (PositiveIC p S · t))) :
    RelCT isa (PairedRS p S (LeakEq p 0) fun σ s=>PositiveIL p S σ 0 s ∧ C.held σ 0 s)
      (.loop (Impl.MlDsa.AArch64.Sign.Cached.iter commit P p (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p))
        (.nonzero .x .x9)) (PositiveOX p S) := by
  refine RelCT.mono (RelCT.loop (M:=isa)
    (fun n x y=>∃t,n=814-t ∧ PairedRS p S (LeakEq p t)
      (fun σ s=>PositiveIL p S σ t s ∧ C.held σ t s) x y)
    (fun n=>?_) 814)
    (fun _ _ h=>⟨0,rfl,h⟩) (fun _ _ h=>h)
  intro x y tx ty x' y' ⟨t,hn,hr⟩ ex ey
  have ht : t<814 := by obtain ⟨_,_,_,_,_,_,hx,_⟩ := hr.1.1; exact hx.1.1.t_lt
  obtain ⟨htr,hi,cx,cy⟩ := iter_tr hP hp h48 hcommit hball ok ht (tr t) _ _ _ _ _ _ hr ex ey
  refine ⟨htr,by rw [eval_x9,eval_x9,hi.1.1],fun h=>hi.1.2.2 (x9_zero h),fun h=>?_⟩
  have hnxt := hi.next (x9_ne h)
  obtain ⟨⟨⟨σ,τ,ps,pt,pub,he,hx,hy⟩,rs⟩,rp⟩ := hnxt
  exact ⟨814-(t+1),by omega_using [hn, ht],t+1,rfl,
    ⟨⟨⟨σ,τ,ps,pt,pub,he,⟨⟨hx.1,cx σ hx.1.k⟩,hx.2⟩,⟨⟨hy.1,cy τ hy.1.k⟩,hy.2⟩⟩,rs⟩,rp⟩⟩

theorem loopInit_tr {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hp : Ok3 p) :
    RelCT isa (PairedRS p S (LeakEq p 0) (PositiveIK p S))
      (.block (setQ (VG.Impl.MlDsa.AArch64.Call.sc oKAP) 0++setQ (VG.Impl.MlDsa.AArch64.Call.sc oCNT) 814))
      (PairedRS p S (LeakEq p 0) fun σ s=>PositiveIL p S σ 0 s) :=
  liftPairedR (J:=fun σ s=>PositiveIL p S σ 0 s)
    (fun _ _ _ h roots=>WP.pairedRoots (positiveLoopInit_ok (lChk_ok hp) h) roots (Nat.zero_le _) hP.s64)
    (lrel_tr (fun _ _ h=>h.root.1.lrel (fun _ _ h=>h.d.im.st)) (by taint_decide))

theorem signLoop_tr {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : p=mlDsa65 ∨ p=mlDsa87) (h48 : 48 ≤ S)
    (hcommit : 16*(Impl.MlDsa.AArch64.Sign.Cached.commit P p).aarch64Depth≤S)
    (hball : 16*(ballAt P (cLen p) p.τ cP).aarch64Depth≤S) :
    RelCT isa (PairedRS p S (LeakEq p 0) (PositiveIK p S))
      (Impl.MlDsa.AArch64.Sign.Cached.signLoop P p (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p))
      (PositiveOX p S) := by
  have hp3 : Ok3 p := by rcases hp with h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
  unfold Impl.MlDsa.AArch64.Sign.Cached.signLoop
  refine RelCT.seq (loopInit_tr hP hp3) (RelCT.mono
    (loop_tr hP hp3 h48 hcommit hball (commit_correct hP hp hp3 hcommit) fun t=>?_)
    (fun _ _ h=>h.mono fun _ _ h=>⟨h,.inl rfl⟩) (fun _ _ h=>h))
  exact RelCT.mono (commit_tr hP hp) (fun _ _ h=>h) (fun _ _ h=>h.mono fun _ _ h=>h.1)

end VG.Proof.MlDsa.AArch64.Sign.Cached

end

/-! ## From `CachedVerified.lean` -/

