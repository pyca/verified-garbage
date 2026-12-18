module

-- separate module: a stage of `forsSign`'s proof, so that a change to one stage rebuilds only the stages after it

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSThash
import VerifiedGarbage.Proof.SlhDsa.X86.ForsSLane
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Fld

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, the leaves' calls of `thash4`

The states after the leaves' first call of `thash4` (`P2`: the private key
values in the lanes' messages) and their second (`P5`: the leaves), from the
call's postcondition (`P2_of`, `P5_of`); the states between, after
`treeSig` (`P3`) and the capture (`P4`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (E0 P0 frameR)
open VG.Proof.SlhDsa (fld)

local macro "ap_simp" : tactic => `(tactic| simp only [leafL, subL, treeL, lanesA, workL, stkP, thP,
  List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_range, Pt.apS, Pt.apG, Pt.Ok,
  List.not_mem_nil, false_implies, implies_true, and_true, true_and, laneA_eq, laneB_eq, oVar_eq, oFrame_eq, oN_eq,
  oRoots_eq, oFidx_eq, oKeccak_eq, nodeSlots_eq, oSigTmp_eq, Layout.oA, Layout.strideA, Layout.oB, Layout.strideB])

/-- Apartness from parts, closed by `omega` on each part. -/
local macro "ap_tac" : tactic => `(tactic| (ap_simp <;> and_intros <;> (try intro j hj) <;> omega_arith))

variable (p : Params) (stack : Nat) (s₀ : State)

/-- After the leaves' first call: the private key values. -/
structure P2 (tt u j : Nat) (s : State) : Prop extends LC p s₀ tt u j s where
  kl : KL p stack s₀ tt u s.mem
  sk : SkF p s₀ tt (u * 2 ^ sA p + 4 * j) s.mem
  nodes : NodesF p s₀ tt (u * 2 ^ sA p) (4 * j) s.mem
  field : ∀ k' < 4, Lfield p s₀ 6 (lx p tt u j) k' s.mem
  msg : ∀ k' < 4, Lmsg p s₀ k' (skv p s₀ (lx p tt u j + k')) s.mem

/-- After the capture and the type `FORS_TREE`. -/
structure P4 (tt u j : Nat) (s : State) : Prop extends LC p s₀ tt u j s where
  kl : KL p stack s₀ tt u s.mem
  sk : SkF p s₀ tt (u * 2 ^ sA p + 4 * j + 4) s.mem
  nodes : NodesF p s₀ tt (u * 2 ^ sA p) (4 * j) s.mem
  field : ∀ k' < 4, Lfield p s₀ 3 (lx p tt u j) k' s.mem
  msg : ∀ k' < 4, Lmsg p s₀ k' (skv p s₀ (lx p tt u j + k')) s.mem

/-- After the leaves' second call: the leaves. -/
structure P5 (tt u j : Nat) (s : State) : Prop extends LC p s₀ tt u j s where
  kl : KL p stack s₀ tt u s.mem
  sk : SkF p s₀ tt (u * 2 ^ sA p + 4 * j + 4) s.mem
  nodes : NodesF p s₀ tt (u * 2 ^ sA p) (4 * j) s.mem
  msg : ∀ k' < 4, Lmsg p s₀ k' (nd p s₀ (lx p tt u j + k') 0) s.mem

section
variable {p stack s₀} {stk4 : Nat} (hp : PF p) (hst : 36 + stk4 ≤ stack) (h₀ : FP p stack s₀)
include hp hst h₀

/-- What a call on the lanes `A` keeps and gives, from a state of the leaves. -/
theorem lanes_call {tt u j : Nat} (htt : tt < p.k) (hu : u < 2 ^ (p.a - sA p))
    {s s' : State} (hl : LC p s₀ tt u j s) (kl : KL p stack s₀ tt u s.mem)
    (tp : TPost (famOf p) p.n Layout.oA Layout.strideA (2 * p.n + 32) stk4 s s') :
    LC p s₀ tt u j s' ∧ KL p stack s₀ tt u s'.mem ∧
      Frame ((thP p s₀ stk4 Layout.oA Layout.strideA).map (Pt.reg (lay p stack s₀))) s.mem s'.mem ∧
      ∀ k' < 4, ∀ ty x M, Lfield p s₀ ty x k' s.mem → Lmsg p s₀ k' M s.mem →
        Lfield p s₀ ty x k' s'.mem ∧
        Lmsg p s₀ k' ((famOf p).th (pkS p s₀) (pkS p s₀ ++ fld (a16S p s₀) ty (KP s₀) 0 (x + k') ++ M) p.n) s'.mem := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hst' : 36 ≤ stack := by omega_using [hst]
  have fr := thP_frame (stack := stack) hl.toRB tp.frame
  have hok := thP_ok hst h₀ (o := Layout.oA) (stride := Layout.strideA)
    (by simp only [Layout.oA, Layout.strideA, oSigTmp_eq]; omega_using [hn32])
  have cs : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r := tp.cs
  refine ⟨⟨⟨by rw [cs _ (by simp [calleeSaved]), hl.esp], by rw [cs _ (by simp [calleeSaved]), hl.ebx],
    by rw [tp.rd, hl.rd], by rw [tp.wr, hl.wr]⟩, by rw [cs _ (by simp [calleeSaved]), hl.esi],
    by rw [cs _ (by simp [calleeSaved]), hl.edi], by rw [cs _ (by simp [calleeSaved]), hl.ebp]⟩,
    KL.frame h₀ hp hst' htt (Nat.le_of_lt hu) kl (Frame.pts fr (thP_leafL hst h₀)), fr,
    fun k' hk' ty x M hf hm => ⟨?_, ?_⟩⟩
  · rw [Lfield, keepR h₀ fr hok (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk', hn32])
      (by rw [laneA_eq]; ap_tac)]
    exact hf
  · have eL : Layout.oA + k' * Layout.strideA = Layout.laneA k' := by
      rw [laneA_eq]; simp only [Layout.oA, Layout.strideA]; omega_using []
    have hE := kl.gf.env hp hst' h₀
    have out := tp.out (pkS p s₀) (by rw [hl.ebx]; exact hE.rc) k' hk'
    rw [hl.ebx, eL] at out
    rw [Lmsg]
    refine out.trans ?_
    rw [show 2 * p.n + 32 = p.n + 32 + p.n by omega_using [], lane_bytes (hE.seedA k' hk') (hE.adrsA k' hk') hf hm]
    rfl

end

theorem Pt.apS_mono {x : Pt} {o l o' l' : Nat} (h : x.apS o l) (h₁ : o ≤ o') (h₂ : o' + l' ≤ o + l) : x.apS o' l' := by
  cases x with
  | s a b => simp only [Pt.apS] at h ⊢; omega_using [h, h₁, h₂]
  | g => trivial
  | k => trivial

section
variable {p stack s₀} (hp : PF p) (hst : 36 ≤ stack) (h₀ : FP p stack s₀)

include h₀ in
/-- The leaves a frame apart from them keeps. -/
theorem NodesF.keep {ps : List Pt} {m m' : Mem} (hf : Frame (ps.map (Pt.reg (lay p stack s₀))) m m')
    (hok : ∀ x ∈ ps, x.Ok (lay p stack s₀)) (hap : ∀ x ∈ ps, x.apS Layout.oN (32 * 512)) (hn : p.n ≤ 32)
    {tt c J : Nat} (hJ : J ≤ 512) (h : NodesF p s₀ tt c J m) : NodesF p s₀ tt c J m' := fun i hi => by
  have hi' : i * p.n + p.n ≤ 512 * 32 := by
    have := Nat.mul_le_mul (show i + 1 ≤ 512 by omega_using [hi, hJ]) hn; rw [Nat.succ_mul] at this; exact this
  rw [keepR h₀ hf hok (by rw [oN_eq, oSigTmp_eq]; omega_using [hi'])
    (fun x hx => Pt.apS_mono (hap x hx) (Nat.le_add_right _ _) (by omega_using [hi']))]
  exact h i hi

include hp hst h₀ in
/-- `edx ← sig + t·(a + 1)·n`. -/
theorem treeSig_wp {tt : Nat} {s : State} (h : RB s₀ s) (hesi : s.gpr .esi = BitVec.ofNat 32 tt)
    (hG : GF p stack s₀ s.mem) :
    WP isa (.block (Impl.SlhDsa.X86.Fors.treeSig (LL p) p.a)) s fun s' =>
      (∀ r, r ≠ .edx → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      s'.gpr .edx = Gb s₀ + BitVec.ofNat 32 (tt * D p) := by
  simp only [Impl.SlhDsa.X86.Fors.treeSig, Impl.SlhDsa.X86.mulN, Impl.SlhDsa.X86.Fors.aSig, Impl.SlhDsa.X86.argAt,
    List.cons_append, List.nil_append]
  refine Wp.wp_mov fun u₁ e₁ => Wp.wp_imul3 fun u₂ e₂ => Wp.wp_addm (b := .esp)
    (by rw [e₂.other _ (by decide), e₁.other _ (by decide), h.esp]) (by rw [e₂.rd, e₂.wr, e₁.rd, e₁.wr]; exact h.argIn h₀ (by decide))
    fun u₃ e₃ => WP.block_nil ⟨fun r hr => by rw [e₃.other _ hr, e₂.other _ hr, e₁.other _ hr], by rw [e₃.mem, e₂.mem, e₁.mem],
      by rw [e₃.rd, e₂.rd, e₁.rd], by rw [e₃.wr, e₂.wr, e₁.wr], ?_⟩
  rw [e₃.gpr, e₂.gpr, e₁.gpr, e₂.mem, e₁.mem, hesi, addr_arg, hG.arg hp hst h₀ (by decide), BitVec.ofNat_mul_ofNat,
    BitVec.add_comm]
  rfl

end

section
variable {p stack s₀} {stk4 : Nat} (hp : PF p) (hst : 36 + stk4 ≤ stack) (h₀ : FP p stack s₀)
include hp hst h₀

theorem P2_of {tt u j : Nat} (htt : tt < p.k) (hu : u < 2 ^ (p.a - sA p)) (hj : 4 * j + 4 ≤ 2 ^ sA p)
    {s s' : State} (h : P1 p stack s₀ tt u j s)
    (tp : TPost (famOf p) p.n Layout.oA Layout.strideA (2 * p.n + 32) stk4 s s') : P2 p stack s₀ tt u j s' := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hD : tt * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
  have hnD : p.n ≤ D p := Nat.le_mul_of_pos_left p.n (show 0 < p.a + 1 by omega_using [])
  have hs9 : 2 ^ sA p ≤ 512 := by
    have : sA p ≤ 9 := Nat.min_le_right _ _
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) this; omega_using [this]
  obtain ⟨lc, kl, fr, lk⟩ := lanes_call hp hst h₀ htt hu h.toLC h.kl tp
  have hok := thP_ok hst h₀ (o := Layout.oA) (stride := Layout.strideA)
    (by simp only [Layout.oA, Layout.strideA, oSigTmp_eq]; omega_using [hn32])
  have tw := (FamOk.of_fam7 hp.fam).tw
  refine ⟨lc, kl, (keepRG h₀ fr hok (o := tt * D p + 0) (by omega_using [hD, hnD]) (by ap_tac)).trans h.sk,
    NodesF.keep h₀ fr hok (by ap_tac) hn32 (by omega_using [hj, hs9]) h.nodes,
    fun k' hk' => (lk k' hk' 6 _ _ (h.field k' hk') (h.msg k' hk')).1, fun k' hk' => ?_⟩
  have hm := (lk k' hk' 6 _ _ (h.field k' hk') (h.msg k' hk')).2
  rw [Lmsg] at hm ⊢
  rw [hm, tw.prf _ _ _ pk_length (Proof.SlhDsa.fld_length a16_length _ _ _ _), ← skv_eq]

theorem P5_of {tt u j : Nat} (htt : tt < p.k) (hu : u < 2 ^ (p.a - sA p)) (hj : 4 * j + 4 ≤ 2 ^ sA p)
    {s s' : State} (h : P4 p stack s₀ tt u j s)
    (tp : TPost (famOf p) p.n Layout.oA Layout.strideA (2 * p.n + 32) stk4 s s') : P5 p stack s₀ tt u j s' := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hD : tt * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
  have hnD : p.n ≤ D p := Nat.le_mul_of_pos_left p.n (show 0 < p.a + 1 by omega_using [])
  have hs9 : 2 ^ sA p ≤ 512 := by
    have : sA p ≤ 9 := Nat.min_le_right _ _
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) this; omega_using [this]
  obtain ⟨lc, kl, fr, lk⟩ := lanes_call hp hst h₀ htt hu h.toLC h.kl tp
  have hok := thP_ok hst h₀ (o := Layout.oA) (stride := Layout.strideA)
    (by simp only [Layout.oA, Layout.strideA, oSigTmp_eq]; omega_using [hn32])
  have tw := (FamOk.of_fam7 hp.fam).tw
  refine ⟨lc, kl, (keepRG h₀ fr hok (o := tt * D p + 0) (by omega_using [hD, hnD]) (by ap_tac)).trans h.sk,
    NodesF.keep h₀ fr hok (by ap_tac) hn32 (by omega_using [hj, hs9]) h.nodes, fun k' hk' => ?_⟩
  have hm := (lk k' hk' 3 _ _ (h.field k' hk') (h.msg k' hk')).2
  rw [Lmsg] at hm ⊢
  rw [hm, tw.F _ _ _ pk_length (Proof.SlhDsa.fld_length a16_length _ _ _ _), ← nd0_eq]

end

end VG.Proof.SlhDsa.X86.ForsS
