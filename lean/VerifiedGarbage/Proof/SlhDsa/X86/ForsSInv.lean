module

-- separate module: a stage of `forsSign`'s proof, so that a change to one stage rebuilds only the stages after it

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSCtx
public import VerifiedGarbage.Proof.SlhDsa.ForsSpec
public import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlKem.Mem

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, what its loops keep

The facts the loops of `forsSign` keep about memory, as functions of the
entry state `s₀`: the indices (`FidxF`), the trees signed (`TreesF`) and
their roots (`RootsF`), the tree's index (`Var0F`), the authentication path
of a tree (`AuthF`, `HighF`), its subtree roots (`SubRootsF`), its private
key value (`SkF`) and the leaves of a subtree (`NodesF`); bundled for each
level (`KT`, `KS`, `KL`) with what each level's parts may change (`treeL`,
`subL`, `leafL`), which keeps them (`KT.frame`, `KS.frame`, `KL.frame`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (E0 P0 frameR)
open VG.Proof.SlhDsa.X86_64.Fors (acc)

variable (p : Params) (stack : Nat)

/-- The bytes of a tree's part of the signature. -/
abbrev D : Nat := (p.a + 1) * p.n
/-- The height of the subtrees. -/
abbrev sA : Nat := Impl.SlhDsa.X86.Fors.s p.a

section
variable (s₀ : State)

/-- Byte `o` of tree `t`'s part of the signature. -/
abbrev sigT (t o : Nat) : Addr := Ga s₀ + BitVec.ofNat 64 (t * D p + o)

def FidxF (m : Mem) : Prop :=
  ∀ i < p.k, m.readW (at' (Sa s₀) (Layout.oFidx + 8 * i)) 32 = BitVec.ofNat 32 (ixS p s₀ i)

def TreesF (tt : Nat) (m : Mem) : Prop :=
  ∀ t < tt, bytesAt m (sigT p s₀ t 0) (D p) = forsSigPart (p := p) (mdS p s₀) (skS p s₀) (pkS p s₀) (adS p s₀) t

def RootsF (tt : Nat) (m : Mem) : Prop :=
  ∀ t < tt, bytesAt m (at' (Sa s₀) (Layout.laneB 0 + p.n + 32 + t * p.n)) p.n = nd p s₀ t p.a

def Var0F (tt : Nat) (m : Mem) : Prop :=
  m.readW (at' (Sa s₀) (Layout.oVar 2 0)) 32 = BitVec.ofNat 32 (ixS p s₀ tt)

def AuthF (tt u : Nat) (m : Mem) : Prop :=
  ∀ r < sA p, bytesAt m (sigT p s₀ tt (p.n + r * p.n)) p.n =
    acc p (skS p s₀) (pkS p s₀) (a16S p s₀) (KP s₀) tt (ixS p s₀ tt) (sA p) p.a r u

def HighF (tt : Nat) (m : Mem) : Prop :=
  ∀ r, sA p ≤ r → r < p.a → bytesAt m (sigT p s₀ tt (p.n + r * p.n)) p.n = toByte 0 p.n

def SubRootsF (tt u : Nat) (m : Mem) : Prop :=
  ∀ v < u, bytesAt m (at' (Sa s₀) (Layout.oRoots + v * p.n)) p.n = nd p s₀ (tt * 2 ^ (p.a - sA p) + v) (sA p)

def SkF (tt c : Nat) (m : Mem) : Prop :=
  bytesAt m (sigT p s₀ tt 0) p.n =
    if ixS p s₀ tt < c then skv p s₀ (tt * 2 ^ p.a + ixS p s₀ tt) else toByte 0 p.n

def NodesF (tt c J : Nat) (m : Mem) : Prop :=
  ∀ i < J, bytesAt m (at' (Sa s₀) (Layout.oN + i * p.n)) p.n = nd p s₀ (tt * 2 ^ p.a + c + i) 0

/-- What the loop of the trees keeps. -/
structure KT (m : Mem) : Prop where
  gf : GF p stack s₀ m
  fidx : FidxF p s₀ m

/-- What the loop of the subtrees of tree `tt` keeps. -/
structure KS (tt : Nat) (m : Mem) : Prop extends KT p stack s₀ m where
  trees : TreesF p s₀ tt m
  roots : RootsF p s₀ tt m
  var0 : Var0F p s₀ tt m

/-- What the loop of the leaves of subtree `u` keeps. -/
structure KL (tt u : Nat) (m : Mem) : Prop extends KS p stack s₀ tt m where
  auth : AuthF p s₀ tt u m
  high : HighF p s₀ tt m
  subRoots : SubRootsF p s₀ tt u m

/-- The fields and messages of the lanes `A`. -/
def lanesA : List Pt := (List.range 4).map fun k => .s (Layout.laneA k + p.n + 16) (16 + 2 * p.n)

/-- `thash4`'s work and the permutation's working space. -/
def workL : List Pt := [.s 0 1600, .s 2368 32, .s Layout.oKeccak 512]

/-- The stack below the leaf's frame. -/
abbrev stkP : Pt := .k (below (Eb s₀) (stack - 16))

/-- What the leaves of tree `tt` change. -/
def leafL (tt : Nat) : List Pt :=
  lanesA p ++ workL ++ [.s Layout.oN (32 * Layout.nodeSlots), .g (tt * D p) p.n, stkP stack s₀]

/-- What the subtrees of tree `tt` change. -/
def subL (tt : Nat) : List Pt :=
  lanesA p ++ workL ++ [.s Layout.oN (32 * Layout.nodeSlots), .s (Layout.oFrame 4) 128, .s Layout.oRoots 1024,
    .s (Layout.oVar 2 1) 4, .g (tt * D p) (D p), stkP stack s₀]

/-- What the trees change. -/
def treeL : List Pt :=
  lanesA p ++ workL ++ [.s Layout.oN (32 * Layout.nodeSlots), .s (Layout.oFrame 4) 128, .s Layout.oRoots 1024,
    .s (Layout.oVar 2 0) 12, .s (Layout.laneB 0 + p.n + 32) (p.k * p.n), .g 0 p.forsSigLen, stkP stack s₀]

end


/-! ## The levels' parts -/

local macro "ap_simp" : tactic => `(tactic| simp only [leafL, subL, treeL, lanesA, workL, stkP, List.forall_mem_append,
  List.forall_mem_cons, List.forall_mem_map, List.mem_range, Pt.apS, Pt.apG, Pt.Ok, List.not_mem_nil,
  false_implies, implies_true, and_true, true_and, laneA_eq, laneB_eq, oVar_eq, oFrame_eq, oN_eq, oRoots_eq, oFidx_eq,
  oKeccak_eq, nodeSlots_eq, oSigTmp_eq])

/-- Apartness from the parts of a level, closed by `omega` on each part. -/
local macro "ap_tac" : tactic => `(tactic| (ap_simp <;> and_intros <;> (try intro j hj) <;> omega_arith))

section
variable {p stack} {s₀ : State}

theorem gW_laneA {k : Nat} (hk : k < 4) :
    Pt.s (Layout.laneA k + p.n + 16) (Layout.strideA - p.n - 16) ∈ gW p stack s₀ := by
  simp only [gW, List.mem_append, List.mem_flatMap, List.mem_range]
  exact .inl (.inr ⟨k, hk, by simp⟩)

theorem gW_laneB {k : Nat} (hk : k < 4) :
    Pt.s (Layout.laneB k + p.n + 16) (Layout.strideB - p.n - 16) ∈ gW p stack s₀ := by
  simp only [gW, List.mem_append, List.mem_flatMap, List.mem_range]
  exact .inl (.inr ⟨k, hk, by simp⟩)

/-- The parts of a level within `gW`, from where each lies. -/
theorem sub_gW {Y : Lay} {o l : Nat} (h : (o, l) = (0, 1600) ∨ (o, l) = (2368, 32) ∨ (o, l) = (Layout.oKeccak, 512) ∨
    (Layout.oN ≤ o ∧ o + l ≤ Layout.oN + 32 * Layout.nodeSlots) ∨ (Layout.oRoots ≤ o ∧ o + l ≤ Layout.oRoots + 1024) ∨
    (Layout.oVars ≤ o ∧ o + l ≤ Layout.oVars + 384) ∨ (Layout.oMsg ≤ o ∧ o + l ≤ Layout.oMsg + 64) ∨
    (Layout.oFidx ≤ o ∧ o + l ≤ Layout.oFidx + 320) ∨
    (Layout.oFrame 4 ≤ o ∧ o + l ≤ Layout.oFrame 4 + 256) ∨
    (∃ k < 4, Layout.laneA k + p.n + 16 ≤ o ∧ o + l ≤ Layout.laneA k + Layout.strideA) ∨
    (∃ k < 4, Layout.laneB k + p.n + 16 ≤ o ∧ o + l ≤ Layout.laneB k + Layout.strideB)) (hn : p.n ≤ 32) :
    ∃ y ∈ gW p stack s₀, Region.Sub ((Pt.s o l).reg Y) (y.reg Y) := by
  rcases h with h | h | h | h | h | h | h | h | h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, by simp [gW], fun _ h => h⟩
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, by simp [gW], fun _ h => h⟩
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, by simp [gW], fun _ h => h⟩
  · exact ⟨.s Layout.oN (32 * Layout.nodeSlots), by simp [gW], Pt.sub_s Y h.1 (by omega_using [h.2])⟩
  · exact ⟨.s Layout.oRoots 1024, by simp [gW], Pt.sub_s Y h.1 (by omega_using [h.2])⟩
  · exact ⟨.s Layout.oVars 384, by simp [gW], Pt.sub_s Y h.1 (by omega_using [h.2])⟩
  · exact ⟨.s Layout.oMsg 64, by simp [gW], Pt.sub_s Y h.1 (by omega_using [h.2])⟩
  · exact ⟨.s Layout.oFidx 320, by simp [gW], Pt.sub_s Y h.1 (by omega_using [h.2])⟩
  · exact ⟨.s (Layout.oFrame 4) 256, by simp [gW], Pt.sub_s Y h.1 (by omega_using [h.2])⟩
  · exact ⟨_, gW_laneA hk, Pt.sub_s Y h.1 (by rw [strideA_eq] at h ⊢; omega_using [h.2, hn])⟩
  · exact ⟨_, gW_laneB hk, Pt.sub_s Y h.1 (by rw [strideB_eq] at h ⊢; omega_using [h.2, hn])⟩

theorem sub_gW_g {Y : Lay} {o l : Nat} (h : o + l ≤ p.forsSigLen) :
    ∃ y ∈ gW p stack s₀, Region.Sub ((Pt.g o l).reg Y) (y.reg Y) :=
  ⟨.g 0 p.forsSigLen, by simp [gW], Pt.sub_g Y (Nat.zero_le _) (by omega_using [h])⟩

theorem stkP_gW : ∃ y ∈ gW p stack s₀, Region.Sub ((stkP stack s₀).reg (lay p stack s₀)) (y.reg (lay p stack s₀)) :=
  ⟨_, by simp [gW, stkP], fun _ h => h⟩

/-- `treeL` within `gW`. -/
theorem treeL_gW (hp : PF p) : ∀ x ∈ treeL p stack s₀, ∃ y ∈ gW p stack s₀,
    Region.Sub (x.reg (lay p stack s₀)) (y.reg (lay p stack s₀)) := by
  have hn : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hkn := hp.kn
  intro x hx
  simp only [treeL, lanesA, workL, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  rcases hx with ((⟨k, hk, rfl⟩ | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact sub_gW (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k, hk, by omega_using [],
      by rw [strideA_eq]; omega_using [hn]⟩)))))))))) hn
  · exact sub_gW (.inl rfl) hn
  · exact sub_gW (.inr (.inl rfl)) hn
  · exact sub_gW (.inr (.inr (.inl rfl))) hn
  · exact sub_gW (.inr (.inr (.inr (.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)))) hn
  · exact sub_gW (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨Nat.le_refl _, by omega_using []⟩)))))))))
      hn
  · exact sub_gW (.inr (.inr (.inr (.inr (.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))))) hn
  · exact sub_gW (.inr (.inr (.inr (.inr (.inr (.inl ⟨by rw [oVar_eq, oVars_eq]; omega_using [],
      by rw [oVar_eq, oVars_eq]; omega_using []⟩)))))) hn
  · exact sub_gW (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨0, by decide,
      by omega_using [], by rw [strideB_eq]; omega_using [hn, hkn]⟩)))))))))) hn
  · exact sub_gW_g (by omega_using [])
  · exact stkP_gW

/-- The parts of every level are within their areas. -/
theorem treeL_ok (hp : PF p) (hst : 36 ≤ stack) (h₀ : FP p stack s₀) :
    ∀ x ∈ treeL p stack s₀, x.Ok (lay p stack s₀) := by
  have hn : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hkn := hp.kn
  intro x hx
  simp only [treeL, lanesA, workL, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  rcases hx with ((⟨k, hk, rfl⟩ | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp only [Pt.Ok, laneA_eq, laneB_eq, oVar_eq, oFrame_eq, oN_eq, oRoots_eq, oKeccak_eq, nodeSlots_eq,
      oSigTmp_eq] <;> try omega_arith
  · simp only [lay]; omega_using []
  · exact below_inner (by omega_using [hst]) h₀.R.sp

theorem subL_tree {tt : Nat} (htt : tt < p.k) :
    ∀ x ∈ subL p stack s₀ tt, ∃ y ∈ treeL p stack s₀,
      Region.Sub (x.reg (lay p stack s₀)) (y.reg (lay p stack s₀)) := by
  have hD : tt * D p + D p ≤ p.forsSigLen := by
    rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
  have hs : ∀ y ∈ treeL p stack s₀, ∃ y' ∈ treeL p stack s₀,
      Region.Sub (y.reg (lay p stack s₀)) (y'.reg (lay p stack s₀)) := fun y hy => ⟨y, hy, fun _ h => h⟩
  intro x hx
  simp only [subL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (h | h) | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs _ (by simp only [treeL, List.mem_append]; exact .inl (.inl h))
  · exact hs _ (by simp only [treeL, List.mem_append]; exact .inl (.inr h))
  · exact hs _ (by simp [treeL])
  · exact hs _ (by simp [treeL])
  · exact hs _ (by simp [treeL])
  · exact ⟨.s (Layout.oVar 2 0) 12, by simp [treeL], Pt.sub_s _ (by simp only [oVar_eq]; omega_using [])
      (by simp only [oVar_eq]; omega_using [])⟩
  · exact ⟨.g 0 p.forsSigLen, by simp [treeL], Pt.sub_g _ (Nat.zero_le _) (by omega_using [hD])⟩
  · exact hs _ (by simp [treeL])

theorem leafL_sub {tt : Nat} :
    ∀ x ∈ leafL p stack s₀ tt, ∃ y ∈ subL p stack s₀ tt,
      Region.Sub (x.reg (lay p stack s₀)) (y.reg (lay p stack s₀)) := by
  have hs : ∀ y ∈ subL p stack s₀ tt, ∃ y' ∈ subL p stack s₀ tt,
      Region.Sub (y.reg (lay p stack s₀)) (y'.reg (lay p stack s₀)) := fun y hy => ⟨y, hy, fun _ h => h⟩
  intro x hx
  simp only [leafL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (h | h) | rfl | rfl | rfl
  · exact hs _ (by simp only [subL, List.mem_append]; exact .inl (.inl h))
  · exact hs _ (by simp only [subL, List.mem_append]; exact .inl (.inr h))
  · exact hs _ (by simp [subL])
  · exact ⟨.g (tt * D p) (D p), by simp [subL], Pt.sub_g _ (Nat.le_refl _)
      (by have := Nat.le_mul_of_pos_left p.n (show 0 < p.a + 1 by omega_using [])
          have eD : D p = (p.a + 1) * p.n := rfl
          omega_using [this, eD])⟩
  · exact hs _ (by simp [subL])

theorem subL_ok (hp : PF p) (hst : 36 ≤ stack) (h₀ : FP p stack s₀) {tt : Nat} (htt : tt < p.k) :
    ∀ x ∈ subL p stack s₀ tt, x.Ok (lay p stack s₀) := by
  have hn : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hD : tt * D p + D p ≤ p.forsSigLen := by
    rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
  intro x hx
  simp only [subL, lanesA, workL, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  rcases hx with ((⟨k, hk, rfl⟩ | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp only [Pt.Ok, laneA_eq, oFrame_eq, oN_eq, oRoots_eq, oKeccak_eq, nodeSlots_eq, oSigTmp_eq, oVar_eq] <;>
    try omega_arith
  · simp only [lay]; omega_using [hD]
  · exact below_inner (by omega_using [hst]) h₀.R.sp

theorem leafL_ok (hp : PF p) (hst : 36 ≤ stack) (h₀ : FP p stack s₀) {tt : Nat} (htt : tt < p.k) :
    ∀ x ∈ leafL p stack s₀ tt, x.Ok (lay p stack s₀) := by
  have hn : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hD : tt * D p + D p ≤ p.forsSigLen := by
    rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
  have hnD : p.n ≤ D p := Nat.le_mul_of_pos_left p.n (show 0 < p.a + 1 by omega_using [])
  intro x hx
  simp only [leafL, lanesA, workL, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  rcases hx with ((⟨k, hk, rfl⟩ | rfl | rfl | rfl) | rfl | rfl | rfl) <;>
    simp only [Pt.Ok, laneA_eq, oN_eq, oKeccak_eq, nodeSlots_eq, oSigTmp_eq] <;> try omega_arith
  · simp only [lay]; omega_using [hD, hnD]
  · exact below_inner (by omega_using [hst]) h₀.R.sp

end

/-! ## What each level keeps -/

section
variable {p stack} {s₀ : State} (h₀ : FP p stack s₀)
include h₀

/-- Bytes of `scratch` a frame of parts keeps. -/
theorem keepR {ps : List Pt} {m m' : Mem} (hf : Frame (ps.map (Pt.reg (lay p stack s₀))) m m')
    (hok : ∀ x ∈ ps, x.Ok (lay p stack s₀)) {o l : Nat} (hl : o + l ≤ Layout.oSigTmp) (hap : ∀ x ∈ ps, x.apS o l) :
    bytesAt m' (at' (Sa s₀) o) l = bytesAt m (at' (Sa s₀) o) l :=
  keepS h₀.wf hf hok hl hap

/-- A word of `scratch` a frame of parts keeps. -/
theorem keepRW {ps : List Pt} {m m' : Mem} (hf : Frame (ps.map (Pt.reg (lay p stack s₀))) m m')
    (hok : ∀ x ∈ ps, x.Ok (lay p stack s₀)) {o : Nat} (hl : o + 4 ≤ Layout.oSigTmp) (hap : ∀ x ∈ ps, x.apS o 4) :
    m'.readW (at' (Sa s₀) o) 32 = m.readW (at' (Sa s₀) o) 32 :=
  readW_of_bytes (keepR h₀ hf hok hl hap)

/-- Bytes of the signature a frame of parts keeps. -/
theorem keepRG {ps : List Pt} {m m' : Mem} (hf : Frame (ps.map (Pt.reg (lay p stack s₀))) m m')
    (hok : ∀ x ∈ ps, x.Ok (lay p stack s₀)) {o l : Nat} (hl : o + l ≤ p.forsSigLen) (hap : ∀ x ∈ ps, x.apG o l) :
    bytesAt m' (Ga s₀ + BitVec.ofNat 64 o) l = bytesAt m (Ga s₀ + BitVec.ofNat 64 o) l :=
  keepG h₀.wf hf hok hl hap

variable (hp : PF p) (hst : 36 ≤ stack)
include hp hst

theorem KT.frame {m m' : Mem} (h : KT p stack s₀ m) (hf : Frame ((treeL p stack s₀).map (Pt.reg (lay p stack s₀))) m m') :
    KT p stack s₀ m' := by
  have hn : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hkn := hp.kn
  have hk := hp.k33
  refine ⟨h.gf.trans (Frame.pts hf (treeL_gW hp)), fun i hi => ?_⟩
  rw [← h.fidx i hi]
  exact keepRW h₀ hf (treeL_ok hp hst h₀) (by rw [oFidx_eq, oSigTmp_eq]; omega_using [hi, hk])
    (by rw [oFidx_eq]; ap_tac)

theorem KS.frame {tt : Nat} (htt : tt < p.k) {m m' : Mem} (h : KS p stack s₀ tt m)
    (hf : Frame ((subL p stack s₀ tt).map (Pt.reg (lay p stack s₀))) m m') : KS p stack s₀ tt m' := by
  have hn : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hok := subL_ok hp hst h₀ htt
  have eD : D p = (p.a + 1) * p.n := rfl
  refine ⟨KT.frame h₀ hp hst h.toKT (Frame.pts hf (subL_tree htt)), fun t ht => ?_, fun t ht => ?_, ?_⟩
  · have h1 : t * D p + D p ≤ tt * D p := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
    have h2 : tt * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
    rw [← h.trees t ht]
    exact keepRG h₀ hf hok (by omega_using [h1, h2]) (by ap_tac)
  · have h1 : t * p.n + p.n ≤ p.k * p.n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega_using [ht, htt])
    have hkn := hp.kn
    rw [← h.roots t ht]
    exact keepR h₀ hf hok (by rw [laneB_eq, oSigTmp_eq]; omega_using [h1, hkn, hn]) (by ap_tac)
  · rw [Var0F, keepRW h₀ hf hok (by rw [oVar_eq, oSigTmp_eq]; omega_using []) (by rw [oVar_eq]; ap_tac)]
    exact h.var0

theorem KL.frame {tt u : Nat} (htt : tt < p.k) (hu : u ≤ 2 ^ (p.a - sA p)) {m m' : Mem} (h : KL p stack s₀ tt u m)
    (hf : Frame ((leafL p stack s₀ tt).map (Pt.reg (lay p stack s₀))) m m') : KL p stack s₀ tt u m' := by
  have hn : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hok := leafL_ok hp hst h₀ htt
  have eD : D p = (p.a + 1) * p.n := rfl
  have h2 : tt * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
  have hs : sA p ≤ p.a := Nat.min_le_left _ _
  refine ⟨KS.frame h₀ hp hst htt h.toKS (Frame.pts hf leafL_sub), fun r hr => ?_, fun r h₁ h₂ => ?_, fun v hv => ?_⟩
  · have h3 : r * p.n + p.n ≤ p.a * p.n := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega_using [hr, hs])
    have e1 : (p.a + 1) * p.n = p.a * p.n + p.n := Nat.succ_mul _ _
    rw [← h.auth r hr]
    exact keepRG h₀ hf hok (by omega_using [h2, h3, e1, eD]) (by ap_tac)
  · have h3 : r * p.n + p.n ≤ p.a * p.n := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega_using [h₂])
    have e1 : (p.a + 1) * p.n = p.a * p.n + p.n := Nat.succ_mul _ _
    rw [← h.high r h₁ h₂]
    exact keepRG h₀ hf hok (by omega_using [h2, h3, e1, eD]) (by ap_tac)
  · have h3 : v * p.n + p.n ≤ 1024 := by
      have rf : 2 ^ (p.a - sA p) * p.n ≤ 1024 := hp.rf
      have : (v + 1) * p.n ≤ 2 ^ (p.a - sA p) * p.n := Nat.mul_le_mul_right _ (by omega_using [hv, hu])
      rw [Nat.succ_mul] at this; omega_using [this, rf]
    rw [← h.subRoots v hv]
    exact keepR h₀ hf hok (by rw [oRoots_eq, oSigTmp_eq]; omega_using [h3]) (by rw [oRoots_eq]; ap_tac)

end

end VG.Proof.SlhDsa.X86.ForsS
