module

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSBase
public import VerifiedGarbage.Proof.MlKem.X86.Leaf
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, a run's context

The values a run of `forsSign` from the entry state `s₀` computes with
(`pkS`, `a16S`, `skS`, `mdS`, the indices `ixS`, the nodes `nd` and private
key values `skv` of the FORS trees), what its precondition gives (`FP`), the
layout of the run (`lay`), and what its body may change (`gW`, the
contract's `changes`, the signature and the stack below the leaf's frame),
with the bytes that keeps: the lanes' `PK.seed` and addresses, `SK.seed`,
the digest and the arguments (`GF`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (E0 P0 frameR)

variable (p : Params) (stack : Nat)

section
variable (s₀ : State)

abbrev Sb : BitVec 32 := s₀.gpr .ebx
abbrev Sa : Addr := (Sb s₀).setWidth 64
abbrev Gb : BitVec 32 := arg s₀ 0
abbrev Ga : Addr := (Gb s₀).setWidth 64
/-- `esp` in the body. -/
abbrev Eb : BitVec 32 := E0 s₀ - 16
abbrev KP : Nat := (arg s₀ 1).toNat

/-- The run's layout. -/
def lay : Lay := ⟨Sa s₀, Ga s₀, p.forsSigLen, below (E0 s₀) stack, argsR s₀ 2⟩

def pkS : List Byte := bytesAt s₀.mem (at' (Sa s₀) (Layout.laneA 0)) p.n
def a16S : List Byte := bytesAt s₀.mem (at' (Sa s₀) (Layout.laneA 0 + p.n)) 16
def skS : List Byte := bytesAt s₀.mem (at' (Sa s₀) Layout.oSkSeed) p.n
def mdS : List Byte := mdAt p s₀.mem (Sa s₀)
/-- Index `t`. -/
def ixS (t : Nat) : Nat := (base2b (mdS p s₀) p.a p.k).getD t 0
/-- The FORS address of the key pair. -/
def adS : Adrs := forsAdrs (a16S p s₀) (KP s₀)
/-- Node `i` of height `z` of the FORS trees. -/
def nd (i z : Nat) : List Byte := forsNode p (skS p s₀) i z (pkS p s₀) (adS p s₀)
/-- The private key value of leaf `x`. -/
def skv (x : Nat) : List Byte := forsSkGen p (skS p s₀) (pkS p s₀) (adS p s₀) x

/-- What the body may change: the contract's `changes`, the signature, and
the stack below the leaf's frame. -/
def gW : List Pt :=
  [.s 0 1600, .s 2368 32, .s Layout.oVars 384, .s (Layout.oFrame 4) 256] ++
  (List.range 4).flatMap (fun k => [.s (Layout.laneA k + p.n + 16) (Layout.strideA - p.n - 16),
      .s (Layout.laneB k + p.n + 16) (Layout.strideB - p.n - 16)]) ++
  [.s Layout.oDigits 128, .s Layout.oN (32 * Layout.nodeSlots), .s Layout.oRoots 1024, .s Layout.oMsg 64,
    .s Layout.oFidx 320, .s Layout.oKeccak 512, .g 0 p.forsSigLen, .k (below (Eb s₀) (stack - 16))]

/-- The body's memory `m`, from the push's. -/
def GF (m : Mem) : Prop := Frame ((gW p stack s₀).map (Pt.reg (lay p stack s₀))) (P0 s₀).mem m

/-- The precondition. -/
structure FP : Prop where
  R : Regions 2 stack s₀ [] ⟨Ga s₀, p.forsSigLen⟩
  env : Env p s₀.mem (Sa s₀) (pkS p s₀) (a16S p s₀)

end

/-- The layout constants. -/
theorem laneA_eq (k : Nat) : Layout.laneA k = 3296 + 128 * k := rfl
theorem laneB_eq (k : Nat) : Layout.laneB k = 3808 + 2208 * k := rfl
theorem oVar_eq (f i : Nat) : Layout.oVar f i = 2400 + 128 * f + 8 * i := rfl
theorem oFrame_eq (f : Nat) : Layout.oFrame f = 2400 + 128 * f := rfl
theorem oN_eq : Layout.oN = 12640 := rfl
theorem oRoots_eq : Layout.oRoots = 29280 := rfl
theorem oDigest_eq : Layout.oDigest = 30304 := rfl
theorem oDigits_eq : Layout.oDigits = 30368 := rfl
theorem oMsg_eq : Layout.oMsg = 30496 := rfl
theorem oFidx_eq : Layout.oFidx = 31328 := rfl
theorem oKeccak_eq : Layout.oKeccak = 31648 := rfl
theorem oSigTmp_eq : Layout.oSigTmp = 32160 := rfl
theorem oSkSeed_eq : Layout.oSkSeed = 3168 := rfl
theorem nodeSlots_eq : Layout.nodeSlots = 520 := rfl
theorem strideA_eq : Layout.strideA = 128 := rfl
theorem strideB_eq : Layout.strideB = 2208 := rfl
theorem oVars_eq : Layout.oVars = 2400 := rfl

theorem sigLen_eq (p : Params) : p.forsSigLen = p.k * ((p.a + 1) * p.n) := by
  simp only [Params.forsSigLen]; rw [Nat.add_comm 1 p.a, Nat.mul_assoc]

theorem FP.E16 {p : Params} {stack : Nat} {s₀ : State} (hst : 36 ≤ stack) (h₀ : FP p stack s₀) :
    16 ≤ (E0 s₀).toNat := by
  have := h₀.R.sp; show 16 ≤ (s₀.gpr .esp).toNat; omega_using [this, hst]

theorem FP.wf {p : Params} {stack : Nat} {s₀ : State} (h₀ : FP p stack s₀) : (lay p stack s₀).Wf := by
  have R := h₀.R
  have sf := R.scr_fit; simp only [scratchLen] at sf
  have hS : (Sa s₀).toNat = (Sb s₀).toNat := Proof.MlKem.X86.toNat_setWidth64 _
  have hG : (Ga s₀).toNat = (Gb s₀).toNat := Proof.MlKem.X86.toNat_setWidth64 _
  have of := R.out_fit
  refine ⟨by simp only [lay]; rw [hS]; omega_using [sf], by simp only [lay]; rw [hG]; simp only at of; omega_using [of],
    R.out_scr, R.stk_scr, R.stk_out, R.args_scr, R.args_out, R.stk_args.symm⟩

/-! ## Apartness from `gW` -/

/-- A range of `scratch` apart from every part of `gW`. -/
theorem gW_apS {p : Params} {stack : Nat} {s₀ : State} (hn : p.n ≤ 32) {o l : Nat}
    (h₁ : (1600 ≤ o ∧ o + l ≤ 2368) ∨ (3168 ≤ o ∧ o + l ≤ 3296) ∨
      (∃ k < 4, Layout.laneA k ≤ o ∧ o + l ≤ Layout.laneA k + p.n + 16) ∨
      (∃ k < 4, Layout.laneB k ≤ o ∧ o + l ≤ Layout.laneB k + p.n + 16) ∨
      (Layout.oDigest ≤ o ∧ o + l ≤ Layout.oDigits)) :
    ∀ x ∈ gW p stack s₀, x.apS o l := by
  intro x hx
  simp only [gW, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hx
  rcases hx with ((rfl | rfl | rfl | rfl) | ⟨k', hk', rfl | rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Pt.apS]
  all_goals
    simp only [laneA_eq, laneB_eq, oVars_eq, oFrame_eq, strideA_eq, strideB_eq, oDigits_eq, oN_eq, nodeSlots_eq, oRoots_eq,
      oMsg_eq, oFidx_eq, oKeccak_eq, oDigest_eq] at h₁ ⊢
    rcases h₁ with h | h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | h <;> omega_arith

section
variable {p stack} {s₀ : State} (hp : PF p) (hst : 36 ≤ stack) (h₀ : FP p stack s₀)
include hst h₀

include hp in
theorem gW_ok : ∀ x ∈ gW p stack s₀, x.Ok (lay p stack s₀) := fun x hx => by
  have hn : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hs := sigLen_eq p
  simp only [gW, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hx
  rcases hx with ((rfl | rfl | rfl | rfl) | ⟨k', hk', rfl | rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Pt.Ok, laneA_eq, laneB_eq, oVars_eq, oFrame_eq, strideA_eq, strideB_eq, oDigits_eq, oN_eq, nodeSlots_eq,
      oRoots_eq, oMsg_eq, oFidx_eq, oKeccak_eq, oSigTmp_eq] <;> try omega_arith
  · simp only [lay]; omega_using []
  · exact below_inner (by omega_using [hst]) h₀.R.sp

/-- The push keeps everything apart from the stack below the entry `esp`. -/
theorem P0_keep {a : Addr} {l : Nat} (hd : Region.Disjoint ⟨a, l⟩ (below (E0 s₀) stack)) (hl : l ≤ 2 ^ 64) :
    bytesAt (P0 s₀).mem a l = bytesAt s₀.mem a l := by
  have hE := h₀.E16 hst
  have hP := pushed_frame (rs := Impl.MlKem.X86.saveRegs) (s := s₀) (by decide)
    (by rw [Proof.MlKem.X86.saveRegs_len]; exact hE)
  rw [Proof.MlKem.X86.saveRegs_len] at hP
  refine Proof.MlKem.bytesAt_frame hP (fun r hr => ?_) hl
  simp only [List.mem_singleton] at hr; subst hr
  exact hd.sub_right (below_sub (by omega_using [hst]) h₀.R.sp)

variable {m : Mem} (hG : GF p stack s₀ m)
include hp hG

/-- The push and the body keep a range of `scratch` apart from `gW`. -/
theorem GF.keep {o l : Nat} (hl : o + l ≤ Layout.oSigTmp) (hap : ∀ x ∈ gW p stack s₀, x.apS o l) :
    bytesAt m (at' (Sa s₀) o) l = bytesAt s₀.mem (at' (Sa s₀) o) l := by
  rw [show at' (Sa s₀) o = (lay p stack s₀).Sa + BitVec.ofNat 64 o from rfl,
    keepS h₀.wf hG (gW_ok hp hst h₀) hl hap]
  exact P0_keep hst h₀ ((h₀.R.stk_scr.sub_right
    (Offset.sub_base _ (by simp only [scratchLen]; have := oSigTmp_eq; omega_using [hl, this]))).symm)
    (by have := oSigTmp_eq; omega_using [hl, this])

/-- The push and the body keep the arguments. -/
theorem GF.arg {i : Nat} (hi : i < 2) : m.readW (argAddr s₀ i) 32 = arg s₀ i := by
  have hY := h₀.wf
  have R := h₀.R
  have hc : (argsR s₀ 2).Contains (argAddr s₀ i) 4 := Proof.MlKem.X86.arg_contains hi R.sp'
  have e := keepA hY hG (gW_ok hp hst h₀) (a := argAddr s₀ i) (l := 4) hc (by decide)
  have e' := e.trans (P0_keep hst h₀ ((R.stk_args.sub_right (Proof.MlKem.X86.sub_of_contains hc)).symm) (by decide))
  show m.readW (argAddr s₀ i) 32 = s₀.mem.readW (argAddr s₀ i) 32
  exact readW_of_bytes (m := m) (m' := s₀.mem) (a := argAddr s₀ i) (b := argAddr s₀ i) e'

/-- The push and the body keep the lanes' `PK.seed` and addresses, and the table. -/
theorem GF.env : Env p m (Sa s₀) (pkS p s₀) (a16S p s₀) := by
  have hn : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have E := h₀.env
  refine ⟨(famOf p).tab_congr E.rc fun q h₁ h₂ => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk => ?_⟩
  · have := hG.keep hp hst h₀ (o := q) (l := 1) (by rw [oSigTmp_eq]; omega_using [h₂])
      (gW_apS hn (.inl ⟨h₁, by omega_using [h₂]⟩))
    simpa [bytesAt] using this
  · rw [hG.keep hp hst h₀ (by rw [oSigTmp_eq, laneA_eq]; omega_using [hk, hn])
      (gW_apS hn (.inr (.inr (.inl ⟨k, hk, by omega_using [], by omega_using []⟩))))]
    exact E.seedA k hk
  · rw [hG.keep hp hst h₀ (by rw [oSigTmp_eq, laneB_eq]; omega_using [hk, hn])
      (gW_apS hn (.inr (.inr (.inr (.inl ⟨k, hk, by omega_using [], by omega_using []⟩)))))]
    exact E.seedB k hk
  · rw [hG.keep hp hst h₀ (by rw [oSigTmp_eq, laneA_eq]; omega_using [hk, hn])
      (gW_apS hn (.inr (.inr (.inl ⟨k, hk, by omega_using [], by omega_using []⟩))))]
    exact E.adrsA k hk
  · rw [hG.keep hp hst h₀ (by rw [oSigTmp_eq, laneB_eq]; omega_using [hk, hn])
      (gW_apS hn (.inr (.inr (.inr (.inl ⟨k, hk, by omega_using [], by omega_using []⟩)))))]
    exact E.adrsB k hk

/-- The push and the body keep `SK.seed`. -/
theorem GF.sk : SkAt p m (Sa s₀) (skS p s₀) := by
  have hn : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  exact hG.keep hp hst h₀ (by rw [oSigTmp_eq, oSkSeed_eq]; omega_using [hn])
    (gW_apS hn (.inr (.inl ⟨Nat.le_of_eq oSkSeed_eq.symm, by rw [oSkSeed_eq]; omega_using [hn]⟩)))

end

end VG.Proof.SlhDsa.X86.ForsS
