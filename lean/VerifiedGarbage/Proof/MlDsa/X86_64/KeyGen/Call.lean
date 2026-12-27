module

public import VerifiedGarbage.Proof.MlKem.X86_64.KCall
public import VerifiedGarbage.Impl.MlDsa.X86_64.KeyGen.KeyGen
public import VerifiedGarbage.Impl.MlDsa.X86_64.KeyGen.Prims
public import VerifiedGarbage.Proof.Framework.Bitslice.Lanes
public import VerifiedGarbage.Proof.Framework.CallLay
public import VerifiedGarbage.Proof.Framework.Range
public import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.ModeSim
public import VerifiedGarbage.Proof.Framework.X86_64.RelCT
public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
public import VerifiedGarbage.Proof.MlDsa.Arith.Zq
public import VerifiedGarbage.Proof.MlDsa.FusedInverseContract
public import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly
public import VerifiedGarbage.Proof.MlDsa.RowPackContract
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Rej8
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Rej8Contract
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Started
public import VerifiedGarbage.Proof.MlKem.PolyW
public import VerifiedGarbage.Proof.MlKem.X86_64.Cbd16Avx2
public import VerifiedGarbage.Proof.MlKem.X86_64.CompressEncode
public import VerifiedGarbage.Proof.MlKem.X86_64.DecMulV
public import VerifiedGarbage.Proof.MlKem.X86_64.Decode12
public import VerifiedGarbage.Proof.MlKem.X86_64.Decode12Avx2
public import VerifiedGarbage.Proof.MlKem.X86_64.DecodeDecompress
public import VerifiedGarbage.Proof.MlKem.X86_64.EncMulV
public import VerifiedGarbage.Proof.MlKem.X86_64.Encode12
public import VerifiedGarbage.Proof.MlKem.X86_64.FragC
public import VerifiedGarbage.Proof.MlKem.X86_64.FragCall
public import VerifiedGarbage.Proof.MlKem.X86_64.KgMulV
public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeAcc
public import VerifiedGarbage.Proof.MlKem.X86_64.NttR.Top
public import VerifiedGarbage.Proof.MlKem.X86_64.SampleCT
public import VerifiedGarbage.Proof.MlKem.X86_64.TopBase
public import VerifiedGarbage.Proof.MlKem.X86_64.VLay42
public import VerifiedGarbage.Proof.MlKem.X86_64.VMxcsr
public import VerifiedGarbage.Proof.MlKem.X86_64.VPack
public import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
public import VerifiedGarbage.Proof.MlKem.X86_64.Zero
public import VerifiedGarbage.Proof.Sha3.Arith
public import VerifiedGarbage.Proof.Sha3.X86_64.Permute
public import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad
public import VerifiedGarbage.Proof.Sha3.X86_64.X4.Wp
public import VerifiedGarbage.Spec.MlDsa.Contract
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlDsa.Arith.DotSum
import VerifiedGarbage.Proof.MlDsa.Sample.Hash
import VerifiedGarbage.Proof.MlKem.X86_64.ArithOk
import VerifiedGarbage.Proof.MlKem.X86_64.Lit
import VerifiedGarbage.Proof.MlKem.X86_64.YLanes


/-!
# ML-DSA key generation on x86-64: its contract, parameters and buffers

The contract the proof is written against (`kgK p`, which the shared contract
implies), the facts about the parameter sets it uses (`PFacts`), the layout of
its buffers (`scratch`, `pk` and `sk` in `rbx`, `r12` and `r13`: `kgR`,
`kgW p`; `seed` is in `r14` only until the first hash, which reads it with
`kgR0`), and the checks of pointers into them, for any
parameter set, which `lay` proves from the offsets by `omega`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.KeyGen

open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.MlKem.X86_64 (Ptr sc oSS oSV)
open VG.Impl.MlDsa.X86_64.KeyGen
open VG.Spec.MlDsa (Params keyGenScratchWords mlDsa44 mlDsa65 mlDsa87)
open VG.Spec.Sha3 (bytesAt)

/-! ## The parameter sets -/

/-- What the proof uses of a parameter set. -/
structure PFacts (p : Params) : Prop where
  k : 1 ≤ p.k ∧ p.k ≤ 8
  l : 1 ≤ p.ℓ ∧ p.ℓ ≤ 7
  kl : 16 ≤ p.k * p.ℓ ∧ p.k * p.ℓ ≤ 56
  eta : (p.η = 2 ∧ lenS p = 96) ∨ (p.η = 4 ∧ lenS p = 128)
  pk : p.pkLen = 32 + 320 * p.k
  sk : p.skLen = oT0 p + 416 * p.k
  /-- Which parameter set: a check about one can be decided for each (`layd`). -/
  mem : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87

theorem pfacts {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : PFacts p := by
  have hm := hp
  rcases hp with rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, hm⟩

/-! ## The contract -/

/-- The size of `scratch`, in bytes. -/
abbrev scrLen (p : Params) : Nat := keyGenScratchWords p * 8

/-- `vg_mldsa*_keygen(seed = rdi, pk = rsi, sk = rdx, scratch = rcx) -> eax`, with 32 bytes of stack. -/
def kgK (p : Params) : Contract isa where
  pre s :=
    32 ≤ (s.gpr .rsp).toNat ∧
    s.rd = [⟨s.gpr .rdi, 32⟩] ∧ s.wr = [⟨s.gpr .rsi, p.pkLen⟩, ⟨s.gpr .rdx, p.skLen⟩, ⟨s.gpr .rcx, scrLen p⟩] ∧
    Region.Disjoint ⟨s.gpr .rdi, 32⟩ ⟨s.gpr .rsi, p.pkLen⟩ ∧ Region.Disjoint ⟨s.gpr .rdi, 32⟩ ⟨s.gpr .rdx, p.skLen⟩ ∧
    Region.Disjoint ⟨s.gpr .rdi, 32⟩ ⟨s.gpr .rcx, scrLen p⟩ ∧
    Region.Disjoint ⟨s.gpr .rsi, p.pkLen⟩ ⟨s.gpr .rdx, p.skLen⟩ ∧
    Region.Disjoint ⟨s.gpr .rsi, p.pkLen⟩ ⟨s.gpr .rcx, scrLen p⟩ ∧
    Region.Disjoint ⟨s.gpr .rdx, p.skLen⟩ ⟨s.gpr .rcx, scrLen p⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdi, 32⟩ ∧ (retR s).Disjoint ⟨s.gpr .rsi, p.pkLen⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdx, p.skLen⟩ ∧ (retR s).Disjoint ⟨s.gpr .rcx, scrLen p⟩ ∧
    (below (s.gpr .rsp) 32).Disjoint ⟨s.gpr .rdi, 32⟩ ∧ (below (s.gpr .rsp) 32).Disjoint ⟨s.gpr .rsi, p.pkLen⟩ ∧
    (below (s.gpr .rsp) 32).Disjoint ⟨s.gpr .rdx, p.skLen⟩ ∧
    (below (s.gpr .rsp) 32).Disjoint ⟨s.gpr .rcx, scrLen p⟩ ∧
    (s.gpr .rdi).toNat + 32 ≤ 2 ^ 64 ∧ (s.gpr .rsi).toNat + p.pkLen ≤ 2 ^ 64 ∧
    (s.gpr .rdx).toNat + p.skLen ≤ 2 ^ 64 ∧ (s.gpr .rcx).toNat + scrLen p ≤ 2 ^ 64
  post s s' :=
    Spec.MlDsa.Outcome (fun b => Spec.MlDsa.keyGenInternal p b (bytesAt s.mem (s.gpr .rdi) 32))
      ((s'.gpr .rax).setWidth 32) (bytesAt s'.mem (s.gpr .rsi) p.pkLen, bytesAt s'.mem (s.gpr .rdx) p.skLen)
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .rsp = s₂.gpr .rsp ∧
    Spec.MlDsa.keyGenLeak p (bytesAt s₁.mem (s₁.gpr .rdi) 32) = Spec.MlDsa.keyGenLeak p (bytesAt s₂.mem (s₂.gpr .rdi) 32)

/-! ## The layout -/

/-- The pointers the function keeps. -/
abbrev kgM : List (Reg × Reg) := [(.rbx, .rcx), (.r12, .rsi), (.r13, .rdx)]
/-- Them and `seed`, until the first hash: `r14` is free afterwards. -/
abbrev kgM0 : List (Reg × Reg) := [(.rbx, .rcx), (.r14, .rdi), (.r12, .rsi), (.r13, .rdx)]
/-- No buffer is only read after the first hash. -/
abbrev kgR : List (Reg × Nat) := []
/-- `seed`, until the first hash. -/
abbrev kgR0 : List (Reg × Nat) := [(.r14, 32)]
/-- `scratch`, `pk` and `sk`. -/
abbrev kgW (p : Params) : List (Reg × Nat) := [(.rbx, scrLen p), (.r12, p.pkLen), (.r13, p.skLen)]
abbrev kgB (p : Params) : List (Reg × Nat) := kgR ++ kgW p
abbrev kgB0 (p : Params) : List (Reg × Nat) := kgR0 ++ kgW p

theorem kgB_bases (p : Params) : ∀ b ∈ kgB p, b.1 ∈ bases := fun b hb => by
  simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> simp [bases]
theorem kgB0_bases (p : Params) : ∀ b ∈ kgB0 p, b.1 ∈ bases := fun b hb => by
  simp only [kgB0, kgR0, kgW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> simp [bases]
theorem kgM_bases : ∀ q ∈ kgM, q.1 ∈ bases := by decide
theorem kgM0_bases : ∀ q ∈ kgM0, q.1 ∈ bases := by decide

/-- After the first hash, the pointers but `seed`'s. -/
theorem topKg {σ s : State} (h : Top kgM0 σ s) : Top kgM σ s :=
  ⟨h.rd, h.wr, h.rsp, fun q hq => h.regs q (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; rcases hq with h | h | h <;> simp [h]), h.saved, h.bp, h.ret⟩

theorem kgLay0 {p : Params} (hF : PFacts p) {σ s : State} (hp : (kgK p).pre σ) (h : Top kgM0 σ s) :
    Lay kgR0 (kgW p) s := by
  obtain ⟨_, hrd, hwr, d1, d2, d3, d4, d5, d6, r1, r2, r3, r4, k1, k2, k3, k4, n1, n2, n3, n4⟩ := hp
  have e1 : s.gpr .rbx = σ.gpr .rcx := h.regs (.rbx, .rcx) (by decide)
  have e2 : s.gpr .r14 = σ.gpr .rdi := h.regs (.r14, .rdi) (by decide)
  have e3 : s.gpr .r12 = σ.gpr .rsi := h.regs (.r12, .rsi) (by decide)
  have e4 : s.gpr .r13 = σ.gpr .rdx := h.regs (.r13, .rdx) (by decide)
  have mem : ∀ r ∈ σ.rd ++ σ.wr, InRegions (s.rd ++ s.wr) r.base r.len := fun r hr =>
    ⟨r, by rw [h.rd, h.wr]; exact hr, Region.contains_self _ _⟩
  have hs : scrLen p < 2 ^ 32 := by
    have := hF.k; have := hF.l; have := hF.kl; simp only [scrLen, keyGenScratchWords]; omega_arith
  have hpk : p.pkLen < 2 ^ 32 := by rw [hF.pk]; have := hF.k; omega_using [this]
  have hsk : p.skLen < 2 ^ 32 := by
    rw [hF.sk]; have := hF.k; have := hF.l
    rcases hF.eta with ⟨_, he⟩ | ⟨_, he⟩ <;> simp only [oT0, he] <;> omega_arith
  refine Lay.of (fa4 (by decide) hs hpk hsk) (pw4 ?_ ?_ ?_ ?_ ?_ ?_) (fa4 ?_ ?_ ?_ ?_) (fa4 ?_ ?_ ?_ ?_)
    (fa4 ?_ ?_ ?_ ?_) (fa3 ?_ ?_ ?_) (fa4 ?_ ?_ ?_ ?_) <;> simp only [e1, e2, e3, e4, h.rsp, retR]
  · exact fun _ => d3
  · exact fun _ => d1
  · exact fun _ => d2
  · exact fun _ => d5.symm
  · exact fun _ => d6.symm
  · exact fun _ => d4
  exacts [k1, k4, k2, k3, n1, n4, n2, n3,
    mem ⟨σ.gpr .rdi, 32⟩ (by rw [hrd]; simp), mem ⟨σ.gpr .rcx, scrLen p⟩ (by rw [hwr]; simp),
    mem ⟨σ.gpr .rsi, p.pkLen⟩ (by rw [hwr]; simp), mem ⟨σ.gpr .rdx, p.skLen⟩ (by rw [hwr]; simp),
    ⟨_, by rw [h.wr, hwr]; simp, Region.contains_self _ _⟩, ⟨_, by rw [h.wr, hwr]; simp, Region.contains_self _ _⟩,
    ⟨_, by rw [h.wr, hwr]; simp, Region.contains_self _ _⟩, r1, r4, r2, r3]

theorem kgLay {p : Params} (hF : PFacts p) {σ s : State} (hp : (kgK p).pre σ) (h : Top kgM σ s) :
    Lay kgR (kgW p) s := by
  obtain ⟨_, hrd, hwr, d1, d2, d3, d4, d5, d6, r1, r2, r3, r4, k1, k2, k3, k4, n1, n2, n3, n4⟩ := hp
  have e1 : s.gpr .rbx = σ.gpr .rcx := h.regs (.rbx, .rcx) (by decide)
  have e3 : s.gpr .r12 = σ.gpr .rsi := h.regs (.r12, .rsi) (by decide)
  have e4 : s.gpr .r13 = σ.gpr .rdx := h.regs (.r13, .rdx) (by decide)
  have mem : ∀ r ∈ σ.rd ++ σ.wr, InRegions (s.rd ++ s.wr) r.base r.len := fun r hr =>
    ⟨r, by rw [h.rd, h.wr]; exact hr, Region.contains_self _ _⟩
  have hs : scrLen p < 2 ^ 32 := by
    have := hF.k; have := hF.l; have := hF.kl; simp only [scrLen, keyGenScratchWords]; omega_arith
  have hpk : p.pkLen < 2 ^ 32 := by rw [hF.pk]; have := hF.k; omega_using [this]
  have hsk : p.skLen < 2 ^ 32 := by
    rw [hF.sk]; have := hF.k; have := hF.l
    rcases hF.eta with ⟨_, he⟩ | ⟨_, he⟩ <;> simp only [oT0, he] <;> omega_arith
  refine Lay.of (fa3 hs hpk hsk) (pw3 ?_ ?_ ?_) (fa3 ?_ ?_ ?_) (fa3 ?_ ?_ ?_)
    (fa3 ?_ ?_ ?_) (fa3 ?_ ?_ ?_) (fa3 ?_ ?_ ?_) <;> simp only [e1, e3, e4, h.rsp, retR]
  · exact fun _ => d5.symm
  · exact fun _ => d6.symm
  · exact fun _ => d4
  exacts [k4, k2, k3, n4, n2, n3,
    mem ⟨σ.gpr .rcx, scrLen p⟩ (by rw [hwr]; simp),
    mem ⟨σ.gpr .rsi, p.pkLen⟩ (by rw [hwr]; simp), mem ⟨σ.gpr .rdx, p.skLen⟩ (by rw [hwr]; simp),
    ⟨_, by rw [h.wr, hwr]; simp, Region.contains_self _ _⟩, ⟨_, by rw [h.wr, hwr]; simp, Region.contains_self _ _⟩,
    ⟨_, by rw [h.wr, hwr]; simp, Region.contains_self _ _⟩, r4, r2, r3]

/-! ## Checks of pointers, by `omega` -/

theorem inB_rbx (p : Params) (o l : Nat) : inB (kgB p) (.rbx, o) l = decide (o + l ≤ scrLen p) := rfl
theorem inB_r12 (p : Params) (o l : Nat) : inB (kgB p) (.r12, o) l = decide (o + l ≤ p.pkLen) := rfl
theorem inB_r13 (p : Params) (o l : Nat) : inB (kgB p) (.r13, o) l = decide (o + l ≤ p.skLen) := rfl
theorem inB_rbxW (p : Params) (o l : Nat) : inB (kgW p) (.rbx, o) l = decide (o + l ≤ scrLen p) := rfl
theorem inB_r12W (p : Params) (o l : Nat) : inB (kgW p) (.r12, o) l = decide (o + l ≤ p.pkLen) := rfl
theorem inB_r13W (p : Params) (o l : Nat) : inB (kgW p) (.r13, o) l = decide (o + l ≤ p.skLen) := rfl

theorem sepB_same (bs : List (Reg × Nat)) (r : Reg) (o l o' l' : Nat) :
    sepB bs (r, o) l (r, o') l' = (inB bs (r, o) l && inB bs (r, o') l' && (decide (o + l ≤ o') || decide (o' + l' ≤ o))) := by
  simp [sepB]

theorem sepB_diff (bs : List (Reg × Nat)) {r r' : Reg} (h : r ≠ r') (hw : r ∈ wRegs ∨ r' ∈ wRegs) (o l o' l' : Nat) :
    sepB bs (r, o) l (r', o') l' = (inB bs (r, o) l && inB bs (r', o') l') := by
  have h1 : (r != r') = true := bne_iff_ne.mpr h
  have h2 : (r == r') = false := beq_eq_false_iff_ne.mpr h
  have h3 : (decide (r ∈ wRegs) || decide (r' ∈ wRegs)) = true := by simpa using hw
  simp only [sepB, h1, h2, h3, Bool.false_and, Bool.or_false, Bool.and_true]

/-- The pairs of distinct registers of the layout, one of them written. -/
theorem sepB_bx_12 (bs : List (Reg × Nat)) (o l o' l' : Nat) :
    sepB bs (.rbx, o) l (.r12, o') l' = (inB bs (.rbx, o) l && inB bs (.r12, o') l') :=
  sepB_diff bs (by decide) (by decide) o l o' l'
theorem sepB_12_bx (bs : List (Reg × Nat)) (o l o' l' : Nat) :
    sepB bs (.r12, o) l (.rbx, o') l' = (inB bs (.r12, o) l && inB bs (.rbx, o') l') :=
  sepB_diff bs (by decide) (by decide) o l o' l'
theorem sepB_bx_13 (bs : List (Reg × Nat)) (o l o' l' : Nat) :
    sepB bs (.rbx, o) l (.r13, o') l' = (inB bs (.rbx, o) l && inB bs (.r13, o') l') :=
  sepB_diff bs (by decide) (by decide) o l o' l'
theorem sepB_13_bx (bs : List (Reg × Nat)) (o l o' l' : Nat) :
    sepB bs (.r13, o) l (.rbx, o') l' = (inB bs (.r13, o) l && inB bs (.rbx, o') l') :=
  sepB_diff bs (by decide) (by decide) o l o' l'
theorem sepB_12_13 (bs : List (Reg × Nat)) (o l o' l' : Nat) :
    sepB bs (.r12, o) l (.r13, o') l' = (inB bs (.r12, o) l && inB bs (.r13, o') l') :=
  sepB_diff bs (by decide) (by decide) o l o' l'
theorem sepB_13_12 (bs : List (Reg × Nat)) (o l o' l' : Nat) :
    sepB bs (.r13, o) l (.r12, o') l' = (inB bs (.r13, o) l && inB bs (.r12, o') l') :=
  sepB_diff bs (by decide) (by decide) o l o' l'

/-- Unfolds the checks of pointers into the layout into arithmetic, then
`omega` (in each case of `η`). -/
tactic_template "lay" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
                       set_option linter.unusedSimpArgs false in
                       simp (config := { decide := true }) only [VG.Proof.MlKem.X86_64.keepB, VG.Proof.MlDsa.X86_64.KeyGen.sepB_same,
                         VG.Proof.MlDsa.X86_64.KeyGen.sepB_bx_12, VG.Proof.MlDsa.X86_64.KeyGen.sepB_12_bx,
                         VG.Proof.MlDsa.X86_64.KeyGen.sepB_bx_13, VG.Proof.MlDsa.X86_64.KeyGen.sepB_13_bx,
                         VG.Proof.MlDsa.X86_64.KeyGen.sepB_12_13, VG.Proof.MlDsa.X86_64.KeyGen.sepB_13_12,
                         VG.Proof.MlDsa.X86_64.KeyGen.inB_rbx,
                         VG.Proof.MlDsa.X86_64.KeyGen.inB_r12, VG.Proof.MlDsa.X86_64.KeyGen.inB_r13,
                         VG.Proof.MlDsa.X86_64.KeyGen.inB_rbxW, VG.Proof.MlDsa.X86_64.KeyGen.inB_r12W,
                         VG.Proof.MlDsa.X86_64.KeyGen.inB_r13W, List.all_cons, List.all_nil,
                         Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.and_true, Bool.true_and, true_and, and_true, $ls,*]
                       set_option linter.unusedSimpArgs false in
                       try simp only [VG.Proof.MlDsa.X86_64.KeyGen.scrLen, VG.Spec.MlDsa.keyGenScratchWords,
                         VG.Impl.MlDsa.X86_64.KeyGen.oP, VG.Impl.MlDsa.X86_64.KeyGen.oSB,
                         VG.Impl.MlDsa.X86_64.KeyGen.oSA8, VG.Impl.MlDsa.X86_64.KeyGen.oR8,
                         VG.Impl.MlDsa.X86_64.KeyGen.oHX, VG.Impl.MlDsa.X86_64.KeyGen.oKL, VG.Impl.MlKem.X86_64.oSS,
                         VG.Impl.MlKem.X86_64.oSV, VG.Impl.MlDsa.X86_64.KeyGen.oT0, $ls,*]
                       and_intros <;> omega_arith))

/-- `lay` without extra lemmas. -/
tactic_template "lay" : tactic => `(tactic| lay [])

end VG.Proof.MlDsa.X86_64.KeyGen

end

/-! ### `MlDsa.X86_64.KeyGen.Base`, which this module and modules that import it used -/

section

/-!
# ML-DSA key generation on x86-64: the primitives, and calling them

Key generation is proven for any implementations of the primitives it calls
(`Prims`) that are verified against their contracts, with at most 16 bytes of
stack, and that change the stack pointer only by calls nested at most twice
(`Callee`, `PrimsOk`): as ML-KEM's top-level functions on x86-64
(`Proof/MlKem/X86_64/`), whose framework (layouts of buffers, calls, the
sponge) the proofs use.

A primitive may load MXCSR (as the MXCSR prologue of Intel's MCDT does), so
MXCSR's control bits (`MX`) are carried from its `abiPreserved`
(`WP.callMx`, `glueCallMx_ok`), and from code that never loads MXCSR
(`WP.mx`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.KeyGen

open VG.Impl.MlDsa.X86_64.Sample.Rej8 (Count)
open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.MlDsa.X86_64.KeyGen (Prims)

/-! ## The primitives -/

/-- Code `c` verified against the contract `k stk` of some stack `stk ≤ 16`,
that never writes `rsp` but by calls nested at most twice. -/
structure Callee (c : Prog isa) (k : Nat → Contract isa) : Prop where
  verified : ∃ stk, stk ≤ 16 ∧ Verified X86_64.target c (k stk)
  nosp : NoSp c
  mx : c.allInstrs (fun i => !touchesMxcsr i) = true
  depth : c.depth ≤ 2

/-- `vg_mldsa_rej_ntt_poly8`: verified with 24 bytes of stack, never writing `rsp` but by calls nested at
most three deep. -/
structure Callee8 (c : Prog isa) : Prop where
  verified : Verified X86_64.target c (Proof.MlDsa.rejNTT8Contract X86_64.abi 24)
  nosp : NoSp c
  mx : c.allInstrs (fun i => !touchesMxcsr i) = true
  depth : c.depth ≤ 3

/-- `vg_mldsa_rej_ntt_poly7_absorb` or `_poly3_absorb`, for each number `m` of blocks to absorb. -/
structure CalleeH (N : Count) (c : Prog isa) : Prop where
  ok : ∀ m, m ≠ 0 → ∀ s, (Rej8.gK m N).pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ (Rej8.gK m N).post s s'
  ct : ∀ m, m ≠ 0 → ConstantTime isa (Rej8.gK m N).pre (Rej8.gK m N).pub c
  nosp : NoSp c
  depth : c.depth ≤ 3

/-- The sponge functions of `P` are verified against their contracts, and never
load MXCSR or write `rsp` (`Proof.MlKem.X86_64.SpongeOk`): those over any
implementation of Keccak-f[1600] (`KeccakOk.of_permutation`), or calls of them
through a selector. -/
abbrev KeccakOk (P : Prims) : Prop := Proof.MlKem.X86_64.SpongeOk P.absorb P.pad P.squeeze

/-- The sponge functions over an implementation of Keccak-f[1600]. -/
theorem KeccakOk.of_permutation {P : Prims} (Q : Proof.Sha3.X86_64.Permutation)
    (ha : P.absorb = Impl.Sha3.X86_64.Stream.absorbWith Q.callee) (hp : P.pad = Impl.Sha3.X86_64.Stream.padWith Q.callee)
    (hs : P.squeeze = Impl.Sha3.X86_64.Stream.squeezeWith Q.callee) : KeccakOk P := by
  rw [KeccakOk, ha, hp, hs]; exact Proof.MlKem.X86_64.SpongeOk.of_permutation Q

/-- Verified implementations of the primitives key generation calls. -/
structure PrimsOk (P : Prims) : Prop where
  ntt : Callee P.ntt (fun stk => Proof.MlDsa.Arith.Representation.nttContract P.montgomery X86_64.abi stk)
  rejBounded : Callee P.rejBounded (fun stk => Sample.rejBoundedContract X86_64.abi stk)
  rejBoundedRet : Verified X86_64.target P.rejBounded (Sample.rejBoundedContract X86_64.abi 16) ∧ RetPub (Sample.rejBoundedContract X86_64.abi 16) P.rejBounded
  rowPack : Callee P.rowPack (fun stk => Proof.MlDsa.rowPackContract X86_64.abi stk)
  bitPack : Callee P.bitPack (fun stk => Proof.MlDsa.bitPackContract X86_64.abi stk)
  rej8 : Callee8 P.rej8
  rej8Ret : RetPub (Proof.MlDsa.rejNTT8Contract X86_64.abi 24) P.rej8
  rejh : ∀ N, CalleeH N (P.rejh N)
  streams : ∃ v, Callee P.streams (fun stk => Sample.streamsContract v X86_64.abi stk)
  dot : ∀ c, c = 4 ∨ c = 5 ∨ c = 7 →
    Callee (P.dot c) (fun stk => Proof.MlDsa.Arith.Representation.dotContract c P.montgomery X86_64.abi stk)
  invNtt : Callee P.invNtt (fun stk => Proof.MlDsa.Arith.Representation.inverseContract P.montgomery X86_64.abi stk)
  keccak : KeccakOk P

/-! ## MXCSR -/

/-- The control bits of MXCSR, which `abiPreserved` keeps. -/
abbrev MX (s : State) : BitVec 10 := s.mxcsr.extractLsb' 6 10

/-- Code that never loads MXCSR keeps it. -/
theorem WP.mx {c : Prog isa} (hc : ∀ i ∈ instrs c, loadsMxcsr i = false) {s : State} {Q : State → Prop}
    (h : WP isa c s Q) : WP isa c s fun s' => Q s' ∧ MX s' = MX s := by
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, hq, by rw [MX, MX, Exec.mxcsr hc he]⟩

/-- Whether no instruction of `c` loads MXCSR. -/
noncomputable def noLd (c : Prog isa) : Bool := c.allInstrs fun i => !loadsMxcsr i

theorem noLd_spec {c : Prog isa} (h : noLd c = true) : ∀ i ∈ instrs c, loadsMxcsr i = false := by
  unfold noLd at h
  rw [Code.allInstrs_eq, List.all_eq_true] at h
  exact fun i hi => by simpa using h i hi

/-- `WP.call`, which also keeps MXCSR's control bits, from the callee's `abiPreserved`. -/
theorem WP.callMx {n : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hsp : NoSp c) (hd : 8 * c.depth + 16 < 2 ^ 64)
    {s : State} {rd wr : List Region} (hpre : k.pre (s.callEntry.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      Frame (wr ++ [below (s.gpr .rsp) (8 * (c.depth + 1))]) s.mem s'.mem → MX s' = MX s →
      (∃ s₂ : State, s₂.mem = s'.mem ∧ (∀ r, r ≠ .rsp → s₂.gpr r = s'.gpr r) ∧
        k.post (s.callEntry.withRegions rd wr) s₂) → Q s') :
    WP isa (.call n c) s Q := by
  obtain ⟨t, s₁, he, habi, hpost⟩ := hv _ hpre
  have hf := Exec.frameSp he hsp (by omega_using [hd])
  simp only [State.withRegions_wr, State.withRegions_gpr, State.withRegions_mem,
    State.callEntry_rsp] at hf
  have he' := Exec.widen he (rd := s.rd) (wr := s.wr) (by simpa using hc) (by simpa using hw)
  simp only [State.withRegions_withRegions] at he'
  rw [show s.callEntry.withRegions s.rd s.wr = s.callEntry from rfl] at he'
  let s₂ := s₁.withRegions s.rd s.wr
  have hs₂ : s₂ = s₁.withRegions s.rd s.wr := rfl
  have hsp₂ : s₂.gpr .rsp = s.gpr .rsp - 8 := by
    rw [hs₂, State.withRegions_gpr, habi.1 .rsp (by simp [calleeSaved])]; simp
  have hret : isa.ret s.callEntry s₂ = some (s₂.setReg .rsp (s₂.gpr .rsp + 8)) := by
    simp only [isa, ret]
    refine ite_eq_left ⟨by rw [hsp₂, State.callEntry_rsp], ?_⟩
    have := habi.2.1
    simp only [State.withRegions_gpr, State.withRegions_mem, State.callEntry_rsp] at this
    rw [hsp₂, State.callEntry_rsp]; exact this
  have hrsp : (s₂.setReg .rsp (s₂.gpr .rsp + 8)).gpr .rsp = s.gpr .rsp := by
    simp only [State.setReg, ite_true, hsp₂]; exact BitVec.sub_add_cancel _ _
  have hkeep : ∀ r, r ≠ .rsp → (s₂.setReg .rsp (s₂.gpr .rsp + 8)).gpr r = s₂.gpr r :=
    fun r h => by simp [State.setReg, h]
  refine ⟨_, _, .call (call_callEntry s) he' hret, hQ _ rfl rfl (fun r hr' => ?_) ?_ habi.2.2
    ⟨s₁, rfl, fun r h => (hkeep r h).symm, hpost⟩⟩
  · by_cases h : r = .rsp
    · subst h; exact hrsp
    · rw [hkeep r h, hs₂, State.withRegions_gpr, habi.1 r hr', State.withRegions_gpr,
        State.callEntry_gpr _ h]
  · have f₀ : Frame (wr ++ [below (s.gpr .rsp) (8 * (c.depth + 1))]) s.mem s.callEntry.mem :=
      Frame.writeW (Frame.refl _ _) (List.mem_append_right _ (List.mem_singleton_self _)) _
        (below_call _ (by omega_using []) (by omega_using [hd]))
    have f₁ : Frame (wr ++ [below (s.gpr .rsp) (8 * (c.depth + 1))]) s.callEntry.mem s₁.mem :=
      Frame.sub hf fun r hr => by
        rcases List.mem_append.mp hr with hr | hr
        · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
        · simp only [List.mem_singleton] at hr; subst hr
          refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
          rw [show 8 * (c.depth + 1) = 8 * c.depth + 8 by omega_using []]
          exact below_callee _ _
    exact Frame.trans f₀ f₁

/-- `glueCall_ok`, keeping MXCSR's control bits. -/
theorem glueCallMx_ok {glue : List Instr} {n : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hsp : NoSp c) (hd : c.depth ≤ 3) (hgl : ∀ i ∈ glue, loadsMxcsr i = false) {s : State}
    {V : State → Prop}
    (hg : WP isa (.block glue) s fun s1 => (V s1 ∧ s1.mem = s.mem) ∧ Keep MlKem.X86_64.argRegs s s1)
    {rd wr : List Region} (hpre : ∀ s1, V s1 → s1.mem = s.mem → Keep MlKem.X86_64.argRegs s s1 →
      k.pre (s1.callEntry.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) :
    WP isa (.seq (.block glue) (.call n c)) s fun s' => Post s s' wr ∧ MX s' = MX s ∧
      ∃ s1, V s1 ∧ s1.mem = s.mem ∧ Keep MlKem.X86_64.argRegs s s1 ∧ ∃ s₂ : State, s₂.mem = s'.mem ∧
        (∀ r, r ≠ .rsp → s₂.gpr r = s'.gpr r) ∧ k.post (s1.callEntry.withRegions rd wr) s₂ := by
  refine WP.seq (WP.mono (WP.mx (c := .block glue) (by simpa [instrs] using hgl) hg)
    fun s1 ⟨⟨⟨hV, hm⟩, k1⟩, hx1⟩ => ?_)
  refine WP.callMx hv hsp (by omega_using [hd]) (hpre s1 hV hm k1) (by rw [k1.2.1, k1.2.2]; exact hc)
    (by rw [k1.2.2]; exact hw) fun s' hrd hwr hcs hf hx hpost => ⟨⟨hrd.trans k1.2.1, hwr.trans k1.2.2,
      fun r hr => by rw [hcs r hr, k1.gpr (argRegs_cs r hr)], ?_⟩, hx.trans hx1, s1, hV, hm, k1, hpost⟩
  have hsp1 : s1.gpr .rsp = s.gpr .rsp := k1.gpr (by decide)
  rw [hm, hsp1] at hf
  exact Frame.below_mono hf (by omega_using [hd]) (by omega_using [])

end VG.Proof.MlDsa.X86_64.KeyGen

end

end

/-!
# ML-DSA key generation on x86-64: calling the primitives

A call of a primitive (`primOk`, `primTr`), with the moves of its arguments
(`glue3_ok`, …): the callee's precondition on entry, from the layout (`ceD1`,
`ceD2`, `ceWf` for the stack, and the memory of the callee's entry,
`ce_polyAt`, …), and what its postcondition says once it returns.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.KeyGen

open VG.Proof.MlDsa.Arith.Representation
variable {mont : Bool}

open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.MlKem.X86_64 (Ptr sc oSS lea)
open VG.Impl.MlDsa.X86_64.KeyGen
open VG.Spec.MlDsa (Params)
open VG.Spec.Sha3 (bytesAt)

/-! ## The stack of a call -/

section
variable {p : Params} {s s1 : State} (L : Lay kgR (kgW p) s) (hsp : s1.gpr .rsp = s.gpr .rsp)
include L hsp

theorem ceD1 {q : Ptr} {l : Nat} (h : inB (kgB p) q l = true) :
    Region.Disjoint ⟨s1.gpr .rsp - 8, 8⟩ ⟨pa s q, l⟩ := by
  have := ret_disj s1 (R := ⟨pa s q, l⟩) (by rw [hsp]; exact L.stkD h)
  simpa [retR] using this

theorem ceD2 {n : Nat} (hn : n + 1 ≤ 16) {q : Ptr} {l : Nat} (h : inB (kgB p) q l = true) :
    Region.Disjoint ⟨s1.gpr .rsp - 8 - BitVec.ofNat 64 (n + 1), n + 1⟩ ⟨pa s q, l⟩ := by
  have := stk_disj s1 (R := ⟨pa s q, l⟩) (by rw [hsp]; exact L.stkD h)
  simp only [State.callEntry_rsp] at this
  exact this.sub_left (below_sub hn (by omega_using []))

omit L in
theorem ceWf (h24 : 24 ≤ (s.gpr .rsp).toNat) {n : Nat} (hn : n + 1 ≤ 16) : n + 1 ≤ (s1.gpr .rsp - 8).toNat := by
  rw [hsp, BitVec.toNat_sub]
  have : (8 : BitVec 64).toNat = 8 := rfl
  rw [this]
  have := (s.gpr .rsp).isLt
  omega_using [h24, hn]

omit L in
theorem ceWf24 (h32 : 32 ≤ (s.gpr .rsp).toNat) : 24 ≤ (s1.gpr .rsp - 8).toNat := by
  rw [hsp, BitVec.toNat_sub]
  have : (8 : BitVec 64).toNat = 8 := rfl
  rw [this]
  have := (s.gpr .rsp).isLt
  omega_using [h32]

theorem ceD24 {q : Ptr} {l : Nat} (h : inB (kgB p) q l = true) :
    Region.Disjoint (below (s1.gpr .rsp - 8) 24) ⟨pa s q, l⟩ := by
  have := stk_disj24 s1 (R := ⟨pa s q, l⟩) (by rw [hsp]; exact L.stkD h)
  simpa only [State.callEntry_rsp] using this

end

/-! ## The memory of a call's entry -/

section
variable {s1 : State}

/-- The memory a callee starts with. -/
abbrev ceM (s1 : State) : Mem := s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)

theorem ceM_bytes {q : Addr} (h : (below (s1.gpr .rsp) 32).Disjoint ⟨q, 1024⟩) :
    ∀ k < 1024, ceM s1 (q + BitVec.ofNat 64 k) = s1.mem (q + BitVec.ofNat 64 k) :=
  fun _ hk => callEntry_bytes s1 (R := ⟨q, 1024⟩) (k16 s1 h) (show 1024 ≤ 2 ^ 64 by decide) hk

theorem ceM_bytesN {q : Addr} {n : Nat} (hn : n ≤ 2 ^ 64) (h : (below (s1.gpr .rsp) 32).Disjoint ⟨q, n⟩) :
    ∀ k < n, ceM s1 (q + BitVec.ofNat 64 k) = s1.mem (q + BitVec.ofNat 64 k) :=
  fun _ hk => callEntry_bytes s1 (R := ⟨q, n⟩) (k16 s1 h) hn hk

theorem ce_polyAt {q : Addr} (h : (below (s1.gpr .rsp) 32).Disjoint ⟨q, 1024⟩) :
    Proof.MlDsa.polyAt (ceM s1) q = Proof.MlDsa.polyAt s1.mem q := Proof.MlDsa.KeyGen.polyAt_congr (ceM_bytes h)

theorem ce_natPolyAt {q : Addr} (h : (below (s1.gpr .rsp) 32).Disjoint ⟨q, 1024⟩) :
    Proof.MlDsa.natPolyAt (ceM s1) q = Proof.MlDsa.natPolyAt s1.mem q := Proof.MlDsa.KeyGen.natPolyAt_congr (ceM_bytes h)

theorem ce_coeffAt {q : Addr} (h : (below (s1.gpr .rsp) 32).Disjoint ⟨q, 1024⟩) {i : Nat} (hi : i < 256) :
    Proof.MlDsa.coeffAt (ceM s1) q i = Proof.MlDsa.coeffAt s1.mem q i :=
  Proof.MlDsa.KeyGen.coeffAt_congr (ceM_bytes h) hi

theorem ce_reduced {q : Addr} (h : (below (s1.gpr .rsp) 32).Disjoint ⟨q, 1024⟩) :
    Proof.MlDsa.Reduced (ceM s1) q ↔ Proof.MlDsa.Reduced s1.mem q :=
  ⟨Proof.MlDsa.KeyGen.reduced_congr fun k hk => (ceM_bytes h k hk).symm,
    Proof.MlDsa.KeyGen.reduced_congr (ceM_bytes h)⟩

theorem ce_formOk {q : Addr} (h : (below (s1.gpr .rsp) 32).Disjoint ⟨q, 1024⟩) {F : Proof.MlDsa.Arith.Representation.Form}
    (hF : F.Ok s1.mem q) : F.Ok (ceM s1) q := F.ok_congr (fun _ hi => ce_coeffAt h hi) hF

theorem ce_formVal {q : Addr} (h : (below (s1.gpr .rsp) 32).Disjoint ⟨q, 1024⟩) (F : Proof.MlDsa.Arith.Representation.Form) :
    F.val (ceM s1) q = F.val s1.mem q := F.val_congr fun _ hi => ce_coeffAt h hi

theorem ce_bytesAt' {q : Addr} {n : Nat} (hn : n < 2 ^ 64) (h : (below (s1.gpr .rsp) 32).Disjoint ⟨q, n⟩) :
    bytesAt (ceM s1) q n = bytesAt s1.mem q n := callEntry_bytesAt s1 hn (k16 s1 h)

end

/-! ## A call -/

/-- A call of a primitive, from the moves of its arguments (`V`), its
precondition on entry and the regions it may read and write. -/
theorem primOk {c : Prog isa} {kk : Nat → Contract isa} (hc : Callee c kk) {glue : List Instr} {n : String}
    (hgl : ∀ i ∈ glue, loadsMxcsr i = false) {s : State} {V : State → Prop}
    (hg : WP isa (.block glue) s fun s1 => (V s1 ∧ s1.mem = s.mem) ∧ Keep MlKem.X86_64.argRegs s s1)
    {rd wr : List Region} (hpre : ∀ stk ≤ 16, ∀ s1, V s1 → s1.mem = s.mem → Keep MlKem.X86_64.argRegs s s1 →
      (kk stk).pre (s1.callEntry.withRegions rd wr))
    (hcov : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) :
    WP isa (.seq (.block glue) (.call n c)) s fun s' => Post s s' wr ∧ MX s' = MX s ∧
      ∃ stk, stk ≤ 16 ∧ ∃ s1, V s1 ∧ s1.mem = s.mem ∧ Keep MlKem.X86_64.argRegs s s1 ∧
        ∃ s₂ : State, s₂.mem = s'.mem ∧ (∀ r, r ≠ .rsp → s₂.gpr r = s'.gpr r) ∧
          (kk stk).post (s1.callEntry.withRegions rd wr) s₂ := by
  obtain ⟨stk, hs, hver⟩ := hc.verified
  exact WP.mono (glueCallMx_ok hver.1 hc.nosp (Nat.le_succ_of_le hc.depth) hgl hg (hpre stk hs) hcov hw)
    fun s' ⟨h1, h2, h3⟩ => ⟨h1, h2, stk, hs, h3⟩

/-- A block of moves leaks nothing. -/
theorem moves_tr {glue : List Instr} (h : ∀ i ∈ glue, ∀ s, isa.addrs i s = []) {P : State → State → Prop} :
    RelCT isa P (.block glue) fun _ _ => True := block_nomem_tr h

/-- Two calls of a primitive leak the same, if their preconditions and public data do. -/
theorem primTr {c : Prog isa} {kk : Nat → Contract isa} (hc : Callee c kk) {glue : List Instr} {n : String}
    (hnm : ∀ i ∈ glue, ∀ s, isa.addrs i s = []) {P : State → State → Prop} {V : State → State → Prop}
    (hg : ∀ x y, P x y → WP isa (.block glue) x (V x) ∧ WP isa (.block glue) y (V y))
    (hP : ∀ stk ≤ 16, ∀ x y x1 y1, P x y → V x x1 → V y y1 → ∃ rd₁ wr₁ rd₂ wr₂ : List Region,
      (kk stk).pre (x1.callEntry.withRegions rd₁ wr₁) ∧ (kk stk).pre (y1.callEntry.withRegions rd₂ wr₂) ∧
      (kk stk).mxFree.pub (x1.callEntry.withRegions rd₁ wr₁) (y1.callEntry.withRegions rd₂ wr₂) ∧
      Covers (rd₁ ++ wr₁) (x1.rd ++ x1.wr) ∧ Covers wr₁ x1.wr ∧
      Covers (rd₂ ++ wr₂) (y1.rd ++ y1.wr) ∧ Covers wr₂ y1.wr ∧ x1.gpr .rsp = y1.gpr .rsp)
    (hpm : ∀ stk s m, (kk stk).pre s → (kk stk).pre (s.withMx m) := by intro _ _ _ h; exact h) :
    RelCT isa P (.seq (.block glue) (.call n c)) fun _ _ => True := by
  obtain ⟨stk, hs, hver⟩ := hc.verified
  exact glueCall_tr (k := (kk stk).mxFree) hver.1 (Contract.ct_mxFree hc.mx hver.2.1 (hpm stk)) (moves_tr hnm) hg
    (hP stk hs)

/-! ## The moves of the arguments -/

/-- `d ← v`, a 32-bit immediate. -/
theorem imm_eq {v : Nat} (h : v < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 v) = BitVec.ofNat 64 v :=
  sw_ofNat h

theorem lea_noLd (d : Reg) (q : Ptr) : ∀ i ∈ lea d q, loadsMxcsr i = false := by
  intro i hi; simp only [lea, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> rfl

theorem imm_noLd (d : Reg) (v : Nat) : ∀ i ∈ imm d v, loadsMxcsr i = false := by
  intro i hi; simp only [imm, List.mem_singleton] at hi; subst hi; rfl

theorem imm_nomem (d : Reg) (v : Nat) : ∀ i ∈ imm d v, ∀ s, isa.addrs i s = [] := by
  intro i hi s; simp only [imm, List.mem_singleton] at hi; subst hi; rfl

theorem noLd_append {a b : List Instr} (ha : ∀ i ∈ a, loadsMxcsr i = false) (hb : ∀ i ∈ b, loadsMxcsr i = false) :
    ∀ i ∈ a ++ b, loadsMxcsr i = false := fun i hi => by
  rcases List.mem_append.mp hi with h | h
  exacts [ha i h, hb i h]

/-- A pointer whose register no move of arguments writes. -/
structure PtrOk (q : Ptr) : Prop where
  off : q.2 < 2 ^ 31
  na : q.1 ∉ MlKem.X86_64.argRegs

theorem PtrOk.ne {q : Ptr} (h : PtrOk q) {r : Reg} (hr : r ∈ MlKem.X86_64.argRegs) : q.1 ≠ r :=
  fun e => h.na (e ▸ hr)

theorem glue2_ok {a b : Ptr} (ha : PtrOk a) (hb : PtrOk b) (s : State) :
    WP isa (.block (lea .rdi a ++ lea .rsi b)) s fun s1 =>
      ((s1.gpr .rdi = pa s a ∧ s1.gpr .rsi = pa s b) ∧ s1.mem = s.mem) ∧ Keep MlKem.X86_64.argRegs s s1 :=
  accGlue_ok a b ha.off hb.off (hb.ne (by decide)) s

theorem glue3_ok {a b c : Ptr} (ha : PtrOk a) (hb : PtrOk b) (hc : PtrOk c) (s : State) :
    WP isa (.block (lea .rdi a ++ lea .rsi b ++ lea .rdx c)) s fun s1 =>
      ((s1.gpr .rdi = pa s a ∧ s1.gpr .rsi = pa s b ∧ s1.gpr .rdx = pa s c) ∧ s1.mem = s.mem) ∧
        Keep MlKem.X86_64.argRegs s s1 := by
  refine WP.keep _ ?_ (by rfl)
  unfold lea
  xrun [sx_ofNat ha.off, sx_ofNat hb.off, sx_ofNat hc.off, hb.ne (r := .rdi) (by decide),
    hc.ne (r := .rdi) (by decide), hc.ne (r := .rsi) (by decide), List.cons_append, List.nil_append]

end VG.Proof.MlDsa.X86_64.KeyGen

namespace VG.Proof.MlDsa.X86_64.KeyGen

open VG.Proof.MlDsa.Arith.Representation
variable {mont : Bool}

open VG.Impl.MlDsa.X86_64.Sample.Rej8 (Count)
open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.MlKem.X86_64 (Ptr sc oSS lea)
open VG.Impl.MlDsa.X86_64.KeyGen
open VG.Spec.MlDsa (Params)
open VG.Spec.Sha3 (bytesAt)

theorem sc_ok (o : Nat) (h : o < 2 ^ 31) : PtrOk (sc o) := ⟨h, show Reg.rbx ∉ MlKem.X86_64.argRegs by decide⟩

/-- The region facts of a callee's precondition, from the layout. -/
syntax "cpre " term:max term:max term:max : tactic
macro_rules
  | `(tactic| cpre $L $hsp $h24) => `(tactic| (
      and_intros
      all_goals first
        | with_reducible exact True.intro
        | with_reducible exact ceWf $hsp $h24 (by omega)
        | with_reducible exact ceD1 $L $hsp (by with_reducible assumption)
        | with_reducible exact ceD2 $L $hsp (by omega) (by with_reducible assumption)
        | with_reducible exact Lay.disj $L (by with_reducible assumption)
        | with_reducible exact Lay.nwp $L (by with_reducible assumption)
        | skip))

theorem covers2 {s : State} {p : Params} (L : Lay kgR (kgW p) s) {a b : Ptr} {la lb : Nat}
    (ha : inB (kgW p) a la = true) (hb : inB (kgW p) b lb = true) :
    Covers [⟨pa s a, la⟩, ⟨pa s b, lb⟩] s.wr := Covers.cons (L.cW ha) (Covers.cons (L.cW hb) Covers.nil)

/-- A state of the function, where a call can be made. -/
structure Site (p : Params) (s : State) : Prop where
  lay : Lay kgR (kgW p) s
  h32 : 32 ≤ (s.gpr .rsp).toNat

theorem Site.h24 {p : Params} {s : State} (S : Site p s) : 24 ≤ (s.gpr .rsp).toNat := by have := S.h32; omega_using [this]

/-- The registers that hold the pointers of the layout. -/
abbrev kgRegs : List Reg := [.rbx, .r12, .r13]

/-- Two such states with the same pointers and stack pointer. -/
structure Two (p : Params) (x y : State) : Prop where
  sx : Site p x
  sy : Site p y
  regs : ∀ r ∈ kgRegs, x.gpr r = y.gpr r
  rsp : x.gpr .rsp = y.gpr .rsp

theorem Two.pa {p : Params} {x y : State} (h : Two p x y) {q : Ptr} (hq : q.1 ∈ kgRegs) : pa x q = pa y q := by
  simp only [VG.Proof.MlKem.X86_64.pa, h.regs _ hq]

/-- The registers the moves of arguments write keep the stack pointer. -/
theorem keep_rsp {s s1 : State} (k : Keep MlKem.X86_64.argRegs s s1) : s1.gpr .rsp = s.gpr .rsp := k.gpr (by decide)

theorem inB_mono {p : Params} {q : Ptr} {l : Nat} (h : inB (kgW p) q l = true) : inB (kgB p) q l = true := by
  obtain ⟨n, hn, hl⟩ := inB_spec h
  unfold inB
  rcases q with ⟨r, o⟩
  simp only [kgW, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hn
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact decide_eq_true hl

/-! ## `NTT` and `NTT⁻¹` -/

section
variable {p : Params} {f : Ptr} (hf : PtrOk f) (h1 : sepB (kgB p) f 1024 (sc oSS) 1024 = true)
  (w1 : inB (kgW p) f 1024 = true) (w2 : inB (kgW p) (sc oSS) 1024 = true)

include h1 in
theorem ip_pre {F G : Proof.MlDsa.Arith.Representation.Form} {t : Spec.MlDsa.Poly → Spec.MlDsa.Poly} {stk : Nat} (hstk : stk ≤ 16) {s s1 : State} (S : Site p s)
    (red : F.Ok s.mem (pa s f)) (hv : s1.gpr .rdi = pa s f ∧ s1.gpr .rsi = pa s (sc oSS))
    (hm : s1.mem = s.mem) (k : Keep MlKem.X86_64.argRegs s s1) :
    (Proof.MlDsa.Arith.Representation.transformContract F G X86_64.abi t stk).pre
      (s1.callEntry.withRegions [] [⟨pa s f, 1024⟩, ⟨pa s (sc oSS), 1024⟩]) := by
  obtain ⟨i1, i2, _⟩ := sepB_spec h1
  have L := S.lay
  have hsp := keep_rsp k
  sig_pre [Proof.MlDsa.Arith.Representation.transformContract, Proof.MlDsa.inPlaceSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [Sig.conj_cons, and_assoc]
  simp only [hv.1, hv.2]
  cpre L hsp S.h24
  · rcases stk with _ | n
    · trivial
    · exact ceWf hsp S.h24 hstk
  · rcases stk with _ | n
    · trivial
    · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        Sig.conj_cons, Sig.conj]
      cpre L hsp S.h24
  exact ce_formOk (by rw [hsp]; exact L.stkD i1) (by rw [hm]; exact red)

include hf h1 w1 w2 in
theorem ipAt_ok {F G : Proof.MlDsa.Arith.Representation.Form} {t : Spec.MlDsa.Poly → Spec.MlDsa.Poly} {c : Prog isa} {n : String}
    (hc : Callee c fun stk => Proof.MlDsa.Arith.Representation.transformContract F G X86_64.abi t stk) {s : State} (S : Site p s)
    (red : F.Ok s.mem (pa s f)) :
    WP isa (.seq (.block (lea .rdi f ++ lea .rsi (sc oSS))) (.call n c)) s fun s' =>
      Post s s' [⟨pa s f, 1024⟩, ⟨pa s (sc oSS), 1024⟩] ∧ MX s' = MX s ∧
      G.Is s'.mem (pa s f) (t (F.val s.mem (pa s f))) := by
  obtain ⟨i1, i2, _⟩ := sepB_spec h1
  have L := S.lay
  refine WP.mono (primOk hc (noLd_append (lea_noLd _ _) (lea_noLd _ _)) (glue2_ok hf (sc_ok oSS (by decide)) s)
    (fun stk hs s1 hv hm k => ip_pre (F := F) (G := G) h1 hs S red hv hm k) (covers_nil_wr (covers2 L w1 w2)) (covers2 L w1 w2))
    fun s' ⟨hP, hx, stk, _, s1, hv, hm, k, s₂, hm₂, _, hpost⟩ => ⟨hP, hx, ?_⟩
  have hsp := keep_rsp k
  sig_post [Proof.MlDsa.Arith.Representation.transformContract, Proof.MlDsa.inPlaceSig, X86_64.abi, VG.X86_64.argRegs] at hpost
  simp only [hv.1, hm₂] at hpost
  rwa [ce_formVal (by rw [hsp]; exact L.stkD i1), hm] at hpost

include hf h1 w1 w2 in
theorem ipAt_tr {F G : Proof.MlDsa.Arith.Representation.Form} {t : Spec.MlDsa.Poly → Spec.MlDsa.Poly} {c : Prog isa} {n : String}
    (hc : Callee c fun stk => Proof.MlDsa.Arith.Representation.transformContract F G X86_64.abi t stk) (hb : f.1 ∈ kgRegs) :
    RelCT isa (fun x y => Two p x y ∧ F.Ok x.mem (pa x f) ∧ F.Ok y.mem (pa y f))
      (.seq (.block (lea .rdi f ++ lea .rsi (sc oSS))) (.call n c)) fun _ _ => True := by
  have g := fun s => glue2_ok hf (sc_ok oSS (by decide)) s
  refine primTr hc (nomem_append (lea_nomem _ _) (lea_nomem _ _)) (fun x y _ => ⟨g x, g y⟩)
    fun stk hs x y x1 y1 ⟨T, rx, ry⟩ ⟨⟨hv1, hm1⟩, k1⟩ ⟨⟨hv2, hm2⟩, k2⟩ =>
      ⟨[], _, [], _, ip_pre (F := F) (G := G) h1 hs T.sx rx hv1 hm1 k1, ip_pre (F := F) (G := G) h1 hs T.sy ry hv2 hm2 k2, ?_,
        by rw [k1.2.1, k1.2.2]; exact covers_nil_wr (covers2 T.sx.lay w1 w2),
        by rw [k1.2.2]; exact covers2 T.sx.lay w1 w2,
        by rw [k2.2.1, k2.2.2]; exact covers_nil_wr (covers2 T.sy.lay w1 w2),
        by rw [k2.2.2]; exact covers2 T.sy.lay w1 w2, by rw [keep_rsp k1, keep_rsp k2, T.rsp]⟩
  sig_pub [Contract.mxFree, Proof.MlDsa.Arith.Representation.transformContract, Proof.MlDsa.inPlaceSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hv1.1, hv1.2, hv2.1, hv2.2, keep_rsp k1, keep_rsp k2, T.rsp, T.pa hb, T.pa (q := sc oSS) (by decide),
    and_self]

end

/-! ## A row's sum of products -/

/-- Polynomial `j` of the family of polynomials from `q`. -/
abbrev famP (q : Ptr) (j : Nat) : Ptr := (q.1, q.2 + 1024 * j)

theorem pa_famP (s : State) (q : Ptr) (j : Nat) : pa s (famP q j) = pa s q + BitVec.ofNat 64 (1024 * j) := by
  simp only [pa]; rw [VG.Offset.add_add]

/-- What a call of `vg_mldsa_dot{c}` on `h` and the families from `f` and `g` needs of the layout. -/
def dotChk (p : Params) (h f g : Ptr) (c : Nat) : Bool :=
  inB (kgW p) h 1024 && inB (kgB p) f (c * 256 * 4) && inB (kgB p) g (c * 256 * 4) &&
    sepB (kgB p) h 1024 f (c * 256 * 4) && sepB (kgB p) h 1024 g (c * 256 * 4) &&
    (List.range c).all (fun j => inB (kgB p) (famP f j) 1024 && inB (kgB p) (famP g j) 1024)

theorem dotChk_spec {p : Params} {h f g : Ptr} {c : Nat} (hc : dotChk p h f g c = true) :
    inB (kgW p) h 1024 = true ∧ inB (kgB p) f (c * 256 * 4) = true ∧ inB (kgB p) g (c * 256 * 4) = true ∧
      sepB (kgB p) h 1024 f (c * 256 * 4) = true ∧ sepB (kgB p) h 1024 g (c * 256 * 4) = true ∧
      ∀ j < c, inB (kgB p) (famP f j) 1024 = true ∧ inB (kgB p) (famP g j) 1024 = true := by
  simp only [dotChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, fun j hj => ?_⟩
  have := List.all_eq_true.mp h6 j (List.mem_range.mpr hj)
  simpa only [Bool.and_eq_true] using this

section
variable {p : Params} {c : Nat} {h f g : Ptr} {mont : Bool} (hh : PtrOk h) (hf : PtrOk f) (hg : PtrOk g)
  (hc : dotChk p h f g c = true)

include hc in
theorem dot_pre {stk : Nat} (hstk : stk ≤ 16) {s s1 : State} (S : Site p s)
    (rf : ∀ j < c, (Proof.MlDsa.Arith.Representation.row mont j).Ok s.mem (pa s (famP f j)))
    (rg : ∀ j < c, (Proof.MlDsa.Arith.Representation.hat mont).Ok s.mem (pa s (famP g j)))
    (hv : s1.gpr .rdi = pa s h ∧ s1.gpr .rsi = pa s f ∧ s1.gpr .rdx = pa s g)
    (hm : s1.mem = s.mem) (k : Keep MlKem.X86_64.argRegs s s1) :
    (Proof.MlDsa.Arith.Representation.dotContract c mont X86_64.abi stk).pre
      (s1.callEntry.withRegions [⟨pa s f, c * 256 * 4⟩, ⟨pa s g, c * 256 * 4⟩] [⟨pa s h, 1024⟩]) := by
  obtain ⟨w1, i1, i2, d1, d2, hfam⟩ := dotChk_spec hc
  have i3 := inB_mono w1
  have L := S.lay
  have hsp := keep_rsp k
  sig_pre [Proof.MlDsa.Arith.Representation.dotContract, Proof.MlDsa.Arith.Representation.dotSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [Sig.conj_cons, and_assoc]
  simp only [hv.1, hv.2.1, hv.2.2]
  cpre L hsp S.h24
  all_goals first
    | exact fun j hj => by
        rw [← pa_famP]; exact ce_formOk (by rw [hsp]; exact L.stkD (hfam j hj).1) (by rw [hm]; exact rf j hj)
    | exact fun j hj => by
        rw [← pa_famP]; exact ce_formOk (by rw [hsp]; exact L.stkD (hfam j hj).2) (by rw [hm]; exact rg j hj)
    | (rcases stk with _ | n
       · trivial
       · exact ceWf hsp S.h24 hstk)
    | (rcases stk with _ | n
       · trivial
       · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
           Sig.conj_cons, Sig.conj]
         cpre L hsp S.h24)

include hh hf hg hc in
theorem dotAt_ok {sfx : String} {cd : Prog isa}
    (hcd : Callee cd fun stk => Proof.MlDsa.Arith.Representation.dotContract c mont X86_64.abi stk) {s : State}
    (S : Site p s) (rf : ∀ j < c, (Proof.MlDsa.Arith.Representation.row mont j).Ok s.mem (pa s (famP f j)))
    (rg : ∀ j < c, (Proof.MlDsa.Arith.Representation.hat mont).Ok s.mem (pa s (famP g j))) :
    WP isa (dotAt sfx cd c h f g) s fun s' => Post s s' [⟨pa s h, 1024⟩] ∧ MX s' = MX s ∧
      (Proof.MlDsa.Arith.Representation.sum mont).Is s'.mem (pa s h) (Proof.MlDsa.Arith.Representation.encode mont (Proof.MlDsa.dotNTT
        (fun j => (Proof.MlDsa.Arith.Representation.row mont j).val s.mem (pa s (famP f j)))
        (fun j => (Proof.MlDsa.Arith.Representation.hat mont).val s.mem (pa s (famP g j))) c)) := by
  obtain ⟨w1, i1, i2, _, _, hfam⟩ := dotChk_spec hc
  have L := S.lay
  refine WP.mono (primOk hcd (noLd_append (noLd_append (lea_noLd _ _) (lea_noLd _ _)) (lea_noLd _ _))
    (glue3_ok hh hf hg s) (fun stk hs s1 hv hm k => dot_pre hc hs S rf rg hv hm k)
    (Covers.append_left (Covers.cons (L.cR i1) (Covers.cons (L.cR i2) Covers.nil))
      (Covers.cons (L.cR (inB_mono w1)) Covers.nil))
    (Covers.cons (L.cW w1) Covers.nil))
    fun s' ⟨hP, hx, stk, _, s1, hv, hm, k, s₂, hm₂, _, hpost⟩ => ⟨hP, hx, ?_⟩
  have hsp := keep_rsp k
  sig_post [Proof.MlDsa.Arith.Representation.dotContract, Proof.MlDsa.Arith.Representation.dotSig, X86_64.abi, VG.X86_64.argRegs] at hpost
  simp only [hv.1, hv.2.1, hv.2.2, hm₂] at hpost
  rw [VG.Proof.MlDsa.Arith.dotNTT_congr
    (fun j hj => by rw [← pa_famP, ce_formVal (by rw [hsp]; exact L.stkD (hfam j hj).1), hm])
    (fun j hj => by rw [← pa_famP, ce_formVal (by rw [hsp]; exact L.stkD (hfam j hj).2), hm])] at hpost
  exact hpost

include hh hf hg hc in
theorem dotAt_tr {sfx : String} {cd : Prog isa}
    (hcd : Callee cd fun stk => Proof.MlDsa.Arith.Representation.dotContract c mont X86_64.abi stk)
    (hbh : h.1 ∈ kgRegs) (hbf : f.1 ∈ kgRegs) (hbg : g.1 ∈ kgRegs) :
    RelCT isa (fun x y => Two p x y ∧
      ((∀ j < c, (Proof.MlDsa.Arith.Representation.row mont j).Ok x.mem (pa x (famP f j))) ∧ ∀ j < c, (Proof.MlDsa.Arith.Representation.hat mont).Ok x.mem (pa x (famP g j))) ∧
      ((∀ j < c, (Proof.MlDsa.Arith.Representation.row mont j).Ok y.mem (pa y (famP f j))) ∧ ∀ j < c, (Proof.MlDsa.Arith.Representation.hat mont).Ok y.mem (pa y (famP g j))))
      (dotAt sfx cd c h f g) fun _ _ => True := by
  obtain ⟨w1, i1, i2, _, _, _⟩ := dotChk_spec hc
  have cov : ∀ {x : State}, Lay kgR (kgW p) x → Covers ([⟨pa x f, c * 256 * 4⟩, ⟨pa x g, c * 256 * 4⟩] ++
      [⟨pa x h, 1024⟩]) (x.rd ++ x.wr) := fun L =>
    Covers.append_left (Covers.cons (L.cR i1) (Covers.cons (L.cR i2) Covers.nil))
      (Covers.cons (L.cR (inB_mono w1)) Covers.nil)
  refine primTr hcd (nomem_append (nomem_append (lea_nomem _ _) (lea_nomem _ _)) (lea_nomem _ _))
    (fun x y _ => ⟨glue3_ok hh hf hg x, glue3_ok hh hf hg y⟩)
    fun stk hs x y x1 y1 ⟨T, rx, ry⟩ ⟨⟨hv1, hm1⟩, k1⟩ ⟨⟨hv2, hm2⟩, k2⟩ =>
      ⟨_, _, _, _, dot_pre hc hs T.sx rx.1 rx.2 hv1 hm1 k1, dot_pre hc hs T.sy ry.1 ry.2 hv2 hm2 k2, ?_,
        by rw [k1.2.1, k1.2.2]; exact cov T.sx.lay,
        by rw [k1.2.2]; exact Covers.cons (T.sx.lay.cW w1) Covers.nil,
        by rw [k2.2.1, k2.2.2]; exact cov T.sy.lay,
        by rw [k2.2.2]; exact Covers.cons (T.sy.lay.cW w1) Covers.nil,
        by rw [keep_rsp k1, keep_rsp k2, T.rsp]⟩
  sig_pub [Contract.mxFree, Proof.MlDsa.Arith.Representation.dotContract, Proof.MlDsa.Arith.Representation.dotSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hv1.1, hv1.2.1, hv1.2.2, hv2.1, hv2.2.1, hv2.2.2, keep_rsp k1, keep_rsp k2,
    T.rsp, T.pa hbh, T.pa hbf, T.pa hbg, and_self]

end

/-! ## A row's `t₁` and `t₀` -/

theorem covers_rw {s : State} {p : Params} (L : Lay kgR (kgW p) s) {a b : Ptr} {la lb : Nat}
    (ha : inB (kgB p) a la = true) (hb : inB (kgW p) b lb = true) :
    Covers ([⟨pa s a, la⟩] ++ [⟨pa s b, lb⟩]) (s.rd ++ s.wr) :=
  Covers.append_left (Covers.cons (L.cR ha) Covers.nil) (Covers.cons (L.cR (inB_mono hb)) Covers.nil)

theorem covers_rww {s : State} {p : Params} (L : Lay kgR (kgW p) s) {a b c : Ptr} {la lb lc : Nat}
    (ha : inB (kgB p) a la = true) (hb : inB (kgW p) b lb = true) (hc : inB (kgW p) c lc = true) :
    Covers ([⟨pa s a, la⟩] ++ [⟨pa s b, lb⟩, ⟨pa s c, lc⟩]) (s.rd ++ s.wr) :=
  Covers.append_left (Covers.cons (L.cR ha) Covers.nil)
    (Covers.cons (L.cR (inB_mono hb)) (Covers.cons (L.cR (inB_mono hc)) Covers.nil))

theorem covers_rrww {s : State} {p : Params} (L : Lay kgR (kgW p) s) {a b c d : Ptr} {la lb lc ld : Nat}
    (ha : inB (kgB p) a la = true) (hb : inB (kgB p) b lb = true) (hc : inB (kgW p) c lc = true)
    (hd : inB (kgW p) d ld = true) :
    Covers ([⟨pa s a, la⟩, ⟨pa s b, lb⟩] ++ [⟨pa s c, lc⟩, ⟨pa s d, ld⟩]) (s.rd ++ s.wr) :=
  Covers.append_left (Covers.cons (L.cR ha) (Covers.cons (L.cR hb) Covers.nil))
    (Covers.cons (L.cR (inB_mono hc)) (Covers.cons (L.cR (inB_mono hd)) Covers.nil))

theorem glue4_ok {a b c d : Ptr} (ha : PtrOk a) (hb : PtrOk b) (hc : PtrOk c) (hd : PtrOk d) (s : State) :
    WP isa (.block (lea .rdi a ++ lea .rsi b ++ lea .rdx c ++ lea .rcx d)) s fun s1 =>
      ((s1.gpr .rdi = pa s a ∧ s1.gpr .rsi = pa s b ∧ s1.gpr .rdx = pa s c ∧ s1.gpr .rcx = pa s d) ∧ s1.mem = s.mem) ∧
        Keep MlKem.X86_64.argRegs s s1 := by
  refine WP.keep _ ?_ (by rfl)
  unfold lea
  xrun [sx_ofNat ha.off, sx_ofNat hb.off, sx_ofNat hc.off, sx_ofNat hd.off, hb.ne (r := .rdi) (by decide),
    hc.ne (r := .rdi) (by decide), hc.ne (r := .rsi) (by decide), hd.ne (r := .rdi) (by decide),
    hd.ne (r := .rsi) (by decide), hd.ne (r := .rdx) (by decide), List.cons_append, List.nil_append]

section
variable {p : Params} {t u pk sk : Ptr} (ht : PtrOk t) (hu : PtrOk u) (hpk : PtrOk pk) (hsk : PtrOk sk)
  (h1 : sepB (kgB p) t 1024 pk 320 = true) (h2 : sepB (kgB p) t 1024 sk 416 = true)
  (h3 : sepB (kgB p) u 1024 pk 320 = true) (h4 : sepB (kgB p) u 1024 sk 416 = true)
  (h5 : sepB (kgB p) pk 320 sk 416 = true)
  (w1 : inB (kgW p) pk 320 = true) (w2 : inB (kgW p) sk 416 = true)

include h1 h2 h3 h4 h5 in
theorem rp_pre {stk : Nat} (hstk : stk ≤ 16) {s s1 : State} (S : Site p s)
    (rt : Proof.MlDsa.Reduced s.mem (pa s t)) (ru : Proof.MlDsa.Reduced s.mem (pa s u))
    (hv : s1.gpr .rdi = pa s t ∧ s1.gpr .rsi = pa s u ∧ s1.gpr .rdx = pa s pk ∧ s1.gpr .rcx = pa s sk)
    (hm : s1.mem = s.mem) (k : Keep MlKem.X86_64.argRegs s s1) :
    (Proof.MlDsa.rowPackContract X86_64.abi stk).pre
      (s1.callEntry.withRegions [⟨pa s t, 1024⟩, ⟨pa s u, 1024⟩] [⟨pa s pk, 320⟩, ⟨pa s sk, 416⟩]) := by
  obtain ⟨i1, _, _⟩ := sepB_spec h1
  obtain ⟨i3, _, _⟩ := sepB_spec h3
  obtain ⟨_, _, _⟩ := sepB_spec h2
  obtain ⟨_, _, _⟩ := sepB_spec h4
  obtain ⟨_, _, _⟩ := sepB_spec h5
  have L := S.lay
  have hsp := keep_rsp k
  sig_pre [Proof.MlDsa.rowPackContract, Proof.MlDsa.rowPackSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [Sig.conj_cons, and_assoc]
  simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
  cpre L hsp S.h24
  · rcases stk with _ | n
    · trivial
    · exact ceWf hsp S.h24 hstk
  · rcases stk with _ | n
    · trivial
    · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        Sig.conj_cons, Sig.conj]
      cpre L hsp S.h24
  · exact (ce_reduced (by rw [hsp]; exact L.stkD i1)).mpr (hm ▸ rt)
  · exact (ce_reduced (by rw [hsp]; exact L.stkD i3)).mpr (hm ▸ ru)

include ht hu hpk hsk h1 h2 h3 h4 h5 w1 w2 in
theorem rpAt_ok {sfx : String} {c : Prog isa} (hc : Callee c fun stk => Proof.MlDsa.rowPackContract X86_64.abi stk)
    {s : State} (S : Site p s) (rt : Proof.MlDsa.Reduced s.mem (pa s t)) (ru : Proof.MlDsa.Reduced s.mem (pa s u)) :
    WP isa (rowPackAt sfx c t u pk sk) s fun s' => Post s s' [⟨pa s pk, 320⟩, ⟨pa s sk, 416⟩] ∧ MX s' = MX s ∧
      bytesAt s'.mem (pa s pk) 320 = Spec.MlDsa.simpleBitPack ((Spec.MlDsa.add (Proof.MlDsa.polyAt s.mem (pa s t))
        (Proof.MlDsa.polyAt s.mem (pa s u))).map fun c => (Spec.MlDsa.power2Round c).1.toNat) 1023 ∧
      bytesAt s'.mem (pa s sk) 416 = Spec.MlDsa.bitPack ((Spec.MlDsa.add (Proof.MlDsa.polyAt s.mem (pa s t))
        (Proof.MlDsa.polyAt s.mem (pa s u))).map fun c => (Spec.MlDsa.power2Round c).2) 4095 4096 := by
  obtain ⟨i1, _, _⟩ := sepB_spec h1
  obtain ⟨i3, _, _⟩ := sepB_spec h3
  have L := S.lay
  refine WP.mono (primOk hc (noLd_append (noLd_append (noLd_append (lea_noLd _ _) (lea_noLd _ _)) (lea_noLd _ _))
      (lea_noLd _ _))
    (glue4_ok ht hu hpk hsk s) (fun stk hs s1 hv hm k => rp_pre h1 h2 h3 h4 h5 hs S rt ru hv hm k)
    (covers_rrww L i1 i3 w1 w2) (covers2 L w1 w2))
    fun s' ⟨hP, hx, stk, _, s1, hv, hm, k, s₂, hm₂, _, hpost⟩ => ⟨hP, hx, ?_⟩
  have hsp := keep_rsp k
  sig_post [Proof.MlDsa.rowPackContract, Proof.MlDsa.rowPackSig, X86_64.abi, VG.X86_64.argRegs] at hpost
  simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hm₂] at hpost
  rwa [ce_polyAt (by rw [hsp]; exact L.stkD i1), ce_polyAt (by rw [hsp]; exact L.stkD i3), hm] at hpost

include ht hu hpk hsk h1 h2 h3 h4 h5 w1 w2 in
theorem rpAt_tr {sfx : String} {c : Prog isa} (hc : Callee c fun stk => Proof.MlDsa.rowPackContract X86_64.abi stk)
    (hbt : t.1 ∈ kgRegs) (hbu : u.1 ∈ kgRegs) (hbp : pk.1 ∈ kgRegs) (hbs : sk.1 ∈ kgRegs) :
    RelCT isa (fun x y => Two p x y ∧ (Proof.MlDsa.Reduced x.mem (pa x t) ∧ Proof.MlDsa.Reduced x.mem (pa x u)) ∧
      (Proof.MlDsa.Reduced y.mem (pa y t) ∧ Proof.MlDsa.Reduced y.mem (pa y u))) (rowPackAt sfx c t u pk sk)
      fun _ _ => True := by
  obtain ⟨i1, _, _⟩ := sepB_spec h1
  obtain ⟨i3, _, _⟩ := sepB_spec h3
  refine primTr hc (nomem_append (nomem_append (nomem_append (lea_nomem _ _) (lea_nomem _ _)) (lea_nomem _ _))
      (lea_nomem _ _))
    (fun x y _ => ⟨glue4_ok ht hu hpk hsk x, glue4_ok ht hu hpk hsk y⟩)
    fun stk hs x y x1 y1 ⟨T, rx, ry⟩ ⟨⟨hv1, hm1⟩, k1⟩ ⟨⟨hv2, hm2⟩, k2⟩ =>
      ⟨_, _, _, _, rp_pre h1 h2 h3 h4 h5 hs T.sx rx.1 rx.2 hv1 hm1 k1, rp_pre h1 h2 h3 h4 h5 hs T.sy ry.1 ry.2 hv2 hm2 k2, ?_,
        by rw [k1.2.1, k1.2.2]; exact covers_rrww T.sx.lay i1 i3 w1 w2, by rw [k1.2.2]; exact covers2 T.sx.lay w1 w2,
        by rw [k2.2.1, k2.2.2]; exact covers_rrww T.sy.lay i1 i3 w1 w2, by rw [k2.2.2]; exact covers2 T.sy.lay w1 w2,
        by rw [keep_rsp k1, keep_rsp k2, T.rsp]⟩
  sig_pub [Contract.mxFree, Proof.MlDsa.rowPackContract, Proof.MlDsa.rowPackSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2, hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2, keep_rsp k1, keep_rsp k2, T.rsp,
    T.pa hbt, T.pa hbu, T.pa hbp, T.pa hbs, and_self]

end

/-! ## `RejNTTPoly` eight times -/

section
variable {p : Params} {a w : Ptr} (ha : PtrOk a) (hw : PtrOk w)
  (h1 : sepB (kgB p) (sc oSA8) 272 a 8192 = true) (h2 : sepB (kgB p) (sc oSA8) 272 w 9216 = true)
  (h3 : sepB (kgB p) a 8192 w 9216 = true)
  (w1 : inB (kgW p) a 8192 = true) (w2 : inB (kgW p) w 9216 = true)

include h1 h2 h3 in
theorem rej8_pre {s s1 : State} (S : Site p s)
    (hv : s1.gpr .rdi = pa s (sc oSA8) ∧ s1.gpr .rsi = pa s a ∧ s1.gpr .rdx = pa s w)
    (k : Keep MlKem.X86_64.argRegs s s1) :
    (Proof.MlDsa.rejNTT8Contract X86_64.abi 24).pre
      (s1.callEntry.withRegions [⟨pa s (sc oSA8), 272⟩] [⟨pa s a, 8192⟩, ⟨pa s w, 9216⟩]) := by
  obtain ⟨i1, i2, _⟩ := sepB_spec h1
  obtain ⟨_, i3, _⟩ := sepB_spec h3
  have L := S.lay
  have hsp := keep_rsp k
  sig_pre [Proof.MlDsa.rejNTT8Contract, Proof.MlDsa.rejNTT8Sig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hv.1, hv.2.1, hv.2.2]
  exact ⟨ceWf24 hsp S.h32, trivial, trivial, L.disj h1, L.disj h2, L.disj h3, ceD1 L hsp i1, ceD1 L hsp i2,
    ceD1 L hsp i3, ceD24 L hsp i1, ceD24 L hsp i2, ceD24 L hsp i3, L.nwp i1, L.nwp i2, L.nwp i3⟩

include ha hw h1 h2 h3 w1 w2 in
theorem rej8At_ok {c : Prog isa} {sfx : String} (hc : Callee8 c) {s : State} (S : Site p s) :
    WP isa (rej8At c sfx a w) s fun s' => Post s s' [⟨pa s a, 8192⟩, ⟨pa s w, 9216⟩] ∧ MX s' = MX s ∧
      ((s'.gpr .rax).setWidth 32 = 1 → ∀ k < 8, Proof.MlDsa.Reduced s'.mem (Proof.MlDsa.poly4 (pa s a) k)) ∧
      (((s'.gpr .rax).setWidth 32 = 1 ∧ ∀ k < 8, ∃ b : Spec.MlDsa.Bounds,
          Spec.MlDsa.rejNTTPoly b.rejNTT (Proof.MlDsa.seed4 s.mem (pa s (sc oSA8)) k) =
            some (Proof.MlDsa.polyAt s'.mem (Proof.MlDsa.poly4 (pa s a) k))) ∨
        ((s'.gpr .rax).setWidth 32 = 0 ∧ ∃ k < 8,
          Spec.MlDsa.rejNTTPoly Spec.MlDsa.minBounds.rejNTT (Proof.MlDsa.seed4 s.mem (pa s (sc oSA8)) k) = none)) := by
  obtain ⟨i1, _, _⟩ := sepB_spec h1
  have L := S.lay
  refine WP.mono (glueCallMx_ok hc.verified.1 hc.nosp hc.depth
    (noLd_append (noLd_append (lea_noLd _ _) (lea_noLd _ _)) (lea_noLd _ _))
    (glue3_ok (sc_ok oSA8 (by decide)) ha hw s) (fun s1 hv _ k => rej8_pre h1 h2 h3 S hv k)
    (covers_rww L i1 w1 w2) (covers2 L w1 w2))
    fun s' ⟨hP, hx, s1, hv, hm, k, s₂, hm₂, hg₂, hpost⟩ => ⟨hP, hx, ?_⟩
  have hsp := keep_rsp k
  sig_post [Proof.MlDsa.rejNTT8Contract, Proof.MlDsa.rejNTT8Sig, X86_64.abi, VG.X86_64.argRegs] at hpost
  simp only [hv.1, hv.2.1, hm₂, hg₂ .rax (by decide)] at hpost
  have hseed : ∀ k < 8, Proof.MlDsa.seed4 (ceM s1) (pa s (sc oSA8)) k = Proof.MlDsa.seed4 s.mem (pa s (sc oSA8)) k :=
    fun k hk => by
      unfold Proof.MlDsa.seed4
      rw [← hm]
      refine Proof.MlKem.bytesAt_congr fun i hi => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact callEntry_bytes s1 (R := ⟨pa s (sc oSA8), 272⟩) (k16 s1 (by rw [hsp]; exact L.stkD i1))
        (show 272 ≤ 2 ^ 64 by decide) (show 34 * k + i < 272 by omega_using [hk, hi])
  obtain ⟨hr, ho⟩ := hpost
  refine ⟨hr, ?_⟩
  rcases ho with ⟨h1', hb⟩ | ⟨h0, k, hk, hn⟩
  · exact .inl ⟨h1', fun k hk => by rw [← hseed k hk]; exact hb k hk⟩
  · exact .inr ⟨h0, k, hk, by rw [← hseed k hk]; exact hn⟩

include ha hw h1 h2 h3 w1 w2 in
theorem rej8At_tr {c : Prog isa} {sfx : String} (hc : Callee8 c)
    (hr : RetPub (Proof.MlDsa.rejNTT8Contract X86_64.abi 24) c) (hba : a.1 ∈ kgRegs) (hbw : w.1 ∈ kgRegs) :
    RelCT isa (fun x y => Two p x y ∧ bytesAt x.mem (pa x (sc oSA8)) 272 = bytesAt y.mem (pa y (sc oSA8)) 272)
      (rej8At c sfx a w) fun x y => (x.gpr .rax).setWidth 32 = (y.gpr .rax).setWidth 32 := by
  obtain ⟨i1, _, _⟩ := sepB_spec h1
  have g := fun x => glue3_ok (sc_ok oSA8 (by decide)) ha hw x
  refine glueCallRet_tr (k := (Proof.MlDsa.rejNTT8Contract X86_64.abi 24).mxFree) hc.verified.1
    (hr.mxFree hc.mx fun _ _ h => h)
    (moves_tr (nomem_append (nomem_append (lea_nomem _ _) (lea_nomem _ _)) (lea_nomem _ _)))
    (fun x y _ => ⟨g x, g y⟩)
    fun x y x1 y1 ⟨T, e⟩ ⟨⟨hv1, hm1⟩, k1⟩ ⟨⟨hv2, hm2⟩, k2⟩ =>
      ⟨_, _, _, _, rej8_pre h1 h2 h3 T.sx hv1 k1, rej8_pre h1 h2 h3 T.sy hv2 k2, ?_,
        by rw [k1.2.1, k1.2.2]; exact covers_rww T.sx.lay i1 w1 w2, by rw [k1.2.2]; exact covers2 T.sx.lay w1 w2,
        by rw [k2.2.1, k2.2.2]; exact covers_rww T.sy.lay i1 w1 w2, by rw [k2.2.2]; exact covers2 T.sy.lay w1 w2,
        by rw [keep_rsp k1, keep_rsp k2, T.rsp]⟩
  sig_pub [Contract.mxFree, Proof.MlDsa.rejNTT8Contract, Proof.MlDsa.rejNTT8Sig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hv1.1, hv1.2.1, hv1.2.2, hv2.1, hv2.2.1, hv2.2.2, T.pa hba, T.pa hbw,
    T.pa (q := sc oSA8) (by decide), and_true]
  refine ⟨by rw [keep_rsp k1, keep_rsp k2, T.rsp], ?_⟩
  rw [T.pa (q := sc oSA8) (by decide)] at e
  rw [ce_bytesAt' (by decide) (by rw [keep_rsp k1, ← T.pa (q := sc oSA8) (by decide)]; exact T.sx.lay.stkD i1),
    ce_bytesAt' (by decide) (by rw [keep_rsp k2]; exact T.sy.lay.stkD i1), hm1, hm2, e]

end

/-! ## `RejNTTPoly` seven times, with blocks absorbed -/

/-- What a sponge's state holds depends on its bytes. -/
theorem repr_congr {m m' : Mem} {q : Addr} (h : bytesAt m' q 200 = bytesAt m q 200) {rate : Nat} {msg : List Byte}
    (hR : Spec.Sha3.Repr m q rate msg) : Spec.Sha3.Repr m' q rate msg := by
  unfold Spec.Sha3.Repr at hR ⊢
  rw [← hR]
  exact Proof.Sha3.stateAt_congr fun i hi => by
    have := congrArg (·[i]!) h
    rwa [Proof.MlKem.bytesAt_getElem! _ _ hi, Proof.MlKem.bytesAt_getElem! _ _ hi] at this

/-- The result depends only on the seeds, which are public. -/
theorem CalleeH.retPub {N : Count} {c : Prog isa} (h : CalleeH N c) {m : Nat} (hm : m ≠ 0) : RetPub (Rej8.gK m N) c :=
  fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂, hp⟩ e₁ e₂ => by
    have hr : ∀ {s t s'}, (Rej8.gK m N).pre s → Exec isa c s t s' →
        (s'.gpr .rax).setWidth 32 = BitVec.ofNat 32 (Rej8.okN s m N.num) := fun {s t s'} hs he => by
      obtain ⟨_, _, he', _, hpost⟩ := h.ok m hm s hs
      obtain ⟨rfl, rfl⟩ := Exec.det he he'
      exact hpost.1
    refine ⟨h.ct m hm s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂, ?_⟩
    have e : Rej8.okN s₁ m N.num = Rej8.okN s₂ m N.num := by
      unfold Rej8.okN
      refine congrArg (fun b : Bool => if b = true then 1 else 0) ?_
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      have es : ∀ k ∈ List.range N.num, Rej8.L s₁ k = Rej8.L s₂ k := fun k hk =>
        congrArg (fun b => Proof.MlDsa.Sample.rnFold [] (Spec.MlDsa.G b 1008))
          (Rej8.seed4_of272 hp.1.2.2.2.2 (Nat.lt_of_lt_of_le (List.mem_range.mp hk) N.num_le))
      exact ⟨fun H k hk => by rw [← es k hk]; exact H k hk, fun H k hk => by rw [es k hk]; exact H k hk⟩
    show _ = _
    rw [hr h₁ e₁, hr h₂ e₂, e]

theorem glueh_ok {a b c d e : Ptr} (v : Nat) (hv : v < 2 ^ 32) (ha : PtrOk a) (hb : PtrOk b) (hc : PtrOk c) (hd : PtrOk d)
    (he : PtrOk e) (s : State) :
    WP isa (.block (lea .rdi a ++ lea .rsi b ++ lea .rdx c ++ lea .rcx d ++ lea .r8 e ++ imm .r9 v)) s fun s1 =>
      ((s1.gpr .rdi = pa s a ∧ s1.gpr .rsi = pa s b ∧ s1.gpr .rdx = pa s c ∧ s1.gpr .rcx = pa s d ∧ s1.gpr .r8 = pa s e ∧
        s1.gpr .r9 = BitVec.ofNat 64 v) ∧ s1.mem = s.mem) ∧ Keep MlKem.X86_64.argRegs s s1 := by
  refine WP.keep _ ?_ (by rfl)
  unfold lea imm
  xrun [sx_ofNat ha.off, sx_ofNat hb.off, sx_ofNat hc.off, sx_ofNat hd.off, sx_ofNat he.off, imm_eq hv,
    hb.ne (r := .rdi) (by decide),
    hc.ne (r := .rdi) (by decide), hc.ne (r := .rsi) (by decide), hd.ne (r := .rdi) (by decide),
    hd.ne (r := .rsi) (by decide), hd.ne (r := .rdx) (by decide), he.ne (r := .rdi) (by decide),
    he.ne (r := .rsi) (by decide), he.ne (r := .rdx) (by decide), he.ne (r := .rcx) (by decide),
    List.cons_append, List.nil_append]

section
variable {N : Count} {p : Params} {a w d : Ptr} {m : Nat} (hm0 : m ≠ 0) (hm5 : m ≤ 5) (ha : PtrOk a) (hw : PtrOk w) (hd : PtrOk d)
  (h1 : sepB (kgB p) (sc oSA8) 272 (a.1, a.2 + 1024) (1024 * (N.num - 1)) = true) (h2 : sepB (kgB p) (sc oSA8) 272 w 9216 = true)
  (h3 : sepB (kgB p) (a.1, a.2 + 1024) (1024 * (N.num - 1)) w 9216 = true)
  (z1 : sepB (kgB p) (sc oSA8) 272 (sc 0) 200 = true) (z2 : sepB (kgB p) (a.1, a.2 + 1024) (1024 * (N.num - 1)) (sc 0) 200 = true)
  (z3 : sepB (kgB p) w 9216 (sc 0) 200 = true) (z4 : sepB (kgB p) d (136 * m) (sc 0) 200 = true)
  (d1 : sepB (kgB p) d (136 * m) (a.1, a.2 + 1024) (1024 * (N.num - 1)) = true) (d2 : sepB (kgB p) d (136 * m) w 9216 = true)
  (w1 : inB (kgW p) (a.1, a.2 + 1024) (1024 * (N.num - 1)) = true) (w2 : inB (kgW p) w 9216 = true) (w3 : inB (kgW p) (sc 0) 200 = true)

/-- The regions a call may read. -/
abbrev rdh (s : State) (d : Ptr) (m : Nat) : List Region := [⟨pa s (sc oSA8), 272⟩, ⟨pa s d, 136 * m⟩]
/-- The regions a call may write. -/
abbrev wrh (N : Count) (s : State) (a w : Ptr) : List Region :=
  [⟨pa s (a.1, a.2 + 1024), 1024 * (N.num - 1)⟩, ⟨pa s w, 9216⟩, ⟨pa s (sc 0), 200⟩]

include hm0 hm5 h1 h2 h3 z1 z2 z3 z4 d1 d2 in
theorem rejh_pre {s s1 : State} (S : Site p s)
    (hv : s1.gpr .rdi = pa s (sc oSA8) ∧ s1.gpr .rsi = pa s a ∧ s1.gpr .rdx = pa s w ∧ s1.gpr .rcx = pa s (sc 0) ∧
      s1.gpr .r8 = pa s d ∧ s1.gpr .r9 = BitVec.ofNat 64 (5 - m))
    (k : Keep MlKem.X86_64.argRegs s s1) :
    (Rej8.gK m N).pre (s1.callEntry.withRegions (rdh s d m) (wrh N s a w)) := by
  obtain ⟨i1, i2, _⟩ := sepB_spec h1
  obtain ⟨_, i3, _⟩ := sepB_spec h3
  obtain ⟨i4, i5, _⟩ := sepB_spec z4
  have L := S.lay
  have hsp := keep_rsp k
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = s1.callEntry.withRegions (rdh s d m) (wrh N s a w) := ⟨_, rfl⟩
  have g : ∀ {r : Reg}, r ≠ .rsp → σ.gpr r = s1.gpr r := fun {r} hr => by rw [hσ, State.withRegions_gpr, ce_gpr' s1 hr]
  have gs : σ.gpr .rsp = s1.gpr .rsp - 8 := by rw [hσ, State.withRegions_gpr, State.callEntry_rsp]
  have esd : Rej8.sdR σ = ⟨pa s (sc oSA8), 272⟩ := by rw [Rej8.sdR, Rej8.sd, g (by decide), hv.1]
  have ea : Rej8.aR σ m N = ⟨pa s (a.1, a.2 + 1024), 1024 * (N.num - 1)⟩ := by
    rw [Rej8.aR, Rej8.aP, Rej8.lo_pos hm0, g (by decide), hv.2.1, off_add]
  have es : Rej8.scrR σ = ⟨pa s w, 9216⟩ := by rw [Rej8.scrR, Rej8.scr, g (by decide), hv.2.2.1]
  have ez : Rej8.stR σ = ⟨pa s (sc 0), 200⟩ := by rw [Rej8.stR, g (by decide), hv.2.2.2.1]
  have ed : Rej8.datR σ m = ⟨pa s d, 136 * m⟩ := by rw [Rej8.datR, g (by decide), hv.2.2.2.2.1]
  have ek : Rej8.stkR σ = below (s1.gpr .rsp - 8) 24 := by rw [Rej8.stkR, gs]
  have er : retR σ = ⟨s1.gpr .rsp - 8, 8⟩ := by rw [retR, gs]
  rw [← hσ]
  show Rej8.Pre σ m N
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm5, fun _ => ⟨?_, ?_, ?_⟩⟩
  · rw [Proof.Sha3.X86_64.Shake34.mem_ahR hm0, esd, g (r := .r8) (by decide), hv.2.2.2.2.1, hσ, State.withRegions_rd]
  · rw [Proof.Sha3.X86_64.Shake34.mem_ahW hm0, ea, es, show Proof.Sha3.X86_64.Shake34.stR σ = _ from ez, hσ, State.withRegions_wr]
  · rw [esd, ea]; exact L.disj h1
  · rw [esd, es]; exact L.disj h2
  · rw [ea, es]; exact L.disj h3
  · rw [er, ea]; exact ceD1 L hsp i2
  · rw [er, es]; exact ceD1 L hsp i3
  · rw [ek, esd]; exact ceD24 L hsp i1
  · rw [ek, ea]; exact ceD24 L hsp i2
  · rw [ek, es]; exact ceD24 L hsp i3
  · rw [Rej8.scr, g (by decide), hv.2.2.1]; exact L.nwp i3
  · rw [g (by decide), hv.2.2.2.2.2]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [ez]
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [esd]; exact L.disj z1
    · rw [ea]; exact L.disj z2
    · rw [es]; exact L.disj z3
    · rw [ed]; exact L.disj z4
    · rw [ek]; exact ceD24 L hsp i5
    · rw [er]; exact ceD1 L hsp i5
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [ed]
    rcases hr with rfl | rfl | rfl
    · rw [ea]; exact L.disj d1
    · rw [es]; exact L.disj d2
    · rw [ek]; exact (ceD24 L hsp i4).symm

theorem coversh {s : State} (L : Lay kgR (kgW p) s) (i1 : inB (kgB p) (sc oSA8) 272 = true)
    (i4 : inB (kgB p) d (136 * m) = true)
    (w1 : inB (kgW p) (a.1, a.2 + 1024) (1024 * (N.num - 1)) = true) (w2 : inB (kgW p) w 9216 = true) (w3 : inB (kgW p) (sc 0) 200 = true) :
    Covers (rdh s d m ++ wrh N s a w) (s.rd ++ s.wr) ∧ Covers (wrh N s a w) s.wr :=
  ⟨Covers.append_left (Covers.cons (L.cR i1) (Covers.cons (L.cR i4) Covers.nil))
      (Covers.cons (L.cR (inB_mono w1)) (Covers.cons (L.cR (inB_mono w2)) (Covers.cons (L.cR (inB_mono w3)) Covers.nil))),
    Covers.cons (L.cW w1) (Covers.cons (L.cW w2) (Covers.cons (L.cW w3) Covers.nil))⟩

include hm0 hm5 ha hw hd h1 h2 h3 z1 z2 z3 z4 d1 d2 w1 w2 w3 in
theorem rejhAt_ok {c : Prog isa} {sfx : String} (hc : CalleeH N c) {s : State} (S : Site p s) :
    WP isa (rejhAt N c sfx a w d m) s fun s' => Post s s' (wrh N s a w) ∧ MX s' = MX s ∧
      ((s'.gpr .rax).setWidth 32 = 1 → ∀ k < N.num, 1 ≤ k → Proof.MlDsa.Reduced s'.mem (Proof.MlDsa.poly4 (pa s a) k)) ∧
      (((s'.gpr .rax).setWidth 32 = 1 ∧ ∀ k < N.num, 1 ≤ k →
          Spec.MlDsa.rejNTTPoly 1008 (Proof.MlDsa.seed4 s.mem (pa s (sc oSA8)) k) =
            some (Proof.MlDsa.polyAt s'.mem (Proof.MlDsa.poly4 (pa s a) k))) ∨
        ((s'.gpr .rax).setWidth 32 = 0 ∧ ∃ k < N.num, 1 ≤ k ∧
          Spec.MlDsa.rejNTTPoly Spec.MlDsa.minBounds.rejNTT (Proof.MlDsa.seed4 s.mem (pa s (sc oSA8)) k) = none)) ∧
      ∀ msg, Spec.Sha3.Repr s.mem (pa s (sc 0)) 136 msg → msg.length % 136 = 0 →
        Spec.Sha3.Repr s'.mem (pa s (sc 0)) 136 (msg ++ bytesAt s.mem (pa s d) (136 * m)) := by
  obtain ⟨i1, _, _⟩ := sepB_spec h1
  obtain ⟨i4, i5, _⟩ := sepB_spec z4
  have L := S.lay
  refine WP.mono (glueCallMx_ok (hc.ok m hm0) hc.nosp hc.depth
    (noLd_append (noLd_append (noLd_append (noLd_append (noLd_append (lea_noLd _ _) (lea_noLd _ _)) (lea_noLd _ _)) (lea_noLd _ _))
      (lea_noLd _ _)) (imm_noLd _ _))
    (glueh_ok (5 - m) (by omega_using []) (sc_ok oSA8 (by decide)) ha hw (sc_ok 0 (by decide)) hd s)
    (fun s1 hv _ k => rejh_pre hm0 hm5 h1 h2 h3 z1 z2 z3 z4 d1 d2 S hv k)
    (coversh (N := N) L i1 i4 w1 w2 w3).1 (coversh (N := N) L i1 i4 w1 w2 w3).2)
    fun s' ⟨hP, hx, s1, hv, hm, k, s₂, hm₂, hg₂, hpost⟩ => ⟨hP, hx, ?_⟩
  have hsp := keep_rsp k
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = s1.callEntry.withRegions (rdh s d m) (wrh N s a w) := ⟨_, rfl⟩
  rw [← hσ] at hpost
  have g : ∀ {r : Reg}, r ≠ .rsp → σ.gpr r = s1.gpr r := fun {r} hr => by rw [hσ, State.withRegions_gpr, ce_gpr' s1 hr]
  have hb : ∀ {q : Ptr} {n : Nat}, n < 2 ^ 64 → inB (kgB p) q n = true → bytesAt σ.mem (pa s q) n = bytesAt s.mem (pa s q) n :=
    fun {q n} hn hi => by
      rw [hσ, State.withRegions_mem, ← hm]
      exact callEntry_bytesAt s1 hn (k16 s1 (by rw [hsp]; exact L.stkD hi))
  have eB : ∀ k < N.num, Rej8.B σ k = Proof.MlDsa.seed4 s.mem (pa s (sc oSA8)) k := fun k hk =>
    Rej8.seed4_of272 (by rw [Rej8.sd, g (by decide), hv.1]; exact hb (by decide) i1) (Nat.lt_of_lt_of_le hk N.num_le)
  obtain ⟨hr, hp, hz⟩ := hpost
  rw [hg₂ .rax (by decide)] at hr
  have hp : ∀ k < N.num, 1 ≤ k → (Rej8.L σ k).length = 256 → Proof.MlDsa.PolyIs s'.mem (Proof.MlDsa.poly4 (pa s a) k)
      (Proof.MlDsa.Sample.toPoly (Rej8.L σ k)) := fun k hk h1 hl => by
    have := hp k hk (by rw [Rej8.lo_pos hm0]; exact h1) hl
    rwa [hm₂, Rej8.aP, g (by decide), hv.2.1] at this
  rw [← and_assoc]
  refine ⟨?_, fun msg hR hl => ?_⟩
  · unfold Rej8.okN at hr
    rw [Rej8.lo_pos hm0] at hr
    by_cases hall : ((List.range N.num).all fun k => decide (k < 1) || (Rej8.L σ k).length == 256) = true
    · rw [ite_eq_left hall] at hr
      have hs : ∀ k < N.num, 1 ≤ k → (Rej8.L σ k).length = 256 := fun k hk h1 => by
        have := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
        rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
        exact this.resolve_left (Nat.not_lt.mpr h1)
      refine ⟨fun _ k hk h1 => (hp k hk h1 (hs k hk h1)).1, .inl ⟨hr, fun k hk h1 => ?_⟩⟩
      rw [← eB k hk, Proof.MlDsa.Sample.rejNTT_some (hs k hk h1), (hp k hk h1 (hs k hk h1)).2]
    · rw [ite_eq_right hall] at hr
      refine ⟨fun h => absurd (hr.symm.trans h) (by decide), .inr ⟨hr, ?_⟩⟩
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Classical.not_forall,
        not_or] at hall
      obtain ⟨k, hk, h1, hn⟩ := hall
      exact ⟨k, hk, Nat.not_lt.mp h1, by rw [← eB k hk]; exact Proof.MlDsa.Sample.rejNTT_none (B := 1008) (by decide) (by decide) hn⟩
  · have hz := hz hm0
    rw [show (m != 0) = true by simpa using hm0, ite_eq_left rfl, g (r := .rcx) (by decide), hv.2.2.2.1,
      g (r := .r8) (by decide), hv.2.2.2.2.1, hb (by omega_using [hm5]) i4, hm₂] at hz
    exact hz msg (repr_congr (hb (by decide) i5) hR) hl

include hm0 hm5 ha hw hd h1 h2 h3 z1 z2 z3 z4 d1 d2 w1 w2 w3 in
theorem rejhAt_tr {c : Prog isa} {sfx : String} (hc : CalleeH N c) (hba : a.1 ∈ kgRegs) (hbw : w.1 ∈ kgRegs)
    (hbd : d.1 ∈ kgRegs) :
    RelCT isa (fun x y => Two p x y ∧ bytesAt x.mem (pa x (sc oSA8)) 272 = bytesAt y.mem (pa y (sc oSA8)) 272)
      (rejhAt N c sfx a w d m) fun x y => (x.gpr .rax).setWidth 32 = (y.gpr .rax).setWidth 32 := by
  obtain ⟨i1, _, _⟩ := sepB_spec h1
  obtain ⟨i4, i5, _⟩ := sepB_spec z4
  have g := fun x => glueh_ok (5 - m) (by omega_using []) (sc_ok oSA8 (by decide)) ha hw (sc_ok 0 (by decide)) hd x
  refine glueCallRet_tr (k := Rej8.gK m N) (hc.ok m hm0) (hc.retPub hm0)
    (moves_tr (nomem_append (nomem_append (nomem_append (nomem_append (nomem_append (lea_nomem _ _) (lea_nomem _ _)) (lea_nomem _ _))
      (lea_nomem _ _)) (lea_nomem _ _)) (imm_nomem _ _)))
    (fun x y _ => ⟨g x, g y⟩)
    fun x y x1 y1 ⟨T, e⟩ ⟨⟨hv1, hm1⟩, k1⟩ ⟨⟨hv2, hm2⟩, k2⟩ =>
      ⟨_, _, _, _, rejh_pre hm0 hm5 h1 h2 h3 z1 z2 z3 z4 d1 d2 T.sx hv1 k1, rejh_pre hm0 hm5 h1 h2 h3 z1 z2 z3 z4 d1 d2 T.sy hv2 k2, ?_,
        by rw [k1.2.1, k1.2.2]; exact (coversh (N := N) T.sx.lay i1 i4 w1 w2 w3).1, by rw [k1.2.2]; exact (coversh (N := N) T.sx.lay i1 i4 w1 w2 w3).2,
        by rw [k2.2.1, k2.2.2]; exact (coversh (N := N) T.sy.lay i1 i4 w1 w2 w3).1, by rw [k2.2.2]; exact (coversh (N := N) T.sy.lay i1 i4 w1 w2 w3).2,
        by rw [keep_rsp k1, keep_rsp k2, T.rsp]⟩
  have hsp : x1.gpr .rsp = y1.gpr .rsp := by rw [keep_rsp k1, keep_rsp k2, T.rsp]
  show (_ ∧ _ ∧ _ ∧ _ ∧ _) ∧ _
  simp only [State.withRegions_gpr, State.withRegions_mem, State.callEntry_rsp, ce_gpr' _ (by decide : Reg.rdi ≠ .rsp),
    ce_gpr' _ (by decide : Reg.rsi ≠ .rsp), ce_gpr' _ (by decide : Reg.rdx ≠ .rsp), ce_gpr' _ (by decide : Reg.rcx ≠ .rsp),
    ce_gpr' _ (by decide : Reg.r8 ≠ .rsp), hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1, hv1.2.2.2.2.1, hv2.1, hv2.2.1, hv2.2.2.1,
    hv2.2.2.2.1, hv2.2.2.2.2.1, T.pa hba, T.pa hbw, T.pa hbd, T.pa (q := sc oSA8) (by decide), T.pa (q := sc 0) (by decide), hsp, true_and, and_true,
    implies_true]
  rw [T.pa (q := sc oSA8) (by decide)] at e
  rw [callEntry_bytesAt x1 (by decide) (k16 x1 (by rw [keep_rsp k1, ← T.pa (q := sc oSA8) (by decide)]; exact T.sx.lay.stkD i1)),
    callEntry_bytesAt y1 (by decide) (k16 y1 (by rw [keep_rsp k2]; exact T.sy.lay.stkD i1)), hm1, hm2, e]

end

/-! ## Moves with immediates -/

theorem w32_toNat {v : Nat} (h : v < 2 ^ 32) : (BitVec.setWidth 32 (BitVec.ofNat 64 v)).toNat = v := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega_using [h]

theorem w64_toNat {v : Nat} (h : v < 2 ^ 32) : (BitVec.ofNat 64 v).toNat = v := by
  simp only [BitVec.toNat_ofNat]; omega_using [h]

theorem glueRB_ok {a b c : Ptr} (v : Nat) (hv : v < 2 ^ 32) (ha : PtrOk a) (hb : PtrOk b) (hc : PtrOk c) (s : State) :
    WP isa (.block (lea .rdi a ++ imm .rsi v ++ lea .rdx b ++ lea .rcx c ++ ([.mov32 .r8 (.reg .r14)] : List Instr))) s
      fun s1 => ((s1.gpr .rdi = pa s a ∧ s1.gpr .rsi = BitVec.ofNat 64 v ∧ s1.gpr .rdx = pa s b ∧ s1.gpr .rcx = pa s c ∧
        s1.gpr .r8 = ((s.gpr .r14).setWidth 32).setWidth 64) ∧
        s1.mem = s.mem) ∧ Keep MlKem.X86_64.argRegs s s1 := by
  refine WP.keep _ ?_ (by rfl)
  unfold lea imm
  xrun [sx_ofNat ha.off, sx_ofNat hb.off, sx_ofNat hc.off, imm_eq hv, hb.ne (r := .rdi) (by decide),
    hb.ne (r := .rsi) (by decide), hc.ne (r := .rdi) (by decide), hc.ne (r := .rsi) (by decide),
    hc.ne (r := .rdx) (by decide), List.cons_append, List.nil_append]

theorem glueSB_ok {a b : Ptr} (v w : Nat) (hv : v < 2 ^ 32) (hw : w < 2 ^ 32) (ha : PtrOk a) (hb : PtrOk b) (s : State) :
    WP isa (.block (lea .rdi a ++ imm .rsi v ++ lea .rdx b ++ imm .rcx w)) s fun s1 =>
      ((s1.gpr .rdi = pa s a ∧ s1.gpr .rsi = BitVec.ofNat 64 v ∧ s1.gpr .rdx = pa s b ∧
        s1.gpr .rcx = BitVec.ofNat 64 w) ∧ s1.mem = s.mem) ∧ Keep MlKem.X86_64.argRegs s s1 := by
  refine WP.keep _ ?_ (by rfl)
  unfold lea imm
  xrun [sx_ofNat ha.off, sx_ofNat hb.off, imm_eq hv, imm_eq hw, hb.ne (r := .rdi) (by decide),
    hb.ne (r := .rsi) (by decide), List.cons_append, List.nil_append]

theorem glueBP_ok {a b : Ptr} (u v w : Nat) (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) (hw : w < 2 ^ 32) (ha : PtrOk a)
    (hb : PtrOk b) (s : State) :
    WP isa (.block (lea .rdi a ++ imm .rsi u ++ imm .rdx v ++ lea .rcx b ++ imm .r8 w)) s fun s1 =>
      ((s1.gpr .rdi = pa s a ∧ s1.gpr .rsi = BitVec.ofNat 64 u ∧ s1.gpr .rdx = BitVec.ofNat 64 v ∧
        s1.gpr .rcx = pa s b ∧ s1.gpr .r8 = BitVec.ofNat 64 w) ∧ s1.mem = s.mem) ∧ Keep MlKem.X86_64.argRegs s s1 := by
  refine WP.keep _ ?_ (by rfl)
  unfold lea imm
  xrun [sx_ofNat ha.off, sx_ofNat hb.off, imm_eq hu, imm_eq hv, imm_eq hw, hb.ne (r := .rdi) (by decide),
    hb.ne (r := .rsi) (by decide), hb.ne (r := .rdx) (by decide), List.cons_append, List.nil_append]

/-! ## `vg_mldsa_bounded_streams` -/

section
variable {p : Params} {sd w : Ptr} {r n : Nat} (hr : r < 256 ∧ (n = 1 ∨ n = 2) ∧ 4 * n ≤ r + 1) (hsd : PtrOk sd) (hw : PtrOk w)
  (h1 : sepB (kgB p) sd 64 w 10912 = true) (w1 : inB (kgW p) w 10912 = true)

theorem r_lt (hr : r < 256 ∧ (n = 1 ∨ n = 2) ∧ 4 * n ≤ r + 1) : r < 2 ^ 32 ∧ n < 2 ^ 32 := by omega_using [hr]

include hr h1 in
theorem str_pre {v : Bool} {stk : Nat} (hstk : stk ≤ 16) {s s1 : State} (S : Site p s)
    (hv : s1.gpr .rdi = pa s sd ∧ s1.gpr .rsi = BitVec.ofNat 64 r ∧ s1.gpr .rdx = pa s w ∧
      s1.gpr .rcx = BitVec.ofNat 64 n)
    (k : Keep MlKem.X86_64.argRegs s s1) :
    (Sample.streamsContract v X86_64.abi stk).pre
      (s1.callEntry.withRegions [⟨pa s sd, 64⟩] [⟨pa s w, 10912⟩]) := by
  obtain ⟨_, _, _⟩ := sepB_spec h1
  have L := S.lay
  have hsp := keep_rsp k
  sig_pre [Sample.streamsContract, Sample.streamsSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [Sig.conj_cons, and_assoc]
  simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, w32_toNat (r_lt hr).1, w32_toNat (r_lt hr).2]
  cpre L hsp S.h24
  · rcases stk with _ | n
    · trivial
    · exact ceWf hsp S.h24 hstk
  · rcases stk with _ | n
    · trivial
    · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        Sig.conj_cons, Sig.conj]
      cpre L hsp S.h24
  · exact hr.1
  · exact hr.2.1
  · exact hr.2.2

include hr hsd hw h1 w1 in
theorem strAt_ok {v : Bool} {c : Prog isa} {sfx : String}
    (hc : Callee c fun stk => Sample.streamsContract v X86_64.abi stk) {s : State} (S : Site p s) :
    WP isa (streamsAt c sfx sd r w n) s fun s' => Post s s' [⟨pa s w, 10912⟩] ∧ MX s' = MX s ∧
      (s'.gpr .rax).setWidth 32 = (if v then 1 else 0 : BitVec 32) ∧ (v = true → ∀ k < 4 * n,
        Sample.Started s'.mem (pa s w + BitVec.ofNat 64 (1152 * k))
          (Sample.seedR (bytesAt s.mem (pa s sd) 64) (r - k))) := by
  obtain ⟨i1, _, _⟩ := sepB_spec h1
  have L := S.lay
  refine WP.mono (primOk hc (noLd_append (noLd_append (noLd_append (lea_noLd _ _) (imm_noLd _ _)) (lea_noLd _ _)) (imm_noLd _ _))
    (glueSB_ok r n (r_lt hr).1 (r_lt hr).2 hsd hw s) (fun stk hs s1 hv _ k => str_pre hr h1 hs S hv k)
    (covers_rw L i1 w1)
    (Covers.cons (L.cW w1) Covers.nil))
    fun s' ⟨hP, hx, stk, _, s1, hv, hm, k, s₂, hm₂, hg₂, hpost⟩ => ⟨hP, hx, ?_⟩
  have hsp := keep_rsp k
  sig_post [Sample.streamsContract, Sample.streamsSig, X86_64.abi, VG.X86_64.argRegs] at hpost
  simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hm₂, hg₂ .rax (by decide), w32_toNat (r_lt hr).1, w32_toNat (r_lt hr).2] at hpost
  rwa [ce_bytesAt' (by decide) (by rw [hsp]; exact L.stkD i1), hm] at hpost

include hr hsd hw h1 w1 in
theorem strAt_tr {v : Bool} {c : Prog isa} {sfx : String}
    (hc : Callee c fun stk => Sample.streamsContract v X86_64.abi stk) (hbs : sd.1 ∈ kgRegs) (hbw : w.1 ∈ kgRegs) :
    RelCT isa (Two p) (streamsAt c sfx sd r w n) fun _ _ => True := by
  obtain ⟨i1, _, _⟩ := sepB_spec h1
  have g := fun x => glueSB_ok r n (r_lt hr).1 (r_lt hr).2 hsd hw x
  refine primTr hc (nomem_append (nomem_append (nomem_append (lea_nomem _ _) (imm_nomem _ _)) (lea_nomem _ _)) (imm_nomem _ _))
    (fun x y _ => ⟨g x, g y⟩)
    fun stk hs x y x1 y1 T ⟨⟨hv1, hm1⟩, k1⟩ ⟨⟨hv2, hm2⟩, k2⟩ =>
      ⟨_, _, _, _, str_pre hr h1 hs T.sx hv1 k1, str_pre hr h1 hs T.sy hv2 k2, ?_,
        by rw [k1.2.1, k1.2.2]; exact covers_rw T.sx.lay i1 w1, by rw [k1.2.2]; exact Covers.cons (T.sx.lay.cW w1) Covers.nil,
        by rw [k2.2.1, k2.2.2]; exact covers_rw T.sy.lay i1 w1, by rw [k2.2.2]; exact Covers.cons (T.sy.lay.cW w1) Covers.nil,
        by rw [keep_rsp k1, keep_rsp k2, T.rsp]⟩
  sig_pub [Contract.mxFree, Sample.streamsContract, Sample.streamsSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2, hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2, T.pa hbs, T.pa hbw, and_true]
  rw [keep_rsp k1, keep_rsp k2, T.rsp]

end

/-! ## `RejBoundedPoly` -/

section
variable {p : Params} {sd a w : Ptr} {eta : Nat} (heta : eta = 2 ∨ eta = 4) (hsd : PtrOk sd) (ha : PtrOk a) (hw : PtrOk w)
  (h1 : sepB (kgB p) sd 66 a 1024 = true) (h2 : sepB (kgB p) sd 66 w 2048 = true)
  (h3 : sepB (kgB p) a 1024 w 2048 = true)
  (w1 : inB (kgW p) a 1024 = true) (w2 : inB (kgW p) w 2048 = true)

/-- `r14d` is 1 if `v`, with the working space at `w` started with the seed at `sd`, and 0 otherwise. -/
structure Ready (v : Bool) (sd w : Ptr) (s : State) : Prop where
  r14 : (s.gpr .r14).setWidth 32 = (if v then 1 else 0 : BitVec 32)
  st : v = true → Sample.Started s.mem (pa s w) (bytesAt s.mem (pa s sd) 66)

theorem r8_noLd : ∀ i ∈ ([.mov32 .r8 (.reg .r14)] : List Instr), loadsMxcsr i = false := by
  intro i hi; simp only [List.mem_singleton] at hi; subst hi; rfl

theorem r8_nomem : ∀ i ∈ ([.mov32 .r8 (.reg .r14)] : List Instr), ∀ s, isa.addrs i s = [] := by
  intro i hi s; simp only [List.mem_singleton] at hi; subst hi; rfl

theorem w32_w64 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq]

theorem eta_lt (heta : eta = 2 ∨ eta = 4) : eta < 2 ^ 32 := by omega_using [heta]

include heta h1 h2 h3 in
theorem rejB_pre {v : Bool} {stk : Nat} (hstk : stk ≤ 16) {s s1 : State} (S : Site p s)
    (R : Ready v sd w s)
    (hv : s1.gpr .rdi = pa s sd ∧ s1.gpr .rsi = BitVec.ofNat 64 eta ∧ s1.gpr .rdx = pa s a ∧
      s1.gpr .rcx = pa s w ∧ s1.gpr .r8 = ((s.gpr .r14).setWidth 32).setWidth 64) (hm : s1.mem = s.mem)
    (k : Keep MlKem.X86_64.argRegs s s1) :
    (Sample.rejBoundedContract X86_64.abi stk).pre
      (s1.callEntry.withRegions [⟨pa s sd, 66⟩] [⟨pa s a, 1024⟩, ⟨pa s w, 2048⟩]) := by
  obtain ⟨_, _, _⟩ := sepB_spec h1
  obtain ⟨_, _, _⟩ := sepB_spec h3
  have L := S.lay
  have hsp := keep_rsp k
  sig_pre [Sample.rejBoundedContract, Sample.rejBoundedSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [Sig.conj_cons, and_assoc]
  simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2, w32_toNat (eta_lt heta), w32_w64]
  cpre L hsp S.h24
  · rcases stk with _ | n
    · trivial
    · exact ceWf hsp S.h24 hstk
  · rcases stk with _ | n
    · trivial
    · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        Sig.conj_cons, Sig.conj]
      cpre L hsp S.h24
  · exact heta
  · cases v
    · exact .inl (R.r14.trans rfl)
    · refine .inr ?_
      have hst := (R.st rfl).congr fun k hk => (ceM_bytesN (s1 := s1) (q := pa s w) (n := 2048) (by decide)
        (by rw [hsp]; exact L.stkD ‹inB (kgB p) w 2048 = true›) k (Nat.lt_trans hk (by decide))).trans (by rw [hm])
      rw [ce_bytesAt' (by decide) (by rw [hsp]; exact L.stkD ‹inB (kgB p) sd 66 = true›),
        show bytesAt s1.mem (pa s sd) 66 = bytesAt s.mem (pa s sd) 66 by rw [hm]]
      exact hst

include heta hsd ha hw h1 h2 h3 w1 w2 in
theorem rejBAt_ok {sfx : String} {c : Prog isa} (hc : Callee c fun stk => Sample.rejBoundedContract X86_64.abi stk)
    {v : Bool} {s : State} (S : Site p s) (R : Ready v sd w s) :
    WP isa (rejBoundedAt sfx c sd eta a w) s fun s' => Post s s' [⟨pa s a, 1024⟩, ⟨pa s w, 2048⟩] ∧ MX s' = MX s ∧
      ((s'.gpr .rax).setWidth 32 = 1 → Proof.MlDsa.Reduced s'.mem (pa s a)) ∧
      Spec.MlDsa.Outcome (fun b => (Spec.MlDsa.rejBoundedPoly eta b.rejBounded (bytesAt s.mem (pa s sd) 66)).map
        Spec.MlDsa.toRq) ((s'.gpr .rax).setWidth 32) (Proof.MlDsa.polyAt s'.mem (pa s a)) := by
  obtain ⟨i1, _, _⟩ := sepB_spec h1
  have L := S.lay
  refine WP.mono (primOk hc (noLd_append (noLd_append (noLd_append (noLd_append (lea_noLd _ _) (imm_noLd _ _)) (lea_noLd _ _))
      (lea_noLd _ _)) r8_noLd)
    (glueRB_ok eta (eta_lt heta) hsd ha hw s) (fun stk hs s1 hv hm k => rejB_pre heta h1 h2 h3 hs S R hv hm k)
    (covers_rww L i1 w1 w2) (covers2 L w1 w2))
    fun s' ⟨hP, hx, stk, _, s1, hv, hm, k, s₂, hm₂, hg₂, hpost⟩ => ⟨hP, hx, ?_⟩
  have hsp := keep_rsp k
  sig_post [Sample.rejBoundedContract, Sample.rejBoundedSig, X86_64.abi, VG.X86_64.argRegs] at hpost
  simp only [hv.1, hv.2.1, hv.2.2.1, hm₂, hg₂ .rax (by decide), w32_toNat (eta_lt heta)] at hpost
  rwa [ce_bytesAt' (by decide) (by rw [hsp]; exact L.stkD i1), hm] at hpost

include heta hsd ha hw h1 h2 h3 w1 w2 in
theorem rejBAt_tr {sfx : String} {c : Prog isa} (hmx : c.allInstrs (fun i => !touchesMxcsr i) = true)
    (hc : Verified X86_64.target c (Sample.rejBoundedContract X86_64.abi 16) ∧ RetPub (Sample.rejBoundedContract X86_64.abi 16) c)
    (hbs : sd.1 ∈ kgRegs) (hba : a.1 ∈ kgRegs) (hbw : w.1 ∈ kgRegs)
    {v : Bool} :
    RelCT isa (fun x y => Two p x y ∧ Ready v sd w x ∧ Ready v sd w y ∧ Spec.MlDsa.rejBoundedLeak eta (bytesAt x.mem (pa x sd) 66) =
      Spec.MlDsa.rejBoundedLeak eta (bytesAt y.mem (pa y sd) 66)) (rejBoundedAt sfx c sd eta a w)
      fun x y => (x.gpr .rax).setWidth 32 = (y.gpr .rax).setWidth 32 := by
  obtain ⟨i1, _, _⟩ := sepB_spec h1
  have g := fun x => glueRB_ok eta (eta_lt heta) hsd ha hw x
  refine glueCallRet_tr (k := (Sample.rejBoundedContract X86_64.abi 16).mxFree) hc.1.1 (hc.2.mxFree hmx fun _ _ h => h)
    (moves_tr (nomem_append (nomem_append (nomem_append (nomem_append (lea_nomem _ _) (imm_nomem _ _)) (lea_nomem _ _))
      (lea_nomem _ _)) r8_nomem))
    (fun x y _ => ⟨g x, g y⟩)
    fun x y x1 y1 ⟨T, Rx, Ry, e⟩ ⟨⟨hv1, hm1⟩, k1⟩ ⟨⟨hv2, hm2⟩, k2⟩ =>
      ⟨_, _, _, _, rejB_pre heta h1 h2 h3 (Nat.le_refl _) T.sx Rx hv1 hm1 k1, rejB_pre heta h1 h2 h3 (Nat.le_refl _) T.sy Ry hv2 hm2 k2, ?_,
        by rw [k1.2.1, k1.2.2]; exact covers_rww T.sx.lay i1 w1 w2, by rw [k1.2.2]; exact covers2 T.sx.lay w1 w2,
        by rw [k2.2.1, k2.2.2]; exact covers_rww T.sy.lay i1 w1 w2, by rw [k2.2.2]; exact covers2 T.sy.lay w1 w2,
        by rw [keep_rsp k1, keep_rsp k2, T.rsp]⟩
  sig_pub [Contract.mxFree, Sample.rejBoundedContract, Sample.rejBoundedSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1, hv1.2.2.2.2, hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1, hv2.2.2.2.2, T.pa hbs, T.pa hba,
    T.pa hbw, Rx.r14, Ry.r14, w32_toNat (eta_lt heta), and_true]
  refine ⟨by rw [keep_rsp k1, keep_rsp k2, T.rsp], ?_⟩
  rw [T.pa hbs] at e
  rw [ce_bytesAt' (by decide) (by rw [keep_rsp k1, ← T.pa hbs]; exact T.sx.lay.stkD i1),
    ce_bytesAt' (by decide) (by rw [keep_rsp k2]; exact T.sy.lay.stkD i1), hm1, hm2, e]

end

/-! ## `BitPack` -/

section
variable {p : Params} {f out : Ptr} {a b len : Nat} (hab : (a, b) ∈ Proof.MlDsa.bitPackParams)
  (hl : len = 32 * Spec.MlDsa.bitlen (a + b)) (hf : PtrOk f) (ho : PtrOk out)
  (h1 : sepB (kgB p) f 1024 out len = true) (w1 : inB (kgW p) out len = true)

/-- The coefficients a `BitPack` to `(a, b)` packs. -/
def PackIn (m : Mem) (q : Addr) (a b : Nat) : Prop :=
  Proof.MlDsa.Reduced m q ∧ ∀ i < 256, -(a : Int) ≤ Spec.MlDsa.modPm (Proof.MlDsa.coeffAt m q i).toNat Spec.MlDsa.q ∧
    Spec.MlDsa.modPm (Proof.MlDsa.coeffAt m q i).toNat Spec.MlDsa.q ≤ b

theorem bp_lt (hab : (a, b) ∈ Proof.MlDsa.bitPackParams) : a < 2 ^ 32 ∧ b < 2 ^ 32 := by
  simp only [Proof.MlDsa.bitPackParams, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem bpLen_lt (hab : (a, b) ∈ Proof.MlDsa.bitPackParams) (hl : len = 32 * Spec.MlDsa.bitlen (a + b)) :
    len < 2 ^ 32 := by
  simp only [Proof.MlDsa.bitPackParams, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> subst hl <;> decide

include hab hl h1 in
theorem bp_pre {stk : Nat} (hstk : stk ≤ 16) {s s1 : State} (S : Site p s) (hin : PackIn s.mem (pa s f) a b)
    (hv : s1.gpr .rdi = pa s f ∧ s1.gpr .rsi = BitVec.ofNat 64 a ∧ s1.gpr .rdx = BitVec.ofNat 64 b ∧
      s1.gpr .rcx = pa s out ∧ s1.gpr .r8 = BitVec.ofNat 64 len) (hm : s1.mem = s.mem)
    (k : Keep MlKem.X86_64.argRegs s s1) :
    (Proof.MlDsa.bitPackContract X86_64.abi stk).pre
      (s1.callEntry.withRegions [⟨pa s f, 1024⟩] [⟨pa s out, len⟩]) := by
  obtain ⟨i1, _, _⟩ := sepB_spec h1
  have L := S.lay
  have hsp := keep_rsp k
  have hk : (below (s1.gpr .rsp) 32).Disjoint ⟨pa s f, 1024⟩ := by rw [hsp]; exact L.stkD i1
  sig_pre [Proof.MlDsa.bitPackContract, Proof.MlDsa.bitPackSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [Sig.conj_cons, and_assoc]
  simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2, w32_toNat (bp_lt hab).1, w32_toNat (bp_lt hab).2,
    w64_toNat (bpLen_lt hab hl)]
  cpre L hsp S.h24
  · rcases stk with _ | n
    · trivial
    · exact ceWf hsp S.h24 hstk
  · rcases stk with _ | n
    · trivial
    · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        Sig.conj_cons, Sig.conj]
      cpre L hsp S.h24
  · exact hab
  · exact hl
  · exact (ce_reduced hk).mpr (hm ▸ hin.1)
  · intro i hi
    rw [ce_coeffAt hk hi, hm]
    exact hin.2 i hi

include hab hl hf ho h1 w1 in
theorem bpAt_ok {sfx : String} {c : Prog isa} (hc : Callee c fun stk => Proof.MlDsa.bitPackContract X86_64.abi stk)
    {s : State} (S : Site p s) (hin : PackIn s.mem (pa s f) a b) :
    WP isa (bitPackAt sfx c f a b out len) s fun s' => Post s s' [⟨pa s out, len⟩] ∧ MX s' = MX s ∧
      bytesAt s'.mem (pa s out) len = Spec.MlDsa.bitPack ((Proof.MlDsa.polyAt s.mem (pa s f)).map
        fun c => Spec.MlDsa.modPm c.val Spec.MlDsa.q) a b := by
  obtain ⟨i1, _, _⟩ := sepB_spec h1
  have L := S.lay
  refine WP.mono (primOk hc (noLd_append (noLd_append (noLd_append (noLd_append (lea_noLd _ _) (imm_noLd _ _))
      (imm_noLd _ _)) (lea_noLd _ _)) (imm_noLd _ _))
    (glueBP_ok a b len (bp_lt hab).1 (bp_lt hab).2 (bpLen_lt hab hl) hf ho s)
    (fun stk hs s1 hv hm k => bp_pre hab hl h1 hs S hin hv hm k)
    (covers_rw L i1 w1) (Covers.cons (L.cW w1) Covers.nil))
    fun s' ⟨hP, hx, stk, _, s1, hv, hm, k, s₂, hm₂, _, hpost⟩ => ⟨hP, hx, ?_⟩
  have hsp := keep_rsp k
  sig_post [Proof.MlDsa.bitPackContract, Proof.MlDsa.bitPackSig, X86_64.abi, VG.X86_64.argRegs] at hpost
  simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2, hm₂, w32_toNat (bp_lt hab).1, w32_toNat (bp_lt hab).2,
    w64_toNat (bpLen_lt hab hl)] at hpost
  rwa [ce_polyAt (by rw [hsp]; exact L.stkD i1), hm] at hpost

include hab hl hf ho h1 w1 in
theorem bpAt_tr {sfx : String} {c : Prog isa} (hc : Callee c fun stk => Proof.MlDsa.bitPackContract X86_64.abi stk)
    (hbf : f.1 ∈ kgRegs) (hbo : out.1 ∈ kgRegs) :
    RelCT isa (fun x y => Two p x y ∧ PackIn x.mem (pa x f) a b ∧ PackIn y.mem (pa y f) a b)
      (bitPackAt sfx c f a b out len) fun _ _ => True := by
  obtain ⟨i1, _, _⟩ := sepB_spec h1
  have g := fun x => glueBP_ok a b len (bp_lt hab).1 (bp_lt hab).2 (bpLen_lt hab hl) hf ho x
  refine primTr hc (nomem_append (nomem_append (nomem_append (nomem_append (lea_nomem _ _) (imm_nomem _ _))
      (imm_nomem _ _)) (lea_nomem _ _)) (imm_nomem _ _))
    (fun x y _ => ⟨g x, g y⟩)
    fun stk hs x y x1 y1 ⟨T, rx, ry⟩ ⟨⟨hv1, hm1⟩, k1⟩ ⟨⟨hv2, hm2⟩, k2⟩ =>
      ⟨_, _, _, _, bp_pre hab hl h1 hs T.sx rx hv1 hm1 k1, bp_pre hab hl h1 hs T.sy ry hv2 hm2 k2, ?_,
        by rw [k1.2.1, k1.2.2]; exact covers_rw T.sx.lay i1 w1,
        by rw [k1.2.2]; exact Covers.cons (T.sx.lay.cW w1) Covers.nil,
        by rw [k2.2.1, k2.2.2]; exact covers_rw T.sy.lay i1 w1,
        by rw [k2.2.2]; exact Covers.cons (T.sy.lay.cW w1) Covers.nil, by rw [keep_rsp k1, keep_rsp k2, T.rsp]⟩
  sig_pub [Contract.mxFree, Proof.MlDsa.bitPackContract, Proof.MlDsa.bitPackSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1, hv1.2.2.2.2, hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1, hv2.2.2.2.2,
    keep_rsp k1, keep_rsp k2, T.rsp, T.pa hbf, T.pa hbo, and_self]

end

end VG.Proof.MlDsa.X86_64.KeyGen
