module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Frag
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Sign
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Base
public import VerifiedGarbage.Proof.MlDsa.Sign.Leak
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.Framework.TaintSumGeneric
import VerifiedGarbage.Proof.MlKem.AArch64.Shared
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.AArch64.Sums


/-!
# ML-DSA signing on AArch64: the function's contract, layout, entry and exit

The contract the proof is written against (`signK`, which the shared contract
implies), the layout of the function's buffers (`sk` and `mu` read, in
`x25` and `x27`; `scratch` and `sig` written, in `x26` and `x23`; `rnd` is
copied to `scratch` by the prologue), what
holds of the state throughout (`Top`: the permissions and the stack pointer of
entry, the pointers in their registers, the callee-saved registers it never
writes, and the caller's registers saved in `scratch`), the saves (`pro_ok`),
the return (`epi_ok`), branches on `w24` (`ifOkElse_ok`, `ifOkElse_tr`) and
sequences of pieces indexed by a number (`seqR_ok`, `seqR_tr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr sc Arg glue callAt setB and24 seqR movV lea)
open VG.Proof.MlKem.AArch64 (Only Keep wp_nil wp_movz wp_addImm wp_ldrx in_rd_wr)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-! ## The contract -/

/-- The size of `scratch` in bytes. -/
abbrev scrLen (p : Params) : Nat := 8 * scratchWords p

/-- The size of the part of it before `Â`, all that signing uses with a matrix key. -/
abbrev wsLen (p : Params) : Nat := 1024 * (4 * p.k + 3 * p.ℓ + 18)

theorem wsLen_le (p : Params) : wsLen p ≤ scrLen p := by
  simp only [wsLen, scrLen, scratchWords]; omega_using []

/-- The size of the part of `scratch` that signing from `s` uses: `x6` is 0 without a matrix key. -/
def scL (p : Params) (s : State) : Nat := if s.gpr .x6 = 0 then scrLen p else wsLen p

theorem scL_zero {p : Params} {s : State} (h : s.gpr .x6 = 0) : scL p s = scrLen p := by rw [scL, ite_eq_left h]

theorem wsLen_scL (p : Params) (s : State) : wsLen p ≤ scL p s := by
  unfold scL; split
  · exact wsLen_le p
  · exact Nat.le_refl _

theorem scL_le (p : Params) (s : State) : scL p s ≤ scrLen p := by
  unfold scL; split
  · exact Nat.le_refl _
  · exact wsLen_le p

/-- `vg_mldsa*_sign(sk = x0, mu = x1, rnd = x2, sig = x3, scratch = x4, rows = x5, size = x6) -> w0`, with `S` bytes
of stack below `sp`, and the leakage `signLeak`; `x5` is where the rows of a matrix key are, and `x6` their size,
or 0 without them. -/
def signK (p : Params) (S : Nat) : Contract isa where
  pre s :=
    [⟨s.gpr .x0, p.skLen⟩, ⟨s.gpr .x1, 64⟩, ⟨s.gpr .x2, 32⟩] ⊆ s.rd ∧
    Covers [⟨s.gpr .x3, p.sigLen⟩, ⟨s.gpr .x4, scL p s⟩] s.wr ∧
    Region.Disjoint ⟨s.gpr .x0, p.skLen⟩ ⟨s.gpr .x3, p.sigLen⟩ ∧
    Region.Disjoint ⟨s.gpr .x0, p.skLen⟩ ⟨s.gpr .x4, scL p s⟩ ∧
    Region.Disjoint ⟨s.gpr .x1, 64⟩ ⟨s.gpr .x3, p.sigLen⟩ ∧ Region.Disjoint ⟨s.gpr .x1, 64⟩ ⟨s.gpr .x4, scL p s⟩ ∧
    Region.Disjoint ⟨s.gpr .x2, 32⟩ ⟨s.gpr .x3, p.sigLen⟩ ∧ Region.Disjoint ⟨s.gpr .x2, 32⟩ ⟨s.gpr .x4, scL p s⟩ ∧
    Region.Disjoint ⟨s.gpr .x3, p.sigLen⟩ ⟨s.gpr .x4, scL p s⟩ ∧
    (below s.sp S).Disjoint ⟨s.gpr .x0, p.skLen⟩ ∧ (below s.sp S).Disjoint ⟨s.gpr .x1, 64⟩ ∧
    (below s.sp S).Disjoint ⟨s.gpr .x2, 32⟩ ∧ (below s.sp S).Disjoint ⟨s.gpr .x3, p.sigLen⟩ ∧
    (below s.sp S).Disjoint ⟨s.gpr .x4, scL p s⟩ ∧
    (s.gpr .x0).toNat + p.skLen ≤ 2 ^ 64 ∧ (s.gpr .x1).toNat + 64 ≤ 2 ^ 64 ∧ (s.gpr .x2).toNat + 32 ≤ 2 ^ 64 ∧
    (s.gpr .x3).toNat + p.sigLen ≤ 2 ^ 64 ∧ (s.gpr .x4).toNat + scL p s ≤ 2 ^ 64 ∧
    S ≤ s.sp.toNat
  post s s' :=
    Outcome (fun b => signMu p b (bytesAt s.mem (s.gpr .x0) p.skLen) (bytesAt s.mem (s.gpr .x1) 64)
      (bytesAt s.mem (s.gpr .x2) 32)) ((s'.gpr .x0).setWidth 32) (bytesAt s'.mem (s.gpr .x3) p.sigLen)
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧
    s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.gpr .x4 = s₂.gpr .x4 ∧ s₁.sp = s₂.sp ∧
    (s₁.gpr .x5 = s₂.gpr .x5 ∧ s₁.gpr .x6 = s₂.gpr .x6) ∧
    signLeak p (bytesAt s₁.mem (s₁.gpr .x0) p.skLen) (bytesAt s₁.mem (s₁.gpr .x1) 64)
        (bytesAt s₁.mem (s₁.gpr .x2) 32) =
      signLeak p (bytesAt s₂.mem (s₂.gpr .x0) p.skLen) (bytesAt s₂.mem (s₂.gpr .x1) 64)
        (bytesAt s₂.mem (s₂.gpr .x2) 32)

/-! ## The layout -/

/-- `sk` and `mu`. -/
abbrev sgR (p : Params) : List (Reg × Nat) := [(.x25, p.skLen), (.x27, 64)]
/-- `scratch`, of `n` bytes, and `sig`. -/
abbrev sgN (p : Params) (n : Nat) : List (Reg × Nat) := [(.x26, n), (.x23, p.sigLen)]
/-- `scratch`, without the part for `Â`, and `sig`. -/
abbrev sgW (p : Params) : List (Reg × Nat) := sgN p (wsLen p)
/-- All of `scratch`, and `sig`. -/
abbrev sgF (p : Params) : List (Reg × Nat) := sgN p (scrLen p)
abbrev sgB (p : Params) : List (Reg × Nat) := sgR p ++ sgW p

/-- The pointers the function keeps, and the registers they arrive in. -/
abbrev sgM : List (Reg × Reg) := [(.x26, .x4), (.x25, .x0), (.x27, .x1), (.x23, .x3)]

theorem sgN_bases (p : Params) (n : Nat) : ∀ b ∈ sgR p ++ sgN p n, b.1 ∈ bases := by
  intro b hb; simp only [sgR, sgN, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> dsimp only <;> decide
theorem sgB_bases (p : Params) : ∀ b ∈ sgB p, b.1 ∈ bases := sgN_bases p _
theorem sgM_bases : ∀ m ∈ sgM, m.1 ∈ bases := by decide

/-- The callee-saved registers the function never writes. -/
abbrev untouched : List Reg := [.x19, .x20, .x21, .x22, .x28]

theorem untouched_kept : ∀ r ∈ untouched, r ∈ keptRegs := by decide

/-- The register saved at `scratch + 840 + 8k`. -/
abbrev savedReg (k : Nat) : Reg := savedRegs.getD k .x0

/-- What holds throughout the function entered in `σ`. -/
structure Top (σ s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  regs : ∀ m ∈ sgM, s.gpr m.1 = σ.gpr m.2
  cs : ∀ r ∈ untouched, s.gpr r = σ.gpr r
  saved : ∀ k < 6, s.mem.readW (pa s (sc (oSV + 8 * k))) 64 = σ.gpr (savedReg k)
  vcs : ∀ r ∈ preservedV, (s.v r).extractLsb' 0 64 = (σ.v r).extractLsb' 0 64

section
variable {p : Params} {S : Nat} {σ : State} (hp : (signK p S).pre σ)
include hp

theorem sgLayN (hsz : scrLen p < 2 ^ 32 ∧ p.skLen < 2 ^ 32 ∧ p.sigLen < 2 ^ 32) {s : State}
    (h : Top σ s) {n : Nat} (hn : n ≤ scL p σ) : Lay S (sgR p) (sgN p n) s := by
  have hle := scL_le p σ
  obtain ⟨hrd, hwr, d1, d2, d3, d4, d5, d6, d7, k1, k2, k3, k4, k5, n1, n2, n3, n4, n5, hsp⟩ := hp
  have e1 : s.gpr .x26 = σ.gpr .x4 := h.regs (.x26, .x4) (by decide)
  have e2 : s.gpr .x25 = σ.gpr .x0 := h.regs (.x25, .x0) (by decide)
  have e3 : s.gpr .x27 = σ.gpr .x1 := h.regs (.x27, .x1) (by decide)
  have e5 : s.gpr .x23 = σ.gpr .x3 := h.regs (.x23, .x3) (by decide)
  have mem : ∀ r ∈ σ.rd ++ σ.wr, InRegions (s.rd ++ s.wr) r.base r.len := fun r hr =>
    ⟨r, by rw [h.rd, h.wr]; exact hr, Region.contains_self _ _⟩
  have hsubN : Region.Sub ⟨σ.gpr .x4, n⟩ ⟨σ.gpr .x4, scL p σ⟩ := Region.sub_prefix hn
  have w3 : InRegions s.wr (σ.gpr .x3) p.sigLen := by
    rw [h.wr]; exact hwr _ _ ⟨_, by simp, Region.contains_self _ _⟩
  have w4 : InRegions s.wr (σ.gpr .x4) n := by
    rw [h.wr]
    have hc : InRegions σ.wr (σ.gpr .x4) (scL p σ) := hwr _ _ ⟨_, by simp, Region.contains_self _ _⟩
    obtain ⟨r, hr, h⟩ := hc
    exact ⟨r, hr, Nat.le_trans (Nat.add_le_add_left hn _) h⟩
  replace d2 := d2.sub_right hsubN
  replace d4 := d4.sub_right hsubN
  replace d6 := d6.sub_right hsubN
  replace d7 := d7.sub_right hsubN
  replace k5 := k5.sub_right hsubN
  replace n5 : (σ.gpr .x4).toNat + n ≤ 2 ^ 64 := Nat.le_trans (Nat.add_le_add_left hn _) n5
  refine ⟨⟨?_, fun b hb b' hb' hne hw => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩,
    fun b hb => bases_kept _ (sgN_bases p n b hb), by rw [h.sp]; exact hsp⟩
  · intro b hb
    simp only [sgR, sgN, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp only <;> omega_arith
  · simp only [sgR, sgN, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb hb'
    have w : ∀ r, isW (sgN p n) r = (r == .x26 || r == .x23) := fun r => by cases r <;> rfl
    rcases hb with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
      simp only [w, beq_iff_eq, reduceCtorEq, Bool.or_eq_true, or_self, or_false, false_or, ne_eq,
        not_true_eq_false] at hne hw ⊢ <;> simp only [e1, e2, e3, e5]
    all_goals first
      | exact d1 | exact d2 | exact d3 | exact d4 | exact d5 | exact d6 | exact d7
      | exact d1.symm | exact d2.symm | exact d3.symm | exact d4.symm | exact d5.symm | exact d6.symm | exact d7.symm
  · simp only [sgR, sgN, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp only [e1, e2, e3, e5, h.sp]
    exacts [k1, k2, k5, k4]
  · simp only [sgR, sgN, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp only [e1, e2, e3, e5]
    exacts [n1, n2, n5, n4]
  · simp only [sgR, sgN, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp only [e1, e2, e3, e5]
    exacts [mem ⟨σ.gpr .x0, p.skLen⟩ (List.mem_append_left _ (hrd (by simp))), mem ⟨σ.gpr .x1, 64⟩ (List.mem_append_left _ (hrd (by simp))),
      in_rd_wr w4, in_rd_wr w3]
  · simp only [sgN, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp only [e1, e5]
    exacts [w4, w3]

theorem sgLay (hsz : scrLen p < 2 ^ 32 ∧ p.skLen < 2 ^ 32 ∧ p.sigLen < 2 ^ 32) {s : State}
    (h : Top σ s) : Lay S (sgR p) (sgW p) s := sgLayN hp hsz h (wsLen_scL p σ)

theorem sgLayF (hsz : scrLen p < 2 ^ 32 ∧ p.skLen < 2 ^ 32 ∧ p.sigLen < 2 ^ 32) {s : State}
    (h : Top σ s) (h0 : σ.gpr .x6 = 0) : Lay S (sgR p) (sgF p) s :=
  sgLayN hp hsz h (Nat.le_of_eq (scL_zero h0).symm)

end

/-- The saved registers are apart from the regions `ws`. -/
def topChk (rbs wbs : List (Reg × Nat)) (ws : List (Ptr × Nat)) : Bool :=
  (List.range 6).all fun k => keepB rbs wbs ws (sc (oSV + 8 * k)) 8

theorem Top.step {S : Nat} {σ s s' : State} {rbs wbs : List (Reg × Nat)} (h : Top σ s)
    (L : Lay S rbs wbs s) {ws : List (Ptr × Nat)} (hP : PPostB S s s' ws)
    (hc : topChk rbs wbs ws = true) : Top σ s' := by
  simp only [topChk, List.all_eq_true, List.mem_range] at hc
  refine ⟨hP.rd.trans h.rd, hP.wr.trans h.wr, hP.sp.trans h.sp,
    fun m hm => (hP.bs _ (bases_kept _ (sgM_bases m hm))).trans (h.regs m hm),
    fun r hr => by rw [hP.cs r (untouched_kept r hr), h.cs r hr], fun k hk => ?_,
    fun r hr => (hP.vcs r hr).trans (h.vcs r hr)⟩
  rw [L.keepW hP (hc k hk)]; exact h.saved k hk

/-! ## Saving the registers -/

theorem pro_eq : pro = Impl.MlKem.AArch64.copy32 .x2 0 .x4 oRND ++
    ((List.range 6).map (fun k => .str .x (savedRegs.getD k .x0) .x4 (oSV + 8 * k)) ++
    ([.addImm .x .x26 .x4 0, .addImm .x .x25 .x0 0, .addImm .x .x27 .x1 0,
      .addImm .x .x23 .x3 0, .movz .x .x24 1 0] : List Instr)) := by
  rw [pro, List.append_assoc]

/-- The prologue: `rnd` copied to `RND`, the registers saved, the pointers in
their registers; it writes only the 344 bytes of `scratch` from `oSV`, which
hold the saves and `RND`. -/
theorem pro_ok {σ : State} (hin : ∀ k < 6, InRegions σ.wr (σ.gpr .x4 + BitVec.ofNat 64 (oSV + 8 * k)) 8)
    (hr : Covers [⟨σ.gpr .x2 + BitVec.ofNat 64 0, 32⟩] (σ.rd ++ σ.wr))
    (hw : Covers [⟨σ.gpr .x4 + BitVec.ofNat 64 oRND, 32⟩] σ.wr)
    (hd : Region.Disjoint ⟨σ.gpr .x2 + BitVec.ofNat 64 0, 32⟩ ⟨σ.gpr .x4 + BitVec.ofNat 64 oRND, 32⟩) :
    WP isa (.block pro) σ fun s => Top σ s ∧ s.gpr .x24 = 1 ∧
      Frame [⟨σ.gpr .x4 + BitVec.ofNat 64 oSV, 344⟩] σ.mem s.mem ∧
      bytesAt s.mem (σ.gpr .x4 + BitVec.ofNat 64 oRND) 32 = bytesAt σ.mem (σ.gpr .x2) 32 := by
  rw [pro_eq, WP.block_append_iff]
  refine WP.mono (Proof.MlKem.AArch64.KeyGen.copy_ok (S := σ.gpr .x2) (D := σ.gpr .x4) (by decide) (by decide)
    (by decide) (by decide) hd rfl rfl hr hw) fun s₀ ⟨k₀, f₀, b₀⟩ => ?_
  rw [WP.block_append_iff]
  have hin₀ : ∀ k < 6, InRegions s₀.wr (s₀.gpr .x4 + BitVec.ofNat 64 (oSV + 8 * k)) 8 := fun k hk => by
    rw [k₀.wr, k₀.gpr _ (by decide)]; exact hin k hk
  refine WP.mono (WP.preservedV (Proof.MlKem.AArch64.KeyGen.saves_ok
    (s₀.gpr .x4) .x4 oSV savedRegs (by decide) (by decide) 6
    (by decide) rfl hin₀) (by lit_decide)) fun s₁ ⟨⟨g₁, r₁, w₁, p₁, z₁, f₁⟩, hv₁⟩ => ?_
  refine wp_addImm (by decide) fun s₂ h₂ e₂ => wp_addImm (by decide) fun s₃ h₃ e₃ =>
    wp_addImm (by decide) fun s₄ h₄ e₄ => wp_addImm (by decide) fun s₅ h₅ e₅ =>
      wp_movz fun s₆ h₆ e₆ => wp_nil ?_
  have o : Only [.x26, .x25, .x27, .x23, .x24] s₁ s₆ :=
    ((((h₂.trans h₃).trans h₄).trans h₅).trans h₆).mono
  have g₀ : ∀ r, r ≠ .x9 → s₀.gpr r = σ.gpr r := fun r hr => k₀.gpr r (by simpa using hr)
  have x4₀ : s₀.gpr .x4 = σ.gpr .x4 := g₀ _ (by decide)
  have e26 : s₆.gpr .x26 = σ.gpr .x4 := by
    rw [h₆.get .x26, h₅.get .x26, h₄.get .x26, h₃.get .x26, e₂, BitVec.add_zero, g₁, x4₀]
  have hsub : ∀ {o n : Nat}, oSV ≤ o → o + n ≤ oSV + 344 →
      Region.Sub ⟨σ.gpr .x4 + BitVec.ofNat 64 o, n⟩ ⟨σ.gpr .x4 + BitVec.ofNat 64 oSV, 344⟩ :=
    fun h₁ h₂ => Offset.sub (σ.gpr .x4) h₁ h₂
  refine ⟨⟨by rw [o.rd, r₁, k₀.rd], by rw [o.wr, w₁, k₀.wr], by rw [o.sp, p₁, k₀.sp], fun m hm => ?_, fun r hr => ?_,
    fun k hk => ?_, fun r hr => (o.vcs r hr).trans ((hv₁ r hr).trans (k₀.vcs r hr))⟩,
    by rw [e₆]; rfl, ?_, ?_⟩
  · simp only [sgM, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact e26
    · rw [h₆.get .x25, h₅.get .x25, h₄.get .x25, e₃, BitVec.add_zero, h₂.get .x0, g₁, g₀ _ (by decide)]
    · rw [h₆.get .x27, h₅.get .x27, e₄, BitVec.add_zero, h₃.get .x1, h₂.get .x1, g₁, g₀ _ (by decide)]
    · rw [h₆.get .x23, e₅, BitVec.add_zero, h₄.get .x3, h₃.get .x3, h₂.get .x3, g₁, g₀ _ (by decide)]
  · rw [o.get r (by revert r; decide), g₁, g₀ r (by revert r; decide)]
  · rw [o.mem, pa, e26, ← x4₀, z₁ k hk, g₀ _ (by revert k; decide)]
  · rw [o.mem]
    refine (f₀.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact hsub (by decide) (by decide)⟩).trans
      (f₁.sub fun r hr => ⟨_, List.mem_singleton_self _, by
        rw [List.mem_singleton.mp hr, x4₀]; exact hsub (by decide) (by decide)⟩)
  · rw [o.mem, ← BitVec.add_zero (σ.gpr .x2), ← b₀]
    refine Proof.MlKem.bytesAt_frame f₁ (fun r hr => by
      rw [List.mem_singleton.mp hr, x4₀]
      exact Offset.disjoint _ (d := oRND) (n := 32) (e := oSV) (k := 48) (Or.inr (by decide)) (by decide) (by decide))
      (by decide)

/-! ## The return -/

theorem epi_eq : epi = .addImm .x .x0 .x24 0 :: [.ldr .x .x23 .x26 (oSV + 8 * 0), .ldr .x .x24 .x26 (oSV + 8 * 1),
    .ldr .x .x25 .x26 (oSV + 8 * 2), .ldr .x .x27 .x26 (oSV + 8 * 3), .ldr .x .x30 .x26 (oSV + 8 * 4),
    .ldr .x .x26 .x26 (oSV + 8 * 5)] := rfl

theorem epi_ok {σ s : State} (h : Top σ s) (hin : ∀ k < 6, InRegions (s.rd ++ s.wr) (pa s (sc (oSV + 8 * k))) 8) :
    WP isa (.block epi) s fun s' => abiPreserved σ s' ∧ s'.gpr .x0 = s.gpr .x24 ∧ s'.mem = s.mem := by
  have ld : ∀ k < 6, ∀ {w : State}, w.rd = s.rd ∧ w.wr = s.wr ∧ w.mem = s.mem ∧ w.gpr .x26 = s.gpr .x26 →
      w.gpr .x26 + BitVec.ofNat 64 (oSV + 8 * k) = pa s (sc (oSV + 8 * k)) ∧
      InRegions (w.rd ++ w.wr) (pa s (sc (oSV + 8 * k))) 8 ∧
      w.mem.readW (pa s (sc (oSV + 8 * k))) 64 = σ.gpr (savedReg k) :=
    fun k hk' {w} ⟨hr, hw, hm, h26⟩ => ⟨by rw [h26], by rw [hr, hw]; exact hin k hk', by rw [hm]; exact h.saved k hk'⟩
  have st : ∀ {w w' : State} {r : Reg}, Only [r] w w' → r ≠ .x26 →
      w.rd = s.rd ∧ w.wr = s.wr ∧ w.mem = s.mem ∧ w.gpr .x26 = s.gpr .x26 →
      w'.rd = s.rd ∧ w'.wr = s.wr ∧ w'.mem = s.mem ∧ w'.gpr .x26 = s.gpr .x26 :=
    fun h hr ⟨a, b, c, d⟩ => ⟨by rw [h.rd, a], by rw [h.wr, b], by rw [h.mem, c],
      by rw [h.get .x26 (by simpa using Ne.symm hr), d]⟩
  rw [epi_eq]
  refine wp_addImm (by decide) fun s₁ h₁ e₁ => ?_
  have g₁ := st h₁ (by decide) ⟨rfl, rfl, rfl, rfl⟩
  have l₁ := ld 0 (by decide) g₁
  refine wp_ldrx (by decide) l₁.1 l₁.2.1 fun s₂ h₂ e₂ => ?_
  have g₂ := st h₂ (by decide) g₁
  have l₂ := ld 1 (by decide) g₂
  refine wp_ldrx (by decide) l₂.1 l₂.2.1 fun s₃ h₃ e₃ => ?_
  have g₃ := st h₃ (by decide) g₂
  have l₃ := ld 2 (by decide) g₃
  refine wp_ldrx (by decide) l₃.1 l₃.2.1 fun s₄ h₄ e₄ => ?_
  have g₄ := st h₄ (by decide) g₃
  have l₄ := ld 3 (by decide) g₄
  refine wp_ldrx (by decide) l₄.1 l₄.2.1 fun s₅ h₅ e₅ => ?_
  have g₅ := st h₅ (by decide) g₄
  have l₅ := ld 4 (by decide) g₅
  refine wp_ldrx (by decide) l₅.1 l₅.2.1 fun s₆ h₆ e₆ => ?_
  have g₆ := st h₆ (by decide) g₅
  have l₆ := ld 5 (by decide) g₆
  refine wp_ldrx (by decide) l₆.1 l₆.2.1 fun s₇ h₇ e₇ => wp_nil ?_
  have o₇ : Only [.x0, .x23, .x24, .x25, .x27, .x30, .x26] s s₇ :=
    ((((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆).trans h₇).mono
  refine ⟨⟨fun r hr => ?_, by rw [o₇.sp, h.sp], fun r hr => (o₇.vcs r hr).trans (h.vcs r hr)⟩, ?_, o₇.mem⟩
  · by_cases ho : r ∈ savedRegs
    · simp only [savedRegs, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h₇.get .x23, h₆.get .x23, h₅.get .x23, h₄.get .x23, h₃.get .x23, e₂]; exact l₁.2.2
      · rw [h₇.get .x24, h₆.get .x24, h₅.get .x24, h₄.get .x24, e₃]; exact l₂.2.2
      · rw [h₇.get .x25, h₆.get .x25, h₅.get .x25, e₄]; exact l₃.2.2
      · rw [h₇.get .x27, h₆.get .x27, e₅]; exact l₄.2.2
      · rw [h₇.get .x30, e₆]; exact l₅.2.2
      · rw [e₇]; exact l₆.2.2
    · have hu : r ∈ untouched := by revert r ho hr; decide
      rw [o₇.get r (by revert r hu; decide), h.cs r hu]
  · rw [h₇.get .x0, h₆.get .x0, h₅.get .x0, h₄.get .x0, h₃.get .x0, h₂.get .x0, e₁, BitVec.add_zero]

/-! ## Branches on `w24` -/

theorem eval24 (s : State) : isa.eval (.nonzero .w .x24) s = some ((s.gpr .x24).setWidth 32 != 0) := rfl

theorem ifOkElse_ok {t e : Prog isa} {s : State} {Q : State → Prop}
    (ht : (s.gpr .x24).setWidth 32 ≠ 0 → WP isa t s Q) (he : (s.gpr .x24).setWidth 32 = 0 → WP isa e s Q) :
    WP isa (ifOkElse t e) s Q :=
  WP.ite (M := isa) _ (eval24 s) (fun hb => ht (by simpa using hb)) fun hb => he (by simpa using hb)

theorem ifOkElse_tr {t e : Prog isa} {P Q : State → State → Prop}
    (hq : ∀ x y, P x y → (x.gpr .x24).setWidth 32 = (y.gpr .x24).setWidth 32)
    (ht : RelCT isa (fun x y => P x y ∧ (x.gpr .x24).setWidth 32 ≠ 0) t Q)
    (he : RelCT isa (fun x y => P x y ∧ (x.gpr .x24).setWidth 32 = 0) e Q) :
    RelCT isa P (ifOkElse t e) Q :=
  RelCT.ite (fun x y h => by rw [eval24, eval24, hq x y h])
    (RelCT.mono ht (fun x y ⟨h, hc⟩ => ⟨h, by rw [eval24] at hc; simpa using hc⟩) fun _ _ h => h)
    (RelCT.mono he (fun x y ⟨h, hc⟩ => ⟨h, by rw [eval24] at hc; simpa using hc⟩) fun _ _ h => h)

end VG.Proof.MlDsa.AArch64.Sign

end

/-!
# ML-DSA signing on AArch64: what holds of the state between the pieces

The inputs of the function entered in `σ` (`skOf`, `muOf`, `rndOf`); what
holds of every state of it (`St`: `Top`, the layout, and the inputs where they
were), kept by each piece that writes only where `stChk` allows (`St.step`);
and polynomials in slots of the working space (`Pl`), in families of
consecutive slots (`Fam`), kept by pieces that write apart from them
(`Fam.keep`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr sc Arg glue callAt setB and24 seqR movV lea)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-! ## The inputs -/

section
variable (p : Params)

/-- `sk`, `μ` and `rnd`, in the state `σ` the function is entered in. -/
abbrev skOf (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .x0) p.skLen
abbrev muOf (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .x1) 64
abbrev rndOf (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .x2) 32

end

/-- The three parameter sets. -/
def Ok3 (p : Params) : Prop := p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87

/-! ## Every state -/

/-- What holds of every state of the function entered in `σ`. -/
structure St (p : Params) (S : Nat) (σ s : State) : Prop where
  top : Top σ s
  lay : Lay S (sgR p) (sgW p) s
  /-- Without a matrix key, `scratch` has room for `Â`. -/
  layF : σ.gpr .x6 = 0 → Lay S (sgR p) (sgF p) s
  sk : bytesAt s.mem (pa s (.x25, 0)) p.skLen = skOf p σ
  mu : bytesAt s.mem (pa s (.x27, 0)) 64 = muOf σ
  rnd : bytesAt s.mem (pa s (sc oRND)) 32 = rndOf σ

/-- A piece that writes `ws`, in the buffers `W`, keeps `St`. -/
def stChkW (p : Params) (W : List (Reg × Nat)) (ws : List (Ptr × Nat)) : Bool :=
  topChk (sgR p) W ws && keepB (sgR p) W ws (.x25, 0) p.skLen && keepB (sgR p) W ws (.x27, 0) 64 &&
    keepB (sgR p) W ws (sc oRND) 32

/-- A piece that writes `ws` keeps `St`. -/
abbrev stChk (p : Params) (ws : List (Ptr × Nat)) : Bool := stChkW p (sgW p) ws

/-- A piece that writes `ws`, `Â` too, keeps `St`. -/
abbrev stChkF (p : Params) (ws : List (Ptr × Nat)) : Bool := stChkW p (sgF p) ws

theorem St.stepW {p : Params} {S : Nat} {σ s s' : State} (h : St p S σ s) {W : List (Reg × Nat)}
    (L : Lay S (sgR p) W s) {ws : List (Ptr × Nat)}
    (hP : PPostB S s s' ws) (hc : stChkW p W ws = true) : St p S σ s' := by
  simp only [stChkW, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  exact ⟨h.top.step L hP h1, h.lay.post hP, fun h0 => (h.layF h0).post hP, (L.keepBytes hP h2).trans h.sk,
    (L.keepBytes hP h3).trans h.mu, (L.keepBytes hP h4).trans h.rnd⟩

theorem St.step {p : Params} {S : Nat} {σ s s' : State} (h : St p S σ s) {ws : List (Ptr × Nat)}
    (hP : PPostB S s s' ws) (hc : stChk p ws = true) : St p S σ s' := h.stepW h.lay hP hc

/-- `St` without a matrix key, in the layout of all of `scratch`. -/
structure StF (p : Params) (S : Nat) (σ s : State) : Prop where
  st : St p S σ s
  x6 : σ.gpr .x6 = 0
  lay : Lay S (sgR p) (sgF p) s

theorem St.full {p : Params} {S : Nat} {σ s : State} (h : St p S σ s) (h0 : σ.gpr .x6 = 0) : StF p S σ s :=
  ⟨h, h0, h.layF h0⟩

theorem StF.step {p : Params} {S : Nat} {σ s s' : State} (h : StF p S σ s) {ws : List (Ptr × Nat)}
    (hP : PPostB S s s' ws) (hc : stChkF p ws = true) : StF p S σ s' :=
  (h.st.stepW h.lay hP hc).full h.x6

/-! ## Polynomials in slots -/

/-- Slot `j` holds `f`. -/
abbrev Pl (s : State) (j : Nat) (f : Poly) : Prop := PolyIs s.mem (pa s (pS j)) f

/-- The `m` slots from `b` hold `f 0, …, f (m - 1)`. -/
def Fam (s : State) (b m : Nat) (f : Nat → Poly) : Prop := ∀ j < m, Pl s (b + j) (f j)

/-- The `m` slots from `b` lie apart from `ws`. -/
def famChk (rbs wbs : List (Reg × Nat)) (ws : List (Ptr × Nat)) (b m : Nat) : Bool :=
  m == 0 || keepB rbs wbs ws (pS b) (1024 * m)

theorem famChk_one {rbs wbs : List (Reg × Nat)} {ws : List (Ptr × Nat)} {b m j : Nat} (h : famChk rbs wbs ws b m = true)
    (hj : j < m) : keepB rbs wbs ws (pS (b + j)) 1024 = true := by
  simp only [famChk, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact absurd hj (Nat.not_lt_zero _)
  · refine keepB_sub h ?_ ?_ <;> simp only [oP] <;> omega_arith

theorem Fam.keep {S : Nat} {rbs wbs : List (Reg × Nat)} {s s' : State} (L : Lay S rbs wbs s)
    {ws : List (Ptr × Nat)} (hP : PPostB S s s' ws) {b m : Nat} {f : Nat → Poly}
    (hc : famChk rbs wbs ws b m = true) (h : Fam s b m f) : Fam s' b m f :=
  fun j hj => L.keepPoly hP (famChk_one hc hj) (h j hj)

end VG.Proof.MlDsa.AArch64.Sign
