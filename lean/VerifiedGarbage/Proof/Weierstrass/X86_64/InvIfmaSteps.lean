module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
public import VerifiedGarbage.Impl.Weierstrass.X86_64.InvIfma
import VerifiedGarbage.Proof.Divstep.Packed
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Mont.X86_64.Wide
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- separate module: the divsteps of a batch, whose algebra (Ring, Linarith) stays out of the batch's own module

/-!
# The IFMA inversion on x86-64: a batch's divsteps

The divsteps of `InvIfma`'s batches are `InvPacked.lean`'s, with the low words
of `f` and `g` in `r14` and `r15` instead of the working space: a step whose
`g + f` is a `lea` (`pstepL_ok`), the rows' start from the registers
(`psetR_ok`), and the low words' update and the matrix's product by `imul`
(`plowR_ok`, `pcompI_ok`). A chunk (`chunkR_ok`) is then `pchunk_ok`'s
`msteps`, and a batch its chunks' (`stepsFull_ok`, `stepsLast_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64.InvIfma
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)
open VG.Proof.Divstep (MSt mstep msteps pstep pextLo pextHi ite_t ite_f)

/-- `imul`'s result: the low word of the product. -/
theorem imul_lo (a b : BitVec 64) : BitVec.ofInt 64 (a.toInt * b.toInt) = a * b := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

/-- `lea`'s `[g + r8]`. -/
theorem lea_ea (x y : BitVec 64) : x + y * BitVec.ofNat 64 1 + BitVec.ofInt 64 0 = x + y := by
  simp

/-! ## A step -/

theorem pstepL_ok (s : State) {j : Nat} (hj : j ≤ 62) {g t : Reg}
    (hg : g = .r13 ∧ t = .rax ∨ g = .rax ∧ t = .r13) :
    WP isa (.block (pstepL j g t)) s fun s' =>
      (s'.gpr .rbx, s'.gpr .r8, s'.gpr t) = pstep j (s.gpr .rbx, s.gpr .r8, s.gpr g) ∧ Keeps pRegs s s' := by
  obtain h63 : 1 ≤ 63 - j ∧ 63 - j ≤ 63 := ⟨by omega_arith, by omega_arith⟩
  obtain ⟨E, hE⟩ : ∃ E, s.gpr .rbx = E := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, s.gpr .r8 = F := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, s.gpr g = G := ⟨_, rfl⟩
  rw [hE, hF, hG]
  unfold pstep
  simp only
  by_cases hsw : 2 ^ 64 ≤ (G <<< (63 - j)).toNat + E.toNat
  · have hz : (G <<< (63 - j) == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h; rw [h] at hsw; have := E.isLt; simp at hsw; omega_arith
    rw [ite_t hsw]
    rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · irun [pstepL, State.ea, lea_ea, execCmov, eval, h63, hE, hF, hG, hsw, hz, zf_setFlags', sextm2,
        RegUpd.zf_setReg, RegUpd.zf_arithFlags, RegUpd.cf_setReg, RegUpd.cf_arithFlags, RegUpd.cf_setFlags,
        decide_true]
      refine ⟨fun r hr => ?_, by simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags], by simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags, RegUpd.rd_arithFlags], by simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags, RegUpd.wr_arithFlags]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, h1, h2, h3, h4, h5, h6, h7,
        ↓reduceIte]
  · rw [ite_f hsw]
    by_cases hz0 : G <<< (63 - j) = 0
    · have hz : (G <<< (63 - j) == 0) = true := by rw [hz0]; rfl
      rw [ite_t hz0]
      rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · irun [pstepL, State.ea, lea_ea, execCmov, eval, h63, hE, hF, hG, hsw, hz, zf_setFlags', sextm2,
          RegUpd.zf_setReg, RegUpd.zf_arithFlags, RegUpd.cf_setReg, RegUpd.cf_arithFlags, RegUpd.cf_setFlags,
          decide_false]
        refine ⟨fun r hr => ?_, by simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags], by simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags, RegUpd.rd_arithFlags], by simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags, RegUpd.wr_arithFlags]⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
        simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, h1, h2, h3, h4, h5, h6, h7,
          ↓reduceIte]
    · have hz : (G <<< (63 - j) == 0) = false := by rw [beq_eq_false_iff_ne]; exact hz0
      rw [ite_f hz0]
      rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · irun [pstepL, State.ea, lea_ea, execCmov, eval, h63, hE, hF, hG, hsw, hz, zf_setFlags', sextm2,
          RegUpd.zf_setReg, RegUpd.zf_arithFlags, RegUpd.cf_setReg, RegUpd.cf_arithFlags, RegUpd.cf_setFlags,
          decide_false]
        refine ⟨fun r hr => ?_, by simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags], by simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags, RegUpd.rd_arithFlags], by simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags, RegUpd.wr_arithFlags]⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
        simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, h1, h2, h3, h4, h5, h6, h7,
          ↓reduceIte]

/-- Steps `0 … n - 1`, the `g` row in `gReg n`. -/
theorem pstepsListL_ok (s : State) : ∀ n ≤ 63,
    WP isa (.block ((List.range n).flatMap fun j => pstepL j (gReg j) (gReg (j + 1)))) s fun s' =>
      (s'.gpr .rbx, s'.gpr .r8, s'.gpr (gReg n)) = Divstep.psteps n (s.gpr .rbx, s.gpr .r8, s.gpr .r13) ∧
        Keeps pRegs s s'
  | 0, _ => WP.block_nil_iff.mpr ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (pstepsListL_ok s n (by omega_arith)) fun s₁ ⟨e₁, k₁⟩ => ?_
    refine WP.mono (pstepL_ok s₁ (j := n) (by omega_arith) (gReg_cases n)) fun s₂ ⟨e₂, k₂⟩ => ⟨?_, k₁.trans k₂⟩
    rw [e₂, Divstep.psteps, ← e₁]

/-- A chunk's `n ≤ 15` steps, the `g` row back in `r13`. -/
theorem pstepsL_ok (s : State) {n : Nat} (hn : n ≤ 15) :
    WP isa (.block (pstepsL n)) s fun s' =>
      (s'.gpr .rbx, s'.gpr .r8, s'.gpr .r13) = Divstep.psteps n (s.gpr .rbx, s.gpr .r8, s.gpr .r13) ∧
        Keeps pRegs s s' := by
  rw [pstepsL, WP.block_append_iff]
  refine WP.mono (pstepsListL_ok s n (by omega_arith)) fun s₁ ⟨e₁, k₁⟩ => ?_
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [ite_f (by omega_arith)]
    obtain hg : gReg n = .r13 := ite_t h
    rw [hg] at e₁
    exact WP.block_nil_iff.mpr ⟨e₁, k₁⟩
  · rw [ite_t h]
    obtain hg : gReg n = .rax := ite_f (by omega_arith)
    rw [hg] at e₁
    irun
    refine ⟨e₁, k₁.trans ?_⟩
    refine ⟨fun r hr => ?_, by simp only [RegUpd.mem_setReg], by simp only [RegUpd.rd_setReg], by simp only [RegUpd.wr_setReg]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, hr.2.2.2.2.2.2, ↓reduceIte]

/-! ## A chunk's rows and matrix -/

theorem c2_31 : ((2 : BitVec 64) ^ 31) = 2 ^ 31 := rfl

/-- The rows' start, from the low words in `r14`, `r15`. -/
theorem psetR_ok (s : State) :
    WP isa (.block psetR) s fun s' =>
      s'.gpr .r8 = (s.gpr .r14 &&& 0x7fff) + 2 ^ 31 ∧
      s'.gpr .r13 = (s.gpr .r15 &&& 0x7fff) + 2 ^ 47 ∧ Keeps [.rax, .r8, .r13] s s' := by
  irun [psetR, sext7fff]
  refine ⟨fun r hr => ?_, by simp only [RegUpd.mem_setReg, RegUpd.mem_arithFlags], by simp only [RegUpd.rd_setReg, RegUpd.rd_arithFlags], by simp only [RegUpd.wr_setReg, RegUpd.wr_arithFlags]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2.1, hr.2.2, ↓reduceIte]

/-- The low words' update by the chunk's matrix. -/
theorem plowR_ok (s : State) {n : Nat} (hn : 1 ≤ n ∧ n ≤ 63) :
    WP isa (.block (plowR n)) s fun s' =>
      s'.gpr .r14 = (s.gpr .r14 * s.gpr .r8 + s.gpr .r15 * s.gpr .rcx) >>> n ∧
      s'.gpr .r15 = (s.gpr .r15 * s.gpr .rsi + s.gpr .r14 * s.gpr .r13) >>> n ∧
      Keeps [.rax, .rdx, .r14, .r15] s s' := by
  irun [plowR, execImul, imul_lo, hn]
  refine ⟨fun r hr => ?_, by simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags], by simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags, RegUpd.rd_arithFlags], by simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags, RegUpd.wr_arithFlags]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2,
      ↓reduceIte]

/-- A column of the batch's matrix times the chunk's, by `imul`. -/
theorem pcolI_ok (s : State) {x y : Reg} (hx : x = .r9 ∧ y = .r11 ∨ x = .r10 ∧ y = .r12) :
    WP isa (.block (pcolI x y)) s fun s' =>
      s'.gpr x = s.gpr x * s.gpr .r8 + s.gpr .rcx * s.gpr y ∧
      s'.gpr y = s.gpr y * s.gpr .rsi + s.gpr .r13 * s.gpr x ∧
      Keeps [.rax, .rdx, x, y] s s' := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · irun [pcolI, execImul, imul_lo]
    refine ⟨fun r hr => ?_, by simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags], by simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags, RegUpd.rd_arithFlags], by simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags, RegUpd.wr_arithFlags]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2.1, hr.2.2.1,
        hr.2.2.2, ↓reduceIte]

/-- The batch's matrix times the chunk's, by `imul`. -/
theorem pcompI_ok (s : State) :
    WP isa (.block pcompI) s fun s' =>
      s'.gpr .r9 = s.gpr .r8 * s.gpr .r9 + s.gpr .rcx * s.gpr .r11 ∧
      s'.gpr .r11 = s.gpr .rsi * s.gpr .r11 + s.gpr .r13 * s.gpr .r9 ∧
      s'.gpr .r10 = s.gpr .r8 * s.gpr .r10 + s.gpr .rcx * s.gpr .r12 ∧
      s'.gpr .r12 = s.gpr .rsi * s.gpr .r12 + s.gpr .r13 * s.gpr .r10 ∧
      Keeps [.rax, .rdx, .r9, .r10, .r11, .r12] s s' := by
  rw [pcompI, WP.block_append_iff]
  refine WP.mono (pcolI_ok s (Or.inl ⟨rfl, rfl⟩)) fun s₁ ⟨x₁, y₁, k₁⟩ => ?_
  refine WP.mono (pcolI_ok s₁ (Or.inr ⟨rfl, rfl⟩)) fun s₂ ⟨x₂, y₂, k₂⟩ => ?_
  obtain g : ∀ r ∈ [Reg.r8, .rcx, .rsi, .r13, .r10, .r12], s₁.gpr r = s.gpr r := fun r hr => k₁.1 r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h | h | h | h <;> subst h <;> decide)
  obtain g' : ∀ r ∈ [Reg.r9, .r11], s₂.gpr r = s₁.gpr r := fun r hr => k₂.1 r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h <;> subst h <;> decide)
  refine ⟨by rw [g' .r9 (by simp), x₁, BitVec.mul_comm (s.gpr .r9)],
    by rw [g' .r11 (by simp), y₁, BitVec.mul_comm (s.gpr .r11)], ?_, ?_,
    (k₁.mono (by decide)).trans (k₂.mono (by decide))⟩
  · rw [x₂, g .r8 (by simp), g .rcx (by simp), g .r10 (by simp), g .r12 (by simp), BitVec.mul_comm (s.gpr .r10)]
  · rw [y₂, g .rsi (by simp), g .r13 (by simp), g .r10 (by simp), g .r12 (by simp), BitVec.mul_comm (s.gpr .r12)]

/-! ## A chunk -/

/-- The registers a chunk writes. -/
abbrev chunkRegsR : List Reg := [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- The state at a chunk's start for the batch's state `T` so far: `~d` in
`rbx`, the low words of `f` and `g` in `r14`, `r15` modulo `2^K`, and (but for
the first chunk, whose `T` has the identity) the matrix in `r9`–`r12`. -/
structure ChunkAtR (K : Nat) (first : Bool) (T : MSt) (s : State) : Prop where
  d : s.gpr .rbx = ~~~BitVec.ofInt 64 T.d
  f : ((s.gpr .r14).toNat : Int) % 2 ^ K = T.f % 2 ^ K
  g : ((s.gpr .r15).toNat : Int) % 2 ^ K = T.g % 2 ^ K
  id : first = true → T.u = 1 ∧ T.v = 0 ∧ T.q = 0 ∧ T.r = 1
  mat : first = false → s.gpr .r9 = BitVec.ofInt 64 T.u ∧ s.gpr .r10 = BitVec.ofInt 64 T.v ∧
    s.gpr .r11 = BitVec.ofInt 64 T.q ∧ s.gpr .r12 = BitVec.ofInt 64 T.r

/-- A chunk of `n` steps from the batch's state `T` so far: `T`'s `n` steps. -/
theorem chunkR_ok (s : State) {n K : Nat} {first last : Bool} (hn : 1 ≤ n ∧ n ≤ 15) (hK : n ≤ K ∧ K ≤ 64)
    {T : MSt} (hf : T.f % 2 = 1) (hd : |T.d| + 2 * n < 2 ^ 62) (hI : ChunkAtR K first T s) :
    WP isa (.block (chunkR n first last)) s fun s' =>
      s'.gpr .rbx = ~~~BitVec.ofInt 64 (msteps n T).d ∧
      s'.gpr .r9 = BitVec.ofInt 64 (msteps n T).u ∧ s'.gpr .r10 = BitVec.ofInt 64 (msteps n T).v ∧
      s'.gpr .r11 = BitVec.ofInt 64 (msteps n T).q ∧ s'.gpr .r12 = BitVec.ofInt 64 (msteps n T).r ∧
      (last = false → ((s'.gpr .r14).toNat : Int) % 2 ^ (K - n) = (msteps n T).f % 2 ^ (K - n) ∧
        ((s'.gpr .r15).toNat : Int) % 2 ^ (K - n) = (msteps n T).g % 2 ^ (K - n)) ∧
      Keeps chunkRegsR s s' := by
  obtain hmat := Divstep.msteps_mat (d := T.d) (g := T.g) hf n
  obtain bnd := Divstep.msteps_bnd T.d T.f T.g n
  obtain lo := Divstep.msteps_lo T.d T.f T.g n
  obtain hrel := Divstep.psteps_rel (d := T.d) (f := T.f) (g := T.g)
    (P := (((s.gpr .r14).toNat % 2 ^ 15 : Nat) : Int) + 2 ^ 31)
    (Q := (((s.gpr .r15).toNat % 2 ^ 15 : Nat) : Int) + 2 ^ 47) (n := n) (by omega_arith) hf hd
    (prow_mod hn.2 hK.1 (by norm_num) hI.f) (prow_mod hn.2 hK.1 (by norm_num) hI.g) n le_rfl
  rw [Divstep.msteps_gen n T]
  simp only
  set m := msteps n (MSt.init T.d T.f T.g) with hm
  simp only [chunkR, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (psetR_ok s) fun s₁ ⟨r8₁, r13₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (pstepsL_ok s₁ hn.2) fun s₂ ⟨e₂, k₂⟩ => ?_
  rw [r8₁, r13₁, pset_int _ _ c31, pset_int _ _ c47, k₁.1 _ (by decide), hI.d, hrel] at e₂
  simp only [Prod.mk.injEq] at e₂
  obtain ⟨d₂, f₂, g₂⟩ := e₂
  rw [WP.block_append_iff]
  refine WP.mono (pext_ok s₂) fun s₃ ⟨u₃, v₃, q₃, r₃, k₃⟩ => ?_
  obtain p15 : (2 : Int) ^ n ≤ 2 ^ 15 := pow_le_pow_right₀ (by norm_num) hn.2
  obtain ha : (s.gpr .r14).toNat % 2 ^ 15 < 2 ^ 15 := Nat.mod_lt _ (by norm_num)
  obtain hb : (s.gpr .r15).toNat % 2 ^ 15 < 2 ^ 15 := Nat.mod_lt _ (by norm_num)
  obtain ⟨eu, ev⟩ := Divstep.pext_rel ha hb (u := m.u) (v := m.v) (by linarith [lo.1]) (by linarith [lo.2.1])
    (by linarith [bnd.1])
  obtain ⟨eq, er⟩ := Divstep.pext_rel ha hb (u := m.q) (v := m.r) (by linarith [lo.2.2.1])
    (by linarith [lo.2.2.2.1]) (by linarith [bnd.2])
  rw [f₂, eu] at u₃
  rw [f₂, ev] at v₃
  rw [g₂, eq] at q₃
  rw [g₂, er] at r₃
  obtain keep₃ : ∀ r ∈ [Reg.r9, .r10, .r11, .r12, .r14, .r15], s₃.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [k₃.1 r (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide),
      k₂.1 r (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide),
      k₁.1 r (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide)]
  obtain rbx₃ : s₃.gpr .rbx = ~~~BitVec.ofInt 64 m.d := by rw [k₃.1 _ (by decide), d₂]
  rw [WP.block_append_iff]
  obtain hlow : WP isa (.block (if last = true then [] else plowR n)) s₃ fun s₄ =>
      (∀ r ∈ [Reg.rbx, .r8, .rcx, .r13, .rsi, .r9, .r10, .r11, .r12], s₄.gpr r = s₃.gpr r) ∧
      (last = false → ((s₄.gpr .r14).toNat : Int) % 2 ^ (K - n) = m.f % 2 ^ (K - n) ∧
        ((s₄.gpr .r15).toNat : Int) % 2 ^ (K - n) = m.g % 2 ^ (K - n)) ∧
      Keeps [.rax, .rdx, .r14, .r15] s₃ s₄ := by
    cases last
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain kr : ∀ r ∈ [Reg.rbx, .r8, .rcx, .r13, .rsi, .r9, .r10, .r11, .r12], r ∉ [Reg.rax, .rdx, .r14, .r15] :=
        by decide
      refine WP.mono (plowR_ok s₃ ⟨hn.1, by omega_arith⟩) fun s₄ ⟨w0, w1, k₄⟩ =>
        ⟨fun r hr => k₄.1 r (kr r hr), fun _ => ⟨?_, ?_⟩, k₄⟩
      · rw [w0, u₃, v₃, keep₃ .r14 (by simp), keep₃ .r15 (by simp)]
        exact Divstep.low_upd hK.2 hK.1 hI.f hI.g hmat.1
      · rw [w1, q₃, r₃, keep₃ .r14 (by simp), keep₃ .r15 (by simp), BitVec.add_comm]
        exact Divstep.low_upd hK.2 hK.1 hI.f hI.g hmat.2
    · simp only [↓reduceIte]
      exact WP.block_nil_iff.mpr ⟨fun _ _ => rfl, fun h => absurd h (by decide), fun _ _ => rfl, rfl, rfl, rfl⟩
  refine WP.mono hlow fun s₄ ⟨R₄, w₄, k₄⟩ => ?_
  obtain k34 : Keeps chunkRegsR s s₄ := (((k₁.mono (by decide)).trans (k₂.mono (by decide))).trans
    (k₃.mono (by decide))).trans (k₄.mono (by decide))
  cases first
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨m9, m10, m11, m12⟩ := hI.mat rfl
    refine WP.mono (pcompI_ok s₄) fun s₅ ⟨x9, x11, x10, x12, k₅⟩ =>
      ⟨?_, ?_, ?_, ?_, ?_, fun h => ?_, k34.trans (k₅.mono (by decide))⟩
    · rw [k₅.1 _ (by decide), R₄ _ (by simp), rbx₃]
    · rw [x9, R₄ .r8 (by simp), R₄ .rcx (by simp), R₄ .r9 (by simp), R₄ .r11 (by simp), u₃, v₃,
        keep₃ .r9 (by simp), keep₃ .r11 (by simp), m9, m11, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul,
        ← BitVec.ofInt_add]
    · rw [x10, R₄ .r8 (by simp), R₄ .rcx (by simp), R₄ .r10 (by simp), R₄ .r12 (by simp), u₃, v₃,
        keep₃ .r10 (by simp), keep₃ .r12 (by simp), m10, m12, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul,
        ← BitVec.ofInt_add]
    · rw [x11, R₄ .rsi (by simp), R₄ .r13 (by simp), R₄ .r9 (by simp), R₄ .r11 (by simp), q₃, r₃,
        keep₃ .r9 (by simp), keep₃ .r11 (by simp), m9, m11, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul,
        ← BitVec.ofInt_add, add_comm]
    · rw [x12, R₄ .rsi (by simp), R₄ .r13 (by simp), R₄ .r10 (by simp), R₄ .r12 (by simp), q₃, r₃,
        keep₃ .r10 (by simp), keep₃ .r12 (by simp), m10, m12, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul,
        ← BitVec.ofInt_add, add_comm]
    · rw [k₅.1 .r14 (by decide), k₅.1 .r15 (by decide)]; exact w₄ h
  · simp only [↓reduceIte]
    obtain ⟨i1, i2, i3, i4⟩ := hI.id rfl
    refine WP.mono (pfirst_ok s₄) fun s₅ ⟨x9, x10, x11, x12, k₅⟩ =>
      ⟨?_, ?_, ?_, ?_, ?_, fun h => by rw [k₅.1 .r14 (by decide), k₅.1 .r15 (by decide)]; exact w₄ h,
        k34.trans (k₅.mono (by decide))⟩
    · rw [k₅.1 _ (by decide), R₄ _ (by simp), rbx₃]
    · rw [x9, R₄ .r8 (by simp), u₃, i1, i3]; congr 1; ring
    · rw [x10, R₄ .rcx (by simp), v₃, i2, i4]; congr 1; ring
    · rw [x11, R₄ .r13 (by simp), q₃, i1, i3]; congr 1; ring
    · rw [x12, R₄ .rsi (by simp), r₃, i2, i4]; congr 1; ring

/-! ## A batch's steps -/

/-- What a batch's steps leave: `~d` and the matrix of `n` steps from `T0`. -/
def StepsOut (n : Nat) (T0 : MSt) (s t : State) : Prop :=
  t.gpr .rbx = ~~~BitVec.ofInt 64 (msteps n T0).d ∧
  t.gpr .r9 = BitVec.ofInt 64 (msteps n T0).u ∧ t.gpr .r10 = BitVec.ofInt 64 (msteps n T0).v ∧
  t.gpr .r11 = BitVec.ofInt 64 (msteps n T0).q ∧ t.gpr .r12 = BitVec.ofInt 64 (msteps n T0).r ∧
  Keeps chunkRegsR s t

/-- A full batch's `51` steps, from `~d` in `rbx` and the low words of `f` and
`g` in `r14`, `r15`. -/
theorem stepsFull_ok (s : State) {d f g : Int} (hd : |d| ≤ 2 ^ 30) (hf1 : f % 2 = 1)
    (hb : s.gpr .rbx = ~~~BitVec.ofInt 64 d) (hF : ((s.gpr .r14).toNat : Int) % 2 ^ 64 = f % 2 ^ 64)
    (hG : ((s.gpr .r15).toNat : Int) % 2 ^ 64 = g % 2 ^ 64) :
    WP isa (.block stepsFull) s (StepsOut 51 (Divstep.MSt.init d f g) s) := by
  set T0 := Divstep.MSt.init d f g with hT0
  have f0 : T0.f % 2 = 1 := hf1
  obtain odd : ∀ k, (Divstep.msteps k T0).f % 2 = 1 := Divstep.msteps_f_odd f0
  obtain dd : ∀ k, |(Divstep.msteps k T0).d| ≤ 2 ^ 30 + 2 * k := fun k => by
    have := Divstep.msteps_d T0 k
    rw [show T0.d = d from rfl] at this
    omega_arith
  rw [stepsFull]
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (chunkR_ok s (n := 15) (K := 64) (last := false) ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ f0 (by rw [show T0.d = d from rfl]; push_cast; omega_arith)
    ⟨hb, hF, hG, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd h (by decide)⟩)
    fun s₂ ⟨d₂, u₂, v₂, q₂, r₂, w₂, k₂⟩ => ?_
  obtain ⟨f₂, g₂⟩ := w₂ rfl
  rw [WP.block_append_iff]
  refine WP.mono (chunkR_ok s₂ (n := 15) (K := 49) (first := false) (last := false) ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (odd 15) (by have := dd 15; norm_num at this ⊢; omega_arith)
    ⟨d₂, f₂, g₂, fun h => absurd h (by decide), fun _ => ⟨u₂, v₂, q₂, r₂⟩⟩)
    fun s₃ ⟨d₃, u₃, v₃, q₃, r₃, w₃, k₃⟩ => ?_
  obtain ⟨f₃, g₃⟩ := w₃ rfl
  rw [← Divstep.msteps_add] at d₃ u₃ v₃ q₃ r₃ f₃ g₃
  rw [WP.block_append_iff]
  refine WP.mono (chunkR_ok s₃ (n := 15) (K := 34) (first := false) (last := false) ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (odd 30) (by have := dd 30; norm_num at this ⊢; omega_arith)
    ⟨d₃, f₃, g₃, fun h => absurd h (by decide), fun _ => ⟨u₃, v₃, q₃, r₃⟩⟩)
    fun s₄ ⟨d₄, u₄, v₄, q₄, r₄, w₄, k₄⟩ => ?_
  obtain ⟨f₄, g₄⟩ := w₄ rfl
  rw [← Divstep.msteps_add] at d₄ u₄ v₄ q₄ r₄ f₄ g₄
  refine WP.mono (chunkR_ok s₄ (n := 6) (K := 19) (first := false) (last := true) ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (odd 45) (by have := dd 45; norm_num at this ⊢; omega_arith)
    ⟨d₄, f₄, g₄, fun h => absurd h (by decide), fun _ => ⟨u₄, v₄, q₄, r₄⟩⟩)
    fun s₅ ⟨d₅, u₅, v₅, q₅, r₅, _, k₅⟩ => ?_
  rw [← Divstep.msteps_add] at d₅ u₅ v₅ q₅ r₅
  exact ⟨d₅, u₅, v₅, q₅, r₅, ((k₂.trans k₃).trans k₄).trans k₅⟩

/-- The last batch's `lastN` steps. -/
theorem stepsLast_ok (S : Shape) (hS : 16 ≤ S.lastN ∧ S.lastN ≤ 30) (s : State) {d f g : Int} (hd : |d| ≤ 2 ^ 30) (hf1 : f % 2 = 1)
    (hb : s.gpr .rbx = ~~~BitVec.ofInt 64 d) (hF : ((s.gpr .r14).toNat : Int) % 2 ^ 64 = f % 2 ^ 64)
    (hG : ((s.gpr .r15).toNat : Int) % 2 ^ 64 = g % 2 ^ 64) :
    WP isa (.block (stepsLast S)) s (StepsOut S.lastN (Divstep.MSt.init d f g) s) := by
  set T0 := Divstep.MSt.init d f g with hT0
  have f0 : T0.f % 2 = 1 := hf1
  obtain odd : ∀ k, (Divstep.msteps k T0).f % 2 = 1 := Divstep.msteps_f_odd f0
  obtain dd : ∀ k, |(Divstep.msteps k T0).d| ≤ 2 ^ 30 + 2 * k := fun k => by
    have := Divstep.msteps_d T0 k
    rw [show T0.d = d from rfl] at this
    omega_arith
  rw [stepsLast, WP.block_append_iff]
  refine WP.mono (chunkR_ok s (n := 15) (K := 64) (last := false) ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ f0 (by rw [show T0.d = d from rfl]; push_cast; omega_arith)
    ⟨hb, hF, hG, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd h (by decide)⟩)
    fun s₂ ⟨d₂, u₂, v₂, q₂, r₂, w₂, k₂⟩ => ?_
  obtain ⟨f₂, g₂⟩ := w₂ rfl
  refine WP.mono (chunkR_ok s₂ (n := S.lastN - 15) (K := 49) (first := false) (last := true) ⟨by omega, by omega⟩
    ⟨by omega, by decide⟩ (odd 15) (by have := dd 15; norm_num at this ⊢; omega_arith)
    ⟨d₂, f₂, g₂, fun h => absurd h (by decide), fun _ => ⟨u₂, v₂, q₂, r₂⟩⟩)
    fun s₃ ⟨d₃, u₃, v₃, q₃, r₃, _, k₃⟩ => ?_
  rw [← Divstep.msteps_add, show 15 + (S.lastN - 15) = S.lastN by omega] at d₃ u₃ v₃ q₃ r₃
  exact ⟨d₃, u₃, v₃, q₃, r₃, k₂.trans k₃⟩

end VG.Proof.Weierstrass.X86_64
