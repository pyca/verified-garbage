module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectY
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelect
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombDigit
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# The comb from tables in memory on x86-64: the selection by a loop

`selectL` (`Impl/Weierstrass/X86_64/TComb.lean`) is `select` with a loop
over the table's entries rather than one written out: the magnitude `a` is
broadcast to `xmm13`, one to `xmm12` and a counter `xmm11` (`selSetX_ok`),
and each entry's mask is `pcmpeqd` of the counter and the magnitude, the
counter incremented by `paddd` (`selMaskX_ok`, as `selEntryY` with AVX2), so
that after `m` entries the accumulators hold their pieces of entry `a` if
`1 ≤ a ≤ m`, else zero (`accVal`, `SelInvL`, `selBodyL_ok`); the
accumulators are then stored and finished as `select`'s
(`selectL_ok : SelectOk K K.selectL`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)

/-! ## The mask from a counter -/

theorem selAcc_neX : ∀ c < 10, selAcc c ≠ .xmm11 ∧ selAcc c ≠ .xmm12 ∧ selAcc c ≠ .xmm13 ∧
    selAcc c ≠ .xmm14 ∧ selAcc c ≠ .xmm15 := by decide

/-- `pshufd` by `0` of `movq`'s result: doubleword `0` in every one. -/
theorem shuf0_movq {a : Nat} (ha : a < 2 ^ 32) :
    shufDwords ((0 : BitVec 64) ++ BitVec.ofNat 64 a) 0 = bcast32 (BitVec.ofNat 32 a) := by
  have e : ∀ i, ((0 : BitVec 8).extractLsb' i 2).toNat = 0 := fun i => by
    simp
  simp only [shufDwords, e, dword_movq ha]

/-- `r = a` broadcast to every doubleword of `d`. -/
theorem bcastX_ok (s : State) (d : XReg) (r : Reg) {a : Nat} (ha : a < 2 ^ 32)
    (hr : s.gpr r = BitVec.ofNat 64 a) :
    WP isa (.block [.xop (.movq d r), .xop (.pshufd d d 0)]) s fun t =>
      t.xmm d = bcast32 (BitVec.ofNat 32 a) ∧ XKeep [] (· = d) s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, XOp.exec, RegUpd.xmm_setXmm_self, hr,
    shuf0_movq ha, Option.some.injEq, exists_eq_left']
  exact ⟨trivial, fun _ _ => rfl, rfl, rfl, rfl, fun x hx => by
    rw [RegUpd.xmm_setXmm_of_ne _ _ hx, RegUpd.xmm_setXmm_of_ne _ _ hx]⟩

/-- The magnitude `r8 = a` broadcast to `xmm13`, and one to `xmm12` and the
counter `xmm11`, through `rcx`. -/
theorem selSetX_ok (s : State) {a : Nat} (ha : a < 2 ^ 31) (h8 : s.gpr .r8 = BitVec.ofNat 64 a) :
    WP isa (.block [.xop (.movq .xmm13 .r8), .xop (.pshufd .xmm13 .xmm13 0), .mov32 .rcx (.imm 1),
      .xop (.movq .xmm12 .rcx), .xop (.pshufd .xmm12 .xmm12 0), .xop (.bin .movdqa .xmm11 .xmm12)]) s fun t =>
      t.xmm .xmm13 = bcast32 (BitVec.ofNat 32 a) ∧ t.xmm .xmm12 = bcast32 (BitVec.ofNat 32 1) ∧
      t.xmm .xmm11 = bcast32 (BitVec.ofNat 32 1) ∧
      XKeep [.rcx] (fun r => r = .xmm11 ∨ r = .xmm12 ∨ r = .xmm13) s t := by
  rw [show ([.xop (.movq .xmm13 .r8), .xop (.pshufd .xmm13 .xmm13 0), .mov32 .rcx (.imm 1),
      .xop (.movq .xmm12 .rcx), .xop (.pshufd .xmm12 .xmm12 0), .xop (.bin .movdqa .xmm11 .xmm12)] : List Instr) =
    [.xop (.movq .xmm13 .r8), .xop (.pshufd .xmm13 .xmm13 0)] ++ ([.mov32 .rcx (.imm 1)] ++
      ([.xop (.movq .xmm12 .rcx), .xop (.pshufd .xmm12 .xmm12 0)] ++
        [.xop (.bin .movdqa .xmm11 .xmm12)])) from rfl, WP.block_append_iff]
  refine WP.mono (bcastX_ok s .xmm13 .r8 (by omega_using [ha]) h8) fun s₁ ⟨b₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (show WP isa (.block [.mov32 .rcx (.imm 1)]) s₁ (fun s₂ =>
      s₂.gpr .rcx = BitVec.ofNat 64 1 ∧ XKeep [.rcx] (fun _ => False) s₁ s₂) by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, Option.map_some,
      Option.some.injEq, exists_eq_left', State.setReg32, RegUpd.gpr_setReg, ite_true]
    refine ⟨by decide, fun r hr => ?_, rfl, rfl, rfl, fun _ _ => rfl⟩
    simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_setReg, hr, ite_false]) fun s₂ ⟨c₂, k₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (bcastX_ok s₂ .xmm12 .rcx (by decide) c₂) fun s₃ ⟨b₃, k₃⟩ => ?_
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, XOp.exec, XBinOp.eval, Option.some.injEq,
    exists_eq_left']
  refine ⟨?_, ?_, ?_, ⟨fun r hr => ?_, ?_, ?_, ?_, fun x hx => ?_⟩⟩
  · rw [RegUpd.xmm_setXmm_of_ne _ _ (by decide), k₃.xmm _ (by decide), k₂.xmm _ id, b₁]
  · rw [RegUpd.xmm_setXmm_of_ne _ _ (by decide), b₃]
  · rw [RegUpd.xmm_setXmm_self, b₃]
  · rw [RegUpd.gpr_setXmm, k₃.gpr r List.not_mem_nil, k₂.gpr r hr, k₁.gpr r List.not_mem_nil]
  · rw [RegUpd.mem_setXmm, k₃.mem, k₂.mem, k₁.mem]
  · show s₃.rd = s.rd; rw [k₃.rd, k₂.rd, k₁.rd]
  · show s₃.wr = s.wr; rw [k₃.wr, k₂.wr, k₁.wr]
  · simp only [not_or] at hx
    rw [RegUpd.xmm_setXmm_of_ne _ _ hx.1, k₃.xmm _ hx.2.1, k₂.xmm _ id, k₁.xmm _ hx.2.2]

/-- The mask of `a = m` in `xmm15`, from the counter `xmm11 = m` and the
broadcast magnitude `xmm13 = a`, and the counter incremented by `xmm12 = 1`. -/
theorem selMaskX_ok (s : State) {a m : Nat} (ha : a < 2 ^ 31) (hm : m < 2 ^ 31)
    (h13 : s.xmm .xmm13 = bcast32 (BitVec.ofNat 32 a)) (h12 : s.xmm .xmm12 = bcast32 (BitVec.ofNat 32 1))
    (h11 : s.xmm .xmm11 = bcast32 (BitVec.ofNat 32 m)) :
    WP isa (.block [.xop (.bin .movdqa .xmm15 .xmm11), .xop (.bin .pcmpeqd .xmm15 .xmm13),
        .xop (.bin .paddd .xmm11 .xmm12)]) s fun t =>
      t.xmm .xmm15 = bmask128 (decide (a = m)) ∧ t.xmm .xmm11 = bcast32 (BitVec.ofNat 32 (m + 1)) ∧
      XKeep [] (fun r => r = .xmm11 ∨ r = .xmm15) s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, XOp.exec, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ⟨fun _ _ => rfl, rfl, rfl, rfl, fun r hr => ?_⟩⟩
  · rw [RegUpd.xmm_setXmm_of_ne _ _ (by decide), RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_self,
      RegUpd.xmm_setXmm_of_ne _ _ (by decide), h13, XBinOp.eval, h11, pcmpeqd_bcast,
      ofNat32_eq (show a < 2 ^ 32 by omega_using [ha]) (show m < 2 ^ 32 by omega_using [hm])]
  · simp only [RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne _ _ (show ¬ XReg.xmm11 = .xmm15 by decide),
      RegUpd.xmm_setXmm_of_ne _ _ (show ¬ XReg.xmm12 = .xmm15 by decide), h11, h12, paddd_bcast,
      ← BitVec.ofNat_add]
  · simp only [not_or] at hr
    rw [RegUpd.xmm_setXmm_of_ne _ _ hr.1, RegUpd.xmm_setXmm_of_ne _ _ hr.2, RegUpd.xmm_setXmm_of_ne _ _ hr.2]

/-! ## The loop -/

theorem simm32_eq {v : Nat} (hv : v < 2 ^ 31) : (BitVec.ofNat 32 v).signExtend 64 = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega_arith), BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega_arith

theorem ofNat_sub_one {j : Nat} (h : 1 ≤ j) (hj : j < 2 ^ 64) :
    BitVec.ofNat 64 j - BitVec.ofNat 64 1 = BitVec.ofNat 64 (j - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega_arith

theorem ofNat_beq_zero {j : Nat} (hj : j < 2 ^ 64) : (BitVec.ofNat 64 j == 0) = decide (j = 0) := by
  by_cases h : j = 0
  · subst h; rfl
  · rw [decide_eq_false h]
    apply beq_false_of_ne
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj] at this
    exact h this

/-- What `selInitL` sets up. -/
theorem selInitL_ok (K : TCombCfg) (s : State) {a : Nat} (hn : K.M.n ≤ 10) (ha : a < 2 ^ 31)
    (h8 : s.gpr .r8 = BitVec.ofNat 64 a) (hH : K.H < 2 ^ 31) :
    WP isa (.block K.selInitL) s fun t =>
      t.xmm .xmm13 = bcast32 (BitVec.ofNat 32 a) ∧ t.xmm .xmm12 = bcast32 (BitVec.ofNat 32 1) ∧
      t.xmm .xmm11 = bcast32 (BitVec.ofNat 32 1) ∧ (∀ c < K.M.n, t.xmm (selAcc c) = 0) ∧
      t.gpr .rcx = BitVec.ofNat 64 K.H ∧ XKeep [.rcx] (fun _ => True) s t := by
  rw [TCombCfg.selInitL, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (selSetX_ok s ha h8) fun s₁ ⟨x13, x12, x11, k₁⟩ => ?_
  refine WP.mono (clearAcc_ok K.M.n (by omega_arith) s₁) fun s₂ ⟨a₂, k₂⟩ => ?_
  have hne : ∀ r, r = XReg.xmm11 ∨ r = .xmm12 ∨ r = .xmm13 → ¬ ∃ c < K.M.n, r = selAcc c := by
    rintro r hr ⟨c, hc, rfl⟩
    obtain ⟨n11, n12, n13, -⟩ := selAcc_neX c (by omega_arith)
    rcases hr with h | h | h
    exacts [n11 h, n12 h, n13 h]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, Option.map_some, Option.some.injEq,
    exists_eq_left', State.setReg32, RegUpd.gpr_setReg, ite_true]
  refine ⟨?_, ?_, ?_, fun c hc => ?_, ?_, fun r hr => ?_, ?_, ?_, ?_, fun _ h => absurd trivial h⟩
  · rw [RegUpd.xmm_setReg, k₂.xmm _ (hne _ (by simp)), x13]
  · rw [RegUpd.xmm_setReg, k₂.xmm _ (hne _ (by simp)), x12]
  · rw [RegUpd.xmm_setReg, k₂.xmm _ (hne _ (by simp)), x11]
  · rw [RegUpd.xmm_setReg, a₂ c hc]
  · exact imm32_eq hH
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_setReg, hr, ite_false]
    rw [k₂.gpr r List.not_mem_nil, k₁.gpr r (by simpa using hr)]
  · show s₂.mem = s.mem; rw [k₂.mem, k₁.mem]
  · show s₂.rd = s.rd; rw [k₂.rd, k₁.rd]
  · show s₂.wr = s.wr; rw [k₂.wr, k₁.wr]

/-- What holds with `j` entries of the table at `X` left. -/
structure SelInvL (K : TCombCfg) (X : Addr) (a : Nat) (s₀ : State) (j : Nat) (s : State) : Prop where
  le : j ≤ K.H
  rdx : s.gpr .rdx = X + BitVec.ofNat 64 (16 * K.M.n * (K.H - j))
  rcx : s.gpr .rcx = BitVec.ofNat 64 j
  x13 : s.xmm .xmm13 = bcast32 (BitVec.ofNat 32 a)
  x12 : s.xmm .xmm12 = bcast32 (BitVec.ofNat 32 1)
  x11 : s.xmm .xmm11 = bcast32 (BitVec.ofNat 32 (K.H - j + 1))
  acc : ∀ c < K.M.n, s.xmm (selAcc c) = accVal s₀.mem X (16 * K.M.n) (16 * ·) a (K.H - j) c
  keep : XKeep [.rcx, .rdx] (fun _ => True) s₀ s

theorem selBodyL_ok (K : TCombCfg) {X : Addr} {a : Nat} {s₀ : State} (hn : K.M.n ≤ 10) (ha : a < 2 ^ 31)
    (hH : K.H < 2 ^ 31) (hnb : 16 * K.M.n < 2 ^ 31)
    (hr : ∀ e < K.H, ∀ c < K.M.n, InRegions (s₀.rd ++ s₀.wr) (X + BitVec.ofNat 64 (16 * K.M.n * e + 16 * c)) 16)
    (j : Nat) (s : State) (h1 : 1 ≤ j) (I : SelInvL K X a s₀ j s) :
    WP isa (.block K.selBodyL) s fun s' => SelInvL K X a s₀ (j - 1) s' ∧ s'.zf = some (decide (j - 1 = 0)) := by
  have hle := I.le
  rw [TCombCfg.selBodyL, selEntryX, List.append_assoc, WP.block_append_iff]
  refine WP.mono (selMaskX_ok s ha (show K.H - j + 1 < 2 ^ 31 by omega_arith) I.x13 I.x12 I.x11)
    fun s₁ ⟨x₁, c₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  have eA : ∀ c, X + BitVec.ofNat 64 (16 * K.M.n * (K.H - j)) + BitVec.ofNat 64 (16 * K.M.n * (1 - 1) + 16 * c) =
      X + BitVec.ofNat 64 (16 * K.M.n * (K.H - j) + 16 * c) := fun c => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
  refine WP.mono (selSteps_ok (X := X + BitVec.ofNat 64 (16 * K.M.n * (K.H - j))) (po := (16 * ·)) (st := 16 * K.M.n)
    (m := 1) (by omega_arith) K.M.n (Nat.le_refl _) s₁ (by rw [k₁.gpr _ List.not_mem_nil, I.rdx]) (fun c hc => by
      rw [k₁.rd, k₁.wr, I.keep.rd, I.keep.wr, eA]; exact hr _ (by omega_arith) c hc)) fun s₂ ⟨a₂, k₂⟩ => ?_
  have hne : ∀ r, r = XReg.xmm11 ∨ r = .xmm12 ∨ r = .xmm13 → ¬ ((∃ c < K.M.n, r = selAcc c) ∨ r = .xmm14) := by
    rintro r hr (⟨c, hc, rfl⟩ | h)
    · obtain ⟨n11, n12, n13, -⟩ := selAcc_neX c (by omega_arith)
      rcases hr with h | h | h
      exacts [n11 h, n12 h, n13 h]
    · subst h; revert hr; decide
  have hj : K.H - (j - 1) = K.H - j + 1 := by omega_arith
  have hjn : j < 2 ^ 64 := by omega_arith
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some, Option.some.injEq,
    exists_eq_left']
  refine ⟨⟨by omega_arith, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, fun r hr => ?_, ?_, ?_, ?_, fun _ h => absurd trivial h⟩, ?_⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, reduceCtorEq, ite_false, ite_true]
    rw [k₂.gpr _ List.not_mem_nil, k₁.gpr _ List.not_mem_nil, I.rdx, BitVec.add_assoc, hj,
      simm32_eq hnb, ← BitVec.ofNat_add, Nat.mul_succ]
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, reduceCtorEq, ite_false, ite_true]
    rw [k₂.gpr _ List.not_mem_nil, k₁.gpr _ List.not_mem_nil, I.rcx]
    rw [show (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 by decide]
    exact ofNat_sub_one h1 hjn
  · simp only [RegUpd.xmm_setReg, RegUpd.xmm_arithFlags]
    rw [k₂.xmm _ (hne _ (by simp)), k₁.xmm _ (by decide), I.x13]
  · simp only [RegUpd.xmm_setReg, RegUpd.xmm_arithFlags]
    rw [k₂.xmm _ (hne _ (by simp)), k₁.xmm _ (by decide), I.x12]
  · simp only [RegUpd.xmm_setReg, RegUpd.xmm_arithFlags]
    rw [k₂.xmm _ (hne _ (by simp)), c₁, hj]
  · simp only [RegUpd.xmm_setReg, RegUpd.xmm_arithFlags]
    obtain ⟨n11, -, -, -, n15⟩ := selAcc_neX c (by omega_arith)
    rw [a₂ c (by omega_arith), ite_eq_left_of_eq_true _ _ (eq_true hc), x₁, k₁.mem, I.keep.mem,
      k₁.xmm _ (by rintro (h | h); exacts [n11 h, n15 h]), I.acc c hc, eA, hj]
    have := accVal_step s₀.mem X (16 * K.M.n) (16 * ·) a (K.H - j + 1) c (by omega_arith)
    rw [Nat.add_sub_cancel] at this
    exact this
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]
    rw [k₂.gpr _ List.not_mem_nil, k₁.gpr _ List.not_mem_nil, I.keep.gpr r (by simp [hr.1, hr.2])]
  · show s₂.mem = s₀.mem; rw [k₂.mem, k₁.mem, I.keep.mem]
  · show s₂.rd = s₀.rd; rw [k₂.rd, k₁.rd, I.keep.rd]
  · show s₂.wr = s₀.wr; rw [k₂.wr, k₁.wr, I.keep.wr]
  · simp only [RegUpd.zf_setReg, RegUpd.zf_arithFlags, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, reduceCtorEq,
      ite_false]
    rw [k₂.gpr _ List.not_mem_nil, k₁.gpr _ List.not_mem_nil, I.rcx, show (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 by decide,
      ofNat_sub_one h1 hjn, ofNat_beq_zero (by omega_arith)]

/-- `selectL` does what `select` does. -/
theorem selectL_ok (K : TCombCfg) (h10 : K.M.n ≤ 10) : SelectOk K K.selectL := by
  intro s base size hs hn hH htb hexy hy hz hxz hone j a T hb h8 ha hT hreg
  have hnw := hs.nowrap
  have htbe : K.tblBytes = 16 * K.M.n * K.H := rfl
  obtain hH1 : 1 ≤ K.H := Nat.one_le_two_pow
  rw [TCombCfg.selectL]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (selSetup_ok K s hb hT htb) fun s₁ ⟨x₁, k₁, _, _⟩ => ?_
  have h8₁ : s₁.gpr .r8 = BitVec.ofNat 64 a := by rw [k₁.1 _ (by decide), h8]
  have hr : ∀ e < K.H, ∀ c < K.M.n, InRegions (s₁.rd ++ s₁.wr)
      (T + BitVec.ofNat 64 (j * K.tblBytes) + BitVec.ofNat 64 (16 * K.M.n * e + 16 * c)) 16 := by
    intro e he c hc
    rw [k₁.2.2.1, k₁.2.2.2]
    refine VG.CallLay.inRegions_sub hreg ?_ (by omega_arith)
    have := Nat.mul_le_mul_left (16 * K.M.n) (show e + 1 ≤ K.H by omega_arith)
    rw [Nat.mul_succ] at this; omega_arith
  refine WP.mono (selInitL_ok K s₁ h10 (by omega_arith) h8₁ hH) fun s₂ ⟨x13, x12, x11, ac, rc, k₂⟩ => ?_
  refine WP.seq (countLoop_ok (Inv := SelInvL K (T + BitVec.ofNat 64 (j * K.tblBytes)) a s₁) (n := K.H)
    (Q := fun s₃ => WP isa _ s₃ _)
    (fun i s' h1 h2 I => selBodyL_ok K h10 (by omega_arith) hH (by omega_arith) hr i s' h1 I)
    (fun s₃ I => ?_) hH1 ⟨Nat.le_refl _, ?_, rc, x13, x12, ?_, fun c hc => ?_, k₂.mono (by simp) (fun _ h => h)⟩)
  · have hs₁ := hs.of_keeps k₁ (by decide)
    have K₃ : KeepRegs [.rcx, .rdx] s₁ s₃ := ⟨I.keep.gpr, I.keep.rd, I.keep.wr⟩
    have hs₃ := hs₁.of_keepRegs K₃ (by decide)
    rw [WP.block_append_iff]
    refine WP.mono (storeAcc_ok (o := K.E.x) K.M.n s₃ hs₃ (by omega_arith)) fun s₄ ⟨a₄, O₄, g₄, r₄, w₄, _⟩ => ?_
    have K₄ : KeepRegs [.rcx, .rdx] s₁ s₄ :=
      ⟨fun r hr => by rw [g₄, I.keep.gpr r hr], by rw [r₄, I.keep.rd], by rw [w₄, I.keep.wr]⟩
    have hs₄ := hs₁.of_keepRegs K₄ (by decide)
    have h8₄ : s₄.gpr .r8 = BitVec.ofNat 64 a := by rw [K₄.gpr _ (by decide), h8₁]
    have a₄' : ∀ c < K.M.n, s₄.mem.readW (off base (K.E.x + 16 * c)) 128 =
        accVal s.mem (T + BitVec.ofNat 64 (j * K.tblBytes)) (16 * K.M.n) (16 * ·) a K.H c := fun c hc => by
      rw [a₄ c hc, I.acc c hc, k₁.2.1, Nat.sub_zero]
    rw [I.keep.mem, k₁.2.1] at O₄
    refine WP.mono (selFinish_ok K hs₄ hexy hy hz hxz hone h8₄ ha hH a₄') fun t P => ⟨P.x, P.y, P.z, ?_, ?_⟩
    · exact ((Keeps.regs k₁).trans (K₄.mono (by decide))).trans P.keep
    · have U₂ : Unch base [(K.E.x, 8 * K.M.n), (K.E.x + 8 * K.M.n, 8 * K.M.n)] s.mem s₄.mem :=
        Unch.split (by rw [show 2 * (8 * K.M.n) = 16 * K.M.n by omega_arith]; exact O₄.unch)
      rw [← hexy] at U₂
      exact (U₂.trans P.unch).mono fun w hw => by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with h | h | h | h | h <;> simp [h]
  · rw [k₂.gpr _ (by decide), x₁, Nat.sub_self, Nat.mul_zero]; simp
  · rw [x11, Nat.sub_self]
  · rw [ac c hc, Nat.sub_self, accVal, ite_eq_right_of_eq_false _ _ (eq_false (by omega_arith))]

end VG.Proof.Weierstrass.X86_64
