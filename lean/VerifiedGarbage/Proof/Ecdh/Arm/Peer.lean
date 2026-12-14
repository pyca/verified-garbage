module

public import VerifiedGarbage.Impl.Ecdh.Arm
public import VerifiedGarbage.Proof.Ecdsa.Arm.Fixed
import VerifiedGarbage.Proof.Ecdsa.Arm.Flags
public import VerifiedGarbage.Proof.Framework.Arm.Keep
import VerifiedGarbage.Proof.Ecdsa.Arm.Finish
import VerifiedGarbage.Proof.Ecdsa.Arm.Scalar
import VerifiedGarbage.Proof.Weierstrass.Arm.BytesLen
import VerifiedGarbage.Proof.Weierstrass.Arm.Const
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Lit

/-!
# ECDH on 32-bit ARM: reading and checking the peer's key

As on x86 (`Proof/Ecdh/X86/Peer.lean`).

## The checks

Each check ands a mask into the flag, as the signature's checks do
(`Proof/Ecdsa/Arm/Flags.lean`): the peer's first byte is `04`
(`checkLead_ok`: the top bit of `(byte ^ 4) - 1`, negated), a number is
below `p` (`checkLtP_ok`, the signature's comparison `ltM` with `MP`) and a
number is zero (`checkZero_ok`, `-(-m) - 1` of `nonzero`'s mask `m`).
-/

@[expose] public section

namespace VG.Proof.Ecdh.Arm

open VG VG.Arm VG.Impl.Mont.Arm VG.Impl.Mont VG.Impl.Weierstrass.Arm VG.Impl.Weierstrass
open VG.Impl.Ecdsa.Arm
open VG.Proof.Mont.Arm VG.Proof.Mont VG.Proof.Weierstrass.Arm VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.Arm
open VG.Proof.X25519.Arm (Rest Upd wp_ldrb wp_dp wp_mov op2_reg op2_imm op2_lsr dpVal ea toNat_add_lt toNat_imm)

/-! ## Below `p` -/

/-- `checkLtP a`: the flag `&=` the mask of `[a] < [MP]`. -/
theorem checkLtP_ok (c : Cfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {a : Nat}
    (ha : a + 8 * c.n ≤ size) (hm : c.sl MP + 8 * c.n ≤ size) (hf : c.sl FLAG + 4 ≤ size) :
    WP isa (.block (Impl.Ecdh.Arm.Cfg.checkLtP c a)) s fun s' =>
      flagW c base s' = flagW c base s &&&
        mask32 (wordsVal s.mem base a c.n < wordsVal s.mem base (c.sl MP) c.n) ∧
      Rest [.r3, .r4, .r5, .r6, .r7, .r8] s s' ∧ Outside base (c.sl FLAG) 4 s.mem s'.mem := by
  rw [Impl.Ecdh.Arm.Cfg.checkLtP]
  refine VG.Proof.X25519.Arm.WP.append (ltM_ok c hs ha hm) fun s₁ ⟨e₁, k₁, m₁⟩ => ?_
  refine WP.mono (andFlag_ok c (hs.of_rest k₁ (by decide)) hf) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  exact ⟨by rw [e₂, e₁, flagW, flagW, m₁], k₁.trans (k₂.mono (by simp)), by rw [← m₁]; exact O₂⟩

theorem checkLtP_writes (c : Cfg) (a : Nat) :
    writesOnly chkRegs (.block (Impl.Ecdh.Arm.Cfg.checkLtP c a)) = true := by
  simp [writesOnly, instrs, Impl.Ecdh.Arm.Cfg.checkLtP, Cfg.ltM, Cfg.ltDigit, Cfg.andFlag, mask16, half,
    dsts, dstOf, List.all_flatMap, -List.all_eq_true] <;> simp

/-- The distance from `E` to `QY`, `24 n` bytes, an immediate. -/
theorem encQY (c : Cfg) (hn : c.n < 10) : encodable (BitVec.ofNat 32 (c.sl Impl.Ecdh.Arm.QY - c.sl E)) = true := by
  have h : ∀ n < 10, encodable (BitVec.ofNat 32 (24 * n)) = true := by decide
  rw [show c.sl Impl.Ecdh.Arm.QY - c.sl E = 24 * c.n by rw [sl_eq, sl_eq]; simp only [Impl.Ecdh.Arm.QY, RR, E]; omega_arith]
  exact h _ hn

/-- The carry of the first `k` words of `[K + a] - [m]`, with `[K + a]` read through `r9`, the
working space plus `K` (as `ltK_ok`). -/
theorem ltKR_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {K a m : Nat}
    (h9 : s.gpr .r9 = s.gpr .r12 + BitVec.ofNat 32 K)
    (h6 : s.gpr .r6 = VG.Proof.X25519.Arm.mask16) (hc : (s.gpr .r3).toNat ≤ 1) :
    ∀ k, K + a + 4 * k ≤ size → a + 4 * k ≤ 4096 → m + 4 * k ≤ size →
    WP isa (.block ((List.range k).flatMap (Impl.Ecdh.Arm.Cfg.ltWordR a m))) s fun u =>
      (u.gpr .r3).toNat ≤ 1 ∧
      (∃ T, T < 2 ^ (32 * k) ∧ T + 2 ^ (32 * k) * (u.gpr .r3).toNat + val32 s.mem base m k + 1 =
        val32 s.mem base (K + a) k + 2 ^ (32 * k) + (s.gpr .r3).toNat) ∧
      Rest [.r3, .r4, .r5, .r7, .r8] s u ∧ u.mem = s.mem
  | 0, _, _, _ => WP.block_nil ⟨hc, ⟨0, by decide, by simp only [val32, Nat.mul_zero, Nat.pow_zero]; omega_arith⟩,
      Rest.refl _ _, rfl⟩
  | k + 1, ha, ha', hm => by
    have hn := hs.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine VG.Proof.X25519.Arm.WP.append (ltKR_ok hs h9 h6 hc k (by omega_arith) (by omega_arith) (by omega_arith))
      fun s₁ ⟨C₁, ⟨T, hT, V₁⟩, K₁, m₁⟩ => ?_
    obtain hs₁ := hs.of_rest K₁ (by decide)
    obtain h9₁ : s₁.gpr .r9 = s₁.gpr .r12 + BitVec.ofNat 32 K := by
      rw [K₁.gpr _ (by decide), K₁.gpr _ (by decide)]; exact h9
    simp only [Impl.Ecdh.Arm.Cfg.ltWordR, List.cons_append, List.append_assoc]
    refine VG.Proof.X25519.Arm.wp_ldr (by omega_arith) (hs₁.ea_off h9₁ (d := a + 4 * k) (by omega_arith))
      (hs₁.read (d := K + (a + 4 * k)) (n := 4) (by omega_arith)) fun s₂ u₂ => ?_
    obtain hs₂ := hs₁.of_rest (u₂.rest (ws := [.r7]) (by simp)) (by decide)
    refine VG.Proof.X25519.Arm.wp_ldr (hs.off_lt (by omega_arith)) (hs₂.ea (by omega_arith))
      (hs₂.read (d := m + 4 * k) (n := 4) (by omega_arith)) fun s₃ u₃ => ?_
    obtain K₃ : Rest [.r3, .r4, .r5, .r7, .r8] s s₃ := K₁.trans ((u₂.rest (by simp)).trans (u₃.rest (by simp)))
    refine ltDigit_ok (j := 2 * k) (by rw [K₃.gpr _ (by decide)]; exact h6)
      (by rw [u₃.other _ (by decide), u₂.other _ (by decide)]; exact C₁) fun s₄ c₄ K₄ m₄ => ?_
    obtain h6₄ : s₄.gpr .r6 = VG.Proof.X25519.Arm.mask16 := by
      rw [K₄.gpr _ (by decide), K₃.gpr _ (by decide)]; exact h6
    obtain hwa : (s₂.gpr .r7).toNat = w32 s.mem base (K + a + 4 * k) := by rw [u₂.gpr, m₁, Nat.add_assoc]
    obtain hwm : (s₃.gpr .r8).toNat = w32 s.mem base (m + 4 * k) := by rw [u₃.gpr, u₂.mem, m₁]
    obtain r7₃ : s₃.gpr .r7 = s₂.gpr .r7 := u₃.other _ (by decide)
    obtain r3₃ : s₃.gpr .r3 = s₁.gpr .r3 := by rw [u₃.other _ (by decide), u₂.other _ (by decide)]
    rw [r7₃, hwa, hwm, r3₃, show 2 * k % 2 = 0 by omega_arith] at c₄
    obtain hd0 := hdig_lt (w32 s.mem base (K + a + 4 * k)) 0
    obtain hn0 := hdig_lt (w32 s.mem base (m + 4 * k)) 0
    refine ltDigit_ok (j := 2 * k + 1) h6₄ (by rw [c₄]; omega_arith) fun u c₅ K₅ m₅ => WP.block_nil ?_
    rw [K₄.gpr _ (by decide), K₄.gpr _ (by decide), r7₃, hwa, hwm, show (2 * k + 1) % 2 = 1 by omega_arith] at c₅
    obtain hd1 := hdig_lt (w32 s.mem base (K + a + 4 * k)) 1
    obtain hn1 := hdig_lt (w32 s.mem base (m + 4 * k)) 1
    obtain ea := word_digits (w32 s.mem base (K + a + 4 * k)) (BitVec.isLt _)
    obtain em := word_digits (w32 s.mem base (m + 4 * k)) (BitVec.isLt _)
    refine ⟨by rw [c₅]; omega_arith, ?_, K₃.trans ((K₄.mono (by simp)).trans (K₅.mono (by simp))),
      by rw [m₅, m₄, u₃.mem, u₂.mem, m₁]⟩
    generalize hdig (w32 s.mem base (K + a + 4 * k)) 0 = a0 at *
    generalize hdig (w32 s.mem base (K + a + 4 * k)) 1 = a1 at *
    generalize hdig (w32 s.mem base (m + 4 * k)) 0 = n0 at *
    generalize hdig (w32 s.mem base (m + 4 * k)) 1 = n1 at *
    generalize ex0 : a0 + (2 ^ 16 - 1 - n0) + (s₁.gpr .r3).toNat = x0 at c₄
    generalize ex1 : a1 + (2 ^ 16 - 1 - n1) + (s₄.gpr .r3).toNat = x1 at c₅
    obtain h0 : x0 % 2 ^ 16 + 2 ^ 16 * (s₄.gpr .r3).toNat = a0 + (2 ^ 16 - 1 - n0) + (s₁.gpr .r3).toNat := by
      rw [c₄, ex0]; omega_arith
    obtain h1 : x1 % 2 ^ 16 + 2 ^ 16 * (u.gpr .r3).toNat = a1 + (2 ^ 16 - 1 - n1) + (s₄.gpr .r3).toNat := by
      rw [c₅, ex1]; omega_arith
    obtain ⟨hlt, heq⟩ := lt_word_step (P := 2 ^ (32 * k)) hT (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      hn0 hn1 V₁ h0 h1
    refine ⟨_, by rw [show 32 * (k + 1) = 32 * k + 32 by omega_arith, Nat.pow_add]; exact hlt, ?_⟩
    rw [val32_append _ _ _ k 1, val32_append _ _ _ k 1, show 32 * (k + 1) = 32 * k + 32 by omega_arith, Nat.pow_add]
    simp only [val32, Nat.mul_zero, Nat.add_zero]
    rw [ea, em, Nat.mul_comm a1, Nat.mul_comm n1]
    exact heq

/-- `checkLtPR`: the flag `&=` the mask of `[K + E] < [MP]`, with `r9` the working space plus `K`
(as `ltM_ok`, then `andFlag_ok`). -/
theorem checkLtPR_ok (c : Cfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {K : Nat}
    (h9 : s.gpr .r9 = s.gpr .r12 + BitVec.ofNat 32 K)
    (ha : K + c.sl E + 8 * c.n ≤ size) (ha' : c.sl E + 8 * c.n ≤ 4096) (hm : c.sl MP + 8 * c.n ≤ size)
    (hf : c.sl FLAG + 4 ≤ size) :
    WP isa (.block (Impl.Ecdh.Arm.Cfg.checkLtPR c)) s fun s' =>
      flagW c base s' = flagW c base s &&&
        mask32 (wordsVal s.mem base (K + c.sl E) c.n < wordsVal s.mem base (c.sl MP) c.n) ∧
      Rest [.r3, .r4, .r5, .r6, .r7, .r8] s s' ∧ Outside base (c.sl FLAG) 4 s.mem s'.mem := by
  simp only [Impl.Ecdh.Arm.Cfg.checkLtPR, List.cons_append, List.nil_append, List.append_assoc]
  refine VG.Proof.X25519.Arm.wp_movw fun s₁ u₁ => ?_
  refine wp_mov (op2_imm (by decide)) fun s₂ u₂ => ?_
  obtain K₂ : Rest [.r3, .r4, .r5, .r6, .r7, .r8] s s₂ := (u₁.rest (by simp)).trans (u₂.rest (by simp))
  obtain hs₂ := hs.of_rest K₂ (by decide)
  obtain c₂ : (s₂.gpr .r3).toNat = 1 := by rw [u₂.gpr]; rfl
  obtain h9₂ : s₂.gpr .r9 = s₂.gpr .r12 + BitVec.ofNat 32 K := by
    rw [K₂.gpr _ (by decide), K₂.gpr _ (by decide)]; exact h9
  refine VG.Proof.X25519.Arm.WP.append (ltKR_ok hs₂ h9₂ (a := c.sl E) (m := c.sl MP)
    (by rw [u₂.other _ (by decide), u₁.gpr]) (by omega_arith) (2 * c.n) (by omega_arith) (by omega_arith)
    (by omega_arith)) fun s₃ ⟨C₃, ⟨T, hT, V₃⟩, K₃, m₃⟩ => ?_
  obtain mem₂ : s₂.mem = s.mem := by rw [u₂.mem, u₁.mem]
  rw [c₂, mem₂] at V₃
  refine wp_dp (op2_imm (by decide)) fun s₄ u₄ => ?_
  obtain K₄ : Rest [.r3, .r4, .r5, .r6, .r7, .r8] s s₄ :=
    K₂.trans ((K₃.mono (by simp)).trans (u₄.rest (by simp)))
  obtain m₄ : s₄.mem = s.mem := by rw [u₄.mem, m₃, mem₂]
  obtain r5₄ : s₄.gpr .r5 =
      mask32 (wordsVal s.mem base (K + c.sl E) c.n < wordsVal s.mem base (c.sl MP) c.n) := by
    obtain hA := val32_lt s.mem base (K + c.sl E) (2 * c.n)
    obtain hN := val32_lt s.mem base (c.sl MP) (2 * c.n)
    rw [u₄.gpr, dpVal, wordsVal_eq_val32, wordsVal_eq_val32]
    generalize 2 ^ (32 * (2 * c.n)) = P at *
    obtain hr3 : s₃.gpr .r3 =
        if val32 s.mem base (K + c.sl E) (2 * c.n) < val32 s.mem base (c.sl MP) (2 * c.n) then 0 else 1 := by
      apply BitVec.eq_of_toNat_eq
      obtain h | h : (s₃.gpr .r3).toNat = 0 ∨ (s₃.gpr .r3).toNat = 1 := by omega_arith
      · rw [h, Nat.mul_zero] at V₃
        rw [h, ite_eq_left (by omega_arith)]; rfl
      · rw [h, Nat.mul_one] at V₃
        rw [h, ite_eq_right (by omega_arith)]; rfl
    rw [hr3]
    split <;> decide
  refine WP.mono (andFlag_ok c (hs.of_rest K₄ (by decide)) hf) fun s₅ ⟨e₅, k₅, O₅⟩ =>
    ⟨by rw [e₅, flagW, flagW, m₄, r5₄], K₄.trans (k₅.mono (by simp)), by rw [← m₄]; exact O₅⟩

theorem checkLtPR_writes (c : Cfg) : writesOnly chkRegs (.block (Impl.Ecdh.Arm.Cfg.checkLtPR c)) = true := by
  simp [writesOnly, instrs, Impl.Ecdh.Arm.Cfg.checkLtPR, Impl.Ecdh.Arm.Cfg.ltWordR, Cfg.ltDigit, Cfg.andFlag, mask16,
    half, dsts, dstOf, List.all_flatMap, -List.all_eq_true] <;> simp

/-- `checkLtPC off`: `r9` set to the working space plus `off`, and `checkLtPR`, called. -/
theorem checkLtPC_ok (c : Cfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {off : Nat}
    (henc : encodable (BitVec.ofNat 32 off) = true)
    (ha : off + c.sl E + 8 * c.n ≤ size) (ha' : c.sl E + 8 * c.n ≤ 4096) (hm : c.sl MP + 8 * c.n ≤ size)
    (hf : c.sl FLAG + 4 ≤ size) :
    WP isa (Impl.Ecdh.Arm.Cfg.checkLtPC c off) s fun s' =>
      flagW c base s' = flagW c base s &&&
        mask32 (wordsVal s.mem base (off + c.sl E) c.n < wordsVal s.mem base (c.sl MP) c.n) ∧
      Rest [.r0, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10] s s' ∧ Outside base (c.sl FLAG) 4 s.mem s'.mem := by
  refine WP.seq (wp_dp (op2_imm henc) fun s₀ u₀ => WP.block_nil ?_)
  obtain K₀ : Rest [.r9] s s₀ := u₀.rest (by simp)
  obtain hs₀ := hs.of_rest K₀ (by decide)
  obtain h9₀ : s₀.gpr .r9 = s₀.gpr .r12 + BitVec.ofNat 32 off := by
    rw [u₀.gpr, u₀.other _ (by decide)]; rfl
  obtain m₀ : s₀.mem = s.mem := u₀.mem
  refine wp_chkCall (checkLtPR_writes c) fun u R M =>
    WP.mono (checkLtPR_ok c (hs₀.of_rest R (by decide))
      (by rw [R.gpr _ (by decide), R.gpr _ (by decide)]; exact h9₀) ha ha' hm hf)
      fun t ⟨F, k, O⟩ t' k' m' hl => by
      obtain L : Rest [.r0, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .lr] s t' :=
        (K₀.mono (by simp)).trans ((R.mono (by simp)).trans ((k.mono (by simp)).trans (k'.mono (by simp))))
      refine ⟨?_, ⟨fun r hr => ?_, L.rd, L.wr, L.sp⟩, by rw [m', ← m₀, ← M]; exact O⟩
      · simp only [flagW] at F ⊢
        rw [m', F, M, m₀]
      · by_cases hlr : r = .lr
        · subst hlr; exact hl.trans (u₀.other _ (by decide))
        · exact L.gpr r (by revert hr hlr; cases r <;> decide)

/-! ## Zero -/

theorem mask_not (P : Prop) [Decidable P] : (0 : BitVec 32) - mask32 P - 1 = mask32 ¬P := by
  by_cases h : P <;> simp only [mask32, h, not_true, not_false_eq_true, ite_true, ite_false] <;> decide

/-- `checkZero a`: the flag `&=` the mask of `[a] = 0`. -/
theorem checkZero_ok (c : Cfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {a : Nat}
    (hn : 0 < c.n) (ha : a + 8 * c.n ≤ size) (hf : c.sl FLAG + 4 ≤ size) :
    WP isa (.block (Impl.Ecdh.Arm.Cfg.checkZero c a)) s fun s' =>
      flagW c base s' = flagW c base s &&& mask32 (wordsVal s.mem base a c.n = 0) ∧
      Rest [.r4, .r5] s s' ∧ Outside base (c.sl FLAG) 4 s.mem s'.mem := by
  rw [Impl.Ecdh.Arm.Cfg.checkZero, List.append_assoc]
  refine VG.Proof.X25519.Arm.WP.append (nonzero_ok c hs hn ha) fun s₁ ⟨e₁, k₁, m₁⟩ => ?_
  simp only [List.cons_append, List.nil_append]
  refine wp_mov (op2_imm (by decide)) fun s₂ u₂ => ?_
  refine wp_dp (op2_reg _ _) fun s₃ u₃ => ?_
  refine wp_dp (op2_imm (by decide)) fun s₄ u₄ => ?_
  obtain k₄ : Rest [.r4, .r5] s s₄ :=
    k₁.trans ((u₂.rest (by simp)).trans ((u₃.rest (by simp)).trans (u₄.rest (by simp))))
  obtain m₄ : s₄.mem = s.mem := by rw [u₄.mem, u₃.mem, u₂.mem, m₁]
  refine WP.mono (andFlag_ok c (hs.of_rest k₄ (by decide)) hf) fun s₅ ⟨e₅, k₅, O₅⟩ =>
    ⟨?_, k₄.trans (k₅.mono (by simp)), by rw [← m₄]; exact O₅⟩
  obtain r₄ : s₄.gpr .r5 = mask32 (wordsVal s.mem base a c.n = 0) := by
    rw [u₄.gpr, u₃.gpr, u₂.gpr, u₂.other _ (by decide), e₁]
    simp only [dpVal]
    rw [mask_not]
    simp only [ne_eq, Decidable.not_not]
  rw [e₅, flagW, flagW, m₄, r₄]

/-! ## The first byte -/

/-- `-(((b ^ 4) - 1) >>> 31)` is the mask of `b = 4`, for a byte `b`. -/
theorem lead_mask (b : BitVec 8) :
    (0 : BitVec 32) - ((b.setWidth 32 ^^^ 4) - 1) >>> 31 = mask32 (b = 4) := by
  revert b; decide +kernel

/-- `checkLead q`: the flag `&=` the mask of the byte `q` points to being `04`. -/
theorem checkLead_ok (c : Cfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {q : Reg}
    (hin : InRegions (s.rd ++ s.wr) (State.addr (s.gpr q)) 1) (hf : c.sl FLAG + 4 ≤ size) :
    WP isa (.block (Impl.Ecdh.Arm.Cfg.checkLead c q)) s fun s' =>
      flagW c base s' = flagW c base s &&& mask32 (s.mem (State.addr (s.gpr q)) = 4) ∧
      Rest [.r4, .r5] s s' ∧ Outside base (c.sl FLAG) 4 s.mem s'.mem := by
  simp only [Impl.Ecdh.Arm.Cfg.checkLead, List.cons_append, List.nil_append]
  refine wp_ldrb (by decide) (congrArg State.addr (BitVec.add_zero _)) hin fun s₁ u₁ => ?_
  refine wp_dp (op2_imm (by decide)) fun s₂ u₂ => ?_
  refine wp_dp (op2_imm (by decide)) fun s₃ u₃ => ?_
  refine wp_mov (op2_lsr (by decide)) fun s₄ u₄ => ?_
  refine wp_mov (op2_imm (by decide)) fun s₅ u₅ => ?_
  refine wp_dp (op2_reg _ _) fun s₆ u₆ => ?_
  obtain k₆ : Rest [.r4, .r5] s s₆ := (u₁.rest (by simp)).trans ((u₂.rest (by simp)).trans ((u₃.rest (by simp)).trans
    ((u₄.rest (by simp)).trans ((u₅.rest (by simp)).trans (u₆.rest (by simp))))))
  obtain m₆ : s₆.mem = s.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  refine WP.mono (andFlag_ok c (hs.of_rest k₆ (by decide)) hf) fun s₇ ⟨e₇, k₇, O₇⟩ =>
    ⟨?_, k₆.trans (k₇.mono (by simp)), by rw [← m₆]; exact O₇⟩
  obtain r₆ : s₆.gpr .r5 = mask32 (s.mem (State.addr (s.gpr q)) = 4) := by
    rw [u₆.gpr, u₅.gpr, u₅.other _ (by decide), u₄.gpr, u₃.gpr, u₂.gpr, u₁.gpr]
    simp only [dpVal]
    exact lead_mask _
  rw [e₇, flagW, flagW, m₆, r₆]

/-!
## Reading the peer's key

`peerAt q` stores `R² mod p` and `b R mod p`, reads the `x` and `y` of the
key `q` points to into their slots (through `r6`, from its byte 1), and ands
into the flag the masks of the peer's first byte being `04`, `x < p` and
`y < p` (`peer_ok`). It writes only those slots and the flag, in the working
space, which the peer's key is apart from.
-/

variable {c : Cfg}

open VG.Impl.Ecdh.Arm (QY R2P BP)

theorem peer_eq (c : Cfg) (q : Reg) : Impl.Ecdh.Arm.Cfg.peerLoad c q =
    setConst c.n (c.sl R2P) (c.R * c.R % c.C.p) ++ (setConst c.n (c.sl BP) (c.mont c.C.b) ++
    (.dp .add .r6 q (.imm 1) :: (loadBytes c.C.len c.n (c.sl E) .r6 ++
    (.dp .add .r6 .r6 (.imm (BitVec.ofNat 32 c.C.len)) :: (loadBytes c.C.len c.n (c.sl QY) .r6 ++
    Impl.Ecdh.Arm.Cfg.checkLead c q))))) := by
  simp only [Impl.Ecdh.Arm.Cfg.peerLoad, Impl.Ecdh.Arm.Cfg.consts, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc, List.cons_append, List.nil_append]

/-- A slot apart from the one an operation wrote keeps its number. -/
theorem sv_out {base : Addr} {m m' : Mem} {j : Nat} (h : Outside base (c.sl j) (8 * c.n) m m')
    (h7 : c.n < 10) (hn : base.toNat + size ≤ 2 ^ 32) {i : Nat} (hi : i < 45) (hij : i ≠ j) :
    wordsVal m' base (c.sl i) c.n = wordsVal m base (c.sl i) c.n := by
  have := sl_le c h7 hi
  exact h.wordsVal (sl_apart c hij) (by omega_arith)

/-- The constants, the key's `x` and `y`, and the checks of its first byte,
`x` and `y`, for a key that `q` points to. -/
theorem peer_ok (hc : CfgOk c) {base : Addr} {s : State} (hs : Scr s base size) {q : Reg}
    (hq4 : q ≠ .r4) (hq6 : q ≠ .r6) (hqfit : (s.gpr q).toNat + (1 + 2 * c.C.len) ≤ 2 ^ 32)
    (hin : (⟨State.addr (s.gpr q), 1 + 2 * c.C.len⟩ : Region) ∈ s.rd ++ s.wr)
    (hd : Region.Disjoint ⟨State.addr (s.gpr q), 1 + 2 * c.C.len⟩ ⟨base, size⟩) (hmp : sv c base s MP = c.C.p) :
    WP isa (Impl.Ecdh.Arm.Cfg.peerAt c q) s fun s' =>
      Scr s' base size ∧ Rest [.r0, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10] s s' ∧
      Unch base (slW c [R2P, BP, E, QY] ++ [(c.sl FLAG, 4)]) s.mem s'.mem ∧
      sv c base s' R2P = c.R * c.R % c.C.p ∧ sv c base s' BP = c.mont c.C.b ∧
      sv c base s' E = ofBytes (Spec.Ecdsa.bytesAt s.mem (State.addr (s.gpr q) + BitVec.ofNat 64 1) c.C.len) ∧
      sv c base s' QY =
        ofBytes (Spec.Ecdsa.bytesAt s.mem (State.addr (s.gpr q) + BitVec.ofNat 64 (1 + c.C.len)) c.C.len) ∧
      flagW c base s' = flagW c base s &&& mask32 (s.mem (State.addr (s.gpr q)) = 4) &&&
        mask32 (sv c base s' E < c.C.p) &&& mask32 (sv c base s' QY < c.C.p) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have hpl := hc.p_lt
  have hp3 := hc.p_ge
  have hl8 := hc.len8
  have hlhi := hc.len_hi
  obtain hF : c.sl FLAG + 4 ≤ size := by have := sl_le c h7 (i := FLAG) (by decide); omega_arith
  obtain hR2 := sl_le c h7 (i := R2P) (by decide)
  obtain hB := sl_le c h7 (i := BP) (by decide)
  obtain hY := sl_le c h7 (i := QY) (by decide)
  obtain hE := sl_le c h7 (i := E) (by decide)
  obtain hM := sl_le c h7 (i := MP) (by decide)
  obtain hq : q ∉ [Reg.r4, .r6] := by simp [hq4, hq6]
  generalize hq32 : s.gpr q = q32 at hqfit hin hd ⊢
  generalize hq64 : State.addr q32 = qa at hin hd ⊢
  rw [Impl.Ecdh.Arm.Cfg.peerAt, peer_eq]
  refine WP.seq ?_
  -- The constants.
  refine VG.Proof.X25519.Arm.WP.append (setConst_ok hs hR2 (show c.R * c.R % c.C.p < 2 ^ (64 * c.n) from
    Nat.lt_trans (Nat.mod_lt _ (by omega_arith)) hpl)) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_rest k₁ (by decide)
  refine VG.Proof.X25519.Arm.WP.append (setConst_ok hs₁ hB (show c.mont c.C.b < 2 ^ (64 * c.n) from
    Nat.lt_trans (Nat.mod_lt _ (by omega_arith)) hpl)) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_rest k₂ (by decide)
  obtain W₂ : Outside base 0 size s.mem s₂.mem :=
    (O₁.mono (Nat.zero_le _) (by omega_arith)).trans (O₂.mono (Nat.zero_le _) (by omega_arith))
  obtain K₂ : Rest [.r4] s s₂ := k₁.trans k₂
  -- `peer + 1`
  refine wp_dp (op2_imm (by decide)) fun s₃ u₃ => ?_
  obtain K₃ : Rest [.r4, .r6] s s₃ := (K₂.mono (by simp)).trans (u₃.rest (by simp))
  obtain hs₃ := hs.of_rest K₃ (by decide)
  have hm₃ : s₃.mem = s₂.mem := u₃.mem
  obtain hrw₃ : s₃.rd ++ s₃.wr = s.rd ++ s.wr := by rw [K₃.rd, K₃.wr]
  obtain hb₃ : s₃.gpr .r6 = q32 + BitVec.ofNat 32 1 := by
    rw [u₃.gpr, K₂.gpr _ (by simp [hq4]), hq32]; rfl
  obtain ha₃ : State.addr (s₃.gpr .r6) = qa + BitVec.ofNat 64 1 := by
    rw [hb₃, ← hq64]; exact ea (by omega_arith)
  obtain ht₃ : (s₃.gpr .r6).toNat = q32.toNat + 1 := by
    rw [hb₃, toNat_add_lt (by rw [toNat_imm (by decide)]; omega_arith), toNat_imm (by decide)]
  -- `x`
  refine VG.Proof.X25519.Arm.WP.append (loadBytes_ok hs₃ (src := .r6) (by decide) hE (by omega_arith) (by omega_arith) hlhi
    (fun e he => ⟨_, by rw [hrw₃]; exact hin, by
      rw [ha₃, Offset.add_add]; exact Offset.contains_base qa (by omega_arith) (by omega_arith)⟩)
    (by rw [ha₃]; exact (hd.sub_left (Offset.sub_base qa (by omega_arith))).sub_right (Offset.sub_base base hE)))
    fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  rw [ha₃, hm₃] at e₄
  rw [hm₃] at O₄
  obtain hs₄ := hs₃.of_rest k₄ (by decide)
  -- `peer + 1 + len`
  refine wp_dp (op2_imm (encLen hc)) fun s₅ u₅ => ?_
  obtain K₅ : Rest [.r4, .r6] s s₅ := (K₃.trans (k₄.mono (by simp))).trans (u₅.rest (by simp))
  obtain hs₅ := hs.of_rest K₅ (by decide)
  obtain hrw₅ : s₅.rd ++ s₅.wr = s.rd ++ s.wr := by rw [K₅.rd, K₅.wr]
  obtain hb₅ : s₅.gpr .r6 = q32 + BitVec.ofNat 32 (1 + c.C.len) := by
    rw [u₅.gpr, k₄.gpr _ (by decide), hb₃]
    exact Offset.add_add _ _ _
  obtain ha₅ : State.addr (s₅.gpr .r6) = qa + BitVec.ofNat 64 (1 + c.C.len) := by
    rw [hb₅, ← hq64]; exact ea (by omega_arith)
  obtain ht₅ : (s₅.gpr .r6).toNat = q32.toNat + (1 + c.C.len) := by
    rw [hb₅, toNat_add_lt (by rw [toNat_imm (by omega_arith)]; omega_arith), toNat_imm (by omega_arith)]
  -- `y`
  refine VG.Proof.X25519.Arm.WP.append (loadBytes_ok hs₅ (src := .r6) (by decide) hY (by omega_arith) (by omega_arith) hlhi
    (fun e he => ⟨_, by rw [hrw₅]; exact hin, by
      rw [ha₅, Offset.add_add]; exact Offset.contains_base qa (by omega_arith) (by omega_arith)⟩)
    (by rw [ha₅]; exact (hd.sub_left (Offset.sub_base qa (by omega_arith))).sub_right (Offset.sub_base base hY)))
    fun s₆ ⟨e₆, k₆, O₆⟩ => ?_
  rw [ha₅, u₅.mem] at e₆
  rw [u₅.mem] at O₆
  obtain K₆ : Rest [.r4, .r6] s s₆ := K₅.trans (k₆.mono (by simp))
  obtain hs₆ := hs.of_rest K₆ (by decide)
  obtain W₆ : Outside base 0 size s.mem s₆.mem :=
    ((W₂.trans (O₄.mono (Nat.zero_le _) (by omega_arith))).trans (O₆.mono (Nat.zero_le _) (by omega_arith)))
  obtain hrw₆ : s₆.rd ++ s₆.wr = s.rd ++ s.wr := by rw [K₆.rd, K₆.wr]
  obtain hq₆ : State.addr (s₆.gpr q) = qa := by rw [K₆.gpr _ hq, hq32, hq64]
  -- the first byte
  refine WP.mono (checkLead_ok c hs₆ (q := q)
    ⟨_, by rw [hrw₆]; exact hin, by
      have := Offset.contains_base qa (d := 0) (n := 1) (k := 1 + 2 * c.C.len) (by omega_arith) (by omega_arith)
      rw [BitVec.add_zero] at this; rw [hq₆]; exact this⟩ hF) fun s₇ ⟨f₇, k₇, O₇⟩ => ?_
  rw [hq₆] at f₇
  obtain hs₇ := hs₆.of_rest k₇ (by decide)
  -- `x < p`
  obtain hE4 : c.sl E + 8 * c.n ≤ 4096 := by have := hs.small; omega_arith
  refine WP.seq (WP.mono (checkLtPC_ok c hs₇ (off := 0) (by decide) (by omega_arith) hE4 hM hF)
    fun s₈ ⟨f₈, k₈, O₈⟩ => ?_)
  rw [Nat.zero_add] at f₈
  obtain hs₈ := hs₇.of_rest k₈ (by decide)
  -- `y < p`
  obtain hQE : c.sl QY - c.sl E + c.sl E = c.sl QY := by
    have := sl_lt c (i := E) (j := QY) (by decide); omega_arith
  refine WP.mono (checkLtPC_ok c hs₈ (off := c.sl QY - c.sl E) (encQY c h7) (by rw [hQE]; omega_arith) hE4 hM hF)
    fun s₉ ⟨f₉, k₉, O₉⟩ => ?_
  rw [hQE] at f₉
  -- The slots.
  obtain v₆ : ∀ {i}, i < 45 → i ≠ R2P → i ≠ BP → i ≠ E → i ≠ QY →
      wordsVal s₆.mem base (c.sl i) c.n = wordsVal s.mem base (c.sl i) c.n :=
    fun hi h₁ h₂ h₃ h₄ => by
      rw [sv_out O₆ h7 hn hi h₄, sv_out O₄ h7 hn hi h₃, sv_out O₂ h7 hn hi h₂, sv_out O₁ h7 hn hi h₁]
  obtain v₉ : ∀ {i}, i < 45 → i ≠ FLAG →
      wordsVal s₉.mem base (c.sl i) c.n = wordsVal s₆.mem base (c.sl i) c.n := fun hi hf =>
    ((sv_flag O₉ h0 h7 hn hi hf).trans (sv_flag O₈ h0 h7 hn hi hf)).trans (sv_flag O₇ h0 h7 hn hi hf)
  obtain flag₆ : flagW c base s₆ = flagW c base s := by
    obtain hap : ∀ {j}, j < 45 → j ≠ FLAG → c.sl FLAG + 4 ≤ c.sl j ∨ c.sl j + 8 * c.n ≤ c.sl FLAG :=
      fun hj hjf => by have := sl_apart c (Ne.symm hjf) (i := FLAG); omega_arith
    rw [flagW, flagW, BitVec.eq_of_toNat_eq (O₆.w32 (hap (j := QY) (by decide) (by decide)) (by omega_arith)),
      BitVec.eq_of_toNat_eq (O₄.w32 (hap (j := E) (by decide) (by decide)) (by omega_arith)),
      BitVec.eq_of_toNat_eq (O₂.w32 (hap (j := BP) (by decide) (by decide)) (by omega_arith)),
      BitVec.eq_of_toNat_eq (O₁.w32 (hap (j := R2P) (by decide) (by decide)) (by omega_arith))]
  obtain mp₆ : wordsVal s₆.mem base (c.sl MP) c.n = c.C.p :=
    (v₆ (i := MP) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmp
  obtain xE : sv c base s₉ E = ofBytes (Spec.Ecdsa.bytesAt s.mem (qa + BitVec.ofNat 64 1) c.C.len) := by
    show wordsVal s₉.mem _ _ _ = _
    rw [v₉ (i := E) (by decide) (by decide), sv_out O₆ h7 hn (by decide) (by decide), e₄]
    exact congrArg Spec.Weierstrass.ofBytes (bytesAt_keep W₂ ((hd.sub_left (Offset.sub_base qa (by omega_arith))))
      (by omega_arith) (by omega_arith))
  obtain yQ : sv c base s₉ QY =
      ofBytes (Spec.Ecdsa.bytesAt s.mem (qa + BitVec.ofNat 64 (1 + c.C.len)) c.C.len) := by
    show wordsVal s₉.mem _ _ _ = _
    rw [v₉ (i := QY) (by decide) (by decide), e₆]
    exact congrArg Spec.Weierstrass.ofBytes (bytesAt_keep (W₂.trans (O₄.mono (Nat.zero_le _) (by omega_arith)))
      (hd.sub_left (Offset.sub_base qa (by omega_arith))) (by omega_arith) (by omega_arith))
  refine ⟨hs₈.of_rest k₉ (by decide), ?_, ?_, ?_, ?_, xE, yQ, ?_⟩
  · exact ((K₆.mono (by simp)).trans (k₇.mono (by simp))).trans (k₈.trans k₉)
  · have U := (((((O₁.unch.trans O₂.unch).trans O₄.unch).trans O₆.unch).trans O₇.unch).trans
      O₈.unch).trans O₉.unch
    refine U.mono fun w hw => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.map_cons, List.map_nil, slW] at hw ⊢
    grind
  · show wordsVal s₉.mem _ _ _ = _
    rw [v₉ (i := R2P) (by decide) (by decide), sv_out O₆ h7 hn (by decide) (by decide),
      sv_out O₄ h7 hn (by decide) (by decide), sv_out O₂ h7 hn (by decide) (by decide), e₁]
  · show wordsVal s₉.mem _ _ _ = _
    rw [v₉ (i := BP) (by decide) (by decide), sv_out O₆ h7 hn (by decide) (by decide),
      sv_out O₄ h7 hn (by decide) (by decide), e₂]
  · have mp₇ : wordsVal s₇.mem base (c.sl MP) c.n = c.C.p := by
      rw [sv_flag O₇ h0 h7 hn (i := MP) (by decide) (by decide)]; exact mp₆
    obtain mp₈ : wordsVal s₈.mem base (c.sl MP) c.n = c.C.p := by
      rw [sv_flag O₈ h0 h7 hn (i := MP) (by decide) (by decide)]; exact mp₇
    obtain e₇ : wordsVal s₇.mem base (c.sl E) c.n = sv c base s₉ E :=
      (((sv_flag O₉ h0 h7 hn (i := E) (by decide) (by decide)).trans
        (sv_flag O₈ h0 h7 hn (i := E) (by decide) (by decide)))).symm
    obtain y₈ : wordsVal s₈.mem base (c.sl QY) c.n = sv c base s₉ QY :=
      (sv_flag O₉ h0 h7 hn (i := QY) (by decide) (by decide)).symm
    obtain lead₆ : s₆.mem qa = s.mem qa := by
      have := keep_of_disjoint' W₆ hd (by omega_arith) (i := 0) (by omega_arith) (by omega_arith)
      rwa [BitVec.add_zero] at this
    rw [f₉, f₈, f₇, flag₆, lead₆, e₇, mp₇, y₈, mp₈]

end VG.Proof.Ecdh.Arm
