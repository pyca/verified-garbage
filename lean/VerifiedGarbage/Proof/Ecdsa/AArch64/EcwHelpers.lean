module

public import VerifiedGarbage.Proof.Ecdsa.AArch64.EcwCopy
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec

/-!
# The window functions' bodies

`vg_ecw_dbl` (`dblB_ok`: `T = R`), `vg_ecw_set_o` (`setOB_ok`: `R` = entry 0),
`vg_ecw_store` (`storeB_ok`: entry `16 - x19` = `R`), `vg_ecw_init` and
`vg_ecw_select`, each from `x0 = base` and `x3 = n`: what they leave, byte by
byte, at the slots (`64 + 8 n i`) and the table (`tbN n`, an entry every
`16 (pcs n)` bytes).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.Ecw

open VG VG.AArch64 VG.Impl.Ecdsa.Verify.AArch64.GeneralMul VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Proof.Ed25519.AArch64 (read_x)

/-- The working space's size. -/
abbrev wsz : Nat := 8192

/-- `n` words, `n` one of the curves'. -/
abbrev NOk (n : Nat) : Prop := n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8

theorem NOk.le {n : Nat} (h : NOk n) : n ≤ 8 := by rcases h with h | h | h | h <;> omega
theorem NOk.pos {n : Nat} (h : NOk n) : 1 ≤ n := by rcases h with h | h | h | h <;> omega

/-- The registers the functions change. -/
abbrev hClob : List Reg := [.x1, .x2, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

theorem keep_of_vkeep {gs : List Reg} {s t : State} (k : VKeep gs [] s t) (hg : ∀ r ∈ gs, r ∈ hClob) :
    EKeep hClob [.v0] s t :=
  ⟨fun r hr => k.gpr r fun h => hr (hg r h), k.rd, k.wr, k.sp, fun r _ => k.v r List.not_mem_nil⟩

/-- `T = R`: `16 (pcs n)` bytes from `RX`'s slot to `TX`'s. -/
theorem dblB_ok {s : State} {base : Addr} (hs : Scr s base wsz) {n : Nat} (hn : NOk n)
    (h3 : s.gpr .x3 = BitVec.ofNat 64 n) :
    WP isa dblB s fun t => Cpd base (64 + 8 * n * TX) (64 + 8 * n * RX) (16 * pcs n) s.mem t.mem ∧
      Unch base [(64 + 8 * n * TX, 16 * pcs n)] s.mem t.mem ∧ EKeep hClob [.v0] s t := by
  have h8 := hn.le
  have h1 := hn.pos
  rw [dblB]
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (nqS_ok h3 h8) fun s₁ ⟨e10, _, k₁⟩ => ?_
  refine WP.mono (slotA_ok (by rw [k₁.gpr _ (by decide)]; exact hs.x0) (by rw [k₁.gpr _ (by decide)]; exact h3) h8
    (base := base) (d := .x5) (i := TX) (by decide) (by decide)) fun s₂ ⟨e5, k₂⟩ => ?_
  refine WP.mono (slotA_ok (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact hs.x0)
    (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact h3) h8
    (base := base) (d := .x6) (i := RX) (by decide) (by decide)) fun s₃ ⟨e6, k₃⟩ => ?_
  have m₃ : s₃.mem = s.mem := by rw [k₃.mem, k₂.mem, k₁.mem]
  have K₃ : EKeep hClob [.v0] s s₃ :=
    ((keep_of_vkeep k₁ (by decide)).trans (keep_of_vkeep k₂ (by decide))).trans (keep_of_vkeep k₃ (by decide))
  have hs₃ : Scr s₃ base wsz := K₃.scr hs (by decide)
  refine WP.mono (cp_ok hs₃ (d := 64 + 8 * n * TX) (a := 64 + 8 * n * RX) (cnt := pcs n)
    (by rw [k₃.gpr _ (by decide)]; exact e5) e6
    (by rw [k₃.gpr _ (by decide), k₂.gpr _ (by decide)]; exact e10)
    (by decide) (by decide) (by decide) (by simp only [pcs]; omega)
    (by simp only [pcs, TX, wsz]; omega) (by simp only [pcs, RX, wsz]; omega)
    (by simp only [pcs, TX, RX]; omega)) fun t ⟨C, U, K⟩ => ?_
  rw [m₃] at C U
  exact ⟨C, U, K₃.trans (K.mono (by decide) (fun _ h => h))⟩

/-- `R` = entry 0: `16 (pcs n)` bytes from the table to `RX`'s slot. -/
theorem setOB_ok {s : State} {base : Addr} (hs : Scr s base wsz) {n : Nat} (hn : NOk n)
    (h3 : s.gpr .x3 = BitVec.ofNat 64 n) :
    WP isa setOB s fun t => Cpd base (64 + 8 * n * RX) (tbN n) (16 * pcs n) s.mem t.mem ∧
      Unch base [(64 + 8 * n * RX, 16 * pcs n)] s.mem t.mem ∧ EKeep hClob [.v0] s t := by
  have h8 := hn.le
  have h1 := hn.pos
  rw [setOB]
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (nqS_ok h3 h8) fun s₁ ⟨e10, _, k₁⟩ => ?_
  refine WP.mono (tbA_ok (base := base) (by rw [k₁.gpr _ (by decide)]; exact hs.x0) (by rw [k₁.gpr _ (by decide)]; exact h3) h8)
    fun s₂ ⟨e13, k₂⟩ => ?_
  refine WP.mono (slotA_ok (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact hs.x0)
    (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact h3) h8
    (base := base) (d := .x6) (i := RX) (by decide) (by decide)) fun s₃ ⟨e6, k₃⟩ => ?_
  have m₃ : s₃.mem = s.mem := by rw [k₃.mem, k₂.mem, k₁.mem]
  have K₃ : EKeep hClob [.v0] s s₃ :=
    ((keep_of_vkeep k₁ (by decide)).trans (keep_of_vkeep k₂ (by decide))).trans (keep_of_vkeep k₃ (by decide))
  have hs₃ : Scr s₃ base wsz := K₃.scr hs (by decide)
  refine WP.mono (cp_ok hs₃ (d := 64 + 8 * n * RX) (a := tbN n) (cnt := pcs n)
    e6 (by rw [k₃.gpr _ (by decide)]; exact e13)
    (by rw [k₃.gpr _ (by decide), k₂.gpr _ (by decide)]; exact e10)
    (by decide) (by decide) (by decide) (by simp only [pcs]; omega)
    (by simp only [pcs, RX, wsz]; omega) (by simp only [pcs, tbN, wsz]; omega)
    (by simp only [pcs, tbN, RX]; omega)) fun t ⟨C, U, K⟩ => ?_
  rw [m₃] at C U
  exact ⟨C, U, K₃.trans (K.mono (by decide) (fun _ h => h))⟩

/-- The table's entry `m`. -/
abbrev ent (n m : Nat) : Nat := tbN n + 16 * pcs n * m

/-- `x5 = 16 - j`, times the stride, added to the table's address. -/
theorem storeIdx_ok {s : State} {base : Addr} {n j : Nat} (hn : n ≤ 8) (hj : j ≤ 16)
    (h19 : s.gpr .x19 = BitVec.ofNat 64 j) (h12 : s.gpr .x12 = BitVec.ofNat 64 (16 * pcs n))
    (h13 : s.gpr .x13 = off base (tbN n)) :
    WP isa (.block [.movz .x .x5 16 0, .sub .x .x5 .x5 .x19, .mul .x .x5 .x5 .x12, .add .x .x13 .x13 .x5]) s
      fun t => t.gpr .x13 = off base (ent n (16 - j)) ∧ VKeep [.x5, .x13] [] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show 16 * 0 < Size.x.bits by decide,
    ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  · rw [h19, h12, h13, off, off, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hp : pcs n ≤ 12 := by simp only [pcs]; omega
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, Size.bits, Nat.mul_zero, Nat.shiftLeft_zero, ent, tbN]
    have e1 : (2 ^ 64 - j % 2 ^ 64 + BitVec.toNat (16 : BitVec 16) % 2 ^ 64 % 2 ^ 64) % 2 ^ 64 = 16 - j := by
      rw [show BitVec.toNat (16 : BitVec 16) = 16 from rfl]; omega
    have a2 : 16 * pcs n % 2 ^ 64 = 16 * pcs n := Nat.mod_eq_of_lt (by omega)
    have hprod : (16 - j) * (16 * pcs n) < 2 ^ 64 := by
      have : (16 - j) * (16 * pcs n) ≤ 16 * (16 * 12) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have a3 : (360 * n + 79) / 16 * 16 % 2 ^ 64 = (360 * n + 79) / 16 * 16 := Nat.mod_eq_of_lt (by omega)
    rw [e1, a2, Nat.mod_eq_of_lt hprod, a3, Nat.mul_comm (16 - j)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- Entry `16 - j` = `R`, for `x19 = j`, `2 ≤ j ≤ 14`. -/
theorem storeB_ok {s : State} {base : Addr} (hs : Scr s base wsz) {n : Nat} (hn : NOk n)
    (h3 : s.gpr .x3 = BitVec.ofNat 64 n) {j : Nat} (hj1 : 1 ≤ j) (hj : j ≤ 16) (h19 : s.gpr .x19 = BitVec.ofNat 64 j) :
    WP isa storeB s fun t => Cpd base (ent n (16 - j)) (64 + 8 * n * RX) (16 * pcs n) s.mem t.mem ∧
      Unch base [(ent n (16 - j), 16 * pcs n)] s.mem t.mem ∧ EKeep hClob [.v0] s t := by
  have h8 := hn.le
  have h1 := hn.pos
  rw [storeB]
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (nqS_ok h3 h8) fun s₁ ⟨e10, e12, k₁⟩ => ?_
  refine WP.mono (tbA_ok (base := base) (by rw [k₁.gpr _ (by decide)]; exact hs.x0) (by rw [k₁.gpr _ (by decide)]; exact h3) h8)
    fun s₂ ⟨e13, k₂⟩ => ?_
  refine WP.mono (slotA_ok (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact hs.x0)
    (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact h3) h8
    (base := base) (d := .x6) (i := RX) (by decide) (by decide)) fun s₃ ⟨e6, k₃⟩ => ?_
  refine WP.mono (storeIdx_ok (base := base) h8 hj
    (by rw [k₃.gpr _ (by decide), k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact h19)
    (by rw [k₃.gpr _ (by decide), k₂.gpr _ (by decide)]; exact e12)
    (by rw [k₃.gpr _ (by decide)]; exact e13)) fun s₄ ⟨e13', k₄⟩ => ?_
  have m₄ : s₄.mem = s.mem := by rw [k₄.mem, k₃.mem, k₂.mem, k₁.mem]
  have K₄ : EKeep hClob [.v0] s s₄ :=
    (((keep_of_vkeep k₁ (by decide)).trans (keep_of_vkeep k₂ (by decide))).trans
      (keep_of_vkeep k₃ (by decide))).trans (keep_of_vkeep k₄ (by decide))
  have hs₄ : Scr s₄ base wsz := K₄.scr hs (by decide)
  have hp : pcs n ≤ 12 := by simp only [pcs]; omega
  refine WP.mono (cp_ok hs₄ (d := ent n (16 - j)) (a := 64 + 8 * n * RX) (cnt := pcs n)
    e13' (by rw [k₄.gpr _ (by decide)]; exact e6)
    (by rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide)]; exact e10)
    (by decide) (by decide) (by decide) (by simp only [pcs]; omega)
    (by
      have : 16 * pcs n * (16 - j) ≤ 16 * pcs n * 15 := Nat.mul_le_mul_left _ (by omega)
      simp only [ent, tbN, wsz] at this ⊢; omega)
    (by simp only [pcs, RX, wsz]; omega)
    (by simp only [ent, pcs, tbN, RX]; omega)) fun t ⟨C, U, K⟩ => ?_
  rw [m₄] at C U
  exact ⟨C, U, K₄.trans (K.mono (by decide) (fun _ h => h))⟩

end VG.Proof.Ecdsa.AArch64.Ecw
