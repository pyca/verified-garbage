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

/-- A copy of `cnt` pieces, at word level: `w ≤ 2 cnt` words copied, and the
words of a range apart from the destination kept. -/
theorem cpd_wv {base : Addr} {d a cnt : Nat} {m₀ m : Mem} (C : Cpd base d a (16 * cnt) m₀ m)
    {k w : Nat} (hk : 8 * k + 8 * w ≤ 16 * cnt) :
    VG.Proof.Mont.wordsVal m base (d + 8 * k) w = VG.Proof.Mont.wordsVal m₀ base (a + 8 * k) w :=
  C.wordsVal hk

theorem unch1_wv {base : Addr} {d L : Nat} {m₀ m : Mem} (U : Unch base [(d, L)] m₀ m) {o w : Nat}
    (ho : o + 8 * w ≤ d ∨ d + L ≤ o) (hw : o + 8 * w ≤ 2 ^ 64) :
    VG.Proof.Mont.wordsVal m base o w = VG.Proof.Mont.wordsVal m₀ base o w :=
  U.wordsVal (fun x hx => by rw [List.mem_singleton.mp hx]; exact ho) hw

/-- The registers of `init`'s first block. -/
theorem initA_ok {s : State} {n : Nat} (h3 : s.gpr .x3 = BitVec.ofNat 64 n) (hn : n ≤ 8) :
    WP isa (.block [.addImm .x .x11 .x3 1, .lsr .x .x11 .x11 1, .lsl .x .x14 .x3 3]) s fun t =>
      t.gpr .x11 = BitVec.ofNat 64 ((n + 1) / 2) ∧ t.gpr .x14 = BitVec.ofNat 64 (8 * n) ∧
      VKeep [.x11, .x14] [] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (1 : Nat) < 4096 by decide,
    show (1 : Nat) < Size.x.bits by decide, show (3 : Nat) < Size.x.bits by decide,
    ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  · rw [h3]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Size.bits,
      Nat.shiftRight_eq_div_pow]
    omega
  · rw [h3]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Size.bits, Nat.shiftLeft_eq]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- `x15 = x13 + x14`, `x16 = x15 + x14`. -/
theorem initB2_ok {s : State} {base : Addr} {e n : Nat} (h13 : s.gpr .x13 = off base e)
    (h14 : s.gpr .x14 = BitVec.ofNat 64 (8 * n)) :
    WP isa (.block [.add .x .x15 .x13 .x14, .add .x .x16 .x15 .x14]) s fun t =>
      t.gpr .x15 = off base (e + 8 * n) ∧ t.gpr .x16 = off base (e + 16 * n) ∧ VKeep [.x15, .x16] [] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
    ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  · rw [h13, h14, off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  · rw [h13, h14, off, off, BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat,
      show e + (8 * n + 8 * n) = e + 16 * n by omega]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- The three pointers to the next entry. -/
theorem initB3_ok {s : State} {base : Addr} {e n q : Nat} (h13 : s.gpr .x13 = off base e)
    (h15 : s.gpr .x15 = off base (e + 8 * n)) (h16 : s.gpr .x16 = off base (e + 16 * n))
    (h12 : s.gpr .x12 = BitVec.ofNat 64 q) :
    WP isa (.block [.add .x .x13 .x13 .x12, .add .x .x15 .x15 .x12, .add .x .x16 .x16 .x12]) s fun t =>
      t.gpr .x13 = off base (e + q) ∧ t.gpr .x15 = off base (e + q + 8 * n) ∧
      t.gpr .x16 = off base (e + q + 16 * n) ∧ VKeep [.x13, .x15, .x16] [] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
    ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  · rw [h13, h12, off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  · rw [h15, h12, off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show e + 8 * n + q = e + q + 8 * n by omega]
  · rw [h16, h12, off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show e + 16 * n + q = e + q + 16 * n by omega]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ite_false]

/-- Slot `i`'s offset. -/
abbrev so (n i : Nat) : Nat := 64 + 8 * n * i

/-- `init`: entry 0 = `(ZERO : ONEP : ZERO)`, entry 1 = `(RX : RY : ONEP)`, and
`T = R = (RX : RY : ONEP)`. -/
theorem initB_ok {s : State} {base : Addr} (hs : Scr s base wsz) {n : Nat} (hn : NOk n)
    (h3 : s.gpr .x3 = BitVec.ofNat 64 n) :
    WP isa initB s fun t =>
      VG.Proof.Mont.wordsVal t.mem base (ent n 0) n = VG.Proof.Mont.wordsVal s.mem base (so n ZERO) n ∧
      VG.Proof.Mont.wordsVal t.mem base (ent n 0 + 8 * n) n = VG.Proof.Mont.wordsVal s.mem base (so n ONEP) n ∧
      VG.Proof.Mont.wordsVal t.mem base (ent n 0 + 16 * n) n = VG.Proof.Mont.wordsVal s.mem base (so n ZERO) n ∧
      VG.Proof.Mont.wordsVal t.mem base (ent n 1) n = VG.Proof.Mont.wordsVal s.mem base (so n RX) n ∧
      VG.Proof.Mont.wordsVal t.mem base (ent n 1 + 8 * n) n = VG.Proof.Mont.wordsVal s.mem base (so n RY) n ∧
      VG.Proof.Mont.wordsVal t.mem base (ent n 1 + 16 * n) n = VG.Proof.Mont.wordsVal s.mem base (so n ONEP) n ∧
      VG.Proof.Mont.wordsVal t.mem base (so n TX) n = VG.Proof.Mont.wordsVal s.mem base (so n RX) n ∧
      VG.Proof.Mont.wordsVal t.mem base (so n TY) n = VG.Proof.Mont.wordsVal s.mem base (so n RY) n ∧
      VG.Proof.Mont.wordsVal t.mem base (so n TZ) n = VG.Proof.Mont.wordsVal s.mem base (so n ONEP) n ∧
      VG.Proof.Mont.wordsVal t.mem base (so n RX) n = VG.Proof.Mont.wordsVal s.mem base (so n RX) n ∧
      VG.Proof.Mont.wordsVal t.mem base (so n RY) n = VG.Proof.Mont.wordsVal s.mem base (so n RY) n ∧
      VG.Proof.Mont.wordsVal t.mem base (so n RZ) n = VG.Proof.Mont.wordsVal s.mem base (so n ONEP) n ∧
      Unch base [(ent n 0, 32 * pcs n), (so n TX, 16 * pcs n), (so n RX, 16 * pcs n)] s.mem t.mem ∧
      EKeep hClob [.v0] s t := by
  have h8 := hn.le
  have h1 := hn.pos
  have hnn : base.toNat + wsz ≤ 2 ^ 64 := hs.nowrap
  have hp : pcs n ≤ 12 := by simp only [pcs]; omega
  have hent0 : ent n 0 = tbN n := by simp only [ent, Nat.mul_zero, Nat.add_zero]
  rw [initB]
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff,
    WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (nqS_ok h3 h8) fun s₁ ⟨e10, e12, k₁⟩ => ?_
  have K₁ : EKeep hClob [.v0] s s₁ := keep_of_vkeep k₁ (by decide)
  refine WP.mono (tbA_ok (base := base) (by rw [K₁.gpr _ (by decide)]; exact hs.x0)
    (by rw [K₁.gpr _ (by decide)]; exact h3) h8) fun s₂ ⟨e13, k₂⟩ => ?_
  have K₂ : EKeep hClob [.v0] s s₂ := K₁.trans (keep_of_vkeep k₂ (by decide))
  refine WP.mono (initA_ok (by rw [K₂.gpr _ (by decide)]; exact h3) h8) fun s₃ ⟨e11, e14, k₃⟩ => ?_
  have K₃ : EKeep hClob [.v0] s s₃ := K₂.trans (keep_of_vkeep k₃ (by decide))
  refine WP.mono (slotA_ok (base := base) (d := .x5) (i := ZERO) (by rw [K₃.gpr _ (by decide)]; exact hs.x0)
    (by rw [K₃.gpr _ (by decide)]; exact h3) h8 (by decide) (by decide)) fun s₄ ⟨e5, k₄⟩ => ?_
  have K₄ : EKeep hClob [.v0] s s₄ := K₃.trans (keep_of_vkeep k₄ (by decide))
  refine WP.mono (slotA_ok (base := base) (d := .x6) (i := ONEP) (by rw [K₄.gpr _ (by decide)]; exact hs.x0)
    (by rw [K₄.gpr _ (by decide)]; exact h3) h8 (by decide) (by decide)) fun s₅ ⟨e6, k₅⟩ => ?_
  have K₅ : EKeep hClob [.v0] s s₅ := K₄.trans (keep_of_vkeep k₅ (by decide))
  refine WP.mono (slotA_ok (base := base) (d := .x7) (i := RX) (by rw [K₅.gpr _ (by decide)]; exact hs.x0)
    (by rw [K₅.gpr _ (by decide)]; exact h3) h8 (by decide) (by decide)) fun s₆ ⟨e7, k₆⟩ => ?_
  have K₆ : EKeep hClob [.v0] s s₆ := K₅.trans (keep_of_vkeep k₆ (by decide))
  refine WP.mono (slotA_ok (base := base) (d := .x8) (i := RY) (by rw [K₆.gpr _ (by decide)]; exact hs.x0)
    (by rw [K₆.gpr _ (by decide)]; exact h3) h8 (by decide) (by decide)) fun s₇ ⟨e8, k₇⟩ => ?_
  have K₇ : EKeep hClob [.v0] s s₇ := K₆.trans (keep_of_vkeep k₇ (by decide))
  refine WP.mono (initB2_ok (base := base) (e := ent n 0) (n := n)
    (by rw [k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (by decide), k₄.gpr _ (by decide),
      k₃.gpr _ (by decide), hent0]; exact e13)
    (by rw [k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (by decide), k₄.gpr _ (by decide)]; exact e14))
    fun s₈ ⟨e15, e16, k₈⟩ => ?_
  have K₈ : EKeep hClob [.v0] s s₈ := K₇.trans (keep_of_vkeep k₈ (by decide))
  have m₈ : s₈.mem = s.mem := by rw [k₈.mem, k₇.mem, k₆.mem, k₅.mem, k₄.mem, k₃.mem, k₂.mem, k₁.mem]
  -- The register values from here on (`cp` changes only `x1`, `x2`, `x4`, `v0`).
  have hs₈ : Scr s₈ base wsz := K₈.scr hs (by decide)
  have g : ∀ {u : State}, EKeep [.x1, .x2, .x4] [.v0] s₈ u → ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x4 → u.gpr r = s₈.gpr r :=
    fun k r h1 h2 h4 => k.gpr r (by simp [h1, h2, h4])
  have r13 : s₈.gpr .x13 = off base (ent n 0) := by
    rw [k₈.gpr _ (by decide), k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (by decide),
      k₄.gpr _ (by decide), k₃.gpr _ (by decide), hent0]; exact e13
  have r11 : s₈.gpr .x11 = BitVec.ofNat 64 ((n + 1) / 2) := by
    rw [k₈.gpr _ (by decide), k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (by decide),
      k₄.gpr _ (by decide)]; exact e11
  have r10 : s₈.gpr .x10 = BitVec.ofNat 64 (pcs n) := by
    rw [k₈.gpr _ (by decide), k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (by decide),
      k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide)]; exact e10
  have r12 : s₈.gpr .x12 = BitVec.ofNat 64 (16 * pcs n) := by
    rw [k₈.gpr _ (by decide), k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (by decide),
      k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide)]; exact e12
  have r5 : s₈.gpr .x5 = off base (so n ZERO) := by
    rw [k₈.gpr _ (by decide), k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (by decide)]; exact e5
  have r6 : s₈.gpr .x6 = off base (so n ONEP) := by
    rw [k₈.gpr _ (by decide), k₇.gpr _ (by decide), k₆.gpr _ (by decide)]; exact e6
  have r7 : s₈.gpr .x7 = off base (so n RX) := by
    rw [k₈.gpr _ (by decide), k₇.gpr _ (by decide)]; exact e7
  have r8 : s₈.gpr .x8 = off base (so n RY) := by rw [k₈.gpr _ (by decide)]; exact e8
  have hh : 1 ≤ (n + 1) / 2 := by omega
  have hP : 16 * pcs n = 16 * ((n + 1) / 2) + 16 * n := by simp only [pcs]; omega
  -- 1: entry 0's `X` = ZERO.
  refine WP.seq (WP.mono (cp_ok hs₈ (d := ent n 0) (a := so n ZERO) (cnt := (n + 1) / 2) r13 r5 r11
    (by decide) (by decide) (by decide) hh (by simp only [ent, tbN, wsz]; omega) (by simp only [so, ZERO, wsz]; omega)
    (by simp only [ent, tbN, so, ZERO]; omega)) fun u₁ ⟨C₁, U₁, k₁'⟩ => ?_)
  have hu₁ : Scr u₁ base wsz := k₁'.scr hs₈ (by decide)
  -- 2: entry 0's `Y` = ONEP.
  refine WP.seq (WP.mono (cp_ok hu₁ (d := ent n 0 + 8 * n) (a := so n ONEP) (cnt := (n + 1) / 2)
    (by rw [g k₁' _ (by decide) (by decide) (by decide)]; exact e15)
    (by rw [g k₁' _ (by decide) (by decide) (by decide)]; exact r6)
    (by rw [g k₁' _ (by decide) (by decide) (by decide)]; exact r11)
    (by decide) (by decide) (by decide) hh (by simp only [ent, tbN, wsz]; omega) (by simp only [so, ONEP, wsz]; omega)
    (by simp only [ent, tbN, so, ONEP]; omega)) fun u₂ ⟨C₂, U₂, k₂'⟩ => ?_)
  have hu₂ : Scr u₂ base wsz := k₂'.scr hu₁ (by decide)
  have k₁₂ : EKeep [.x1, .x2, .x4] [.v0] s₈ u₂ := k₁'.trans k₂'
  -- 3: entry 0's `Z` = ZERO.
  refine WP.seq (WP.mono (cp_ok hu₂ (d := ent n 0 + 16 * n) (a := so n ZERO) (cnt := (n + 1) / 2)
    (by rw [g k₁₂ _ (by decide) (by decide) (by decide)]; exact e16)
    (by rw [g k₁₂ _ (by decide) (by decide) (by decide)]; exact r5)
    (by rw [g k₁₂ _ (by decide) (by decide) (by decide)]; exact r11)
    (by decide) (by decide) (by decide) hh (by simp only [ent, tbN, wsz]; omega) (by simp only [so, ZERO, wsz]; omega)
    (by simp only [ent, tbN, so, ZERO]; omega)) fun u₃ ⟨C₃, U₃, k₃'⟩ => ?_)
  have hu₃ : Scr u₃ base wsz := k₃'.scr hu₂ (by decide)
  have k₁₃ : EKeep [.x1, .x2, .x4] [.v0] s₈ u₃ := k₁₂.trans k₃'
  -- The next entry.
  refine WP.seq (WP.mono (initB3_ok (base := base) (e := ent n 0) (n := n) (q := 16 * pcs n)
    (by rw [g k₁₃ _ (by decide) (by decide) (by decide)]; exact r13)
    (by rw [g k₁₃ _ (by decide) (by decide) (by decide)]; exact e15)
    (by rw [g k₁₃ _ (by decide) (by decide) (by decide)]; exact e16)
    (by rw [g k₁₃ _ (by decide) (by decide) (by decide)]; exact r12)) fun v₁ ⟨f13, f15, f16, j₁⟩ => ?_)
  have hv₁ : Scr v₁ base wsz := ⟨by rw [j₁.gpr _ (by decide)]; exact hu₃.x0, by rw [j₁.wr]; exact hu₃.wr, hu₃.nowrap, hu₃.enc⟩
  have e01 : ent n 0 + 16 * pcs n = ent n 1 := by simp only [ent]; omega
  rw [e01] at f13 f15 f16
  have gv : ∀ r, r ≠ .x13 → r ≠ .x15 → r ≠ .x16 → v₁.gpr r = u₃.gpr r := fun r a b c =>
    j₁.gpr r (by simp [a, b, c])
  -- 4: entry 1's `X` = RX.
  refine WP.seq (WP.mono (cp_ok hv₁ (d := ent n 1) (a := so n RX) (cnt := (n + 1) / 2) f13
    (by rw [gv _ (by decide) (by decide) (by decide), g k₁₃ _ (by decide) (by decide) (by decide)]; exact r7)
    (by rw [gv _ (by decide) (by decide) (by decide), g k₁₃ _ (by decide) (by decide) (by decide)]; exact r11)
    (by decide) (by decide) (by decide) hh (by simp only [ent, tbN, wsz]; omega) (by simp only [so, RX, wsz]; omega)
    (by simp only [ent, tbN, so, RX]; omega)) fun u₄ ⟨C₄, U₄, k₄'⟩ => ?_)
  have hu₄ : Scr u₄ base wsz := k₄'.scr hv₁ (by decide)
  have gw : ∀ {u : State}, EKeep [.x1, .x2, .x4] [.v0] v₁ u → ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x4 → u.gpr r = v₁.gpr r :=
    fun k r h1 h2 h4 => k.gpr r (by simp [h1, h2, h4])
  have r11' : v₁.gpr .x11 = BitVec.ofNat 64 ((n + 1) / 2) := by
    rw [gv _ (by decide) (by decide) (by decide), g k₁₃ _ (by decide) (by decide) (by decide)]; exact r11
  -- 5: entry 1's `Y` = RY.
  refine WP.seq (WP.mono (cp_ok hu₄ (d := ent n 1 + 8 * n) (a := so n RY) (cnt := (n + 1) / 2)
    (by rw [gw k₄' _ (by decide) (by decide) (by decide)]; exact f15)
    (by rw [gw k₄' _ (by decide) (by decide) (by decide), gv _ (by decide) (by decide) (by decide),
      g k₁₃ _ (by decide) (by decide) (by decide)]; exact r8)
    (by rw [gw k₄' _ (by decide) (by decide) (by decide)]; exact r11')
    (by decide) (by decide) (by decide) hh (by simp only [ent, tbN, wsz]; omega) (by simp only [so, RY, wsz]; omega)
    (by simp only [ent, tbN, so, RY]; omega)) fun u₅ ⟨C₅, U₅, k₅'⟩ => ?_)
  have hu₅ : Scr u₅ base wsz := k₅'.scr hu₄ (by decide)
  have k₄₅ : EKeep [.x1, .x2, .x4] [.v0] v₁ u₅ := k₄'.trans k₅'
  -- 6: entry 1's `Z` = ONEP.
  refine WP.seq (WP.mono (cp_ok hu₅ (d := ent n 1 + 16 * n) (a := so n ONEP) (cnt := (n + 1) / 2)
    (by rw [gw k₄₅ _ (by decide) (by decide) (by decide)]; exact f16)
    (by rw [gw k₄₅ _ (by decide) (by decide) (by decide), gv _ (by decide) (by decide) (by decide),
      g k₁₃ _ (by decide) (by decide) (by decide)]; exact r6)
    (by rw [gw k₄₅ _ (by decide) (by decide) (by decide)]; exact r11')
    (by decide) (by decide) (by decide) hh (by simp only [ent, tbN, wsz]; omega) (by simp only [so, ONEP, wsz]; omega)
    (by simp only [ent, tbN, so, ONEP]; omega)) fun u₆ ⟨C₆, U₆, k₆'⟩ => ?_)
  have hu₆ : Scr u₆ base wsz := k₆'.scr hu₅ (by decide)
  have k₄₆ : EKeep [.x1, .x2, .x4] [.v0] v₁ u₆ := k₄₅.trans k₆'
  -- `x5 = TX`, `x6 = RX`.
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (slotA_ok (base := base) (d := .x5) (i := TX)
    (by rw [gw k₄₆ _ (by decide) (by decide) (by decide), gv _ (by decide) (by decide) (by decide),
      g k₁₃ _ (by decide) (by decide) (by decide)]; exact hs₈.x0)
    (by rw [gw k₄₆ _ (by decide) (by decide) (by decide), gv _ (by decide) (by decide) (by decide),
      g k₁₃ _ (by decide) (by decide) (by decide), k₈.gpr _ (by decide), k₇.gpr _ (by decide), k₆.gpr _ (by decide),
      k₅.gpr _ (by decide), k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact h3) h8 (by decide) (by decide)) fun w₁ ⟨x5', l₁⟩ => ?_
  refine WP.mono (slotA_ok (base := base) (d := .x6) (i := RX)
    (by rw [l₁.gpr _ (by decide), gw k₄₆ _ (by decide) (by decide) (by decide), gv _ (by decide) (by decide) (by decide),
      g k₁₃ _ (by decide) (by decide) (by decide)]; exact hs₈.x0)
    (by rw [l₁.gpr _ (by decide), gw k₄₆ _ (by decide) (by decide) (by decide), gv _ (by decide) (by decide) (by decide),
      g k₁₃ _ (by decide) (by decide) (by decide), k₈.gpr _ (by decide), k₇.gpr _ (by decide), k₆.gpr _ (by decide),
      k₅.gpr _ (by decide), k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact h3) h8 (by decide) (by decide)) fun w₂ ⟨x6', l₂⟩ => ?_
  have hw₂ : Scr w₂ base wsz :=
    ⟨by rw [l₂.gpr _ (by decide), l₁.gpr _ (by decide)]; exact hu₆.x0, by rw [l₂.wr, l₁.wr]; exact hu₆.wr, hu₆.nowrap, hu₆.enc⟩
  have mw : w₂.mem = u₆.mem := by rw [l₂.mem, l₁.mem]
  have x13w : w₂.gpr .x13 = off base (ent n 1) := by
    rw [l₂.gpr _ (by decide), l₁.gpr _ (by decide), gw k₄₆ _ (by decide) (by decide) (by decide)]; exact f13
  have x10w : w₂.gpr .x10 = BitVec.ofNat 64 (pcs n) := by
    rw [l₂.gpr _ (by decide), l₁.gpr _ (by decide), gw k₄₆ _ (by decide) (by decide) (by decide),
      gv _ (by decide) (by decide) (by decide), g k₁₃ _ (by decide) (by decide) (by decide)]; exact r10
  -- 7: `T` = entry 1.
  refine WP.seq (WP.mono (cp_ok hw₂ (d := so n TX) (a := ent n 1) (cnt := pcs n)
    (by rw [l₂.gpr _ (by decide)]; exact x5') x13w x10w
    (by decide) (by decide) (by decide) (by omega) (by simp only [so, TX, wsz]; omega) (by simp only [ent, tbN, wsz]; omega)
    (by simp only [ent, tbN, so, TX]; omega)) fun u₇ ⟨C₇, U₇, k₇'⟩ => ?_)
  have hu₇ : Scr u₇ base wsz := k₇'.scr hw₂ (by decide)
  -- 8: `R` = entry 1.
  refine WP.mono (cp_ok hu₇ (d := so n RX) (a := ent n 1) (cnt := pcs n)
    (by rw [k₇'.gpr _ (by decide)]; exact x6') (by rw [k₇'.gpr _ (by decide)]; exact x13w)
    (by rw [k₇'.gpr _ (by decide)]; exact x10w)
    (by decide) (by decide) (by decide) (by omega) (by simp only [so, RX, wsz]; omega) (by simp only [ent, tbN, wsz]; omega)
    (by simp only [ent, tbN, so, RX]; omega)) fun t ⟨C₈, U₈, k₈'⟩ => ?_
  -- The words.
  rw [mw] at C₇ U₇
  have mv : v₁.mem = u₃.mem := j₁.mem
  rw [mv] at C₄ U₄
  rw [m₈] at C₁ U₁
  have hn8 : 8 * n ≤ 16 * ((n + 1) / 2) := by omega
  have b : ∀ x : Nat, x ≤ wsz → x ≤ 2 ^ 64 := fun x hx => by have := hs.nowrap; omega
  obtain W := fun (x : Nat) (hx : x + 8 * n ≤ wsz) => b _ hx
  -- After copy 6, entry 0 and entry 1, word by word.
  have E0x : VG.Proof.Mont.wordsVal u₆.mem base (ent n 0) n = VG.Proof.Mont.wordsVal s.mem base (so n ZERO) n := by
    rw [unch1_wv U₆ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₅ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₄ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₃ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₂ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega))]
    simpa using cpd_wv C₁ (k := 0) (w := n) (by omega)
  have E0y : VG.Proof.Mont.wordsVal u₆.mem base (ent n 0 + 8 * n) n = VG.Proof.Mont.wordsVal s.mem base (so n ONEP) n := by
    rw [unch1_wv U₆ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₅ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₄ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₃ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega))]
    have := cpd_wv C₂ (k := 0) (w := n) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [this, unch1_wv U₁ (by simp only [ent, tbN, so, ONEP]; omega) (W _ (by simp only [so, ONEP, wsz]; omega))]
  have E0z : VG.Proof.Mont.wordsVal u₆.mem base (ent n 0 + 16 * n) n = VG.Proof.Mont.wordsVal s.mem base (so n ZERO) n := by
    rw [unch1_wv U₆ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₅ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₄ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega))]
    have := cpd_wv C₃ (k := 0) (w := n) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [this, unch1_wv U₂ (by simp only [ent, tbN, so, ZERO]; omega) (W _ (by simp only [so, ZERO, wsz]; omega)),
      unch1_wv U₁ (by simp only [ent, tbN, so, ZERO]; omega) (W _ (by simp only [so, ZERO, wsz]; omega))]
  have E1x : VG.Proof.Mont.wordsVal u₆.mem base (ent n 1) n = VG.Proof.Mont.wordsVal s.mem base (so n RX) n := by
    rw [unch1_wv U₆ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)),
      unch1_wv U₅ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega))]
    have := cpd_wv C₄ (k := 0) (w := n) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [this, unch1_wv U₃ (by simp only [ent, tbN, so, RX]; omega) (W _ (by simp only [so, RX, wsz]; omega)),
      unch1_wv U₂ (by simp only [ent, tbN, so, RX]; omega) (W _ (by simp only [so, RX, wsz]; omega)),
      unch1_wv U₁ (by simp only [ent, tbN, so, RX]; omega) (W _ (by simp only [so, RX, wsz]; omega))]
  have E1y : VG.Proof.Mont.wordsVal u₆.mem base (ent n 1 + 8 * n) n = VG.Proof.Mont.wordsVal s.mem base (so n RY) n := by
    rw [unch1_wv U₆ (by simp only [ent, tbN]; omega) (W _ (by simp only [ent, tbN, wsz]; omega))]
    have := cpd_wv C₅ (k := 0) (w := n) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [this, unch1_wv U₄ (by simp only [ent, tbN, so, RY]; omega) (W _ (by simp only [so, RY, wsz]; omega)),
      unch1_wv U₃ (by simp only [ent, tbN, so, RY]; omega) (W _ (by simp only [so, RY, wsz]; omega)),
      unch1_wv U₂ (by simp only [ent, tbN, so, RY]; omega) (W _ (by simp only [so, RY, wsz]; omega)),
      unch1_wv U₁ (by simp only [ent, tbN, so, RY]; omega) (W _ (by simp only [so, RY, wsz]; omega))]
  have E1z : VG.Proof.Mont.wordsVal u₆.mem base (ent n 1 + 16 * n) n = VG.Proof.Mont.wordsVal s.mem base (so n ONEP) n := by
    have := cpd_wv C₆ (k := 0) (w := n) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [this, unch1_wv U₅ (by simp only [ent, tbN, so, ONEP]; omega) (W _ (by simp only [so, ONEP, wsz]; omega)),
      unch1_wv U₄ (by simp only [ent, tbN, so, ONEP]; omega) (W _ (by simp only [so, ONEP, wsz]; omega)),
      unch1_wv U₃ (by simp only [ent, tbN, so, ONEP]; omega) (W _ (by simp only [so, ONEP, wsz]; omega)),
      unch1_wv U₂ (by simp only [ent, tbN, so, ONEP]; omega) (W _ (by simp only [so, ONEP, wsz]; omega)),
      unch1_wv U₁ (by simp only [ent, tbN, so, ONEP]; omega) (W _ (by simp only [so, ONEP, wsz]; omega))]
  -- Copies 7 and 8 keep the table.
  have T7 : ∀ x, x + 8 * n ≤ ent n 0 + 32 * pcs n → ent n 0 ≤ x →
      VG.Proof.Mont.wordsVal t.mem base x n = VG.Proof.Mont.wordsVal u₆.mem base x n := fun x h1 h2 => by
    rw [unch1_wv U₈ (by simp only [ent, tbN, so, RX] at h2 ⊢; omega) (W _ (by simp only [ent, tbN, wsz] at h1 ⊢; omega)),
      unch1_wv U₇ (by simp only [ent, tbN, so, TX] at h2 ⊢; omega) (W _ (by simp only [ent, tbN, wsz] at h1 ⊢; omega))]
  have hT1 : ent n 1 + 16 * n + 8 * n ≤ ent n 0 + 32 * pcs n := by simp only [ent, pcs]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [T7 _ (by simp only [ent, pcs]; omega) (by omega)]; exact E0x
  · rw [T7 _ (by simp only [ent, pcs]; omega) (by omega)]; exact E0y
  · rw [T7 _ (by simp only [ent, pcs]; omega) (by omega)]; exact E0z
  · rw [T7 _ (by simp only [ent, pcs]; omega) (by simp only [ent]; omega)]; exact E1x
  · rw [T7 _ (by simp only [ent, pcs]; omega) (by simp only [ent]; omega)]; exact E1y
  · rw [T7 _ hT1 (by simp only [ent]; omega)]; exact E1z
  · rw [unch1_wv U₈ (by simp only [so, TX, RX, pcs]; omega) (W _ (by simp only [so, TX, wsz]; omega))]
    simpa using (cpd_wv C₇ (k := 0) (w := n) (by omega)).trans E1x
  · rw [unch1_wv U₈ (by simp only [so, TY, RX, pcs]; omega) (W _ (by simp only [so, TY, wsz]; omega))]
    have := cpd_wv C₇ (k := n) (w := n) (by omega)
    rw [show so n TX + 8 * n = so n TY by simp only [so, TX, TY]; omega] at this
    rw [this, E1y]
  · rw [unch1_wv U₈ (by simp only [so, TZ, RX, pcs]; omega) (W _ (by simp only [so, TZ, wsz]; omega))]
    have := cpd_wv C₇ (k := 2 * n) (w := n) (by omega)
    rw [show so n TX + 8 * (2 * n) = so n TZ by simp only [so, TX, TZ]; omega,
      show ent n 1 + 8 * (2 * n) = ent n 1 + 16 * n by omega] at this
    rw [this, E1z]
  · have := cpd_wv C₈ (k := 0) (w := n) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [this, unch1_wv U₇ (by simp only [ent, tbN, so, TX]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)), E1x]
  · have := cpd_wv C₈ (k := n) (w := n) (by omega)
    rw [show so n RX + 8 * n = so n RY by simp only [so, RX, RY]; omega] at this
    rw [this, unch1_wv U₇ (by simp only [ent, tbN, so, TX]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)), E1y]
  · have := cpd_wv C₈ (k := 2 * n) (w := n) (by omega)
    rw [show so n RX + 8 * (2 * n) = so n RZ by simp only [so, RX, RZ]; omega,
      show ent n 1 + 8 * (2 * n) = ent n 1 + 16 * n by omega] at this
    rw [this, unch1_wv U₇ (by simp only [ent, tbN, so, TX]; omega) (W _ (by simp only [ent, tbN, wsz]; omega)), E1z]
  · refine (((((((U₁.trans U₂).trans U₃).trans U₄).trans U₅).trans U₆).trans U₇).trans U₈).cover fun w hw => ?_
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
    · exact ⟨_, List.mem_cons_self, Nat.le_refl _, by simp only [ent, pcs]; omega⟩
    · exact ⟨_, List.mem_cons_self, by omega, by simp only [ent, pcs]; omega⟩
    · exact ⟨_, List.mem_cons_self, by omega, by simp only [ent, pcs]; omega⟩
    · exact ⟨_, List.mem_cons_self, by simp only [ent]; omega, by simp only [ent, pcs]; omega⟩
    · exact ⟨_, List.mem_cons_self, by simp only [ent]; omega, by simp only [ent, pcs]; omega⟩
    · exact ⟨_, List.mem_cons_self, by simp only [ent]; omega, by simp only [ent, pcs]; omega⟩
    · exact ⟨_, by simp, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, by simp, Nat.le_refl _, Nat.le_refl _⟩
  · have a₁ : EKeep hClob [.v0] s₈ u₃ := k₁₃.mono (by decide) (fun _ h => h)
    have a₂ : EKeep hClob [.v0] u₃ v₁ := keep_of_vkeep j₁ (by decide)
    have a₃ : EKeep hClob [.v0] v₁ u₆ := k₄₆.mono (by decide) (fun _ h => h)
    have a₄ : EKeep hClob [.v0] u₆ w₁ := keep_of_vkeep l₁ (by decide)
    have a₅ : EKeep hClob [.v0] w₁ w₂ := keep_of_vkeep l₂ (by decide)
    have a₆ : EKeep hClob [.v0] w₂ u₇ := k₇'.mono (by decide) (fun _ h => h)
    have a₇ : EKeep hClob [.v0] u₇ t := k₈'.mono (by decide) (fun _ h => h)
    exact K₈.trans (a₁.trans (a₂.trans (a₃.trans (a₄.trans (a₅.trans (a₆.trans a₇))))))

end VG.Proof.Ecdsa.AArch64.Ecw
