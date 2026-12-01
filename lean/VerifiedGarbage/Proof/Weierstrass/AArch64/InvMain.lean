module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvBatch
public import VerifiedGarbage.Proof.Weierstrass.InvSeed
public import VerifiedGarbage.Proof.Weierstrass.InvToM
public import VerifiedGarbage.Proof.Weierstrass.InvMask
import VerifiedGarbage.Proof.Divstep.Iter
import VerifiedGarbage.Proof.Weierstrass.AArch64.InvRed
import VerifiedGarbage.Proof.Divstep.Tc
import VerifiedGarbage.Proof.Weierstrass.AArch64.InvWords
import VerifiedGarbage.Proof.Weierstrass.AArch64.Loop
import VerifiedGarbage.Proof.Mont.AArch64.Blocks
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Inversion by divsteps on AArch64: the whole inversion

`InvCfg.inv P` leaves `[acc]` reading (in Montgomery form) as `[base]^(m - 2)`
for a prime `m` (`invPow_ok`, as `chainPow_ok` for a chain of `m - 2`), given
`InvToM m`, which the variants that supply `InvSound` prove with Mathlib's
algebra (`InvArith.lean`), so that this module does not import it: the
start holds `(d, f, g, a, b) = (1, m, x, 0, 1)` (`init_ok`), each of the `B`
batches takes it to the next `Divstep.invRun` (`batch_ok`), and the end
multiplies `a` by `C` or `m - C` by the sign of `f = ±1` (`finish_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

/-- The registers the inversion writes, within a power's. -/
theorem invClob_sub {n : Nat} (h4 : 4 ≤ n) (h7 : n < 10) :
    ∀ r ∈ [Reg.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x16, .x17, .x19],
      r ∈ powClob n := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega_using [h4, h7]
  all_goals decide

/-- `[dst] = [src]` (`n` words) with a zero word on top. -/
theorem copyTop_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (h12 : s.gpr .x12 = 0)
    {dst src n : Nat} (hs8 : src % 8 = 0) (hd8 : dst % 8 = 0) (hsrc : src + 8 * n ≤ size)
    (hdst : dst + 8 * (n + 1) ≤ size) (hsep : dst + 8 * (n + 1) ≤ src ∨ src + 8 * n ≤ dst) :
    WP isa (.block (copyW dst src n ++ [st .x12 (dst + 8 * n)])) s fun t =>
      wordsVal t.mem base dst (n + 1) = wordsVal s.mem base src n ∧ KeepRegs [.x2] s t ∧
      Outside base dst (8 * (n + 1)) s.mem t.mem := by
  have hn := hs.nowrap
  rw [WP.block_append_iff]
  refine WP.mono (copyW_ok hs hs8 hd8 n (by omega_using [hsrc]) (by omega_using [hdst]) (by omega_using [hsep])) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  refine WP.mono (st_ok (hs.of_keepRegs k₁ (by decide)) (d := dst + 8 * n) (by omega_using [hdst]) (by omega_using [hd8]) .x12)
    fun t et => ?_
  obtain mt : t.mem = s₁.mem.writeW (off base (dst + 8 * n)) (s₁.gpr .x12) := by rw [et]
  obtain Ot := writeW_outside s₁.mem base (d := dst + 8 * n) (s₁.gpr .x12) (by omega_using [hdst, hn])
  refine ⟨?_, k₁.trans (KeepRegs.of_st et), fun x hx => by rw [mt, Ot x (by omega_using [hx]), O₁ x (by omega_using [hx])]⟩
  rw [wordsVal_succ_top, mt, Ot.wordsVal (by omega_using []) (by omega_using [hdst, hn]), word_writeW_self, e₁, k₁.gpr _ (by decide), h12]
  rfl

/-- `[a] = 0`, `[b] = 1` (`n ≥ 1` words each, `b` after `a`). -/
theorem zeroOne_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (h12 : s.gpr .x12 = 0)
    (h11 : s.gpr .x11 = 1) {a b n : Nat} (hn1 : 1 ≤ n) (ha8 : a % 8 = 0) (hb8 : b % 8 = 0) (hab : a + 8 * n ≤ b)
    (hb : b + 8 * n ≤ size) :
    WP isa (.block (zerosW a n ++ zerosW b n ++ [st .x11 b])) s fun t =>
      wordsVal t.mem base a n = 0 ∧ wordsVal t.mem base b n = 1 ∧ KeepRegs [] s t ∧
      Outside base a (b + 8 * n - a) s.mem t.mem := by
  have hn := hs.nowrap
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (zerosW_ok hs h12 ha8 n (by omega_using [hab, hb])) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  refine WP.mono (zerosW_ok hs₁ (by rw [k₁.gpr _ (by decide), h12]) hb8 n hb) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  refine WP.mono (st_ok (hs₁.of_keepRegs k₂ (by decide)) (d := b) (by omega_using [hn1, hb]) hb8 .x11) fun t et => ?_
  obtain mt : t.mem = s₂.mem.writeW (off base b) (s₂.gpr .x11) := by rw [et]
  obtain Ot := writeW_outside s₂.mem base (d := b) (s₂.gpr .x11) (by omega_using [hn1, hb, hn])
  refine ⟨?_, ?_, (k₁.trans k₂).trans (KeepRegs.of_st et), fun x hx => by
    rw [mt, Ot x (by omega_using [hn1, hab, hx]), O₂ x (by omega_using [hab, hx]), O₁ x (by omega_using [hab, hx])]⟩
  · rw [mt, Ot.wordsVal (by omega_using [hab]) (by omega_using [hab, hb, hn]), O₂.wordsVal (by omega_using [hab]) (by omega_using [hab, hb, hn]), e₁]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega_using [hn1]⟩
    have e₂' := e₂
    rw [wordsVal] at e₂'
    obtain h0 : wordsVal s₂.mem base (b + 8) k = 0 := by
      rcases Nat.eq_zero_or_pos (wordsVal s₂.mem base (b + 8) k) with h | h
      · exact h
      · have := Nat.mul_le_mul_left (2 ^ 64) h; omega_using [e₂']
    rw [wordsVal, mt, word_writeW_self, Ot.wordsVal (by omega_using []) (by omega_using [hn, hb]), h0, k₂.gpr _ (by decide),
      k₁.gpr _ (by decide), h11]
    rfl

/-- The start: `x11 = 1`, `x12 = 0`, `d = 1`, the counter, and `(f, g, a, b) = (m, x, 0, 1)`. -/
theorem init_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size m s.mem base) (hB : P.B < 2 ^ 16) :
    WP isa (.block P.init) s fun t =>
      IInv P base ⟨1, m, wordsVal s.mem base P.base P.M.n, 0, 1⟩ t ∧ t.gpr .x19 = BitVec.ofNat 64 P.B ∧
      KeepRegs [.x1, .x2, .x11, .x12, .x19] s t ∧ Unch base (batchW P) s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT⟩ := slots P
  obtain n4 := hL.n4; have htbl := hL.tbl; have htbl8 := hL.tbl8; have hbase := hL.base; have hb8 := hL.base8
  obtain hbt := hL.base_tbl; have hmt := hL.mo_tbl; have hmo := hM.mo; have hmo8 := hL.mo8
  simp only [InvCfg.init, List.append_assoc]
  rw [show ([.movz .x .x11 1 0, .movz .x .x12 0 0, .movz .x .x1 1 0, .movz .x .x19 (BitVec.ofNat 16 P.B) 0] :
      List Instr) ++ _ = [.movz .x .x11 1 0] ++ ([.movz .x .x12 0 0] ++ ([.movz .x .x1 1 0] ++
      ([.movz .x .x19 (BitVec.ofNat 16 P.B) 0] ++ _))) from rfl]
  rw [WP.block_append_iff]
  refine WP.mono (movzI_ok s .x11 1) fun s₁ ⟨c₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (movzI_ok s₁ .x12 0) fun s₂ ⟨c₂, k₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (movzI_ok s₂ .x1 1) fun s₃ ⟨c₃, k₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (setCounter_ok s₃ hB) fun s₄ ⟨c₄, k₄⟩ => ?_
  obtain hs₄ : Scr s₄ base size :=
    (((hs.of_keeps k₁ (by decide)).of_keeps k₂ (by decide)).of_keeps k₃ (by decide)).of_keeps k₄ (by decide)
  obtain m₄ : s₄.mem = s.mem := by rw [k₄.mem, k₃.mem, k₂.mem, k₁.mem]
  obtain z₄ : s₄.gpr .x12 = 0 := by rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), c₂]; rfl
  obtain o₄ : s₄.gpr .x11 = 1 := by
    rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide), c₁]; rfl
  obtain K₄ : KeepRegs [.x1, .x2, .x11, .x12, .x19] s s₄ :=
    (((((Keeps.regs k₁).mono (by decide)).trans ((Keeps.regs k₂).mono (by decide))).trans
      ((Keeps.regs k₃).mono (by decide))).trans ((Keeps.regs k₄).mono (by decide)))
  -- `f = m`, `g = x`.
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (copyTop_ok hs₄ z₄ (dst := P.sF) (src := P.M.mo) (n := P.M.n) hmo8
    (by omega_using [eF, htbl8]) hmo (by omega_using [eF, htbl, n4]) (by omega_using [eF, hmt, n4]))
    fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  obtain hs₅ := hs₄.of_keepRegs k₅ (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (copyTop_ok hs₅ (by rw [k₅.gpr _ (by decide), z₄]) (dst := P.sG) (src := P.base) (n := P.M.n) hb8
    (by omega_using [eG, htbl8]) hbase (by omega_using [eG, htbl, n4]) (by omega_using [eG, hbt, n4]))
    fun s₆ ⟨e₆, k₆, O₆⟩ => ?_
  obtain hs₆ := hs₅.of_keepRegs k₆ (by decide)
  -- `a = 0`, `b = 1`.
  rw [← List.append_assoc]
  refine WP.mono (zeroOne_ok hs₆ (by rw [k₆.gpr _ (by decide), k₅.gpr _ (by decide), z₄])
    (by rw [k₆.gpr _ (by decide), k₅.gpr _ (by decide), o₄]) (a := P.sA) (b := P.sB) (n := P.M.n)
    (by omega_using [n4]) (by omega_using [eA, htbl8]) (by omega_using [eB, htbl8]) (by omega_using [eA, eB])
    (by omega_using [eB, htbl, n4])) fun t ⟨eA₇, eB₇, k₇, O₇⟩ => ?_
  obtain g₇ : ∀ r, r ∉ [Reg.x2] → t.gpr r = s₄.gpr r := fun r hr => by
    rw [k₇.gpr _ (by simp), k₆.gpr _ hr, k₅.gpr _ hr]
  obtain rF : wordsVal t.mem base P.sF (P.M.n + 1) = m := by
    rw [O₇.wordsVal (by omega_using [eF, eA]) (by omega_using [eF, htbl, n4, hn]),
      O₆.wordsVal (by omega_using [eF, eG]) (by omega_using [eF, htbl, n4, hn]), e₅,
      m₄, hM.val]
  obtain rG : wordsVal t.mem base P.sG (P.M.n + 1) = wordsVal s.mem base P.base P.M.n := by
    rw [O₇.wordsVal (by omega_using [eG, eA]) (by omega_using [eG, htbl, n4, hn]), e₆,
      O₅.wordsVal (by omega_using [hbt, eF, n4]) (by omega_using [hbase, hn]), m₄]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [g₇ _ (by decide), k₄.gpr _ (by decide), c₃]
    show (1 : BitVec 16).setWidth 64 = BitVec.ofInt 64 1
    decide
  · rw [eL, rF]
  · rw [eL, rG]
  · rw [eA₇]; rfl
  · rw [eB₇]; rfl
  · rw [g₇ _ (by decide), c₄]
  · exact K₄.trans ((k₅.trans (k₆.trans (k₇.mono (by decide)))).mono (by decide))
  · rw [← m₄]
    refine (((O₅.unch.trans O₆.unch).trans O₇.unch).outside fun w hw => ?_).unch
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega_using [eF, eG, eA, eB]

/-- The signed start: `x11 = 1`, `x12 = 0`, `d = 1`, the counter, and `(f, g, a, b) = (m, x, 0, 1)`,
all of `n + 1` words. -/
theorem initS_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size m s.mem base) (hB : P.B < 2 ^ 16) :
    WP isa (.block P.initS) s fun t =>
      IInvS P base ⟨1, m, wordsVal s.mem base P.base P.M.n, 0, 1⟩ t ∧ t.gpr .x19 = BitVec.ofNat 64 P.B ∧
      KeepRegs [.x1, .x2, .x11, .x12, .x19] s t ∧ Unch base (batchWS P) s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, -, -, -, -⟩ := slots P
  obtain ⟨eB, -, -, -⟩ := slotsS P
  obtain n4 := hL.n4; have htbl := hL.tbl; have htbl8 := hL.tbl8; have hbase := hL.base; have hb8 := hL.base8
  obtain hbt := hL.base_tbl; have hmt := hL.mo_tbl; have hmo := hM.mo; have hmo8 := hL.mo8
  simp only [InvCfg.initS, List.append_assoc]
  rw [show ([.movz .x .x11 1 0, .movz .x .x12 0 0, .movz .x .x1 1 0, .movz .x .x19 (BitVec.ofNat 16 P.B) 0] :
      List Instr) ++ _ = [.movz .x .x11 1 0] ++ ([.movz .x .x12 0 0] ++ ([.movz .x .x1 1 0] ++
      ([.movz .x .x19 (BitVec.ofNat 16 P.B) 0] ++ _))) from rfl]
  rw [WP.block_append_iff]
  refine WP.mono (movzI_ok s .x11 1) fun s₁ ⟨c₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (movzI_ok s₁ .x12 0) fun s₂ ⟨c₂, k₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (movzI_ok s₂ .x1 1) fun s₃ ⟨c₃, k₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (setCounter_ok s₃ hB) fun s₄ ⟨c₄, k₄⟩ => ?_
  obtain hs₄ : Scr s₄ base size :=
    (((hs.of_keeps k₁ (by decide)).of_keeps k₂ (by decide)).of_keeps k₃ (by decide)).of_keeps k₄ (by decide)
  obtain m₄ : s₄.mem = s.mem := by rw [k₄.mem, k₃.mem, k₂.mem, k₁.mem]
  obtain z₄ : s₄.gpr .x12 = 0 := by rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), c₂]; rfl
  obtain o₄ : s₄.gpr .x11 = 1 := by
    rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide), c₁]; rfl
  obtain K₄ : KeepRegs [.x1, .x2, .x11, .x12, .x19] s s₄ :=
    (((((Keeps.regs k₁).mono (by decide)).trans ((Keeps.regs k₂).mono (by decide))).trans
      ((Keeps.regs k₃).mono (by decide))).trans ((Keeps.regs k₄).mono (by decide)))
  -- `f = m`, `g = x`.
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (copyTop_ok hs₄ z₄ (dst := P.sF) (src := P.M.mo) (n := P.M.n) hmo8
    (by omega_using [eF, htbl8]) hmo (by omega_using [eF, htbl, n4]) (by omega_using [eF, hmt, n4]))
    fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  obtain hs₅ := hs₄.of_keepRegs k₅ (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (copyTop_ok hs₅ (by rw [k₅.gpr _ (by decide), z₄]) (dst := P.sG) (src := P.base) (n := P.M.n) hb8
    (by omega_using [eG, htbl8]) hbase (by omega_using [eG, htbl, n4]) (by omega_using [eG, hbt, n4]))
    fun s₆ ⟨e₆, k₆, O₆⟩ => ?_
  obtain hs₆ := hs₅.of_keepRegs k₆ (by decide)
  -- `a = 0`, `b = 1`.
  rw [← List.append_assoc]
  refine WP.mono (zeroOne_ok hs₆ (by rw [k₆.gpr _ (by decide), k₅.gpr _ (by decide), z₄])
    (by rw [k₆.gpr _ (by decide), k₅.gpr _ (by decide), o₄]) (a := P.sA) (b := P.sBS) (n := P.L)
    (by omega_using [eL]) (by omega_using [eA, htbl8]) (by omega_using [eB, htbl8]) (by omega_using [eL, eA, eB])
    (by omega_using [eL, eB, htbl, n4])) fun t ⟨eA₇, eB₇, k₇, O₇⟩ => ?_
  obtain g₇ : ∀ r, r ∉ [Reg.x2] → t.gpr r = s₄.gpr r := fun r hr => by
    rw [k₇.gpr _ (by simp), k₆.gpr _ hr, k₅.gpr _ hr]
  obtain rF : wordsVal t.mem base P.sF (P.M.n + 1) = m := by
    rw [O₇.wordsVal (by omega_using [eF, eA]) (by omega_using [eF, htbl, n4, hn]),
      O₆.wordsVal (by omega_using [eF, eG]) (by omega_using [eF, htbl, n4, hn]), e₅,
      m₄, hM.val]
  obtain rG : wordsVal t.mem base P.sG (P.M.n + 1) = wordsVal s.mem base P.base P.M.n := by
    rw [O₇.wordsVal (by omega_using [eG, eA]) (by omega_using [eG, htbl, n4, hn]), e₆,
      O₅.wordsVal (by omega_using [hbt, eF, n4]) (by omega_using [hbase, hn]), m₄]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [g₇ _ (by decide), k₄.gpr _ (by decide), c₃]
    show (1 : BitVec 16).setWidth 64 = BitVec.ofInt 64 1
    decide
  · rw [eL, rF]
  · rw [eL, rG]
  · rw [eA₇]; rfl
  · rw [eB₇]; rfl
  · rw [g₇ _ (by decide), c₄]
  · exact K₄.trans ((k₅.trans (k₆.trans (k₇.mono (by decide)))).mono (by decide))
  · rw [← m₄]
    refine (((O₅.unch.trans O₆.unch).trans O₇.unch).outside fun w hw => ?_).unch
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega_using [eL, eF, eG, eA, eB]

/-- The shared start: `x12 = 0`, `d = 1`, the counter, and `(f, g, a, b) = (m, x, 0, c)`, the low
words of `g` and `b` being the caller's. -/
theorem initC_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size m s.mem base) (hB : P.B < 2 ^ 16) :
    WP isa (.block P.initC) s fun t =>
      IInvS P base ⟨1, m, wordsVal s.mem base P.sG P.M.n, 0, wordsVal s.mem base P.sBS P.M.n⟩ t ∧
      t.gpr .x19 = BitVec.ofNat 64 P.B ∧
      KeepRegs [.x1, .x2, .x12, .x19] s t ∧ Unch base (batchWS P) s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, -, -, -, -⟩ := slots P
  obtain ⟨eB, -, -, -⟩ := slotsS P
  obtain n4 := hL.n4; have htbl := hL.tbl; have htbl8 := hL.tbl8
  obtain hmt := hL.mo_tbl; have hmo := hM.mo; have hmo8 := hL.mo8
  simp only [InvCfg.initC, List.append_assoc]
  rw [show ([.movz .x .x12 0 0, .movz .x .x1 1 0, .movz .x .x19 (BitVec.ofNat 16 P.B) 0] : List Instr) ++ _ =
      [.movz .x .x12 0 0] ++ ([.movz .x .x1 1 0] ++ ([.movz .x .x19 (BitVec.ofNat 16 P.B) 0] ++ _)) from rfl]
  rw [WP.block_append_iff]
  refine WP.mono (movzI_ok s .x12 0) fun s₂ ⟨c₂, k₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (movzI_ok s₂ .x1 1) fun s₃ ⟨c₃, k₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (setCounter_ok s₃ hB) fun s₄ ⟨c₄, k₄⟩ => ?_
  obtain hs₄ : Scr s₄ base size := ((hs.of_keeps k₂ (by decide)).of_keeps k₃ (by decide)).of_keeps k₄ (by decide)
  obtain m₄ : s₄.mem = s.mem := by rw [k₄.mem, k₃.mem, k₂.mem]
  obtain z₄ : s₄.gpr .x12 = 0 := by rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), c₂]; rfl
  obtain K₄ : KeepRegs [.x1, .x2, .x12, .x19] s s₄ :=
    ((((Keeps.regs k₂).mono (by decide)).trans ((Keeps.regs k₃).mono (by decide))).trans
      ((Keeps.regs k₄).mono (by decide)))
  -- `f = m`.
  rw [show ([st .x12 (P.sF + 8 * P.M.n), st .x12 (P.sG + 8 * P.M.n)] : List Instr) ++ _ =
      [st .x12 (P.sF + 8 * P.M.n)] ++ ([st .x12 (P.sG + 8 * P.M.n)] ++ _) from rfl,
    ← List.append_assoc, WP.block_append_iff]
  refine WP.mono (copyTop_ok hs₄ z₄ (dst := P.sF) (src := P.M.mo) (n := P.M.n) hmo8
    (by omega_using [eF, htbl8]) hmo (by omega_using [eF, htbl, n4]) (by omega_using [eF, hmt, n4]))
    fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  obtain hs₅ := hs₄.of_keepRegs k₅ (by decide)
  obtain z₅ : s₅.gpr .x12 = 0 := by rw [k₅.gpr _ (by decide), z₄]
  -- `g`'s top word.
  rw [WP.block_append_iff]
  refine WP.mono (st_ok hs₅ (d := P.sG + 8 * P.M.n) (by omega_using [eG, htbl, n4]) (by omega_using [eG, htbl8]) .x12)
    fun s₆ e₆ => ?_
  obtain m₆ : s₆.mem = s₅.mem.writeW (off base (P.sG + 8 * P.M.n)) (s₅.gpr .x12) := by rw [e₆]
  obtain O₆ := writeW_outside s₅.mem base (d := P.sG + 8 * P.M.n) (s₅.gpr .x12) (by omega_using [eG, htbl, n4, hn])
  rw [← m₆] at O₆
  obtain k₆ : KeepRegs [] s₅ s₆ := KeepRegs.of_st e₆
  obtain hs₆ := hs₅.of_keepRegs k₆ (by decide)
  obtain z₆ : s₆.gpr .x12 = 0 := by rw [k₆.gpr _ (by simp), z₅]
  -- `a = 0`.
  rw [WP.block_append_iff]
  refine WP.mono (zerosW_ok hs₆ z₆ (o := P.sA) (by omega_using [eA, htbl8]) P.L (by omega_using [eL, eA, htbl, n4]))
    fun s₇ ⟨e₇, k₇, O₇⟩ => ?_
  obtain hs₇ := hs₆.of_keepRegs k₇ (by decide)
  obtain z₇ : s₇.gpr .x12 = 0 := by rw [k₇.gpr _ (by simp), z₆]
  -- `b`'s top word.
  refine WP.mono (st_ok hs₇ (d := P.sBS + 8 * P.M.n) (by omega_using [eB, htbl, n4]) (by omega_using [eB, htbl8]) .x12)
    fun t et => ?_
  obtain mt : t.mem = s₇.mem.writeW (off base (P.sBS + 8 * P.M.n)) (s₇.gpr .x12) := by rw [et]
  obtain Ot := writeW_outside s₇.mem base (d := P.sBS + 8 * P.M.n) (s₇.gpr .x12) (by omega_using [eB, htbl, n4, hn])
  rw [← mt] at Ot
  obtain kt : KeepRegs [] s₇ t := KeepRegs.of_st et
  obtain K₄t : KeepRegs [.x2] s₄ t := (k₅.trans ((k₆.trans (k₇.trans kt)).mono (by simp)))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [K₄t.gpr _ (by decide), k₄.gpr _ (by decide), c₃]
    show (1 : BitVec 16).setWidth 64 = BitVec.ofInt 64 1
    decide
  · rw [eL, Ot.wordsVal (by omega_using [eF, eB]) (by omega_using [eF, htbl, n4, hn]),
      O₇.wordsVal (by omega_using [eF, eA]) (by omega_using [eF, htbl, n4, hn]),
      O₆.wordsVal (by omega_using [eF, eG]) (by omega_using [eF, htbl, n4, hn]), e₅, m₄, hM.val]
  · rw [eL, Ot.wordsVal (by omega_using [eG, eB]) (by omega_using [eG, htbl, n4, hn]),
      O₇.wordsVal (by omega_using [eG, eA]) (by omega_using [eG, htbl, n4, hn]), wordsVal_succ_top,
      O₆.wordsVal (by omega_using []) (by omega_using [eG, htbl, n4, hn]), m₆, word_writeW_self, z₅,
      O₅.wordsVal (by omega_using [eF, eG]) (by omega_using [eG, htbl, n4, hn]), m₄]
    simp
  · rw [Ot.wordsVal (by omega_using [eL, eA, eB]) (by omega_using [eL, eA, htbl, n4, hn]), e₇]; rfl
  · rw [eL, wordsVal_succ_top, Ot.wordsVal (by omega_using []) (by omega_using [eB, htbl, n4, hn]), mt,
      word_writeW_self, z₇, O₇.wordsVal (by omega_using [eL, eA, eB]) (by omega_using [eB, htbl, n4, hn]),
      O₆.wordsVal (by omega_using [eB, eG]) (by omega_using [eB, htbl, n4, hn]),
      O₅.wordsVal (by omega_using [eF, eB]) (by omega_using [eB, htbl, n4, hn]), m₄]
    simp
  · rw [K₄t.gpr _ (by decide), c₄]
  · exact K₄.trans (K₄t.mono (by decide))
  · rw [← m₄]
    intro x hx
    simp only [batchWS, List.mem_singleton, forall_eq] at hx
    rw [Ot x (by omega_using [hx, eB]), O₇ x (by omega_using [hx, eL, eA]), O₆ x (by omega_using [hx, eG]),
      O₅ x (by omega_using [hx, eF])]

/-- The signed batches, counted down in `x19`, from `invRunC 0` to `invRunC B`. -/
theorem loopS_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size m s.mem base) {X : Nat} (hX : X < m) (hm2 : m % 2 = 1) (hm1 : 1 < m)
    (hB1 : 1 ≤ P.B) (hB : P.B < 2 ^ 16) {c : Int} (hc0 : -(m : Int) < c) (hc1 : c < 2 * m)
    (hmd : MdOk P.md P.M size s.mem base) (hsp : MdSep P)
    (hI : IInvS P base (Divstep.invRunC 59 m P.M.minv.toNat X c 0) s) (h19 : s.gpr .x19 = BitVec.ofNat 64 P.B) :
    WP isa (.loop P.batchS (.nonzero .x .x19)) s fun t =>
      IInvS P base (Divstep.invRunC 59 m P.M.minv.toNat X c P.B) t ∧
      KeepRegs [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x16, .x17, .x19] s t ∧
      Unch base (batchWS P) s.mem t.mem := by
  have hn := hs.nowrap
  obtain hmt := hL.mo_tbl; have hmo := hM.mo; have n4 := hL.n4
  obtain hmi : ((m : Int) * (P.M.minv.toNat : Int) + 1) % 2 ^ 64 = 0 := by exact_mod_cast hM.inv
  refine countLoop_ok (n := P.B) (by omega_using [hB])
    (Inv := fun j t => IInvS P base (Divstep.invRunC 59 m P.M.minv.toNat X c (P.B - j)) t ∧
      t.gpr .x19 = BitVec.ofNat 64 j ∧ Scr t base size ∧ ModOkA P.M size m t.mem base ∧
      KeepRegs [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x16, .x17, .x19] s t ∧
      Unch base (batchWS P) s.mem t.mem)
    (fun j t hj1 hjB ⟨It, xt, St, Mt, Kt, Ut⟩ => ?_) (fun t ⟨It, _, _, _, Kt, Ut⟩ => ⟨by simpa using It, Kt, Ut⟩)
    hB1 ⟨by rw [Nat.sub_self]; exact hI, h19, hs, hM, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, Unch.refl _ _ _⟩
  obtain ⟨bd, bf1, bf, bg, -, -, -, -⟩ := Divstep.invRun_bounds (N := 59) (by decide) (p := m)
    (m := P.M.minv.toNat) (x := X) (by exact_mod_cast hm2) (by exact_mod_cast hm1) hmi (by omega_using [])
    (by exact_mod_cast hX) (P.B - j)
  obtain ⟨rd, rf, rg, -, -⟩ := Divstep.invRunC_rel (N := 59) (x := (X : Int)) (c := c) (p := m) (m := P.M.minv.toNat)
    (by exact_mod_cast hm2) (by omega_using [hm1]) hmi (P.B - j)
  obtain ⟨a0, a1, b0, b1⟩ := Divstep.invRunC_range (N := 59) (by decide) (p := m) (m := P.M.minv.toNat) (x := (X : Int))
    (by exact_mod_cast hm1) hmi hc0 hc1 (P.B - j)
  rw [← rd] at bd; rw [← rf] at bf1 bf; rw [← rg] at bg
  refine WP.mono (batchS_ok hL St Mt It (by
      have : (59 * (P.B - j) : Nat) ≤ 59 * 2 ^ 16 := Nat.mul_le_mul_left _ (by omega_using [hB])
      obtain h2 : ((59 * (P.B - j) : Nat) : Int) ≤ 59 * 2 ^ 16 := by exact_mod_cast this
      omega_using [bd, h2]) bf1 bf bg (abs_le.mpr ⟨by omega_using [a0], by omega_using [a1]⟩)
      (abs_le.mpr ⟨by omega_using [b0], by omega_using [b1]⟩)
    hj1 (by omega_using [hB, hjB]) xt (hmd.unch hsp n4 hn Ut) hsp) fun u ⟨Iu, xu, Ku, Uu⟩ => ⟨⟨?_, xu, ?_, ?_, Kt.trans Ku, (Ut.trans Uu).mono ?_⟩, xu⟩
  · rw [show P.B - (j - 1) = P.B - j + 1 by omega_using [hj1, hjB]]; exact Iu
  · exact St.of_keepRegs Ku (by decide)
  · refine ⟨Mt.n0, Mt.n10, Mt.mo, Mt.tmp, Mt.sep, ?_, Mt.inv, Mt.red, Mt.call⟩
    rw [Uu.wordsVal (fun w hw => by
      simp only [batchWS, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw; dsimp only; omega_using [hmt, n4]) (by omega_using [hmo, hn])]
    exact Mt.val
  · intro w hw; simp only [batchWS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at hw ⊢
    exact hw

/-- The selection's three instructions: `x2 = x9 ? x3 : x2`. -/
theorem selIns_ok (s : State) (hm : IsMask (s.gpr .x9)) :
    WP isa (.block [.logic .eor .x .x3 .x3 .x2, .logic .and .x .x3 .x3 .x9, .logic .eor .x .x2 .x2 .x3]) s fun t =>
      t.gpr .x2 = (if s.gpr .x9 = BitVec.allOnes 64 then s.gpr .x3 else s.gpr .x2) ∧ Keeps [.x2, .x3] s t ∧
      t.c = s.c := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
    reduceCtorEq, ↓reduceIte, Option.some.injEq, exists_eq_left']
  refine ⟨sel_eq hm, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2, ↓reduceIte]

/-- Words `0 … j - 1` of the constant `C` or `Cn`, by the mask in `x9`. -/
theorem selRows_ok {P : InvCfg} {c : Nat} {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (hm : IsMask (s.gpr .x9)) (hC8 : c % 8 = 0) :
    ∀ j, c + 8 * j ≤ size → WP isa (.block ((List.range j).flatMap fun i =>
      const64 .x2 (BitVec.ofNat 64 (P.C >>> (64 * i))) ++ const64 .x3 (BitVec.ofNat 64 (P.Cn >>> (64 * i))) ++
      ([.logic .eor .x .x3 .x3 .x2, .logic .and .x .x3 .x3 .x9, .logic .eor .x .x2 .x2 .x3, st .x2 (c + 8 * i)] :
        List Instr)))
      s fun t =>
        wordsVal t.mem base c j = (if s.gpr .x9 = BitVec.allOnes 64 then P.Cn else P.C) % 2 ^ (64 * j) ∧
        KeepRegs [.x2, .x3] s t ∧ Outside base c (8 * j) s.mem t.mem
  | 0, _ => WP.block_nil ⟨by simp only [wordsVal, Nat.mul_zero, Nat.pow_zero, Nat.mod_one],
      ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, Outside.refl _ _ _ _⟩
  | j + 1, hj => by
    have hn := hs.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (selRows_ok hs hm hC8 j (by omega_using [hj])) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
    obtain hs₁ := hs.of_keepRegs k₁ (by decide)
    obtain x9₁ : s₁.gpr .x9 = s.gpr .x9 := k₁.gpr _ (by decide)
    rw [WP.block_append_iff, WP.block_append_iff]
    refine WP.mono (const64_ok s₁ .x2 _) fun s₂ ⟨c₂, k₂⟩ => ?_
    refine WP.mono (const64_ok s₂ .x3 _) fun s₃ ⟨c₃, k₃⟩ => ?_
    rw [show ([.logic .eor .x .x3 .x3 .x2, .logic .and .x .x3 .x3 .x9, .logic .eor .x .x2 .x2 .x3,
        st .x2 (c + 8 * j)] : List Instr) = [.logic .eor .x .x3 .x3 .x2, .logic .and .x .x3 .x3 .x9,
        .logic .eor .x .x2 .x2 .x3] ++ [st .x2 (c + 8 * j)] from rfl, WP.block_append_iff]
    obtain x9₃ : s₃.gpr .x9 = s.gpr .x9 := by rw [k₃.gpr _ (by decide), k₂.gpr _ (by decide), x9₁]
    refine WP.mono (selIns_ok s₃ (by rw [x9₃]; exact hm)) fun s₄ ⟨c₄, k₄, _⟩ => ?_
    obtain hs₄ : Scr s₄ base size := ((hs₁.of_keeps k₂ (by decide)).of_keeps k₃ (by decide)).of_keeps k₄ (by decide)
    refine WP.mono (st_ok hs₄ (d := c + 8 * j) (by omega_using [hj]) (by omega_using [hC8]) .x2) fun t et => ?_
    obtain mt : t.mem = s₄.mem.writeW (off base (c + 8 * j)) (s₄.gpr .x2) := by rw [et]
    obtain Ot := writeW_outside s₄.mem base (d := c + 8 * j) (s₄.gpr .x2) (by omega_using [hj, hn])
    obtain m₄ : s₄.mem = s₁.mem := by rw [k₄.mem, k₃.mem, k₂.mem]
    refine ⟨?_, k₁.trans (((((Keeps.regs k₂).mono (by decide)).trans ((Keeps.regs k₃).mono (by decide))).trans
      ((Keeps.regs k₄).mono (by decide))).trans (KeepRegs.of_st et)), fun x hx => by
        rw [mt, Ot x (by omega_using [hx]), m₄, O₁ x (by omega_using [hx])]⟩
    rw [wordsVal_succ_top, mt, word_writeW_self, Ot.wordsVal (by omega_using []) (by omega_using [hj, hn]), m₄, e₁, c₄, x9₃,
      k₃.gpr .x2 (by decide), c₂, c₃, pow64_succ, Nat.mul_comm (2 ^ 64), Nat.mod_mul]
    split <;> rw [const_word]

/-- The end: `[c] = C` or `Cn` by the sign of `f` (`±1`), and `acc = a [c] / R`, for `[c]`
in the table past `a`'s low words. -/
theorem finishAt_ok {P : InvCfg} {c : Nat} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State}
    (hs : Scr s base size) (hc8 : c % 8 = 0) (hca : P.sA + 8 * P.M.n ≤ c)
    (hce : c + 8 * P.M.n ≤ P.tbl + 9 * (8 * P.M.n))
    (hM : ModOkA P.M size m s.mem base) {f : Int}
    (hF : (wordsVal s.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = f % ((2 ^ (64 * P.L) : Nat) : Int))
    (hC : P.C < m) (hCn : P.Cn < m) :
    WP isa (.block (P.finishAt c)) s fun t =>
      ∃ Cs, (f = 1 → Cs = P.C) ∧ (f = -1 → Cs = P.Cn) ∧
        wordsVal t.mem base P.acc P.M.n < m ∧
        wordsVal t.mem base P.acc P.M.n * 2 ^ (64 * P.M.n) % m = wordsVal s.mem base P.sA P.M.n * Cs % m ∧
        KeepRegs (powClob P.M.n) s t ∧ Unch base (invW P) s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT⟩ := slots P
  obtain n4 := hL.n4; have n7 := hL.n10; have htbl := hL.tbl; have htbl8 := hL.tbl8; have hmt := hL.mo_tbl
  obtain hmo := hM.mo; have hacc := hL.acc; have hat := hL.acc_tbl; have htt := hL.tbl_tmp
  rw [InvCfg.finishAt, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, ← List.singleton_append,
    WP.block_append_iff]
  refine WP.mono (movzI_ok s .x12 0) fun s₁ ⟨c₁, k₁⟩ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  refine WP.mono (ld_ok hs₁ (d := P.sF) (by omega_using [eF, htbl, n4]) (by omega_using [eF, htbl8]) .x3)
    fun s₂ ⟨c₂, k₂, _⟩ => ?_
  refine WP.mono (sgnMask_ok s₂ (by rw [k₂.gpr _ (by decide), c₁]; rfl)) fun s₃ ⟨g₃, mk₃, k₃, _⟩ => ?_
  obtain hs₃ := (hs₁.of_keeps k₂ (by decide)).of_keeps k₃ (by decide)
  have hC8 : c % 8 = 0 := hc8
  have hCl : c + 8 * P.M.n ≤ P.tbl + 9 * (8 * P.M.n) := hce
  refine WP.mono (selRows_ok hs₃ mk₃ hC8 P.M.n (by omega_using [htbl, hCl])) fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  obtain m₃ : s₃.mem = s.mem := by rw [k₃.mem, k₂.mem, k₁.mem]
  obtain hCt : P.tbl ≤ c := by omega_using [eA, hca]
  obtain M₄ : ModOkA P.M size m s₄.mem base := ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep,
    by rw [O₄.wordsVal (by omega_using [hmt, hCl, hCt]) (by omega_using [hn, hmo]), m₃]; exact hM.val, hM.inv, hM.red, hM.call⟩
  obtain hmP : m < 2 ^ (64 * P.M.n) := hM.val ▸ wordsVal_lt _ _ _ _
  obtain hCs : (if s₃.gpr .x9 = BitVec.allOnes 64 then P.Cn else P.C) < m := by split; exacts [hCn, hC]
  obtain e₄' : wordsVal s₄.mem base c P.M.n = if s₃.gpr .x9 = BitVec.allOnes 64 then P.Cn else P.C := by
    rw [e₄, Nat.mod_eq_of_lt (by omega_using [hmP, hCs])]
  refine WP.mono (mul_ok hs₄ M₄ hL.mod (o := P.acc) (a := P.sA) (b := c) hacc
    (by omega_using [eA, htbl, n4]) (by omega_using [htbl, hCl]) hL.acc8 (by omega_using [eA, htbl8]) hC8 (by rw [e₄']; exact hCs))
    fun t ⟨Kt, lt, ev⟩ =>
      ⟨if s₃.gpr .x9 = BitVec.allOnes 64 then P.Cn else P.C, ?_, ?_, lt, ?_, ?_, ?_⟩
  -- The sign of `f`, from its low word.
  · intro hf
    obtain hw : ((s₂.gpr .x3).toNat : Int) % 2 ^ 64 = 1 := by
      obtain hdvd : ((2 : Int) ^ 64) ∣ ((2 ^ (64 * P.L) : Nat) : Int) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_dvd_pow 2 (by omega_using [eL])
      rw [c₂, k₁.mem, low_word _ _ _ P.L (by omega_using [eL]), ← Int.emod_emod_of_dvd _ hdvd, hF,
        Int.emod_emod_of_dvd _ hdvd, hf]; rfl
    obtain h1 : (s₂.gpr .x3).toNat = 1 := by have := (s₂.gpr .x3).isLt; omega_using [hw]
    obtain h0 : s₃.gpr .x9 ≠ BitVec.allOnes 64 := fun h => by
      rw [h, BitVec.toNat_allOnes, sgnW, h1] at g₃; simp at g₃
    simp only [h0, ↓reduceIte]
  · intro hf
    obtain hw : ((s₂.gpr .x3).toNat : Int) % 2 ^ 64 = 2 ^ 64 - 1 := by
      obtain hdvd : ((2 : Int) ^ 64) ∣ ((2 ^ (64 * P.L) : Nat) : Int) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_dvd_pow 2 (by omega_using [eL])
      rw [c₂, k₁.mem, low_word _ _ _ P.L (by omega_using [eL]), ← Int.emod_emod_of_dvd _ hdvd, hF,
        Int.emod_emod_of_dvd _ hdvd, hf]; rfl
    obtain h1 : (s₂.gpr .x3).toNat = 2 ^ 64 - 1 := by have := (s₂.gpr .x3).isLt; omega_using [hw]
    obtain h0 : s₃.gpr .x9 = BitVec.allOnes 64 := BitVec.eq_of_toNat_eq (by
      rw [g₃, sgnW, h1, BitVec.toNat_allOnes]; rfl)
    simp only [h0, ↓reduceIte]
  · rw [ev, e₄', O₄.wordsVal (by omega_using [hca]) (by omega_using [hn, eA, n4, htbl]), m₃]
  · refine ⟨fun r hr => ?_, Kt.rd.trans (k₄.rd.trans (k₃.rd.trans (k₂.rd.trans k₁.rd))),
      Kt.wr.trans (k₄.wr.trans (k₃.wr.trans (k₂.wr.trans k₁.wr))),
      Kt.sp.trans (k₄.sp.trans (k₃.sp.trans (k₂.sp.trans k₁.sp)))⟩
    obtain h7 : r ∉ clob P.M.n := fun h => hr (List.mem_cons_of_mem _ h)
    obtain hsub : ∀ q, q ∈ [Reg.x2, .x3, .x9, .x12] → q ∈ powClob P.M.n := fun q h =>
      invClob_sub n4 n7 q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> decide)
    rw [Kt.gpr r h7,
      k₄.gpr r (fun h => hr (hsub r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide))),
      k₃.gpr r (fun h => hr (hsub r (by rw [List.mem_singleton] at h; subst h; decide))),
      k₂.gpr r (fun h => hr (hsub r (by rw [List.mem_singleton] at h; subst h; decide))),
      k₁.gpr r (fun h => hr (hsub r (by rw [List.mem_singleton] at h; subst h; decide)))]
  · intro x hx
    obtain h1 := hx _ (List.mem_cons_self ..)
    obtain h2 := hx (P.tbl, 9 * (8 * P.M.n)) (by simp [invW])
    obtain h3 := hx (P.M.tmp, 8 * P.M.n) (by simp [invW])
    dsimp only at h1 h2 h3
    rw [Kt.mem x h1 h3, O₄ x (by omega_using [hCl, hCt, h2]), m₃]

/-- The end: `[C] = C` or `Cn` by the sign of `f` (`±1`), and `acc = a [C] / R`. -/
theorem finish_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size m s.mem base) {I : Divstep.IState} (hI : IInv P base I s) (hC : P.C < m)
    (hCn : P.Cn < m) :
    WP isa (.block P.finish) s fun t =>
      ∃ Cs, (I.f = 1 → Cs = P.C) ∧ (I.f = -1 → Cs = P.Cn) ∧
        wordsVal t.mem base P.acc P.M.n < m ∧
        wordsVal t.mem base P.acc P.M.n * 2 ^ (64 * P.M.n) % m = wordsVal s.mem base P.sA P.M.n * Cs % m ∧
        KeepRegs (powClob P.M.n) s t ∧ Unch base (invW P) s.mem t.mem := by
  obtain ⟨-, -, -, eA, -, eNF, -, -⟩ := slots P
  obtain n4 := hL.n4; have htbl8 := hL.tbl8
  rw [InvCfg.finish]
  exact finishAt_ok hL hs (by simp only [InvCfg.sC]; omega_using [eNF, htbl8])
    (by simp only [InvCfg.sC]; omega_using [eA, eNF]) (by simp only [InvCfg.sC]; omega_using [eNF, n4]) hM hI.f hC hCn

/-- The signed end: `a` into `[0, p)` (`norm`), then `finish` with the constant in `f'`'s place. -/
theorem finishS_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size m s.mem base) {I : Divstep.IState} (hI : IInvS P base I s)
    (ha0 : -(m : Int) < I.a) (ha1 : I.a < 2 * m) (hC : P.C < m) (hCn : P.Cn < m) :
    WP isa (.block P.finishS) s fun t =>
      ∃ A Cs : Nat, (A : Int) = Divstep.norm m I.a ∧ (I.f = 1 → Cs = P.C) ∧ (I.f = -1 → Cs = P.Cn) ∧
        wordsVal t.mem base P.acc P.M.n < m ∧
        wordsVal t.mem base P.acc P.M.n * 2 ^ (64 * P.M.n) % m = A * Cs % m ∧
        KeepRegs (powClob P.M.n) s t ∧ Unch base (invW P) s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, -, -, -, -⟩ := slots P
  obtain ⟨eB, eNF, -, -⟩ := slotsS P
  obtain n4 := hL.n4; have n7 := hL.n10; have htbl := hL.tbl; have htbl8 := hL.tbl8; have hmt := hL.mo_tbl
  have hmo := hM.mo
  rw [InvCfg.finishS, ← List.singleton_append, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (movzI_ok s .x12 0) fun s₁ ⟨c₁, k₁⟩ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  have m₁ : s₁.mem = s.mem := k₁.mem
  obtain e8 : P.sA - 8 + 8 = P.sA := by omega_using [eA]
  obtain M₁ : ModOkA P.M size m s₁.mem base := by rw [m₁]; exact hM
  refine WP.mono (normC_ok hs₁ M₁ hL.mo8 (by rw [c₁]; rfl) (t := P.sA - 8) (by omega_arith) (by omega_arith)
    (by omega_arith) ha0 ha1 (by rw [e8, m₁, ← eL]; exact hI.a)) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  rw [e8] at e₂ O₂
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain M₂ : ModOkA P.M size m s₂.mem base := ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep,
    by rw [O₂.wordsVal (by omega_arith) (by omega_arith), m₁]; exact hM.val, hM.inv, hM.red, hM.call⟩
  obtain hF₂ : (wordsVal s₂.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
      I.f % ((2 ^ (64 * P.L) : Nat) : Int) := by
    rw [O₂.wordsVal (by omega_arith) (by omega_arith), m₁]; exact hI.f
  obtain ⟨r0, r1⟩ := Divstep.norm_range ha0 ha1
  refine WP.mono (finishAt_ok hL hs₂ (c := P.sNFS) (by omega_arith) (by omega_arith) (by omega_arith) M₂ hF₂ hC hCn)
    fun t ⟨Cs, hf1, hfm1, lt, ev, K₃, U₃⟩ => ⟨wordsVal s₂.mem base P.sA P.M.n, Cs, ?_, hf1, hfm1, lt, ev, ?_, ?_⟩
  · have hpA : m < 2 ^ (64 * P.M.n) := hM.val ▸ wordsVal_lt _ _ _ _
    obtain hR₃ : wordsVal s₂.mem base P.sA (P.M.n + 1) < 2 ^ (64 * P.M.n) := by
      have : (wordsVal s₂.mem base P.sA (P.M.n + 1) : Int) < m := by rw [e₂]; exact r1
      omega_using [this, hpA]
    obtain hlow : wordsVal s₂.mem base P.sA P.M.n = wordsVal s₂.mem base P.sA (P.M.n + 1) := by
      obtain h := congrArg (· % 2 ^ (64 * P.M.n)) (wordsVal_succ_top s₂.mem base P.sA P.M.n)
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (wordsVal_lt _ _ _ _), Nat.mod_eq_of_lt hR₃] at h
      exact h.symm
    rw [hlow, e₂]
  · have hsub := invClob_sub n4 n7
    refine (((Keeps.regs k₁).mono fun r h => hsub r ?_).trans (k₂.mono fun r h => hsub r ?_)).trans K₃
    · rw [List.mem_singleton] at h; subst h; decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | rfl | rfl <;> simp
  · intro x hx
    obtain h2 := hx (P.tbl, 9 * (8 * P.M.n)) (by simp [invW])
    dsimp only at h2
    rw [U₃ x hx, O₂ x (by omega_arith), m₁]

/-- `[acc] = [base]^(m - 2)` in Montgomery form, for a prime `m > 2`. -/
theorem invPow_ok {P : InvCfg} {base : Addr} {size m : Nat} [NeZero m] (hpr : IsPrime m) (hT : InvToM m)
    (hL : InvLay P size)
    (hm2 : 2 < m) (hR : UnitMod m (2 ^ (64 * P.M.n))) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size m s.mem base) (hX : wordsVal s.mem base P.base P.M.n < m) (hC : InvOk P m)
    (hmd : P.md = none) :
    WP isa (InvCfg.inv P) s fun s' => KeepRegs (powClob P.M.n) s s' ∧ Unch base (invW P) s.mem s'.mem ∧
      wordsVal s'.mem base P.acc P.M.n < m ∧
      toM m (2 ^ (64 * P.M.n)) (wordsVal s'.mem base P.acc P.M.n) =
        toM m (2 ^ (64 * P.M.n)) (wordsVal s.mem base P.base P.M.n) ^ (m - 2) := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT⟩ := slots P
  obtain n4 := hL.n4; have n7 := hL.n10; have htbl := hL.tbl; have hmt := hL.mo_tbl; have hmo := hM.mo
  obtain hbt := hL.base_tbl; have hbase := hL.base
  obtain hm2' : m % 2 = 1 := (hpr.eq_one_or_self_of_dvd 2 |>.mt (by omega_using [hm2]) |> fun h => by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd (hpr.eq_one_or_self_of_dvd 2 ⟨k, by omega_using [hk]⟩) (by omega_using [h])
    · omega_using [hk])
  obtain hCm : P.C < m := by rw [hC.C]; exact Nat.mod_lt _ (by omega_using [hm2'])
  obtain hCnm : P.Cn < m := by rw [hC.Cn]; have := hC.Cpos; omega_using [hCm, this]
  -- The mo slot and the input, through writes to the table.
  obtain modU : ∀ {mem' : Mem}, Unch base (batchW P) s.mem mem' → ModOkA P.M size m mem' base := fun U =>
    ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep, by
      rw [U.wordsVal (fun w hw => by
        simp only [batchW, List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw; dsimp only; omega_using [hmt, n4]) (by omega_using [hmo, hn])]
      exact hM.val, hM.inv, hM.red, hM.call⟩
  obtain modUS : ∀ {mem' : Mem}, Unch base (batchWS P) s.mem mem' → ModOkA P.M size m mem' base := fun U =>
    ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep, by
      rw [U.wordsVal (fun w hw => by
        simp only [batchWS, List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw; dsimp only; omega_using [hmt, n4]) (by omega_using [hmo, hn])]
      exact hM.val, hM.inv, hM.red, hM.call⟩
  obtain hmi : ((m : Int) * (P.M.minv.toNat : Int) + 1) % 2 ^ 64 = 0 := by exact_mod_cast hM.inv
  rw [InvCfg.inv]
  refine WP.seq (WP.mono (initS_ok hL hs hM hC.B16) fun s₁ ⟨I₁, x₁, K₁, U₁⟩ => ?_)
  obtain hs₁ := hs.of_keepRegs K₁ (by decide)
  refine WP.seq (WP.mono (loopS_ok hL hs₁ (modUS U₁) hX hm2' (by omega_using [hm2]) hC.B1 hC.B16 (c := 1)
      (by omega_using [hm2]) (by omega_using [hm2]) (by rw [hmd]; exact .none) (fun d h => by simp [hmd] at h) I₁ x₁)
    fun s₂ ⟨I₂, K₂, U₂⟩ => ?_)
  rw [Divstep.invRunC_one] at I₂
  obtain hs₂ := hs₁.of_keepRegs K₂ (by decide)
  obtain U₁₂ : Unch base (batchWS P) s.mem s₂.mem := (U₁.trans U₂).mono fun w hw => by
    simp only [batchWS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at hw ⊢; exact hw
  obtain ⟨-, rf, -, -, -⟩ := Divstep.invRunS_rel (N := 59) (x := wordsVal s.mem base P.base P.M.n) (p := m)
    (m := P.M.minv.toNat) (by exact_mod_cast hm2') (by omega_using [hm2]) hmi P.B
  obtain ⟨a0, a1, -, -⟩ := Divstep.invRunS_range (N := 59) (by decide) (p := m) (m := P.M.minv.toNat)
    (x := wordsVal s.mem base P.base P.M.n) (by exact_mod_cast (show 1 < m by omega_using [hm2])) hmi P.B
  obtain hna := Divstep.norm_invRunS (N := 59) (by decide) (p := m) (m := P.M.minv.toNat)
    (x := wordsVal s.mem base P.base P.M.n) (by exact_mod_cast hm2') (by exact_mod_cast (show 1 < m by omega_using [hm2]))
    hmi P.B
  refine WP.mono (finishS_ok hL hs₂ (modUS U₁₂) I₂ a0 a1 hCm hCnm) fun t h => ?_
  obtain ⟨A, Cs, hA, hf1, hfm1, lt, ev, K₃, U₃⟩ := h
  rw [rf] at hf1 hfm1
  rw [hna] at hA
  refine ⟨?_, ?_, lt, ?_⟩
  · have hsub := invClob_sub n4 n7
    exact (((K₁.mono fun r h => hsub r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h | h <;> simp [h])).trans (K₂.mono hsub)).trans K₃)
  · intro x hx
    rw [U₃ x hx, U₁₂ x fun w hw => by
      simp only [batchWS, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      have := hx (P.tbl, 9 * (8 * P.M.n)) (by simp [invW])
      dsimp only at this ⊢; omega_using [this, n4]]
  -- The arithmetic.
  set X := wordsVal s.mem base P.base P.M.n with hXd
  set I := Divstep.invRun 59 m P.M.minv.toNat X P.B with hId
  have ha : (A : Int) = I.a := hA
  -- The divsteps end.
  obtain done : ∀ x : Int, 0 ≤ x → x < m → (Divstep.divsteps (59 * P.B) (1, m, x)).2.2 = 0 ∧
      (Divstep.divsteps (59 * P.B) (1, m, x)).2.1.natAbs = Int.gcd m x := fun x h0 h1 => by
    obtain hodd : (m : Int) % 2 = 1 := by exact_mod_cast hm2'
    obtain hmP := hM.val ▸ wordsVal_lt s.mem base P.M.mo P.M.n
    obtain hfn : (m : Int) < 2 ^ (64 * P.M.n) := by exact_mod_cast hmP
    exact Divstep.divsteps_words hodd h0 h1.le hfn hC.bound
  -- `x ≠ 0`: `f = ±1` and `x f a 2^(5 B) ≡ 1`.
  obtain spec : X ≠ 0 → (I.f = 1 ∨ I.f = -1) ∧ (X : Int) * (I.f * I.a) * 2 ^ ((64 - 59) * P.B) ≡ 1 [ZMOD m] :=
    fun hX0 => Divstep.invRun_spec (N := 59) (B := P.B) (by decide) (by exact_mod_cast hm2') (by exact_mod_cast hpr.one_lt) hmi
      (done X (by omega_using []) (by exact_mod_cast hX)) (by
        rw [Int.gcd_natCast_natCast]
        rcases hpr.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left m X) with h | h
        · exact h
        · have hd := Nat.gcd_dvd_right m X
          rw [h] at hd
          have := Nat.le_of_dvd (by omega_using [hX0]) hd
          omega_using [hX, this])
  refine hT (K := 2 ^ (5 * P.B)) (f := I.f) (a := A) (Cs := Cs) hm2 hR hX
    ?_ ?_ ?_ ev
  · intro hX0
    obtain h := (Divstep.invRun_zero (N := 59) (p := m) (m := P.M.minv.toNat) (by omega_using [hX]) P.B).2
    obtain hIa : I.a = 0 := by rw [hId, hX0, Nat.cast_zero]; exact h
    have : (A : Int) = 0 := by rw [ha, hIa]
    exact_mod_cast this
  · intro hX0
    obtain h := (spec hX0).2
    rw [ha, show (64 - 59) * P.B = 5 * P.B by omega_using []] at *
    push_cast
    exact h
  · intro hX0
    rcases (spec hX0).1 with h | h
    · rw [hf1 h, hC.C, h]; push_cast; rw [Int.emod_emod_of_dvd _ (dvd_refl _)]; ring_nf
    · rw [hfm1 h, hC.Cn, h, Nat.cast_sub hCm.le]
      obtain hc : (P.C : Int) ≡ ((2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3 : Nat) : Int) [ZMOD m] := by
        rw [hC.C]; push_cast; exact Int.emod_emod_of_dvd _ (dvd_refl _)
      obtain hm0 : (m : Int) ≡ 0 [ZMOD m] := Int.emod_self.trans (Int.zero_emod _).symm
      have := hm0.sub hc
      push_cast at this ⊢
      rw [show (-1 : Int) * (2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3) =
        0 - 2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3 by ring]
      exact this

/-! ## The shared end -/

theorem negStep_eq (P : InvCfg) (i : Nat) : P.negStep i =
    ([ld .x2 (P.sA + 8 * i)] : List Instr) ++ (([ld .x3 (P.M.mo + 8 * i)] : List Instr) ++
      (([if true then (if decide (i = 0) then Instr.subs .x .x3 .x3 .x2 else .sbcs .x .x3 .x3 .x2)
        else (if decide (i = 0) then .adds .x .x3 .x3 .x2 else .adcs .x .x3 .x3 .x2)] : List Instr) ++
      (([.logic .eor .x .x3 .x3 .x2, .logic .and .x .x3 .x3 .x9, .logic .eor .x .x2 .x2 .x3] : List Instr) ++
        [st .x2 (P.acc + 8 * i)]))) := by
  by_cases hi : i = 0 <;> simp [InvCfg.negStep, hi]

/-- Word `i` of the shared end, with carry `c` in. -/
theorem negStep_ok {P : InvCfg} {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (hm : IsMask (s.gpr .x9)) {i : Nat} (hA : P.sA + 8 * i + 8 ≤ size) (hA8 : P.sA % 8 = 0)
    (hmo : P.M.mo + 8 * i + 8 ≤ size) (hmo8 : P.M.mo % 8 = 0) (hacc : P.acc + 8 * i + 8 ≤ size)
    (hacc8 : P.acc % 8 = 0) {c : Bool} (hc : (if i = 0 then true else s.c) = c) :
    WP isa (.block (P.negStep i)) s fun t =>
      ∃ v : Nat, v + 2 ^ 64 * t.c.toNat = (word s.mem base (P.M.mo + 8 * i)).toNat +
          (2 ^ 64 - 1 - (word s.mem base (P.sA + 8 * i)).toNat) + c.toNat ∧
      (word t.mem base (P.acc + 8 * i)).toNat =
        (if s.gpr .x9 = BitVec.allOnes 64 then v else (word s.mem base (P.sA + 8 * i)).toNat) ∧
      KeepRegs [.x2, .x3] s t ∧ Outside base (P.acc + 8 * i) 8 s.mem t.mem := by
  have hn := hs.nowrap
  rw [negStep_eq, WP.block_append_iff]
  refine WP.mono (ld_ok hs (d := P.sA + 8 * i) hA (by omega_using [hA8]) .x2) fun s₁ ⟨l₁, k₁, c₁⟩ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ld_ok hs₁ (d := P.M.mo + 8 * i) hmo (by omega_using [hmo8]) .x3) fun s₂ ⟨l₂, k₂, c₂⟩ => ?_
  obtain hs₂ := hs₁.of_keeps k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (acc_ok s₂ true (decide (i = 0)) (c := c) (by
    rw [c₂, c₁]; by_cases hi : i = 0 <;> simp_all)) fun s₃ ⟨a₃, k₃⟩ => ?_
  obtain hs₃ := hs₂.of_keeps k₃ (by decide)
  obtain x9₃ : s₃.gpr .x9 = s.gpr .x9 := by
    rw [k₃.gpr _ (by decide), k₂.gpr _ (by decide), k₁.gpr _ (by decide)]
  rw [WP.block_append_iff]
  refine WP.mono (selIns_ok s₃ (by rw [x9₃]; exact hm)) fun s₄ ⟨x₄, k₄, c₄⟩ => ?_
  refine WP.mono (st_ok (hs₃.of_keeps k₄ (by decide)) (d := P.acc + 8 * i) hacc (by omega_using [hacc8]) .x2)
    fun t et => ?_
  obtain mt : t.mem = s₄.mem.writeW (off base (P.acc + 8 * i)) (s₄.gpr .x2) := by rw [et]
  obtain m₄ : s₄.mem = s.mem := by rw [k₄.mem, k₃.mem, k₂.mem, k₁.mem]
  obtain e2 : s₃.gpr .x2 = word s.mem base (P.sA + 8 * i) := by
    rw [k₃.gpr _ (by decide), k₂.gpr _ (by decide), l₁]
  refine ⟨(s₃.gpr .x3).toNat, ?_, ?_, ?_, ?_⟩
  · rw [show t.c = s₃.c from (by rw [et]; exact c₄), a₃, l₂, k₁.mem, k₂.gpr _ (by decide), l₁]; rfl
  · rw [mt, word_writeW_self, x₄, x9₃, e2]; split <;> rfl
  · exact ((((Keeps.regs k₁).mono (by decide)).trans ((Keeps.regs k₂).mono (by decide))).trans
      (((Keeps.regs k₃).mono (by decide)).trans ((Keeps.regs k₄).mono (by decide)))).trans
      (KeepRegs.of_st et)
  · rw [mt, m₄]; exact writeW_outside _ _ _ (by omega_using [hacc, hn])

/-- Words `0 … j - 1` of the shared end: `a`, or for an all ones mask `p - a` with a borrow. -/
theorem negRows_ok {P : InvCfg} {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (hm : IsMask (s.gpr .x9)) (hA : P.sA + 8 * P.M.n ≤ size) (hA8 : P.sA % 8 = 0)
    (hmo : P.M.mo + 8 * P.M.n ≤ size) (hmo8 : P.M.mo % 8 = 0) (hacc : P.acc + 8 * P.M.n ≤ size)
    (hacc8 : P.acc % 8 = 0) (hAa : P.acc + 8 * P.M.n ≤ P.sA ∨ P.sA + 8 * P.M.n ≤ P.acc)
    (hma : P.M.mo + 8 * P.M.n ≤ P.acc ∨ P.acc + 8 * P.M.n ≤ P.M.mo) :
    ∀ j, j ≤ P.M.n → WP isa (.block ((List.range j).flatMap P.negStep)) s fun t =>
      (s.gpr .x9 ≠ BitVec.allOnes 64 → wordsVal t.mem base P.acc j = wordsVal s.mem base P.sA j) ∧
      (s.gpr .x9 = BitVec.allOnes 64 → wordsVal t.mem base P.acc j + wordsVal s.mem base P.sA j +
        2 ^ (64 * j) * (if j = 0 then true else t.c).toNat =
        wordsVal s.mem base P.M.mo j + 2 ^ (64 * j)) ∧
      KeepRegs [.x2, .x3] s t ∧ Outside base P.acc (8 * j) s.mem t.mem
  | 0, _ => WP.block_nil ⟨fun _ => rfl, fun _ => by simp [wordsVal], ⟨fun _ _ => rfl, rfl, rfl, rfl⟩,
      Outside.refl _ _ _ _⟩
  | j + 1, hj => by
    have hn := hs.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (negRows_ok hs hm hA hA8 hmo hmo8 hacc hacc8 hAa hma j (by omega_using [hj]))
      fun s₁ ⟨z₁, o₁, k₁, O₁⟩ => ?_
    obtain hs₁ := hs.of_keepRegs k₁ (by decide)
    obtain x9₁ : s₁.gpr .x9 = s.gpr .x9 := k₁.gpr _ (by decide)
    refine WP.mono (negStep_ok hs₁ (by rw [x9₁]; exact hm) (i := j) (by omega_using [hj, hA]) hA8
      (by omega_using [hj, hmo]) hmo8 (by omega_using [hj, hacc]) hacc8 (c := if j = 0 then true else s₁.c) rfl)
      fun t ⟨v, ev, ew, k₂, O₂⟩ => ?_
    obtain wA : word s₁.mem base (P.sA + 8 * j) = word s.mem base (P.sA + 8 * j) :=
      O₁.word (by omega_using [hj, hAa]) (by omega_using [hj, hA, hn])
    obtain wM : word s₁.mem base (P.M.mo + 8 * j) = word s.mem base (P.M.mo + 8 * j) :=
      O₁.word (by omega_using [hj, hma]) (by omega_using [hj, hmo, hn])
    obtain wl : wordsVal t.mem base P.acc j = wordsVal s₁.mem base P.acc j :=
      O₂.wordsVal (by omega_using []) (by omega_using [hj, hacc, hn])
    rw [wA, wM] at ev
    rw [wA, x9₁] at ew
    refine ⟨fun h => ?_, fun h => ?_, k₁.trans k₂, fun x hx => by
      rw [O₂ x (by omega_using [hx]), O₁ x (by omega_using [hx])]⟩
    · rw [wordsVal_succ_top, wordsVal_succ_top s.mem, ew, ite_eq_right h, wl, z₁ h]
    · obtain o := o₁ h
      rw [ite_eq_left h] at ew
      rw [wordsVal_succ_top, wordsVal_succ_top s.mem base P.sA, wordsVal_succ_top s.mem base P.M.mo, ew, wl, pow64_succ]
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      obtain hlt := (word s.mem base (P.sA + 8 * j)).isLt
      generalize 2 ^ (64 * j) = Q at *
      generalize (word s.mem base (P.sA + 8 * j)).toNat = a at *
      generalize (word s.mem base (P.M.mo + 8 * j)).toNat = p at *
      generalize (if j = 0 then true else s₁.c) = c at *
      obtain h2 : Q * (v + a + 2 ^ 64 * t.c.toNat) = Q * (p + (2 ^ 64 - 1) + c.toNat) := by
        congr 1; omega_using [ev, hlt]
      simp only [Nat.mul_add, Nat.mul_left_comm Q (2 ^ 64)] at h2
      obtain e : Q * (2 ^ 64 - 1) + Q = 2 ^ 64 * Q := by omega_using []
      rw [Nat.mul_assoc (2 ^ 64) Q]
      omega_using [h2, o, e]

/-- The shared end: `a` into `[0, m)`, then `acc = m - a` if `f < 0`, else `a`. -/
theorem finishC_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size m s.mem base) {I : Divstep.IState} (hI : IInvS P base I s)
    (ha0 : -(m : Int) < I.a) (ha1 : I.a < 2 * m)
    (hf0 : -((2 ^ (64 * P.M.n) : Nat) : Int) < I.f) (hf1 : I.f < ((2 ^ (64 * P.M.n) : Nat) : Int)) :
    WP isa (.block P.finishC) s fun t =>
      ∃ A : Nat, (A : Int) = Divstep.norm m I.a ∧
        wordsVal t.mem base P.acc P.M.n = (if I.f < 0 then m - A else A) ∧
        KeepRegs (powClob P.M.n) s t ∧ Unch base (invWS P) s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, -, -, -, -⟩ := slots P
  obtain n4 := hL.n4; have n7 := hL.n10; have htbl := hL.tbl; have htbl8 := hL.tbl8; have hmt := hL.mo_tbl
  have hmo := hM.mo
  obtain hacc := hL.acc; obtain hat := hL.acc_tbl; obtain hmc := hL.mo_acc
  obtain hmP : m < 2 ^ (64 * P.M.n) := hM.val ▸ wordsVal_lt _ _ _ _
  rw [InvCfg.finishC, List.append_assoc, ← List.singleton_append, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (movzI_ok s .x12 0) fun s₁ ⟨c₁, k₁⟩ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  have m₁ : s₁.mem = s.mem := k₁.mem
  obtain e8 : P.sA - 8 + 8 = P.sA := by omega_using [eA]
  obtain M₁ : ModOkA P.M size m s₁.mem base := by rw [m₁]; exact hM
  refine WP.mono (normC_ok hs₁ M₁ hL.mo8 (by rw [c₁]; rfl) (t := P.sA - 8) (by omega_arith) (by omega_arith)
    (by omega_arith) ha0 ha1 (by rw [e8, m₁, ← eL]; exact hI.a)) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  rw [e8] at e₂ O₂
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain P₂ : wordsVal s₂.mem base P.M.mo P.M.n = m := by
    rw [O₂.wordsVal (by omega_arith) (by omega_arith), m₁]; exact hM.val
  obtain hF₂ : (wordsVal s₂.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
      I.f % ((2 ^ (64 * P.L) : Nat) : Int) := by
    rw [O₂.wordsVal (by omega_arith) (by omega_arith), m₁]; exact hI.f
  obtain ⟨r0, r1⟩ := Divstep.norm_range ha0 ha1
  obtain hlow : wordsVal s₂.mem base P.sA P.M.n = wordsVal s₂.mem base P.sA (P.M.n + 1) := by
    obtain hR₃ : wordsVal s₂.mem base P.sA (P.M.n + 1) < 2 ^ (64 * P.M.n) := by
      have : (wordsVal s₂.mem base P.sA (P.M.n + 1) : Int) < m := by rw [e₂]; exact r1
      omega_using [this, hmP]
    obtain h := congrArg (· % 2 ^ (64 * P.M.n)) (wordsVal_succ_top s₂.mem base P.sA P.M.n)
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (wordsVal_lt _ _ _ _), Nat.mod_eq_of_lt hR₃] at h
    exact h.symm
  obtain hA : wordsVal s₂.mem base P.sA P.M.n < m := by
    rw [hlow]; rw [← e₂] at r1; exact_mod_cast r1
  -- `f`'s sign.
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (ld_ok hs₂ (d := P.sF + 8 * P.M.n) (by omega_arith) (by omega_arith) .x3) fun s₃ ⟨c₃, k₃, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sgnMask_ok s₃ (by rw [k₃.gpr _ (by decide), k₂.gpr _ (by decide), c₁]; rfl))
    fun s₄ ⟨g₄, mk₄, k₄, _⟩ => ?_
  obtain hs₄ := (hs₂.of_keeps k₃ (by decide)).of_keeps k₄ (by decide)
  obtain m₄ : s₄.mem = s₂.mem := by rw [k₄.mem, k₃.mem]
  refine WP.mono (negRows_ok hs₄ mk₄ (by omega_arith) (by omega_arith) hmo hL.mo8 hacc hL.acc8 (by omega_arith)
    hmc P.M.n (Nat.le_refl _)) fun t ⟨z₅, o₅, k₅, O₅⟩ =>
      ⟨wordsVal s₂.mem base P.sA P.M.n, by rw [hlow, e₂], ?_, ?_, ?_⟩
  · rw [m₄] at z₅ o₅
    obtain hsgn := top_sign (n := P.M.n) (W := wordsVal s₂.mem base P.sF P.L) (f := I.f) (by
      rw [← eL]; exact wordsVal_lt _ _ _ _) (by rw [← eL]; exact hF₂) hf0 hf1
    rw [eL, wordsVal_succ_top] at hsgn
    obtain hlt := wordsVal_lt s₂.mem base P.sF P.M.n
    obtain hmask : s₄.gpr .x9 = BitVec.allOnes 64 ↔ I.f < 0 := by
      rw [← hsgn, ← BitVec.toNat_inj, g₄, sgnW, c₃, BitVec.toNat_allOnes]
      generalize (word s₂.mem base (P.sF + 8 * P.M.n)).toNat = w at *
      by_cases h : 2 ^ 63 ≤ w
      · simp only [h, ↓reduceIte, true_iff]
        have := Nat.mul_le_mul_left (2 ^ (64 * P.M.n)) h
        omega_using [this]
      · simp only [h, ↓reduceIte]
        refine ⟨fun h' => by simp at h', fun h' => ?_⟩
        have := Nat.mul_le_mul_left (2 ^ (64 * P.M.n)) (show w + 1 ≤ 2 ^ 63 by omega_using [h])
        rw [Nat.mul_succ] at this
        omega_using [this, h', hlt]
    by_cases h : I.f < 0
    · rw [ite_eq_left h]
      obtain e := o₅ (hmask.mpr h)
      rw [ite_eq_right (show P.M.n ≠ 0 by omega_using [n4]), P₂] at e
      obtain hlt' := wordsVal_lt t.mem base P.acc P.M.n
      generalize 2 ^ (64 * P.M.n) = Q at *
      generalize t.c = cb at e
      cases cb <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at e <;>
        omega_using [e, hA, hlt', hmP]
    · rw [ite_eq_right h, z₅ fun e => h (hmask.mp e)]
  · have hsub := invClob_sub n4 n7
    refine ((((Keeps.regs k₁).mono fun r h => hsub r ?_).trans (k₂.mono fun r h => hsub r ?_)).trans
      (((Keeps.regs k₃).mono fun r h => hsub r ?_).trans ((Keeps.regs k₄).mono fun r h => hsub r ?_))).trans
      (k₅.mono fun r h => hsub r ?_) <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | rfl | rfl <;> simp
  · intro x hx
    obtain h1 := hx _ (List.mem_cons_self ..)
    obtain h2 := hx (P.tbl, 9 * (8 * P.M.n)) (by simp [invWS])
    dsimp only at h1 h2
    rw [O₅ x h1, m₄, O₂ x (by omega_arith), m₁]

/-- The shared inversion's `[acc] = X^(m - 2)` in Montgomery form, for a prime `m > 2` and the `X` its
caller stored: `b` starts at the seed, so that `a` ends as the result up to the sign of `f`. -/
theorem invPowS_ok {P : InvCfg} {base : Addr} {size m X d : Nat} [NeZero m] (hpr : IsPrime m) (hT : InvToM m)
    (hL : InvLay P size)
    (hm2 : 2 < m) (hR : UnitMod m (2 ^ (64 * P.M.n))) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size m s.mem base) (hSd : SeedOk P size m s.mem base X d) (hX : X < m) (hC : InvOk P m) :
    WP isa (InvCfg.invS P) s fun s' => KeepRegs (powClob P.M.n) s s' ∧ Unch base (invWS P) s.mem s'.mem ∧
      wordsVal s'.mem base P.acc P.M.n < m ∧
      toM m (2 ^ (64 * P.M.n)) (wordsVal s'.mem base P.acc P.M.n) = toM m (2 ^ (64 * P.M.n)) X ^ (m - 2) := by
  have hn := hs.nowrap
  obtain n4 := hL.n4; have n7 := hL.n10; have hmt := hL.mo_tbl; have hmo := hM.mo
  obtain hm2' : m % 2 = 1 := (hpr.eq_one_or_self_of_dvd 2 |>.mt (by omega_using [hm2]) |> fun h => by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd (hpr.eq_one_or_self_of_dvd 2 ⟨k, by omega_using [hk]⟩) (by omega_using [h])
    · omega_using [hk])
  obtain hmi : ((m : Int) * (P.M.minv.toNat : Int) + 1) % 2 ^ 64 = 0 := by exact_mod_cast hM.inv
  obtain hmP : m < 2 ^ (64 * P.M.n) := hM.val ▸ wordsVal_lt _ _ _ _
  obtain modU : ∀ {mem' : Mem}, Unch base (batchWS P) s.mem mem' → ModOkA P.M size m mem' base := fun U =>
    ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep, by
      rw [U.wordsVal (fun w hw => by
        simp only [batchWS, List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw; dsimp only; omega_using [hmt, n4]) (by omega_using [hmo, hn])]
      exact hM.val, hM.inv, hM.red, hM.call⟩
  obtain hmd : MdOk P.md P.M size s.mem base := fun e he => by
    rw [hSd.md, Option.some.injEq] at he; subst he; exact ⟨hSd.le, hSd.mod8, hSd.minv⟩
  obtain hsp : MdSep P := fun e he => by
    rw [hSd.md, Option.some.injEq] at he; subst he; exact hSd.tbl
  set c := wordsVal s.mem base P.sBS P.M.n with hcd
  obtain hseed : c = 2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 2 % m := hSd.seed
  obtain hcm : c < m := by rw [hseed]; exact Nat.mod_lt _ (by omega_using [hm2])
  rw [InvCfg.invS]
  refine WP.seq (WP.mono (initC_ok hL hs hM hC.B16) fun s₁ ⟨I₁, x₁, K₁, U₁⟩ => ?_)
  rw [hSd.g, ← hcd] at I₁
  obtain hs₁ := hs.of_keepRegs K₁ (by decide)
  refine WP.seq (WP.mono (loopS_ok hL hs₁ (modU U₁) hX hm2' (by omega_using [hm2]) hC.B1 hC.B16 (c := (c : Int))
      (by omega_using [hm2]) (by omega_using [hcm]) (hmd.unch hsp n4 hn U₁) hsp I₁ x₁)
    fun s₂ ⟨I₂, K₂, U₂⟩ => ?_)
  obtain hs₂ := hs₁.of_keepRegs K₂ (by decide)
  obtain U₁₂ : Unch base (batchWS P) s.mem s₂.mem := (U₁.trans U₂).mono fun w hw => by
    simp only [batchWS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at hw ⊢; exact hw
  obtain ⟨-, rf, -, -, -⟩ := Divstep.invRunC_rel (N := 59) (x := (X : Int)) (c := (c : Int)) (p := m)
    (m := P.M.minv.toNat) (by exact_mod_cast hm2') (by omega_using [hm2]) hmi P.B
  obtain ⟨a0, a1, -, -⟩ := Divstep.invRunC_range (N := 59) (x := (X : Int)) (c := (c : Int)) (p := m)
    (m := P.M.minv.toNat) (by decide) (by exact_mod_cast hpr.one_lt) hmi (by omega_using [hm2])
    (by omega_using [hcm]) P.B
  obtain ⟨-, -, bf, -, -, -, -, -⟩ := Divstep.invRun_bounds (N := 59) (by decide) (p := m)
    (m := P.M.minv.toNat) (x := X) (by exact_mod_cast hm2') (by exact_mod_cast hpr.one_lt) hmi
    (by omega_using []) (by exact_mod_cast hX) P.B
  obtain hmPi : (m : Int) < ((2 ^ (64 * P.M.n) : Nat) : Int) := by exact_mod_cast hmP
  obtain ⟨f0, f1⟩ := abs_le.mp bf
  refine WP.mono (finishC_ok hL hs₂ (modU U₁₂) I₂ a0 a1 (by rw [rf]; omega_using [f0, hmPi])
      (by rw [rf]; omega_using [f1, hmPi])) fun t ⟨A, hA, hacc, K₃, U₃⟩ => ⟨?_, ?_, ?_⟩
  · have hsub := invClob_sub n4 n7
    exact (((K₁.mono fun r h => hsub r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h <;> simp [h])).trans (K₂.mono hsub)).trans K₃)
  · intro x hx
    rw [U₃ x hx, U₁₂ x fun w hw => by
      simp only [batchWS, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      have := hx (P.tbl, 9 * (8 * P.M.n)) (by simp [invWS])
      dsimp only at this ⊢; omega_using [this, n4]]
  · exact seedRun_toM hpr hT hm2 hR hmi hmP hX hC.bound hseed hA hacc

/-- A prime modulus's inversion is sound, given `InvToM` for it. -/
theorem invSound_of_toM {m : Nat} [NeZero m] (hp : IsPrime m) (hT : InvToM m) : InvSound m :=
  ⟨fun hmd hL hm2 hR _ hs hM hX hC => invPow_ok hp hT hL hm2 hR hs hM hX hC hmd,
    fun hL hm2 hR _ hs hM hS hX hC => invPowS_ok hp hT hL hm2 hR hs hM hS hX hC⟩

end VG.Proof.Weierstrass.AArch64
