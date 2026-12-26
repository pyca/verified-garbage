module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Loop
public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6TRun
public import VerifiedGarbage.Proof.Mont.X86_64.Words
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Fe48.X86_64.Pts
import VerifiedGarbage.Proof.Bignum.PackedRead
import VerifiedGarbage.Proof.Weierstrass.Hamburg
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.KernelRfl
import Mathlib.Tactic.Ring

-- separate module: the digits' scalar loop, whose proof builds in parallel with the table's and the chain's

/-!
# P-521's six-base comb: the digits

Column `c`'s digit (`P521C6.digits`) is one byte at `MK + c`: bit 5 the sign bit `b_5` (bit `87 · 5 + c + 1` of the
number at `U0`), the low five bits the table's index from `a_v = b_v xor b_5`, `b_v` bit `87 v + c + 1`.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521C6

open VG VG.X86_64 VG.Impl.Fe48.X86_64.P521C6
open VG.Proof.MlKem.X86_64 (Keep)
open VG.Proof.Mont.X86_64 (Scr)

/-- A digit from the column's six bits. -/
def dgB (b0 b1 b2 b3 b4 b5 : Bool) : Nat :=
  (if b5 then 32 else 0) + (16 * (b4 ^^ b5).toNat + 8 * (b3 ^^ b5).toNat + 4 * (b2 ^^ b5).toNat +
    ((2 * (b1 ^^ b5).toNat + (b0 ^^ b5).toNat) ^^^ (3 * (b2 ^^ b5).toNat)))

/-- Column `c`'s digit, from the bits `B`. -/
def dgv (B : Nat → Bool) (c : Nat) : Nat :=
  dgB (B c) (B (87 + c)) (B (174 + c)) (B (261 + c)) (B (348 + c)) (B (435 + c))

/-- A bit as a register. -/
def bv (b : Bool) : BitVec 64 := BitVec.ofNat 64 (if b then 1 else 0)

theorem ea_idxU (s : State) : s.ea { base := .rdi, index := some .rdx, disp := U0 } =
    s.gpr .rdi + s.gpr .rdx + BitVec.ofNat 64 U0 := by
  simp only [State.ea, BitVec.mul_one, BitVec.ofInt_natCast]

theorem ea_leaT (s : State) (t : Nat) : s.ea { base := .rbx, disp := t } = s.gpr .rbx + BitVec.ofNat 64 t := by
  simp only [State.ea, BitVec.ofInt_natCast]

theorem bit_word {m : Mem} {base : Addr} {N i : Nat} (hN : i / 8 + 8 ≤ 8 * N) :
    (VG.Proof.Mont.word m base (U0 + i / 8) >>> (i % 8) &&& 1) = bv ((VG.Proof.Mont.wordsVal m base U0 N).testBit i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, uword hN, Nat.shiftRight_eq_div_pow,
    show (1 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, bv, Nat.testBit_eq_decide_div_mod_eq]
  have e : VG.Proof.Mont.wordsVal m base U0 N / 2 ^ (8 * (i / 8)) % 2 ^ 64 / 2 ^ (i % 8) % 2 ^ 1 =
      VG.Proof.Mont.wordsVal m base U0 N / 2 ^ i % 2 := by
    rw [show (2 : Nat) ^ 64 = 2 ^ (i % 8) * 2 ^ (64 - i % 8) by rw [← Nat.pow_add]; congr 1; omega,
      Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), Nat.div_div_eq_div_mul,
      ← Nat.pow_add, show 8 * (i / 8) + i % 8 = i by omega, Nat.pow_one]
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one (VG.Proof.Mont.wordsVal m base U0 N / 2 ^ i) with h | h <;> simp [h]

/-- Bit `c + t` of the number at `U0`, into `r`. -/
theorem bitTo_ok {s : State} {base : Addr} (hs : Scr s base 16384) {N c t : Nat} {r : Reg}
    (hr : r = .r8 ∨ r = .r9 ∨ r = .r11) (hN : (c + t) / 8 + 8 ≤ 8 * N) (hU : U0 + 8 * N ≤ 16384) (hct : c + t < 2 ^ 32)
    (hb : s.gpr .rbx = BitVec.ofNat 64 c) :
    WP isa (.block (bitTo r t)) s fun u =>
      (u.gpr r = bv ((VG.Proof.Mont.wordsVal s.mem base U0 N).testBit (c + t)) ∧ u.mem = s.mem) ∧ Keep [r, .rcx, .rdx] s u := by
  have rg := in_rd hs (d := U0 + (c + t) / 8) (n := 8) (by omega) (by decide)
  have e1 : BitVec.ofNat 64 c + BitVec.ofNat 64 t = BitVec.ofNat 64 (c + t) := by rw [← BitVec.ofNat_add]
  have e2 : BitVec.ofNat 64 (c + t) >>> 3 = BitVec.ofNat 64 ((c + t) / 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have e3 : BitVec.ofNat 64 (c + t) &&& BitVec.signExtend 64 (7 : BitVec 32) = BitVec.ofNat 64 ((c + t) % 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (BitVec.signExtend 64 (7 : BitVec 32)).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have e4 : base + BitVec.ofNat 64 ((c + t) / 8) + BitVec.ofNat 64 U0 = base + BitVec.ofNat 64 (U0 + (c + t) / 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
  have e5 : BitVec.signExtend 64 (1 : BitVec 32) = 1 := by decide
  have hw := bit_word (m := s.mem) (base := base) (N := N) (i := c + t) hN
  rcases hr with rfl | rfl | rfl <;>
  · refine VG.Proof.MlKem.X86_64.WP.keep _ ?_ rfl
    unfold bitTo
    xrun [ea_leaT, ea_idxU, hb, hs.rdi, e1, e2, e3, e4, rg, e5, execShiftCl]
    rw [show (BitVec.ofNat 64 ((c + t) % 8)).toNat % 64 = (c + t) % 8 by rw [BitVec.toNat_ofNat]; omega, ← hw]
    rfl

theorem ea_idx0 (s : State) (b i : Reg) (k : Nat) :
    s.ea { base := b, index := some i, scale := k } = s.gpr b + s.gpr i * BitVec.ofNat 64 k := by
  simp only [State.ea, BitVec.ofInt_ofNat, BitVec.add_zero]

theorem ea_idxMK (s : State) : s.ea { base := .rdi, index := some .rbx, disp := MK } =
    s.gpr .rdi + s.gpr .rbx + BitVec.ofNat 64 MK := by
  simp only [State.ea, BitVec.mul_one, BitVec.ofInt_natCast]

theorem scr_keep {s u : State} {base : Addr} (hs : Scr s base 16384) {rs : List Reg} (k : Keep rs s u)
    (h : Reg.rdi ∉ rs) : Scr u base 16384 :=
  ⟨(k.gpr h).trans hs.rdi, k.2.2 ▸ hs.wr, hs.nowrap⟩

/-- The digit's glue, from the six bits in registers. -/
theorem dig_val : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    BitVec.setWidth 8 (((bv b0 ^^^ bv b5) + (bv b1 ^^^ bv b5) * BitVec.ofNat 64 2 ^^^
        ((bv b2 ^^^ bv b5) + (bv b2 ^^^ bv b5) * BitVec.ofNat 64 2)) + (bv b2 ^^^ bv b5) * BitVec.ofNat 64 4 +
        (bv b3 ^^^ bv b5) * BitVec.ofNat 64 8 + (bv b4 ^^^ bv b5) <<< 4 ||| bv b5 <<< 5) =
      BitVec.ofNat 8 (dgB b0 b1 b2 b3 b4 b5) := by decide

/-- Column `c`'s digit, from bits `87 v + c + 1` of the number at `U0`. -/
theorem dcol_ok {s : State} {base : Addr} (hs : Scr s base 16384) {c : Nat} (hc : c < 87)
    (hb : s.gpr .rbx = BitVec.ofNat 64 c) (hW : InRegions s.wr (base + BitVec.ofNat 64 (MK + c)) 1) :
    WP isa (.block digBody) s fun u =>
      u.mem = s.mem.writeW (base + BitVec.ofNat 64 (MK + c))
        (BitVec.ofNat 8 (dgv (fun i => (VG.Proof.Mont.wordsVal s.mem base U0 10).testBit (i + 1)) c)) ∧
      u.gpr .rbx = BitVec.ofNat 64 c + 1 ∧
      u.zf = some (decide (BitVec.ofNat 64 c + 1 - BitVec.signExtend 64 (87 : BitVec 32) = 0)) ∧
      Keep [.rcx, .rdx, .r8, .r9, .r11, .rbx] s u := by
  generalize hWv : VG.Proof.Mont.wordsVal s.mem base U0 10 = W
  have bt : ∀ {u : State} (hu : Scr u base 16384) (hm : u.mem = s.mem) (hbu : u.gpr .rbx = BitVec.ofNat 64 c)
      {r : Reg} (hr : r = .r8 ∨ r = .r9 ∨ r = .r11) (t : Nat) (ht : t ≤ 436),
      WP isa (.block (bitTo r t)) u fun v => (v.gpr r = bv (W.testBit (c + t)) ∧ v.mem = s.mem) ∧
        Keep [r, .rcx, .rdx] u v := fun hu hm hbu r hr t ht =>
    WP.mono (bitTo_ok hu hr (N := 10) (by omega) (by decide) (by omega) hbu) fun v ⟨⟨h1, h2⟩, k⟩ =>
      ⟨⟨by rw [h1, hm, hWv], h2.trans hm⟩, k⟩
  unfold digBody
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (bt hs rfl hb (.inl rfl) 436 (by omega)) fun s1 ⟨⟨a1, m1⟩, k1⟩ => ?_
  have hs1 := scr_keep hs k1 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (bt hs1 m1 ((k1.gpr (by decide)).trans hb) (.inr (.inl rfl)) 1 (by omega)) fun s2 ⟨⟨a2, m2⟩, k2⟩ => ?_
  have hs2 := scr_keep hs1 k2 (by decide)
  have r82 : s2.gpr .r8 = bv (W.testBit (c + 436)) := (k2.gpr (by decide)).trans a1
  rw [show ∀ l : List Instr, Instr.alu .xor .r9 (.reg .r8) :: l = [.alu .xor .r9 (.reg .r8)] ++ l from fun _ => rfl,
    WP.block_append_iff]
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.r9]
    (show WP isa (.block [.alu .xor .r9 (.reg .r8)]) s2 fun u => u.gpr .r9 = s2.gpr .r9 ^^^ s2.gpr .r8 ∧ u.mem = s2.mem by
      xrun) rfl) fun s3 ⟨⟨a3, m3⟩, k3⟩ => ?_
  have hs3 := scr_keep hs2 k3 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (bt hs3 (m3.trans m2) ((k3.gpr (by decide)).trans ((k2.gpr (by decide)).trans ((k1.gpr (by decide)).trans hb)))
    (.inr (.inr rfl)) 88 (by omega)) fun s4 ⟨⟨a4, m4⟩, k4⟩ => ?_
  have hs4 := scr_keep hs3 k4 (by decide)
  have rb4 : s4.gpr .rbx = BitVec.ofNat 64 c :=
    (k4.gpr (by decide)).trans ((k3.gpr (by decide)).trans ((k2.gpr (by decide)).trans ((k1.gpr (by decide)).trans hb)))
  have r84 : s4.gpr .r8 = bv (W.testBit (c + 436)) := (k4.gpr (by decide)).trans ((k3.gpr (by decide)).trans r82)
  have r94 : s4.gpr .r9 = bv (W.testBit (c + 1)) ^^^ bv (W.testBit (c + 436)) := by
    rw [k4.gpr (by decide), a3, a2, r82]
  -- glue 2
  rw [show ∀ l : List Instr, Instr.alu .xor .r11 (.reg .r8) :: Instr.lea .r9 { base := .r9, index := some .r11, scale := 2 } :: l =
    [.alu .xor .r11 (.reg .r8), .lea .r9 { base := .r9, index := some .r11, scale := 2 }] ++ l from fun _ => rfl,
    WP.block_append_iff]
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.r9, .r11]
    (show WP isa (.block [.alu .xor .r11 (.reg .r8), .lea .r9 { base := .r9, index := some .r11, scale := 2 }]) s4 fun u =>
      u.gpr .r9 = s4.gpr .r9 + (s4.gpr .r11 ^^^ s4.gpr .r8) * BitVec.ofNat 64 2 ∧ u.mem = s4.mem by
      xrun [ea_idx0]) rfl) fun s5 ⟨⟨a5, m5⟩, k5⟩ => ?_
  have hs5 := scr_keep hs4 k5 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (bt hs5 (m5.trans m4) ((k5.gpr (by decide)).trans rb4) (.inr (.inr rfl)) 175 (by omega))
    fun s6 ⟨⟨a6, m6⟩, k6⟩ => ?_
  have hs6 := scr_keep hs5 k6 (by decide)
  -- glue 3
  rw [show ∀ l : List Instr, Instr.alu .xor .r11 (.reg .r8) :: Instr.lea .rdx { base := .r11, index := some .r11, scale := 2 } ::
      Instr.alu .xor .r9 (.reg .rdx) :: Instr.lea .r9 { base := .r9, index := some .r11, scale := 4 } :: l =
    [.alu .xor .r11 (.reg .r8), .lea .rdx { base := .r11, index := some .r11, scale := 2 }, .alu .xor .r9 (.reg .rdx),
      .lea .r9 { base := .r9, index := some .r11, scale := 4 }] ++ l from fun _ => rfl, WP.block_append_iff]
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.r9, .r11, .rdx]
    (show WP isa (.block [.alu .xor .r11 (.reg .r8), .lea .rdx { base := .r11, index := some .r11, scale := 2 },
        .alu .xor .r9 (.reg .rdx), .lea .r9 { base := .r9, index := some .r11, scale := 4 }]) s6 fun u =>
      u.gpr .r9 = (s6.gpr .r9 ^^^ ((s6.gpr .r11 ^^^ s6.gpr .r8) + (s6.gpr .r11 ^^^ s6.gpr .r8) * BitVec.ofNat 64 2)) +
        (s6.gpr .r11 ^^^ s6.gpr .r8) * BitVec.ofNat 64 4 ∧ u.mem = s6.mem by
      xrun [ea_idx0]) rfl) fun s7 ⟨⟨a7, m7⟩, k7⟩ => ?_
  have hs7 := scr_keep hs6 k7 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (bt hs7 (m7.trans m6) ((k7.gpr (by decide)).trans ((k6.gpr (by decide)).trans ((k5.gpr (by decide)).trans rb4)))
    (.inr (.inr rfl)) 262 (by omega)) fun s8 ⟨⟨a8, m8⟩, k8⟩ => ?_
  have hs8 := scr_keep hs7 k8 (by decide)
  -- glue 4
  rw [show ∀ l : List Instr, Instr.alu .xor .r11 (.reg .r8) :: Instr.lea .r9 { base := .r9, index := some .r11, scale := 8 } :: l =
    [.alu .xor .r11 (.reg .r8), .lea .r9 { base := .r9, index := some .r11, scale := 8 }] ++ l from fun _ => rfl,
    WP.block_append_iff]
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.r9, .r11]
    (show WP isa (.block [.alu .xor .r11 (.reg .r8), .lea .r9 { base := .r9, index := some .r11, scale := 8 }]) s8 fun u =>
      u.gpr .r9 = s8.gpr .r9 + (s8.gpr .r11 ^^^ s8.gpr .r8) * BitVec.ofNat 64 8 ∧ u.mem = s8.mem by
      xrun [ea_idx0]) rfl) fun s9 ⟨⟨a9, m9⟩, k9⟩ => ?_
  have hs9 := scr_keep hs8 k9 (by decide)
  have rb9 : s9.gpr .rbx = BitVec.ofNat 64 c := (k9.gpr (by decide)).trans ((k8.gpr (by decide)).trans
    ((k7.gpr (by decide)).trans ((k6.gpr (by decide)).trans ((k5.gpr (by decide)).trans rb4))))
  rw [WP.block_append_iff]
  refine WP.mono (bt hs9 (m9.trans m8) rb9 (.inr (.inr rfl)) 349 (by omega)) fun s10 ⟨⟨a10, m10⟩, k10⟩ => ?_
  have hs10 := scr_keep hs9 k10 (by decide)
  have r86 : s6.gpr .r8 = bv (W.testBit (c + 436)) := by rw [k6.gpr (by decide), k5.gpr (by decide), r84]
  have r88 : s8.gpr .r8 = bv (W.testBit (c + 436)) := by rw [k8.gpr (by decide), k7.gpr (by decide), r86]
  have r8t : s10.gpr .r8 = bv (W.testBit (c + 436)) := by rw [k10.gpr (by decide), k9.gpr (by decide), r88]
  have r9t : s10.gpr .r9 = ((bv (W.testBit (c + 1)) ^^^ bv (W.testBit (c + 436))) +
      (bv (W.testBit (c + 88)) ^^^ bv (W.testBit (c + 436))) * BitVec.ofNat 64 2 ^^^
      ((bv (W.testBit (c + 175)) ^^^ bv (W.testBit (c + 436))) + (bv (W.testBit (c + 175)) ^^^ bv (W.testBit (c + 436))) *
        BitVec.ofNat 64 2)) + (bv (W.testBit (c + 175)) ^^^ bv (W.testBit (c + 436))) * BitVec.ofNat 64 4 +
      (bv (W.testBit (c + 262)) ^^^ bv (W.testBit (c + 436))) * BitVec.ofNat 64 8 := by
    rw [k10.gpr (r := .r9) (by decide), a9, a8, r88, k8.gpr (r := .r9) (by decide), a7, a6, r86,
      k6.gpr (r := .r9) (by decide), a5, r94, a4, r84]
  have rbt : s10.gpr .rbx = BitVec.ofNat 64 c := (k10.gpr (by decide)).trans rb9
  have eA : base + BitVec.ofNat 64 c + BitVec.ofNat 64 MK = base + BitVec.ofNat 64 (MK + c) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
  have hw : InRegions s10.wr (base + BitVec.ofNat 64 (MK + c)) 1 := by
    rw [k10.2.2, k9.2.2, k8.2.2, k7.2.2, k6.2.2, k5.2.2, k4.2.2, k3.2.2, k2.2.2, k1.2.2]
    exact hW
  have e5 : BitVec.signExtend 64 (1 : BitVec 32) = 1 := by decide
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.r11, .r9, .r8, .rbx] (Q := fun u =>
      u.mem = s.mem.writeW (base + BitVec.ofNat 64 (MK + c)) (BitVec.ofNat 8 (dgv (fun i => W.testBit (i + 1)) c)) ∧
      u.gpr .rbx = BitVec.ofNat 64 c + 1 ∧
      u.zf = some (decide (BitVec.ofNat 64 c + 1 - BitVec.signExtend 64 (87 : BitVec 32) = 0))) ?_ rfl)
    fun u ⟨h, k⟩ => ⟨h.1, h.2.1, h.2.2,
      ((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans k).mono
        (by decide)⟩
  xrun [ea_idxMK, eA, hw, e5, a10, r8t, r9t, rbt, hs10.rdi]
  refine ⟨?_, rfl⟩
  rw [m10, dig_val]
  simp only [dgv, show 87 + c + 1 = c + 88 by omega, show 174 + c + 1 = c + 175 by omega,
    show 261 + c + 1 = c + 262 by omega, show 348 + c + 1 = c + 349 by omega, show 435 + c + 1 = c + 436 by omega]

theorem zf87 : ∀ c < 87, BitVec.ofNat 64 c + 1 = BitVec.ofNat 64 (c + 1) ∧
    decide (BitVec.ofNat 64 c + 1 - BitVec.signExtend 64 (87 : BitVec 32) = 0) = decide (c + 1 = 87) := by decide

/-- A byte after a byte's write. -/
theorem wbyte1 (m : Mem) (B : Addr) (w : BitVec 8) {d d' : Nat} (hd : d < 2 ^ 64) (hd' : d' < 2 ^ 64) :
    (m.writeW (B + BitVec.ofNat 64 d) w) (B + BitVec.ofNat 64 d') = if d' = d then w else m (B + BitVec.ofNat 64 d') := by
  have e : (B + BitVec.ofNat 64 d' - (B + BitVec.ofNat 64 d)).toNat = (2 ^ 64 - d + d') % 2 ^ 64 := by
    rw [Offset.add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d' < 2 ^ 64)]
  simp only [Mem.writeW, Mem.write, e]
  by_cases h : d' = d
  · subst h
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ite_eq_left_of_eq_true _ _ (eq_true rfl),
      show (2 ^ 64 - d' + d') % 2 ^ 64 = 0 by omega]
    ext i hi
    simp only [Nat.mul_zero, BitVec.getElem_extractLsb', Nat.zero_add]
    exact BitVec.getElem_setWidth' w i (Nat.le_refl 8) hi
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- The digits' loop after `c` columns. -/
structure DI (W : Nat) (base : Addr) (s₀ s : State) (c : Nat) : Prop where
  scr : Scr s base 16384
  rbx : s.gpr .rbx = BitVec.ofNat 64 c
  keep : Keep [.rcx, .rdx, .r8, .r9, .r11, .rbx] s₀ s
  unch : ∀ d < 2 ^ 64, (d < MK ∨ MK + c ≤ d) → s.mem (base + BitVec.ofNat 64 d) = s₀.mem (base + BitVec.ofNat 64 d)
  done : ∀ c' < c, s.mem (base + BitVec.ofNat 64 (MK + c')) = BitVec.ofNat 8 (dgv (fun i => W.testBit (i + 1)) c')

theorem DI.words {W : Nat} {base : Addr} {s₀ s : State} {c : Nat} (h : DI W base s₀ s c) (hc : c ≤ 87) :
    VG.Proof.Mont.wordsVal s.mem base U0 10 = VG.Proof.Mont.wordsVal s₀.mem base U0 10 := by
  rw [VG.Proof.Bignum.wordsVal_read, VG.Proof.Bignum.wordsVal_read]
  congr 1
  refine Mem.read_congr fun i hi => ?_
  rw [VG.Proof.Mont.off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.unch _ (by simp only [U0] at hi ⊢; omega) (by simp only [U0, MK] at hi ⊢; omega)

/-- Every column's digit, at `MK + c`, from bits `87 v + c + 1` of the number at `U0`. -/
theorem digits_ok {base : Addr} {s₀ : State} (hs : Scr s₀ base 16384) :
    WP isa digits s₀ fun s => DI (VG.Proof.Mont.wordsVal s₀.mem base U0 10) base s₀ s 87 := by
  unfold digits
  refine WP.seq (WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rbx]
    (show WP isa (.block [.alu32 .xor .rbx (.reg .rbx)]) s₀ (fun u => u.gpr .rbx = 0 ∧ u.mem = s₀.mem) by xrun) rfl)
    fun s₁ ⟨⟨h1, h3⟩, k⟩ => ?_)
  have h₁ : DI (VG.Proof.Mont.wordsVal s₀.mem base U0 10) base s₀ s₁ 0 := ⟨scr_keep hs k (by decide), h1,
    k.mono (by decide), fun d _ _ => by rw [h3], fun _ h => absurd h (Nat.not_lt_zero _)⟩
  refine WP.loop (M := isa) (body := .block digBody) (c := .ne)
    (Q := fun s => DI (VG.Proof.Mont.wordsVal s₀.mem base U0 10) base s₀ s 87)
    (fun m (s : State) => ∃ c, m = 87 - c ∧ c < 87 ∧ DI (VG.Proof.Mont.wordsVal s₀.mem base U0 10) base s₀ s c) ?_
    87 s₁ ⟨0, rfl, by decide, h₁⟩
  rintro m s ⟨c, rfl, hc, h⟩
  have hW := in_wr h.scr (d := MK + c) (n := 1) (by simp only [MK]; omega) (by decide)
  refine WP.mono (dcol_ok h.scr hc h.rbx hW) fun t ⟨tm, tb, tz, tk⟩ => ?_
  rw [h.words (by omega)] at tm
  obtain ⟨z1, z2⟩ := zf87 c hc
  have ti : DI (VG.Proof.Mont.wordsVal s₀.mem base U0 10) base s₀ t (c + 1) := by
    refine ⟨scr_keep h.scr tk (by decide), by rw [tb, z1], (h.keep.trans tk).mono (by decide),
      fun d hd hout => ?_, fun c' hc' => ?_⟩
    · rw [tm, wbyte1 _ _ _ (by simp only [MK]; omega) hd, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        h.unch d hd (by omega)]
    · rw [tm, wbyte1 _ _ _ (by simp only [MK]; omega) (by simp only [MK]; omega)]
      rcases Nat.lt_or_ge c' c with hl | hg
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), h.done c' hl]
      · obtain rfl : c' = c := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  simp only [eval, tz, z2, Option.map_some]
  rcases Nat.lt_or_ge (c + 1) 87 with hl | hg
  · exact .inr ⟨by simp only [decide_eq_false (by omega : ¬c + 1 = 87), Bool.not_false],
      87 - (c + 1), by omega, c + 1, rfl, hl, ti⟩
  · have h' : c + 1 = 87 := by omega
    exact .inl ⟨by simp only [h', decide_true, Bool.not_true], h' ▸ ti⟩

/-! ## The digits' entries -/

/-- A bit as a sign. -/
def sgB (b : Bool) : Int := if b then 1 else -1

/-- The comb's signs from the bits `B`: base `v`, column `c`. -/
def eB (B : Nat → Bool) (v c : Nat) : Int := sgB (B (87 * v + c))

/-- Every digit: below 64, its sign in bit 5, and its entry's multiple the column's, up to the sign. -/
theorem dg_ent : ∀ b0 b1 b2 b3 b4 b5 : Bool, dgB b0 b1 b2 b3 b4 b5 < 64 ∧
    (dgB b0 b1 b2 b3 b4 b5 < 32 ↔ b5 = false) ∧
    entM (dgB b0 b1 b2 b3 b4 b5 % 32) = sgB b5 * (sgB b0 + V1 * sgB b1 + V2 * sgB b2 + V3 * sgB b3 + V4 * sgB b4 +
      V5 * sgB b5) := by decide +kernel

open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Step5r4
open Fin.CommRing

theorem sgB_mul_self (b : Bool) (x : Int) : sgB b * (sgB b * x) = x := by cases b <;> simp [sgB]

/-- Column `c`'s digit chooses the entry of its multiple. -/
theorem col_ent {C : Curve} {S : Fe C} {P : Point C} {X N : Nat → Fe C}
    (hT : ∀ i < 32, TEnt S (X i) (N i) (zmul (entM i) P)) (B : Nat → Bool) (c : Nat) :
    dgv B c < 64 ∧ TEnt S (entOf X N (dgv B c)).1 (entOf X N (dgv B c)).2 (zmul (col (eB B) c) P) := by
  have ec : col (eB B) c = sgB (B c) + V1 * sgB (B (87 + c)) + V2 * sgB (B (174 + c)) + V3 * sgB (B (261 + c)) +
      V4 * sgB (B (348 + c)) + V5 * sgB (B (435 + c)) := by
    simp only [col, eB, show 87 * 0 + c = c by omega, show 87 * 1 + c = 87 + c by omega,
      show 87 * 2 + c = 174 + c by omega, show 87 * 3 + c = 261 + c by omega, show 87 * 4 + c = 348 + c by omega,
      show 87 * 5 + c = 435 + c by omega]
  rw [ec]
  unfold dgv
  generalize B c = b0; generalize B (87 + c) = b1; generalize B (174 + c) = b2; generalize B (261 + c) = b3
  generalize B (348 + c) = b4; generalize B (435 + c) = b5
  obtain ⟨h64, hlt, hm⟩ := dg_ent b0 b1 b2 b3 b4 b5
  refine ⟨h64, ?_⟩
  have hc : sgB b0 + V1 * sgB b1 + V2 * sgB b2 + V3 * sgB b3 + V4 * sgB b4 + V5 * sgB b5 =
      sgB b5 * entM (dgB b0 b1 b2 b3 b4 b5 % 32) := by rw [hm, sgB_mul_self]
  rw [hc]
  obtain ⟨xt, yt, hQ, hx, hn⟩ := hT (dgB b0 b1 b2 b3 b4 b5 % 32) (Nat.mod_lt _ (by decide))
  cases b5 with
  | true =>
    have hge : ¬ dgB b0 b1 b2 b3 b4 true < 32 := fun h => absurd (hlt.1 h) (by decide)
    simp only [entOf, hge, ↓reduceIte, sgB, Int.one_mul]
    exact ⟨xt, yt, hQ, hx, hn⟩
  | false =>
    have hl : dgB b0 b1 b2 b3 b4 false < 32 := hlt.2 rfl
    simp only [entOf, hl, ↓reduceIte, sgB, Bool.false_eq_true, Int.neg_mul, Int.one_mul, zmul_neg, hQ]
    exact ⟨xt, -yt, rfl, hx, by rw [hn]; ring⟩

/-! ## The scalar the digits make -/

theorem sgB_bit (b : Bool) : sgB b = 2 * (if b then (1 : Int) else 0) - 1 := by cases b <;> rfl

theorem div_mod_succ (u m i : Nat) : u / 2 ^ m % 2 ^ (i + 1) =
    u / 2 ^ m % 2 + 2 * (u / 2 ^ (m + 1) % 2 ^ i) := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.mod_mul, Nat.pow_succ, ← Nat.div_div_eq_div_mul]

theorem bit_mod (u m : Nat) : u / 2 ^ m % 2 = if u.testBit m then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_two_eq_zero_or_one (u / 2 ^ m)
  rcases this with h | h <;> simp [h]

/-- Base `v`'s coefficient after `i` columns: the scalar's bits `87 v + 87 - i` to `87 v + 86`, as signs. -/
theorem av_bits {u : Nat} {B : Nat → Bool} (hB : ∀ t < 522, B t = u.testBit t) {v : Nat} (hv : v < 6) :
    ∀ i ≤ 87, av (eB B) v i = 2 * ((u / 2 ^ (87 * v + 87 - i) % 2 ^ i : Nat) : Int) - (2 ^ i - 1)
  | 0, _ => by simp [av]
  | i + 1, hi => by
    rw [av, av_bits hB hv i (by omega), eB, sgB_bit, hB _ (by omega),
      show 87 * v + 87 - (i + 1) = 87 * v + (86 - i) by omega, div_mod_succ, bit_mod,
      show 87 * v + (86 - i) + 1 = 87 * v + 87 - i by omega, Int.pow_succ]
    push_cast
    split <;> ring

theorem tw87 : (2 : Nat) ^ 87 = 154742504910672534362390528 := by decide

theorem av87 {u : Nat} {B : Nat → Bool} (hB : ∀ t < 522, B t = u.testBit t) {v : Nat} (hv : v < 6) :
    av (eB B) v 87 = 2 * ((u / 2 ^ (87 * v) % 2 ^ 87 : Nat) : Int) - (2 ^ 87 - 1) := by
  have h := av_bits hB hv 87 (Nat.le_refl _)
  rwa [show 87 * v + 87 - 87 = 87 * v by omega] at h

theorem wsum (u : Nat) (hu : u < 2 ^ (87 * 6)) :
    (u : Int) = (u / 2 ^ (87 * 0) % 2 ^ 87 : Nat) + V1 * (u / 2 ^ (87 * 1) % 2 ^ 87 : Nat) +
      V2 * (u / 2 ^ (87 * 2) % 2 ^ 87 : Nat) + V3 * (u / 2 ^ (87 * 3) % 2 ^ 87 : Nat) +
      V4 * (u / 2 ^ (87 * 4) % 2 ^ 87 : Nat) + V5 * (u / 2 ^ (87 * 5) % 2 ^ 87 : Nat) := by
  have st (k k' : Nat) (h : k' = k + 1) :
      u / 2 ^ (87 * k) = u / 2 ^ (87 * k) % 2 ^ 87 + 2 ^ 87 * (u / 2 ^ (87 * k')) := by
    subst h
    rw [show 87 * (k + 1) = 87 * k + 87 by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]
  have s0 := st 0 1 rfl; have s1 := st 1 2 rfl; have s2 := st 2 3 rfl; have s3 := st 3 4 rfl
  have s4 := st 4 5 rfl; have s5 := st 5 6 rfl
  have h6 : u / 2 ^ (87 * 6) = 0 := Nat.div_eq_of_lt hu
  have h0 : u / 2 ^ (87 * 0) = u := by rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  rw [tw87] at s0 s1 s2 s3 s4 s5 ⊢
  rw [h6] at s5
  generalize u / 2 ^ (87 * 0) = q0 at s0 h0 ⊢
  generalize u / 2 ^ (87 * 1) = q1 at s0 s1 ⊢
  generalize u / 2 ^ (87 * 2) = q2 at s1 s2 ⊢
  generalize u / 2 ^ (87 * 3) = q3 at s2 s3 ⊢
  generalize u / 2 ^ (87 * 4) = q4 at s3 s4 ⊢
  generalize u / 2 ^ (87 * 5) = q5 at s4 s5 ⊢
  subst h0
  simp only [V1, V2, V3, V4, V5]
  omega

/-- The chain's multiple from the digits of `u`'s bits: `2 u + 1 - (2^522 - 2^88)`. -/
theorem acc_bits {u : Nat} (hu : u < 2 ^ (87 * 6)) {B : Nat → Bool} (hB : ∀ t < 522, B t = u.testBit t) :
    acc (eB B) 87 = 2 * (u : Int) + 1 - (V5 * 154742504910672534362390528 - 309485009821345068724781056) := by
  rw [acc_eq, av87 hB (v := 0) (by decide), av87 hB (v := 1) (by decide), av87 hB (v := 2) (by decide),
    av87 hB (v := 3) (by decide), av87 hB (v := 4) (by decide), av87 hB (v := 5) (by decide), wsum u hu]
  rw [show (2 : Int) ^ 87 = 154742504910672534362390528 by decide]
  generalize u / 2 ^ (87 * 0) % 2 ^ 87 = w0
  generalize u / 2 ^ (87 * 1) % 2 ^ 87 = w1
  generalize u / 2 ^ (87 * 2) % 2 ^ 87 = w2
  generalize u / 2 ^ (87 * 3) % 2 ^ 87 = w3
  generalize u / 2 ^ (87 * 4) % 2 ^ 87 = w4
  generalize u / 2 ^ (87 * 5) % 2 ^ 87 = w5
  simp only [V1, V2, V3, V4, V5]
  omega

theorem sgnOk_eB (B : Nat → Bool) : SgnOk (eB B) := fun v _ j _ => by
  unfold eB sgB; split <;> simp

end VG.Proof.Fe48.X86_64.P521C6
