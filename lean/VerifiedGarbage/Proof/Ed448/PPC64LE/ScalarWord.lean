module

public import VerifiedGarbage.Impl.Ed448.PPC64LE.Scalar
public import VerifiedGarbage.Proof.X448.PPC64LE.Field
public import VerifiedGarbage.Proof.X25519.PPC64LE.Product
public import VerifiedGarbage.Proof.Ed448.Scalar
public import VerifiedGarbage.Proof.Ed25519.PPC64LE.ScalarReduce
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Offset

/-!
# Ed448 on PPC64LE: one word of the reduction modulo `L`

`wordFold` turns the remainder `r < L` (`R7`) and the next word `w` in `r19`
into `(w + 2⁶⁴ r) mod L` (`wordFold_ok`). Each of its six blocks is checked
against the numbers it computes: the sums and the difference as seven words
and a carry, which the bound `l + h c < 2L` of `fold_words` shows to be zero.
-/

@[expose] public section

namespace VG.Proof.Ed448.PPC64LE

open VG VG.PPC64LE VG.Impl.Ed448.PPC64LE
open VG.Proof.X25519.PPC64LE hiding V FS V_lt pass_ok limb_frame
open VG.Proof.Ed25519.PPC64LE (wp_w wp_subc wp_sube movImm64_ok mulhu_toNat)
open VG.Spec.Ed448 (L)

/-! ## Numbers -/

/-- Seven words, lowest first. -/
def val7 (a b c d e f g : Nat) : Nat :=
  a + 2 ^ 64 * (b + 2 ^ 64 * (c + 2 ^ 64 * (d + 2 ^ 64 * (e + 2 ^ 64 * (f + 2 ^ 64 * g)))))

/-- The remainder in `r3`, `r4`, `r5`, `r7`, `r8`, `r10`, `r11`. -/
abbrev R7 (s : State) : Nat :=
  val7 (s.gpr .r3).toNat (s.gpr .r4).toNat (s.gpr .r5).toNat (s.gpr .r7).toNat (s.gpr .r8).toNat
    (s.gpr .r10).toNat (s.gpr .r11).toNat

/-- The seventh word's part. -/
def top (g : Nat) : Nat := 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * g)))))

/-- `c 2⁴⁴⁸`, as a carry `c` out of seven words counts. -/
def W7 (c : Nat) : Nat := top (2 ^ 64 * c)

/-! A sum, a word at a time from the top: `z` and the carry `k` are those of
the lowest words, and `Z + T = X + Y + k` is what is known of the others. -/

theorem sum_step {z x y c k Z X Y T : Nat} (h : z + 2 ^ 64 * k = x + y + c) (hr : Z + T = X + Y + k) :
    z + 2 ^ 64 * Z + 2 ^ 64 * T = x + 2 ^ 64 * X + (y + 2 ^ 64 * Y) + c := by omega_using [h, hr]

theorem sum_step0 {z x c k Z X Y T : Nat} (h : z + 2 ^ 64 * k = x + c) (hr : Z + T = X + Y + k) :
    z + 2 ^ 64 * Z + 2 ^ 64 * T = x + 2 ^ 64 * X + (0 + 2 ^ 64 * Y) + c := by omega_using [h, hr]

/-- The lowest word, with no carry in. -/
theorem sum_low {z x y k Z X Y T : Nat} (h : z + 2 ^ 64 * k = x + y) (hr : Z + T = X + Y + k) :
    z + 2 ^ 64 * Z + 2 ^ 64 * T = x + 2 ^ 64 * X + (y + 2 ^ 64 * Y) := by omega_using [h, hr]

/-- A lowest word that stays. -/
theorem sum_same {x Z X Y T : Nat} (hr : Z + T = X + Y) :
    x + 2 ^ 64 * Z + 2 ^ 64 * T = x + 2 ^ 64 * X + (0 + 2 ^ 64 * Y) := by omega_using [hr]

/-- The top word, to which only a carry is added. -/
theorem sum_top {z x c T : Nat} (h : z + T = x + c) : z + T = x + 0 + c := h

/-- A product `h (c + 2⁶⁴ C)`, by the low and the high words of its terms. -/
theorem mul_step {h c C l H : Nat} (hr : l + 2 ^ 64 * H = h * C) :
    h * c % 2 ^ 64 + 2 ^ 64 * l + 2 ^ 64 * (h * c / 2 ^ 64 + 2 ^ 64 * H) = h * (c + 2 ^ 64 * C) := by
  rw [Nat.mul_add h, Nat.mul_left_comm h, ← hr]
  generalize h * c = p
  omega_using []

theorem comp_step {y Y Y' T : Nat} (h : y < 2 ^ 64) (hr : Y' + Y + 1 = T) :
    2 ^ 64 - 1 - y + 2 ^ 64 * Y' + (y + 2 ^ 64 * Y) + 1 = 2 ^ 64 * T := by omega_using [h, hr]

theorem lt_step {x X T : Nat} (h : x < 2 ^ 64) (hr : X < T) : x + 2 ^ 64 * X < 2 ^ 64 * T := by
  omega_using [h, hr]

/-- The digits' complements. -/
theorem comp7 {a b c d e f g : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) (hd : d < 2 ^ 64)
    (he : e < 2 ^ 64) (hf : f < 2 ^ 64) (hg : g < 2 ^ 64) :
    val7 (2 ^ 64 - 1 - a) (2 ^ 64 - 1 - b) (2 ^ 64 - 1 - c) (2 ^ 64 - 1 - d) (2 ^ 64 - 1 - e)
      (2 ^ 64 - 1 - f) (2 ^ 64 - 1 - g) + val7 a b c d e f g + 1 = W7 1 :=
  comp_step ha (comp_step hb (comp_step hc (comp_step hd (comp_step he (comp_step hf (by
    omega_using [hg]))))))

theorem val7_lt {a b c d e f g h : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64)
    (hd : d < 2 ^ 64) (he : e < 2 ^ 64) (hf : f < 2 ^ 64) (hg : g < h) : val7 a b c d e f g < top h :=
  lt_step ha (lt_step hb (lt_step hc (lt_step hd (lt_step he (lt_step hf hg)))))

theorem le_step {x X T : Nat} (hr : T ≤ X) : 2 ^ 64 * T ≤ x + 2 ^ 64 * X := by omega_using [hr]

theorem top_le (a b c d e f g : Nat) : top g ≤ val7 a b c d e f g :=
  le_step (le_step (le_step (le_step (le_step (le_step (Nat.le_refl _))))))

theorem top_mono {g h : Nat} (hg : g ≤ h) : top g ≤ top h := by
  unfold top; exact by repeat first | exact hg | apply Nat.mul_le_mul_left

theorem add_step {x X Y T : Nat} (h : X = Y + T) : x + 2 ^ 64 * X = x + 2 ^ 64 * Y + 2 ^ 64 * T := by
  omega_using [h]

theorem val7_add (a b c d e f g h : Nat) : val7 a b c d e f (g + h) = val7 a b c d e f g + top h :=
  add_step (add_step (add_step (add_step (add_step (add_step rfl)))))

theorem W7_zero : W7 0 = 0 := rfl

/-- A carry out of a sum that fits is zero. -/
theorem carry_zero {c : Nat} (h : W7 c < W7 1) : c = 0 := by
  rcases Nat.eq_zero_or_pos c with h' | h'
  · exact h'
  · exact absurd (top_mono (Nat.mul_le_mul_left (2 ^ 64) h')) (Nat.not_le_of_lt h)

theorem L_top : L + cL = top (2 ^ 62) := by decide +kernel

theorem cL_words : cL = val7 (cWord 0).toNat (cWord 1).toNat (cWord 2).toNat (cWord 3).toNat 0 0 0 := by
  decide +kernel

theorem cL_lt_L : cL < L := by decide +kernel

theorem W7_one : W7 1 = 2 * top (2 ^ 62) + 2 * top (2 ^ 62) := by decide +kernel

theorem top_63 : top (2 * 2 ^ 62) = 2 * top (2 ^ 62) := by decide +kernel

theorem sub_chain {t s q y m : Nat} {w : Nat} (hs : t + w = s + q + 1) (hk : q + y + 1 = m) :
    t + w + y = s + m := by omega_using [hs, hk]

/-- The registers that hold `c`. -/
structure CRegs (s : State) : Prop where
  c0 : s.gpr .r28 = cWord 0
  c1 : s.gpr .r29 = cWord 1
  c2 : s.gpr .r30 = cWord 2
  c3 : s.gpr .r31 = cWord 3

theorem CRegs.of_rest {s t : State} {ws : List Reg} (h : CRegs s) (hr : Rest ws s t)
    (hw : Reg.r28 ∉ ws ∧ Reg.r29 ∉ ws ∧ Reg.r30 ∉ ws ∧ Reg.r31 ∉ ws) : CRegs t :=
  ⟨by rw [hr.gpr _ hw.1, h.c0], by rw [hr.gpr _ hw.2.1, h.c1], by rw [hr.gpr _ hw.2.2.1, h.c2],
    by rw [hr.gpr _ hw.2.2.2, h.c3]⟩

/-- A mask of all ones, or none. -/
theorem and_mask (c : BitVec 64) {u : Nat} (hu : u ≤ 1) :
    (c &&& (BitVec.ofNat 64 u - BitVec.ofNat 64 1)).toNat = (1 - u) * c.toNat := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with rfl | rfl
  · rw [show BitVec.ofNat 64 0 - BitVec.ofNat 64 1 = BitVec.allOnes 64 by decide, BitVec.and_allOnes,
      Nat.sub_zero, Nat.one_mul]
  · simp

theorem shr62 (x : BitVec 64) : (x >>> 62).toNat = x.toNat / 2 ^ 62 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem shl_shr2 (x : BitVec 64) : ((x <<< 2) >>> 2).toNat = x.toNat % 2 ^ 62 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega_arith

theorem shr_or_shl2 (a b : BitVec 64) (hb : b.toNat < 2 ^ 62) :
    (a >>> 62 ||| b <<< 2).toNat = a.toNat / 2 ^ 62 + 4 * b.toNat := by
  have ha : a.toNat / 2 ^ 62 < 2 ^ 2 := by have := a.isLt; omega_arith
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, show b.toNat * 2 ^ 2 % 2 ^ 64 = 2 ^ 2 * b.toNat by omega_arith, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt ha]
  omega_arith

/-- The registers one word's fold writes. -/
abbrev foldClob : List Reg := [.r3, .r4, .r5, .r7, .r8, .r10, .r11, .r12, .r18]

/-! ## The blocks -/

section
variable {s : State}

theorem foldPrep_ok (h11 : (s.gpr .r11).toNat < 2 ^ 62) :
    WP isa (.block foldPrep) s fun t =>
      (t.gpr .r12).toNat = (s.gpr .r10).toNat / 2 ^ 62 + 4 * (s.gpr .r11).toNat ∧
      R7 t = val7 (s.gpr .r19).toNat (s.gpr .r3).toNat (s.gpr .r4).toNat (s.gpr .r5).toNat
        (s.gpr .r7).toNat (s.gpr .r8).toNat ((s.gpr .r10).toNat % 2 ^ 62) ∧
      Rest foldClob s t ∧ t.mem = s.mem := by
  unfold foldPrep
  refine wp_lsr (by decide) fun s1 u1 => wp_lsl (by decide) fun s2 u2 =>
    wp_w (v := s2.gpr .r12 ||| s2.gpr .r11) exec_logic fun s3 u3 _ => wp_lsl (by decide) fun s4 u4 =>
    wp_lsr (by decide) fun s5 u5 =>
    wp_addi (by decide) (by decide) fun s6 u6 => wp_addi (by decide) (by decide) fun s7 u7 =>
    wp_addi (by decide) (by decide) fun s8 u8 => wp_addi (by decide) (by decide) fun s9 u9 =>
    wp_addi (by decide) (by decide) fun s10 u10 => wp_addi (by decide) (by decide) fun s11 u11 =>
    WP.block_nil ⟨?_, ?_, ?_, ?_⟩
  all_goals try simp (disch := decide) only [R7, u11.gpr, u11.other, u10.gpr, u10.other, u9.gpr, u9.other,
    u8.gpr, u8.other, u7.gpr, u7.other, u6.gpr, u6.other, u5.gpr, u5.other, u4.gpr, u4.other, u3.gpr,
    u3.other, u2.gpr, u2.other, u1.gpr, u1.other, BitVec.add_zero]
  · exact shr_or_shl2 _ _ h11
  · rw [shl_shr2]
  · exact (u1.rest (by decide)).trans ((u2.rest (by decide)).trans ((u3.rest (by decide)).trans
      ((u4.rest (by decide)).trans ((u5.rest (by decide)).trans ((u6.rest (by decide)).trans
      ((u7.rest (by decide)).trans ((u8.rest (by decide)).trans ((u9.rest (by decide)).trans
      ((u10.rest (by decide)).trans (u11.rest (by decide)))))))))))
  · rw [u11.mem, u10.mem, u9.mem, u8.mem, u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]

/-- The low words of `h c`. -/
theorem foldLow_ok (hC : CRegs s) :
    WP isa (.block foldLow) s fun t => ∃ c,
      R7 t + W7 c = R7 s + val7 ((s.gpr .r12).toNat * (cWord 0).toNat % 2 ^ 64)
        ((s.gpr .r12).toNat * (cWord 1).toNat % 2 ^ 64) ((s.gpr .r12).toNat * (cWord 2).toNat % 2 ^ 64)
        ((s.gpr .r12).toNat * (cWord 3).toNat % 2 ^ 64) 0 0 0 ∧
      Rest [.r3, .r4, .r5, .r7, .r8, .r10, .r11, .r18] s t ∧ t.mem = s.mem := by
  unfold foldLow
  refine wp_mul fun s1 u1 => wp_addc fun s2 u2 => wp_w exec_mul fun s3 u3 c3 => wp_adde fun s4 u4 =>
    wp_w exec_mul fun s5 u5 c5 => wp_adde fun s6 u6 => wp_w exec_mul fun s7 u7 c7 => wp_adde fun s8 u8 =>
    wp_addze fun s9 u9 => wp_addze fun s10 u10 => wp_addze fun s11 u11 =>
    WP.block_nil ⟨s11.ca.toNat, ?_, ?_, ?_⟩
  · have e2 := u2.val; have e4 := u4.val; have e6 := u6.val; have e8 := u8.val
    have e9 := u9.val; have e10 := u10.val; have e11 := u11.val
    rw [c3] at e4; rw [c5] at e6; rw [c7] at e8
    rw [u1.gpr, BitVec.toNat_mul] at e2
    rw [u3.gpr, BitVec.toNat_mul] at e4
    rw [u5.gpr, BitVec.toNat_mul] at e6
    rw [u7.gpr, BitVec.toNat_mul] at e8
    simp (disch := decide) only [u11.other, u10.other, u9.other, u8.other, u7.other, u6.other,
      u5.other, u4.other, u3.other, u2.other, u1.other, hC.c0, hC.c1, hC.c2, hC.c3, R7] at e2 e4 e6 e8 e9 e10 e11 ⊢
    generalize (s.gpr .r12).toNat * (cWord 0).toNat % 2 ^ 64 = P0 at *
    generalize (s.gpr .r12).toNat * (cWord 1).toNat % 2 ^ 64 = P1 at *
    generalize (s.gpr .r12).toNat * (cWord 2).toNat % 2 ^ 64 = P2 at *
    generalize (s.gpr .r12).toNat * (cWord 3).toNat % 2 ^ 64 = P3 at *
    exact sum_low e2 (sum_step e4 (sum_step e6 (sum_step e8 (sum_step0 e9 (sum_step0 e10 (sum_top e11))))))
  · exact (u1.rest (by decide)).trans ((u2.rest (by decide)).trans ((u3.rest (by decide)).trans
      ((u4.rest (by decide)).trans ((u5.rest (by decide)).trans ((u6.rest (by decide)).trans
      ((u7.rest (by decide)).trans ((u8.rest (by decide)).trans ((u9.rest (by decide)).trans
      ((u10.rest (by decide)).trans (u11.rest (by decide)))))))))))
  · rw [u11.mem, u10.mem, u9.mem, u8.mem, u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]

/-- The high words of `h c`. -/
theorem foldHigh_ok (hC : CRegs s) :
    WP isa (.block foldHigh) s fun t => ∃ c,
      R7 t + W7 c = R7 s + val7 0 ((s.gpr .r12).toNat * (cWord 0).toNat / 2 ^ 64)
        ((s.gpr .r12).toNat * (cWord 1).toNat / 2 ^ 64) ((s.gpr .r12).toNat * (cWord 2).toNat / 2 ^ 64)
        ((s.gpr .r12).toNat * (cWord 3).toNat / 2 ^ 64) 0 0 ∧
      Rest [.r3, .r4, .r5, .r7, .r8, .r10, .r11, .r18] s t ∧ t.mem = s.mem := by
  unfold foldHigh
  refine wp_mulhu fun s1 u1 => wp_addc fun s2 u2 => wp_w exec_mulhu fun s3 u3 c3 => wp_adde fun s4 u4 =>
    wp_w exec_mulhu fun s5 u5 c5 => wp_adde fun s6 u6 => wp_w exec_mulhu fun s7 u7 c7 =>
    wp_adde fun s8 u8 => wp_addze fun s9 u9 => wp_addze fun s10 u10 =>
    WP.block_nil ⟨s10.ca.toNat, ?_, ?_, ?_⟩
  · have e2 := u2.val; have e4 := u4.val; have e6 := u6.val; have e8 := u8.val
    have e9 := u9.val; have e10 := u10.val
    rw [c3] at e4; rw [c5] at e6; rw [c7] at e8
    rw [u1.gpr, mulhu_toNat] at e2
    rw [u3.gpr, mulhu_toNat] at e4
    rw [u5.gpr, mulhu_toNat] at e6
    rw [u7.gpr, mulhu_toNat] at e8
    simp (disch := decide) only [u10.other, u9.other, u8.other, u7.other, u6.other,
      u5.other, u4.other, u3.other, u2.other, u1.other, hC.c0, hC.c1, hC.c2,
      hC.c3, R7, val7] at e2 e4 e6 e8 e9 e10 ⊢
    exact sum_same (sum_low e2 (sum_step e4 (sum_step e6 (sum_step e8 (sum_step0 e9 (sum_top e10))))))
  · exact (u1.rest (by decide)).trans ((u2.rest (by decide)).trans ((u3.rest (by decide)).trans
      ((u4.rest (by decide)).trans ((u5.rest (by decide)).trans ((u6.rest (by decide)).trans
      ((u7.rest (by decide)).trans ((u8.rest (by decide)).trans ((u9.rest (by decide)).trans
      (u10.rest (by decide))))))))))
  · rw [u10.mem, u9.mem, u8.mem, u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]

theorem foldAddC_ok (hC : CRegs s) :
    WP isa (.block foldAddC) s fun t => ∃ c, R7 t + W7 c = R7 s + cL ∧
      Rest [.r3, .r4, .r5, .r7, .r8, .r10, .r11] s t ∧ t.mem = s.mem := by
  unfold foldAddC
  refine wp_addc fun s1 u1 => wp_adde fun s2 u2 => wp_adde fun s3 u3 => wp_adde fun s4 u4 =>
    wp_addze fun s5 u5 => wp_addze fun s6 u6 => wp_addze fun s7 u7 =>
    WP.block_nil ⟨s7.ca.toNat, ?_, ?_, ?_⟩
  · have e1 := u1.val; have e2 := u2.val; have e3 := u3.val; have e4 := u4.val
    have e5 := u5.val; have e6 := u6.val; have e7 := u7.val
    rw [cL_words]
    simp (disch := decide) only [u7.other, u6.other, u5.other, u4.other, u3.other, u2.other, u1.other,
      hC.c0, hC.c1, hC.c2, hC.c3, R7, val7] at e1 e2 e3 e4 e5 e6 e7 ⊢
    exact sum_low e1 (sum_step e2 (sum_step e3 (sum_step e4 (sum_step0 e5 (sum_step0 e6 (sum_top e7))))))
  · exact (u1.rest (by decide)).trans ((u2.rest (by decide)).trans ((u3.rest (by decide)).trans
      ((u4.rest (by decide)).trans ((u5.rest (by decide)).trans ((u6.rest (by decide)).trans
      (u7.rest (by decide)))))))
  · rw [u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]

theorem foldMask_ok :
    WP isa (.block foldMask) s fun t =>
      t.gpr .r12 = BitVec.ofNat 64 ((s.gpr .r11).toNat / 2 ^ 62) - BitVec.ofNat 64 1 ∧
      R7 s = R7 t + top (2 ^ 62 * ((s.gpr .r11).toNat / 2 ^ 62)) ∧
      (t.gpr .r11).toNat < 2 ^ 62 ∧
      Rest [.r11, .r12] s t ∧ t.mem = s.mem := by
  unfold foldMask
  refine wp_lsr (by decide) fun s1 u1 => wp_subi (by decide) (by decide) fun s2 u2 =>
    wp_lsl (by decide) fun s3 u3 => wp_lsr (by decide) fun s4 u4 => WP.block_nil ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [u4.other _ (by decide), u3.other _ (by decide), u2.gpr, u1.gpr]
    congr 1
    exact BitVec.eq_of_toNat_eq (by
      rw [shr62, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (s.gpr .r11).isLt; omega_arith)])
  · simp (disch := decide) only [R7, u4.gpr, u4.other, u3.gpr, u3.other, u2.other, u1.other, shl_shr2]
    rw [← val7_add, Nat.mod_add_div]
  · rw [u4.gpr, u3.gpr, shl_shr2]; exact Nat.mod_lt _ (by decide)
  · exact (u1.rest (by decide)).trans ((u2.rest (by decide)).trans ((u3.rest (by decide)).trans
      (u4.rest (by decide))))
  · rw [u4.mem, u3.mem, u2.mem, u1.mem]

theorem foldSubC_ok (hC : CRegs s) {u : Nat} (hu : u ≤ 1)
    (h12 : s.gpr .r12 = BitVec.ofNat 64 u - BitVec.ofNat 64 1) :
    WP isa (.block foldSubC) s fun t => ∃ c, c ≤ 1 ∧ R7 t + W7 c + (1 - u) * cL = R7 s + W7 1 ∧
      Rest [.r3, .r4, .r5, .r7, .r8, .r10, .r11, .r18] s t ∧ t.mem = s.mem := by
  unfold foldSubC
  refine wp_and fun s1 u1 => wp_subc fun s2 u2 =>
    wp_w (v := s2.gpr .r29 &&& s2.gpr .r12) exec_logic fun s3 u3 c3 => wp_sube fun s4 u4 =>
    wp_w (v := s4.gpr .r30 &&& s4.gpr .r12) exec_logic fun s5 u5 c5 => wp_sube fun s6 u6 =>
    wp_w (v := s6.gpr .r31 &&& s6.gpr .r12) exec_logic fun s7 u7 c7 => wp_sube fun s8 u8 =>
    wp_w (exec_li (imm := 0) (by decide)) fun s9 u9 c9 => wp_sube fun s10 u10 => wp_sube fun s11 u11 =>
    wp_sube fun s12 u12 => WP.block_nil ⟨s12.ca.toNat, u12.ca, ?_, ?_, ?_⟩
  · have e2 := u2.val; have e4 := u4.val; have e6 := u6.val; have e8 := u8.val
    have e10 := u10.val; have e11 := u11.val; have e12 := u12.val
    rw [c3] at e4; rw [c5] at e6; rw [c7] at e8; rw [c9] at e10
    simp (disch := decide) only [u12.other, u11.other, u10.other, u9.gpr, u9.other, u8.other, u7.gpr,
      u7.other, u6.other, u5.gpr, u5.other, u4.other, u3.gpr, u3.other, u2.other, u1.gpr, u1.other,
      hC.c0, hC.c1, hC.c2, hC.c3, h12, and_mask _ hu, show (BitVec.ofNat 64 0).toNat = 0 from rfl,
      R7, val7] at e2 e4 e6 e8 e10 e11 e12 ⊢
    have hq : ∀ k, (1 - u) * (cWord k).toNat < 2 ^ 64 := fun k =>
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le 1 u)) (Nat.le_of_eq (Nat.one_mul _)))
        (cWord k).isLt
    have hs := sum_step e2 (sum_step e4 (sum_step e6 (sum_step e8 (sum_step e10 (sum_step e11 e12)))))
    have hz : (0 : Nat) < 2 ^ 64 := by decide
    have hk := comp7 (hq 0) (hq 1) (hq 2) (hq 3) hz hz hz
    have hm : (1 - u) * cL = val7 ((1 - u) * (cWord 0).toNat) ((1 - u) * (cWord 1).toNat)
        ((1 - u) * (cWord 2).toNat) ((1 - u) * (cWord 3).toNat) 0 0 0 := by
      rw [cL_words]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with rfl | rfl <;>
        simp only [Nat.sub_zero, Nat.sub_self, Nat.one_mul, Nat.zero_mul, val7, Nat.mul_zero, Nat.add_zero]
    rw [hm]
    exact sub_chain hs hk
  · exact (u1.rest (by decide)).trans ((u2.rest (by decide)).trans ((u3.rest (by decide)).trans
      ((u4.rest (by decide)).trans ((u5.rest (by decide)).trans ((u6.rest (by decide)).trans
      ((u7.rest (by decide)).trans ((u8.rest (by decide)).trans ((u9.rest (by decide)).trans
      ((u10.rest (by decide)).trans ((u11.rest (by decide)).trans (u12.rest (by decide))))))))))))
  · rw [u12.mem, u11.mem, u10.mem, u9.mem, u8.mem, u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]

/-- The words of `h c`, low and high, make it. -/
theorem mul_words (h : Nat) :
    val7 (h * (cWord 0).toNat % 2 ^ 64) (h * (cWord 1).toNat % 2 ^ 64) (h * (cWord 2).toNat % 2 ^ 64)
        (h * (cWord 3).toNat % 2 ^ 64) 0 0 0 +
      val7 0 (h * (cWord 0).toNat / 2 ^ 64) (h * (cWord 1).toNat / 2 ^ 64) (h * (cWord 2).toNat / 2 ^ 64)
        (h * (cWord 3).toNat / 2 ^ 64) 0 0 = h * cL := by
  rw [cL_words]
  have base : 0 + 2 ^ 64 * (0 + 2 ^ 64 * 0) + 2 ^ 64 * (0 + 2 ^ 64 * 0) = h * (0 + 2 ^ 64 * (0 + 2 ^ 64 * 0)) := by
    simp only [Nat.mul_zero, Nat.add_zero]
  simp only [val7]
  rw [Nat.zero_add (2 ^ 64 * (h * (cWord 0).toNat / 2 ^ 64 + _))]
  exact mul_step (mul_step (mul_step (mul_step base)))

theorem R7_lt (s : State) : R7 s < W7 1 :=
  val7_lt (s.gpr .r3).isLt (s.gpr .r4).isLt (s.gpr .r5).isLt (s.gpr .r7).isLt (s.gpr .r8).isLt
    (s.gpr .r10).isLt (s.gpr .r11).isLt

/-- The numbers of `wordFold`: `x = l + h c`, the sums `x₂` … and the carries. -/
theorem fold_final {x l T C M x3 x4 x5 x6 a b c d u : Nat} (hx : x < 2 * l) (hT : l + C = T) (hC : C < l)
    (hM : M = 2 * T + 2 * T) (hW : W7 1 = M) (e3 : x3 + W7 a + W7 b = x) (e4 : x4 + W7 c = x3 + C)
    (hu : u ≤ 1) (e5 : x4 = x5 + u * T) (l5 : x5 < T) (hd : d ≤ 1) (e6 : x6 + W7 d + (1 - u) * C = x5 + M)
    (l6 : x6 < M) : x6 = x % l := by
  have ha : a = 0 := carry_zero (by omega_using [hx, hT, hM, hW, e3])
  have hb : b = 0 := carry_zero (by omega_using [hx, hT, hM, hW, e3])
  subst ha hb
  have hc : c = 0 := carry_zero (by omega_using [hx, hT, hC, hM, hW, e3, e4])
  subst hc
  simp only [W7_zero, Nat.add_zero] at e3 e4
  have key : x6 < l ∧ (x = x6 ∨ x = x6 + l) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with rfl | rfl <;>
        simp only [Nat.sub_zero, Nat.sub_self, Nat.one_mul, Nat.zero_mul, W7_zero, hW] at e5 e6 <;> omega_arith
  obtain ⟨hl, h | h⟩ := key
  · rw [h, Nat.mod_eq_of_lt hl]
  · rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hl]

/-- **One word**: the remainder `r < L` and the next word `w` in `r19` become `(w + 2⁶⁴ r) mod L`. -/
theorem wordFold_ok (hC : CRegs s) (hr : R7 s < L) :
    WP isa (.block wordFold) s fun t =>
      R7 t = ((s.gpr .r19).toNat + 2 ^ 64 * R7 s) % L ∧ Rest foldClob s t ∧ t.mem = s.mem := by
  obtain ⟨h11, -, hlt, hmod⟩ := fold_words _ _ _ _ _ _ _ _ (s.gpr .r19).isLt (s.gpr .r3).isLt (s.gpr .r4).isLt
    (s.gpr .r5).isLt (s.gpr .r7).isLt (s.gpr .r8).isLt (s.gpr .r10).isLt (s.gpr .r11).isLt hr
  unfold wordFold
  simp only [List.append_assoc]
  refine WP.append (foldPrep_ok h11) fun s1 ⟨e12, e1, k1, m1⟩ => ?_
  have hC1 := hC.of_rest k1 (by decide)
  refine WP.append (foldLow_ok hC1) fun s2 ⟨a, e2, k2, m2⟩ => ?_
  have hC2 := hC1.of_rest k2 (by decide)
  refine WP.append (foldHigh_ok hC2) fun s3 ⟨b, e3, k3, m3⟩ => ?_
  have hC3 := hC2.of_rest k3 (by decide)
  refine WP.append (foldAddC_ok hC3) fun s4 ⟨c, e4, k4, m4⟩ => ?_
  have hC4 := hC3.of_rest k4 (by decide)
  refine WP.append foldMask_ok fun s5 ⟨h12, e5, l5, k5, m5⟩ => ?_
  have hC5 := hC4.of_rest k5 (by decide)
  rw [k2.gpr .r12 (by decide)] at e3
  have hm := mul_words (s1.gpr .r12).toNat
  -- `x = l + h c`, and what the sums leave.
  have hx : R7 s1 + (s1.gpr .r12).toNat * cL < 2 * L := by rw [e1, e12]; exact hlt
  have hx' : (R7 s1 + (s1.gpr .r12).toNat * cL) % L = ((s.gpr .r19).toNat + 2 ^ 64 * R7 s) % L := by
    rw [e1, e12]; exact hmod
  have e3' : R7 s3 + W7 a + W7 b = R7 s1 + (s1.gpr .r12).toNat * cL := by omega_using [e2, e3, hm]
  rw [← hx']
  have x4 : R7 s4 < 2 * top (2 ^ 62) := by
    have := W7_one; have := L_top; have := cL_lt_L
    omega_using [hx, e3', e4, L_top, cL_lt_L]
  have hu : (s4.gpr .r11).toNat / 2 ^ 62 ≤ 1 := by
    rcases Nat.lt_or_ge (s4.gpr .r11).toNat (2 * 2 ^ 62) with h | h
    · omega_using [h]
    · have := top_mono h
      have := top_le (s4.gpr .r3).toNat (s4.gpr .r4).toNat (s4.gpr .r5).toNat (s4.gpr .r7).toNat
        (s4.gpr .r8).toNat (s4.gpr .r10).toNat (s4.gpr .r11).toNat
      have := top_63
      exact absurd x4 (by unfold R7; omega_arith)
  refine WP.mono (foldSubC_ok hC5 hu h12) fun t ⟨d, hd, e6, k6, m6⟩ => ⟨?_, ?_, ?_⟩
  · refine fold_final hx L_top cL_lt_L W7_one rfl e3' e4 hu ?_ (val7_lt (s5.gpr .r3).isLt (s5.gpr .r4).isLt
      (s5.gpr .r5).isLt (s5.gpr .r7).isLt (s5.gpr .r8).isLt (s5.gpr .r10).isLt l5) hd e6 (R7_lt t)
    rw [e5]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with h | h <;> rw [h]
    · rw [Nat.zero_mul]; rfl
    · rw [Nat.one_mul, Nat.mul_one]
  · exact k1.trans ((k2.mono (by decide)).trans ((k3.mono (by decide)).trans ((k4.mono (by decide)).trans
      ((k5.mono (by decide)).trans (k6.mono (by decide))))))
  · rw [m6, m5, m4, m3, m2, m1]

end

end VG.Proof.Ed448.PPC64LE
