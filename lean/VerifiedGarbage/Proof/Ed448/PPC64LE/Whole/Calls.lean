module

import VerifiedGarbage.Proof.Ed448.PPC64LE.BaseVerified
public import VerifiedGarbage.Proof.X25519.PPC64LE.Product
public import VerifiedGarbage.Proof.Ed25519.PPC64LE.ScalarReduce
import VerifiedGarbage.Proof.X448.PPC64LE.Product
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
public import VerifiedGarbage.Proof.X448.PPC64LE.Slots
import VerifiedGarbage.Proof.X448.PPC64LE.Freeze
public import VerifiedGarbage.Proof.Ed448.Scalar
import VerifiedGarbage.Proof.Ed448.Binary
public import VerifiedGarbage.Proof.X25519.Bytes
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Framework.PPC64LE.Spill
public import VerifiedGarbage.TCB.PPC64LE.Target
public import VerifiedGarbage.Proof.X448.PPC64LE.Field
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.PPC64LE.Inline
import VerifiedGarbage.Proof.Framework.PPC64LE.CallOf
import VerifiedGarbage.Proof.Ed448.PPC64LE.VDigits
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
public import VerifiedGarbage.Impl.Ed448.PPC64LE.Scalar
public import VerifiedGarbage.Spec.Ed448.Contract
import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Proof.Ed448.PPC64LE.VVerified
public import VerifiedGarbage.Proof.Framework.PPC64LE.Call
public import VerifiedGarbage.Proof.Ed448.PPC64LE.BaseMain
public import VerifiedGarbage.Proof.Ed448.PPC64LE.ScalarBit
import VerifiedGarbage.Proof.X25519.PPC64LE.Pass
import VerifiedGarbage.Proof.X25519.PPC64LE.Mul
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.WriteBytes

/-! ### `Ed448.PPC64LE.ScalarReduce`, which only this module used -/

section

/-! ### `Ed448.PPC64LE.Pack`, which this module and modules that import it used -/

section

/-!
# Ed448 on PPC64LE: remainders to memory outside the working space

`packWords a n` copies the `n` words at `a` of the working space to the
bytes at `r14` (`packWords_ok`), and `packScalar a` the remainder at `a` as
57 bytes: its fourteen words and a zero byte, the encoding of a number below
`2⁴⁴⁸` (`packScalar_ok`).
-/

@[expose] public section

namespace VG.Proof.Ed448.PPC64LE

open VG VG.PPC64LE VG.Impl.Ed448.PPC64LE VG.Proof.X448.PPC64LE
open VG.Proof.X25519.PPC64LE hiding V FS V_lt pass_ok limb_frame

/-- After `k` words of `packWords a n` from `s0`. -/
structure PackInv (b q : Addr) (a : Nat) (s0 : State) (k : Nat) (s : State) : Prop where
  rest : Rest [.r7] s0 s
  frame : Frame [⟨q, 4 * k⟩] s0.mem s.mem
  outs : ∀ j < k, wd s.mem q (4 * j) = limb s0.mem b a j

theorem packWords_ok {b q : Addr} {s0 : State} (hc : Ctx b s0) (h14 : s0.gpr .r14 = q) {a n : Nat}
    (ha : a + 4 * n ≤ 4096) (hn : 4 * n < 2 ^ 15)
    (hw : ∀ k < n, InRegions s0.wr (q + BitVec.ofNat 64 (4 * k)) 4)
    (hd : (⟨q, 4 * n⟩ : Region).Disjoint ⟨b + BitVec.ofNat 64 a, 4 * n⟩) :
    WP isa (.block (packWords a n)) s0 (PackInv b q a s0 n) := by
  refine wp_range_flatMap (M := isa) (PackInv b q a s0) (fun k s hk h => ?_)
    n (Nat.le_refl _) s0 ⟨Rest.refl _ _, Frame.refl _ _, fun j hj => by omega⟩
  have hcs : Ctx b s := hc.of_rest h.rest (by decide)
  unfold packStep
  refine lw0_ok hcs (d := a + 4 * k) (by omega_using [ha, hk]) fun t1 v1 => ?_
  refine wp_sw (a := q + BitVec.ofNat 64 (4 * k)) (by decide) (by omega_using [ha, hk])
    (by rw [v1.other _ (by decide), h.rest.gpr _ (by decide), h14])
    (by rw [v1.wr, h.rest.wr]; exact hw k hk) fun t2 v2 => WP.block_nil ?_
  have em : t2.mem = s.mem.writeW (q + BitVec.ofNat 64 (4 * k)) ((t1.gpr .r7).setWidth 32) := by
    rw [v2.mem, v1.mem]
  have hsrc : wd s.mem b (a + 4 * k) = limb s0.mem b a k := by
    refine wd_frame h.frame fun r hr => ?_
    rw [List.mem_singleton.mp hr]
    refine fun x hx hx' => hd x ?_ ?_
    · exact Region.sub_prefix (by omega_using [hk]) x hx'
    · exact Offset.sub b (d := a + 4 * k) (n := 4) (e := a) (k := 4 * n) (by omega_using []) (by omega_using [hk]) x hx
  refine ⟨h.rest.trans ((v1.rest (by decide)).trans (v2.rest _)), ?_, fun j hj => ?_⟩
  · rw [em]
    refine (h.frame.sub fun r hmem => ⟨_, List.mem_singleton_self _, ?_⟩).writeW
      (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using []) (by omega_using [ha, hk]))
    rw [List.mem_singleton.mp hmem]
    exact Region.sub_prefix (by omega_using [])
  · rw [em]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [wd_write_other _ _ _ (by omega_using [hj]) (by omega_arith) (by omega_using [ha, hk])]
      exact h.outs j hj
    · rw [wd_write_self, toNat_lo32, v1.gpr, toNat_ext32, Nat.mod_eq_of_lt (BitVec.isLt _)]
      exact hsrc

theorem pow448_256 : (256 : Nat) ^ 56 = 2 ^ 224 * 2 ^ 224 := by decide +kernel

/-- The 57 bytes of a number below `2⁴⁴⁸`: its 56 bytes and a zero byte. -/
theorem encodeLE_57_zero {x : Nat} (hx : x < 2 ^ 224 * 2 ^ 224) :
    Spec.Ed448.encodeLE 57 x = Proof.X25519.leBytes 56 x ++ [0] := by
  rw [Proof.Ed448.encodeLE_eq, show 57 = 56 + 1 from rfl, Proof.X25519.leBytes_add, Proof.Ed448.leBytes_one,
    Nat.div_eq_of_lt (by rw [pow448_256]; exact hx)]
  rfl

/-- **The remainder at `a`** as the 57 bytes at `r14`. -/
theorem packScalar_ok {b q : Addr} {s0 : State} (hc : Ctx b s0) (h14 : s0.gpr .r14 = q) {a : Nat}
    (ha : a + 56 ≤ 4096) (hw : (⟨q, 57⟩ : Region) ∈ s0.wr)
    (hd : (⟨q, 57⟩ : Region).Disjoint ⟨b + BitVec.ofNat 64 a, 56⟩) :
    WP isa (.block (packScalar a)) s0 fun t =>
      Rest [.r7] s0 t ∧ Frame [⟨q, 57⟩] s0.mem t.mem ∧
      Spec.Ed448.bytesAt t.mem q 57 = Spec.Ed448.encodeLE 57 (V s0.mem b a) := by
  unfold packScalar
  refine WP.append (packWords_ok hc h14 (n := 14) (by omega_using [ha]) (by decide)
    (fun k hk => in_base hw (by omega_using [hk]) (by omega_using [hk]))
    (hd.sub_left (Region.sub_prefix (by decide)))) fun s1 h1 => ?_
  refine wp_li (by decide) fun s2 u2 => ?_
  refine wp_stb (a := q + BitVec.ofNat 64 56) (by decide) (by decide)
    (by rw [u2.other _ (by decide), h1.rest.gpr _ (by decide), h14])
    (by rw [u2.wr, h1.rest.wr]; exact in_base hw (by decide) (by decide)) fun s3 u3 => WP.block_nil ?_
  have hm3 : s3.mem = s1.mem.writeW (q + BitVec.ofNat 64 56) (0 : BitVec 8) := by
    rw [u3.mem, u2.gpr, u2.mem]; rfl
  refine ⟨h1.rest.trans ((u2.rest (by decide)).trans (u3.rest _)), ?_, ?_⟩
  · rw [hm3]
    exact (h1.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by decide)⟩).writeW
      (List.mem_singleton_self _) _ (Offset.contains_base _ (n := 8 / 8) (by decide) (by decide))
  · have hlt := V_lt s0.mem b a
    rw [encodeLE_57_zero hlt, show (57 : Nat) = 56 + 1 from rfl, Proof.Ed448.bytesAt_eq,
      Proof.X25519.bytesAt_add, ← Proof.Ed448.bytesAt_eq]
    congr 1
    · have f3 : Frame [⟨q + BitVec.ofNat 64 56, 1⟩] s1.mem s3.mem := by
        rw [hm3]
        exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _
          (Region.contains_self _ (8 / 8))
      have e : ∀ j < 14, wd s3.mem q (4 * j) = limb s0.mem b a j := fun j hj => by
        rw [wd_frame f3 fun r hr => by
          rw [List.mem_singleton.mp hr]
          exact Offset.disjoint q (d := 4 * j) (n := 4) (e := 56) (k := 1) (.inl (by omega_using [hj])) (by omega_using [hj]) (by omega_using [])]
        exact h1.outs j hj
      exact bytesAt_words14 _ _ e
    · show [s3.mem (q + BitVec.ofNat 64 56 + BitVec.ofNat 64 0)] = [0]
      rw [hm3, VG.WriteBytes.writeW8_apply]
      exact congrArg (· :: []) (ite_eq_left (by simp))

end VG.Proof.Ed448.PPC64LE

end

end

section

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

end

end

/-! ### `Ed448.PPC64LE.ScalarLoop`, which this module and modules that import it used -/

section

/-!
# Ed448 on PPC64LE: an integer of `N` bytes modulo `L`

`scalarEngineCall N` starts from the bytes above the last whole word of the
`N` at `r14` (`top_ok`) and calls the reduction, which reads the words below
them from the top, each folded into the remainder (`scalarWord_ok`), and
stores the integer modulo `L` at `SR` (`engine_ok`). It writes no memory
before that store, so the input may be anywhere readable.
-/

@[expose] public section

namespace VG.Proof.Ed448.PPC64LE

open VG VG.PPC64LE VG.Impl.Ed448.PPC64LE VG.Proof.X448.PPC64LE
open VG.Proof.X25519.PPC64LE hiding V FS V_lt pass_ok limb_frame
open VG.Proof.Ed25519.PPC64LE (wp_w movImm64_ok)
open VG.Impl.Ed25519.PPC64LE (movImm64)
open VG.Spec.Ed448 (L decodeLE bytesAt)

/-- What the reduction writes: the remainder. -/
abbrev RD (b : Addr) : List Region := [⟨b + BitVec.ofNat 64 SR, 56⟩]

/-- The registers the reduction writes. -/
abbrev engClob : List Reg := [.r3, .r4, .r5, .r7, .r8, .r10, .r11, .r12, .r15, .r18, .r19, .r28, .r29, .r30, .r31]

/-- The registers its call writes. -/
abbrev callClob : List Reg := .r0 :: .r9 :: engClob

theorem bytesAt_length (m : Mem) (p : Addr) (n : Nat) : (bytesAt m p n).length = n := by
  simp only [bytesAt, List.length_map, List.length_range]

/-- The bytes from `d` up: the `k` lowest of them, and `256ᵏ` times the others. -/
theorem decode_split (m : Mem) (p : Addr) (k n : Nat) :
    decodeLE (bytesAt m p (k + n)) =
      decodeLE (bytesAt m p k) + 256 ^ k * decodeLE (bytesAt m (p + BitVec.ofNat 64 k) n) := by
  rw [show bytesAt m p (k + n) = bytesAt m p k ++ bytesAt m (p + BitVec.ofNat 64 k) n from
    Proof.X25519.bytesAt_add m p k n, Proof.Ed448.decodeLE_append, bytesAt_length]

/-- The input from word `k` up: that word, and `2⁶⁴` times what is above it. -/
theorem words_step (m : Mem) (p : Addr) {N k : Nat} (hk : 8 * (k + 1) ≤ N) :
    decodeLE (bytesAt m (p + BitVec.ofNat 64 (8 * k)) (N - 8 * k)) =
      (m.readW (p + BitVec.ofNat 64 (8 * k)) 64).toNat +
        2 ^ 64 * decodeLE (bytesAt m (p + BitVec.ofNat 64 (8 * (k + 1))) (N - 8 * (k + 1))) := by
  have hw : decodeLE (bytesAt m (p + BitVec.ofNat 64 (8 * k)) 8) =
      (m.readW (p + BitVec.ofNat 64 (8 * k)) 64).toNat := by
    rw [Proof.Ed448.decodeLE_eq]; exact Proof.X25519.leNum_bytesAt_64 m _
  rw [show N - 8 * k = 8 + (N - 8 * (k + 1)) by omega_using [hk], decode_split, hw, Offset.add_add]
  rfl

theorem mod_inner (w a : Nat) : (w + 2 ^ 64 * (a % L)) % L = (w + 2 ^ 64 * a) % L := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

section
variable {b : Addr}

/-- The constants, and the first remainder: `r3`, below six zero words. -/
theorem init_ok {s : State} :
    WP isa (.block scalarInit) s fun t =>
      R7 t = (s.gpr .r3).toNat ∧ CRegs t ∧ Rest engClob s t ∧ t.gpr .r15 = s.gpr .r15 ∧ t.mem = s.mem := by
  unfold scalarInit
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine wp_li (by decide) fun s1 u1 => wp_li (by decide) fun s2 u2 => wp_li (by decide) fun s3 u3 =>
    wp_li (by decide) fun s4 u4 => wp_li (by decide) fun s5 u5 => wp_li (by decide) fun s6 u6 =>
    movImm64_ok fun s7 u7 => movImm64_ok fun s8 u8 => movImm64_ok fun s9 u9 => ?_
  rw [← List.append_nil (movImm64 .r31 (cWord 3))]
  refine movImm64_ok fun s10 u10 => WP.block_nil ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals try simp (disch := decide) only [R7, val7, u10.gpr, u10.other, u9.gpr, u9.other, u8.gpr, u8.other,
    u7.gpr, u7.other, u6.gpr, u6.other, u5.gpr, u5.other, u4.gpr, u4.other, u3.gpr, u3.other, u2.gpr,
    u2.other, u1.gpr, u1.other, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  · exact (u1.rest (by decide)).trans ((u2.rest (by decide)).trans ((u3.rest (by decide)).trans
      ((u4.rest (by decide)).trans ((u5.rest (by decide)).trans ((u6.rest (by decide)).trans
      ((u7.rest (by decide)).trans ((u8.rest (by decide)).trans ((u9.rest (by decide)).trans
      (u10.rest (by decide))))))))))
  · rw [u10.mem, u9.mem, u8.mem, u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]

/-- One word: `r15` counted down by 8, the word at `r14 + r15` folded into the remainder. -/
theorem scalarWord_ok {s : State} {p : Addr} (h14 : s.gpr .r14 = p) {k : Nat}
    (h15 : s.gpr .r15 = BitVec.ofNat 64 (8 * (k + 1))) (hC : CRegs s)
    (hin : InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 (8 * k)) 8) (hr : R7 s < L) :
    WP isa (.block scalarWord) s fun t =>
      R7 t = ((s.mem.readW (p + BitVec.ofNat 64 (8 * k)) 64).toNat + 2 ^ 64 * R7 s) % L ∧
      t.gpr .r15 = BitVec.ofNat 64 (8 * k) ∧ CRegs t ∧ Rest engClob s t ∧ t.mem = s.mem := by
  unfold scalarWord scalarLoad
  simp only [List.cons_append, List.nil_append]
  refine wp_subi (by decide) (by decide) fun s1 u1 => wp_add fun s2 u2 => ?_
  have e15 : s1.gpr .r15 = BitVec.ofNat 64 (8 * k) := by
    rw [u1.gpr, h15, show 8 * (k + 1) = 8 * k + 8 by omega_using [], BitVec.ofNat_add, BitVec.add_sub_cancel]
  have e18 : s2.gpr .r18 + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 (8 * k) := by
    rw [BitVec.add_zero, u2.gpr, u1.other _ (by decide), h14, e15]
  refine wp_w (exec_load_d (by decide) ⟨by decide, by decide⟩
    (by rw [e18, u2.rd, u2.wr, u1.rd, u1.wr]; exact hin)) fun s3 u3 _ => ?_
  have k3 : Rest [.r15, .r18, .r19] s s3 :=
    (u1.rest (by decide)).trans ((u2.rest (by decide)).trans (u3.rest (by decide)))
  have m3 : s3.mem = s.mem := by rw [u3.mem, u2.mem, u1.mem]
  have r3 : R7 s3 = R7 s := by
    simp only [R7, k3.gpr .r3 (by decide), k3.gpr .r4 (by decide), k3.gpr .r5 (by decide),
      k3.gpr .r7 (by decide), k3.gpr .r8 (by decide), k3.gpr .r10 (by decide), k3.gpr .r11 (by decide)]
  have hC3 := hC.of_rest k3 (by decide)
  refine WP.mono (wordFold_ok hC3 (by rw [r3]; exact hr)) fun t ⟨vt, kt, mt⟩ =>
      ⟨?_, ?_, hC3.of_rest kt (by decide), (k3.mono (by decide)).trans (kt.mono (by decide)), by rw [mt, m3]⟩
  · rw [vt, r3, u3.gpr, e18, u2.mem, u1.mem]
  · rw [kt.gpr _ (by decide), u3.other _ (by decide), u2.other _ (by decide), e15]

theorem colsV_val7 (f : Nat → Nat) : colsV f 7 = val7 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) := by
  simp only [colsV, val7]
  omega_arith

/-- The remainder, stored at `SR`. -/
theorem store_ok {s : State} (hc : Ctx b s) :
    WP isa (.block scalarStore) s fun t =>
      V t.mem b SR = R7 s ∧ Rest [] s t ∧ Frame (RD b) s.mem t.mem := by
  unfold scalarStore
  have hS : SR = 0 := rfl
  refine sd0_ok hc (by omega_using [hS]) (by omega_using [hS]) fun s1 u1 => ?_
  have hc1 : Ctx b s1 := hc.of_rest (u1.rest []) (by decide)
  refine sd0_ok hc1 (by omega_using [hS]) (by omega_using [hS]) fun s2 u2 => ?_
  have hc2 : Ctx b s2 := hc1.of_rest (u2.rest []) (by decide)
  refine sd0_ok hc2 (by omega_using [hS]) (by omega_using [hS]) fun s3 u3 => ?_
  have hc3 : Ctx b s3 := hc2.of_rest (u3.rest []) (by decide)
  refine sd0_ok hc3 (by omega_using [hS]) (by omega_using [hS]) fun s4 u4 => ?_
  have hc4 : Ctx b s4 := hc3.of_rest (u4.rest []) (by decide)
  refine sd0_ok hc4 (by omega_using [hS]) (by omega_using [hS]) fun s5 u5 => ?_
  have hc5 : Ctx b s5 := hc4.of_rest (u5.rest []) (by decide)
  refine sd0_ok hc5 (by omega_using [hS]) (by omega_using [hS]) fun s6 u6 => ?_
  have hc6 : Ctx b s6 := hc5.of_rest (u6.rest []) (by decide)
  refine sd0_ok hc6 (by omega_using [hS]) (by omega_using [hS]) fun s7 u7 => WP.block_nil ⟨?_, ?_, ?_⟩
  · rw [V_eq_cols, colsV_val7]
    simp only [ew, R7, u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem, u6.gpr, u5.gpr, u4.gpr,
      u3.gpr, u2.gpr, u1.gpr, hS, Nat.reduceMul, Nat.reduceAdd]
    simp (disch := omega_using []) only [dw_write_self, dw_write_other]
  · exact ⟨fun r _ => by rw [u7.gpr, u6.gpr, u5.gpr, u4.gpr, u3.gpr, u2.gpr, u1.gpr],
      by rw [u7.rd, u6.rd, u5.rd, u4.rd, u3.rd, u2.rd, u1.rd],
      by rw [u7.wr, u6.wr, u5.wr, u4.wr, u3.wr, u2.wr, u1.wr],
      by rw [u7.sp, u6.sp, u5.sp, u4.sp, u3.sp, u2.sp, u1.sp]⟩
  · rw [u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]
    have hw : ∀ d, d + 8 ≤ 56 → ∀ {m m' : Mem}, Frame (RD b) m m' →
        ∀ v : BitVec 64, Frame (RD b) m (m'.writeW (b + BitVec.ofNat 64 (SR + d)) v) :=
      fun d h _ _ f v => f.writeW (List.mem_singleton_self _) _
        (Offset.contains b (by omega_using []) (by omega_using [h]) (by omega_using [h, hS]))
    exact hw 48 (by decide) (hw 40 (by decide) (hw 32 (by decide) (hw 24 (by decide) (hw 16 (by decide)
      (hw 8 (by decide) (hw 0 (by decide) (Frame.refl _ _) _) _) _) _) _) _) _

/-- After the words from `n` up: the remainder of the integer they and the bytes above them make. -/
structure EngInv (p : Addr) (N n0 : Nat) (s0 : State) (n : Nat) (t : State) : Prop where
  le : 8 * n ≤ N
  cnt : n ≤ n0
  rest : Rest engClob s0 t
  mem : t.mem = s0.mem
  r15 : t.gpr .r15 = BitVec.ofNat 64 (8 * n)
  regs : CRegs t
  val : R7 t = decodeLE (bytesAt s0.mem (p + BitVec.ofNat 64 (8 * n)) (N - 8 * n)) % L

/-- **The `N` bytes at `r14`**, modulo `L`, into `SR`: `n` words, and the bytes above them in `r3`. -/
theorem engine_ok {N n : Nat} (hn : 1 ≤ n) (hnN : 8 * n ≤ N) (hN' : N < 2 ^ 15) {s : State} (hc : Ctx b s)
    (h15 : s.gpr .r15 = BitVec.ofNat 64 (8 * n)) {p : Addr} (h14 : s.gpr .r14 = p)
    (h3 : (s.gpr .r3).toNat = decodeLE (bytesAt s.mem (p + BitVec.ofNat 64 (8 * n)) (N - 8 * n)))
    (hin : ∀ k < n, InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 (8 * k)) 8) :
    WP isa scalarEngine s fun t =>
      Rest engClob s t ∧ Frame (RD b) s.mem t.mem ∧ V t.mem b SR = decodeLE (bytesAt s.mem p N) % L := by
  unfold scalarEngine
  refine WP.seq (WP.mono init_ok fun s1 ⟨v1, c1, k1, t15, m1⟩ => ?_)
  have i1 : EngInv p N n s n s1 := ⟨hnN, Nat.le_refl _, k1, m1, by rw [t15, h15], c1, by
    have := (s.gpr .r3).isLt
    rw [v1, ← h3, Nat.mod_eq_of_lt (Nat.lt_trans this (by decide +kernel))]⟩
  refine WP.seq (WP.mono (WP.loop (M := isa) (fun j t => 1 ≤ j ∧ EngInv p N n s j t)
    (Q := fun t => EngInv p N n s 0 t) ?_ n s1 ⟨hn, i1⟩) fun t ht => ?_)
  · intro j t ⟨hj, h⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega_using [hj]⟩
    have hle := h.le
    have hr : R7 t < L := by rw [h.val]; exact Nat.mod_lt _ Proof.Ed448.order_pos
    have hkn : k < n := h.cnt
    refine WP.mono (scalarWord_ok (p := p) (k := k) (by rw [h.rest.gpr _ (by decide), h14]) h.r15
      h.regs (by rw [h.rest.rd, h.rest.wr]; exact hin k hkn) hr) fun t' ⟨vt, r15, ct, kt, mt⟩ => ?_
    have i' : EngInv p N n s k t' := ⟨by omega_using [hle], Nat.le_of_lt hkn, h.rest.trans kt, by rw [mt, h.mem], r15, ct, by
      rw [vt, h.val, h.mem, words_step _ _ hle, mod_inner]⟩
    rw [eval_nonzero, r15]
    by_cases hk0 : k = 0
    · subst hk0
      exact .inl ⟨by decide, i'⟩
    · have h8 : 8 * k ≠ 0 := by omega_using [hk0]
      exact .inr ⟨by rw [ofNat_ne_zero (by omega_using [hle, hN'])]; simp [h8], k, by omega_using [],
        ⟨by omega_using [hk0], i'⟩⟩
  · refine WP.mono (store_ok (hc.of_rest ht.rest (by decide))) fun u ⟨vu, ru, fu⟩ =>
      ⟨ht.rest.trans (ru.mono (by decide)), by rw [← ht.mem]; exact fu, ?_⟩
    rw [vu, ht.val, Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- After `i` of the `m` bytes above the words, from the top. -/
structure TopInv (p : Addr) (N : Nat) (s0 : State) (i : Nat) (t : State) : Prop where
  rest : Rest [.r3, .r4] s0 t
  mem : t.mem = s0.mem
  val : (t.gpr .r3).toNat = decodeLE (bytesAt s0.mem (p + BitVec.ofNat 64 (N - i)) i)

/-- The bytes above the last whole word. -/
theorem top_ok {N : Nat} (hN' : N < 2 ^ 15) {s : State} {p : Addr} (h14 : s.gpr .r14 = p)
    (hin : ∀ i < N, InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 i) 1) :
    WP isa (.block (scalarTop N)) s (TopInv p N s (N % 8)) := by
  unfold scalarTop
  refine wp_li (by decide) fun s1 u1 => ?_
  refine wp_range_flatMap (M := isa) (TopInv p N s) (fun i t hi h => ?_) (N % 8) (Nat.le_refl _) s1
    ⟨u1.rest (by decide), u1.mem, by rw [u1.gpr]; rfl⟩
  have hi8 : i < 8 := by omega_using [hi]
  have hiN : i < N := by omega_using [hi]
  refine wp_lsl (by decide) fun t1 v1 => ?_
  have k1 : Rest [.r3, .r4] s t1 := h.rest.trans (v1.rest (by decide))
  refine wp_lbz (a := p + BitVec.ofNat 64 (N - 1 - i)) (by decide) (by omega_using [hN'])
    (by rw [k1.gpr _ (by decide), h14]) (by rw [k1.rd, k1.wr]; exact hin _ (by omega_using [hiN])) fun t2 v2 =>
    wp_add fun t3 v3 => WP.block_nil ⟨?_, ?_, ?_⟩
  · exact k1.trans ((v2.rest (by decide)).trans (v3.rest (by decide)))
  · rw [v3.mem, v2.mem, v1.mem, h.mem]
  · have hv := h.val
    have hlt := Proof.Ed448.decodeLE_lt' (bytesAt s.mem (p + BitVec.ofNat 64 (N - i)) i)
    rw [bytesAt_length, ← hv] at hlt
    have hpow : (256 : Nat) ^ i ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega_using [hi])
    have hw := (s.mem (p + BitVec.ofNat 64 (N - 1 - i))).isLt
    rw [show N - (i + 1) = N - 1 - i by omega_using [], show i + 1 = 1 + i from Nat.add_comm _ _, decode_split,
      Offset.add_add, show N - 1 - i + 1 = N - i by omega_using [hiN], ← hv]
    have e1 : decodeLE (bytesAt s.mem (p + BitVec.ofNat 64 (N - 1 - i)) 1) =
        (s.mem (p + BitVec.ofNat 64 (N - 1 - i))).toNat := by
      simp [bytesAt, decodeLE]
    rw [e1, v3.gpr, v2.gpr, v2.other _ (by decide), v1.gpr, v1.mem, h.mem, BitVec.toNat_add,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega_using [hlt, hpow, hw]

private theorem engineCall_ok {N : Nat} (hN : 8 ≤ N) (hN' : N < 2 ^ 15)
    (hl : lrSafe (.block (scalarTop N)) = true)
    {s : State} (hc : Ctx b s) {p : Addr} (hp : s.gpr .r14 = p)
    (hin : ∀ d n, d + n ≤ N → InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 d) n) :
    WP isa (scalarEngineCall N) s fun t =>
      Rest callClob s t ∧
      Frame (RD b) s.mem t.mem ∧ t.lr = s.lr ∧ V t.mem b SR = decodeLE (bytesAt s.mem p N) % L := by
  unfold scalarEngineCall
  refine WP.seq (WP.append (WP.keepLr hl (top_ok hN' hp fun i hi => hin i 1 hi)) fun s₀ ⟨l₀, h₀⟩ =>
    wp_mflr fun s₁ u₁ => wp_li (by omega_using [hN']) fun s₂ u₂ => WP.block_nil ?_)
  have setup : Rest [.r3, .r4, .r9, .r15] s s₂ :=
    (h₀.rest.mono (by decide)).trans ((u₁.rest (by decide)).trans (u₂.rest (by decide)))
  have mem₂ : s₂.mem = s.mem := u₂.mem.trans (u₁.mem.trans h₀.mem)
  have ctx₂ := hc.of_rest setup (by decide)
  have entry : Rest linkRegs s₂ s₂.callEntry :=
    ⟨fun r h => State.callEntry_gpr _ h, rfl, rfl, rfl⟩
  refine WP.seq (WP.callSafe (by decide +kernel) (WP.mono
    (engine_ok (p := p) (N := N) (n := N / 8) (by omega_using [hN]) (by omega_using []) hN' (ctx₂.of_rest entry (by decide))
      (by rw [entry.gpr _ (by decide), u₂.gpr]) (by rw [entry.gpr _ (by decide), setup.gpr _ (by decide), hp])
      (by
        rw [entry.gpr _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h₀.val, State.callEntry_mem,
          mem₂, show N - 8 * (N / 8) = N % 8 by omega_using [], show N - N % 8 = 8 * (N / 8) by omega_using []])
      (fun i hi => by rw [entry.rd, entry.wr, setup.rd, setup.wr]; exact hin _ 8 (by omega_using [hi])))
    fun u ⟨ru, fu, vu⟩ => ?_))
  refine wp_mtlr fun t gt mt rt wt st lt => WP.block_nil ?_
  have kept : Rest callClob s u :=
    (setup.mono (by decide)).trans ((entry.mono (by decide)).trans (ru.mono (by decide)))
  refine ⟨⟨fun r h => by rw [gt]; exact kept.gpr r h, rt.trans kept.rd, wt.trans kept.wr, st.trans kept.sp⟩,
    ?_, ?_, ?_⟩
  · rw [mt, ← mem₂]; exact fu
  · rw [lt, ru.gpr _ (by decide), entry.gpr _ (by decide), u₂.other _ (by decide), u₁.gpr, l₀]
  · rw [mt, vu, State.callEntry_mem, mem₂]

end

end VG.Proof.Ed448.PPC64LE

end

end

/-!
# `vg_ed448_scalar_reduce` on PPC64LE: correctness

The function saves the nonvolatile registers it uses at `SAVE` of `scratch`
(`saveList`, by `Spill`), reduces the 114 bytes of `wide` into `SR`
(`engine_ok`), writes `SR` to `out` as 57 bytes (`packScalar_ok`), and
restores the registers.
-/

@[expose] public section

namespace VG.Proof.Ed448.PPC64LE

open VG VG.PPC64LE VG.Impl.Ed448.PPC64LE VG.Proof.X448.PPC64LE
open VG.Proof.X25519.PPC64LE hiding V FS V_lt pass_ok limb_frame
open VG.Spec.Ed448 (L decodeLE bytesAt)

/-! ## The saved registers -/

/-- The registers the scalar functions save, and their slots. -/
def saveList : List (Reg × Nat) := (List.range 12).map fun i => (savedRegs.getD i .r14, SAVE + 8 * i)

theorem scalarSave_eq (b : Reg) : scalarSave b = Spill.saveCode b saveList := by
  simp only [scalarSave, Spill.saveCode, saveList, List.map_map]; rfl

theorem scalarRestore_eq : scalarRestore = Spill.restoreCode .r6 saveList := by
  simp only [scalarRestore, Spill.restoreCode, saveList, List.map_map]; rfl

theorem saveList_fits : ∀ p ∈ saveList, p.2 % 8 = 0 ∧ p.2 < 32768 := by decide

theorem saveList_in : ∀ p ∈ saveList, SAVE ≤ p.2 ∧ p.2 + 8 ≤ SAVE + 96 := by decide

theorem saveList_restorable : Spill.Restorable .r6 saveList := by decide

theorem saveList_regs : saveList.map Prod.fst = savedRegs := by decide

theorem SAVE_eq : SAVE = 1064 := rfl
theorem SR_eq : SR = 0 := rfl

/-- The bytes of a buffer apart from the working space, through a frame in it. -/
theorem bytesAt_keep {m m' : Mem} {rs : List Region} (hf : Frame rs m m') {p b : Addr} {n : Nat}
    (hd : (⟨p, n⟩ : Region).Disjoint ⟨b, 8192⟩) (hs : ∀ r ∈ rs, Region.Sub r ⟨b, 8192⟩)
    (hn : n < 2 ^ 64) : bytesAt m' p n = bytesAt m p n := by
  simp only [bytesAt, List.map_inj_left]
  intro i hi
  have hi := List.mem_range.mp hi
  exact hf _ fun r hr hc => hd _ (Offset.contains_base _ (by omega_arith) (by omega_arith)) (hs r hr _ hc)

/-! ## The function -/

/-- The precondition, by register: `out` in `r3`, `wide` in `r4`, `scratch` in `r5`. -/
structure ReducePre (s : State) : Prop where
  rd : s.rd = [⟨s.gpr .r4, 114⟩]
  wr : s.wr = [⟨s.gpr .r3, 57⟩, ⟨s.gpr .r5, 8192⟩]
  out_wide : (⟨s.gpr .r3, 57⟩ : Region).Disjoint ⟨s.gpr .r4, 114⟩
  out_ws : (⟨s.gpr .r3, 57⟩ : Region).Disjoint ⟨s.gpr .r5, 8192⟩
  wide_ws : (⟨s.gpr .r4, 114⟩ : Region).Disjoint ⟨s.gpr .r5, 8192⟩

section
variable {b : Addr}

/-- The remainder at `SR` to `out` (in `r27`), and the registers restored. -/
theorem finish_ok {s0 s : State} (hc : Ctx b s) {q : Addr} (h27 : s.gpr .r27 = q)
    (hw : (⟨q, 57⟩ : Region) ∈ s.wr) (hrd : s.rd = s0.rd) (hwr : s.wr = s0.wr)
    (hws : (⟨b, 8192⟩ : Region) ∈ s0.wr)
    (hd : (⟨q, 57⟩ : Region).Disjoint ⟨b, 8192⟩)
    (hsv : Spill.Saved b s0.gpr saveList s.mem)
    (hrest : ∀ r ∈ preserved, r ∉ savedRegs → s.gpr r = s0.gpr r) :
    WP isa (.block scalarFinish) s fun t =>
      (∀ r ∈ preserved, t.gpr r = s0.gpr r) ∧ t.sp = s.sp ∧
      bytesAt t.mem q 57 = Spec.Ed448.encodeLE 57 (V s.mem b SR) := by
  have hS := SR_eq
  have hV := SAVE_eq
  unfold scalarFinish
  rw [scalarRestore_eq]
  simp only [List.cons_append, List.nil_append]
  refine wp_addi (by decide) (by decide) fun s6 u6 => ?_
  have e14' : s6.gpr .r14 = q := by rw [u6.gpr, h27, BitVec.add_zero]
  have hc6 : Ctx b s6 := hc.of_rest (u6.rest (ws := [.r14]) (by decide)) (by decide)
  refine WP.append (packScalar_ok hc6 e14' (a := SR) (by omega_arith) (by rw [u6.wr]; exact hw)
    (hd.sub_right (Offset.sub_base _ (by omega_arith)))) fun s7 ⟨hr7, hf7, hb7⟩ => ?_
  have hsv7 : Spill.Saved b s0.gpr saveList s7.mem := by
    rw [← u6.mem] at hsv
    refine hsv.frame_in (lo := SAVE) (n := 96) saveList_in hf7 fun r hr => ?_
    rw [List.mem_singleton.mp hr]
    exact fun x h₁ h₂ => hd x h₂ (Offset.sub_base _ (by omega_arith) x h₁)
  refine Spill.restore_ok (b := .r6) (B := b) (by decide)
    (by rw [hr7.gpr _ (by decide), u6.other _ (by decide), hc.r6])
    saveList_fits saveList_restorable
    (fun p hpl => by
      rw [hr7.rd, hr7.wr, u6.rd, u6.wr, hrd, hwr]
      exact in_base (List.mem_append_right _ hws) (by have := saveList_in p hpl; omega_arith)
        (by have := saveList_in p hpl; omega_arith)) hsv7 fun s8 h8 => WP.block_nil ⟨fun r hr => ?_, ?_, ?_⟩
  · refine h8.gpr_of ?_
    by_cases hm : r ∈ saveList.map Prod.fst
    · exact .inl hm
    · refine .inr ?_
      rw [saveList_regs] at hm
      have h1 : r ∉ ([.r7] : List Reg) := by revert hr hm; cases r <;> decide
      have h2 : r ∉ ([.r14] : List Reg) := by revert hr hm; cases r <;> decide
      rw [hr7.gpr _ h1, u6.other _ (by simpa using h2)]
      exact hrest r hr hm
  · rw [h8.sp, hr7.sp, u6.sp]
  · rw [h8.mem, hb7, u6.mem]

end

theorem reduce_ok {s : State} (hp : ReducePre s) :
    WP isa scalarReduce s fun t =>
      (∀ r ∈ preserved, t.gpr r = s.gpr r) ∧ t.sp = s.sp ∧ t.lr = s.lr ∧
      bytesAt t.mem (s.gpr .r3) 57 = Spec.Ed448.scalarReduce (bytesAt s.mem (s.gpr .r4) 114) := by
  have hS := SR_eq
  have hD := SD_eq
  have hV := SAVE_eq
  have hws : (⟨s.gpr .r5, 8192⟩ : Region) ∈ s.wr := by rw [hp.wr]; simp
  have hout : (⟨s.gpr .r3, 57⟩ : Region) ∈ s.wr := by rw [hp.wr]; simp
  have hwide : (⟨s.gpr .r4, 114⟩ : Region) ∈ s.rd := by rw [hp.rd]; simp
  unfold scalarReduce scalarReduceSetup
  rw [scalarSave_eq]
  refine WP.seq (Spill.save_ok (b := .r5) (by decide) saveList_fits
    (fun p hpl => in_base hws (by have := saveList_in p hpl; omega_arith) (by have := saveList_in p hpl; omega_arith)) ?_)
  -- The state after the saves.
  let s1 : State := { s with mem := Spill.saveMem s.mem (s.gpr .r5) s.gpr saveList }
  have hsv : Spill.Saved (s.gpr .r5) s.gpr saveList s1.mem := Spill.saveMem_saved (by decide) _ _ _
  have hf1 : Frame [⟨s.gpr .r5, 8192⟩] s.mem s1.mem :=
    Spill.saveMem_frame_base (fun p hpl => by have := saveList_in p hpl; omega_arith) (by decide) _ _ _
  refine wp_addiL (by decide) (by decide) fun s2 u2 l2 => wp_addiL (by decide) (by decide) fun s3 u3 l3 =>
    wp_addiL (by decide) (by decide) fun s4 u4 l4 => WP.block_nil ?_
  have hr4 : Rest [.r6, .r14, .r27] s1 s4 :=
    (u2.rest (by decide)).trans ((u3.rest (by decide)).trans (u4.rest (by decide)))
  have hm4 : s4.mem = s1.mem := by rw [u4.mem, u3.mem, u2.mem]
  have e6 : s4.gpr .r6 = s.gpr .r5 := by
    rw [u4.other _ (by decide), u3.other _ (by decide), u2.gpr, BitVec.add_zero]
  have e27 : s4.gpr .r27 = s.gpr .r3 := by
    rw [u4.other _ (by decide), u3.gpr, u2.other _ (by decide), BitVec.add_zero]
  have e14 : s4.gpr .r14 = s.gpr .r4 := by
    rw [u4.gpr, u3.other _ (by decide), u2.other _ (by decide), BitVec.add_zero]
  have hc4 : Ctx (s.gpr .r5) s4 := ⟨e6, 8192, by decide, by rw [hr4.wr]; exact hws⟩
  -- The bytes of `wide`, kept by the saves.
  have hb1 : bytesAt s4.mem (s.gpr .r4) 114 = bytesAt s.mem (s.gpr .r4) 114 := by
    rw [hm4]
    exact bytesAt_keep hf1 hp.wide_ws (fun r hr => by rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (Nat.le_refl _))
      (by decide)
  refine WP.seq (WP.mono (engineCall_ok (N := 114) (by decide) (by decide) (by decide) hc4 e14
    (fun i n hi => by rw [hr4.rd, hr4.wr]; exact in_base (List.mem_append_left _ hwide) hi (by omega_arith))) fun s5 ⟨hr5, hf5, lr5, hv5⟩ => ?_)
  rw [hb1] at hv5
  have hc5 : Ctx (s.gpr .r5) s5 := hc4.of_rest hr5 (by decide)
  have hsv5 : Spill.Saved (s.gpr .r5) s.gpr saveList s5.mem := by
    rw [← hm4] at hsv
    refine hsv.frame_in (lo := SAVE) (n := 96) saveList_in hf5 fun r hr => ?_
    rw [List.mem_singleton.mp hr]
    exact Offset.disjoint _ (.inr (by omega_arith)) (by omega_arith) (by omega_arith)
  refine WP.mono (WP.keepLr (by decide +kernel) (finish_ok (s0 := s) hc5 (q := s.gpr .r3) (by rw [hr5.gpr _ (by decide), e27])
    (by rw [hr5.wr, hr4.wr]; exact hout) (by rw [hr5.rd, hr4.rd]) (by rw [hr5.wr, hr4.wr]) hws hp.out_ws hsv5
    fun r hr hm => ?_)) fun t ⟨lr, h1, h2, h3⟩ =>
    ⟨h1, by rw [h2, hr5.sp, hr4.sp], by rw [lr, lr5, l4, l3, l2], by rw [h3, hv5]; rfl⟩
  have h3 : r ∉ callClob := by revert hr hm; cases r <;> decide
  have h4 : r ∉ ([.r6, .r14, .r27] : List Reg) := by revert hr hm; cases r <;> decide
  rw [hr5.gpr _ h3, hr4.gpr _ h4]

end VG.Proof.Ed448.PPC64LE

end

end

/-! ### `Ed448.PPC64LE.ScalarVerified`, which only this module used -/

section

/-! ### `Ed448.PPC64LE.ScalarMulAdd`, which only this module used -/

section

/-!
# `vg_ed448_scalar_mul_add` on PPC64LE: correctness

The function saves the nonvolatile registers it uses, reduces `k`, `s` and
`r` modulo `L` into `SK`, `SS` and `SA` (`inputs_ok`, by `engine_ok`),
computes their product row by row at `ACC` (X448's rows, `product_ok`), adds
`SA` (`sum_ok`), stores the sum's 112 bytes at `WIDE`, reduces them modulo
`L` into `SR` (`engine_ok`) and writes `SR` to `out` (`finish_ok`). Below
`SAVE`, it writes only the working space's first 1064 bytes (`LOW`).
-/

@[expose] public section

namespace VG.Proof.Ed448.PPC64LE

open VG VG.PPC64LE VG.Impl.Ed448.PPC64LE VG.Proof.X448.PPC64LE
open VG.Impl.X448.PPC64LE (pass ldSrc addSrc zeroAcc row ACC)
open VG.Proof.X25519.PPC64LE hiding V FS V_lt pass_ok limb_frame ACC_eq RowInv mulPre_ok row_ok
  zeroAcc_ok
open VG.Spec.Ed448 (L decodeLE bytesAt)

theorem SK_eq : SK = 112 := rfl
theorem SS_eq : SS = 168 := rfl
theorem SA_eq : SA = 224 := rfl
theorem WIDE_eq : WIDE = 280 := rfl

theorem rem_SK : Rem SK := ⟨by decide, by decide⟩
theorem rem_SS : Rem SS := ⟨by decide, by decide⟩
theorem rem_SA : Rem SA := ⟨by decide, by decide⟩

/-- What the function writes below `SAVE`. -/
abbrev LOW (b : Addr) : Region := ⟨b, 1064⟩

theorem sub_low (b : Addr) {d n : Nat} (h : d + n ≤ 1064) : Region.Sub ⟨b + BitVec.ofNat 64 d, n⟩ (LOW b) :=
  Offset.sub_base b h

theorem frame_low {b : Addr} {m m' : Mem} {rs : List Region} (hf : Frame rs m m')
    (hs : ∀ r ∈ rs, Region.Sub r (LOW b)) : Frame [LOW b] m m' :=
  hf.sub fun r hr => ⟨_, List.mem_singleton_self _, hs r hr⟩

theorem RD_low {b : Addr} : ∀ r ∈ RD b, Region.Sub r (LOW b) := fun r hr => by
  rw [List.mem_singleton.mp hr]; exact sub_low b (by decide)

theorem low_ws (b : Addr) : Region.Sub (LOW b) ⟨b, 8192⟩ := Region.sub_prefix (by decide)

section
variable {b : Addr}

private def inputWrites (b : Addr) (o : Nat) : List Region :=
  ⟨b + BitVec.ofNat 64 o, 56⟩ :: RD b

private theorem input_low {o : Nat} (ho : o + 56 ≤ 1064) :
    ∀ r ∈ inputWrites b o, Region.Sub r (LOW b) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact sub_low b ho
  · exact RD_low r hr

private theorem input_ok {o : Nat} (ho : 56 ≤ o) (hf : o + 56 ≤ 1064) (ha : o % 4 = 0)
    {s : State} (hc : Ctx b s) (hws : (⟨b, 8192⟩ : Region) ∈ s.wr) {p : Addr} (hp : s.gpr .r14 = p)
    (hin : ∀ d n, d + n ≤ 57 → InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 d) n) :
    WP isa (scalarInput o) s fun t =>
      Rest callClob s t ∧
      Frame (inputWrites b o) s.mem t.mem ∧ t.lr = s.lr ∧
      V t.mem b o = decodeLE (bytesAt s.mem p 57) % L := by
  rw [scalarInput]
  refine WP.seq (WP.mono (engineCall_ok (N := 57) (by decide) (by decide) (by decide) hc hp hin)
    fun u ⟨ru, fu, lu, vu⟩ => ?_)
  have e6 := (ru.gpr .r6 (by decide)).trans hc.r6
  refine WP.mono (WP.keepLr (by rfl) (cp7_core_ok (b := b) (by rw [ru.wr]; exact hws)
    (rs := .r6) (rd := .r6) (so := SR) (d := o) (ps := SR) (pd := o)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega_arith) ha (by rw [e6]) (by rw [e6]) (by decide) (by omega_arith)
    (.inl (by simpa [SR_eq] using ho)))) fun t ⟨lt, rt, ft, vt⟩ => ?_
  refine ⟨ru.trans (rt.mono (by decide)), ?_, lt.trans lu, (cp7_V vt).trans vu⟩
  exact (fu.mono (fun r hr => List.mem_cons_of_mem _ hr)).trans
    (ft.mono (fun r hr => List.mem_cons.mpr (.inl (List.mem_singleton.mp hr))))

/-- `k`, `s` and `r` (at `r14`, `r17` and `r26`) modulo `L` into `SK`, `SS` and `SA`. -/
theorem inputs_ok {s : State} (hc : Ctx b s) (hws : (⟨b, 8192⟩ : Region) ∈ s.wr) {pk ps pr : Addr} (h14 : s.gpr .r14 = pk)
    (h17 : s.gpr .r17 = ps) (h26 : s.gpr .r26 = pr)
    (hk : (⟨pk, 57⟩ : Region) ∈ s.rd) (hs : (⟨ps, 57⟩ : Region) ∈ s.rd) (hr : (⟨pr, 57⟩ : Region) ∈ s.rd)
    (ds : (⟨ps, 57⟩ : Region).Disjoint ⟨b, 8192⟩)
    (dr : (⟨pr, 57⟩ : Region).Disjoint ⟨b, 8192⟩) :
    WP isa scalarInputs s fun t =>
      Rest (.r14 :: callClob) s t ∧ Frame [LOW b] s.mem t.mem ∧ t.lr = s.lr ∧
      V t.mem b SK = decodeLE (bytesAt s.mem pk 57) % L ∧ V t.mem b SS = decodeLE (bytesAt s.mem ps 57) % L ∧
      V t.mem b SA = decodeLE (bytesAt s.mem pr 57) % L := by
  have hK := SK_eq
  have hS := SS_eq
  have hA := SA_eq
  have hD := SD_eq
  have h0 := SR_eq
  obtain inr : ∀ (t : State) (q : Addr), t.rd = s.rd → t.wr = s.wr → (⟨q, 57⟩ : Region) ∈ s.rd →
      ∀ d n, d + n ≤ 57 → InRegions (t.rd ++ t.wr) (q + BitVec.ofNat 64 d) n := fun t q h1 h2 hq d n hn => by
    rw [h1, h2]; exact in_base (List.mem_append_left _ hq) hn (by omega_arith)
  obtain keep : ∀ {m m' : Mem} {o : Nat}, o + 56 ≤ 1064 → Frame (inputWrites b o) m m' → ∀ (q : Addr),
      (⟨q, 57⟩ : Region).Disjoint ⟨b, 8192⟩ → bytesAt m' q 57 = bytesAt m q 57 := fun ho hf q hq =>
    bytesAt_keep hf hq (fun r hr x hx => low_ws b x (input_low ho r hr x hx)) (by decide)
  obtain vkeep : ∀ {m m' : Mem} {o a : Nat}, 112 ≤ o → Rem o → (o + 56 ≤ a ∨ a + 56 ≤ o) → Rem a → Frame (inputWrites b a) m m' →
      V m' b o = V m b o := fun hlow ho hoa ha hf => by
    have := ha.fits; have := ha.sep; have := ho.fits; have := ho.sep
    unfold V
    exact val32_congr (limb_frame hf fun r hr k hk => by
      simp only [inputWrites, RD, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact Offset.disjoint _ (by omega_arith) (by omega_arith) (by omega_arith))
  unfold scalarInputs
  refine WP.seq (WP.mono (input_ok (o := SK) (by decide) (by decide) (by decide) hc hws h14
    (inr s pk rfl rfl hk)) fun s1 ⟨r1, f1, l1, v1⟩ => ?_)
  obtain hc1 : Ctx b s1 := hc.of_rest r1 (by decide)
  refine WP.seq (wp_addiL (by decide) (by decide) fun s2 u2 l2 => WP.block_nil ?_)
  obtain hc2 : Ctx b s2 := hc1.of_rest (u2.rest (ws := [.r14]) (by decide)) (by decide)
  obtain e14 : s2.gpr .r14 = ps := by rw [u2.gpr, r1.gpr _ (by decide), h17, BitVec.add_zero]
  refine WP.seq (WP.mono (input_ok (o := SS) (by decide) (by decide) (by decide) hc2 (by rw [u2.wr, r1.wr]; exact hws) e14
    (inr s2 ps (by rw [u2.rd, r1.rd]) (by rw [u2.wr, r1.wr]) hs))
    fun s3 ⟨r3, f3, l3, v3⟩ => ?_)
  obtain hc3 : Ctx b s3 := hc2.of_rest r3 (by decide)
  refine WP.seq (wp_addiL (by decide) (by decide) fun s4 u4 l4 => WP.block_nil ?_)
  obtain hc4 : Ctx b s4 := hc3.of_rest (u4.rest (ws := [.r14]) (by decide)) (by decide)
  obtain e14' : s4.gpr .r14 = pr := by
    rw [u4.gpr, r3.gpr _ (by decide), u2.other _ (by decide), r1.gpr _ (by decide), h26, BitVec.add_zero]
  refine WP.mono (input_ok (o := SA) (by decide) (by decide) (by decide) hc4 (by rw [u4.wr, r3.wr, u2.wr, r1.wr]; exact hws) e14'
    (inr s4 pr (by rw [u4.rd, r3.rd, u2.rd, r1.rd]) (by rw [u4.wr, r3.wr, u2.wr, r1.wr]) hr))
    fun t ⟨rt, ft, lt, vt⟩ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (r1.mono (by decide)).trans ((u2.rest (by decide)).trans ((r3.mono (by decide)).trans
      ((u4.rest (by decide)).trans (rt.mono (by decide)))))
  · rw [u4.mem] at ft
    rw [u2.mem] at f3
    exact (frame_low f1 (input_low (by omega_arith))).trans ((frame_low f3 (input_low (by omega_arith))).trans
      (frame_low ft (input_low (by omega_arith))))
  · exact lt.trans (l4.trans (l3.trans (l2.trans l1)))
  · rw [vkeep (by decide) rem_SK (by omega_arith) rem_SA ft, u4.mem, vkeep (by decide) rem_SK (by omega_arith) rem_SS f3, u2.mem, v1]
  · rw [vkeep (by decide) rem_SS (by omega_arith) rem_SA ft, u4.mem, v3, u2.mem, keep (by omega_arith) f1 ps ds]
  · rw [vt, u4.mem, keep (by omega_arith) f3 pr dr, u2.mem, keep (by omega_arith) f1 pr dr]

/-- The 28 limbs of the product of `SK` and `SS` at `ACC`. -/
theorem product_ok {s : State} (hc : Ctx b s) :
    WP isa scalarProduct s (RowInv b SK SS s 14) := by
  have hA := ACC_eq
  unfold scalarProduct
  refine WP.seq (WP.mono (mulPre_ok (x := SK) (y := SS) hc) fun s1 h1 => ?_)
  refine WP.loop (M := isa) (fun n s' => ∃ i, n = 14 - i ∧ i < 14 ∧ RowInv b SK SS s i s') ?_ 14 s1
    ⟨0, rfl, by decide, h1⟩
  rintro n s' ⟨i, rfl, hi, hr⟩
  refine WP.mono (row_ok (by decide) (by decide) hi hr) fun s'' ⟨hr', hz⟩ => ?_
  by_cases h14 : i + 1 = 14
  · refine .inl ⟨by rw [eval_nonzero, hz]; simp [h14], ?_⟩
    rw [h14] at hr'; exact hr'
  · exact .inr ⟨by rw [eval_nonzero, hz]; simp; omega_arith, 14 - (i + 1), by omega_arith, i + 1, rfl, by omega_arith, hr'⟩

/-- The sum's limbs: the product plus `SA`, at `ACC`. -/
theorem wideAdd_ok {s : State} (hc : Ctx b s)
    (hb : val32 (accw ACC s.mem b) 28 + V s.mem b SA < 2 ^ 224 * 2 ^ 224 * (2 ^ 224 * 2 ^ 224)) :
    WP isa (.block (([.li .r8 0] : List Instr) ++ pass .r6 ACC (addSrc ACC SA) ++ pass .r6 (ACC + 56) (ldSrc (ACC + 56)))) s
      fun t => Rest [.r5, .r7, .r8] s t ∧ Frame [⟨b + BitVec.ofNat 64 ACC, 112⟩] s.mem t.mem ∧
        val32 (accw ACC t.mem b) 28 = val32 (accw ACC s.mem b) 28 + V s.mem b SA := by
  have hA := ACC_eq
  have hSA := SA_eq
  obtain hl : ∀ k < 28, accw ACC s.mem b k < 2 ^ 32 := fun k _ => wd_lt _ _ _
  obtain hr : ∀ k < 14, limb s.mem b SA k < 2 ^ 32 := fun k _ => limb_lt _ _ _ _
  simp only [List.cons_append, List.nil_append]
  refine wp_li (by decide) fun s1 u1 => ?_
  obtain hc1 : Ctx b s1 := hc.of_rest (u1.rest (ws := [.r8]) (by decide)) (by decide)
  let c1 : Nat → Nat := fun k => accw ACC s.mem b k + limb s.mem b SA k
  refine WP.append (pass_ok (s0 := s1) (c := c1) (cin := 0) (by decide) (by decide) (by omega_arith)
    (fun k hk => by rw [hc1.r6]; exact hc1.inW (by omega_arith)) (by rw [u1.gpr]; rfl)
    (fun k hk => by have := hl k (by omega_arith); have := hr k hk; simp only [c1]; omega_arith) (by decide) ?_)
    fun s2 hp => ?_
  · intro k hk s' hp
    obtain hc' : Ctx b s' := hc1.of_rest hp.rest (by decide)
    simp only [Impl.X448.PPC64LE.addSrc]
    refine lw0_ok hc' (d := ACC + 4 * k) (by omega_arith) fun t1 v1 => ?_
    refine lw0_ok (hc'.of_rest (v1.rest (ws := [.r7]) (by decide)) (by decide)) (d := SA + 4 * k) (by omega_arith)
      fun t2 v2 => wp_add fun t3 v3 => WP.block_nil ⟨?_, ?_, by rw [v3.mem, v2.mem, v1.mem]⟩
    · have ea : wd s'.mem b (ACC + 4 * k) = accw ACC s.mem b k := by
        rw [wd_pass hc1 hp.frame (by omega_arith) (by omega_arith) (by omega_arith), u1.mem]; rfl
      obtain er : wd t1.mem b (SA + 4 * k) = limb s.mem b SA k := by
        rw [v1.mem, wd_pass hc1 hp.frame (by omega_arith) (by omega_arith) (by omega_arith), u1.mem]; rfl
      have := hl k (by omega_arith); have := hr k hk
      rw [v3.gpr, v2.other .r7 (by decide), v1.gpr, v2.gpr]
      unfold wd at ea er
      rw [toNat_add_lt (by rw [toNat_ext32, toNat_ext32, ea, er]; omega_arith), toNat_ext32, toNat_ext32, ea, er]
    · exact (v1.rest (by decide)).trans ((v2.rest (by decide)).trans (v3.rest (by decide)))
  -- The high half, with the carry.
  obtain hr2 : Rest [.r5, .r7, .r8] s s2 := (u1.rest (by decide)).trans hp.rest
  obtain hc2 : Ctx b s2 := hc.of_rest hr2 (by decide)
  obtain hf2 : Frame [⟨b + BitVec.ofNat 64 ACC, 56⟩] s.mem s2.mem := by
    have := hp.frame; rw [hc1.r6] at this; rw [← u1.mem]; exact this
  obtain hlo : ∀ j < 14, accw ACC s2.mem b j = out c1 0 j := fun j hj => by
    have := hp.outs j hj; rwa [hc1.r6] at this
  obtain hhi : ∀ j < 14, accw ACC s2.mem b (14 + j) = accw ACC s.mem b (14 + j) := fun j hj => by
    unfold accw
    refine wd_frame hf2 fun r hr => ?_
    rw [List.mem_singleton.mp hr]
    exact Offset.disjoint _ (.inr (by omega_arith)) (by omega_arith) (by omega_arith)
  let c2 : Nat → Nat := fun k => accw ACC s.mem b (14 + k)
  obtain hc1v : val32 c1 14 = val32 (accw ACC s.mem b) 14 + V s.mem b SA := by
    simp only [c1]; rw [val32_add]; rfl
  obtain v1 := chain_val c1 0 14
  rw [pow448] at v1
  obtain hch1 : chain c1 0 14 ≤ 1 := by
    obtain h1 := val32_lt (f := accw ACC s.mem b) (n := 14) fun k hk => hl k (by omega_arith)
    obtain h2 := V_lt s.mem b SA
    rw [pow448] at h1
    omega_arith
  refine WP.mono (pass_ok (s0 := s2) (c := c2) (cin := chain c1 0 14) (by decide) (by decide) (by omega_arith)
    (fun k hk => by rw [hc2.r6]; exact hc2.inW (by omega_arith)) hp.r8
    (fun k hk => by have := hl (14 + k) (by omega_arith); simp only [c2]; omega_arith) (by omega_arith) ?_) fun t hq => ?_
  · intro k hk s' hq
    obtain hc' : Ctx b s' := hc2.of_rest hq.rest (by decide)
    refine WP.mono (ldSrc_ok hc' (o := ACC + 56) (k := k) (by omega_arith)) fun t1 ⟨e1, r1, m1⟩ =>
      ⟨?_, r1.mono (by decide), m1⟩
    rw [e1, wd_pass hc2 hq.frame (by omega_arith) (by omega_arith) (by omega_arith), show ACC + 56 + 4 * k = ACC + 4 * (14 + k) by omega_arith]
    exact hhi k hk
  · have hfq : Frame [⟨b + BitVec.ofNat 64 (ACC + 56), 56⟩] s2.mem t.mem := by
      have := hq.frame; rwa [hc2.r6] at this
    refine ⟨hr2.trans hq.rest, ?_, ?_⟩
    · refine (hf2.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩).trans
        (hfq.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩)
      · rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by omega_arith)
      · rw [List.mem_singleton.mp hr]; exact Offset.sub _ (by omega_arith) (by omega_arith)
    · have hlo' : ∀ j < 14, accw ACC t.mem b j = out c1 0 j := fun j hj => by
        rw [← hlo j hj]
        unfold accw
        refine wd_frame hfq fun r hr => ?_
        rw [List.mem_singleton.mp hr]
        exact Offset.disjoint _ (.inl (by omega_arith)) (by omega_arith) (by omega_arith)
      obtain hhi' : ∀ j < 14, accw ACC t.mem b (14 + j) = out c2 (chain c1 0 14) j := fun j hj => by
        have := hq.outs j hj
        rw [hc2.r6] at this
        unfold accw
        rw [show ACC + 4 * (14 + j) = ACC + 56 + 4 * j by omega_arith]; exact this
      obtain v2 := chain_val c2 (chain c1 0 14) 14
      rw [pow448] at v2
      obtain hsum : val32 (accw ACC t.mem b) 28 =
          val32 (out c1 0) 14 + 2 ^ 224 * 2 ^ 224 * val32 (out c2 (chain c1 0 14)) 14 := by
        rw [show (28 : Nat) = 14 + 14 from rfl, val32_append, val32_congr hlo', val32_congr hhi', pow448]
      obtain hs28 : val32 (accw ACC s.mem b) 28 = val32 (accw ACC s.mem b) 14 + 2 ^ 224 * 2 ^ 224 * val32 c2 14 := by
        rw [show (28 : Nat) = 14 + 14 from rfl, val32_append, pow448]
      obtain ho2 := val32_lt (f := out c2 (chain c1 0 14)) (n := 14) fun k _ => out_lt _ _ _
      rw [pow448] at ho2
      -- The final carry is zero: the sum is below `2⁸⁹⁶`.
      obtain hch2 : chain c2 (chain c1 0 14) 14 = 0 := by
        rw [hs28] at hb
        have : val32 c2 14 + chain c1 0 14 < 2 ^ 224 * 2 ^ 224 := by
          rcases Nat.lt_or_ge (val32 c2 14 + chain c1 0 14) (2 ^ 224 * 2 ^ 224) with h' | h'
          · exact h'
          · exfalso
            have := Nat.mul_le_mul_left (2 ^ 224 * 2 ^ 224) h'
            omega_arith
        omega_arith
      rw [hch2, Nat.mul_zero, Nat.add_zero] at v2
      rw [hsum, v2]
      omega_arith

/-- `4n` bytes in memory, as the number of their words. -/
theorem decode_words (m : Mem) (q : Addr) (n : Nat) :
    decodeLE (bytesAt m q (4 * n)) = val32 (fun j => wd m q (4 * j)) n := by
  rw [Proof.Ed448.decodeLE_eq]
  exact leNum_bytesAt4 m q n

/-- `SA` added to the product, and the sum's 112 bytes to `WIDE`. -/
theorem sum_ok {s : State} (hc : Ctx b s)
    (hb : val32 (accw ACC s.mem b) 28 + V s.mem b SA < 2 ^ 224 * 2 ^ 224 * (2 ^ 224 * 2 ^ 224)) :
    WP isa (.block scalarSum) s fun t =>
      Rest [.r5, .r7, .r8, .r14] s t ∧ Frame [LOW b] s.mem t.mem ∧ t.gpr .r14 = b + BitVec.ofNat 64 WIDE ∧
      decodeLE (bytesAt t.mem (b + BitVec.ofNat 64 WIDE) 112) = val32 (accw ACC s.mem b) 28 + V s.mem b SA := by
  have hA := ACC_eq
  have hW := WIDE_eq
  unfold scalarSum
  rw [List.append_assoc (([.li .r8 0] : List Instr) ++ pass .r6 ACC (addSrc ACC SA) ++
    pass .r6 (ACC + 56) (ldSrc (ACC + 56))) ([.addi .r14 .r6 WIDE] : List Instr) (packWords ACC 28)]
  refine WP.append (wideAdd_ok hc hb) fun s1 ⟨r1, f1, v1⟩ => ?_
  obtain hc1 : Ctx b s1 := hc.of_rest r1 (by decide)
  rw [List.cons_append]
  refine wp_addi (by decide) (by decide) fun s2 u2 => ?_
  obtain e14 : s2.gpr .r14 = b + BitVec.ofNat 64 WIDE := by rw [u2.gpr, hc1.r6]
  obtain hc2 : Ctx b s2 := hc1.of_rest (u2.rest (ws := [.r14]) (by decide)) (by decide)
  refine WP.mono (packWords_ok hc2 e14 (a := ACC) (n := 28) (by omega_arith) (by decide)
    (fun k hk => by rw [Offset.add_add]; exact hc2.inW (by omega_arith))
    (Offset.disjoint _ (.inl (by omega_arith)) (by omega_arith) (by omega_arith))) fun t ht => ⟨?_, ?_, ?_, ?_⟩
  · exact (r1.mono (by decide)).trans ((u2.rest (by decide)).trans (ht.rest.mono (by decide)))
  · have f2 := ht.frame
    rw [u2.mem] at f2
    exact (frame_low f1 fun r hr => by rw [List.mem_singleton.mp hr]; exact sub_low b (by omega_arith)).trans
      (frame_low f2 fun r hr => by rw [List.mem_singleton.mp hr]; exact sub_low b (by omega_arith))
  · rw [ht.rest.gpr _ (by decide), e14]
  · rw [show (112 : Nat) = 4 * 28 from rfl, decode_words, ← v1]
    exact val32_congr fun j hj => (ht.outs j hj).trans (by rw [limb, u2.mem]; rfl)

end

theorem mulAdd_mod (a b c n : Nat) : (a % n * (b % n) + c % n) % n = (c + a * b) % n := by
  rw [Nat.add_comm c, Nat.add_mod (a * b), Nat.mul_mod a b, Nat.mod_add_mod]

/-- The precondition, by register: `out` in `r3`, `r`, `k` and `s` in `r4`–`r6`, `scratch` in `r7`. -/
structure MulAddPre (s : State) : Prop where
  rd : s.rd = [⟨s.gpr .r4, 57⟩, ⟨s.gpr .r5, 57⟩, ⟨s.gpr .r6, 57⟩]
  wr : s.wr = [⟨s.gpr .r3, 57⟩, ⟨s.gpr .r7, 8192⟩]
  out_ws : (⟨s.gpr .r3, 57⟩ : Region).Disjoint ⟨s.gpr .r7, 8192⟩
  r_ws : (⟨s.gpr .r4, 57⟩ : Region).Disjoint ⟨s.gpr .r7, 8192⟩
  k_ws : (⟨s.gpr .r5, 57⟩ : Region).Disjoint ⟨s.gpr .r7, 8192⟩
  s_ws : (⟨s.gpr .r6, 57⟩ : Region).Disjoint ⟨s.gpr .r7, 8192⟩

theorem mulAdd_ok {s : State} (hp : MulAddPre s) :
    WP isa scalarMulAdd s fun t =>
      (∀ r ∈ preserved, t.gpr r = s.gpr r) ∧ t.sp = s.sp ∧ t.lr = s.lr ∧
      bytesAt t.mem (s.gpr .r3) 57 = Spec.Ed448.scalarMulAdd (bytesAt s.mem (s.gpr .r4) 57)
        (bytesAt s.mem (s.gpr .r5) 57) (bytesAt s.mem (s.gpr .r6) 57) := by
  have hV := SAVE_eq
  have hA := ACC_eq
  have hS := SR_eq
  have hW := WIDE_eq
  have hD := SD_eq
  obtain ⟨b, hb⟩ : ∃ b, b = s.gpr .r7 := ⟨_, rfl⟩
  obtain hws : (⟨b, 8192⟩ : Region) ∈ s.wr := by rw [hp.wr, hb]; simp
  obtain hout : (⟨s.gpr .r3, 57⟩ : Region) ∈ s.wr := by rw [hp.wr]; simp
  unfold scalarMulAdd scalarMulAddArgs
  rw [scalarSave_eq]
  obtain hsin : ∀ p ∈ saveList, InRegions s.wr (s.gpr .r7 + BitVec.ofNat 64 p.2) 8 := fun p hpl => by
    have := saveList_in p hpl
    rw [← hb]; exact in_base hws (by omega_arith) (by omega_arith)
  refine WP.seq (Spill.save_ok (b := .r7) (by decide) saveList_fits hsin ?_)
  generalize hs1 : ({ s with mem := Spill.saveMem s.mem (s.gpr .r7) s.gpr saveList } : State) = s1
  obtain hsv : Spill.Saved b s.gpr saveList s1.mem := by rw [← hs1, hb]; exact Spill.saveMem_saved (by decide) _ _ _
  obtain hf1 : Frame [⟨b, 8192⟩] s.mem s1.mem := by
    rw [← hs1, hb]
    exact Spill.saveMem_frame_base (fun p hpl => by have := saveList_in p hpl; omega_arith) (by decide) _ _ _
  obtain hg1 : s1.gpr = s.gpr := by rw [← hs1]
  obtain hrd1 : s1.rd = s.rd := by rw [← hs1]
  obtain hwr1 : s1.wr = s.wr := by rw [← hs1]
  obtain hsp1 : s1.sp = s.sp := by rw [← hs1]
  refine wp_addiL (by decide) (by decide) fun s2 u2 l2 => wp_addiL (by decide) (by decide) fun s3 u3 l3 =>
    wp_addiL (by decide) (by decide) fun s4 u4 l4 => wp_addiL (by decide) (by decide) fun s5 u5 l5 =>
    wp_addiL (by decide) (by decide) fun s6 u6 l6 => WP.block_nil ?_
  obtain hr6 : Rest [.r6, .r14, .r17, .r26, .r27] s1 s6 :=
    (u2.rest (by decide)).trans ((u3.rest (by decide)).trans ((u4.rest (by decide)).trans
      ((u5.rest (by decide)).trans (u6.rest (by decide)))))
  obtain hm6 : s6.mem = s1.mem := by rw [u6.mem, u5.mem, u4.mem, u3.mem, u2.mem]
  obtain e6 : s6.gpr .r6 = b := by
    rw [u6.other _ (by decide), u5.gpr, u4.other _ (by decide), u3.other _ (by decide), u2.other _ (by decide),
      BitVec.add_zero, hg1, hb]
  obtain e14 : s6.gpr .r14 = s.gpr .r5 := by
    rw [u6.gpr, u5.other _ (by decide), u4.other _ (by decide), u3.other _ (by decide), u2.other _ (by decide),
      BitVec.add_zero, hg1]
  obtain e17 : s6.gpr .r17 = s.gpr .r6 := by
    rw [u6.other _ (by decide), u5.other _ (by decide), u4.gpr, u3.other _ (by decide), u2.other _ (by decide),
      BitVec.add_zero, hg1]
  obtain e26 : s6.gpr .r26 = s.gpr .r4 := by
    rw [u6.other _ (by decide), u5.other _ (by decide), u4.other _ (by decide), u3.gpr, u2.other _ (by decide),
      BitVec.add_zero, hg1]
  obtain e27 : s6.gpr .r27 = s.gpr .r3 := by
    rw [u6.other _ (by decide), u5.other _ (by decide), u4.other _ (by decide), u3.other _ (by decide), u2.gpr,
      BitVec.add_zero, hg1]
  obtain hrd6 : s6.rd = s.rd := hr6.rd.trans hrd1
  obtain hwr6 : s6.wr = s.wr := hr6.wr.trans hwr1
  obtain hc6 : Ctx b s6 := ⟨e6, 8192, by decide, by rw [hwr6]; exact hws⟩
  obtain hin : ∀ r : Reg, r = .r4 ∨ r = .r5 ∨ r = .r6 → (⟨s.gpr r, 57⟩ : Region) ∈ s6.rd := by
    rintro r (rfl | rfl | rfl) <;> (rw [hrd6, hp.rd]; simp)
  -- The inputs' bytes, kept by the saves.
  obtain keep1 : ∀ q : Addr, (⟨q, 57⟩ : Region).Disjoint ⟨b, 8192⟩ → bytesAt s6.mem q 57 = bytesAt s.mem q 57 :=
    fun q hq => by
      rw [hm6]; exact bytesAt_keep hf1 hq (fun r hr => by rw [List.mem_singleton.mp hr]; exact fun _ h => h) (by decide)
  refine WP.seq (WP.mono (inputs_ok hc6 (by rw [hwr6]; exact hws) e14 e17 e26 (hin _ (.inr (.inl rfl))) (hin _ (.inr (.inr rfl)))
    (hin _ (.inl rfl)) (hb ▸ hp.s_ws) (hb ▸ hp.r_ws)) fun s7 ⟨r7, f7, l7, vk, vs, vr⟩ => ?_)
  rw [keep1 _ (hb ▸ hp.k_ws)] at vk
  rw [keep1 _ (hb ▸ hp.s_ws)] at vs
  rw [keep1 _ (hb ▸ hp.r_ws)] at vr
  obtain hc7 : Ctx b s7 := hc6.of_rest r7 (by decide)
  refine WP.seq (WP.mono (WP.keepLr (by decide +kernel) (product_ok hc7)) fun s8 ⟨l8, h8⟩ => ?_)
  have hc8 := h8.ctx
  obtain hvA : V s8.mem b SA = V s7.mem b SA := by
    unfold V
    exact val32_congr (limb_frame h8.frame fun r hr j hj => by
      rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl (by rw [SA_eq]; omega_arith)) (by rw [SA_eq]; omega_arith)
        (by omega_arith))
  obtain hKL : V s7.mem b SK < L := by rw [vk]; exact Nat.mod_lt _ Proof.Ed448.order_pos
  obtain hSL : V s7.mem b SS < L := by rw [vs]; exact Nat.mod_lt _ Proof.Ed448.order_pos
  obtain hAL : V s7.mem b SA < L := by rw [vr]; exact Nat.mod_lt _ Proof.Ed448.order_pos
  have hLt := L_lt
  obtain hprod : V s7.mem b SK * V s7.mem b SS ≤ (2 ^ 224 * 2 ^ 222) * (2 ^ 224 * 2 ^ 222) :=
    Nat.mul_le_mul (by omega_arith) (by omega_arith)
  have hv8 : val32 (accw ACC s8.mem b) 28 = V s7.mem b SK * V s7.mem b SS := h8.val
  refine WP.seq (WP.mono (WP.keepLr (by decide +kernel) (sum_ok hc8 (by rw [hv8, hvA]; omega_arith)))
    fun s9 ⟨l9, r9, f9, e9, v9⟩ => ?_)
  obtain hc9 : Ctx b s9 := hc8.of_rest r9 (by decide)
  refine WP.seq (WP.mono (engineCall_ok (N := 112) (by decide) (by decide) (by decide) hc9 e9
    (fun d n hn => by rw [Offset.add_add]; exact hc9.inR (by omega_arith))) fun s10 ⟨r10, f10, l10, v10⟩ => ?_)
  obtain hc10 : Ctx b s10 := hc9.of_rest r10 (by decide)
  -- The saved registers, through the writes below `SAVE`.
  obtain hlowsave : ∀ r ∈ [LOW b], Region.Disjoint ⟨b + BitVec.ofNat 64 SAVE, 96⟩ r := fun r hr => by
    rw [List.mem_singleton.mp hr]; exact Offset.disjoint_base _ (by omega_arith) (by omega_arith)
  obtain hsv10 : Spill.Saved b s.gpr saveList s10.mem := by
    rw [← hm6] at hsv
    obtain f8 : Frame [LOW b] s7.mem s8.mem :=
      frame_low h8.frame fun r hr => by rw [List.mem_singleton.mp hr]; exact sub_low b (by omega_arith)
    exact ((((hsv.frame_in saveList_in f7 hlowsave).frame_in saveList_in f8 hlowsave).frame_in saveList_in f9
      hlowsave).frame_in saveList_in (frame_low f10 RD_low) hlowsave)
  obtain hr610 : Rest (.r14 :: callClob) s6 s10 :=
    (r7.mono (by decide)).trans ((h8.rest.mono (by decide)).trans ((r9.mono (by decide)).trans (r10.mono (by decide))))
  refine WP.mono (WP.keepLr (by decide +kernel) (finish_ok (s0 := s) hc10 (q := s.gpr .r3) (by rw [hr610.gpr _ (by decide), e27])
    (by rw [hr610.wr, hwr6]; exact hout) (by rw [hr610.rd, hrd6]) (by rw [hr610.wr, hwr6]) hws (hb ▸ hp.out_ws) hsv10
    fun r hr hm => ?_)) fun t ⟨lr, h1, h2, h3⟩ =>
    ⟨h1, by rw [h2, hr610.sp, hr6.sp, hsp1], by rw [lr, l10, l9, l8, l7, l6, l5, l4, l3, l2, ← hs1], ?_⟩
  · have h3 : r ∉ (.r14 :: callClob : List Reg) := by
      revert hr hm; cases r <;> decide
    obtain h4 : r ∉ ([.r6, .r14, .r17, .r26, .r27] : List Reg) := by revert hr hm; cases r <;> decide
    rw [hr610.gpr _ h3, hr6.gpr _ h4, hg1]
  · rw [h3, v10, v9, hv8, hvA, vk, vs, vr]
    unfold Spec.Ed448.scalarMulAdd
    exact congrArg (Spec.Ed448.encodeLE 57) (mulAdd_mod _ _ _ _)

end VG.Proof.Ed448.PPC64LE

end

end


/-!
# `vg_ed25519_scalar_reduce` and `vg_ed25519_scalar_mul_add` on PPC64LE, verified

Each function meets its contract of `Spec/Ed448/Contract.lean`, with no
stack: the proof against the contract's facts by register (`reducePPC`,
`mulAddPPC`), which it implies, and a state satisfying it. The functions save
and restore the nonvolatile registers they write (`reduce_ok`, `mulAdd_ok`),
and never write the link register or call another.
-/

@[expose] public section

namespace VG.Proof.Ed448.PPC64LE

open VG VG.PPC64LE

/-- `scalarReduceContract` by register. -/
def reducePPC : Contract isa where
  pre s :=
    let out : Region := ⟨s.gpr .r3, 57⟩
    let wide : Region := ⟨s.gpr .r4, 114⟩
    let ws : Region := ⟨s.gpr .r5, 8192⟩
    s.rd = [wide] ∧ s.wr = [out, ws] ∧ out.Disjoint wide ∧ out.Disjoint ws ∧ wide.Disjoint ws
  post s s' := Spec.Ed448.bytesAt s'.mem (s.gpr .r3) 57 =
    Spec.Ed448.scalarReduce (Spec.Ed448.bytesAt s.mem (s.gpr .r4) 114)
  pub s₁ s₂ := s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
    s₁.sp = s₂.sp

theorem reduce_ok' (s : State) (hs : reducePPC.pre s) :
    ∃ t s', VG.Exec isa Impl.Ed448.PPC64LE.scalarReduce s t s' ∧ abiPreserved s s' ∧
      reducePPC.post s s' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  obtain ⟨t, s', he, hg, hsp, hlr, hb⟩ := reduce_ok ⟨h1, h2, h3, h4, h5⟩
  exact ⟨t, s', he, ⟨hg, hsp, hlr⟩, hb⟩

/-- `scalarMulAddContract` by register. -/
def mulAddPPC : Contract isa where
  pre s :=
    let out : Region := ⟨s.gpr .r3, 57⟩
    let r : Region := ⟨s.gpr .r4, 57⟩
    let k : Region := ⟨s.gpr .r5, 57⟩
    let a : Region := ⟨s.gpr .r6, 57⟩
    let ws : Region := ⟨s.gpr .r7, 8192⟩
    s.rd = [r, k, a] ∧ s.wr = [out, ws] ∧ out.Disjoint ws ∧ r.Disjoint ws ∧ k.Disjoint ws ∧ a.Disjoint ws
  post s s' := Spec.Ed448.bytesAt s'.mem (s.gpr .r3) 57 =
    Spec.Ed448.scalarMulAdd (Spec.Ed448.bytesAt s.mem (s.gpr .r4) 57)
      (Spec.Ed448.bytesAt s.mem (s.gpr .r5) 57) (Spec.Ed448.bytesAt s.mem (s.gpr .r6) 57)
  pub s₁ s₂ := s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
    s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.gpr .r7 = s₂.gpr .r7 ∧ s₁.sp = s₂.sp

theorem mulAdd_ok' (s : State) (hs : mulAddPPC.pre s) :
    ∃ t s', VG.Exec isa Impl.Ed448.PPC64LE.scalarMulAdd s t s' ∧ abiPreserved s s' ∧
      mulAddPPC.post s s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  obtain ⟨t, s', he, hg, hsp, hlr, hb⟩ := mulAdd_ok ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨t, s', he, ⟨hg, hsp, hlr⟩, hb⟩

end VG.Proof.Ed448.PPC64LE

end

end


/-!
# Ed448's whole functions on PPC64LE: the calls of the Ed448 functions

`base_call`, `reduce_call`, `mulAdd_call` and `veq_call`: a call of
`vg_ed448_scalar_base`, `vg_ed448_scalar_reduce`, `vg_ed448_scalar_mul_add`
or `vg_ed448_verify_equation` with its arguments in `r3`–`r7`, by its
contract by register (`basePPC`, …): what it writes, that it keeps the
callee-saved registers, and its result. None of them has a frame
(`*_noFrames`, checked once here).
-/

@[expose] public section

namespace VG.Proof.Ed448.PPC64LE.Whole

open VG VG.PPC64LE
open VG.Spec.Ed448 (bytesAt)

theorem base_noFrames : Impl.Ed448.PPC64LE.scalarBase.noFrames = true := by decide +kernel
theorem reduce_noFrames : Impl.Ed448.PPC64LE.scalarReduce.noFrames = true := by decide +kernel
theorem mulAdd_noFrames : Impl.Ed448.PPC64LE.scalarMulAdd.noFrames = true := by decide +kernel
theorem veq_noFrames : Impl.Ed448.PPC64LE.verifyEquation.noFrames = true := by decide +kernel

theorem ce_gpr (s : State) (rd wr : List Region) {r : Reg} (h : r ∉ linkRegs) :
    (s.callEntry.withRegions rd wr).gpr r = s.gpr r := by
  rw [State.withRegions_gpr, State.callEntry_gpr _ h]

section
variable {s : State} {Q : State → Prop}

theorem base_call (hl : Proof.Ed448.BaseLadder2Ok) {out sc ws : Addr} (h3 : s.gpr .r3 = out)
    (h4 : s.gpr .r4 = sc) (h5 : s.gpr .r5 = ws) (d₀ : Region.Disjoint ⟨out, 57⟩ ⟨sc, 57⟩)
    (d₁ : Region.Disjoint ⟨out, 57⟩ ⟨ws, 8192⟩)
    (d₂ : Region.Disjoint ⟨sc, 57⟩ ⟨ws, 8192⟩)
    (hc : Covers ([⟨sc, 57⟩] ++ [⟨out, 57⟩, ⟨ws, 8192⟩]) (s.rd ++ s.wr)) (hw : Covers [⟨out, 57⟩, ⟨ws, 8192⟩] s.wr)
    (k : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → Frame [⟨out, 57⟩, ⟨ws, 8192⟩] s.mem s'.mem →
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) →
      bytesAt s'.mem out 57 = Spec.Ed448.scalarBase (bytesAt s.mem sc 57) → Q s') :
    WP isa (.call "vg_ed448_scalar_base" Impl.Ed448.PPC64LE.scalarBase) s Q := by
  refine WP.call (k := basePPC) (scalarBase_ok hl) (rd := [⟨sc, 57⟩]) (wr := [⟨out, 57⟩, ⟨ws, 8192⟩])
    ⟨by rw [State.withRegions_rd, ce_gpr _ _ _ (by decide), h4],
      by rw [State.withRegions_wr, ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), h3, h5],
      by rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), h3, h4]; exact d₀,
      by rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), h3, h5]; exact d₁,
      by rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), h4, h5]; exact d₂⟩ hc hw
    (fun s' a b c f g _ hp => k s' a b c f g ?_) base_noFrames
  simp only [basePPC, State.withRegions_mem, State.withRegions_gpr, State.callEntry_mem,
    State.callEntry_gpr _ (show Reg.r3 ∉ linkRegs by decide), State.callEntry_gpr _ (show Reg.r4 ∉ linkRegs by decide),
    h3, h4] at hp
  exact hp

theorem reduce_call {out wide ws : Addr} (h3 : s.gpr .r3 = out) (h4 : s.gpr .r4 = wide) (h5 : s.gpr .r5 = ws)
    (d₁ : Region.Disjoint ⟨out, 57⟩ ⟨wide, 114⟩) (d₂ : Region.Disjoint ⟨out, 57⟩ ⟨ws, 8192⟩)
    (d₃ : Region.Disjoint ⟨wide, 114⟩ ⟨ws, 8192⟩)
    (hc : Covers ([⟨wide, 114⟩] ++ [⟨out, 57⟩, ⟨ws, 8192⟩]) (s.rd ++ s.wr))
    (hw : Covers [⟨out, 57⟩, ⟨ws, 8192⟩] s.wr)
    (k : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → Frame [⟨out, 57⟩, ⟨ws, 8192⟩] s.mem s'.mem →
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) →
      bytesAt s'.mem out 57 = Spec.Ed448.scalarReduce (bytesAt s.mem wide 114) → Q s') :
    WP isa (.call "vg_ed448_scalar_reduce" Impl.Ed448.PPC64LE.scalarReduce) s Q := by
  refine WP.call (k := reducePPC) reduce_ok' (rd := [⟨wide, 114⟩]) (wr := [⟨out, 57⟩, ⟨ws, 8192⟩])
    ⟨by rw [State.withRegions_rd, ce_gpr _ _ _ (by decide), h4],
      by rw [State.withRegions_wr, ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), h3, h5],
      by rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), h3, h4]; exact d₁,
      by rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), h3, h5]; exact d₂,
      by rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), h4, h5]; exact d₃⟩ hc hw
    (fun s' a b c f g _ hp => k s' a b c f g ?_) reduce_noFrames
  simp only [reducePPC, State.withRegions_mem, State.withRegions_gpr, State.callEntry_mem,
    State.callEntry_gpr _ (show Reg.r3 ∉ linkRegs by decide), State.callEntry_gpr _ (show Reg.r4 ∉ linkRegs by decide),
    h3, h4] at hp
  exact hp

theorem mulAdd_call {out r k a ws : Addr} (h3 : s.gpr .r3 = out) (h4 : s.gpr .r4 = r) (h5 : s.gpr .r5 = k)
    (h6 : s.gpr .r6 = a) (h7 : s.gpr .r7 = ws) (d₁ : Region.Disjoint ⟨out, 57⟩ ⟨ws, 8192⟩)
    (d₂ : Region.Disjoint ⟨r, 57⟩ ⟨ws, 8192⟩) (d₃ : Region.Disjoint ⟨k, 57⟩ ⟨ws, 8192⟩)
    (d₄ : Region.Disjoint ⟨a, 57⟩ ⟨ws, 8192⟩)
    (hc : Covers ([⟨r, 57⟩, ⟨k, 57⟩, ⟨a, 57⟩] ++ [⟨out, 57⟩, ⟨ws, 8192⟩]) (s.rd ++ s.wr))
    (hw : Covers [⟨out, 57⟩, ⟨ws, 8192⟩] s.wr)
    (K : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → Frame [⟨out, 57⟩, ⟨ws, 8192⟩] s.mem s'.mem →
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) →
      bytesAt s'.mem out 57 = Spec.Ed448.scalarMulAdd (bytesAt s.mem r 57) (bytesAt s.mem k 57)
        (bytesAt s.mem a 57) → Q s') :
    WP isa (.call "vg_ed448_scalar_mul_add" Impl.Ed448.PPC64LE.scalarMulAdd) s Q := by
  refine WP.call (k := mulAddPPC) mulAdd_ok' (rd := [⟨r, 57⟩, ⟨k, 57⟩, ⟨a, 57⟩]) (wr := [⟨out, 57⟩, ⟨ws, 8192⟩])
    ⟨by rw [State.withRegions_rd, ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide),
        h4, h5, h6],
      by rw [State.withRegions_wr, ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), h3, h7],
      by rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), h3, h7]; exact d₁,
      by rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), h4, h7]; exact d₂,
      by rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), h5, h7]; exact d₃,
      by rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), h6, h7]; exact d₄⟩ hc hw
    (fun s' a b c f g _ hp => K s' a b c f g ?_) mulAdd_noFrames
  simp only [mulAddPPC, State.withRegions_mem, State.withRegions_gpr, State.callEntry_mem,
    State.callEntry_gpr _ (show Reg.r3 ∉ linkRegs by decide), State.callEntry_gpr _ (show Reg.r4 ∉ linkRegs by decide),
    State.callEntry_gpr _ (show Reg.r5 ∉ linkRegs by decide), State.callEntry_gpr _ (show Reg.r6 ∉ linkRegs by decide),
    h3, h4, h5, h6] at hp
  exact hp

theorem veq_call (hR : Proof.Ed448.RecoverOk) {pk sig ch ws : Addr}
    (h3 : s.gpr .r3 = pk) (h4 : s.gpr .r4 = sig) (h5 : s.gpr .r5 = ch) (h6 : s.gpr .r6 = ws)
    (d₁ : Region.Disjoint ⟨pk, 57⟩ ⟨ws, 8192⟩) (d₂ : Region.Disjoint ⟨sig, 114⟩ ⟨ws, 8192⟩)
    (d₃ : Region.Disjoint ⟨ch, 57⟩ ⟨ws, 8192⟩)
    (hc : Covers ([⟨pk, 57⟩, ⟨sig, 114⟩, ⟨ch, 57⟩] ++ [⟨ws, 8192⟩]) (s.rd ++ s.wr))
    (hw : Covers [⟨ws, 8192⟩] s.wr)
    (k : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → Frame [⟨ws, 8192⟩] s.mem s'.mem →
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) →
      (s'.gpr .r3).setWidth 32 = (if Spec.Ed448.verifyEquation (bytesAt s.mem pk 57) (bytesAt s.mem sig 114)
        (bytesAt s.mem ch 57) then 1 else 0) → Q s') :
    WP isa (.call "vg_ed448_verify_equation" Impl.Ed448.PPC64LE.verifyEquation) s Q := by
  refine WP.call (k := verifyPPC) (verifyEquation_ok hR) (rd := [⟨pk, 57⟩, ⟨sig, 114⟩, ⟨ch, 57⟩])
    (wr := [⟨ws, 8192⟩])
    ⟨by rw [State.withRegions_rd, ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide),
        h3, h4, h5],
      by rw [State.withRegions_wr, ce_gpr _ _ _ (by decide), h6],
      by rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), h3, h6]; exact d₁,
      by rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), h4, h6]; exact d₂,
      by rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), h5, h6]; exact d₃⟩ hc hw
    (fun s' a b c f g _ hp => k s' a b c f g ?_) veq_noFrames
  simp only [verifyPPC, State.withRegions_mem, State.withRegions_gpr, State.callEntry_mem,
    State.callEntry_gpr _ (show Reg.r3 ∉ linkRegs by decide), State.callEntry_gpr _ (show Reg.r4 ∉ linkRegs by decide),
    State.callEntry_gpr _ (show Reg.r5 ∉ linkRegs by decide), h3, h4, h5] at hp
  exact hp

end

end VG.Proof.Ed448.PPC64LE.Whole
