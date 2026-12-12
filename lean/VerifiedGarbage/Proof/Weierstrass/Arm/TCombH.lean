module

public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombH
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombCorrect
public import VerifiedGarbage.Proof.Weierstrass.Hamburg
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombTable
public import VerifiedGarbage.Proof.Mont.Arm.Words
public import VerifiedGarbage.Proof.X25519.Arm.Instr
public import VerifiedGarbage.Proof.Weierstrass.Env
public import VerifiedGarbage.Proof.Weierstrass.Arm.LadderP
public import VerifiedGarbage.Proof.Weierstrass.Arm.Bits
public import VerifiedGarbage.Proof.Weierstrass.CombForm
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Weierstrass.Arm.Const
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Weierstrass.Arm.Saves
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Weierstrass.Arm.Loop
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Weierstrass.Arm.Copy
import VerifiedGarbage.Proof.Weierstrass.Arm.Ladder

/-!
# Hamburg's signed comb's `[k]G`, on 32-bit ARM

The comb of `Impl/Weierstrass/Arm/TCombH.lean` over the bits of `B` at `hb`
from `r12`: the digit of comb `c` in round `i` (`hdigit_ok`, the entry from
1, and `hsignMask_ok`, the sign), its signed entry (`hentry_ok`: the
selection and negation of `Proof/Weierstrass/Arm/TCombCorrect.lean`, the
point `[hDig]P` of `Proof/Weierstrass/Hamburg.lean`, with `Z` one), the
additions by the curve's `CombForm` (`addF_ok`), the invariant of the rounds
(`HInv`), and `combH_ok`: `R = [hHi 0]P`, reduced, with only the
registers of `powClob` and the memory of `writes` changed.
-/

-- separate module: the signed comb of every curve on ARM, which each curve's configuration imports

@[expose] public section

namespace VG.Proof.Weierstrass.Arm.TCombH

open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.Weierstrass.Arm.Point VG.Impl.Mont.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.X25519.Arm
open VG.Proof.Weierstrass.Arm.Point VG.Proof.Weierstrass.Arm.TComb
open Spec.Weierstrass

/-! ## The digits -/

/-- The comb of the counter `r11 = c + 2²² i`. -/
theorem hctr_and {c i : Nat} (hc : c < 256) :
    BitVec.ofNat 32 (TCombCfg.hctr c i) &&& (255 : BitVec 32) = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (255 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, TCombCfg.hctr]
  omega_using [hc]

/-- The round of the counter `r11 = c + 2²² i`. -/
theorem hctr_shr {c i : Nat} (hc : c < 256) (hi : i < 1024) :
    BitVec.ofNat 32 (TCombCfg.hctr c i) >>> 22 = BitVec.ofNat 32 i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    show (2 : Nat) ^ 22 = 4194304 from rfl, TCombCfg.hctr]
  omega_using [hc, hi]

/-- The row of the counter `r11 = c + 2²² i` in a table of rows of `m` bytes,
for `2³²` dividing `2²² m`: comb `c`'s. -/
theorem hctr_row {m c i : Nat} (hm : m * 4194304 % 4294967296 = 0) :
    BitVec.ofNat 32 m * BitVec.ofNat 32 (TCombCfg.hctr c i) = BitVec.ofNat 32 (m * c) := by
  rw [← BitVec.ofNat_mul]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [TCombCfg.hctr, Nat.mul_add, ← Nat.mul_assoc, Nat.add_mod, Nat.mul_mod (m * 4194304), hm,
    Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]

/-- `Z` of `cmp` between two numbers below `2³²`: whether they are equal. -/
theorem ofNat_sub_beq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro e
    have t := congrArg BitVec.toNat e
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at t
    have z : (0 : BitVec 32).toNat = 0 := rfl
    rw [z] at t
    omega_using [ha, hb, t]
  · rintro rfl; exact BitVec.sub_self _

/-- `r4 = r12 + w s c + i`, for `r11 = c + 2²² i`. -/
theorem hwin_ok (K : TCombCfg) {s : State} {st c i : Nat}
    (enc : encodable (BitVec.ofNat 32 (K.w * st)) = true) (hc : c < 256) (hi : i < 1024)
    (gc : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i)) :
    WP isa (.block (K.hwin st)) s fun t =>
      t.gpr .r4 = t.gpr .r12 + BitVec.ofNat 32 (K.w * st * c + i) ∧ RegOnly [.r4, .r10] s t := by
  unfold TCombCfg.hwin
  refine wp_mov (op2_imm enc) fun s₁ u₁ => wp_dp (op2_imm (by decide)) fun s₂ u₂ => wp_mul fun s₃ u₃ =>
    wp_dp (op2_reg _ _) fun s₄ u₄ => wp_dp (op2_lsr ⟨by decide, by decide⟩) fun s₅ u₅ =>
    WP.block_nil ⟨?_, ⟨(u₁.rest (by simp)).trans ((u₂.rest (by simp)).trans ((u₃.rest (by simp)).trans
      ((u₄.rest (by simp)).trans (u₅.rest (by simp))))), by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]⟩⟩
  obtain e11 : s₄.gpr .r11 = s.gpr .r11 := by
    rw [u₄.other .r11 (by decide), u₃.other .r11 (by decide), u₂.other .r11 (by decide), u₁.other .r11 (by decide)]
  obtain e12 : s₃.gpr .r12 = s.gpr .r12 := by
    rw [u₃.other .r12 (by decide), u₂.other .r12 (by decide), u₁.other .r12 (by decide)]
  obtain e12' : s₅.gpr .r12 = s.gpr .r12 := by
    rw [u₅.other .r12 (by decide), u₄.other .r12 (by decide), e12]
  obtain e4 : s₃.gpr .r4 = BitVec.ofNat 32 (K.w * st * c) := by
    rw [u₃.gpr, u₂.other .r4 (by decide), u₁.gpr, u₂.gpr, dpVal, u₁.other .r11 (by decide), gc, hctr_and hc,
      ← BitVec.ofNat_mul]
  rw [u₅.gpr, dpVal, u₄.gpr, dpVal, e4, e11, gc, hctr_shr hc hi, e12, e12', BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `r9 = Σ_{j<k} 2^j v (d + j s)` from the bytes `v (d + j s)` at `d + j s`
from `r4 = r12 + W`. -/
theorem hhorner_ok {v : Nat → Nat} (hv : ∀ i, v i ≤ 1) (st : Nat) {base : Addr} {W : Nat} :
    ∀ k d (s : State), Scr s base 4096 → s.gpr .r4 = s.gpr .r12 + BitVec.ofNat 32 W → k < 32 →
    (∀ j < k, W + (d + j * st) < 4096 ∧
      s.mem (off base (W + (d + j * st))) = BitVec.ofNat 8 (v (d + j * st))) →
    WP isa (.block (TCombCfg.hhorner st d k)) s fun t =>
      t.gpr .r9 = BitVec.ofNat 32 (hornerS v st d k) ∧ RegOnly [.r5, .r9] s t
  | 0, d, s, _, _, _, _ => by
    unfold TCombCfg.hhorner
    exact wp_mov (op2_imm (by decide)) fun t u => WP.block_nil ⟨u.gpr, ⟨u.rest (by simp), u.mem⟩⟩
  | k + 1, d, s, hs, h4, hk, hb => by
    rw [TCombCfg.hhorner]
    refine VG.Proof.X25519.Arm.WP.append (hhorner_ok hv st k (d + st) s hs h4 (by omega_using [hk])
      fun j hj => by
        rw [show d + st + j * st = d + (j + 1) * st by rw [Nat.succ_mul]; omega_using []]
        exact hb (j + 1) (by omega_using [hj])) fun s₁ ⟨v₁, k₁⟩ => ?_
    refine wp_dp (op2_reg _ _) fun s₂ u₂ => ?_
    obtain ptr₂ : s₂.gpr .r4 = s₂.gpr .r12 + BitVec.ofNat 32 W := by
      rw [u₂.other .r4 (by decide), u₂.other .r12 (by decide), k₁.keep.gpr .r4 (by decide),
        k₁.keep.gpr .r12 (by decide), h4]
    obtain mem₂ : s₂.mem = s.mem := u₂.mem.trans k₁.mem
    obtain hs₂ : Scr s₂ base 4096 :=
      (hs.of_rest k₁.keep (by decide)).of_rest (u₂.rest (ws := [.r9]) (by simp)) (by decide)
    obtain ⟨hw0, h0⟩ := hb 0 (by omega_using [])
    simp only [Nat.zero_mul, Nat.add_zero] at hw0 h0
    refine wp_ldrb (by omega_using [hw0]) (hs₂.ea_reg ptr₂ hw0) (hs₂.read (by omega_using [hw0]))
      fun s₃ u₃ => wp_dp (op2_reg _ _) fun s₄ u₄ => WP.block_nil ?_
    refine ⟨?_, ⟨k₁.keep.trans ((u₂.rest (by simp)).trans ((u₃.rest (by simp)).trans (u₄.rest (by simp)))),
      by rw [u₄.mem, u₃.mem, mem₂]⟩⟩
    rw [u₄.gpr, dpVal, u₃.other .r9 (by decide), u₂.gpr, dpVal, v₁, u₃.gpr, mem₂, h0]
    obtain hn := hornerS_lt hv st (d + st) k
    obtain hvd := hv d
    obtain hp : 2 ^ k < 2 ^ 31 := Nat.pow_lt_pow_right (by decide) (by omega_using [hk])
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth, hornerS]
    rw [Nat.mod_eq_of_lt (by omega_using [hn, hp] : hornerS v st (d + st) k < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega_using [hvd] : v d < 2 ^ 8), Nat.mod_eq_of_lt (by omega_using [hvd] : v d < 2 ^ 32)]
    omega_using []

theorem hidx_fact : ∀ w < 9, 2 ≤ w → ∀ l < 2 ^ (w - 1), ∀ b < 2,
    (BitVec.ofNat 32 l ^^^ (((BitVec.ofNat 8 b).setWidth 32 - BitVec.ofNat 32 1) >>> (33 - w))) +
      BitVec.ofNat 32 1 = BitVec.ofNat 32 ((if b = 1 then l else 2 ^ (w - 1) - 1 - l) + 1) := by
  decide +kernel

/-- Bit `w s c + i + (w - 1) s` of `B` is comb `c`'s top tooth in round `i`. -/
theorem top_index (w st c i : Nat) :
    i + (w - 1) * st + w * st * c = c * w * st + i + (w - 1) * st := by
  rw [mul3 c w st]; omega_using []

/-- Comb `c`'s teeth, for `c < J`, lie in the `w s J` bits. -/
theorem teeth_lt {w st c i J : Nat} (hw : 1 ≤ w) (hi : i < st) (hc : c < J) :
    i + (w - 1) * st + w * st * c < w * st * J ∧ w * st * c + w * st ≤ w * st * J := by
  have e1 : (w - 1) * st + st = w * st := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hw]
  have e2 : w * st * c + w * st = w * st * (c + 1) := by rw [Nat.mul_succ]
  have e3 : w * st * (c + 1) ≤ w * st * J := Nat.mul_le_mul_left _ hc
  omega_using [e1, e2, e3, hi]

/-- The entry, from 1, of comb `c` in round `i` (`r11 = c + 2²² i`): `hIdx + 1`. -/
theorem hdigit_ok (K : TCombCfg) {s : State} {base : Addr} {B hb st i c : Nat}
    (hs : Scr s base 4096) (hw1 : 2 ≤ K.w) (hw : K.w < 9)
    (enc : encodable (BitVec.ofNat 32 (K.w * st)) = true)
    (hi : i < st) (hc : c < K.J) (hN : hb + K.w * st * K.J ≤ 4096) (hc8 : c < 256) (hi10 : i < 1024)
    (gc : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (hbits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hdigit hb st)) s fun t =>
      t.gpr .r9 = BitVec.ofNat 32 (hIdx B K.w st c i + 1) ∧ RegOnly [.r4, .r5, .r9, .r10] s t := by
  obtain ⟨htq, hcl⟩ := teeth_lt (w := K.w) (J := K.J) (by omega_using [hw1]) hi hc
  rw [TCombCfg.hdigit, List.append_assoc]
  refine VG.Proof.X25519.Arm.WP.append (hwin_ok K enc hc8 hi10 gc) fun a ⟨a4, ka⟩ => ?_
  obtain ha := hs.of_rest ka.keep (by decide)
  obtain hv : ∀ q, (fun q => hBitN B (q - hb + (K.w * st * c + i))) q ≤ 1 := fun _ => hBitN_le _ _
  obtain hjb : ∀ j < K.w - 1, i + j * st < K.w * st := fun j hj => by
    have := Nat.mul_le_mul_right st (show j + 1 ≤ K.w - 1 by omega_using [hj])
    have e : (K.w - 1) * st + st = K.w * st := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega_using [hw1] : 1 ≤ K.w)]
    rw [Nat.add_one_mul] at this; omega_using [this, e, hi]
  refine VG.Proof.X25519.Arm.WP.append (hhorner_ok hv st (K.w - 1) hb a ha a4 (by omega_using [hw])
    fun j hj => ?_) fun b ⟨b9, kb⟩ => ?_
  · obtain hj' := hjb j hj
    refine ⟨by omega_using [hj', hcl, hN], ?_⟩
    rw [ka.mem, show K.w * st * c + i + (hb + j * st) = hb + (i + j * st + K.w * st * c) by omega_using [],
      hbits _ (by omega_using [hj', hcl]), show hb + j * st - hb + (K.w * st * c + i) = i + j * st + K.w * st * c by
        omega_using [], hBitN]
    cases B.testBit (i + j * st + K.w * st * c) <;> rfl
  · obtain hlow : hornerS (fun q => hBitN B (q - hb + (K.w * st * c + i))) st hb (K.w - 1) =
        hLow B K.w st c i := by
      unfold hLow
      refine hornerS_congr fun j _ => ?_
      show hBitN B _ = hBitN B _
      rw [mul3 c K.w st]
      congr 1
      omega_using []
    rw [hlow] at b9
    obtain hl := hLow_lt B K.w st c i
    obtain hb' := ha.of_rest kb.keep (by decide)
    obtain p4 : b.gpr .r4 = b.gpr .r12 + BitVec.ofNat 32 (K.w * st * c + i) := by
      rw [kb.keep.gpr .r4 (by decide), kb.keep.gpr .r12 (by decide)]; exact a4
    obtain mb : b.mem = s.mem := kb.mem.trans ka.mem
    obtain hq : K.w * st * c + i + (hb + (K.w - 1) * st) < 4096 := by omega_using [htq, hN]
    refine wp_ldrb (by omega_using [hq]) (hb'.ea_reg p4 hq) (hb'.read (by omega_using [hq])) fun s₁ u₁ => ?_
    refine wp_dp (op2_imm (by decide)) fun s₂ u₂ => ?_
    refine wp_mov (op2_lsr ⟨by omega_using [hw], by omega_using [hw1]⟩) fun s₃ u₃ => ?_
    refine wp_dp (op2_reg _ _) fun s₄ u₄ => ?_
    refine wp_dp (op2_imm (by decide)) fun s₅ u₅ => WP.block_nil ?_
    obtain byte : s.mem (off base (K.w * st * c + i + (hb + (K.w - 1) * st))) =
        BitVec.ofNat 8 (if hTop B K.w st c i then 1 else 0) := by
      rw [show K.w * st * c + i + (hb + (K.w - 1) * st) = hb + (i + (K.w - 1) * st + K.w * st * c) by
          omega_using [], hbits _ htq, top_index, hTop]
      cases B.testBit (c * K.w * st + i + (K.w - 1) * st) <;> rfl
    refine ⟨?_, ⟨((ka.keep.mono (by simp)).trans (kb.keep.mono (by simp))).trans
      ((u₁.rest (by simp)).trans ((u₂.rest (by simp)).trans ((u₃.rest (by simp)).trans
        ((u₄.rest (by simp)).trans (u₅.rest (by simp)))))),
      by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem, mb]⟩⟩
    rw [u₅.gpr, dpVal, u₄.gpr, dpVal, u₃.other .r9 (by decide), u₃.gpr, u₂.other .r9 (by decide), u₂.gpr, dpVal,
      u₁.other .r9 (by decide), u₁.gpr, b9, mb, byte]
    have hf := hidx_fact K.w hw hw1 (hLow B K.w st c i) hl (if hTop B K.w st c i then 1 else 0)
      (by split <;> decide)
    have hidx : (if (if hTop B K.w st c i = true then 1 else 0) = 1 then hLow B K.w st c i
        else 2 ^ (K.w - 1) - 1 - hLow B K.w st c i) = hIdx B K.w st c i := by
      unfold hIdx; split <;> simp_all
    rw [hidx] at hf
    exact hf

/-- `r10` all ones if the top tooth of comb `c` in round `i` (`r11 = c + 2²² i`) is clear. -/
theorem hsignMask_ok (K : TCombCfg) {s : State} {base : Addr} {B hb st i c : Nat}
    (hs : Scr s base 4096) (hw1 : 1 ≤ K.w) (enc : encodable (BitVec.ofNat 32 (K.w * st)) = true)
    (hi : i < st) (hc : c < K.J) (hN : hb + K.w * st * K.J ≤ 4096) (hc8 : c < 256) (hi10 : i < 1024)
    (gc : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (hbits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hsignMask hb st)) s fun t =>
      t.gpr .r10 = (if hTop B K.w st c i then 0 else BitVec.allOnes 32) ∧ RegOnly [.r4, .r10] s t := by
  obtain ⟨htq, -⟩ := teeth_lt (w := K.w) (J := K.J) hw1 hi hc
  unfold TCombCfg.hsignMask
  refine VG.Proof.X25519.Arm.WP.append (hwin_ok K enc hc8 hi10 gc) fun a ⟨a4, ka⟩ => ?_
  obtain ha := hs.of_rest ka.keep (by decide)
  obtain hq : K.w * st * c + i + (hb + (K.w - 1) * st) < 4096 := by omega_using [htq, hN]
  refine wp_ldrb (by omega_using [hq]) (ha.ea_reg a4 hq) (ha.read (by omega_using [hq])) fun s₁ u₁ =>
    wp_dp (op2_imm (by decide)) fun s₂ u₂ => WP.block_nil ?_
  refine ⟨?_, ⟨(ka.keep.mono (by simp)).trans ((u₁.rest (by simp)).trans (u₂.rest (by simp))),
    by rw [u₂.mem, u₁.mem, ka.mem]⟩⟩
  rw [u₂.gpr, dpVal, u₁.gpr, ka.mem,
    show K.w * st * c + i + (hb + (K.w - 1) * st) = hb + (i + (K.w - 1) * st + K.w * st * c) by
      omega_using [], hbits _ htq, top_index, ← hTop]
  cases hTop B K.w st c i <;> rfl

/-- `Q`'s slots: in the point functions' working space, `8 n` bytes apart. -/
theorem q_geom {K : TCombCfg} (h : Layout K) (hq : K.qBase = Impl.Weierstrass.Point.qAt K.L.M.n) :
    Impl.Weierstrass.Point.oAt K.L.M.n ≤ K.Q.x ∧ K.Q.y = K.Q.x + 8 * K.L.M.n ∧ K.Q.z = K.Q.x + 16 * K.L.M.n ∧
      K.Q.x + 24 * K.L.M.n ≤ Impl.Weierstrass.Point.oAt K.L.M.n + 72 * K.L.M.n := by
  simp only [TCombCfg.Q, ptAt, hq]
  exact lay_cases K.L.M.n h.n3 h.n6 (by decide) (by decide) (by decide) (by decide)

/-! ## The configuration, and what the additions keep -/

/-- The side conditions of a signed comb of `J` combs of `w` teeth `st`
apart, over the `w st J` bits of `B` at `hb`, from the point `P`, but that its
rows' length lets the counter's round bits wrap out of the row's offset
(`HConfig.rowWrap`), which only a selection from `r11` needs. -/
structure HConfigR (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (st hb : Nat) :
    Prop where
  layout : Layout K
  fieldK : K.F.k = K.L.M.n
  fieldM : K.F.m = C.p
  modulus : VG.Proof.Weierstrass.Arm.Mont.ModOk K.L.M.n C.p
  unit : UnitMod C.p (2 ^ (64 * K.L.M.n))
  hamb : HambOk C P K.J K.w st tbl
  one_lt : K.one < C.p
  one : toM C.p (2 ^ (64 * K.L.M.n)) K.one = 1
  w2 : 2 ≤ K.w
  w9 : K.w < 9
  st1 : 1 ≤ st
  J2 : 2 ≤ K.J
  J8 : K.J < 256
  st10 : st ≤ 1023
  encRound : encodable (BitVec.ofNat 32 (4194304 * (st - 1))) = true
  bitsEnd : hb + K.w * st * K.J ≤ 4096
  bitsApart : ∀ r ∈ writes K, hb + K.w * st * K.J ≤ r.1 ∨ r.1 + r.2 ≤ hb
  encJ : encodable (BitVec.ofNat 32 K.J) = true
  encLast : encodable (BitVec.ofNat 32 (K.J - 1)) = true
  encWs : encodable (BitVec.ofNat 32 (K.w * st)) = true
  encRow : encodable (BitVec.ofNat 32 (16 * K.L.M.n * K.H)) = true
  encEntry : encodable (BitVec.ofNat 32 (16 * K.L.M.n)) = true
  encH : encodable (BitVec.ofNat 32 (K.H + 1)) = true
  /-- The entry is selected to the point functions' `Q` (the default of `qBase`). -/
  qBase : K.qBase = Impl.Weierstrass.Point.qAt K.L.M.n := by rfl

/-- The side conditions of a signed comb of `J` combs of `w` teeth `st`
apart, over the `w st J` bits of `B` at `hb`, from the point `P`. -/
structure HConfig (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (st hb : Nat) :
    Prop extends HConfigR K C P tbl st hb where
  /-- The table's rows are `16 n H` bytes: the round, in `r11`'s top bits, leaves
  the row of the comb. -/
  rowWrap : 16 * K.L.M.n * K.H * 4194304 % 4294967296 = 0

theorem HConfigR.loopApart {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfigR K C P tbl st hb) : ∀ r ∈ loopWrites K, hb + K.w * st * K.J ≤ r.1 ∨ r.1 + r.2 ≤ hb := by
  intro r hr
  obtain ⟨t, ht, h1, h2⟩ := h.layout.loop_cover r hr
  rcases h.bitsApart t ht with e | e
  · exact .inl (by omega_using [e, h1])
  · exact .inr (by omega_using [e, h2])

theorem HConfigR.halfBound {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfigR K C P tbl st hb) : K.H + 1 < 2 ^ 31 := by
  have hw := h.w9
  have bound : K.H ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega_using [hw])
  omega_using [bound]

/-- What every addition keeps: the working space, the table, zero, the bits of
`B`, and the point functions' `a` and `3b`. -/
structure HInputs (K : TCombCfg) (base T : Addr) (ws : List (BitVec 64)) (B hb N a b : Nat) (s : State) :
    Prop where
  scr : Scr s base 4096
  far : Far s base 8192
  table : TableMem s T ws
  symbol : State.addr (s.syms K.tsym) = T
  zero : wordsVal s.mem base K.zero K.L.M.n = 0
  bits : ∀ q < N, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0
  coeffA : wordsVal s.mem base (Impl.Weierstrass.Point.aAt K.L.M.n) K.L.M.n = a
  coeffB : wordsVal s.mem base (Impl.Weierstrass.Point.b3At K.L.M.n) K.L.M.n = b

theorem HInputs.keep {K : TCombCfg} {base T : Addr} {ws : List (BitVec 64)} {B hb N a b : Nat}
    {s t : State} {rs : List Reg} (i : HInputs K base T ws B hb N a b s) (h : Layout K)
    (hbA : ∀ r ∈ loopWrites K, hb + N ≤ r.1 ∨ r.1 + r.2 ≤ hb) (hbE : hb + N ≤ 4096)
    (hd : Region.Disjoint ⟨T, 8 * ws.length⟩ ⟨base, 4096⟩)
    (keep : Rest rs s t) (r12 : Reg.r12 ∉ rs) (mem : Unch base (loopWrites K) s.mem t.mem)
    (syms : t.syms = s.syms) : HInputs K base T ws B hb N a b t := by
  have bounded := h.bounded
  have coarse := mem.cover h.loop_cover
  have frame : Frame [⟨base, 4096⟩] s.mem t.mem := outside_frame
    (coarse.outside (o := 0) (n := 4096) bounded) (Nat.le_refl _)
  have nowrap := i.scr.nowrap
  have low := h.low K.zero (by simp)
  have params : ∀ x ∈ [Impl.Weierstrass.Point.aAt K.L.M.n, Impl.Weierstrass.Point.b3At K.L.M.n],
      wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    apply mem.wordsVal (h.params_apart x hx)
    have fit : x + 8 * K.L.M.n ≤ 4096 := by
      exact lay_cases K.L.M.n h.n3 h.n6 (by decide) (by decide) (by decide) (by decide) x hx
    omega_using [fit]
  refine ⟨i.scr.of_rest keep r12, i.far.of_rest keep,
    i.table.of_frame (by rw [keep.rd, keep.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd),
    by rw [syms]; exact i.symbol, ?_, ?_, ?_, ?_⟩
  · rw [mem.wordsVal h.zero_apart (by have hl := lay_nums h.n3 h.n6; omega_using [low, hl]), i.zero]
  · intro j hj
    rw [mem.byte (fun w hw => by rcases hbA w hw with e | e
                                 · exact .inl (by omega_using [e, hj])
                                 · exact .inr (by omega_using [e])) (by omega_using [hbE, hj]),
      i.bits j hj]
  · rw [params _ (by simp), i.coeffA]
  · rw [params _ (by simp), i.coeffB]

/-- `HInputs` for the curve `C`: `a` and the `b` of its `CombForm` (`3b`,
or `b` for `a = -3`) in Montgomery's form. -/
abbrev HCurveInputs (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr) (B hb st : Nat)
    (s : State) : Prop :=
  HInputs K base T (tableWords K C tbl) B hb (K.w * st * K.J) (C.a * 2 ^ (64 * K.L.M.n) % C.p)
    ((CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p) s

theorem HConfigR.keep {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfigR K C P tbl st hb) {base T : Addr} {B : Nat} {s t : State} {rs : List Reg}
    (i : HCurveInputs K C tbl base T B hb st s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (keep : Rest rs s t) (r12 : Reg.r12 ∉ rs) (mem : Unch base (loopWrites K) s.mem t.mem)
    (syms : t.syms = s.syms) : HCurveInputs K C tbl base T B hb st t :=
  i.keep h.layout h.loopApart h.bitsEnd hd keep r12 mem syms

/-! ## The signed entry -/

/-- `-y` of an entry, in Montgomery's form. -/
theorem toM_negY {p R y : Nat} [NeZero p] (hlt : y < p) : toM p R ((p - y) % p) = -toM p R y := by
  have sub := toM_sub (m := p) (R := R) (A := 0) (B := y) (by omega_using [hlt])
  simp only [Nat.zero_add, toM_zero] at sub
  grind

/-- The entry of comb `c` in round `i` (`r11 = c + 2²² i`), signed, in the
point functions' `Q`: `[hDig B w st c i]P`. -/
theorem hentry_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr} {B i c : Nat}
    (inp : HCurveInputs K C tbl base T B hb st s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩) :
    WP isa (K.hentry hb st) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul (hDig B K.w st c i) P) ∧ tmv C K.L.M.n base t K.Q.z = 1 ∧
      (∀ x ∈ [K.P.x, K.P.y, K.P.z, K.O.x, K.O.y, K.O.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) := by
  unfold TCombCfg.hentry
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain hfit : C.p ≤ 2 ^ (64 * K.L.M.n) := Nat.le_of_lt h.modulus.m_lt
  have lo := h.layout.low
  obtain hl := lay_nums h.layout.n3 h.layout.n6
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨rx, ry, rz, zlo, nlo⟩ := lo
  obtain qx : K.Q.x = Impl.Weierstrass.Point.qAt K.L.M.n := by simp only [TCombCfg.Q, ptAt, h.qBase]
  have hbE := h.bitsEnd
  obtain hc8 : c < 256 := by have := h.J8; omega_using [hc, this]
  obtain hi10 : i < 1024 := by have := h.st10; omega_using [hi, this]
  refine WP.seq (WP.mono_syms (hdigit_ok K inp.scr h.w2 h.w9 h.encWs hi hc hbE hc8 hi10 gc inp.bits)
    fun u ⟨gu, ku⟩ syu => ?_)
  obtain iu : HCurveInputs K C tbl base T B hb st u :=
    h.keep inp hd ku.keep (by decide) (by rw [ku.mem]; exact Unch.refl _ _ _) syu
  obtain hidx := hIdx_lt B K.w st c i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  refine WP.seq (WP.mono_syms (selectTable_ok K (a := hIdx B K.w st c i + 1) iu.scr
    (by simp only [TCombCfg.Q, ptAt, h.qBase]; omega_using [hl]) (by omega_using [hl, zlo])
    (.inl (by rw [qx]; exact Nat.le_trans zlo (oAt_le_qAt _))) (Nat.lt_of_lt_of_le h.one_lt hfit) iu.zero
    (by have := h.layout.n3; omega_using [this]) h.halfBound (by omega_using [hidx, hHd]) gu
    (by rw [ku.keep.gpr .r11 (by decide), gc]; exact hctr_row h.rowWrap) iu.table iu.symbol h.hamb.len h.hamb.lenH hc hp hfit hd
    h.encRow h.encEntry h.encH) fun v ⟨xv, yv, zv, kv, ov⟩ syv => ?_)
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at xv yv zv
  obtain ouv := ov.unch.cover (h.layout.q_cover h.qBase)
  obtain iv : HCurveInputs K C tbl base T B hb st v := h.keep iu hd kv (by decide) ouv syv
  obtain ylt : wordsVal v.mem base K.Q.y K.L.M.n < C.p := by rw [yv]; exact Nat.mod_lt _ hp
  obtain oldR : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z],
      wordsVal v.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    obtain lowx := h.layout.low x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp)
    rw [ov.wordsVal (.inl (by rw [qx]; exact Nat.le_trans lowx (oAt_le_qAt _)))
      (by have := inp.scr.nowrap; omega_using [hl, lowx]), ku.mem]
  obtain hbL := h.loopApart
  obtain mask : ∀ a, Rest VG.Proof.Weierstrass.Arm.Mont.callClob v a →
      Unch base [(K.neg, 8 * K.L.M.n), (VG.Impl.Weierstrass.Arm.Mont.own K.L.M.n, 64 * K.L.M.n)] v.mem a.mem →
      WP isa (.block (K.hsignMask hb st)) a fun b =>
        b.gpr .r10 = (if hTop B K.w st c i = true then 0 else BitVec.allOnes 32) ∧ RegOnly [.r4, .r10] a b := by
    intro a keep mem
    refine hsignMask_ok K (iv.scr.of_rest keep (by decide)) (by have := h.w2; omega_using [this]) h.encWs hi hc
      hbE hc8 hi10 (by rw [keep.gpr .r11 (by decide), kv.gpr .r11 (by decide), ku.keep.gpr .r11 (by decide), gc])
      fun q hq => ?_
    obtain mem' := mem.cover h.layout.sub_cover
    obtain ap : ∀ w ∈ loopWrites K, hb + q + 1 ≤ w.1 ∨ w.1 + w.2 ≤ hb + q := fun w hw =>
      (hbL w hw).elim (fun e => .inl (by omega_using [e, hq])) (fun e => .inr (by omega_using [e]))
    rw [mem'.byte ap (by omega_using [hbE, hq]), iv.bits q hq]
  refine WP.mono (negate_ok K (hTop B K.w st c i = true) h.layout h.qBase iv.scr iv.far
    h.fieldM h.fieldK h.modulus iv.zero ylt mask) fun t ⟨kt, ot, rt, xt, yt, zt, pt⟩ => ?_
  obtain ku' : Rest VG.Proof.Weierstrass.Arm.Mont.callClob s u := ku.keep.mono (by
    simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob])
  obtain kv' : Rest VG.Proof.Weierstrass.Arm.Mont.callClob u v := kv.mono (by
    simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob])
  refine ⟨ku'.trans (kv'.trans kt), ?_, fun x hx => (rt x hx).trans (oldR x hx), ?_, ?_, ?_, ?_⟩
  · have ou : Unch base (loopWrites K) s.mem u.mem := by rw [ku.mem]; exact Unch.refl _ _ _
    exact (ou.trans (ouv.trans ot)).cover fun w hw => ⟨w, by
      simpa only [List.mem_append, or_self] using hw, Nat.le_refl _, Nat.le_refl _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [xt, yt, zt, xv, zv]
    refine ⟨Nat.mod_lt _ hp, ?_, h.one_lt⟩
    split
    · exact ylt
    · exact Nat.mod_lt _ hp
  · obtain hR : Rep C (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.x K.L.M.n))
        (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.y K.L.M.n))
        (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.z K.L.M.n))
        (ptN C (combAt tbl c (hIdx B K.w st c i))) := by
      rw [xv, yv, zv, toM_mont h.unit, toM_mont h.unit, h.one]
      exact rep_affine' hC _ _
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [xt, yt, zt, hDig_pt h.hamb (by have := h.w2; omega_using [this]) hc]
    cases ht : hTop B K.w st c i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [toM_negY ylt]
      exact Rep.negY hR
    · simp only [↓reduceIte]
      exact hR
  · show toM _ _ _ = 1
    rw [zt, zv, h.one]
  · intro x hx
    obtain px : x + 8 * K.L.M.n ≤ K.Q.x := by
      rw [qx]
      simp only [TCombCfg.P, TCombCfg.O, ptAt, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [Impl.Weierstrass.Point.elemBytes] at hl
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp only [Impl.Weierstrass.Point.elemBytes]) <;>
        omega_using [hl]
    rw [pt x hx, ov.wordsVal (.inl px) (by have := inp.scr.nowrap; omega_using [hl, px, qx]), ku.mem]

/-! ## The additions -/

theorem formOps_opsOk (f : CombForm) (aff : Bool) : OpsOk (f.ops aff sId pId qId oId) := by
  cases f <;> cases aff
  · exact rcbIds_opsOk
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · exact rcbIds_opsOk
  · exact rcb0m_opsOk

/-- A call of the form `f`'s point function (`Q` affine if `aff`), from the
working space at `r12`: only `r0`–`r3`, `r10`, `O` and the own working space
change, and `O` holds what the form's operations compute from the slots. -/
theorem formCall_ok {S : Impl.Weierstrass.Mont.Modulus} {m k : Nat} [NeZero m] (hm : S.m = m) (hk : S.k = k)
    (hM : VG.Proof.Weierstrass.Arm.Mont.ModOk k m) (hodd : m % 2 = 1) (hk6 : k ≤ 6) (f : CombForm)
    (aff : Bool) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hf : Far s base 8192)
    (hlt : ∀ x ∈ rIds, wordsVal s.mem base (enc k false x) k < m) {u : Bool} :
    WP isa (formCall S f aff u) s fun s' => Rest [.r10, .r0, .r1, .r2, .r3] s s' ∧
      Outs base [(Impl.Weierstrass.Point.oAt k, 3 * Impl.Weierstrass.Point.elemBytes k),
        (Impl.Weierstrass.Point.ownAt k, 4096 - Impl.Weierstrass.Point.ownAt k)] s.mem s'.mem ∧
      (∀ j < 3, wordsVal s'.mem base (enc k false j) k < m) ∧
      (Eb k m false s'.mem base 0, Eb k m false s'.mem base 1, Eb k m false s'.mem base 2) =
        (runOps (f.ops aff sId pId qId oId) (Eb k m false s.mem base) 0,
          runOps (f.ops aff sId pId qId oId) (Eb k m false s.mem base) 1,
          runOps (f.ops aff sId pId qId oId) (Eb k m false s.mem base) 2) := by
  obtain ⟨c, w, m', k', d⟩ := S
  dsimp only at hm hk
  subst hm hk
  rw [formCall]
  refine WP.seq (wp_mov (op2_reg _ _) fun s₁ u₁ => wp_mov (op2_reg _ _) fun s₂ u₂ => WP.block_nil ?_)
  obtain k₂ : Rest [.r10, .r0] s s₂ := (u₁.rest (by simp)).trans (u₂.rest (by simp))
  obtain m₂ : s₂.mem = s.mem := by rw [u₂.mem, u₁.mem]
  obtain g10 : s₂.gpr .r10 = s.gpr .lr := by rw [u₂.other _ (by decide), u₁.gpr]
  obtain g0 : s₂.gpr .r0 = s.gpr .r12 := by rw [u₂.gpr, u₁.other _ (by decide)]
  obtain hf₂ : Far s₂ base 8192 := hf.of_rest k₂
  obtain hcov : Covers [⟨base, 8192⟩] s₂.wr := by
    obtain h := hf₂.write (d := 0) (n := 8192) (by omega_using [])
    simp only [off, BitVec.add_zero] at h
    exact Covers.one h
  obtain e0 : ∀ t : State, t.gpr .r0 = s.gpr .r12 → State.addr (t.gpr .r0) = base := fun t h => by
    rw [h]; exact hs.wb
  refine WP.seq (WP.callCalls (k := ⟨fun t => PrePt k' m' false t ∧ t.gpr .r0 = s.gpr .r12 ∧ t.mem = s.mem,
      fun t t' => Outs (State.addr (t.gpr .r0)) [(Impl.Weierstrass.Point.oAt k', 3 * Impl.Weierstrass.Point.elemBytes k'),
          (Impl.Weierstrass.Point.ownAt k', 4096 - Impl.Weierstrass.Point.ownAt k')] t.mem t'.mem ∧
        t'.gpr .r12 = t.gpr .r0 ∧
        (∀ j < 3, wordsVal t'.mem (State.addr (t.gpr .r0)) (enc k' false j) k' < m') ∧
        (Eb k' m' false t'.mem (State.addr (t.gpr .r0)) 0, Eb k' m' false t'.mem (State.addr (t.gpr .r0)) 1,
          Eb k' m' false t'.mem (State.addr (t.gpr .r0)) 2) =
        (runOps (f.ops aff sId pId qId oId) (Eb k' m' false t.mem (State.addr (t.gpr .r0))) 0,
          runOps (f.ops aff sId pId qId oId) (Eb k' m' false t.mem (State.addr (t.gpr .r0))) 1,
          runOps (f.ops aff sId pId qId oId) (Eb k' m' false t.mem (State.addr (t.gpr .r0))) 2),
      fun _ _ => True, none⟩)
    (fun t ⟨hp, _, _⟩ => by
      obtain ⟨tr, t', he, A, O, R, L, E⟩ :=
        fnOps_ok (S := ⟨c, w, m', k', d⟩) hM hodd (formOps_opsOk f aff) hp
      exact ⟨tr, t', he, A, O, R, L, E⟩)
    (rd := []) (wr := [⟨base, 8192⟩])
    ⟨⟨rfl, by rw [State.withRegions_wr, State.withRegions_gpr, State.callEntry_gpr _ (by decide),
        e0 _ g0],
      by rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), g0, hs.wb_toNat]; exact hf.nowrap,
      hM.n3, hk6,
      fun x hx => by
        rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), e0 _ g0, State.withRegions_mem,
          State.callEntry_mem, m₂]
        exact hlt x hx⟩,
      by rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), g0],
      by rw [State.withRegions_mem, State.callEntry_mem, m₂]⟩
    (Covers.right hcov) hcov ?_ (fnOps_noFrames _ _ _ u))
  intro s₇ r₇ w₇ p₇ _ hp₇ _ ⟨O, R, L, E⟩
  simp only [State.withRegions_mem, State.callEntry_mem, m₂, State.withRegions_gpr] at O R L E
  rw [State.callEntry_gpr _ (by decide), g0] at R
  rw [State.callEntry_gpr _ (by decide), e0 _ g0] at O L E
  refine wp_mov (op2_reg _ _) fun s₈ u₈ => WP.block_nil ?_
  have hm : s₈.mem = s₇.mem := u₈.mem
  refine ⟨⟨fun r hr => ?_, by rw [u₈.rd, r₇, k₂.rd], by rw [u₈.wr, w₇, k₂.wr],
    by rw [u₈.sp, p₇, k₂.sp]⟩, by rw [hm]; exact O, by rw [hm]; exact L, by rw [hm]; exact E⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h10, h0, h1, h2, h3⟩ := hr
  by_cases hlr : r = .lr
  · subst hlr
    rw [u₈.gpr, hp₇ _ (by decide) (by decide), g10]
  by_cases h12 : r = .r12
  · subst h12
    rw [u₈.other _ (by decide), R]
  obtain hpres : r ∈ preserved := by revert h10 h0 h1 h2 h3 h12 hlr; cases r <;> decide
  rw [u₈.other _ hlr, hp₇ r hpres hlr, k₂.gpr r (by simp [h10, h0])]

/-- `R = R + Q` by a call of the form `f`'s point function (`Q` affine if
`aff`), from `R` and `Q` standing for `P` and `Q`, `a` and the form's `b`. -/
theorem addF_ok (K : TCombCfg) {C : Curve} (hC : Law C) {f : CombForm} (hfo : FormOk C f) (aff : Bool)
    {s : State} {base : Addr} (h : Layout K) (hq : K.qBase = Impl.Weierstrass.Point.qAt K.L.M.n)
    (hs : Scr s base 4096) (hf : Far s base 8192)
    (hm : K.F.m = C.p) (hn : K.F.k = K.L.M.n) (hM : VG.Proof.Weierstrass.Arm.Mont.ModOk K.L.M.n C.p)
    (hlt : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.Q.x, K.Q.y, K.Q.z,
      Impl.Weierstrass.Point.aAt K.L.M.n, Impl.Weierstrass.Point.b3At K.L.M.n],
      wordsVal s.mem base x K.L.M.n < C.p)
    {P Q : Point C} (hP : onCurve C P = true) (hQ : onCurve C Q = true)
    (ha : tmv C K.L.M.n base s (Impl.Weierstrass.Point.aAt K.L.M.n) = Fin.ofNat C.p C.a)
    (hb : tmv C K.L.M.n base s (Impl.Weierstrass.Point.b3At K.L.M.n) = Fin.ofNat C.p (f.b3 C.b))
    (hz : aff = true → tmv C K.L.M.n base s K.Q.z = 1)
    (hRp : Rep C (tmv C K.L.M.n base s K.L.R.x) (tmv C K.L.M.n base s K.L.R.y) (tmv C K.L.M.n base s K.L.R.z) P)
    (hQp : Rep C (tmv C K.L.M.n base s K.Q.x) (tmv C K.L.M.n base s K.Q.y) (tmv C K.L.M.n base s K.Q.z) Q) :
    WP isa (K.addF f aff) s fun t =>
      Rest [.r4, .r10, .r0, .r1, .r2, .r3] s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (Spec.Weierstrass.add P Q) := by
  unfold TCombCfg.addF
  obtain hl := lay_nums h.n3 h.n6
  have low := h.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low hlt
  obtain ⟨rx, ry, rz, hzero, hneg⟩ := low
  obtain ⟨lx, ly, lz, lqx, lqy, lqz, la, lb⟩ := hlt
  obtain cp := copyPt_conds (a := K.L.R) h.n3 h.n6 rfl (.inl rfl)
    (Nat.le_trans rx (oAt_le_pAt _)) (Nat.le_trans ry (oAt_le_pAt _)) (Nat.le_trans rz (oAt_le_pAt _))
  refine WP.seq (WP.mono (copyPt_ok hs cp.1 cp.2.1 cp.2.2) fun u ⟨px, py, pz, keep, outs⟩ => ?_)
  simp only [TCombCfg.P, ptAt] at px py pz outs
  obtain hsu := hs.of_rest keep (by decide)
  obtain hfu := hf.of_rest keep
  obtain other : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z, Impl.Weierstrass.Point.aAt K.L.M.n,
      Impl.Weierstrass.Point.b3At K.L.M.n],
      wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    apply (Outs.unch outs).wordsVal
    · simp only [TCombCfg.Q, ptAt, hq] at hx
      exact lay_cases K.L.M.n h.n3 h.n6 (by decide) (by decide) (by decide) (by decide) x hx
    · have := hs.nowrap
      obtain bx : x + 8 * K.L.M.n ≤ 4096 := by
        simp only [TCombCfg.Q, ptAt, hq] at hx
        exact lay_cases K.L.M.n h.n3 h.n6 (by decide) (by decide) (by decide) (by decide) x hx
      omega_arith
  obtain hltu : ∀ x ∈ rIds, wordsVal u.mem base (enc K.L.M.n false x) K.L.M.n < C.p := by
    apply rIds_lt_of false
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [px]; exact lx
    · rw [py]; exact ly
    · rw [pz]; exact lz
    · have lt := lqx
      rw [← other K.Q.x (by simp)] at lt
      simp only [TCombCfg.Q, ptAt, hq] at lt
      exact lt
    · have lt := lqy
      rw [← other K.Q.y (by simp)] at lt
      simp only [TCombCfg.Q, ptAt, hq] at lt
      exact lt
    · have lt := lqz
      rw [← other K.Q.z (by simp)] at lt
      simp only [TCombCfg.Q, ptAt, hq] at lt
      exact lt
    · rw [other _ (by simp)]; exact la
    · rw [other _ (by simp)]; exact lb
  refine WP.seq (WP.mono (formCall_ok hm hn hM (ModOk.odd hM) h.n6 f aff hsu hfu hltu)
    fun v ⟨kv, ov, lv, eqv⟩ => ?_)
  obtain hsv := hsu.of_rest kv (by decide)
  obtain backIn : ∀ d ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.O.x, K.O.y, K.O.z], d + 8 * K.L.M.n ≤ 4096 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨by omega_arith, by omega_arith, by omega_arith, ?_⟩
    simp only [TCombCfg.O, ptAt]
    exact lay_cases K.L.M.n h.n3 h.n6 (by decide) (by decide) (by decide) (by decide)
  obtain backApart : ∀ d ∈ [K.L.R.x, K.L.R.y, K.L.R.z], ∀ e ∈ [K.O.x, K.O.y, K.O.z],
      d + 8 * K.L.M.n ≤ e ∨ e + 8 * K.L.M.n ≤ d := by
    intro d hd e he
    obtain dl : d + 8 * K.L.M.n ≤ Impl.Weierstrass.Point.oAt K.L.M.n := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> with_reducible assumption
    obtain el : Impl.Weierstrass.Point.oAt K.L.M.n ≤ e := by
      simp only [TCombCfg.O, ptAt] at he
      exact lay_cases K.L.M.n h.n3 h.n6 (by decide) (by decide) (by decide) (by decide) e he
    exact .inl (Nat.le_trans dl el)
  refine WP.mono (copyPt_ok hsv backIn h.apart backApart) fun t ⟨tx, ty, tz, kt, ot⟩ => ?_
  refine ⟨(keep.mono (by simp)).trans ((kv.mono (by simp)).trans (kt.mono (by simp))), ?_, ?_, ?_⟩
  · apply ((Outs.unch outs).trans ((Outs.unch ov).trans (Outs.unch ot))).cover
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl) | ((rfl | rfl) | (rfl | rfl | rfl))
    all_goals simp only [loopWrites, List.mem_cons, List.not_mem_nil, or_false]
    all_goals first
      | exact ⟨_, Or.inl rfl, Nat.le_refl _, Nat.le_refl _⟩
      | exact ⟨_, Or.inr (Or.inl rfl), Nat.le_refl _, Nat.le_refl _⟩
      | exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), Nat.le_refl _, Nat.le_refl _⟩
      | exact ⟨(Impl.Weierstrass.Point.oAt K.L.M.n, 72 * K.L.M.n),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
          lay_cases K.L.M.n h.n3 h.n6 (by decide) (by decide) (by decide) (by decide)⟩
      | exact ⟨(Impl.Weierstrass.Point.ownAt K.L.M.n, 4096 - Impl.Weierstrass.Point.ownAt K.L.M.n),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), Nat.le_refl _, Nat.le_refl _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [tx, ty, tz]
    simpa only [TCombCfg.O, ptAt, enc_0, enc_1, enc_2] using
      And.intro (lv 0 (by decide)) (And.intro (lv 1 (by decide)) (lv 2 (by decide)))
  · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [tx, ty, tz]
    rw [Eb, Eb, Eb, enc_0, enc_1, enc_2, Prod.mk.injEq, Prod.mk.injEq] at eqv
    obtain ⟨e0, e1, e2⟩ := eqv
    simp only [TCombCfg.O, ptAt]
    rw [e0, e1, e2]
    generalize hE : Eb K.L.M.n C.p false u.mem base = E
    rw [ops_eq]
    obtain k6 : runOps (ofN (formN f aff) sId pId qId oId) E 0 =
        runOps (formN f aff) (fun y => E (rcbσ sId pId qId oId y)) 6 := ofN_run (formN_ok f aff) rcbIds_apart E 6
    obtain k7 : runOps (ofN (formN f aff) sId pId qId oId) E 1 =
        runOps (formN f aff) (fun y => E (rcbσ sId pId qId oId y)) 7 := ofN_run (formN_ok f aff) rcbIds_apart E 7
    obtain k8 : runOps (ofN (formN f aff) sId pId qId oId) E 2 =
        runOps (formN f aff) (fun y => E (rcbσ sId pId qId oId y)) 8 := ofN_run (formN_ok f aff) rcbIds_apart E 8
    rw [k6, k7, k8]
    obtain oa := other (Impl.Weierstrass.Point.aAt K.L.M.n) (by simp)
    obtain ob := other (Impl.Weierstrass.Point.b3At K.L.M.n) (by simp)
    obtain ox := other K.Q.x (by simp)
    obtain oy := other K.Q.y (by simp)
    obtain oz := other K.Q.z (by simp)
    simp only [TCombCfg.Q, ptAt, hq] at ox oy oz hQp hz
    refine formN_rep (e := fun y => E (rcbσ sId pId qId oId y)) hC hfo hP hQ ?_ ?_ ?_ ?_ ?_
    · show E 9 = _
      rw [← hE, ← ha, Eb, enc_9, oa]
    · show E 10 = _
      rw [← hE, ← hb, Eb, enc_10, ob]
    · intro haff
      show E 8 = _
      rw [← hE, ← hz haff, Eb, enc_8]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [oz]
    · show Rep C (E 3) (E 4) (E 5) P
      rw [← hE, Eb, Eb, Eb, enc_3, enc_4, enc_5, px, py, pz]
      exact hRp
    · show Rep C (E 6) (E 7) (E 8) Q
      rw [← hE, Eb, Eb, Eb, enc_6, enc_7, enc_8]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ox, oy, oz]
      exact hQp

/-- The form's set-up: for `a = -3`, `b` (`bm`) over the `3b` slot. -/
theorem formSetup_ok (K : TCombCfg) (h : Layout K) {s : State} {base : Addr} (hs : Scr s base 4096)
    (f : CombForm) {bm : Nat} (hbm : bm < 2 ^ (64 * K.L.M.n)) :
    WP isa (.block (K.formSetup f bm)) s fun t =>
      Rest [.r4] s t ∧ Outside base (Impl.Weierstrass.Point.b3At K.L.M.n) (8 * K.L.M.n) s.mem t.mem ∧
      (f = .m3 → wordsVal t.mem base (Impl.Weierstrass.Point.b3At K.L.M.n) K.L.M.n = bm) ∧
      (f ≠ .m3 → t.mem = s.mem) := by
  cases f with
  | m3 =>
    obtain hl := lay_nums h.n3 h.n6
    exact WP.mono (setConst_ok hs (o := Impl.Weierstrass.Point.b3At K.L.M.n) (by omega_using [hl]) hbm)
      fun _ ⟨V, R, O⟩ => ⟨R, O, fun _ => V, fun hn => absurd rfl hn⟩
  | gen => exact WP.block_nil ⟨Rest.refl _ _, Outside.refl _ _ _ _, fun e => CombForm.noConfusion e, fun _ => rfl⟩
  | m0 => exact WP.block_nil ⟨Rest.refl _ _, Outside.refl _ _ _ _, fun e => CombForm.noConfusion e, fun _ => rfl⟩

private theorem b3_ne {f : CombForm} (h : f ≠ .m3) (b : Nat) : f.b3 b = 3 * b := by
  cases f
  · rfl
  · exact absurd rfl h
  · rfl

/-! ## The rounds -/

/-- The signed comb's invariant: `R` represents `[z]P`, `r11 = j`, the
inputs are kept, and only `powClob` and `writes` changed since `s₀`. -/
structure HInv (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (z : Int) (j : Nat) (s : State) : Prop where
  inp : HCurveInputs K C tbl base T B hb st s
  lt : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal s.mem base x K.L.M.n < C.p
  rep : Rep C (tmv C K.L.M.n base s K.L.R.x) (tmv C K.L.M.n base s K.L.R.y) (tmv C K.L.M.n base s K.L.R.z)
    (zmul z P)
  r11 : s.gpr .r11 = BitVec.ofNat 32 j
  keep : Rest powClob s₀ s
  unch : Unch base (writes K) s₀.mem s.mem

/-- The flags alone changed. -/
theorem HInv.flags {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) {s₀ s t : State} {base T : Addr} {B j : Nat} {z : Int}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (I : HInv K C P tbl base T B hb st s₀ z j s) (f : Fupd s t) (sy : t.syms = s.syms) :
    HInv K C P tbl base T B hb st s₀ z j t := by
  refine ⟨h.keep I.inp hd (f.rest []) (by decide) (by rw [f.mem]; exact Unch.refl _ _ _) sy,
    fun x hx => by rw [f.mem]; exact I.lt x hx, ?_, by rw [f.gpr]; exact I.r11, I.keep.trans (f.rest _),
    by rw [f.mem]; exact I.unch⟩
  show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [f.mem]; exact I.rep

/-- `R = R + Q` by the curve's form (`Q` affine if `aff`), from the invariant
at `s` and `Q = [z']P` at `v`, where only `callClob` and `loopWrites` but `R`
changed. -/
theorem hsum_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) {s₀ s v : State} {base T : Addr} {B j : Nat} {z z' : Int}
    (I : HInv K C P tbl base T B hb st s₀ z j s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (kv : Rest VG.Proof.Weierstrass.Arm.Mont.callClob s v) (ov : Unch base (loopWrites K) s.mem v.mem)
    (rv : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal v.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n)
    (lv : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal v.mem base x K.L.M.n < C.p)
    (pv : Rep C (tmv C K.L.M.n base v K.Q.x) (tmv C K.L.M.n base v K.Q.y) (tmv C K.L.M.n base v K.Q.z)
      (zmul z' P))
    (aff : Bool) (hz : aff = true → tmv C K.L.M.n base v K.Q.z = 1)
    (syv : v.syms = s.syms) :
    WP isa (K.addF (CombForm.ofA C.p C.a) aff) v fun t =>
      t.syms = v.syms → HInv K C P tbl base T B hb st s₀ (z + z') j t := by
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain iv : HCurveInputs K C tbl base T B hb st v := h.keep I.inp hd kv (by decide) ov syv
  obtain hlt : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.Q.x, K.Q.y, K.Q.z,
      Impl.Weierstrass.Point.aAt K.L.M.n, Impl.Weierstrass.Point.b3At K.L.M.n],
      wordsVal v.mem base x K.L.M.n < C.p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by rw [rv K.L.R.x (by simp)]; exact I.lt _ (by simp), by rw [rv K.L.R.y (by simp)]; exact I.lt _ (by simp),
      by rw [rv K.L.R.z (by simp)]; exact I.lt _ (by simp), lv _ (by simp), lv _ (by simp), lv _ (by simp),
      iv.coeffA ▸ Nat.mod_lt _ hp, iv.coeffB ▸ Nat.mod_lt _ hp⟩
  obtain rrep : Rep C (tmv C K.L.M.n base v K.L.R.x) (tmv C K.L.M.n base v K.L.R.y)
      (tmv C K.L.M.n base v K.L.R.z) (zmul z P) := by
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [rv _ (by simp), rv _ (by simp), rv _ (by simp)]
    exact I.rep
  obtain hP := h.hamb.onP
  obtain ha : tmv C K.L.M.n base v (Impl.Weierstrass.Point.aAt K.L.M.n) = Fin.ofNat C.p C.a := by
    show toM _ _ _ = _
    rw [iv.coeffA, toM_mont h.unit]
  obtain hb : tmv C K.L.M.n base v (Impl.Weierstrass.Point.b3At K.L.M.n) =
      Fin.ofNat C.p ((CombForm.ofA C.p C.a).b3 C.b) := by
    show toM _ _ _ = _
    rw [iv.coeffB, toM_mont h.unit]
  refine WP.mono_syms (addF_ok K hC (formOk_ofA C) aff h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus
    hlt (hC.onCurve_zmul hP z) (hC.onCurve_zmul hP z') ha hb hz rrep pv)
    fun t ⟨kt, ot, lt, pa⟩ syt syt' => ?_
  obtain kvt : Rest powClob s t :=
    (kv.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob, VG.Proof.Mont.Arm.clob])).trans
      (kt.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))
  obtain unchL : Unch base (loopWrites K) s.mem t.mem :=
    (ov.trans ot).cover fun w hw' => ⟨w, by
      simpa only [List.mem_append, or_self] using hw', Nat.le_refl _, Nat.le_refl _⟩
  refine ⟨h.keep I.inp hd kvt (by decide) unchL (by rw [syt', syv]), lt, ?_,
    by rw [kt.gpr .r11 (by decide), kv.gpr .r11 (by decide)]; exact I.r11, I.keep.trans kvt,
    (I.unch.trans (unchL.cover h.layout.loop_cover)).cover fun w hw' => ⟨w, by
      simpa only [List.mem_append, or_self] using hw', Nat.le_refl _, Nat.le_refl _⟩⟩
  rw [hC.add_zmul hP] at pa
  exact pa

/-- What the invariant holds but `R`: before the first entry. -/
structure HPre (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (j : Nat) (s : State) : Prop where
  inp : HCurveInputs K C tbl base T B hb st s
  r11 : s.gpr .r11 = BitVec.ofNat 32 j
  keep : Rest powClob s₀ s
  unch : Unch base (writes K) s₀.mem s.mem

theorem HInv.pre {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    {s₀ s : State} {base T : Addr} {B j : Nat} {z : Int} (I : HInv K C P tbl base T B hb st s₀ z j s) :
    HPre K C tbl base T B hb st s₀ j s := ⟨I.inp, I.r11, I.keep, I.unch⟩

/-- Writes of `r4` and of `r11 = v` keep the invariant. -/
theorem HInv.reg {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) {s₀ s t : State} {base T : Addr} {B j v : Nat} {z : Int}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (I : HInv K C P tbl base T B hb st s₀ z j s) (k : Rest [.r4, .r11] s t) (m : t.mem = s.mem)
    (g : t.gpr .r11 = BitVec.ofNat 32 v) (sy : t.syms = s.syms) :
    HInv K C P tbl base T B hb st s₀ z v t := by
  refine ⟨h.keep I.inp hd k (by decide) (by rw [m]; exact Unch.refl _ _ _) sy,
    fun x hx => by rw [m]; exact I.lt x hx, ?_, g, I.keep.trans (k.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])),
    by rw [m]; exact I.unch⟩
  show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [m]; exact I.rep

/-- `Z` for the first entry: whether `r11 = v` is the counter of comb `J - 1`
of round `st - 1`. -/
theorem hfirst_ok (K : TCombCfg) {s : State} {st v : Nat}
    (e1 : encodable (BitVec.ofNat 32 (4194304 * (st - 1))) = true)
    (e2 : encodable (BitVec.ofNat 32 (K.J - 1)) = true) (hv : v < 2 ^ 32)
    (ht : TCombCfg.hctr (K.J - 1) (st - 1) < 2 ^ 32) (g : s.gpr .r11 = BitVec.ofNat 32 v) :
    WP isa (.block (K.hfirst st)) s fun t =>
      t.z = decide (v = TCombCfg.hctr (K.J - 1) (st - 1)) ∧ RegOnly [.r4] s t := by
  unfold TCombCfg.hfirst
  refine wp_mov (op2_imm e1) fun s₁ u₁ => wp_dp (op2_imm e2) fun s₂ u₂ => wp_cmp (op2_reg _ _) fun s₃ f₃ z₃ =>
    WP.block_nil ⟨?_, ⟨(u₁.rest (by simp)).trans ((u₂.rest (by simp)).trans (f₃.rest _)),
      by rw [f₃.mem, u₂.mem, u₁.mem]⟩⟩
  rw [z₃, u₂.other .r11 (by decide), u₁.other .r11 (by decide), g, u₂.gpr, dpVal, u₁.gpr, ← BitVec.ofNat_add,
    show 4194304 * (st - 1) + (K.J - 1) = TCombCfg.hctr (K.J - 1) (st - 1) by rw [TCombCfg.hctr, Nat.add_comm]]
  exact ofNat_sub_beq hv ht

/-- `Z` for the round's last comb, `c = 0`, from `r11 = c + 2²² i`. -/
theorem hlast_ok {s : State} {c i : Nat} (hc : c < 256)
    (g : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i)) :
    WP isa (.block TCombCfg.hlast) s fun t => t.z = decide (c = 0) ∧ RegOnly [.r4] s t := by
  unfold TCombCfg.hlast
  refine wp_dp (op2_imm (by decide)) fun s₁ u₁ => wp_cmp (op2_imm (by decide)) fun s₂ f₂ z₂ =>
    WP.block_nil ⟨?_, ⟨(u₁.rest (by simp)).trans (f₂.rest _), by rw [f₂.mem, u₁.mem]⟩⟩
  rw [z₂, u₁.gpr, dpVal, g, hctr_and hc, show BitVec.ofNat 32 c - 0 = BitVec.ofNat 32 c from BitVec.sub_zero _,
    VG.Proof.X25519.Arm.ofNat_beq_zero (by omega_using [hc])]

/-- The next comb `c` of round `i`, from `r11 = c + 1 + 2²² i`: its signed
entry to `R` if it is the first (then `z = 0`), else added to `R`, and `Z`
for `c = 0`. -/
theorem stepH_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) {s₀ s : State} {base T : Addr} {B i c : Nat} {z : Int}
    (I : HPre K C tbl base T B hb st s₀ (TCombCfg.hctr (c + 1) i) s)
    (first : TCombCfg.hctr c i = TCombCfg.hctr (K.J - 1) (st - 1) → z = 0)
    (rest : TCombCfg.hctr c i ≠ TCombCfg.hctr (K.J - 1) (st - 1) →
      HInv K C P tbl base T B hb st s₀ z (TCombCfg.hctr (c + 1) i) s)
    (hi : i < st) (hc : c < K.J)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩) :
    WP isa (K.stepH hb st (CombForm.ofA C.p C.a)) s fun t =>
      HInv K C P tbl base T B hb st s₀ (z + hDig B K.w st c i) (TCombCfg.hctr c i) t ∧ t.z = decide (c = 0) := by
  apply WP.of_syms
  unfold TCombCfg.stepH
  have hJ8 := h.J8
  have hs10 := h.st10
  obtain hc8 : c < 256 := by omega_using [hc, hJ8]
  obtain e1 : TCombCfg.hctr (c + 1) i - 1 = TCombCfg.hctr c i := by unfold TCombCfg.hctr; omega_using []
  obtain dec : WP isa (.block [decCounter]) s fun u =>
      u.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) ∧ RegOnly [.r11] s u :=
    wp_decCounter (by unfold TCombCfg.hctr; omega_using []) I.r11 fun u up =>
      WP.block_nil ⟨by rw [up.gpr, e1], ⟨up.rest (by simp), up.mem⟩⟩
  refine WP.seq (WP.mono_syms dec fun u ⟨gu, ku⟩ syu => ?_)
  obtain iu : HCurveInputs K C tbl base T B hb st u :=
    h.keep I.inp hd ku.keep (by decide) (by rw [ku.mem]; exact Unch.refl _ _ _) syu
  obtain keepu : Rest powClob s₀ u := I.keep.trans (ku.keep.mono (by simp [powClob]))
  obtain unchu : Unch base (writes K) s₀.mem u.mem := by rw [ku.mem]; exact I.unch
  refine WP.seq (WP.mono_syms (hentry_ok K h hC iu hi hc gu hd) fun v ⟨kv, ov, rv, lv, pv, zv, _⟩ syv => ?_)
  obtain gv : v.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kv.gpr .r11 (by decide), gu]
  obtain htop : TCombCfg.hctr (K.J - 1) (st - 1) < 2 ^ 32 := by
    unfold TCombCfg.hctr; omega_using [hJ8, hs10]
  obtain hv32 : TCombCfg.hctr c i < 2 ^ 32 := by unfold TCombCfg.hctr; omega_using [hc8, hi, hs10]
  refine WP.seq (WP.mono_syms (hfirst_ok K h.encRound h.encLast hv32 htop gv) fun w ⟨zw, kw⟩ syw => ?_)
  obtain kvw : Rest VG.Proof.Weierstrass.Arm.Mont.callClob u w :=
    kv.trans (kw.keep.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob]))
  obtain mw : w.mem = v.mem := kw.mem
  obtain ovw : Unch base (loopWrites K) u.mem w.mem := by rw [mw]; exact ov
  obtain body : WP isa (.ite .eq (.block (copyPt K.L.M.n K.L.R K.Q)) (K.addF (CombForm.ofA C.p C.a) true)) w fun a => a.syms = w.syms →
      HInv K C P tbl base T B hb st s₀ (z + hDig B K.w st c i) (TCombCfg.hctr c i) a := by
    by_cases hf : TCombCfg.hctr c i = TCombCfg.hctr (K.J - 1) (st - 1)
    · apply WP.ite true (by change some w.z = some true; rw [zw, decide_eq_true hf])
      · intro _
        obtain sw : Scr w base 4096 := (iu.scr.of_rest kv (by decide)).of_rest kw.keep (by decide)
        have hk3 := h.layout.n3
        have hk6 := h.layout.n6
        obtain hl := lay_nums hk3 hk6
        have low := h.layout.low
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
        obtain ⟨rx, ry, rz, -, -⟩ := low
        obtain gq := q_geom h.layout h.qBase
        refine WP.mono_syms (copyPt_ok sw (n := K.L.M.n) (o := K.L.R) (a := K.Q)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
              omega_using [gq, hl, rx, ry, rz])
          h.layout.apart
          (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
              omega_using [gq, rx, ry, rz]))
          fun a ⟨ax, ay, az, ka, outs⟩ sya _ => ?_
        have Ua : Unch base [(K.L.R.x, 8 * K.L.M.n), (K.L.R.y, 8 * K.L.M.n), (K.L.R.z, 8 * K.L.M.n)]
            w.mem a.mem := Outs.unch outs
        obtain unchL : Unch base (loopWrites K) u.mem a.mem :=
          (ovw.trans Ua).cover fun r hr => ⟨r, by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
            rcases hr with hr | hr
            · exact hr
            · simp only [loopWrites, List.mem_cons, List.not_mem_nil, or_false]
              rcases hr with rfl | rfl | rfl <;> simp, Nat.le_refl _, Nat.le_refl _⟩
        obtain kua : Rest VG.Proof.Weierstrass.Arm.Mont.callClob u a :=
          kvw.trans (ka.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob]))
        rw [first hf, Int.zero_add]
        refine ⟨h.keep iu hd kua (by decide) unchL (by rw [sya, syw, syv]), ?_, ?_, ?_,
          keepu.trans (kua.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob, VG.Proof.Mont.Arm.clob])),
          (unchu.trans (unchL.cover h.layout.loop_cover)).cover fun r hr => ⟨r, by
            simpa only [List.mem_append, or_self] using hr, Nat.le_refl _, Nat.le_refl _⟩⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          rw [ax, ay, az, mw]
          exact ⟨lv _ (by simp), lv _ (by simp), lv _ (by simp)⟩
        · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
          rw [ax, ay, az, mw]; exact pv
        · rw [ka.gpr .r11 (by decide), kw.keep.gpr .r11 (by decide)]; exact gv
      · intro e; cases e
    · apply WP.ite false (by change some w.z = some false; rw [zw, decide_eq_false hf])
      · intro e; cases e
      · intro _
        obtain Iu : HInv K C P tbl base T B hb st s₀ z (TCombCfg.hctr c i) u :=
          (rest hf).reg h hd (ku.keep.mono (by simp)) ku.mem gu syu
        obtain rw' : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z],
            wordsVal w.mem base x K.L.M.n = wordsVal u.mem base x K.L.M.n := fun x hx => by
          rw [mw]; exact rv x hx
        obtain lw : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal w.mem base x K.L.M.n < C.p := fun x hx => by
          rw [mw]; exact lv x hx
        obtain pw : Rep C (tmv C K.L.M.n base w K.Q.x) (tmv C K.L.M.n base w K.Q.y) (tmv C K.L.M.n base w K.Q.z)
            (zmul (hDig B K.w st c i) P) := by
          show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
          rw [mw]; exact pv
        exact WP.mono_syms (hsum_ok K h hC Iu hd kvw ovw rw' lw pw true
          (fun _ => by show toM _ _ _ = 1; rw [mw]; exact zv) (by rw [syw, syv])) fun a ha sya _ => ha sya
  refine WP.seq (WP.mono_syms body fun a ha sya => ?_)
  obtain Ia := ha sya
  exact WP.mono_syms (hlast_ok hc8 Ia.r11) fun t ⟨zt, kt⟩ syt _ =>
    ⟨Ia.reg h hd (kt.keep.mono (by simp)) kt.mem (by rw [kt.keep.gpr .r11 (by decide)]; exact Ia.r11) syt, zt⟩

/-- `R = 2 R`: `Q = R`, then `R = R + Q`. -/
theorem dblH_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) {s₀ s : State} {base T : Addr} {B j : Nat} {z : Int}
    (I : HInv K C P tbl base T B hb st s₀ z j s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩) :
    WP isa (K.dblH (CombForm.ofA C.p C.a)) s fun t => HInv K C P tbl base T B hb st s₀ (2 * z) j t := by
  apply WP.of_syms
  unfold TCombCfg.dblH
  have hk3 := h.layout.n3
  have hk6 := h.layout.n6
  obtain hl := lay_nums hk3 hk6
  have low := h.layout.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨rx, ry, rz, -, -⟩ := low
  obtain cp := copyPt_conds (a := K.L.R) (o := K.qBase) hk3 hk6 rfl (.inr h.qBase)
    (by rw [h.qBase]; exact Nat.le_trans rx (oAt_le_qAt _)) (by rw [h.qBase]; exact Nat.le_trans ry (oAt_le_qAt _))
    (by rw [h.qBase]; exact Nat.le_trans rz (oAt_le_qAt _))
  refine WP.seq (WP.mono_syms (copyPt_ok I.inp.scr (n := K.L.M.n) (o := K.Q) (a := K.L.R)
    cp.1 cp.2.1 cp.2.2) fun u ⟨qx, qy, qz, ku, outs⟩ syu => ?_)
  have U : Unch base [(K.Q.x, 8 * K.L.M.n), (K.Q.y, 8 * K.L.M.n), (K.Q.z, 8 * K.L.M.n)] s.mem u.mem :=
    Outs.unch outs
  obtain gq := q_geom h.layout h.qBase
  obtain ou : Unch base (loopWrites K) s.mem u.mem := U.cover fun w hw' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    refine ⟨(Impl.Weierstrass.Point.oAt K.L.M.n, 72 * K.L.M.n), by simp [loopWrites], ?_⟩
    rcases hw' with rfl | rfl | rfl <;> dsimp only <;> omega_using [gq]
  obtain ru : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    obtain lowx : x + 8 * K.L.M.n ≤ Impl.Weierstrass.Point.oAt K.L.M.n := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    apply U.wordsVal _ (by have := I.inp.scr.nowrap; omega_using [hl, lowx])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.inl (by omega_using [gq, lowx]), .inl (by omega_using [gq, lowx]), .inl (by omega_using [gq, lowx])⟩
  refine WP.mono_syms (hsum_ok K h hC (z' := z) I hd (ku.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob,
    VG.Proof.Mont.Arm.clob])) ou ru ?_ ?_ false (fun h => Bool.noConfusion h) syu) fun t ht syt _ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [qx, qy, qz]
    exact ⟨I.lt _ (by simp), I.lt _ (by simp), I.lt _ (by simp)⟩
  · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [qx, qy, qz]; exact I.rep
  · obtain I' := ht syt
    rw [← Int.two_mul] at I'
    exact I'

/-- The invariant of the loop over round `i`'s combs at `jc`, `R` doubled from
`[z₀]P`: before the first entry (comb `J` of round `st - 1`, with `z₀ = 0`),
or `R` holding the combs from `jc` up added. -/
def HLoop (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (i : Nat) (z₀ : Int) (jc : Nat) (s : State) : Prop :=
  (i = st - 1 ∧ jc = K.J ∧ z₀ = 0 ∧ HPre K C tbl base T B hb st s₀ (TCombCfg.hctr jc i) s) ∨
  ((i = st - 1 → jc < K.J) ∧
    HInv K C P tbl base T B hb st s₀ (z₀ + hPartT B K.w st K.J i jc) (TCombCfg.hctr jc i) s)

/-- A round's combs from the last down: their digits added to `R`. -/
theorem roundLoop_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) {s₀ : State} {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hi : i < st) {z₀ : Int} {s : State} (I : HLoop K C P tbl base T B hb st s₀ i z₀ K.J s) :
    WP isa (.loop (K.stepH hb st (CombForm.ofA C.p C.a)) .ne) s fun t =>
      HInv K C P tbl base T B hb st s₀ (z₀ + hRound B K.w st K.J i) (TCombCfg.hctr 0 i) t := by
  have hJ2 := h.J2
  have hJ8 := h.J8
  refine countLoop_ok (Inv := HLoop K C P tbl base T B hb st s₀ i z₀) (fun j t h1 h2 L => ?_) (fun t L => ?_)
    (by omega_using [hJ2]) I
  · obtain e : TCombCfg.hctr (j - 1 + 1) i = TCombCfg.hctr j i := by rw [Nat.sub_add_cancel h1]
    obtain eP : z₀ + hPartT B K.w st K.J i j + hDig B K.w st (j - 1) i =
        z₀ + hPartT B K.w st K.J i (j - 1) := by
      rw [hPartT_step h1 h2]; omega_using []
    obtain hne : i = st - 1 → j - 1 < K.J := fun _ => by omega_using [h1, h2]
    rcases L with ⟨ei, ej, ez, Pt⟩ | ⟨hlt, It⟩
    · refine WP.mono (stepH_ok K h hC (B := B) (s₀ := s₀) (i := i) (z := z₀ + hPartT B K.w st K.J i j) (c := j - 1) (by rw [e]; exact Pt)
        (fun _ => by rw [ej, hPartT_top, ez, Int.add_zero])
        (fun hf => absurd (by rw [ei, ej]) hf) hi (by omega_using [h1, h2]) hd)
        fun t' ⟨I', z'⟩ => ⟨.inr ⟨hne, by rw [eP] at I'; exact I'⟩, z'⟩
    · refine WP.mono (stepH_ok K h hC (B := B) (s₀ := s₀) (i := i) (z := z₀ + hPartT B K.w st K.J i j) (c := j - 1) (by rw [e]; exact It.pre)
        (fun hf => absurd hf ?_) (fun _ => by rw [e]; exact It) hi (by omega_using [h1, h2]) hd)
        fun t' ⟨I', z'⟩ => ⟨.inr ⟨hne, by rw [eP] at I'; exact I'⟩, z'⟩
      unfold TCombCfg.hctr
      intro eq
      obtain hi' : i = st - 1 := by omega_using [eq, h1, h2, hJ8, hi]
      obtain hj' := hlt hi'
      omega_using [eq, hi', hj', h1, h2, hJ8, hi]
  · rcases L with ⟨-, ej, -, -⟩ | ⟨-, It⟩
    · exact absurd ej (by omega_using [hJ2])
    · rw [hPartT_zero] at It; exact It

/-- The rounds' invariant before round `k - 1`, `R` doubled from `[hHi k]P`
(`HLoop` at comb `J`), and after round `0`, `R = [hHi 0]P` and `r11 = 0`. -/
def HRounds (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (k : Nat) (s : State) : Prop :=
  if k = 0 then HInv K C P tbl base T B hb st s₀ (hHi B K.w st K.J 0) 0 s
  else HLoop K C P tbl base T B hb st s₀ (k - 1) (2 * hHi B K.w st K.J k) K.J s

/-- `r11 = J + 2²² (i - 1)` from `r11 = 2²² i`, with `Z` clear. -/
theorem nextRound_ok (K : TCombCfg) {s : State} {i : Nat} (hi : 1 ≤ i) (hi10 : i < 1024) (hJ8 : K.J < 256)
    (hJ1 : 1 ≤ K.J) (enc : encodable (BitVec.ofNat 32 K.J) = true)
    (g : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr 0 i)) :
    WP isa (.block [.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 4194304)), .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J)),
      testCounter]) s fun t =>
      t.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr K.J (i - 1)) ∧ t.z = false ∧ RegOnly [.r11] s t := by
  refine wp_dp (op2_imm (by decide)) fun s₁ u₁ => wp_dp (op2_imm enc) fun s₂ u₂ => ?_
  obtain g₂ : s₂.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr K.J (i - 1)) := by
    rw [u₂.gpr, dpVal, u₁.gpr, dpVal, g]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, TCombCfg.hctr]
    omega_using [hi, hi10, hJ8]
  refine wp_testCounter (by unfold TCombCfg.hctr; omega_using [hi10, hJ8]) g₂ fun t f z => WP.block_nil
    ⟨by rw [f.gpr]; exact g₂, by rw [z, decide_eq_false (by unfold TCombCfg.hctr; omega_using [hJ1])],
      ⟨(u₁.rest (by simp)).trans ((u₂.rest (by simp)).trans (f.rest _)), by rw [f.mem, u₂.mem, u₁.mem]⟩⟩

/-- Round `k - 1`, and the doubling and counter for the next. -/
theorem roundH_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) {s₀ : State} {base T : Addr} {B k : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (h1 : 1 ≤ k) (h2 : k ≤ st) {s : State} (I : HRounds K C P tbl base T B hb st s₀ k s) :
    WP isa (K.roundH hb st (CombForm.ofA C.p C.a)) s fun t =>
      HRounds K C P tbl base T B hb st s₀ (k - 1) t ∧ t.z = decide (k - 1 = 0) := by
  apply WP.of_syms
  unfold TCombCfg.roundH
  have hs10 := h.st10
  have hJ8 := h.J8
  have hJ2 := h.J2
  rw [HRounds, ite_eq_right (by omega_using [h1])] at I
  refine WP.seq (WP.mono_syms (roundLoop_ok K h hC hd (i := k - 1) (by omega_using [h1, h2]) I)
    fun s₁ I₁ sy₁ => ?_)
  obtain eH : 2 * hHi B K.w st K.J k + hRound B K.w st K.J (k - 1) = hHi B K.w st K.J (k - 1) := by
    have e := hHi_step (B := B) (t := K.w) (s := st) (nc := K.J) (r := k - 1) (by omega_using [h1, h2])
    rw [Nat.sub_add_cancel h1] at e
    omega_using [e]
  rw [eH] at I₁
  have tc : WP isa (.block [testCounter]) s₁ fun s₂ =>
      Fupd s₁ s₂ ∧ s₂.z = decide (TCombCfg.hctr 0 (k - 1) = 0) :=
    wp_testCounter (by unfold TCombCfg.hctr; omega_using [h2, hs10]) I₁.r11 fun s₂ f₂ z₂ => WP.block_nil ⟨f₂, z₂⟩
  refine WP.seq (WP.mono_syms tc fun s₂ ⟨f₂, z₂⟩ sy₂ => ?_)
  obtain I₂ := I₁.flags h hd f₂ sy₂
  by_cases hk : k - 1 = 0
  · apply WP.ite true (by
      change some s₂.z = some true
      rw [z₂, decide_eq_true (by unfold TCombCfg.hctr; omega_using [hk])])
    · intro _
      refine WP.block_nil fun _ => ⟨?_, by rw [z₂, decide_eq_true hk, decide_eq_true (by
        unfold TCombCfg.hctr; omega_using [hk])]⟩
      rw [HRounds, ite_eq_left hk]
      rw [hk, show TCombCfg.hctr 0 0 = 0 from rfl] at I₂
      exact I₂
    · intro e; cases e
  · apply WP.ite false (by
      change some s₂.z = some false
      rw [z₂, decide_eq_false (by unfold TCombCfg.hctr; omega_using [hk])])
    · intro e; cases e
    · intro _
      refine WP.seq (WP.mono_syms (dblH_ok K h hC I₂ hd) fun s₃ I₃ sy₃ => ?_)
      refine WP.mono_syms (nextRound_ok K (i := k - 1) (by omega_using [hk]) (by omega_using [h2, hs10]) hJ8
        (by omega_using [hJ2]) h.encJ I₃.r11) fun t ⟨gt, zt, kt⟩ syt _ => ⟨?_, ?_⟩
      · rw [HRounds, ite_eq_right hk]
        refine .inr ⟨fun e => by omega_using [e, h1, h2, hk], ?_⟩
        rw [hPartT_top, Int.add_zero]
        exact I₃.reg h hd (kt.keep.mono (by simp)) kt.mem gt syt
      · rw [zt, decide_eq_false hk]

/-- The signed comb: `R = [hHi 0]P` from the `w st J` bits of `B` at `hb`,
reduced, with only the registers of `powClob` and the memory of `writes`
changed. -/
theorem combH_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr} {B : Nat}
    (hs : Scr s base 4096) (hf : Far s base 8192)
    (ht : TableMem s T (tableWords K C tbl)) (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p) :
    WP isa (K.combH hb st (CombForm.ofA C.p C.a) bm) s fun t =>
      Rest powClob s t ∧ Unch base (writes K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (zmul (hHi B K.w st K.J 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combH
  have hk3 := h.layout.n3
  have hk6 := h.layout.n6
  obtain hl := lay_nums hk3 hk6
  have low := h.layout.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨-, -, -, zlo, -⟩ := low
  have hbE := h.bitsEnd
  -- The set-up: `a` and `3b` (`b` for `a = -3`) to the point functions' slots, `r11 = J + 2²² (st - 1)`.
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt h.modulus.m_lt)
  obtain setup : WP isa (.block (ladderSetup K.L ++ K.formSetup (CombForm.ofA C.p C.a) bm ++
      [.mov .r11 (.imm (BitVec.ofNat 32 (4194304 * (st - 1)))), .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J))]))
      s fun u' =>
      Rest [.r4, .r11] s u' ∧ Unch base (writes K) s.mem u'.mem ∧
        wordsVal u'.mem base (Impl.Weierstrass.Point.aAt K.L.M.n) K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p ∧
        wordsVal u'.mem base (Impl.Weierstrass.Point.b3At K.L.M.n) K.L.M.n =
          (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p ∧
        u'.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr K.J (st - 1)) := by
    rw [List.append_assoc]
    refine VG.Proof.X25519.Arm.WP.append (ladderSetup_ok hs hk3 hk6 h.layout.point) fun u ⟨ku, ou, cp⟩ => ?_
    refine VG.Proof.X25519.Arm.WP.append (formSetup_ok K h.layout (hs.of_rest ku (by decide)) _ bmlt)
      fun u₂ ⟨k₂, ob, bv, bm'⟩ => ?_
    obtain ou₂ : Unch base [(Impl.Weierstrass.Point.oAt K.L.M.n, 4096 - Impl.Weierstrass.Point.oAt K.L.M.n)]
        s.mem u₂.mem :=
      (ou.trans ob.unch).cover fun w hw' => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        · exact ⟨_, List.mem_singleton_self _, Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨_, List.mem_singleton_self _, by dsimp only; omega_using [hl], by dsimp only; omega_using [hl]⟩
    obtain ua : wordsVal u₂.mem base (Impl.Weierstrass.Point.aAt K.L.M.n) K.L.M.n =
        C.a * 2 ^ (64 * K.L.M.n) % C.p := by
      rw [ob.wordsVal (.inl (by omega_using [hl])) (by omega_using [hl]), cp.2.2.2.1, coeffA]
    obtain ub : wordsVal u₂.mem base (Impl.Weierstrass.Point.b3At K.L.M.n) K.L.M.n =
        (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p := by
      by_cases hf3 : CombForm.ofA C.p C.a = .m3
      · rw [bv hf3, hbm, hf3]; rfl
      · rw [bm' hf3, cp.2.2.2.2, coeffB, b3_ne hf3]
    exact wp_mov (op2_imm h.encRound) fun u₁ uu₁ => wp_dp (op2_imm h.encJ) fun u' uu => WP.block_nil
      ⟨(ku.mono (by simp)).trans ((k₂.mono (by simp)).trans ((uu₁.rest (by simp)).trans (uu.rest (by simp)))),
        by rw [uu.mem, uu₁.mem]; exact ou₂.mono fun w hw' => by rw [List.mem_singleton] at hw'; subst hw'; simp [writes],
        by rw [uu.mem, uu₁.mem]; exact ua,
        by rw [uu.mem, uu₁.mem]; exact ub,
        by rw [uu.gpr, dpVal, uu₁.gpr, ← BitVec.ofNat_add, TCombCfg.hctr, Nat.add_comm]⟩
  refine WP.seq (WP.mono_syms setup fun u' ⟨ku', ou', ua, ub, gu'⟩ syu' => ?_)
  obtain frame : Frame [⟨base, 4096⟩] s.mem u'.mem := outside_frame
    (ou'.outside (o := 0) (n := 4096) h.layout.bounded) (Nat.le_refl _)
  obtain iu : HCurveInputs K C tbl base T B hb st u' := by
    refine ⟨hs.of_rest ku' (by decide), hf.of_rest ku',
      ht.of_frame (by rw [ku'.rd, ku'.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd),
      by rw [syu']; exact sym, ?_, ?_, ?_, ?_⟩
    · rw [ou'.wordsVal (by
        intro r hr
        simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact h.layout.zeroApart _ (by simp)
        · exact h.layout.zeroApart _ (by simp)
        · exact h.layout.zeroApart _ (by simp)
        · exact (h.layout.negApart K.zero (by simp)).symm
        · exact .inl zlo) (by omega_using [hl, zlo]), zero]
    · intro q hq
      rw [ou'.byte (fun w hw' => by
          rcases h.bitsApart w hw' with e | e
          · exact .inl (by omega_using [e, hq])
          · exact .inr (by omega_using [e])) (by omega_using [hbE, hq]), bits q hq]
    · exact ua
    · exact ub
  obtain I₀ : HRounds K C P tbl base T B hb st s st u' := by
    rw [HRounds, ite_eq_right (by have := h.st1; omega_using [this])]
    exact .inl ⟨rfl, rfl, by rw [hHi_top, Int.mul_zero], ⟨iu, gu', ku'.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]), ou'⟩⟩
  refine WP.mono (countLoop_ok (Inv := HRounds K C P tbl base T B hb st s)
    (fun k t h1 h2 I => roundH_ok K h hC hd h1 h2 I) (fun t I => I) h.st1 I₀) fun t I _ => ?_
  rw [HRounds, ite_eq_left rfl] at I
  exact ⟨I.keep, I.unch, I.lt, I.rep⟩

end VG.Proof.Weierstrass.Arm.TCombH
