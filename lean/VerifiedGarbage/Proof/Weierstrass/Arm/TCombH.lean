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

end VG.Proof.Weierstrass.Arm.TCombH
