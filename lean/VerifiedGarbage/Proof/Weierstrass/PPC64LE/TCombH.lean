module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombH
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TComb
public import VerifiedGarbage.Proof.Weierstrass.Hamburg
public import VerifiedGarbage.Proof.Weierstrass.CombForm
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Mont.PPC64LE.Row
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Weierstrass.Env

/-!
# Hamburg's signed comb's `[k]G`, on PPC64LE

The comb of `Impl/Weierstrass/PPC64LE/TCombH.lean` over the bits of `B` at
`hb`: the digit of comb `c` in round `i` (`hdigit_ok`, the entry from 1, and
`hsignMask_ok`, the sign), its signed entry (`hentry_ok`: the selection and
negation of `Proof/Weierstrass/PPC64LE/TComb.lean`, the point `[hDig]P` of
`Proof/Weierstrass/Hamburg.lean`, with `Z` one), the additions by the
curve's `CombForm` (`addF_ok`), the invariant of the rounds (`HInv`), and
`combH_ok`: `R = [hHi 0]P`, reduced, with only the registers of `powClob`
and the memory of `writes` changed.
-/

-- separate module: the signed comb of every curve on PPC64LE, which each curve's configuration imports

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE.TCombH

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Point
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Point VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb
open VG.Impl.Weierstrass.Point (elemBytes ownAt aAt b3At oAt pAt qAt)
open VG.Impl.Weierstrass.PPC64LE.Mont (own)
open VG.Impl.Weierstrass (CombForm)
open Spec.Weierstrass

/-! ## The digits -/

/-- `r4 = r3 + w s c`, for `c` in `r31`. -/
theorem hwin_ok (K : TCombCfg) {s : State} {base : Addr} {st c : Nat}
    (h3 : At s base .r3 0) (hws : K.w * st < 2 ^ 15) (gc : s.gpr .r31 = BitVec.ofNat 64 c) :
    WP isa (.block (K.hwin st)) s fun t =>
      At t base .r4 (K.w * st * c) ∧ Kp [.r4] s t ∧ t.mem = s.mem := by
  unfold TCombCfg.hwin
  refine wp_step (exec_li hws) ?_
  refine wp_step exec_mul ?_
  refine wp_step exec_add (WP.block_nil ?_)
  refine ⟨?_, ((Kp.write _ _ (by decide)).trans (Kp.write _ _ (by decide))).trans (Kp.write _ _ (by decide)), rfl⟩
  simp only [At, write_gpr, ite_true, reduceCtorEq, ite_false]
  rw [h3, gc, ← BitVec.ofNat_mul, off, off, BitVec.add_zero]

/-- `r9 = Σ_{j<k} 2^j v (d + j s)` from the bytes `v (d + j s)` at `d + j s`
from `r4`. -/
theorem hhorner_ok {v : Nat → Nat} (hv : ∀ i, v i ≤ 1) (st : Nat) {base : Addr} {W : Nat} :
    ∀ k d (s : State), Ws s base 8192 → At s base .r4 W → k < 63 →
    (∀ j < k, W + (d + j * st) + 1 ≤ 8192 ∧
      s.mem (off base (W + (d + j * st))) = BitVec.ofNat 8 (v (d + j * st))) →
    WP isa (.block (TCombCfg.hhorner st d k)) s fun t =>
      t.gpr .r9 = BitVec.ofNat 64 (hornerS v st d k) ∧ Kp [.r5, .r9] s t ∧ t.mem = s.mem
  | 0, d, s, _, _, _, _ => by
    unfold TCombCfg.hhorner
    refine wp_step (exec_li (by decide)) (WP.block_nil ⟨?_, Kp.write _ _ (by decide), rfl⟩)
    simp only [write_gpr, ite_true]; rfl
  | k + 1, d, s, hs, h4, hk, hb => by
    rw [TCombCfg.hhorner]
    refine wp_append (WP.mono (hhorner_ok hv st k (d + st) s hs h4 (by omega_using [hk])
      fun j hj => by
        rw [show d + st + j * st = d + (j + 1) * st by rw [Nat.succ_mul]; omega_using []]
        exact hb (j + 1) (by omega_using [hj])) fun s₁ ⟨v₁, k₁, m₁⟩ => ?_)
    obtain ⟨hw0, h0⟩ := hb 0 (by omega_using [])
    simp only [Nat.zero_mul, Nat.add_zero] at hw0 h0
    refine wp_step exec_add ?_
    refine wp_step (lbz_ok ((k₁.ws hs).write _ _) ((k₁.at h4).write (d := .r9) _) (by decide)
      (d := d) hw0) ?_
    refine wp_step exec_add (WP.block_nil ?_)
    simp only [write_gpr, write_mem, ite_true, reduceCtorEq, ite_false]
    refine ⟨?_, k₁.trans ((((Kp.write _ _ (by decide)).trans (Kp.write _ _ (by decide))).trans
      (Kp.write _ _ (by decide)))), m₁⟩
    rw [v₁, m₁, h0]
    obtain hn := hornerS_lt hv st (d + st) k
    obtain hvd := hv d
    obtain hp : 2 ^ k < 2 ^ 62 := Nat.pow_lt_pow_right (by decide) (by omega_using [hk])
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth, hornerS]
    rw [Nat.mod_eq_of_lt (by omega_using [hn, hp] : hornerS v st (d + st) k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega_using [hvd] : v d < 2 ^ 8), Nat.mod_eq_of_lt (by omega_using [hvd] : v d < 2 ^ 64)]
    omega_using []

private theorem hidx_fact : ∀ w < 9, 2 ≤ w → ∀ l < 2 ^ (w - 1), ∀ b < 2,
    (BitVec.ofNat 64 l ^^^ ((BitVec.ofNat 64 b - BitVec.ofNat 64 1) >>> (65 - w))) + BitVec.ofNat 64 1 =
      BitVec.ofNat 64 ((if b = 1 then l else 2 ^ (w - 1) - 1 - l) + 1) := by
  decide +kernel

/-- Bit `w s c + i + (w - 1) s` of `B` is comb `c`'s top tooth in round `i`. -/
theorem top_index (w st c i : Nat) : i + (w - 1) * st + w * st * c = c * w * st + i + (w - 1) * st := by
  rw [mul3 c w st]; omega_using []

/-- Comb `c`'s teeth, for `c < J`, lie in the `w s J` bits. -/
theorem teeth_lt {w st c i J : Nat} (hw : 1 ≤ w) (hi : i < st) (hc : c < J) :
    i + (w - 1) * st + w * st * c < w * st * J ∧ w * st * c + w * st ≤ w * st * J := by
  have e1 : (w - 1) * st + st = w * st := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hw]
  have e2 : w * st * c + w * st = w * st * (c + 1) := by rw [Nat.mul_succ]
  have e3 : w * st * (c + 1) ≤ w * st * J := Nat.mul_le_mul_left _ hc
  omega_using [e1, e2, e3, hi]

/-- The entry, from 1, of comb `c = r31` in round `i`: `hIdx + 1`. -/
theorem hdigit_ok (K : TCombCfg) {s : State} {base : Addr} {B hb st i c : Nat}
    (hs : Ws s base 8192) (h3 : At s base .r3 0) (hw1 : 2 ≤ K.w) (hw : K.w < 9) (hws : K.w * st < 2 ^ 15)
    (hi : i < st) (hc : c < K.J) (hN : hb + K.w * st * K.J ≤ 8192)
    (gc : s.gpr .r31 = BitVec.ofNat 64 c)
    (hbits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hdigit hb st i)) s fun t =>
      t.gpr .r9 = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧ Kp [.r4, .r5, .r9, .r10] s t ∧ t.mem = s.mem := by
  obtain ⟨htq, hcl⟩ := teeth_lt (w := K.w) (J := K.J) (by omega_using [hw1]) hi hc
  rw [TCombCfg.hdigit, List.append_assoc]
  refine wp_append (WP.mono (hwin_ok K h3 hws gc) fun a ⟨a4, ka, ma⟩ => ?_)
  obtain hv : ∀ q, (fun q => hBitN B (q - hb + K.w * st * c)) q ≤ 1 := fun _ => hBitN_le _ _
  obtain hjb : ∀ j < K.w - 1, i + j * st < K.w * st := fun j hj => by
    have := Nat.mul_le_mul_right st (show j + 1 ≤ K.w - 1 by omega_using [hj])
    have e : (K.w - 1) * st + st = K.w * st := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega_using [hw1] : 1 ≤ K.w)]
    rw [Nat.add_one_mul] at this; omega_using [this, e, hi]
  refine wp_append (WP.mono (hhorner_ok hv st (K.w - 1) (hb + i) a (ka.ws hs) a4 (by omega_using [hw])
    fun j hj => ?_) fun b ⟨b9, kb, mb⟩ => ?_)
  · obtain hj' := hjb j hj
    refine ⟨by omega_using [hj', hcl, hN], ?_⟩
    rw [ma, show K.w * st * c + (hb + i + j * st) = hb + (i + j * st + K.w * st * c) by omega_using [],
      hbits _ (by omega_using [hj', hcl]), show hb + i + j * st - hb + K.w * st * c = i + j * st + K.w * st * c by
        omega_using [], hBitN]
    cases B.testBit (i + j * st + K.w * st * c) <;> rfl
  · obtain hlow : hornerS (fun q => hBitN B (q - hb + K.w * st * c)) st (hb + i) (K.w - 1) =
        hLow B K.w st c i := by
      unfold hLow
      refine hornerS_congr fun j _ => ?_
      show hBitN B _ = hBitN B _
      rw [mul3 c K.w st]
      congr 1
      omega_using []
    rw [hlow] at b9
    obtain hl := hLow_lt B K.w st c i
    have hbs := kb.ws (ka.ws hs)
    have hb4 := kb.at a4
    refine wp_step (lbz_ok hbs hb4 (by decide) (d := hb + i + (K.w - 1) * st) (by omega_using [htq, hN])) ?_
    refine wp_step (exec_subi (by decide) (by decide)) ?_
    refine wp_step (exec_lsr_d (by omega_using [hw1])) ?_
    refine wp_step exec_logic ?_
    refine wp_step (exec_addi (by decide) (by decide)) (WP.block_nil ?_)
    obtain byte : s.mem (off base (K.w * st * c + (hb + i + (K.w - 1) * st))) =
        BitVec.ofNat 8 (if hTop B K.w st c i then 1 else 0) := by
      rw [show K.w * st * c + (hb + i + (K.w - 1) * st) = hb + (i + (K.w - 1) * st + K.w * st * c) by
          omega_using [], hbits _ htq, top_index, hTop]
      cases B.testBit (c * K.w * st + i + (K.w - 1) * st) <;> rfl
    simp only [write_gpr, write_mem, ite_true, reduceCtorEq, ite_false]
    refine ⟨?_, ?_, by rw [mb, ma]⟩
    · rw [b9, mb, ma, byte]
      have hf := hidx_fact K.w hw hw1 (hLow B K.w st c i) hl (if hTop B K.w st c i then 1 else 0)
        (by split <;> decide)
      have hidx : (if (if hTop B K.w st c i = true then 1 else 0) = 1 then hLow B K.w st c i
          else 2 ^ (K.w - 1) - 1 - hLow B K.w st c i) = hIdx B K.w st c i := by
        unfold hIdx; split <;> simp_all
      rw [hidx] at hf
      rw [← hf]
      congr 3
      cases hTop B K.w st c i <;> rfl
    · exact ((ka.mono (by decide)).trans (kb.mono (by decide))).trans
        (((((Kp.write _ _ (by decide)).trans (Kp.write _ _ (by decide))).trans (Kp.write _ _ (by decide))).trans
          (Kp.write _ _ (by decide))).trans (Kp.write _ _ (by decide)))

/-- `r10` all ones if the top tooth of comb `c = r31` in round `i` is clear. -/
theorem hsignMask_ok (K : TCombCfg) {s : State} {base : Addr} {B hb st i c : Nat}
    (hs : Ws s base 8192) (h3 : At s base .r3 0) (hw1 : 1 ≤ K.w) (hws : K.w * st < 2 ^ 15)
    (hi : i < st) (hc : c < K.J) (hN : hb + K.w * st * K.J ≤ 8192)
    (gc : s.gpr .r31 = BitVec.ofNat 64 c)
    (hbits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hsignMask hb st i)) s fun t =>
      t.gpr .r10 = (if hTop B K.w st c i then 0 else BitVec.allOnes 64) ∧ Kp [.r4, .r10] s t ∧
        t.mem = s.mem := by
  obtain ⟨htq, -⟩ := teeth_lt (w := K.w) (J := K.J) hw1 hi hc
  unfold TCombCfg.hsignMask
  refine wp_append (WP.mono (hwin_ok K h3 hws gc) fun a ⟨a4, ka, ma⟩ => ?_)
  refine wp_step (lbz_ok (ka.ws hs) a4 (by decide) (d := hb + i + (K.w - 1) * st) (by omega_using [htq, hN])) ?_
  refine wp_step (exec_subi (by decide) (by decide)) (WP.block_nil ?_)
  simp only [write_gpr, ite_true, reduceCtorEq, ite_false]
  refine ⟨?_, (ka.mono (by decide)).trans ((Kp.write _ _ (by decide)).trans (Kp.write _ _ (by decide))), ma⟩
  rw [ma, show K.w * st * c + (hb + i + (K.w - 1) * st) = hb + (i + (K.w - 1) * st + K.w * st * c) by
      omega_using [], hbits _ htq, top_index, ← hTop]
  cases hTop B K.w st c i <;> rfl

/-! ### The round at run time -/

/-- `r4 = r3 + w s c + (i + 1)`, for `c` in `r31` and `i + 1` in `r30`. -/
theorem hwinR_ok (K : TCombCfg) {s : State} {base : Addr} {st c i : Nat}
    (h3 : At s base .r3 0) (hws : K.w * st < 2 ^ 15) (gc : s.gpr .r31 = BitVec.ofNat 64 c)
    (g30 : s.gpr .r30 = BitVec.ofNat 64 (i + 1)) :
    WP isa (.block (K.hwinR st)) s fun t =>
      At t base .r4 (K.w * st * c + (i + 1)) ∧ Kp [.r4] s t ∧ t.mem = s.mem := by
  unfold TCombCfg.hwinR
  refine wp_append (WP.mono (hwin_ok K h3 hws gc) fun a ⟨a4, ka, ma⟩ => ?_)
  refine wp_step exec_add (WP.block_nil ?_)
  refine ⟨?_, ka.trans (Kp.write _ _ (by decide)), by rw [← ma]; rfl⟩
  simp only [At, write_gpr, ite_true]
  rw [a4, ka.g (by decide), g30, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `hdigit_ok` for round `i` from `r30 = i + 1` (`hdigitR`, `hb ≥ 1`). -/
theorem hdigitR_ok (K : TCombCfg) {s : State} {base : Addr} {B hb st i c : Nat}
    (hs : Ws s base 8192) (h3 : At s base .r3 0) (hw1 : 2 ≤ K.w) (hw : K.w < 9) (hws : K.w * st < 2 ^ 15)
    (hi : i < st) (hc : c < K.J) (hN : hb + K.w * st * K.J ≤ 8192) (hb1 : 1 ≤ hb)
    (gc : s.gpr .r31 = BitVec.ofNat 64 c) (g30 : s.gpr .r30 = BitVec.ofNat 64 (i + 1))
    (hbits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hdigitR hb st)) s fun t =>
      t.gpr .r9 = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧ Kp [.r4, .r5, .r9, .r10] s t ∧ t.mem = s.mem := by
  obtain ⟨htq, hcl⟩ := teeth_lt (w := K.w) (J := K.J) (by omega_using [hw1]) hi hc
  rw [TCombCfg.hdigitR, List.append_assoc]
  refine wp_append (WP.mono (hwinR_ok K h3 hws gc g30) fun a ⟨a4, ka, ma⟩ => ?_)
  obtain hv : ∀ q, (fun q => hBitN B (q - (hb - 1) + i + K.w * st * c)) q ≤ 1 := fun _ => hBitN_le _ _
  obtain hjb : ∀ j < K.w - 1, i + j * st < K.w * st := fun j hj => by
    have := Nat.mul_le_mul_right st (show j + 1 ≤ K.w - 1 by omega_using [hj])
    have e : (K.w - 1) * st + st = K.w * st := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega_using [hw1] : 1 ≤ K.w)]
    rw [Nat.add_one_mul] at this; omega_using [this, e, hi]
  refine wp_append (WP.mono (hhorner_ok hv st (K.w - 1) (hb - 1) a (ka.ws hs) a4 (by omega_using [hw])
    fun j hj => ?_) fun b ⟨b9, kb, mb⟩ => ?_)
  · obtain hj' := hjb j hj
    refine ⟨by omega_using [hj', hcl, hN, hb1], ?_⟩
    rw [ma, show K.w * st * c + (i + 1) + (hb - 1 + j * st) = hb + (i + j * st + K.w * st * c) by
        omega_using [hb1], hbits _ (by omega_using [hj', hcl]),
      show hb - 1 + j * st - (hb - 1) + i + K.w * st * c = i + j * st + K.w * st * c by omega_using [], hBitN]
    cases B.testBit (i + j * st + K.w * st * c) <;> rfl
  · obtain hlow : hornerS (fun q => hBitN B (q - (hb - 1) + i + K.w * st * c)) st (hb - 1) (K.w - 1) =
        hLow B K.w st c i := by
      unfold hLow
      refine hornerS_congr fun j _ => ?_
      show hBitN B _ = hBitN B _
      rw [mul3 c K.w st]
      congr 1
      omega_using []
    rw [hlow] at b9
    obtain hl := hLow_lt B K.w st c i
    have hbs := kb.ws (ka.ws hs)
    have hb4 := kb.at a4
    refine wp_step (lbz_ok hbs hb4 (by decide) (d := hb - 1 + (K.w - 1) * st) (by omega_using [htq, hN, hb1])) ?_
    refine wp_step (exec_subi (by decide) (by decide)) ?_
    refine wp_step (exec_lsr_d (by omega_using [hw1])) ?_
    refine wp_step exec_logic ?_
    refine wp_step (exec_addi (by decide) (by decide)) (WP.block_nil ?_)
    obtain byte : s.mem (off base (K.w * st * c + (i + 1) + (hb - 1 + (K.w - 1) * st))) =
        BitVec.ofNat 8 (if hTop B K.w st c i then 1 else 0) := by
      rw [show K.w * st * c + (i + 1) + (hb - 1 + (K.w - 1) * st) = hb + (i + (K.w - 1) * st + K.w * st * c) by
          omega_using [hb1], hbits _ htq, top_index, hTop]
      cases B.testBit (c * K.w * st + i + (K.w - 1) * st) <;> rfl
    simp only [write_gpr, write_mem, ite_true, reduceCtorEq, ite_false]
    refine ⟨?_, ?_, by rw [mb, ma]⟩
    · rw [b9, mb, ma, byte]
      have hf := hidx_fact K.w hw hw1 (hLow B K.w st c i) hl (if hTop B K.w st c i then 1 else 0)
        (by split <;> decide)
      have hidx : (if (if hTop B K.w st c i = true then 1 else 0) = 1 then hLow B K.w st c i
          else 2 ^ (K.w - 1) - 1 - hLow B K.w st c i) = hIdx B K.w st c i := by
        unfold hIdx; split <;> simp_all
      rw [hidx] at hf
      rw [← hf]
      congr 3
      cases hTop B K.w st c i <;> rfl
    · exact ((ka.mono (by decide)).trans (kb.mono (by decide))).trans
        (((((Kp.write _ _ (by decide)).trans (Kp.write _ _ (by decide))).trans (Kp.write _ _ (by decide))).trans
          (Kp.write _ _ (by decide))).trans (Kp.write _ _ (by decide)))

/-- `hsignMask_ok` for round `i` from `r30 = i + 1` (`hsignMaskR`, `hb ≥ 1`). -/
theorem hsignMaskR_ok (K : TCombCfg) {s : State} {base : Addr} {B hb st i c : Nat}
    (hs : Ws s base 8192) (h3 : At s base .r3 0) (hw1 : 1 ≤ K.w) (hws : K.w * st < 2 ^ 15)
    (hi : i < st) (hc : c < K.J) (hN : hb + K.w * st * K.J ≤ 8192) (hb1 : 1 ≤ hb)
    (gc : s.gpr .r31 = BitVec.ofNat 64 c) (g30 : s.gpr .r30 = BitVec.ofNat 64 (i + 1))
    (hbits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hsignMaskR hb st)) s fun t =>
      t.gpr .r10 = (if hTop B K.w st c i then 0 else BitVec.allOnes 64) ∧ Kp [.r4, .r10] s t ∧
        t.mem = s.mem := by
  obtain ⟨htq, -⟩ := teeth_lt (w := K.w) (J := K.J) hw1 hi hc
  unfold TCombCfg.hsignMaskR
  refine wp_append (WP.mono (hwinR_ok K h3 hws gc g30) fun a ⟨a4, ka, ma⟩ => ?_)
  refine wp_step (lbz_ok (ka.ws hs) a4 (by decide) (d := hb - 1 + (K.w - 1) * st) (by omega_using [htq, hN, hb1])) ?_
  refine wp_step (exec_subi (by decide) (by decide)) (WP.block_nil ?_)
  simp only [write_gpr, ite_true, reduceCtorEq, ite_false]
  refine ⟨?_, (ka.mono (by decide)).trans ((Kp.write _ _ (by decide)).trans (Kp.write _ _ (by decide))), ma⟩
  rw [ma, show K.w * st * c + (i + 1) + (hb - 1 + (K.w - 1) * st) = hb + (i + (K.w - 1) * st + K.w * st * c) by
      omega_using [hb1], hbits _ htq, top_index, ← hTop]
  cases hTop B K.w st c i <;> rfl

/-! ## The configuration, and what the additions keep -/

private theorem layH_lin {k : Nat} (hk3 : 3 ≤ k) (hk6 : k ≤ 6) :
    ownAt k + 64 + 6 * elemBytes k = own k ∧ own k + 64 * k = 4096 ∧ elemBytes k = 8 * k ∧
    b3At k + elemBytes k = ownAt k ∧ aAt k + elemBytes k = b3At k ∧
    qAt k + 3 * elemBytes k = aAt k ∧ pAt k + 3 * elemBytes k = qAt k ∧
    oAt k + 3 * elemBytes k = pAt k ∧ 1000 ≤ oAt k :=
  let ⟨a, b, c, d, e, f, g, h, i, _⟩ := lay_nums hk3 hk6
  ⟨a, b, c, d, e, f, g, h, i⟩

/-- The side conditions of a signed comb of `J` combs of `w` teeth `st`
apart, over the `w st J` bits of `B` at `hb`, from the point `P`. -/
structure HConfig (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (st hb : Nat) :
    Prop where
  layout : Layout K
  fieldK : K.F.k = K.L.M.n
  fieldM : K.F.m = C.p
  modulus : ModOk K.L.M.n C.p
  odd : C.p % 2 = 1
  unit : UnitMod C.p (2 ^ (64 * K.L.M.n))
  hamb : HambOk C P K.J K.w st tbl
  one_lt : K.one < C.p
  one : toM C.p (2 ^ (64 * K.L.M.n)) K.one = 1
  w2 : 2 ≤ K.w
  w9 : K.w < 9
  st1 : 1 ≤ st
  J2 : 2 ≤ K.J
  J15 : K.J < 2 ^ 15
  ws15 : K.w * st < 2 ^ 15
  bitsEnd : hb + K.w * st * K.J ≤ 4096
  bitsApart : ∀ r ∈ writes K, hb + K.w * st * K.J ≤ r.1 ∨ r.1 + r.2 ≤ hb
  row : 16 * K.L.M.n * K.H < 2 ^ 15

theorem HConfig.loopApart {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) : ∀ r ∈ loopWrites K, hb + K.w * st * K.J ≤ r.1 ∨ r.1 + r.2 ≤ hb := by
  intro r hr
  obtain ⟨t, ht, h1, h2⟩ := h.layout.loop_cover r hr
  rcases h.bitsApart t ht with e | e
  · exact .inl (by omega_using [e, h1])
  · exact .inr (by omega_using [e, h2])

/-- What every addition keeps: the working space, the table, zero, the bits of
`B`, and the point functions' `a` and `3b`. -/
structure HInputs (K : TCombCfg) (base T : Addr) (ws : List (BitVec 64)) (B hb N a b : Nat) (s : State) :
    Prop where
  wsr : WsReg s base
  table : TableMem s T ws
  symbol : s.syms K.tsym = T
  zero : wordsVal s.mem base K.zero K.L.M.n = 0
  bits : ∀ q < N, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0
  coeffA : wordsVal s.mem base (aAt K.L.M.n) K.L.M.n = a
  coeffB : wordsVal s.mem base (b3At K.L.M.n) K.L.M.n = b

theorem HInputs.keep {K : TCombCfg} {base T : Addr} {ws : List (BitVec 64)} {B hb N a b : Nat}
    {s t : State} {rs : List Reg} (i : HInputs K base T ws B hb N a b s) (h : Layout K)
    (hbA : ∀ r ∈ loopWrites K, hb + N ≤ r.1 ∨ r.1 + r.2 ≤ hb) (hbE : hb + N ≤ 8192)
    (hd : Region.Disjoint ⟨T, 8 * ws.length⟩ ⟨base, 8192⟩)
    (keep : Rk rs s t) (r3 : Reg.r3 ∉ rs) (mem : Unch base (loopWrites K) s.mem t.mem)
    (syms : t.syms = s.syms) : HInputs K base T ws B hb N a b t := by
  have := layH_lin h.point.k3 h.point.k6
  have bounded := h.loop_bounded
  have nowrap := i.wsr.nowrap
  obtain params : ∀ x ∈ [aAt K.L.M.n, b3At K.L.M.n],
      wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    apply mem.wordsVal (h.params_apart x hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega_arith
  obtain bounded' : ∀ w ∈ loopWrites K, w.1 + w.2 ≤ 8192 := fun w hw => by
    have := h.loop_bounded w hw; omega_using [this]
  refine ⟨i.wsr.of_rk keep r3, i.table.unch (by rw [keep.rd, keep.wr]) mem bounded' hd,
    by rw [syms]; exact i.symbol, ?_, ?_, ?_, ?_⟩
  · rw [mem.wordsVal h.zero_apart (by have := h.low K.zero (by simp); omega_arith), i.zero]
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

theorem HConfig.keep {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) {base T : Addr} {B : Nat} {s t : State} {rs : List Reg}
    (i : HCurveInputs K C tbl base T B hb st s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (keep : Rk rs s t) (r3 : Reg.r3 ∉ rs) (mem : Unch base (loopWrites K) s.mem t.mem)
    (syms : t.syms = s.syms) : HCurveInputs K C tbl base T B hb st t :=
  i.keep h.layout h.loopApart (by have := h.bitsEnd; omega_using [this]) hd keep r3 mem syms

/-! ## The signed entry -/

/-- `-y` of an entry, in Montgomery's form. -/
theorem toM_negY {p R y : Nat} [NeZero p] (hlt : y < p) : toM p R ((p - y) % p) = -toM p R y := by
  have sub := toM_sub (m := p) (R := R) (A := 0) (B := y) (by omega_using [hlt])
  simp only [Nat.zero_add, toM_zero] at sub
  grind

/-- `hentry`'s run, of any code `dg` for the digit and `sm` for the sign's
mask that give what `hdigit` and `hsignMask` give (`hentry_ok`, `hentry30_ok`). -/
theorem hentryG_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr} {B i c : Nat}
    (inp : HCurveInputs K C tbl base T B hb st s) (hc : c < K.J)
    (gc : s.gpr .r31 = BitVec.ofNat 64 c)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) {dg sm : List Instr}
    (hdg : WP isa (.block dg) s fun t =>
      t.gpr .r9 = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧ Kp [.r4, .r5, .r9, .r10] s t ∧ t.mem = s.mem)
    (hsm : ∀ a, Rk fnClob s a → WsReg a base →
      (∀ q < K.w * st * K.J, a.mem (off base (hb + q)) = if B.testBit q then 1 else 0) →
      WP isa (.block sm) a fun b =>
        b.gpr .r10 = (if hTop B K.w st c i then 0 else BitVec.allOnes 64) ∧ Kp [.r4, .r10] a b ∧ b.mem = a.mem) :
    WP isa (.seq (.block dg) <| .seq K.select <| .seq (subCall K.F K.neg K.zero K.Q.y) <|
      .seq (.block sm) (.block (sel K.L.M.n K.Q.y K.Q.y K.neg))) s fun t =>
      Rk fnClob s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul (hDig B K.w st c i) P) ∧ tmv C K.L.M.n base t K.Q.z = 1 ∧
      (∀ x ∈ [K.P.x, K.P.y, K.P.z, K.O.x, K.O.y, K.O.z],
        wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) := by
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain hfit : C.p ≤ 2 ^ (64 * K.L.M.n) := Nat.le_of_lt h.modulus.m_lt
  obtain hl := layH_lin h.layout.point.k3 h.layout.point.k6
  obtain ⟨hqx, hqy, hqz, hqa, hown, hown', -, -, hq4⟩ := q_lay h.layout
  have lo := h.layout.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨rx, ry, rz, zlo, nlo⟩ := lo
  have nowrap := inp.wsr.nowrap
  have hbE := h.bitsEnd
  obtain hH15 : K.H + 1 ≤ 2 ^ 15 := by
    have := h.row
    have := Nat.le_mul_of_pos_left K.H (show 0 < 16 * K.L.M.n by have := h.layout.point.k3; omega_using [this])
    omega_arith
  refine WP.seq (WP.mono_syms hdg fun u ⟨gu, ku, mu⟩ syu => ?_)
  obtain iu : HCurveInputs K C tbl base T B hb st u :=
    h.keep inp hd (ku.rk (rs' := fnClob)) (by decide) (by rw [mu]; exact Unch.refl _ _ _) syu
  obtain hidx := hIdx_lt B K.w st c i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  refine WP.seq (WP.mono_syms (selectTable_ok K (a := hIdx B K.w st c i + 1) iu.wsr hq4 h.layout.al.1
    (by omega_using [hl, hqx]) (by omega_using [hl, zlo]) (.inl (by omega_using [hqx, zlo]))
    (Nat.lt_of_lt_of_le h.one_lt hfit) iu.zero
    (by have := h.layout.point.k3; omega_using [this]) (by have := h.layout.point.k6; omega_using [hl]) hH15 h.row
    (by omega_using [hidx, hHd]) gu (by rw [ku.g]; exact gc) iu.table iu.symbol h.hamb.len h.hamb.lenH hc
    (by have := h.J15; omega_using [this]) hp hfit hd)
    fun v ⟨xv, yv, zv, kv, ov⟩ syv => ?_)
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at xv yv zv
  obtain ouv : Unch base (loopWrites K) u.mem v.mem :=
    ov.unch.cover fun w hw' => by
      rw [List.mem_singleton] at hw'; subst hw'
      exact ⟨(oAt K.L.M.n, 72 * K.L.M.n), by simp [loopWrites], by dsimp only; omega_using [hqx],
        by dsimp only; omega_using [hqx]⟩
  obtain iv : HCurveInputs K C tbl base T B hb st v := h.keep iu hd kv (by decide) ouv syv
  obtain ylt : wordsVal v.mem base K.Q.y K.L.M.n < C.p := by rw [yv]; exact Nat.mod_lt _ hp
  obtain oldR : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z],
      wordsVal v.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    obtain lowx : x + 8 * K.L.M.n ≤ oAt K.L.M.n := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    rw [ov.wordsVal (.inl (by omega_using [hqx, lowx])) (by omega_using [hl, lowx]), mu]
  obtain hbL := h.loopApart
  obtain mask : ∀ a, Rk fnClob v a → Unch base [(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] v.mem a.mem →
      WP isa (.block sm) a fun b =>
        b.gpr .r10 = (if hTop B K.w st c i = true then 0 else BitVec.allOnes 64) ∧ Kp [.r4, .r6, .r10] a b ∧
          b.mem = a.mem := by
    intro a ka ma
    obtain wa := iv.wsr.of_rk ka
    refine WP.mono (hsm a (((ku.rk (rs' := fnClob)).trans (kv.mono (by decide))).trans ka) wa fun q hq => ?_)
      fun t ⟨v', k', m'⟩ => ⟨v', k'.mono (by decide), m'⟩
    obtain an := hbL (K.neg, 8 * K.L.M.n) (by simp [loopWrites])
    obtain ao := hbL (ownAt K.L.M.n, 4096 - ownAt K.L.M.n) (by simp [loopWrites])
    dsimp only at an ao
    rw [ma.byte (fun w hw' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        · rcases an with e | e
          · exact .inl (by omega_using [e, hq])
          · exact .inr (by omega_using [e])
        · rcases ao with e | e
          · exact .inl (by dsimp only; omega_using [e, hq, hl])
          · exact .inr (by dsimp only; omega_using [e, hl])) (by omega_using [hbE, hq]), iv.bits q hq]
  refine WP.mono (negate_ok K (hTop B K.w st c i = true) h.layout iv.wsr h.fieldM h.fieldK h.modulus iv.zero ylt
    mask) fun t ⟨kt, ot, rt, xt, yt, zt, pt⟩ => ?_
  refine ⟨((ku.rk (rs' := fnClob)).trans ((kv.mono (by decide)).trans kt)), ?_,
    fun x hx => (rt x hx).trans (oldR x hx), ?_, ?_, ?_, ?_⟩
  · have ou : Unch base (loopWrites K) s.mem u.mem := by rw [mu]; exact Unch.refl _ _ _
    exact (ou.trans (ouv.trans ot)).cover fun w hw' => ⟨w, by
      simpa only [List.mem_append, or_self] using hw', Nat.le_refl _, Nat.le_refl _⟩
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
      obtain ⟨-, -, he, -, -, -, hp, ho, -, -⟩ := lay_nums h.layout.point.k3 h.layout.point.k6
      simp only [TCombCfg.P, TCombCfg.O, ptAt, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega_using [he, hp, ho, hqx]
    rw [pt x hx, ov.wordsVal (.inl px) (by omega_using [hl, px, hqx, hqa, hown]), mu]

/-- The entry of comb `c = r31` in round `i`, signed, in the point functions'
`Q`: `[hDig B w st c i]P`. -/
theorem hentry_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr} {B i c : Nat}
    (inp : HCurveInputs K C tbl base T B hb st s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r31 = BitVec.ofNat 64 c)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) :
    WP isa (K.hentry hb st i) s fun t =>
      Rk fnClob s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul (hDig B K.w st c i) P) ∧ tmv C K.L.M.n base t K.Q.z = 1 ∧
      (∀ x ∈ [K.P.x, K.P.y, K.P.z, K.O.x, K.O.y, K.O.z],
        wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) := by
  have hbE := h.bitsEnd
  exact hentryG_ok K h hC inp hc gc hd
    (hdigit_ok K inp.wsr.ws inp.wsr.at3 h.w2 h.w9 h.ws15 hi hc (by omega_using [hbE]) gc inp.bits)
    fun a ka wa hbits => hsignMask_ok K wa.ws wa.at3 (by have := h.w2; omega_using [this]) h.ws15 hi hc
      (by omega_using [hbE]) (by rw [ka.g]; exact gc) hbits

/-- `hentry_ok` for round `i` from `r30 = i + 1` (`hentry30`, `hb ≥ 1`). -/
theorem hentry30_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr} {B i c : Nat}
    (inp : HCurveInputs K C tbl base T B hb st s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r31 = BitVec.ofNat 64 c) (g30 : s.gpr .r30 = BitVec.ofNat 64 (i + 1)) (hb1 : 1 ≤ hb)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) :
    WP isa (K.hentry30 hb st) s fun t =>
      Rk fnClob s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul (hDig B K.w st c i) P) ∧ tmv C K.L.M.n base t K.Q.z = 1 ∧
      (∀ x ∈ [K.P.x, K.P.y, K.P.z, K.O.x, K.O.y, K.O.z],
        wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) := by
  have hbE := h.bitsEnd
  exact hentryG_ok K h hC inp hc gc hd
    (hdigitR_ok K inp.wsr.ws inp.wsr.at3 h.w2 h.w9 h.ws15 hi hc (by omega_using [hbE]) hb1 gc g30 inp.bits)
    fun a ka wa hbits => hsignMaskR_ok K wa.ws wa.at3 (by have := h.w2; omega_using [this]) h.ws15 hi hc
      (by omega_using [hbE]) hb1 (by rw [ka.g]; exact gc) (by rw [ka.g]; exact g30) hbits

/-! ## The additions -/

/-- The form's set-up: for `a = -3`, `b` (`bm`) over the `3b` slot. -/
theorem formSetup_ok (K : TCombCfg) (h : Layout K) {s : State} {base : Addr} (hw : WsReg s base)
    (f : CombForm) {bm : Nat} (hbm : bm < 2 ^ (64 * K.L.M.n)) :
    WP isa (.block (K.formSetup f bm)) s fun t =>
      Kp [.r11] s t ∧ Outside base (b3At K.L.M.n) (8 * K.L.M.n) s.mem t.mem ∧
      (f = .m3 → wordsVal t.mem base (b3At K.L.M.n) K.L.M.n = bm) ∧ (f ≠ .m3 → t.mem = s.mem) := by
  cases f with
  | m3 =>
    obtain hl := layH_lin h.point.k3 h.point.k6
    exact WP.mono (setConstW_ok hw (o := b3At K.L.M.n) (by omega_using [hl]) hbm)
      fun _ ⟨O, V, Kk⟩ => ⟨Kk, O, fun _ => V, fun hn => absurd rfl hn⟩
  | gen => exact WP.block_nil ⟨Kp.refl _ _, Outside.refl _ _ _ _, fun e => CombForm.noConfusion e, fun _ => rfl⟩
  | m0 => exact WP.block_nil ⟨Kp.refl _ _, Outside.refl _ _ _ _, fun e => CombForm.noConfusion e, fun _ => rfl⟩

end VG.Proof.Weierstrass.PPC64LE.TCombH
