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

theorem formOps_opsOk (f : CombForm) (aff : Bool) : OpsOk (f.ops aff sId pId qId oId) := by
  cases f <;> cases aff
  · exact rcbIds_opsOk
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · exact rcbIds_opsOk
  · exact rcb0m_opsOk

/-- A call of the form `f`'s point function, from the working space at `r3`:
only `fnClob`, `O` and the own working space change, and `O` holds what the
form's operations compute from the slots. -/
theorem formCall_ok {S : Impl.Weierstrass.Mont.Modulus} [NeZero S.m] (hM : ModOk S.k S.m) (hodd : S.m % 2 = 1)
    (hk3 : 3 ≤ S.k) (hk6 : S.k ≤ 6) (f : CombForm) (aff : Bool) {s : State} {base : Addr} (hw : WsReg s base)
    (hlt : ∀ x ∈ rIds, wordsVal s.mem base (enc S.k false x) S.k < S.m) :
    WP isa (formCall S f aff) s fun s' => Rk fnClob s s' ∧
      Outs base [(oAt S.k, 3 * elemBytes S.k), (ownAt S.k, 4096 - ownAt S.k)] s.mem s'.mem ∧
      (∀ j < 3, wordsVal s'.mem base (enc S.k false j) S.k < S.m) ∧
      (Eb S.k S.m false s'.mem base 0, Eb S.k S.m false s'.mem base 1, Eb S.k S.m false s'.mem base 2) =
        (runOps (f.ops aff sId pId qId oId) (Eb S.k S.m false s.mem base) 0,
          runOps (f.ops aff sId pId qId oId) (Eb S.k S.m false s.mem base) 1,
          runOps (f.ops aff sId pId qId oId) (Eb S.k S.m false s.mem base) 2) := by
  have hcov : Covers [⟨base, 8192⟩] s.wr := Covers.of_mem fun r hr => by
    rw [List.mem_singleton] at hr; subst hr; exact hw.wr
  have g3 : ∀ t : State, (t.callEntry.withRegions [] [⟨base, 8192⟩]).gpr .r3 = t.gpr .r3 := fun t => by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide)]
  rw [formCall]
  refine WP.call (k := ⟨fun t => PrePt S.k S.m false t ∧ t.gpr .r3 = base ∧ t.mem = s.mem,
      fun t t' => (∀ r, r ∉ fnClob → t'.gpr r = t.gpr r) ∧
        Outs (t.gpr .r3) [(oAt S.k, 3 * elemBytes S.k), (ownAt S.k, 4096 - ownAt S.k)] t.mem t'.mem ∧
        (∀ j < 3, wordsVal t'.mem (t.gpr .r3) (enc S.k false j) S.k < S.m) ∧
        (toM S.m (2 ^ (64 * S.k)) (wordsVal t'.mem (t.gpr .r3) (enc S.k false 0) S.k),
          toM S.m (2 ^ (64 * S.k)) (wordsVal t'.mem (t.gpr .r3) (enc S.k false 1) S.k),
          toM S.m (2 ^ (64 * S.k)) (wordsVal t'.mem (t.gpr .r3) (enc S.k false 2) S.k)) =
        (runOps (f.ops aff sId pId qId oId) (Eb S.k S.m false t.mem (t.gpr .r3)) 0,
          runOps (f.ops aff sId pId qId oId) (Eb S.k S.m false t.mem (t.gpr .r3)) 1,
          runOps (f.ops aff sId pId qId oId) (Eb S.k S.m false t.mem (t.gpr .r3)) 2),
      fun _ _ => True, none⟩)
    (fun t ⟨hp, _, _⟩ => by
      obtain ⟨tr, t', he, A, G, O, L, E⟩ := fnOps_ok hM hodd (formOps_opsOk f aff) hp
      exact ⟨tr, t', he, A, G, O, L, E⟩)
    (rd := []) (wr := [⟨base, 8192⟩])
    ⟨⟨by rw [State.withRegions_wr, g3, hw.r3], by rw [g3, hw.r3]; exact hw.nowrap, hk3, hk6,
        fun x hx => by
          rw [g3, hw.r3, State.withRegions_mem, State.callEntry_mem]
          exact hlt x hx⟩,
      by rw [g3, hw.r3],
      by rw [State.withRegions_mem, State.callEntry_mem]⟩
    (Covers.right hcov) hcov ?_ (by cases f <;> cases aff <;> rfl)
  intro s' r' w' p' _ _ _ ⟨G, O, L, E⟩
  simp only [State.withRegions_mem, State.callEntry_mem, g3, hw.r3, State.withRegions_gpr] at G O L E
  refine ⟨⟨fun r hr => ?_, r', w', p'⟩, O, L, E⟩
  have hl : r ∉ linkRegs := not_mem_sub hr
  rw [G r hr, State.callEntry_gpr _ hl]

/-- `formCall_ok`, for the functions of `S` of `n`-word coordinates modulo `m`. -/
theorem formCallAt_ok {S : Impl.Weierstrass.Mont.Modulus} {n m : Nat} [NeZero m] (hk : S.k = n) (hm : S.m = m)
    (hM : ModOk n m) (hodd : m % 2 = 1) (hk3 : 3 ≤ n) (hk6 : n ≤ 6) (f : CombForm) (aff : Bool) {s : State}
    {base : Addr} (hw : WsReg s base) (hlt : ∀ x ∈ rIds, wordsVal s.mem base (enc n false x) n < m) :
    WP isa (formCall S f aff) s fun s' => Rk fnClob s s' ∧
      Outs base [(oAt n, 3 * elemBytes n), (ownAt n, 4096 - ownAt n)] s.mem s'.mem ∧
      (∀ j < 3, wordsVal s'.mem base (enc n false j) n < m) ∧
      (Eb n m false s'.mem base 0, Eb n m false s'.mem base 1, Eb n m false s'.mem base 2) =
        (runOps (f.ops aff sId pId qId oId) (Eb n m false s.mem base) 0,
          runOps (f.ops aff sId pId qId oId) (Eb n m false s.mem base) 1,
          runOps (f.ops aff sId pId qId oId) (Eb n m false s.mem base) 2) := by
  obtain ⟨c, w, m', k', d⟩ := S
  dsimp only at hk hm
  subst hk hm
  exact formCall_ok hM hodd hk3 hk6 f aff hw hlt

/-- `R = R + Q` by a call of the form `f`'s point function (`Q` affine if
`aff`), from `R` and `Q` standing for `P` and `Q`, `a` and the form's `b`. -/
theorem addF_ok (K : TCombCfg) {C : Curve} (hC : Law C) {f : CombForm} (hf : FormOk C f) (aff : Bool)
    {s : State} {base : Addr} (h : Layout K) (hw : WsReg s base) (hm : K.F.m = C.p) (hn : K.F.k = K.L.M.n)
    (hM : ModOk K.L.M.n C.p) (hodd : C.p % 2 = 1)
    (hlt : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.Q.x, K.Q.y, K.Q.z, aAt K.L.M.n, b3At K.L.M.n],
      wordsVal s.mem base x K.L.M.n < C.p)
    {P Q : Point C} (hP : onCurve C P = true) (hQ : onCurve C Q = true)
    (ha : tmv C K.L.M.n base s (aAt K.L.M.n) = Fin.ofNat C.p C.a)
    (hb : tmv C K.L.M.n base s (b3At K.L.M.n) = Fin.ofNat C.p (f.b3 C.b))
    (hz : aff = true → tmv C K.L.M.n base s K.Q.z = 1)
    (hRp : Rep C (tmv C K.L.M.n base s K.L.R.x) (tmv C K.L.M.n base s K.L.R.y) (tmv C K.L.M.n base s K.L.R.z) P)
    (hQp : Rep C (tmv C K.L.M.n base s K.Q.x) (tmv C K.L.M.n base s K.Q.y) (tmv C K.L.M.n base s K.Q.z) Q) :
    WP isa (K.addF f aff) s fun t =>
      Rk fnClob s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (Spec.Weierstrass.add P Q) := by
  unfold TCombCfg.addF
  have hk3 := h.point.k3
  have hk6 := h.point.k6
  obtain ⟨h1, h2, he, hb3', ha', hq', hp', ho', -, -⟩ := lay_nums hk3 hk6
  obtain ⟨hqx, hqy, hqz, hqa, hown, hown', hb3, hoA, hq4⟩ := q_lay h
  have low := h.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low hlt
  obtain ⟨rx, ry, rz, -, -⟩ := low
  obtain ⟨lx, ly, lz, lqx, lqy, lqz, la, lb⟩ := hlt
  obtain ⟨-, -, -, -, -, rxl, ryl, rzl⟩ := h.point.al
  have nowrap := hw.nowrap
  obtain cp := copyPt_conds (a := K.L.R) hk3 hk6 (.inl rfl) (by omega_using [rx, ho']) (by omega_using [ry, ho']) (by omega_using [rz, ho']) ⟨rxl, ryl, rzl⟩
  refine WP.seq (WP.mono (copyPt_ok hw.ws hw.at3 (n := K.L.M.n) (o := K.P) (a := K.L.R)
    cp.1 cp.2.1 cp.2.2.1 cp.2.2.2) fun u ⟨px, py, pz, ku, outs⟩ => ?_)
  simp only [P_eq] at px py pz outs
  obtain wu := hw.of_kp ku
  obtain other : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z, aAt K.L.M.n, b3At K.L.M.n],
      wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    have U : Unch base [(pAt K.L.M.n, 8 * K.L.M.n), (pAt K.L.M.n + elemBytes K.L.M.n, 8 * K.L.M.n),
      (pAt K.L.M.n + 2 * elemBytes K.L.M.n, 8 * K.L.M.n)] s.mem u.mem := outs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    -- The slots from `P`'s, once: the twenty facts below then need nothing else of the layout.
    obtain e : K.Q.x = pAt K.L.M.n + 24 * K.L.M.n ∧ K.Q.y = pAt K.L.M.n + 32 * K.L.M.n ∧
        K.Q.z = pAt K.L.M.n + 40 * K.L.M.n ∧ aAt K.L.M.n = pAt K.L.M.n + 48 * K.L.M.n ∧
        b3At K.L.M.n = pAt K.L.M.n + 56 * K.L.M.n ∧ elemBytes K.L.M.n = 8 * K.L.M.n ∧
        pAt K.L.M.n + 64 * K.L.M.n ≤ 4096 := by
      omega_using [hk3, hk6, h1, h2, he, hb3', ha', hq', hp', ho', hqx, hqy, hqz, hqa, hown, hown', hb3, hoA]
    apply U.wordsVal _ (by rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega_using [e])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> (refine ⟨.inr ?_, .inr ?_, .inr ?_⟩ <;> omega_using [e])
  obtain hltu : ∀ x ∈ rIds, wordsVal u.mem base (enc K.L.M.n false x) K.L.M.n < C.p := by
    apply rIds_lt_of false
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    refine ⟨by rw [px]; exact lx, by rw [py]; exact ly, by rw [pz]; exact lz, ?_, ?_, ?_, ?_, ?_⟩
    · have e := other K.Q.x (by simp); rw [Q_eq h] at e; rw [e, ← congrArg Pt.x (Q_eq h)]; exact lqx
    · have e := other K.Q.y (by simp); rw [Q_eq h] at e; rw [e, ← congrArg Pt.y (Q_eq h)]; exact lqy
    · have e := other K.Q.z (by simp); rw [Q_eq h] at e; rw [e, ← congrArg Pt.z (Q_eq h)]; exact lqz
    · rw [other _ (by simp)]; exact la
    · rw [other _ (by simp)]; exact lb
  refine WP.seq (WP.mono (formCallAt_ok (S := K.F) hn hm hM hodd hk3 hk6 f aff wu hltu)
    fun v ⟨kv, ov, lv, eqv⟩ => ?_)
  obtain wv := wu.of_rk kv
  obtain backIn : ∀ d ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.O.x, K.O.y, K.O.z], d + 8 * K.L.M.n ≤ 8192 := by
    simp only [O_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega_using [he, hqx, hqa, hown, hown', rx, ry, rz]
  obtain back4 : ∀ d ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.O.x, K.O.y, K.O.z], d % 4 = 0 := by
    simp only [O_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, elemBytes]
    omega_using [hqx, hqa, hown, hown', rxl, ryl, rzl]
  obtain backApart : ∀ d ∈ [K.L.R.x, K.L.R.y, K.L.R.z], ∀ e ∈ [K.O.x, K.O.y, K.O.z],
      d + 8 * K.L.M.n ≤ e ∨ e + 8 * K.L.M.n ≤ d := by
    simp only [O_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega_using [he, rx, ry, rz]
  refine WP.mono (copyPt_ok wv.ws wv.at3 (n := K.L.M.n) (o := K.L.R) (a := K.O) back4 backIn h.point.rne
    backApart) fun t ⟨tx, ty, tz, kt, ot⟩ => ?_
  refine ⟨((ku.rk (by decide)).trans (kv.trans (kt.rk (by decide)))), ?_, ?_, ?_⟩
  · have U₁ : Unch base [(pAt K.L.M.n, 8 * K.L.M.n), (pAt K.L.M.n + elemBytes K.L.M.n, 8 * K.L.M.n),
      (pAt K.L.M.n + 2 * elemBytes K.L.M.n, 8 * K.L.M.n)] s.mem u.mem := outs
    have U₂ : Unch base [(oAt K.L.M.n, 3 * elemBytes K.L.M.n), (ownAt K.L.M.n, 4096 - ownAt K.L.M.n)]
      u.mem v.mem := ov
    have U₃ : Unch base [(K.L.R.x, 8 * K.L.M.n), (K.L.R.y, 8 * K.L.M.n), (K.L.R.z, 8 * K.L.M.n)]
      v.mem t.mem := ot
    apply (U₁.trans (U₂.trans U₃)).cover
    intro w hw'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
    obtain mO : (oAt K.L.M.n, 72 * K.L.M.n) ∈ loopWrites K := by simp [loopWrites]
    obtain mW : (ownAt K.L.M.n, 4096 - ownAt K.L.M.n) ∈ loopWrites K := by simp [loopWrites]
    rcases hw' with (rfl | rfl | rfl) | (rfl | rfl) | (rfl | rfl | rfl)
    · exact ⟨_, mO, by dsimp only; omega_using [ho'], by dsimp only; omega_using [he, ho']⟩
    · exact ⟨_, mO, by dsimp only; omega_using [ho'], by dsimp only; omega_using [he, ho']⟩
    · exact ⟨_, mO, by dsimp only; omega_using [ho'], by dsimp only; omega_using [he, ho']⟩
    · exact ⟨_, mO, by dsimp only; omega_using [], by dsimp only; omega_using [he]⟩
    · exact ⟨_, mW, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, by simp [loopWrites], Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, by simp [loopWrites], Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, by simp [loopWrites], Nat.le_refl _, Nat.le_refl _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    obtain l0 := lv 0 (by decide)
    obtain l1 := lv 1 (by decide)
    obtain l2 := lv 2 (by decide)
    rw [enc_0] at l0
    rw [enc_1] at l1
    rw [enc_2] at l2
    rw [tx, ty, tz, O_eq]
    exact ⟨l0, l1, l2⟩
  · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [tx, ty, tz]
    rw [Eb, Eb, Eb, enc_0, enc_1, enc_2, Prod.mk.injEq, Prod.mk.injEq] at eqv
    obtain ⟨e0, e1, e2⟩ := eqv
    simp only [O_eq]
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
    obtain oa := other (aAt K.L.M.n) (by simp)
    obtain ob := other (b3At K.L.M.n) (by simp)
    obtain ox := other K.Q.x (by simp)
    obtain oy := other K.Q.y (by simp)
    obtain oz := other K.Q.z (by simp)
    rw [Q_eq h] at ox oy oz hQp hz
    dsimp only at ox oy oz hQp hz
    refine formN_rep (e := fun y => E (rcbσ sId pId qId oId y)) hC hf hP hQ ?_ ?_ ?_ ?_ ?_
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

private theorem b3_ne {f : CombForm} (h : f ≠ .m3) (b : Nat) : f.b3 b = 3 * b := by
  cases f
  · rfl
  · exact absurd rfl h
  · rfl

/-! ## The rounds -/

/-- The signed comb's invariant: `R` represents `[z]P`, `r31 = j`, the
inputs are kept, and only `powClob` and `writes` changed since `s₀`. -/
structure HInv (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (z : Int) (j : Nat) (s : State) : Prop where
  inp : HCurveInputs K C tbl base T B hb st s
  lt : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal s.mem base x K.L.M.n < C.p
  rep : Rep C (tmv C K.L.M.n base s K.L.R.x) (tmv C K.L.M.n base s K.L.R.y) (tmv C K.L.M.n base s K.L.R.z)
    (zmul z P)
  r31 : s.gpr .r31 = BitVec.ofNat 64 j
  keep : Rk powClob s₀ s
  unch : Unch base (writes K) s₀.mem s.mem

/-- `R = R + Q` by the curve's form (`Q` affine if `aff`), from the invariant
at `s` and `Q = [z']P` at `v`, where only `fnClob` and `loopWrites` but `R`
changed. -/
theorem hsum_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) {s₀ s v : State} {base T : Addr} {B j : Nat} {z z' : Int}
    (I : HInv K C P tbl base T B hb st s₀ z j s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (kv : Rk fnClob s v) (ov : Unch base (loopWrites K) s.mem v.mem)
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
  obtain hlt : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.Q.x, K.Q.y, K.Q.z, aAt K.L.M.n, b3At K.L.M.n],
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
  obtain ha : tmv C K.L.M.n base v (aAt K.L.M.n) = Fin.ofNat C.p C.a := by
    show toM _ _ _ = _
    rw [iv.coeffA, toM_mont h.unit]
  obtain hb : tmv C K.L.M.n base v (b3At K.L.M.n) = Fin.ofNat C.p ((CombForm.ofA C.p C.a).b3 C.b) := by
    show toM _ _ _ = _
    rw [iv.coeffB, toM_mont h.unit]
  refine WP.mono_syms (addF_ok K hC (formOk_ofA C) aff h.layout iv.wsr h.fieldM h.fieldK h.modulus h.odd hlt
    (hC.onCurve_zmul hP z) (hC.onCurve_zmul hP z') ha hb hz rrep pv)
    fun t ⟨kt, ot, lt, pa⟩ syt syt' => ?_
  obtain keep : Rk powClob s₀ t :=
    I.keep.trans ((kv.mono (by decide)).trans (kt.mono (by decide)))
  obtain unchL : Unch base (loopWrites K) s.mem t.mem :=
    (ov.trans ot).cover fun w hw' => ⟨w, by
      simpa only [List.mem_append, or_self] using hw', Nat.le_refl _, Nat.le_refl _⟩
  refine ⟨h.keep I.inp hd ((kv.mono (by decide)).trans (kt.mono (by decide)) : Rk powClob s t) (by decide)
      unchL (by rw [syt', syv]), lt, ?_, by rw [kt.g, kv.g]; exact I.r31, keep,
    (I.unch.trans (unchL.cover h.layout.loop_cover)).cover fun w hw' => ⟨w, by
      simpa only [List.mem_append, or_self] using hw', Nat.le_refl _, Nat.le_refl _⟩⟩
  rw [hC.add_zmul hP] at pa
  exact pa

/-- Comb `j - 1` of round `i`: its digit added to `R`. -/
theorem stepH_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) {s₀ s : State} {base T : Addr} {B i j : Nat} {z : Int}
    (I : HInv K C P tbl base T B hb st s₀ z j s) (hi : i < st) (hj : 1 ≤ j) (hJ : j ≤ K.J)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) :
    WP isa (K.stepH hb st i (CombForm.ofA C.p C.a)) s fun t => HInv K C P tbl base T B hb st s₀ (z + hDig B K.w st (j - 1) i) (j - 1) t := by
  apply WP.of_syms
  unfold TCombCfg.stepH
  refine WP.seq (wp_decCounter hj I.r31 (WP.block_nil ?_))
  generalize hu : s.write .r31 (BitVec.ofNat 64 (j - 1)) = u
  obtain ku : Kp [.r31] s u := by rw [← hu]; exact Kp.write _ _ (by decide)
  obtain gu : u.gpr .r31 = BitVec.ofNat 64 (j - 1) := by rw [← hu]; simp only [write_gpr, ite_true]
  obtain mu : u.mem = s.mem := by rw [← hu]; rfl
  obtain syu : u.syms = s.syms := by rw [← hu]; rfl
  obtain Iu : HInv K C P tbl base T B hb st s₀ z (j - 1) u := by
    refine ⟨h.keep I.inp hd (ku.rk (rs' := [.r31])) (by decide) (by rw [mu]; exact Unch.refl _ _ _) syu,
      fun x hx => by rw [mu]; exact I.lt x hx, ?_, gu, I.keep.trans (ku.rk (by decide)), by rw [mu]; exact I.unch⟩
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [mu]; exact I.rep
  refine WP.seq (WP.mono_syms (hentry_ok K h hC Iu.inp hi (by omega_using [hj, hJ]) gu hd)
    fun v ⟨kv, ov, rv, lv, pv, zv, _⟩ syv => ?_)
  exact WP.mono_syms (hsum_ok K h hC Iu hd kv ov rv lv pv true (fun _ => zv) syv) fun t ht syt _ => ht syt

/-- `r31 = v` keeps the invariant. -/
theorem HInv.setR31 {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) {s₀ s : State} {base T : Addr} {B j v : Nat} {z : Int}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (I : HInv K C P tbl base T B hb st s₀ z j s) (hv : v < 2 ^ 15) :
    WP isa (.block [.li .r31 v]) s fun t => HInv K C P tbl base T B hb st s₀ z v t := by
  refine wp_step (exec_li hv) (WP.block_nil ?_)
  obtain ku : Kp [.r31] s (s.write .r31 (BitVec.ofNat 64 v)) := Kp.write _ _ (by decide)
  refine ⟨h.keep I.inp hd (ku.rk (rs' := [.r31])) (by decide) (Unch.refl _ _ _) rfl,
    fun x hx => I.lt x hx, I.rep, by simp only [write_gpr, ite_true], I.keep.trans (ku.rk (by decide)), I.unch⟩

/-- `R = 2 R`: `Q = R`, then `R = R + Q`. -/
theorem dblH_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) {s₀ s : State} {base T : Addr} {B j : Nat} {z : Int}
    (I : HInv K C P tbl base T B hb st s₀ z j s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) :
    WP isa (K.dblH (CombForm.ofA C.p C.a)) s fun t => HInv K C P tbl base T B hb st s₀ (2 * z) j t := by
  apply WP.of_syms
  unfold TCombCfg.dblH
  have hk3 := h.layout.point.k3
  have hk6 := h.layout.point.k6
  obtain hl := layH_lin hk3 hk6
  obtain ⟨hqx, hqy, hqz, hqa, hown, hown', -, -, hq4⟩ := q_lay h.layout
  have low := h.layout.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨rx, ry, rz, -, -⟩ := low
  obtain ⟨-, -, -, -, -, rxl, ryl, rzl⟩ := h.layout.point.al
  have nowrap := I.inp.wsr.nowrap
  obtain cp := copyPt_conds (a := K.L.R) (o := K.qBase) hk3 hk6 (.inr h.layout.qAt)
    (by rw [h.layout.qAt]; omega_using [rx, hl]) (by rw [h.layout.qAt]; omega_using [ry, hl])
    (by rw [h.layout.qAt]; omega_using [rz, hl]) ⟨rxl, ryl, rzl⟩
  refine WP.seq (WP.mono_syms (copyPt_ok I.inp.wsr.ws I.inp.wsr.at3 (n := K.L.M.n) (o := K.Q) (a := K.L.R)
    cp.1 cp.2.1 cp.2.2.1 cp.2.2.2) fun u ⟨qx, qy, qz, ku, outs⟩ syu => ?_)
  have U : Unch base [(K.Q.x, 8 * K.L.M.n), (K.Q.y, 8 * K.L.M.n), (K.Q.z, 8 * K.L.M.n)] s.mem u.mem := outs
  obtain ou : Unch base (loopWrites K) s.mem u.mem := U.cover fun w hw' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    obtain mO : (oAt K.L.M.n, 72 * K.L.M.n) ∈ loopWrites K := by simp [loopWrites]
    rcases hw' with rfl | rfl | rfl <;>
      exact ⟨_, mO, by dsimp only; omega_using [hqx, hqy, hqz], by dsimp only; omega_using [hqx, hqy, hqz]⟩
  obtain ru : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    obtain lowx : x + 8 * K.L.M.n ≤ oAt K.L.M.n := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    apply U.wordsVal _ (by omega_using [hl, lowx])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.inl (by omega_using [hqx, lowx]), .inl (by omega_using [hqx, hqy, lowx]),
      .inl (by omega_using [hqx, hqz, lowx])⟩
  refine WP.mono_syms (hsum_ok K h hC (z' := z) I hd (ku.rk (by decide)) ou ru ?_ ?_ false (fun h => Bool.noConfusion h) syu) fun t ht syt _ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [qx, qy, qz]
    exact ⟨I.lt _ (by simp), I.lt _ (by simp), I.lt _ (by simp)⟩
  · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [qx, qy, qz]; exact I.rep
  · obtain I' := ht syt
    rw [← Int.two_mul] at I'
    exact I'

/-- A round's combs from `n` down: their digits added to `R`. -/
theorem roundLoop_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) {s₀ : State} {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hi : i < st) {z₀ : Int} {n : Nat} (hn1 : 1 ≤ n) (hnn : n ≤ K.J) {s : State}
    (I : HInv K C P tbl base T B hb st s₀ (z₀ + hPartT B K.w st K.J i n) n s) :
    WP isa (.loop (K.stepH hb st i (CombForm.ofA C.p C.a)) more) s fun t =>
      HInv K C P tbl base T B hb st s₀ (z₀ + hRound B K.w st K.J i) 0 t := by
  obtain hJ := h.J15
  exact countLoop_ok (Inv := fun j t => HInv K C P tbl base T B hb st s₀ (z₀ + hPartT B K.w st K.J i j) j t)
    (fun j t I => I.r31)
    (fun j t h1 h2 I => WP.mono (stepH_ok K h hC I hi h1 (Nat.le_trans h2 hnn) hd) fun t' I' => by
        have e : z₀ + hPartT B K.w st K.J i j + hDig B K.w st (j - 1) i = z₀ + hPartT B K.w st K.J i (j - 1) := by
          rw [hPartT_step h1 (Nat.le_trans h2 hnn)]; omega_using []
        rw [e] at I'; exact I')
    (fun t I => by rw [hPartT_zero] at I; exact I) hn1 (by omega_using [hnn, hJ]) I

/-- The rounds `i - 1` down to `0`, each after a doubling: from `R = [hHi i]P`,
`R = [hHi 0]P`. -/
theorem roundsH_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) {s₀ : State} {base T : Addr} {B : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) :
    ∀ i, i < st → ∀ {j : Nat} {s : State}, HInv K C P tbl base T B hb st s₀ (hHi B K.w st K.J i) j s →
      WP isa (K.roundsH hb st (CombForm.ofA C.p C.a) i) s fun t => ∃ j', HInv K C P tbl base T B hb st s₀ (hHi B K.w st K.J 0) j' t
  | 0, _, j, s, I => WP.block_nil ⟨j, I⟩
  | i + 1, hi, j, s, I => by
    rw [TCombCfg.roundsH]
    refine WP.seq (WP.mono (dblH_ok K h hC I hd) fun s₁ I₁ => ?_)
    refine WP.seq (WP.mono (I₁.setR31 h hd h.J15) fun s₂ I₂ => ?_)
    obtain I₂' : HInv K C P tbl base T B hb st s₀
        (2 * hHi B K.w st K.J (i + 1) + hPartT B K.w st K.J i K.J) K.J s₂ := by
      rw [hPartT_top, Int.add_zero]; exact I₂
    refine WP.seq (WP.mono (roundLoop_ok K h hC hd (by omega_using [hi])
      (by have := h.J2; omega_using [this]) (Nat.le_refl _) I₂') fun s₃ I₃ => ?_)
    rw [show 2 * hHi B K.w st K.J (i + 1) + hRound B K.w st K.J i = hHi B K.w st K.J i by
      rw [hHi_step (r := i) (by omega_using [hi])]; omega_using []] at I₃
    exact roundsH_ok K h hC hd i (by omega_using [hi]) I₃

/-- The signed comb: `R = [hHi 0]P` from the `w st J` bits of `B` at `hb`,
reduced, with only the registers of `powClob` and the memory of `writes`
changed. -/
theorem combH_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr} {B : Nat} (hw : WsReg s base)
    (ht : TableMem s T (tableWords K C tbl)) (sym : s.syms K.tsym = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p) :
    WP isa (K.combH hb st (CombForm.ofA C.p C.a) bm) s fun t =>
      Rk powClob s t ∧ Unch base (writes K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (zmul (hHi B K.w st K.J 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combH
  have hk3 := h.layout.point.k3
  have hk6 := h.layout.point.k6
  obtain hl := layH_lin hk3 hk6
  obtain ⟨hqx, hqy, hqz, hqa, hown, hown', -, -, hq4⟩ := q_lay h.layout
  have low := h.layout.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨rx, ry, rz, zlo, -⟩ := low
  obtain ⟨-, -, -, -, -, rxl, ryl, rzl⟩ := h.layout.point.al
  have nowrap := hw.nowrap
  have hbE := h.bitsEnd
  have hJ := h.J15
  have hJ2 := h.J2
  -- The set-up: `a` and `3b` (`b` for `a = -3`) to the point functions' slots, `r31 = J - 1`.
  refine WP.seq ?_
  rw [List.append_assoc]
  refine wp_append (WP.mono_syms (ladderSetup_ok hw h.layout.point) fun u₀ ⟨ku₀, ou₀, cp⟩ syu₀ => ?_)
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt h.modulus.m_lt)
  refine wp_append (WP.mono_syms (formSetup_ok K h.layout (hw.of_kp ku₀) (CombForm.ofA C.p C.a) bmlt)
    fun u ⟨ku₁, ob, bv, bm'⟩ syu₁ => ?_)
  obtain ku : Kp [.r4, .r11] s u := (ku₀.mono (by decide)).trans (ku₁.mono (by decide))
  obtain syu : u.syms = s.syms := by rw [syu₁, syu₀]
  obtain ou : Unch base [(oAt K.L.M.n, 4096 - oAt K.L.M.n)] s.mem u.mem :=
    (ou₀.trans ob.unch).cover fun w hw' => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl
      · exact ⟨_, List.mem_singleton_self _, Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, List.mem_singleton_self _, by dsimp only; omega_using [hl], by dsimp only; omega_using [hl]⟩
  obtain ua : wordsVal u.mem base (aAt K.L.M.n) K.L.M.n = wordsVal s.mem base K.L.S.a K.L.M.n := by
    rw [ob.wordsVal (.inl (by omega_using [hl])) (by omega_using [hl, nowrap]), cp.2.2.2.1]
  obtain ub : wordsVal u.mem base (b3At K.L.M.n) K.L.M.n =
      (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p := by
    by_cases hf3 : CombForm.ofA C.p C.a = .m3
    · rw [bv hf3, hbm, hf3]; rfl
    · rw [bm' hf3, cp.2.2.2.2, coeffB, b3_ne hf3]
  refine wp_step (exec_li (by omega_using [hJ])) (WP.block_nil ?_)
  generalize hu' : u.write .r31 (BitVec.ofNat 64 (K.J - 1)) = u'
  obtain ku' : Kp [.r4, .r11, .r31] s u' := by
    rw [← hu']; exact (ku.mono (by decide)).trans (Kp.write _ _ (by decide))
  obtain gu' : u'.gpr .r31 = BitVec.ofNat 64 (K.J - 1) := by rw [← hu']; simp only [write_gpr, ite_true]
  obtain mu' : u'.mem = u.mem := by rw [← hu']; rfl
  obtain syu' : u'.syms = s.syms := by rw [← hu', write_syms, syu]
  obtain ou' : Unch base (writes K) s.mem u'.mem := by
    rw [mu']; exact ou.mono fun w hw' => by
      rw [List.mem_singleton] at hw'; subst hw'; simp [writes]
  obtain iu : HCurveInputs K C tbl base T B hb st u' := by
    refine ⟨hw.of_kp ku', ht.unch (by rw [ku'.rd, ku'.wr]) ou' (fun w hw' => by
        have := h.layout.bounded w hw'; omega_using [this]) hd, by rw [syu']; exact sym, ?_, ?_, ?_, ?_⟩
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
    · rw [mu', ua]; exact coeffA
    · rw [mu']; exact ub
  -- The first entry, to `R`.
  refine WP.seq (WP.mono_syms (hentry_ok K h hC iu (i := st - 1) (c := K.J - 1) (by have := h.st1; omega_using [this])
    (by omega_using [hJ2]) gu' hd) fun v ⟨kv, ov, rv, lv, pv, _, _⟩ syv => ?_)
  have nowrapv := iu.wsr.nowrap
  obtain wv := iu.wsr.of_rk kv
  refine WP.seq (WP.mono_syms (copyPt_ok wv.ws wv.at3 (n := K.L.M.n) (o := K.L.R) (a := K.Q)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        omega_using [rxl, ryl, rzl, hq4, hqy, hqz])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        omega_using [hl, rx, ry, rz, hqx, hqy, hqz, hqa])
    h.layout.point.rne
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        omega_using [hl, rx, ry, rz, hqx, hqy, hqz]))
    fun w ⟨wx, wy, wz, kw, outs⟩ syw => ?_)
  have Uw : Unch base [(K.L.R.x, 8 * K.L.M.n), (K.L.R.y, 8 * K.L.M.n), (K.L.R.z, 8 * K.L.M.n)] v.mem w.mem := outs
  obtain I₅ : HInv K C P tbl base T B hb st s
      (2 * hHi B K.w st K.J (st - 1 + 1) + hPartT B K.w st K.J (st - 1) (K.J - 1)) (K.J - 1) w := by
    rw [Nat.sub_add_cancel h.st1, hHi_top, Int.mul_zero, Int.zero_add,
      hPartT_step (by omega_using [hJ2]) (Nat.le_refl _), hPartT_top, Int.add_zero]
    obtain unchL : Unch base (loopWrites K) u'.mem w.mem :=
      (ov.trans Uw).cover fun r hr => ⟨r, by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with hr | hr
        · exact hr
        · simp only [loopWrites, List.mem_cons, List.not_mem_nil, or_false]
          rcases hr with rfl | rfl | rfl <;> simp, Nat.le_refl _, Nat.le_refl _⟩
    obtain kvw : Rk fnClob u' w := kv.trans (kw.rk (by decide))
    refine ⟨h.keep iu hd kvw (by decide) unchL (by rw [syw, syv]), ?_, ?_, ?_,
      (ku'.rk (by decide)).trans (kvw.mono (by decide)),
      (ou'.trans (unchL.cover h.layout.loop_cover)).cover fun r hr => ⟨r, by
        simpa only [List.mem_append, or_self] using hr, Nat.le_refl _, Nat.le_refl _⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [wx, wy, wz]
      exact ⟨lv _ (by simp), lv _ (by simp), lv _ (by simp)⟩
    · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
      rw [wx, wy, wz]; exact pv
    · rw [kw.g, kv.g]; exact gu'
  -- The rounds.
  refine WP.seq (WP.mono (roundLoop_ok K h hC hd (by have := h.st1; omega_using [this]) (by omega_using [hJ2])
    (by omega_using []) I₅) fun s₆ I₆ => ?_)
  rw [show 2 * hHi B K.w st K.J (st - 1 + 1) + hRound B K.w st K.J (st - 1) = hHi B K.w st K.J (st - 1) by
    rw [hHi_step (r := st - 1) (by have := h.st1; omega_using [this])]; omega_using []] at I₆
  exact WP.mono (roundsH_ok K h hC hd (st - 1) (by have := h.st1; omega_using [this]) I₆)
    fun t ⟨_, I'⟩ _ => ⟨I'.keep, I'.unch, I'.lt, I'.rep⟩

end VG.Proof.Weierstrass.PPC64LE.TCombH
