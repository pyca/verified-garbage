module

public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombHI
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombH
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombI
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Weierstrass.Arm.Const
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Weierstrass.Arm.Loop
import VerifiedGarbage.Proof.Weierstrass.Arm.Copy
import VerifiedGarbage.Proof.Weierstrass.Arm.Saves

/-!
# Hamburg's signed comb's `[k]G` with the addition inlined, on 32-bit ARM

`combHI` (`Impl/Weierstrass/Arm/TCombHI.lean`), for coordinates of more than
6 words, on the ladder's layout (`LayoutI`), over the bits of `B` at `hb`,
past the first 4096 bytes of the working space: the digit and sign of comb
`c` in round `i` (`hdigitF_ok`, `hsignMaskF_ok`: `TCombH`'s, through the
window's address plus 4096), its signed entry selected to the ladder's `T`
(`hentryF_ok`: the point `[hDig]P` of `Proof/Weierstrass/Hamburg.lean`), and the
invariant of the rounds (`HInvI`).
-/

-- separate module: the signed comb of the curves of more than 6 words, which each one's configuration imports

@[expose] public section

namespace VG.Proof.Weierstrass.Arm.TCombHI

open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.Weierstrass.Arm.Point VG.Impl.Mont.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.X25519.Arm
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm VG.Proof.Weierstrass.Arm.Point VG.Proof.Weierstrass.Arm.TComb
  VG.Proof.Weierstrass.Arm.TCombH
open VG.Impl.Weierstrass.Arm.Mont (own)
open Spec.Weierstrass

/-! ## The digits, from bits past the first 4096 bytes -/

/-- `r4 = r12 + w s c + i + 4096` (for bits at `hb ≥ 4096`), for `r11 = c + 2²² i`. -/
theorem hwinF_ok (K : TCombCfg) {s : State} {hb st c i : Nat}
    (enc : encodable (BitVec.ofNat 32 (K.w * st)) = true) (hc : c < 256) (hi : i < 1024)
    (gc : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i)) :
    WP isa (.block (K.hwinF hb st)) s fun t =>
      t.gpr .r4 = t.gpr .r12 + BitVec.ofNat 32 (K.w * st * c + i + farOff hb) ∧ RegOnly [.r4, .r10] s t := by
  unfold TCombCfg.hwinF
  refine VG.Proof.X25519.Arm.WP.append (hwin_ok K enc hc hi gc) fun a ⟨a4, ka⟩ => ?_
  rw [← List.append_nil (far .r4 hb)]
  exact wp_far (d := hb) a4 (by decide) fun t kt mt pt => WP.block_nil
    ⟨pt, ⟨ka.keep.trans (kt.mono (by simp)), by rw [mt, ka.mem]⟩⟩

/-- `r9 = Σ_{j<k} 2^j v (d + j s)` from the bytes `v (d + j s)` at `d + j s`
from `r4 = r12 + W`, anywhere in the 8192 bytes of the working space. -/
theorem hhornerF_ok {v : Nat → Nat} (hv : ∀ i, v i ≤ 1) (st : Nat) {base : Addr} {W : Nat} :
    ∀ k d (s : State), Scr s base 4096 → Far s base 8192 → s.gpr .r4 = s.gpr .r12 + BitVec.ofNat 32 W →
    k < 32 → (∀ j < k, d + j * st < 4096 ∧ W + (d + j * st) < 8192 ∧
      s.mem (off base (W + (d + j * st))) = BitVec.ofNat 8 (v (d + j * st))) →
    WP isa (.block (TCombCfg.hhorner st d k)) s fun t =>
      t.gpr .r9 = BitVec.ofNat 32 (hornerS v st d k) ∧ RegOnly [.r5, .r9] s t
  | 0, d, s, _, _, _, _, _ => by
    unfold TCombCfg.hhorner
    exact wp_mov (op2_imm (by decide)) fun t u => WP.block_nil ⟨u.gpr, ⟨u.rest (by simp), u.mem⟩⟩
  | k + 1, d, s, hs, hf, h4, hk, hb => by
    rw [TCombCfg.hhorner]
    refine VG.Proof.X25519.Arm.WP.append (hhornerF_ok hv st k (d + st) s hs hf h4 (by omega_using [hk])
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
    obtain hf₂ : Far s₂ base 8192 := (hf.of_rest k₁.keep).of_rest (u₂.rest (ws := [.r9]) (by simp))
    obtain ⟨hd0, hw0, h0⟩ := hb 0 (by omega_using [])
    simp only [Nat.zero_mul, Nat.add_zero] at hd0 hw0 h0
    refine wp_ldrb hd0 (hf₂.ea_reg hs₂ ptr₂ hw0) (hf₂.read (by omega_using [hw0]))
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

/-- The entry, from 1, of comb `c` in round `i` (`r11 = c + 2²² i`), from the
bits at `hb ≥ 4096`: `hIdx + 1`. -/
theorem hdigitF_ok (K : TCombCfg) {s : State} {base : Addr} {B hb st i c : Nat}
    (hs : Scr s base 4096) (hf : Far s base 8192) (hw1 : 2 ≤ K.w) (hw : K.w < 9)
    (enc : encodable (BitVec.ofNat 32 (K.w * st)) = true)
    (hi : i < st) (hc : c < K.J) (hlo : 4096 ≤ hb) (hN : hb + K.w * st * K.J ≤ 8192) (hc8 : c < 256)
    (hi10 : i < 1024) (gc : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (hbits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hdigitF hb st)) s fun t =>
      t.gpr .r9 = BitVec.ofNat 32 (hIdx B K.w st c i + 1) ∧ RegOnly [.r4, .r5, .r9, .r10] s t := by
  obtain ⟨htq, hcl⟩ := teeth_lt (w := K.w) (J := K.J) (by omega_using [hw1]) hi hc
  obtain fa : farOff hb + hb % 4096 = hb := far_add (by omega_using [hN, htq, hlo])
  obtain fo : farOff hb = 4096 := by unfold farOff; exact ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.mpr hlo))
  rw [TCombCfg.hdigitF, List.append_assoc]
  refine VG.Proof.X25519.Arm.WP.append (hwinF_ok K (hb := hb) enc hc8 hi10 gc) fun a ⟨a4, ka⟩ => ?_
  obtain ha := hs.of_rest ka.keep (by decide)
  obtain haf := hf.of_rest ka.keep
  obtain hv : ∀ q, (fun q => hBitN B (q - hb % 4096 + (K.w * st * c + i))) q ≤ 1 := fun _ => hBitN_le _ _
  obtain hjb : ∀ j < K.w - 1, i + j * st < K.w * st := fun j hj => by
    have := Nat.mul_le_mul_right st (show j + 1 ≤ K.w - 1 by omega_using [hj])
    have e : (K.w - 1) * st + st = K.w * st := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega_using [hw1] : 1 ≤ K.w)]
    rw [Nat.add_one_mul] at this; omega_using [this, e, hi]
  refine VG.Proof.X25519.Arm.WP.append (hhornerF_ok hv st (K.w - 1) (hb % 4096) a ha haf a4 (by omega_using [hw])
    fun j hj => ?_) fun b ⟨b9, kb⟩ => ?_
  · obtain hj' := hjb j hj
    refine ⟨by omega_using [hj', hcl, hN, fa, fo], by omega_using [hj', hcl, hN, fa, fo], ?_⟩
    rw [ka.mem, show K.w * st * c + i + farOff hb + (hb % 4096 + j * st) = hb + (i + j * st + K.w * st * c) by
        omega_using [fa], hbits _ (by omega_using [hj', hcl]),
      show hb % 4096 + j * st - hb % 4096 + (K.w * st * c + i) = i + j * st + K.w * st * c by omega_using [], hBitN]
    cases B.testBit (i + j * st + K.w * st * c) <;> rfl
  · obtain hlow : hornerS (fun q => hBitN B (q - hb % 4096 + (K.w * st * c + i))) st (hb % 4096) (K.w - 1) =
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
    obtain hbf := haf.of_rest kb.keep
    obtain p4 : b.gpr .r4 = b.gpr .r12 + BitVec.ofNat 32 (K.w * st * c + i + farOff hb) := by
      rw [kb.keep.gpr .r4 (by decide), kb.keep.gpr .r12 (by decide)]; exact a4
    obtain mb : b.mem = s.mem := kb.mem.trans ka.mem
    obtain hq : K.w * st * c + i + farOff hb + (hb % 4096 + (K.w - 1) * st) < 8192 := by
      omega_using [htq, hN, fa]
    refine wp_ldrb (by omega_using [htq, hN, fa, fo, hcl]) (hbf.ea_reg hb' p4 hq) (hbf.read (by omega_using [hq]))
      fun s₁ u₁ => ?_
    refine wp_dp (op2_imm (by decide)) fun s₂ u₂ => ?_
    refine wp_mov (op2_lsr ⟨by omega_using [hw], by omega_using [hw1]⟩) fun s₃ u₃ => ?_
    refine wp_dp (op2_reg _ _) fun s₄ u₄ => ?_
    refine wp_dp (op2_imm (by decide)) fun s₅ u₅ => WP.block_nil ?_
    obtain byte : s.mem (off base (K.w * st * c + i + farOff hb + (hb % 4096 + (K.w - 1) * st))) =
        BitVec.ofNat 8 (if hTop B K.w st c i then 1 else 0) := by
      rw [show K.w * st * c + i + farOff hb + (hb % 4096 + (K.w - 1) * st) =
          hb + (i + (K.w - 1) * st + K.w * st * c) by omega_using [fa], hbits _ htq, top_index, hTop]
      cases B.testBit (c * K.w * st + i + (K.w - 1) * st) <;> rfl
    refine ⟨?_, ⟨((ka.keep.mono (by simp)).trans (kb.keep.mono (by simp))).trans
      ((u₁.rest (by simp)).trans ((u₂.rest (by simp)).trans ((u₃.rest (by simp)).trans
        ((u₄.rest (by simp)).trans (u₅.rest (by simp)))))),
      by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem, mb]⟩⟩
    rw [u₅.gpr, dpVal, u₄.gpr, dpVal, u₃.other .r9 (by decide), u₃.gpr, u₂.other .r9 (by decide), u₂.gpr, dpVal,
      u₁.other .r9 (by decide), u₁.gpr, b9, mb, byte]
    have hf' := hidx_fact K.w hw hw1 (hLow B K.w st c i) hl (if hTop B K.w st c i then 1 else 0)
      (by split <;> decide)
    have hidx : (if (if hTop B K.w st c i = true then 1 else 0) = 1 then hLow B K.w st c i
        else 2 ^ (K.w - 1) - 1 - hLow B K.w st c i) = hIdx B K.w st c i := by
      unfold hIdx; split <;> simp_all
    rw [hidx] at hf'
    exact hf'

/-- `r10` all ones if the top tooth of comb `c` in round `i` (`r11 = c + 2²² i`)
is clear, from the bits at `hb ≥ 4096`. -/
theorem hsignMaskF_ok (K : TCombCfg) {s : State} {base : Addr} {B hb st i c : Nat}
    (hs : Scr s base 4096) (hf : Far s base 8192) (hw1 : 1 ≤ K.w)
    (enc : encodable (BitVec.ofNat 32 (K.w * st)) = true)
    (hi : i < st) (hc : c < K.J) (hlo : 4096 ≤ hb) (hN : hb + K.w * st * K.J ≤ 8192) (hc8 : c < 256)
    (hi10 : i < 1024) (gc : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (hbits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hsignMaskF hb st)) s fun t =>
      t.gpr .r10 = (if hTop B K.w st c i then 0 else BitVec.allOnes 32) ∧ RegOnly [.r4, .r10] s t := by
  obtain ⟨htq, hcl⟩ := teeth_lt (w := K.w) (J := K.J) hw1 hi hc
  obtain fa : farOff hb + hb % 4096 = hb := far_add (by omega_using [hN, htq, hlo])
  obtain fo : farOff hb = 4096 := by unfold farOff; exact ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.mpr hlo))
  unfold TCombCfg.hsignMaskF
  refine VG.Proof.X25519.Arm.WP.append (hwinF_ok K (hb := hb) enc hc8 hi10 gc) fun a ⟨a4, ka⟩ => ?_
  obtain ha := hs.of_rest ka.keep (by decide)
  obtain haf := hf.of_rest ka.keep
  obtain hq : K.w * st * c + i + farOff hb + (hb % 4096 + (K.w - 1) * st) < 8192 := by
    omega_using [htq, hN, fa]
  refine wp_ldrb (by omega_using [htq, hN, fa, fo, hcl]) (haf.ea_reg ha a4 hq) (haf.read (by omega_using [hq]))
    fun s₁ u₁ => wp_dp (op2_imm (by decide)) fun s₂ u₂ => WP.block_nil ?_
  refine ⟨?_, ⟨(ka.keep.mono (by simp)).trans ((u₁.rest (by simp)).trans (u₂.rest (by simp))),
    by rw [u₂.mem, u₁.mem, ka.mem]⟩⟩
  rw [u₂.gpr, dpVal, u₁.gpr, ka.mem,
    show K.w * st * c + i + farOff hb + (hb % 4096 + (K.w - 1) * st) = hb + (i + (K.w - 1) * st + K.w * st * c) by
      omega_using [fa], hbits _ htq, top_index, ← hTop]
  cases hTop B K.w st c i <;> rfl

/-! ## The configuration, and what the additions keep -/

/-- The side conditions of a signed comb with the addition inlined, of `J`
combs of `w` teeth `st` apart, over the `w st J` bits of `B` at `hb`, past
the first 4096 bytes, from the point `P`, with `b` at `bAt` for `a = -3`.
That the rows' length lets the counter's round bits wrap out of the row's
offset, which only a selection from `r11` needs, is `hentryF_ok`'s. -/
structure HConfigI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (st hb bAt : Nat) :
    Prop where
  layout : LayoutI K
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
  bitsLow : 4096 ≤ hb
  bitsEnd : hb + K.w * st * K.J ≤ 8192
  encJ : encodable (BitVec.ofNat 32 K.J) = true
  encLast : encodable (BitVec.ofNat 32 (K.J - 1)) = true
  encWs : encodable (BitVec.ofNat 32 (K.w * st)) = true
  encRow : encodable (BitVec.ofNat 32 (16 * K.L.M.n * K.H)) = true
  encEntry : encodable (BitVec.ofNat 32 (16 * K.L.M.n)) = true
  encH : encodable (BitVec.ofNat 32 (K.H + 1)) = true
  /-- `b`'s slot for `a = -3` (`bAt`): in the field arithmetic's slots, apart
  from the ladder's, from what it writes and from zero. -/
  bLe : bAt + 8 * K.L.M.n ≤ own K.L.M.n
  bMo : bAt + 8 * K.L.M.n ≤ K.L.M.mo ∨ K.L.M.mo + 8 * K.L.M.n ≤ bAt
  bTmp : bAt + 8 * K.L.M.n ≤ K.L.M.tmp ∨ K.L.M.tmp + 8 * K.L.M.n ≤ bAt
  bSlots : ∀ x ∈ ladSlots K.L, bAt + 8 * K.L.M.n ≤ x ∨ x + 8 * K.L.M.n ≤ bAt
  bW : ∀ w ∈ ladWx K.L (own K.L.M.n), bAt + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ bAt
  bZero : bAt + 8 * K.L.M.n ≤ K.zero ∨ K.zero + 8 * K.L.M.n ≤ bAt

theorem HConfigI.halfBound {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : HConfigI K C P tbl st hb bAt) : K.H + 1 < 2 ^ 31 := by
  have hw := h.w9
  have bound : K.H ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega_using [hw])
  omega_using [bound]

/-- What every addition keeps: the working space, the modulus, the table,
zero, the bits of `B`, the ladder's `a`, and the curve's form's `b` or `3b`
(`CombForm.b3`) in its slot (in Montgomery's form). -/
structure HInputsI (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr) (B hb N bAt : Nat)
    (s : State) : Prop where
  scr : Scr s base 4096
  far : Far s base 8192
  mod : ModOkW K.L.M 4096 C.p s.mem base
  table : TableMem s T (tableWords K C tbl)
  symbol : State.addr (s.syms K.tsym) = T
  zero : wordsVal s.mem base K.zero K.L.M.n = 0
  bits : ∀ q < N, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0
  coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p
  coeffB : wordsVal s.mem base (K.formSI (CombForm.ofA C.p C.a) bAt).b3 K.L.M.n =
    (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p

/-- `HInputsI` for the comb's `w st J` bits. -/
abbrev HCurveInputsI (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st bAt : Nat) (s : State) : Prop :=
  HInputsI K C tbl base T B hb (K.w * st * K.J) bAt s

/-! ### The form's slots -/

theorem formSI_b3 (K : TCombCfg) (f : CombForm) (bAt : Nat) :
    (K.formSI f bAt).b3 = bAt ∨ (K.formSI f bAt).b3 = K.L.S.b3 := by
  cases f
  · exact .inr rfl
  · exact .inl rfl
  · exact .inr rfl

theorem formSI_b3_ne (K : TCombCfg) {f : CombForm} (hf : f ≠ .m3) (bAt b : Nat) :
    (K.formSI f bAt).b3 = K.L.S.b3 ∧ f.b3 b = 3 * b := by
  cases f
  · exact ⟨rfl, rfl⟩
  · exact absurd rfl hf
  · exact ⟨rfl, rfl⟩

/-- The slots `Sl` and one more, `b`, apart from them. -/
theorem lay_cons {M : VG.Impl.Mont.Mod} {size : Nat} {Sl : Nat → Prop} (h : Lay M size Sl) {b : Nat}
    (hle : b + 8 * M.n ≤ size) (hS : ∀ y, Sl y → b + 8 * M.n ≤ y ∨ y + 8 * M.n ≤ b)
    (hmo : b + 8 * M.n ≤ M.mo ∨ M.mo + 8 * M.n ≤ b) (htmp : b + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ b) :
    Lay M size (fun x => x = b ∨ Sl x) where
  le x hx := by
    rcases hx with rfl | hx
    · exact hle
    · exact h.le x hx
  apart x y hx hy hxy := by
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hS y hy
    · exact (hS x hx).symm
    · exact h.apart x y hx hy hxy
  mo x hx := by
    rcases hx with rfl | hx
    · exact hmo
    · exact h.mo x hx
  tmp x hx := by
    rcases hx with rfl | hx
    · exact htmp
    · exact h.tmp x hx

/-- The slot of the form's `b` or `3b`: in the field arithmetic's slots, apart
from what the ladder writes. -/
theorem HConfigI.formB {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))}
    {st hb bAt : Nat} (h : HConfigI K C P tbl st hb bAt) (f : CombForm) :
    (K.formSI f bAt).b3 + 8 * K.L.M.n ≤ own K.L.M.n ∧ ∀ w ∈ ladWx K.L (own K.L.M.n),
      (K.formSI f bAt).b3 + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ (K.formSI f bAt).b3 := by
  rcases formSI_b3 K f bAt with e | e <;> rw [e]
  · exact ⟨h.bLe, h.bW⟩
  · obtain ⟨lo, -⟩ := h.layout.nums
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
    obtain ⟨-, -, -, -, -, -, -, -, -, b⟩ := lo
    exact ⟨b, ladLay_apart_wx h.layout.lad h.layout.wk (ladR_slots K.L _ (by simp [ladR, ladRo]))
      (h.layout.lad.ro _ (by simp [ladRo]))⟩

theorem HConfigI.keep {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : HConfigI K C P tbl st hb bAt) {base T : Addr} {B : Nat} {s t : State} {rs : List Reg}
    (i : HCurveInputsI K C tbl base T B hb st bAt s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (keep : Rest rs s t) (r12 : Reg.r12 ∉ rs) (mem : Unch base (ladWx K.L (own K.L.M.n)) s.mem t.mem)
    (syms : t.syms = s.syms) : HCurveInputsI K C tbl base T B hb st bAt t := by
  obtain ⟨lo, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨-, -, -, -, -, -, -, z, a, -⟩ := lo
  obtain ⟨b, rb⟩ := h.formB (CombForm.ofA C.p C.a)
  have hown := h.layout.wk.le
  have nowrap := i.scr.nowrap
  have bounded := h.layout.bounded
  have hlo := h.bitsLow
  have hend := h.bitsEnd
  obtain frame : Frame [⟨base, 4096⟩] s.mem t.mem := outside_frame
    (mem.outside (o := 0) (n := 4096) bounded) (Nat.le_refl _)
  obtain ra : ∀ w ∈ ladWx K.L (own K.L.M.n), K.L.S.a + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.L.S.a :=
    ladLay_apart_wx h.layout.lad h.layout.wk (ladR_slots K.L _ (by simp [ladR, ladRo]))
      (h.layout.lad.ro _ (by simp [ladRo]))
  obtain hmo : ∀ w ∈ ladWx K.L (own K.L.M.n), K.L.M.mo + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.L.M.mo := by
    intro w hw
    simp only [ladWx, ladW, List.mem_append, List.mem_map, List.mem_singleton] at hw
    rcases hw with (⟨y, hy, rfl⟩ | rfl) | rfl
    · exact (h.layout.lad.lay.mo y (ladWs_slots K.L y hy)).symm
    · exact i.mod.sep
    · exact .inl h.layout.wk.mo
  have hM := i.mod
  have hmo4 := hM.mo
  refine ⟨i.scr.of_rest keep r12, i.far.of_rest keep,
    ⟨hM.n0, hM.mo, hM.tmp, hM.sep, by rw [mem.wordsVal hmo (by omega_using [hmo4, nowrap])]; exact hM.val,
      hM.inv, hM.red⟩,
    i.table.of_frame (by rw [keep.rd, keep.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd),
    by rw [syms]; exact i.symbol, ?_, ?_, ?_, ?_⟩
  · rw [mem.wordsVal h.layout.zeroW (by omega_using [z, hown]), i.zero]
  · intro j hj
    rw [mem.byte (fun w hw => .inr (by have := bounded w hw; omega_using [hlo, this])) (by omega_using [hend, hj]),
      i.bits j hj]
  · rw [mem.wordsVal ra (by omega_using [a, hown]), i.coeffA]
  · rw [mem.wordsVal rb (by omega_using [b, hown]), i.coeffB]

/-! ## The signed entry -/

/-- The entry of comb `c` in round `i` (`r11 = c + 2²² i`), signed, in the
ladder's `T`: `[hDig B w st c i]P`. -/
theorem hentryF_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : HConfigI K C P tbl st hb bAt) (hC : Law C) {s : State} {base T : Addr} {B i c : Nat}
    (inp : HCurveInputsI K C tbl base T B hb st bAt s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hw : 16 * K.L.M.n * K.H * 4194304 % 4294967296 = 0) :
    WP isa (K.hentryF hb st) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (ladWx K.L (own K.L.M.n)) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul (hDig B K.w st c i) P) ∧ tmv C K.L.M.n base t K.Q.z = 1 := by
  unfold TCombCfg.hentryF
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain hfit : C.p ≤ 2 ^ (64 * K.L.M.n) := Nat.le_of_lt h.modulus.m_lt
  obtain ⟨lo, hqy, hqz, qap, -, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo qap
  obtain ⟨rx, ry, rz, qx, qy, qz, ng, zr, -, -⟩ := lo
  obtain ⟨qrx, qry, qrz, qzr, -⟩ := qap
  have hown := h.layout.wk.le
  have nowrap := inp.scr.nowrap
  have hlo := h.bitsLow
  have hbE := h.bitsEnd
  obtain hc8 : c < 256 := by have := h.J8; omega_using [hc, this]
  obtain hi10 : i < 1024 := by have := h.st10; omega_using [hi, this]
  refine WP.seq (WP.mono_syms (hdigitF_ok K inp.scr inp.far h.w2 h.w9 h.encWs hi hc hlo hbE hc8 hi10 gc
    inp.bits) fun u ⟨gu, ku⟩ syu => ?_)
  obtain iu : HCurveInputsI K C tbl base T B hb st bAt u :=
    h.keep inp hd ku.keep (by decide) (by rw [ku.mem]; exact Unch.refl _ _ _) syu
  obtain hidx := hIdx_lt B K.w st c i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  refine WP.seq (WP.mono_syms (selectTable_ok K (a := hIdx B K.w st c i + 1) iu.scr
    (by omega_using [hqz, qz, hown]) (by omega_using [zr, hown]) qzr
    (Nat.lt_of_lt_of_le h.one_lt hfit) iu.zero
    (by have := h.modulus.n3; omega_using [this]) h.halfBound (by omega_using [hidx, hHd]) gu
    (by rw [ku.keep.gpr .r11 (by decide), gc]; exact hctr_row hw) iu.table iu.symbol h.hamb.len
    h.hamb.lenH hc hp hfit hd h.encRow h.encEntry h.encH) fun v ⟨xv, yv, zv, kv, ov⟩ syv => ?_)
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at xv yv zv
  obtain ouv : Unch base (ladWx K.L (own K.L.M.n)) u.mem v.mem :=
    (unch_three ov.unch).cover fun w hw => h.layout.entry_cover w (List.mem_append_right _ hw)
  obtain iv : HCurveInputsI K C tbl base T B hb st bAt v := h.keep iu hd kv (by decide) ouv syv
  obtain ylt : wordsVal v.mem base K.Q.y K.L.M.n < C.p := by rw [yv]; exact Nat.mod_lt _ hp
  obtain oldR : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z],
      wordsVal v.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain lowx : x + 8 * K.L.M.n ≤ own K.L.M.n := by rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    obtain qx' : x + 8 * K.L.M.n ≤ K.Q.x ∨ K.Q.x + 24 * K.L.M.n ≤ x := by
      rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    rw [ov.wordsVal qx' (by omega_using [lowx, hown]), ku.mem]
  obtain mask : ∀ a, Rest VG.Proof.Weierstrass.Arm.Mont.callClob v a →
      Unch base [(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] v.mem a.mem →
      WP isa (.block (K.hsignMaskF hb st)) a fun b =>
        b.gpr .r10 = (if hTop B K.w st c i = true then 0 else BitVec.allOnes 32) ∧ RegOnly [.r4, .r10] a b := by
    intro a keep mem
    refine hsignMaskF_ok K (iv.scr.of_rest keep (by decide)) (iv.far.of_rest keep)
      (by have := h.w2; omega_using [this]) h.encWs hi hc hlo hbE hc8 hi10
      (by rw [keep.gpr .r11 (by decide), kv.gpr .r11 (by decide), ku.keep.gpr .r11 (by decide), gc])
      fun q hq => ?_
    rw [mem.byte (fun w hw => .inr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> (dsimp only; omega_using [ng, hown, hlo])))
      (by omega_using [hq, hbE]), iv.bits q hq]
  refine WP.mono (negateI_ok K (hTop B K.w st c i = true) h.layout iv.scr iv.far
    h.fieldM h.fieldK h.modulus iv.zero ylt mask) fun t ⟨kt, ot, rt, xt, yt, zt⟩ => ?_
  obtain ku' : Rest VG.Proof.Weierstrass.Arm.Mont.callClob s u := ku.keep.mono (by
    simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob])
  obtain kv' : Rest VG.Proof.Weierstrass.Arm.Mont.callClob u v := kv.mono (by
    simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob])
  refine ⟨ku'.trans (kv'.trans kt), ?_, fun x hx => (rt x hx).trans (oldR x hx), ?_, ?_, ?_⟩
  · have ou : Unch base (ladWx K.L (own K.L.M.n)) s.mem u.mem := by rw [ku.mem]; exact Unch.refl _ _ _
    exact (ou.trans (ouv.trans (ot.cover fun w hw => h.layout.entry_cover w
      (List.mem_append_left _ hw)))).cover fun w hw => ⟨w, by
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
  · show toM _ _ _ = _
    rw [zt, zv]
    exact h.one

/-! ## The rounds -/

/-- The signed comb's invariant: `R` represents `[z]P`, `r11 = j`, the
inputs are kept, and only `powClob` and the ladder's writes changed since
`s₀`. -/
structure HInvI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st bAt : Nat) (s₀ : State) (z : Int) (j : Nat) (s : State) : Prop where
  inp : HCurveInputsI K C tbl base T B hb st bAt s
  lt : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal s.mem base x K.L.M.n < C.p
  rep : Rep C (tmv C K.L.M.n base s K.L.R.x) (tmv C K.L.M.n base s K.L.R.y) (tmv C K.L.M.n base s K.L.R.z)
    (zmul z P)
  r11 : s.gpr .r11 = BitVec.ofNat 32 j
  keep : Rest powClob s₀ s
  unch : Unch base (ladWx K.L (own K.L.M.n)) s₀.mem s.mem

/-- What the invariant holds but `R`: before the first entry. -/
structure HPreI (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st bAt : Nat) (s₀ : State) (j : Nat) (s : State) : Prop where
  inp : HCurveInputsI K C tbl base T B hb st bAt s
  r11 : s.gpr .r11 = BitVec.ofNat 32 j
  keep : Rest powClob s₀ s
  unch : Unch base (ladWx K.L (own K.L.M.n)) s₀.mem s.mem

theorem HInvI.pre {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat}
    {s₀ s : State} {base T : Addr} {B j : Nat} {z : Int} (I : HInvI K C P tbl base T B hb st bAt s₀ z j s) :
    HPreI K C tbl base T B hb st bAt s₀ j s := ⟨I.inp, I.r11, I.keep, I.unch⟩

/-- Writes of `r4` and of `r11 = v` keep the invariant. -/
theorem HInvI.reg {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : HConfigI K C P tbl st hb bAt) {s₀ s t : State} {base T : Addr} {B j v : Nat} {z : Int}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (I : HInvI K C P tbl base T B hb st bAt s₀ z j s) (k : Rest [.r4, .r11] s t) (m : t.mem = s.mem)
    (g : t.gpr .r11 = BitVec.ofNat 32 v) (sy : t.syms = s.syms) :
    HInvI K C P tbl base T B hb st bAt s₀ z v t := by
  refine ⟨h.keep I.inp hd k (by decide) (by rw [m]; exact Unch.refl _ _ _) sy,
    fun x hx => by rw [m]; exact I.lt x hx, ?_, g, I.keep.trans (k.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])),
    by rw [m]; exact I.unch⟩
  show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [m]; exact I.rep

/-- The form's set-up: for `a = -3`, `b` (`bm`) to `bAt`. -/
theorem formSetupI_ok (K : TCombCfg) {s : State} {base : Addr} (hs : Scr s base 4096) (f : CombForm)
    {bAt bm : Nat} (hb : bAt + 8 * K.L.M.n ≤ 4096) (hbm : bm < 2 ^ (64 * K.L.M.n)) :
    WP isa (.block (K.formSetupI f bAt bm)) s fun t =>
      Rest [.r4] s t ∧ Outside base bAt (8 * K.L.M.n) s.mem t.mem ∧
      (f = .m3 → wordsVal t.mem base bAt K.L.M.n = bm) ∧ (f ≠ .m3 → t.mem = s.mem) := by
  cases f with
  | m3 =>
    exact WP.mono (setConst_ok hs hb hbm) fun _ ⟨V, R, O⟩ => ⟨R, O, fun _ => V, fun hn => absurd rfl hn⟩
  | gen => exact WP.block_nil ⟨Rest.refl _ _, Outside.refl _ _ _ _, fun e => CombForm.noConfusion e, fun _ => rfl⟩
  | m0 => exact WP.block_nil ⟨Rest.refl _ _, Outside.refl _ _ _ _, fun e => CombForm.noConfusion e, fun _ => rfl⟩

end VG.Proof.Weierstrass.Arm.TCombHI
