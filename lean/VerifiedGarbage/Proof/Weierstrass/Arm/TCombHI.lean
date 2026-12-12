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
(`hentryF_ok`: the point `[hDig]P` of `Proof/Weierstrass/Hamburg.lean`), the
additions inlined by the curve's form (`formI_gen`, `formN_rep`: for
`a = -3`, `b` at `bAt`), the invariant of the rounds (`HInvI`), and
`combHI_ok`: `R = [hHi 0]P`, reduced, with only the registers of `powClob`,
`bAt` and the ladder's writes (`ladWx`) changed.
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

theorem formSI_a (K : TCombCfg) (f : CombForm) (bAt : Nat) : (K.formSI f bAt).a = K.L.S.a := by
  cases f <;> rfl

theorem formSI_W (K : TCombCfg) (f : CombForm) (bAt : Nat) (o : Pt) :
    rcbW (K.formSI f bAt) o = rcbW K.L.S o := by
  cases f <;> rfl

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

theorem formSI_rcbR (K : TCombCfg) (f : CombForm) (bAt : Nat) (p q : Pt) :
    ∀ x ∈ rcbR (K.formSI f bAt) p q, x = bAt ∨ x ∈ rcbR K.L.S p q := by
  intro x hx
  cases f
  · exact .inr hx
  · simp only [TCombCfg.formSI, rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]
  · exact .inr hx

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

/-- The slots of `R` and the entry's, from the layout: in the first 4096
bytes and apart. -/
theorem _root_.VG.Proof.Weierstrass.Arm.TComb.LayoutI.rq {K : TCombCfg} (h : LayoutI K) :
    (∀ d ∈ [K.Q.x, K.Q.y, K.Q.z, K.L.R.x, K.L.R.y, K.L.R.z], d + 8 * K.L.M.n ≤ 4096) ∧
    (K.L.R.x + 8 * K.L.M.n ≤ K.L.R.y ∨ K.L.R.y + 8 * K.L.M.n ≤ K.L.R.x) ∧
    (K.L.R.x + 8 * K.L.M.n ≤ K.L.R.z ∨ K.L.R.z + 8 * K.L.M.n ≤ K.L.R.x) ∧
    (K.L.R.y + 8 * K.L.M.n ≤ K.L.R.z ∨ K.L.R.z + 8 * K.L.M.n ≤ K.L.R.y) ∧
    (K.Q.x + 8 * K.L.M.n ≤ K.Q.y ∨ K.Q.y + 8 * K.L.M.n ≤ K.Q.x) ∧
    (K.Q.x + 8 * K.L.M.n ≤ K.Q.z ∨ K.Q.z + 8 * K.L.M.n ≤ K.Q.x) ∧
    (K.Q.y + 8 * K.L.M.n ≤ K.Q.z ∨ K.Q.z + 8 * K.L.M.n ≤ K.Q.y) ∧
    (∀ d ∈ [K.L.R.x, K.L.R.y, K.L.R.z], ∀ e ∈ [K.Q.x, K.Q.y, K.Q.z],
      d + 8 * K.L.M.n ≤ e ∨ e + 8 * K.L.M.n ≤ d) := by
  obtain ⟨lo, hqy, hqz, qap, -, -⟩ := h.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo qap
  obtain ⟨rx, ry, rz, qx, qy, qz, -, -, -, -⟩ := lo
  obtain ⟨qrx, qry, qrz, -, -⟩ := qap
  have hown := h.wk.le
  obtain hp : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], ∀ y ∈ [K.L.R.x, K.L.R.y, K.L.R.z], x ≠ y →
      x + 8 * K.L.M.n ≤ y ∨ y + 8 * K.L.M.n ≤ x := fun x hx y hy hne =>
    h.lad.lay.apart x y (ladPts_slots K.L x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h | h <;> simp [h]))
      (ladPts_slots K.L y (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; rcases hy with h | h | h <;> simp [h])) hne
  obtain ⟨rxy, rxz, ryz⟩ := h.lad.rne
  refine ⟨?_, hp _ (by simp) _ (by simp) rxy, hp _ (by simp) _ (by simp) rxz, hp _ (by simp) _ (by simp) ryz,
    by omega_using [hqy], by omega_using [hqz], by omega_using [hqy, hqz], ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega_using [hown, rx, ry, rz, qx, qy, qz]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega_using [hqy, hqz, qrx, qry, qrz]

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

/-- The flags alone changed. -/
theorem HInvI.flags {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : HConfigI K C P tbl st hb bAt) {s₀ s t : State} {base T : Addr} {B j : Nat} {z : Int}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (I : HInvI K C P tbl base T B hb st bAt s₀ z j s) (f : Fupd s t) (sy : t.syms = s.syms) :
    HInvI K C P tbl base T B hb st bAt s₀ z j t := by
  refine ⟨h.keep I.inp hd (f.rest []) (by decide) (by rw [f.mem]; exact Unch.refl _ _ _) sy,
    fun x hx => by rw [f.mem]; exact I.lt x hx, ?_, by rw [f.gpr]; exact I.r11, I.keep.trans (f.rest _),
    by rw [f.mem]; exact I.unch⟩
  show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [f.mem]; exact I.rep

/-- A formula on numbered slots (`NumOk`) renamed to `o = R + q`, on slots
`Sl` it writes the ladder's `rcbW`, inlined into `D`, then `R = D`: `R` holds
what the numbered formula computes from `R`, `q` and the constants. -/
theorem formI_gen {L : LadderCfg} {C : Curve} {S : Impl.Weierstrass.Mont.Modulus} {S' : RcbSlots} {q : Pt}
    {wk : Nat} {Sl : Nat → Prop} {N : List FOp} (hN : NumOk N) (hL : LadLay L 4096 8192)
    (hLay : Lay L.M 4096 Sl) (hWk : WkOk L.M 4096 wk Sl) (hF : FnOk L.M wk S C.p)
    (hA : RcbApart S' L.R q L.D) (hSl : ∀ x ∈ rcbW S' L.D ++ rcbR S' L.R q, Sl x)
    (hW : rcbW S' L.D = rcbW L.S L.D) (hp : UnitMod C.p (2 ^ (64 * L.M.n)))
    {s : State} {base : Addr} (hs : Scr s base 4096) (hf : Far s base 8192)
    (hM : ModOkW L.M 4096 C.p s.mem base)
    (hlt : ∀ x ∈ rcbR S' L.R q, wordsVal s.mem base x L.M.n < C.p) {u : Bool} :
    WP isa (.seq (fprog S (ofN N S' L.R q L.D) u) (.block (copyPt L.M.n L.R L.D))) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (ladWx L wk) s.mem t.mem ∧
      (∀ x ∈ [L.R.x, L.R.y, L.R.z], wordsVal t.mem base x L.M.n < C.p) ∧
      (tmv C L.M.n base t L.R.x, tmv C L.M.n base t L.R.y, tmv C L.M.n base t L.R.z) =
        (runOps N (fun y => tmv C L.M.n base s (rcbσ S' L.R q L.D y)) 6,
          runOps N (fun y => tmv C L.M.n base s (rcbσ S' L.R q L.D y)) 7,
          runOps N (fun y => tmv C L.M.n base s (rcbσ S' L.R q L.D y)) 8) := by
  obtain I₀ : Inv L.M base 4096 C.p Sl (rcbR S' L.R q) (tmv C L.M.n base s) s :=
    ⟨hs, hM, fun x hx => hSl x (List.mem_append_right _ hx), hlt, fun _ _ => rfl, hf⟩
  refine WP.seq (WP.mono (fprog_ok hLay hWk hF hp _ I₀ (fun op hop x hx => hSl x (ofN_slots op hop x hx))
    (ofN_readsOk hN _ _ _ _)) fun s₂ ⟨k₂', I₂⟩ => ?_)
  obtain k₂ : ProgKeep L.M base wk (rcbW L.S L.D) s s₂ := k₂'.mono fun w hw => by
    obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hw
    rw [← hW]; exact ofN_out hN op hop
  obtain dW : ∀ x ∈ [L.D.x, L.D.y, L.D.z], x ∈ validAfter (ofN N S' L.R q L.D) (rcbR S' L.R q) :=
    fun x hx => by rw [mem_validAfter]; exact .inr (ofN_out_mem hN hx)
  obtain pts := ladPts_slots L
  obtain hap : ∀ x ∈ [L.R.x, L.R.y, L.R.z, L.D.x, L.D.y, L.D.z, L.T.x, L.T.y, L.T.z],
      ∀ y ∈ [L.R.x, L.R.y, L.R.z, L.D.x, L.D.y, L.D.z, L.T.x, L.T.y, L.T.z], x ≠ y →
      x + 8 * L.M.n ≤ y ∨ y + 8 * L.M.n ≤ x :=
    fun x hx y hy hxy => hL.lay.apart x y (pts x hx) (pts y hy) hxy
  obtain ⟨rxy, rxz, ryz⟩ := hL.rne
  obtain rD : ∀ d ∈ [L.R.x, L.R.y, L.R.z], ∀ e ∈ [L.D.x, L.D.y, L.D.z], d + 8 * L.M.n ≤ e ∨ e + 8 * L.M.n ≤ d :=
    fun d hd e he => hap d (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢; rcases hd with h | h | h <;> simp [h]) e
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢; rcases he with h | h | h <;> simp [h])
      fun h' => hL.rdt d hd (by
        subst h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
        rcases he with h | h | h <;> simp [h])
  refine WP.mono (copyPt_ok I₂.scr (n := L.M.n) (o := L.R) (a := L.D)
    (fun d hd => hL.lay.le d (pts d (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
      rcases hd with h | h | h | h | h | h <;> simp [h])))
    ⟨hap L.R.x (by simp) L.R.y (by simp) rxy, hap L.R.x (by simp) L.R.z (by simp) rxz,
      hap L.R.y (by simp) L.R.z (by simp) ryz⟩ rD)
    fun t ⟨ex, ey, ez, kt, ot⟩ => ?_
  refine ⟨k₂.rest.trans (kt.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob])),
    ?_, ?_, ?_⟩
  · refine ((k₂.unch.mono fun w hw => progW_ladWx mem_ladW_D w hw).trans (Outs.unch ot)).mono fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · exact hw
    · exact List.mem_append_left _ (mem_ladW_R w hw)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [ex, ey, ez]
    exact ⟨I₂.lt _ (dW _ (by simp)), I₂.lt _ (dW _ (by simp)), I₂.lt _ (dW _ (by simp))⟩
  · show (toM _ _ _, toM _ _ _, toM _ _ _) = _
    rw [ex, ey, ez, I₂.val _ (dW _ (by simp)), I₂.val _ (dW _ (by simp)), I₂.val _ (dW _ (by simp))]
    exact congr (congrArg Prod.mk (ofN_run hN hA _ 6))
      (congr (congrArg Prod.mk (ofN_run hN hA _ 7)) (ofN_run hN hA _ 8))

/-- `R = R + Q` inlined by the curve's form (`Q` affine if `aff`, its `Z`
then one), from the invariant at `s` and `Q = [z']P` at `v`, where only
`callClob` and the ladder's writes but `R` changed. -/
theorem hsumI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : HConfigI K C P tbl st hb bAt) (hC : Law C) {s₀ s v : State} {base T : Addr} {B j : Nat} {z z' : Int}
    (I : HInvI K C P tbl base T B hb st bAt s₀ z j s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (kv : Rest VG.Proof.Weierstrass.Arm.Mont.callClob s v) (ov : Unch base (ladWx K.L (own K.L.M.n)) s.mem v.mem)
    (rv : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal v.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n)
    (lv : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal v.mem base x K.L.M.n < C.p)
    (pv : Rep C (tmv C K.L.M.n base v K.Q.x) (tmv C K.L.M.n base v K.Q.y) (tmv C K.L.M.n base v K.Q.z)
      (zmul z' P))
    {aff : Bool} (hz : aff = true → tmv C K.L.M.n base v K.Q.z = 1)
    (syv : v.syms = s.syms) :
    WP isa (K.addFI (CombForm.ofA C.p C.a) aff bAt) v fun t =>
      t.syms = v.syms → HInvI K C P tbl base T B hb st bAt s₀ (z + z') j t := by
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain hn1 : 1 ≤ K.L.M.n := by have := h.modulus.n3; omega_using [this]
  obtain iv : HCurveInputsI K C tbl base T B hb st bAt v := h.keep I.inp hd kv (by decide) ov syv
  generalize hS' : K.formSI (CombForm.ofA C.p C.a) bAt = S'
  obtain sa : S'.a = K.L.S.a := by rw [← hS']; exact formSI_a K _ _
  obtain sW : ∀ o, rcbW S' o = rcbW K.L.S o := fun o => by rw [← hS']; exact formSI_W K _ _ o
  obtain sR : ∀ x ∈ rcbR S' K.L.R K.Q, x = bAt ∨ x ∈ rcbR K.L.S K.L.R K.Q := by
    rw [← hS']; exact formSI_rcbR K _ _ _ _
  obtain cB := iv.coeffB
  rw [hS'] at cB
  obtain hlt : ∀ x ∈ rcbR S' K.L.R K.Q, wordsVal v.mem base x K.L.M.n < C.p := by
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨sa ▸ iv.coeffA ▸ Nat.mod_lt _ hp, cB ▸ Nat.mod_lt _ hp,
      by rw [rv K.L.R.x (by simp)]; exact I.lt _ (by simp), by rw [rv K.L.R.y (by simp)]; exact I.lt _ (by simp),
      by rw [rv K.L.R.z (by simp)]; exact I.lt _ (by simp), lv _ (by simp), lv _ (by simp), lv _ (by simp)⟩
  obtain rrep : Rep C (tmv C K.L.M.n base v K.L.R.x) (tmv C K.L.M.n base v K.L.R.y)
      (tmv C K.L.M.n base v K.L.R.z) (zmul z P) := by
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [rv _ (by simp), rv _ (by simp), rv _ (by simp)]
    exact I.rep
  obtain hq : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], x ∈ ladSlots K.L := by
    rw [h.layout.qT]
    intro x hx
    exact ladPts_slots K.L x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h | h <;> simp [h])
  obtain hRs : ∀ x ∈ rcbR K.L.S K.L.R K.Q, x ∈ ladSlots K.L := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ladR_slots K.L _ (by simp [ladR, ladRo])
    · exact ladR_slots K.L _ (by simp [ladR, ladRo])
    · exact ladPts_slots K.L _ (by simp)
    · exact ladPts_slots K.L _ (by simp)
    · exact ladPts_slots K.L _ (by simp)
    · exact hq _ (by simp)
    · exact hq _ (by simp)
    · exact hq _ (by simp)
  obtain hWs : ∀ x ∈ rcbW K.L.S K.L.D, x ∈ ladSlots K.L := fun x hx =>
    ladWs_slots K.L x (by simp only [ladWs, List.mem_append]; exact .inl (.inr hx))
  obtain hSl : ∀ x ∈ rcbW S' K.L.D ++ rcbR S' K.L.R K.Q, x = bAt ∨ x ∈ ladSlots K.L := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [sW] at hx; exact .inr (hWs x hx)
    · rcases sR x hx with e | e
      · exact .inl e
      · exact .inr (hRs x e)
  obtain hA0 : RcbApart K.L.S K.L.R K.Q K.L.D := h.layout.qT ▸ h.layout.apart
  obtain hA : RcbApart S' K.L.R K.Q K.L.D := by
    refine ⟨by rw [sW]; exact hA0.nodup, fun x hx => ?_⟩
    rw [sW]
    rcases sR x hx with rfl | e
    · intro hw
      rcases h.bSlots _ (hWs _ hw) with e | e <;> omega_using [e, hn1]
    · exact hA0.apart x e
  obtain hown := h.layout.wk.le
  obtain hbL := h.bLe
  obtain hLay : Lay K.L.M 4096 (fun x => x = bAt ∨ x ∈ ladSlots K.L) :=
    lay_cons h.layout.lad.lay (by omega_using [hbL, hown]) h.bSlots h.bMo h.bTmp
  obtain hWk : WkOk K.L.M 4096 (own K.L.M.n) (fun x => x = bAt ∨ x ∈ ladSlots K.L) :=
    ⟨h.layout.wk.le, fun x hx => by
      rcases hx with rfl | hx
      · exact hbL
      · exact h.layout.wk.sl x hx, h.layout.wk.mo, h.layout.wk.tmp⟩
  obtain hP := h.hamb.onP
  unfold TCombCfg.addFI
  rw [ops_eq, hS']
  refine WP.mono_syms (formI_gen (formN_ok _ aff) h.layout.lad hLay hWk
    ⟨h.fieldK, h.fieldM, by rw [h.fieldK, h.fieldM]; exact h.modulus, rfl⟩
    hA hSl (sW _) h.unit iv.scr iv.far iv.mod hlt)
    fun t ⟨kt, ot, lt, et⟩ syt syt' => ?_
  obtain kvt : Rest powClob s t := (kv.mono clob_powClob).trans (kt.mono clob_powClob)
  obtain unchL : Unch base (ladWx K.L (own K.L.M.n)) s.mem t.mem :=
    (ov.trans ot).cover fun w hw' => ⟨w, by
      simpa only [List.mem_append, or_self] using hw', Nat.le_refl _, Nat.le_refl _⟩
  refine ⟨h.keep I.inp hd kvt (by decide) unchL (by rw [syt', syv]), lt, ?_,
    by rw [kt.gpr .r11 (by decide), kv.gpr .r11 (by decide)]; exact I.r11, I.keep.trans kvt,
    (I.unch.trans unchL).cover fun w hw' => ⟨w, by
      simpa only [List.mem_append, or_self] using hw', Nat.le_refl _, Nat.le_refl _⟩⟩
  obtain ⟨ex, eyz⟩ := Prod.mk.inj et
  obtain ⟨ey, ez⟩ := Prod.mk.inj eyz
  rw [ex, ey, ez, ← hC.add_zmul hP]
  refine formN_rep (e := fun y => tmv C K.L.M.n base v (rcbσ S' K.L.R K.Q K.L.D y)) hC (formOk_ofA C)
    (hC.onCurve_zmul hP z) (hC.onCurve_zmul hP z') ?_ ?_ hz rrep pv
  · show toM _ _ (wordsVal v.mem base S'.a K.L.M.n) = _
    rw [sa, iv.coeffA, toM_mont h.unit]
  · show toM _ _ (wordsVal v.mem base S'.b3 K.L.M.n) = _
    rw [cB, toM_mont h.unit]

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

/-- The next comb `c` of round `i`, from `r11 = c + 1 + 2²² i`: its signed
entry to `R` if it is the first (then `z = 0`), else added to `R`, and `Z`
for `c = 0`. -/
theorem stepHI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : HConfigI K C P tbl st hb bAt) (hw : 16 * K.L.M.n * K.H * 4194304 % 4294967296 = 0) (hC : Law C) {s₀ s : State} {base T : Addr} {B i c : Nat} {z : Int}
    (I : HPreI K C tbl base T B hb st bAt s₀ (TCombCfg.hctr (c + 1) i) s)
    (first : TCombCfg.hctr c i = TCombCfg.hctr (K.J - 1) (st - 1) → z = 0)
    (rest : TCombCfg.hctr c i ≠ TCombCfg.hctr (K.J - 1) (st - 1) →
      HInvI K C P tbl base T B hb st bAt s₀ z (TCombCfg.hctr (c + 1) i) s)
    (hi : i < st) (hc : c < K.J)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩) :
    WP isa (K.stepHI hb st (CombForm.ofA C.p C.a) bAt) s fun t =>
      HInvI K C P tbl base T B hb st bAt s₀ (z + hDig B K.w st c i) (TCombCfg.hctr c i) t ∧ t.z = decide (c = 0) := by
  apply WP.of_syms
  unfold TCombCfg.stepHI
  have hJ8 := h.J8
  have hs10 := h.st10
  obtain hc8 : c < 256 := by omega_using [hc, hJ8]
  obtain e1 : TCombCfg.hctr (c + 1) i - 1 = TCombCfg.hctr c i := by unfold TCombCfg.hctr; omega_using []
  obtain dec : WP isa (.block [decCounter]) s fun u =>
      u.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) ∧ RegOnly [.r11] s u :=
    wp_decCounter (by unfold TCombCfg.hctr; omega_using []) I.r11 fun u up =>
      WP.block_nil ⟨by rw [up.gpr, e1], ⟨up.rest (by simp), up.mem⟩⟩
  refine WP.seq (WP.mono_syms dec fun u ⟨gu, ku⟩ syu => ?_)
  obtain iu : HCurveInputsI K C tbl base T B hb st bAt u :=
    h.keep I.inp hd ku.keep (by decide) (by rw [ku.mem]; exact Unch.refl _ _ _) syu
  obtain keepu : Rest powClob s₀ u := I.keep.trans (ku.keep.mono (by simp [powClob]))
  obtain unchu : Unch base (ladWx K.L (own K.L.M.n)) s₀.mem u.mem := by rw [ku.mem]; exact I.unch
  refine WP.seq (WP.mono_syms (hentryF_ok K h hC iu hi hc gu hd hw) fun v ⟨kv, ov, rv, lv, pv, zv⟩ syv => ?_)
  obtain gv : v.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kv.gpr .r11 (by decide), gu]
  obtain htop : TCombCfg.hctr (K.J - 1) (st - 1) < 2 ^ 32 := by
    unfold TCombCfg.hctr; omega_using [hJ8, hs10]
  obtain hv32 : TCombCfg.hctr c i < 2 ^ 32 := by unfold TCombCfg.hctr; omega_using [hc8, hi, hs10]
  refine WP.seq (WP.mono_syms (hfirst_ok K h.encRound h.encLast hv32 htop gv) fun w ⟨zw, kw⟩ syw => ?_)
  obtain kvw : Rest VG.Proof.Weierstrass.Arm.Mont.callClob u w :=
    kv.trans (kw.keep.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob]))
  obtain mw : w.mem = v.mem := kw.mem
  obtain ovw : Unch base (ladWx K.L (own K.L.M.n)) u.mem w.mem := by rw [mw]; exact ov
  obtain body : WP isa (.ite .eq (.block (copyPt K.L.M.n K.L.R K.Q)) (K.addFI (CombForm.ofA C.p C.a) true bAt)) w
      fun a => a.syms = w.syms →
      HInvI K C P tbl base T B hb st bAt s₀ (z + hDig B K.w st c i) (TCombCfg.hctr c i) a := by
    by_cases hf : TCombCfg.hctr c i = TCombCfg.hctr (K.J - 1) (st - 1)
    · apply WP.ite true (by change some w.z = some true; rw [zw, decide_eq_true hf])
      · intro _
        obtain sw : Scr w base 4096 := (iu.scr.of_rest kv (by decide)).of_rest kw.keep (by decide)
        obtain ⟨le, rxy, rxz, ryz, -, -, -, rq⟩ := h.layout.rq
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at le
        refine WP.mono_syms (copyPt_ok sw (n := K.L.M.n) (o := K.L.R) (a := K.Q)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
              exact ⟨le.2.2.2.1, le.2.2.2.2.1, le.2.2.2.2.2, le.1, le.2.1, le.2.2.1⟩)
          ⟨rxy, rxz, ryz⟩ rq)
          fun a ⟨ax, ay, az, ka, outs⟩ sya _ => ?_
        have Ua : Unch base [(K.L.R.x, 8 * K.L.M.n), (K.L.R.y, 8 * K.L.M.n), (K.L.R.z, 8 * K.L.M.n)]
            w.mem a.mem := Outs.unch outs
        obtain Ua' : Unch base (ladWx K.L (own K.L.M.n)) w.mem a.mem :=
          Ua.mono fun r hr => List.mem_append_left _ (mem_ladW_R r hr)
        obtain unchL : Unch base (ladWx K.L (own K.L.M.n)) u.mem a.mem :=
          (ovw.trans Ua').cover fun r hr => ⟨r, by
            simpa only [List.mem_append, or_self] using hr, Nat.le_refl _, Nat.le_refl _⟩
        obtain kua : Rest VG.Proof.Weierstrass.Arm.Mont.callClob u a :=
          kvw.trans (ka.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob]))
        rw [first hf, Int.zero_add]
        refine ⟨h.keep iu hd kua (by decide) unchL (by rw [sya, syw, syv]), ?_, ?_, ?_,
          keepu.trans (kua.mono clob_powClob),
          (unchu.trans unchL).cover fun r hr => ⟨r, by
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
        obtain Iu : HInvI K C P tbl base T B hb st bAt s₀ z (TCombCfg.hctr c i) u :=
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
        obtain zw : tmv C K.L.M.n base w K.Q.z = 1 := by
          show toM _ _ _ = _
          rw [mw]; exact zv
        exact WP.mono_syms (hsumI_ok K h hC Iu hd kvw ovw rw' lw pw (aff := true) (fun _ => zw) (by rw [syw, syv]))
          fun a ha sya _ => ha sya
  refine WP.seq (WP.mono_syms body fun a ha sya => ?_)
  obtain Ia := ha sya
  exact WP.mono_syms (hlast_ok hc8 Ia.r11) fun t ⟨zt, kt⟩ syt _ =>
    ⟨Ia.reg h hd (kt.keep.mono (by simp)) kt.mem (by rw [kt.keep.gpr .r11 (by decide)]; exact Ia.r11) syt, zt⟩

/-- `R = 2 R`: `Q = R`, then `R = R + Q`. -/
theorem dblHI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : HConfigI K C P tbl st hb bAt) (hC : Law C) {s₀ s : State} {base T : Addr} {B j : Nat} {z : Int}
    (I : HInvI K C P tbl base T B hb st bAt s₀ z j s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩) :
    WP isa (K.dblHI (CombForm.ofA C.p C.a) bAt) s fun t => HInvI K C P tbl base T B hb st bAt s₀ (2 * z) j t := by
  apply WP.of_syms
  unfold TCombCfg.dblHI
  obtain ⟨le, -, -, -, qxy, qxz, qyz, rq⟩ := h.layout.rq
  obtain ⟨-, hqy', hqz', -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at le
  have nowrap := I.inp.scr.nowrap
  refine WP.seq (WP.mono_syms (copyPt_ok I.inp.scr (n := K.L.M.n) (o := K.Q) (a := K.L.R)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact le)
    ⟨qxy, qxz, qyz⟩ (fun d hd e he => (rq e he d hd).symm)) fun u ⟨qx, qy, qz, ku, outs⟩ syu => ?_)
  have U : Unch base [(K.Q.x, 8 * K.L.M.n), (K.Q.y, 8 * K.L.M.n), (K.Q.z, 8 * K.L.M.n)] s.mem u.mem :=
    Outs.unch outs
  obtain ou : Unch base (ladWx K.L (own K.L.M.n)) s.mem u.mem := U.cover fun w hw' => by
    rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hw'
    exact h.layout.entry_cover w (by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases hw' with rfl | rfl | rfl
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inr (.inr (by rw [hqz']))))))
  obtain ru : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    apply U.wordsVal _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega_using [le, nowrap])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨rq x hx _ (by simp), rq x hx _ (by simp), rq x hx _ (by simp)⟩
  refine WP.mono_syms (hsumI_ok K h hC (z' := z) I hd (ku.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob,
    VG.Proof.Mont.Arm.clob])) ou ru ?_ ?_ (aff := false) (fun e => Bool.noConfusion e) syu) fun t ht syt _ => ?_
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
def HLoopI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st bAt : Nat) (s₀ : State) (i : Nat) (z₀ : Int) (jc : Nat) (s : State) : Prop :=
  (i = st - 1 ∧ jc = K.J ∧ z₀ = 0 ∧ HPreI K C tbl base T B hb st bAt s₀ (TCombCfg.hctr jc i) s) ∨
  ((i = st - 1 → jc < K.J) ∧
    HInvI K C P tbl base T B hb st bAt s₀ (z₀ + hPartT B K.w st K.J i jc) (TCombCfg.hctr jc i) s)

/-- A round's combs from the last down: their digits added to `R`. -/
theorem roundLoopI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : HConfigI K C P tbl st hb bAt) (hw : 16 * K.L.M.n * K.H * 4194304 % 4294967296 = 0) (hC : Law C) {s₀ : State} {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hi : i < st) {z₀ : Int} {s : State} (I : HLoopI K C P tbl base T B hb st bAt s₀ i z₀ K.J s) :
    WP isa (.loop (K.stepHI hb st (CombForm.ofA C.p C.a) bAt) .ne) s fun t =>
      HInvI K C P tbl base T B hb st bAt s₀ (z₀ + hRound B K.w st K.J i) (TCombCfg.hctr 0 i) t := by
  have hJ2 := h.J2
  have hJ8 := h.J8
  refine countLoop_ok (Inv := HLoopI K C P tbl base T B hb st bAt s₀ i z₀) (fun j t h1 h2 L => ?_) (fun t L => ?_)
    (by omega_using [hJ2]) I
  · obtain e : TCombCfg.hctr (j - 1 + 1) i = TCombCfg.hctr j i := by rw [Nat.sub_add_cancel h1]
    obtain eP : z₀ + hPartT B K.w st K.J i j + hDig B K.w st (j - 1) i =
        z₀ + hPartT B K.w st K.J i (j - 1) := by
      rw [hPartT_step h1 h2]; omega_using []
    obtain hne : i = st - 1 → j - 1 < K.J := fun _ => by omega_using [h1, h2]
    rcases L with ⟨ei, ej, ez, Pt⟩ | ⟨hlt, It⟩
    · refine WP.mono (stepHI_ok K h hw hC (B := B) (s₀ := s₀) (i := i) (z := z₀ + hPartT B K.w st K.J i j)
        (c := j - 1) (by rw [e]; exact Pt)
        (fun _ => by rw [ej, hPartT_top, ez, Int.add_zero])
        (fun hf => absurd (by rw [ei, ej]) hf) hi (by omega_using [h1, h2]) hd)
        fun t' ⟨I', z'⟩ => ⟨.inr ⟨hne, by rw [eP] at I'; exact I'⟩, z'⟩
    · refine WP.mono (stepHI_ok K h hw hC (B := B) (s₀ := s₀) (i := i) (z := z₀ + hPartT B K.w st K.J i j)
        (c := j - 1) (by rw [e]; exact It.pre)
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
(`HLoopI` at comb `J`), and after round `0`, `R = [hHi 0]P` and `r11 = 0`. -/
def HRoundsI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st bAt : Nat) (s₀ : State) (k : Nat) (s : State) : Prop :=
  if k = 0 then HInvI K C P tbl base T B hb st bAt s₀ (hHi B K.w st K.J 0) 0 s
  else HLoopI K C P tbl base T B hb st bAt s₀ (k - 1) (2 * hHi B K.w st K.J k) K.J s

/-- Round `k - 1`, and the doubling and counter for the next. -/
theorem roundHI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : HConfigI K C P tbl st hb bAt) (hw : 16 * K.L.M.n * K.H * 4194304 % 4294967296 = 0) (hC : Law C) {s₀ : State} {base T : Addr} {B k : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (h1 : 1 ≤ k) (h2 : k ≤ st) {s : State} (I : HRoundsI K C P tbl base T B hb st bAt s₀ k s) :
    WP isa (K.roundHI hb st (CombForm.ofA C.p C.a) bAt) s fun t =>
      HRoundsI K C P tbl base T B hb st bAt s₀ (k - 1) t ∧ t.z = decide (k - 1 = 0) := by
  apply WP.of_syms
  unfold TCombCfg.roundHI
  have hs10 := h.st10
  have hJ8 := h.J8
  have hJ2 := h.J2
  rw [HRoundsI, ite_eq_right (by omega_using [h1])] at I
  refine WP.seq (WP.mono_syms (roundLoopI_ok K h hw hC hd (i := k - 1) (by omega_using [h1, h2]) I)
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
      rw [HRoundsI, ite_eq_left hk]
      rw [hk, show TCombCfg.hctr 0 0 = 0 from rfl] at I₂
      exact I₂
    · intro e; cases e
  · apply WP.ite false (by
      change some s₂.z = some false
      rw [z₂, decide_eq_false (by unfold TCombCfg.hctr; omega_using [hk])])
    · intro e; cases e
    · intro _
      refine WP.seq (WP.mono_syms (dblHI_ok K h hC I₂ hd) fun s₃ I₃ sy₃ => ?_)
      refine WP.mono_syms (nextRound_ok K (i := k - 1) (by omega_using [hk]) (by omega_using [h2, hs10]) hJ8
        (by omega_using [hJ2]) h.encJ I₃.r11) fun t ⟨gt, zt, kt⟩ syt _ => ⟨?_, ?_⟩
      · rw [HRoundsI, ite_eq_right hk]
        refine .inr ⟨fun e => by omega_using [e, h1, h2, hk], ?_⟩
        rw [hPartT_top, Int.add_zero]
        exact I₃.reg h hd (kt.keep.mono (by simp)) kt.mem gt syt
      · rw [zt, decide_eq_false hk]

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

/-- The signed comb with the addition inlined: `R = [hHi 0]P` from the
`w st J` bits of `B` at `hb`, reduced, with only the registers of `powClob`,
`bAt` (`b`, for `a = -3`) and the ladder's writes changed. -/
theorem combHI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : HConfigI K C P tbl st hb bAt) (hw : 16 * K.L.M.n * K.H * 4194304 % 4294967296 = 0) (hC : Law C) {s : State} {base T : Addr} {B : Nat}
    (hs : Scr s base 4096) (hf : Far s base 8192) (hM : ModOkW K.L.M 4096 C.p s.mem base)
    (ht : TableMem s T (tableWords K C tbl)) (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p) :
    WP isa (K.combHI hb st (CombForm.ofA C.p C.a) bAt bm) s fun t =>
      Rest powClob s t ∧ Unch base ((bAt, 8 * K.L.M.n) :: ladWx K.L (own K.L.M.n)) s.mem t.mem ∧
      ModOkW K.L.M 4096 C.p t.mem base ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (zmul (hHi B K.w st K.J 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combHI
  have hown := h.layout.wk.le
  have nowrap := hs.nowrap
  have hlo := h.bitsLow
  have hend := h.bitsEnd
  obtain hbL := h.bLe
  obtain ⟨lo, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨-, -, -, -, -, -, -, z, a, b⟩ := lo
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt h.modulus.m_lt)
  -- For `a = -3`, `b` to `bAt`; `r11 = J + 2²² (st - 1)`.
  obtain setup : WP isa (.block (K.formSetupI (CombForm.ofA C.p C.a) bAt bm ++
      [.mov .r11 (.imm (BitVec.ofNat 32 (4194304 * (st - 1)))),
      .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J))])) s fun u' =>
      Rest [.r4, .r11] s u' ∧ Outside base bAt (8 * K.L.M.n) s.mem u'.mem ∧
      (CombForm.ofA C.p C.a = .m3 → wordsVal u'.mem base bAt K.L.M.n = bm) ∧
      (CombForm.ofA C.p C.a ≠ .m3 → u'.mem = s.mem) ∧
      u'.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr K.J (st - 1)) :=
    VG.Proof.X25519.Arm.WP.append (formSetupI_ok K hs _ (by omega_using [hbL, hown]) bmlt)
      fun u ⟨ku, ob, bv, bm'⟩ =>
    wp_mov (op2_imm h.encRound) fun u₁ uu₁ => wp_dp (op2_imm h.encJ) fun u' uu => WP.block_nil
      ⟨(ku.mono (by simp)).trans ((uu₁.rest (by simp)).trans (uu.rest (by simp))),
        by rw [uu.mem, uu₁.mem]; exact ob,
        fun e => by rw [uu.mem, uu₁.mem]; exact bv e,
        fun e => by rw [uu.mem, uu₁.mem]; exact bm' e,
        by rw [uu.gpr, dpVal, uu₁.gpr, ← BitVec.ofNat_add, TCombCfg.hctr, Nat.add_comm]⟩
  refine WP.seq (WP.mono_syms setup fun u' ⟨ku', ob, bv, bm', gu'⟩ syu' => ?_)
  obtain ou' : Unch base [(bAt, 8 * K.L.M.n)] s.mem u'.mem := ob.unch
  obtain apB : ∀ x, (bAt + 8 * K.L.M.n ≤ x ∨ x + 8 * K.L.M.n ≤ bAt) →
      ∀ w ∈ [(bAt, 8 * K.L.M.n)], x + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x := by
    intro x hx w hw'
    rw [List.mem_singleton] at hw'
    subst hw'
    exact hx.symm
  obtain iu : HCurveInputsI K C tbl base T B hb st bAt u' := by
    obtain frame : Frame [⟨base, 4096⟩] s.mem u'.mem := outside_frame
      (ou'.outside (o := 0) (n := 4096) (fun w hw' => by
        rw [List.mem_singleton] at hw'; subst hw'; dsimp only; omega_using [hbL, hown])) (Nat.le_refl _)
    refine ⟨hs.of_rest ku' (by decide), hf.of_rest ku',
      ⟨hM.n0, hM.mo, hM.tmp, hM.sep, by
        rw [ou'.wordsVal (apB _ h.bMo) (by have := hM.mo; omega_using [this, nowrap])]; exact hM.val,
        hM.inv, hM.red⟩,
      ht.of_frame (by rw [ku'.rd, ku'.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd),
      by rw [syu']; exact sym, ?_, ?_, ?_, ?_⟩
    · rw [ou'.wordsVal (apB _ h.bZero) (by omega_using [z, hown]), zero]
    · intro q hq
      rw [ou'.byte (fun w hw' => by
          rw [List.mem_singleton] at hw'; subst hw'; dsimp only
          exact .inr (by omega_using [hbL, hown, hlo])) (by omega_using [hend, hq]), bits q hq]
    · rw [ou'.wordsVal (apB _ (h.bSlots _ (ladR_slots K.L _ (by simp [ladR, ladRo])))) (by omega_using [a, hown]),
        coeffA]
    · by_cases hf3 : CombForm.ofA C.p C.a = .m3
      · rw [hf3]
        show wordsVal u'.mem base bAt K.L.M.n = C.b * 2 ^ (64 * K.L.M.n) % C.p
        rw [bv hf3, hbm]
      · obtain ⟨e1, e2⟩ := formSI_b3_ne K hf3 bAt C.b
        rw [e1, e2, bm' hf3, coeffB]
  obtain I₀ : HRoundsI K C P tbl base T B hb st bAt u' st u' := by
    rw [HRoundsI, ite_eq_right (by have := h.st1; omega_using [this])]
    exact .inl ⟨rfl, rfl, by rw [hHi_top, Int.mul_zero],
      ⟨iu, gu', Rest.refl _ _, Unch.refl _ _ _⟩⟩
  exact WP.mono (countLoop_ok (Inv := HRoundsI K C P tbl base T B hb st bAt u')
    (fun k t h1 h2 I => roundHI_ok K h hw hC hd h1 h2 I) (fun t I => I) h.st1 I₀) fun t I _ => by
    rw [HRoundsI, ite_eq_left rfl] at I
    exact ⟨(ku'.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans I.keep,
      (ou'.trans I.unch).cover fun w hw' =>
        ⟨w, by simpa only [List.singleton_append] using hw', Nat.le_refl _, Nat.le_refl _⟩,
      I.inp.mod, I.lt, I.rep⟩

end VG.Proof.Weierstrass.Arm.TCombHI
