module

public import VerifiedGarbage.Impl.Weierstrass.X86.TCombH
public import VerifiedGarbage.Proof.Weierstrass.X86.TComb
public import VerifiedGarbage.Proof.Weierstrass.Hamburg
public import VerifiedGarbage.Proof.Weierstrass.CombForm
import VerifiedGarbage.Proof.Weierstrass.X86.TCombDigit
import VerifiedGarbage.Proof.Weierstrass.X86.TCombOne
import VerifiedGarbage.Proof.Weierstrass.X86.Loop
import VerifiedGarbage.Proof.Weierstrass.X86.Copy
import VerifiedGarbage.Proof.Weierstrass.CombFrame
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Weierstrass.Unch
import VerifiedGarbage.Proof.Weierstrass.X86.Rcb3

/-!
# Hamburg's signed comb on x86 (32-bit)

`TCombCfg.combH` (`Impl/Weierstrass/X86/TCombH.lean`): from the bits of `B`,
`A = [hHi B w s nc 0]P` (`combH_ok`), the sum of the rounds that
`Proof/Weierstrass/Hamburg.lean` shows to be `[k]G` for `B = k + c₀` and
`2P = G`. The counter `esi = c + 2²² i` gives comb `c` of round `i`: its
bits (`hwin_ok`), its digit's entry and sign (`hdigit_ok`, `hsignMask_ok`),
and the row of its table (the selection's product, modulo `2³²`). The
signed entry (`hentry_ok`) is copied to `A` for the first comb, else added
(`addH_ok`); the invariant of the rounds is `HInv`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.TCombH

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Mont VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass
open VG.Proof.Mont.X86 VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.X86
open Spec.Weierstrass

/-! ## The counter -/

/-- The comb of the counter `esi = c + 2²² i`. -/
theorem hctr_and {c i : Nat} (hc : c < 256) :
    BitVec.ofNat 32 (TCombCfg.hctr c i) &&& (255 : BitVec 32) = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (255 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, TCombCfg.hctr]
  omega_using [hc]

/-- The round of the counter `esi = c + 2²² i`. -/
theorem hctr_shr {c i : Nat} (hc : c < 256) (hi : i < 1024) :
    BitVec.ofNat 32 (TCombCfg.hctr c i) >>> 22 = BitVec.ofNat 32 i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    show (2 : Nat) ^ 22 = 4194304 from rfl, TCombCfg.hctr]
  omega_using [hc, hi]

/-- The row of the counter `esi = c + 2²² i` in a table of rows of `m` bytes,
for `2³²` dividing `2²² m`: comb `c`'s. -/
theorem hctr_row {m c i : Nat} (hm : m * 4194304 % 4294967296 = 0) :
    TCombCfg.hctr c i * m % 2 ^ 32 = c * m % 2 ^ 32 := by
  rw [TCombCfg.hctr, Nat.add_mul, Nat.mul_comm 4194304 i, Nat.mul_assoc, Nat.add_mod,
    Nat.mul_mod i, show (4194304 * m) % 2 ^ 32 = 0 by rw [Nat.mul_comm]; exact hm, Nat.mul_zero,
    Nat.zero_mod, Nat.add_zero, Nat.mod_mod]

/-- The row `selSetupR` takes from the counter `esi = c + 2²² i`, for `c < 256`: comb `c`'s,
from its low byte when `rowR`, else for rows of `m` bytes with `2³²` dividing `2²² m`. -/
theorem hctr_rowR {K : TCombCfg} {c i : Nat} (hc : c < 256)
    (hm : K.rowR = true ∨ K.tblBytes * 4194304 % 4294967296 = 0) :
    (if K.rowR then TCombCfg.hctr c i % 256 else TCombCfg.hctr c i) * K.tblBytes % 2 ^ 32 =
      c * K.tblBytes % 2 ^ 32 := by
  cases hR : K.rowR
  · simp only [hR, Bool.false_eq_true, false_or, ↓reduceIte] at hm ⊢
    exact hctr_row hm
  · simp only [↓reduceIte]
    rw [TCombCfg.hctr, show c + 4194304 * i = c + 256 * (16384 * i) by omega_using [],
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

/-- `ZF` of a comparison of two numbers below `2³²`: whether they are equal. -/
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

/-! ## The digits -/

/-- `ecx = edi + w s c + i`, for `esi = c + 2²² i`. -/
theorem hwin_ok (K : TCombCfg) (s : State) {st c i : Nat} (hws : K.w * st < 2 ^ 32) (hc : c < 256)
    (hi : i < 1024) (gc : s.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i)) :
    WP isa (.block (K.hwin st)) s fun t =>
      t.gpr .ecx = s.gpr .edi + BitVec.ofNat 32 (K.w * st * c + i) ∧ CKeeps [.eax, .ecx, .edx] s t := by
  crun [TCombCfg.hwin, gc]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · rw [hctr_and hc, hctr_shr hc hi, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_arith : c < 2 ^ 32), Nat.mod_eq_of_lt hws, BitVec.add_comm _ (s.gpr .edi),
      ← BitVec.ofNat_add, Nat.mul_comm c]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags,
      hr.1, hr.2.1, hr.2.2, ite_false]

/-- `eax = Σ_{j<k} 2^j v (d + j s)` from the bytes `v (d + j s)` at `ecx + d + j s`. -/
theorem hhorner_ok {v : Nat → Nat} (hv : ∀ i, v i ≤ 1) (st : Nat) :
    ∀ (k d : Nat) {s : State}, k < 32 →
      (∀ j < k, InRegions (s.rd ++ s.wr) (s.ea (winByte (d + j * st))) 1 ∧
        s.mem (s.ea (winByte (d + j * st))) = BitVec.ofNat 8 (v (d + j * st))) →
      WP isa (.block (TCombCfg.hhorner st d k)) s fun t =>
        t.gpr .eax = BitVec.ofNat 32 (hornerS v st d k) ∧ CKeeps [.eax, .edx] s t
  | 0, d, s, _, _ => by
    apply WP.of_runBlock
    simp only [TCombCfg.hhorner, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc,
      Option.map_some, RegUpd.gpr_setReg_self, Option.some.injEq, exists_eq_left']
    refine ⟨by rfl, fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact RegUpd.gpr_setReg_of_ne s _ hr.1
  | k + 1, d, s, hk, hb => by
    rw [TCombCfg.hhorner, WP.block_append_iff]
    refine WP.mono (hhorner_ok hv st k (d + st) (by omega_arith) fun j hj => by
      rw [show d + st + j * st = d + (j + 1) * st by rw [Nat.succ_mul]; omega_arith]
      exact hb (j + 1) (by omega_arith)) fun s₁ ⟨e₁, k₁⟩ => ?_
    obtain ⟨hr, hm⟩ := hb 0 (by omega_arith)
    rw [Nat.zero_mul, Nat.add_zero] at hr hm
    have hcx : s₁.gpr .ecx = s.gpr .ecx := k₁.1 .ecx (by decide)
    simp only [State.ea, winByte] at hr hm
    have hlt := hornerS_lt hv st (d + st) k
    have hk2 : 2 ^ k < 2 ^ 31 := Nat.pow_lt_pow_right (by decide) (by omega_arith)
    crun [hcx, k₁.2.1, k₁.2.2.1, k₁.2.2.2, hr, hm, e₁]
    refine ⟨?_, ⟨fun r hr' => ?_, k₁.2.1, k₁.2.2.1, k₁.2.2.2⟩⟩
    · apply BitVec.eq_of_toNat_eq
      have := hv d
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth, hornerS]
      rw [Nat.mod_eq_of_lt (by omega_arith : v d % 2 ^ 8 < 2 ^ 32), Nat.mod_eq_of_lt (by omega_arith : v d < 2 ^ 8),
        Nat.mod_eq_of_lt (by omega_arith : hornerS v st (d + st) k < 2 ^ 32)]
      omega_arith
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr'.1, hr'.2, ite_false]
      exact k₁.1 r (by simpa using hr')

private theorem hidx_fact : ∀ w < 9, 2 ≤ w → ∀ l < 2 ^ (w - 1), ∀ b < 2,
    (BitVec.ofNat 32 l ^^^ (((BitVec.ofNat 8 b).setWidth 32 - BitVec.ofNat 32 1) >>> (33 - w))) +
      BitVec.ofNat 32 1 = BitVec.ofNat 32 ((if b = 1 then l else 2 ^ (w - 1) - 1 - l) + 1) := by
  decide +kernel

/-- Bit `w s c + i + (w - 1) s` of `B` is comb `c`'s top tooth in round `i`. -/
private theorem top_index (w st c i : Nat) :
    i + (w - 1) * st + w * st * c = c * w * st + i + (w - 1) * st := by
  rw [mul3 c w st]; omega_arith

/-- Comb `c`'s teeth, for `c < J`, lie in the `w s J` bits. -/
private theorem teeth_lt {w st c i J : Nat} (hw : 1 ≤ w) (hi : i < st) (hc : c < J) :
    i + (w - 1) * st + w * st * c < w * st * J ∧ w * st * c + w * st ≤ w * st * J := by
  have e1 : (w - 1) * st + st = w * st := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hw]
  have e2 : w * st * c + w * st = w * st * (c + 1) := by rw [Nat.mul_succ]
  have e3 : w * st * (c + 1) ≤ w * st * J := Nat.mul_le_mul_left _ hc
  omega_using [e1, e2, e3, hi]

/-- The entry, from 1, of comb `c` in round `i` (`esi = c + 2²² i`) into
`ebx`: `hIdx + 1`. -/
theorem hdigit_ok (K : TCombCfg) {s : State} {dd : Nat} {base : Addr} {size : Nat} (hs : Scr s base size dd)
    {B st i c nc : Nat} (hw1 : 2 ≤ K.w) (hw : K.w < 9) (hws : K.w * st < 2 ^ 32)
    (hi : i < st) (hc : c < nc) (hN : K.bits + K.w * st * nc ≤ size) (hc8 : c < 256) (hi10 : i < 1024)
    (gc : s.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (hbits : ∀ q < K.w * st * nc, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hdigit st)) s fun t =>
      t.gpr .ebx = BitVec.ofNat 32 (hIdx B K.w st c i + 1) ∧ CKeeps [.eax, .ecx, .edx, .ebx] s t := by
  have hn := hs.nowrap
  obtain ⟨htq, hcl⟩ := teeth_lt (w := K.w) (J := nc) (by omega_arith) hi hc
  rw [TCombCfg.hdigit, List.append_assoc, WP.block_append_iff]
  refine WP.mono (hwin_ok K s hws hc8 hi10 gc) fun a ⟨a1, ka⟩ => ?_
  obtain a1' : a.gpr .ecx = a.gpr .edi + BitVec.ofNat 32 (K.w * st * c + i) := by
    rw [ka.1 .edi (by decide)]; exact a1
  obtain ha := hs.of_keeps ka.keeps (by decide)
  have hv : ∀ q, (fun q => hBitN B (q - K.bits + (K.w * st * c + i))) q ≤ 1 := fun _ => hBitN_le _ _
  have hjb : ∀ j < K.w - 1, i + j * st < K.w * st := fun j hj => by
    have := Nat.mul_le_mul_right st (show j + 1 ≤ K.w - 1 by omega_arith)
    have e : (K.w - 1) * st + st = K.w * st := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega_arith : 1 ≤ K.w)]
    rw [Nat.add_one_mul] at this; omega_using [this, e, hi]
  rw [WP.block_append_iff]
  refine WP.mono (hhorner_ok hv st (K.w - 1) K.bits (s := a) (by omega_arith) fun j hj => ?_)
    fun b ⟨b2, kb⟩ => ?_
  · have hj' := hjb j hj
    have he : a.ea (winByte (K.bits + j * st)) = off base (K.bits + (i + j * st + K.w * st * c)) := by
      rw [ea_winByte ha a1' (by omega_arith)]
      exact congrArg (off base) (by omega_arith)
    refine ⟨by rw [he]; exact ⟨_, List.mem_append_right _ (ka.2.2.2 ▸ hs.wr), Scr.contains hs.nowrap (by omega_arith)⟩, ?_⟩
    rw [he, ka.2.1, hbits _ (by omega_arith),
      show K.bits + j * st - K.bits + (K.w * st * c + i) = i + j * st + K.w * st * c by omega_arith, hBitN]
    cases B.testBit (i + j * st + K.w * st * c) <;> rfl
  · have hlow : hornerS (fun q => hBitN B (q - K.bits + (K.w * st * c + i))) st K.bits (K.w - 1) =
        hLow B K.w st c i := by
      unfold hLow
      refine hornerS_congr fun j _ => ?_
      show hBitN B _ = hBitN B _
      rw [mul3 c K.w st]
      congr 1
      omega_arith
    rw [hlow] at b2
    have hl := hLow_lt B K.w st c i
    have hb' := ha.of_keeps kb.keeps (by decide)
    have b1 : b.gpr .ecx = b.gpr .edi + BitVec.ofNat 32 (K.w * st * c + i) := by
      rw [kb.1 .ecx (by decide), kb.1 .edi (by decide)]; exact a1'
    have hq : K.bits + (K.w - 1) * st + (K.w * st * c + i) < size := by omega_arith
    have hea : b.ea (winByte (K.bits + (K.w - 1) * st)) =
        off base (K.bits + (i + (K.w - 1) * st + K.w * st * c)) := by
      rw [ea_winByte hb' b1 hq]
      exact congrArg (off base) (by omega_arith)
    have hr : InRegions (b.rd ++ b.wr) (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) 1 :=
      ⟨_, List.mem_append_right _ (kb.2.2.2 ▸ ka.2.2.2 ▸ hs.wr), Scr.contains hs.nowrap (by omega_arith)⟩
    have hm : b.mem (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) =
        BitVec.ofNat 8 (if hTop B K.w st c i then 1 else 0) := by
      rw [kb.2.1, ka.2.1, hbits _ htq, top_index, hTop]
      cases B.testBit (c * K.w * st + i + (K.w - 1) * st) <;> rfl
    have hsh1 : 1 ≤ 33 - K.w := by omega_arith
    have hsh2 : 33 - K.w ≤ 31 := by omega_arith
    apply WP.of_runBlock
    set_option linter.unusedSimpArgs false in
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, execShift, State.load8, hea, hr,
      hm, b2, hsh1, hsh2, and_self, ite_true, Option.map_some, Option.bind_some, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
      RegUpd.gpr_setFlags, reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left',
      RegUpd.mem_arithFlags, RegUpd.rd_arithFlags, RegUpd.wr_arithFlags, RegUpd.mem_setReg, RegUpd.rd_setReg,
      RegUpd.wr_setReg, RegUpd.mem_setFlags, RegUpd.rd_setFlags, RegUpd.wr_setFlags]
    refine ⟨?_, fun r hr' => ?_, kb.2.1.trans ka.2.1, kb.2.2.1.trans ka.2.2.1, kb.2.2.2.trans ka.2.2.2⟩
    · have hf := hidx_fact K.w hw hw1 (hLow B K.w st c i) hl (if hTop B K.w st c i then 1 else 0)
        (by split <;> decide)
      have hidx : (if (if hTop B K.w st c i = true then 1 else 0) = 1 then hLow B K.w st c i
          else 2 ^ (K.w - 1) - 1 - hLow B K.w st c i) = hIdx B K.w st c i := by
        unfold hIdx; split <;> simp_all
      rw [hidx] at hf
      exact hf
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, hr'.1, hr'.2.1, hr'.2.2.1,
        hr'.2.2.2, ite_false]
      exact (kb.1 r (by simp [hr'.1, hr'.2.2.1])).trans (ka.1 r (by simp [hr'.1, hr'.2.1, hr'.2.2.1]))

/-- `ecx` all ones if the top tooth of comb `c` in round `i` (`esi = c + 2²² i`) is clear. -/
theorem hsignMask_ok (K : TCombCfg) {s : State} {dd : Nat} {base : Addr} {size : Nat} (hs : Scr s base size dd)
    {B st i c nc : Nat} (hw1 : 1 ≤ K.w) (hws : K.w * st < 2 ^ 32)
    (hi : i < st) (hc : c < nc) (hN : K.bits + K.w * st * nc ≤ size) (hc8 : c < 256) (hi10 : i < 1024)
    (gc : s.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (hbits : ∀ q < K.w * st * nc, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hsignMask st)) s fun t =>
      t.gpr .ecx = bmask (!hTop B K.w st c i) ∧ CKeeps [.eax, .ecx, .edx] s t := by
  have hn := hs.nowrap
  obtain ⟨htq, -⟩ := teeth_lt (w := K.w) (J := nc) hw1 hi hc
  rw [TCombCfg.hsignMask, WP.block_append_iff]
  refine WP.mono (hwin_ok K s hws hc8 hi10 gc) fun a ⟨a1, ka⟩ => ?_
  have a1' : a.gpr .ecx = a.gpr .edi + BitVec.ofNat 32 (K.w * st * c + i) := by
    rw [ka.1 .edi (by decide)]; exact a1
  have hea : a.ea (winByte (K.bits + (K.w - 1) * st)) =
      off base (K.bits + (i + (K.w - 1) * st + K.w * st * c)) := by
    rw [ea_winByte (hs.of_keeps ka.keeps (by decide)) a1' (by omega_arith)]
    exact congrArg (off base) (by omega_arith)
  have hr : InRegions (a.rd ++ a.wr) (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) 1 :=
    ⟨_, List.mem_append_right _ (ka.2.2.2 ▸ hs.wr), Scr.contains hs.nowrap (by omega_arith)⟩
  have hm : a.mem (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) =
      if hTop B K.w st c i then 1 else 0 := by
    rw [ka.2.1, hbits _ htq, top_index, hTop]
  apply WP.of_runBlock
  set_option linter.unusedSimpArgs false in
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, State.load8, hea, hr,
    hm, ite_true, Option.map_some, Option.bind_some, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
    reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr' => ?_, ka.2.1, ka.2.2.1, ka.2.2.2⟩
  · cases hTop B K.w st c i <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr'.1, hr'.2.1, ite_false]
    exact ka.1 r (by simp [hr'.1, hr'.2.1, hr'.2.2])

/-! ## The configuration -/

/-- The signed comb's layout: the comb's (`TCombLay`), its `J` the `st nc`
combs of all rounds, its table of bits the `w st nc` bits of `B`, at most
1023 rounds of at most 255 combs of at least two teeth, and rows of tables
that `2²²` times are a multiple of `2³²` unless they are selected from the counter's low byte
(`rowR`). -/
structure HLay (K : TCombCfg) (size st nc : Nat) : Prop where
  lay : TCombLay K size
  J : K.J = st * nc
  kbytes : K.kbytes = K.w * st * nc
  w2 : 2 ≤ K.w
  st1 : 1 ≤ st
  st10 : st ≤ 1023
  nc1 : 1 ≤ nc
  nc8 : nc < 256
  rowWrap : K.rowR = true ∨ K.tblBytes * 4194304 % 4294967296 = 0

/-- What the signed comb needs of its tables `tbl` (affine points, whose
Montgomery forms `tcombWords` are in memory) and of `P`: Hamburg's (`HambOk`),
`R mod p` one, and the field's functions. -/
structure HVals (K : TCombCfg) (C : Curve) (P : Point C) (st nc : Nat) (tbl : List (List (Nat × Nat))) :
    Prop where
  hamb : HambOk C P nc K.w st tbl
  unit : UnitMod C.p (2 ^ (64 * K.M.n))
  one_lt : K.one < C.p
  one : toM C.p (2 ^ (64 * K.M.n)) K.one = 1
  fn : K.F.k = K.M.n ∧ K.F.m = C.p ∧ Mont.FnOk K.F

/-! ## The signed entry -/

/-- `E` represents `[z']P`, reduced, and only `E`, `-y` and the temporary
area changed: after an entry, or `E = A`. -/
structure EPost (K : TCombCfg) (C : Curve) (P : Point C) (base : Addr) (size : Nat) (z' : Int)
    (s s' : State) : Prop where
  scr : Scr s' base size (Mont.mulDepth K.F)
  keep : KeepRegs (clob) s s'
  unch : Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n),
    (K.neg, 8 * K.M.n), (K.M.tmp, 8 * K.M.n), (K.wk, 64 * K.M.n), Mont.outW] s.mem s'.mem
  lt : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s'.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s' K.E.x) (tmv C K.M.n base s' K.E.y) (tmv C K.M.n base s' K.E.z)
    (zmul z' P)

/-- What a signed entry needs of the layout: `TCombLay`'s facts about the
slots, the table of bits and the table pointer's word, without where the
pointer is among the slots. -/
structure ELay (K : TCombCfg) (size : Nat) : Prop where
  comb : CombLay K.toComb size
  sz : size = 8192
  wsl : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.wk
  wmo : K.M.mo + 8 * K.M.n ≤ K.wk
  wtmp : K.M.tmp + 8 * K.M.n ≤ K.wk
  wk_bits : K.bits + K.kbytes + 4 * K.zw ≤ K.wk ∨ K.wk + 64 * K.M.n ≤ K.bits
  ptr_le : K.ptr + 4 ≤ size
  w : 1 ≤ K.w ∧ K.w < 9
  bits : K.bits + K.kbytes + 4 * K.zw ≤ size
  bits_w : ∀ w ∈ combW K.toComb, K.bits + K.kbytes + 4 * K.zw ≤ w.1 ∨ w.1 + w.2 ≤ K.bits
  n : 1 ≤ K.M.n ∧ K.M.n ≤ 12
  exy : K.E.y = K.E.x + 8 * K.M.n
  tbl : K.tblBytes < 2 ^ 31

theorem _root_.VG.Proof.Weierstrass.X86.TCombLay.elay {K : TCombCfg} {size : Nat} (hL : TCombLay K size) : ELay K size :=
  ⟨hL.comb, hL.sz, hL.wsl, hL.wmo, hL.wtmp, hL.wk_bits, hL.ptr_le, hL.w, hL.bits, hL.bits_w, hL.n, hL.exy, hL.tbl⟩

theorem ELay.wkOk {K : TCombCfg} {size m : Nat} (hL : ELay K size)
    (hF : K.F.k = K.M.n ∧ K.F.m = m ∧ Mont.FnOk K.F) : WkOk K.F K.M m size K.wk (· ∈ combSlots K.toComb) where
  fn := hF.2.2
  k := hF.1
  fm := hF.2.1
  size := hL.sz
  own := rfl
  sl := hL.wsl
  mo := hL.wmo
  tmp := hL.wtmp

/-- The signed entry of comb `c` in round `i` (`esi = c + 2²² i`) of `nc`
tables read `st` bits apart, whose row is `c`'s (`hrow`): selected from its
table, and negated for a clear top tooth, which is `[z']P` (`hQ`). -/
theorem hentryT_ok {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size B st nc i c : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hL : ELay K size) (hw2 : 2 ≤ K.w) (hkb : K.w * st * nc ≤ K.kbytes)
    (hst10 : st ≤ 1023) (hnc8 : nc < 256) (hC : Law C) (htlen : tbl.length = nc)
    (hlenH : ∀ c < nc, (tbl.getD c []).length = 2 ^ (K.w - 1))
    (hlt : ∀ c < nc, ∀ m < 2 ^ (K.w - 1), (combAt tbl c m).1 < C.p ∧ (combAt tbl c m).2 < C.p)
    (hunit : UnitMod C.p (2 ^ (64 * K.M.n))) (hone_lt : K.one < C.p)
    (hone : toM C.p (2 ^ (64 * K.M.n)) K.one = 1) (hfn : K.F.k = K.M.n ∧ K.F.m = C.p ∧ Mont.FnOk K.F)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size (Mont.mulDepth K.F))
    (hM : ModOkW K.M size C.p s.mem base) (hi : i < st) (hc : c < nc)
    (hx : s.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (hrow : (if K.rowR then TCombCfg.hctr c i % 256 else TCombCfg.hctr c i) * K.tblBytes % 2 ^ 32 =
      c * K.tblBytes % 2 ^ 32)
    (hbits : ∀ t < K.kbytes, s.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hTs : (s.mem.readW (off base K.ptr) 32).setWidth 64 = T)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hout : ∀ q < (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl).length, ∀ b < 8,
      size ≤ ofs base (T + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 b)) {z' : Int}
    (hQ : zmul z' P = if hTop B K.w st c i then ptN C (combAt tbl c (hIdx B K.w st c i))
      else negPt (ptN C (combAt tbl c (hIdx B K.w st c i))))
    (hstk : K.selFn = true →
      Region.Disjoint ⟨T, 8 * (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl).length⟩ (below (s.gpr .esp) 4)) :
    WP isa (K.hentry st) s fun s' => EPost K C P base size z' s s' ∧
      tmv C K.M.n base s' K.E.z = 1 := by
  have hn := hs.nowrap
  have hsz := hL.sz
  have hw := hL.w
  have hnn := hL.n
  have hbits' := hL.bits
  have hc8 : c < 256 := by omega_arith
  have hi10 : i < 1024 := by omega_arith
  have hHle : K.H ≤ 128 := by
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by omega_using [hw]))
      (by decide)
  have hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have htmp : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.M.tmp ∨ K.M.tmp + 8 * K.M.n ≤ x :=
    fun x hx => hL.comb.lay.tmp x hx
  have hmo : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.M.mo ∨ K.M.mo + 8 * K.M.n ≤ x :=
    fun x hx => hL.comb.lay.mo x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have ap : ∀ {x y : Nat}, x ∈ combWs K.toComb → y ∈ combWs K.toComb → x ≠ y →
      x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := fun hx hy h => hL.comb.apart₂ hx hy h
  have hexy := hL.exy
  have hEx := hle K.E.x (by tcomb_mem)
  have hEy := hle K.E.y (by tcomb_mem)
  have hEz := hle K.E.z (by tcomb_mem)
  have hneg := hle K.neg (by tcomb_mem)
  have hzl := hle K.zero (by tcomb_mem)
  have hbN : K.bits + K.w * st * nc ≤ size := by omega_using [hbits', hkb]
  have hbitsN : ∀ q < K.w * st * nc, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 :=
    fun q hq => hbits q (by omega_using [hq, hkb])
  have hws : K.w * st < 2 ^ 32 := by
    have := Nat.mul_le_mul (show K.w ≤ 8 by omega_arith) (show st ≤ 1023 from hst10); omega_arith
  unfold TCombCfg.hentry
  refine WP.seq (WP.mono (hdigit_ok K hs (B := B) hw2 hw.2 hws hi hc hbN hc8 hi10 hx hbitsN)
    fun s₁ ⟨m₁, k₁⟩ => ?_)
  have hs₁ := hs.of_keeps k₁.keeps (by decide)
  have hx₁ : s₁.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [k₁.1 _ (by decide), hx]
  have hidx := hIdx_lt B K.w st c i
  have hmag : hIdx B K.w st c i + 1 ≤ K.H := hidx
  have hlen := tcombWords_length (n := K.M.n) (R := 2 ^ (64 * K.M.n)) (p := C.p) htlen hlenH
  have hreg : InRegions (s₁.rd ++ s₁.wr) (T + BitVec.ofNat 64 (c * K.tblBytes)) K.tblBytes := by
    obtain ⟨r, hr, hc'⟩ := hTM.rd
    refine ⟨r, by rw [k₁.2.2.1, k₁.2.2.2]; exact hr, Region.contains_off hc' ?_⟩
    rw [hlen, TCombCfg.tblBytes]
    have h2 := Nat.mul_le_mul_right (16 * K.M.n * K.H) (show c + 1 ≤ nc from hc)
    rw [Nat.succ_mul] at h2
    have e : 16 * K.M.n * K.H = 8 * (2 ^ (K.w - 1) * (2 * K.M.n)) := by
      rw [TCombCfg.H, Nat.mul_comm (2 ^ (K.w - 1)), ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [Nat.mul_left_comm 8 nc, ← e]
    omega_using [h2]
  have hbytes : 8 * (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl).length = nc * K.tblBytes := by
    rw [hlen, TCombCfg.tblBytes, TCombCfg.H]
    calc
      _ = (8 * 2) * (nc * 2 ^ (K.w - 1) * K.M.n) := by ac_rfl
      _ = nc * (16 * K.M.n * 2 ^ (K.w - 1)) := by change 16 * _ = _; ac_rfl
  have hbound : T.toNat + c * K.tblBytes + K.tblBytes ≤ 2 ^ 32 := by
    have ht := hTM.nowrap
    rw [hbytes] at ht
    have hb := Nat.mul_le_mul_right K.tblBytes (show c + 1 ≤ nc from hc)
    rw [Nat.add_mul, Nat.one_mul] at hb; omega_using [ht, hb]
  have hptrnat : (s.mem.readW (off base K.ptr) 32).toNat = T.toNat := by
    rw [← hTs, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
      have := (s.mem.readW (off base K.ptr) 32).isLt; omega_using [])]
  have hpos : 0 < K.tblBytes := by
    unfold TCombCfg.tblBytes TCombCfg.H
    exact Nat.mul_pos (by omega_using [hnn]) (Nat.two_pow_pos _)
  have haddr : ((s.mem.readW (off base K.ptr) 32 + BitVec.ofNat 32 (c * K.tblBytes)).setWidth 64) =
      T + BitVec.ofNat 64 (c * K.tblBytes) := by
    change addr _ _ = _
    rw [addr_eq (by omega_using [hbound, hptrnat, hpos]), hTs]
  have haddrNat : (T + BitVec.ofNat 64 (c * K.tblBytes)).toNat = T.toNat + c * K.tblBytes := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega_using [hbound] : c * K.tblBytes < 2 ^ 64), Nat.mod_eq_of_lt (by omega_using [hbound])]
  have h0x := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb])
    (K.E.x, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb])
  have h0y := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb])
    (K.E.y, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb])
  have h0z := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb])
    (K.E.z, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb])
  refine WP.seq (WP.mono (selectRP_ok K hs₁ hnn (by omega_using [hHle]) (by have := hL.tbl; omega_using [this]) hL.ptr_le hexy hEy hEz
    (by
      have := ap (x := K.E.x) (y := K.E.z) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)
      have := ap (x := K.E.y) (y := K.E.z) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); omega_arith) hzl (by dsimp only [TCombCfg.toComb] at h0x h0y; omega_using [hexy, h0x, h0y]) h0z (Nat.lt_trans hone_lt hpn)
    (by rw [k₁.2.1]; exact hz) hx₁ hrow m₁ hmag (T := s.mem.readW (off base K.ptr) 32)
    (by rw [k₁.2.1]) (by rw [haddr]; exact hreg) (by rw [haddr, haddrNat]; exact hbound)
    (by rw [haddr]; exact tbl_out_at hout hbytes hc) (fun d hd r hr => by
      unfold selRegs at hr
      split at hr
      · next hf =>
        rw [List.mem_singleton.mp hr, k₁.1 _ (by decide), haddr, Offset.add_add]
        refine hstk hf _ ?_
        simp only [Region.Contains]
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        have h2 := Nat.mul_le_mul_right K.tblBytes (show c + 1 ≤ nc from hc)
        rw [Nat.succ_mul] at h2
        have ht := hTM.nowrap
        rw [Nat.mod_eq_of_lt (by omega_using [h2, hd, ht, hbytes])]
        omega_using [h2, hd, hbytes]
      · cases hr)) fun s₂ S₂ => ?_)
  rw [haddr] at S₂
  obtain ⟨ex₂, ey₂, ez₂, k₂, U₂'⟩ := S₂
  have U₂ := (UnchR.unch hs₁ U₂').mono (W' := [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n),
    Mont.outW]) fun w hw => by
      rw [hsz] at hw
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, Mont.outW] at hw ⊢
      exact hw
  rw [k₁.2.1] at ex₂ ey₂ U₂
  have h1 : 1 ≤ hIdx B K.w st c i + 1 := Nat.le_add_left 1 _
  rw [ite_eq_left h1, Nat.add_sub_cancel] at ex₂ ey₂
  rw [ite_eq_left h1] at ez₂
  have hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hone_lt
  have hlt := hlt c hc (hIdx B K.w st c i) hidx
  have hent := tbl_entry hTM htlen hlenH hc hidx
    (Nat.lt_trans (Nat.mod_lt _ hp0) hpn) (Nat.lt_trans (Nat.mod_lt _ hp0) hpn)
  rw [← TCombCfg.H, ← TCombCfg.tblBytes] at hent
  rw [hent.1] at ex₂
  rw [hent.2] at ey₂
  have hs₂ := hs₁.of_keeps k₂ (by decide)
  have hmoE : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), Mont.outW],
      K.M.mo + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · have := hmo K.E.x (by tcomb_mem); dsimp only; omega_using [this]
    · have := hmo K.E.y (by tcomb_mem); dsimp only; omega_using [this]
    · have := hmo K.E.z (by tcomb_mem); dsimp only; omega_using [this]
    · have := hM.mo; dsimp only [Mont.outW]; omega_using [this, hsz]
  have hM₂ : ModOkW K.M size C.p s₂.mem base := hM.unch U₂ hmoE (by omega_using [hn])
  have hz₂ : wordsVal s₂.mem base K.zero K.M.n = 0 := by
    have hzW := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb])
    rw [U₂.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hzW _ (by simp [combW, combWs, TCombCfg.toComb])
      · exact hzW _ (by simp [combW, combWs, TCombCfg.toComb])
      · exact hzW _ (by simp [combW, combWs, TCombCfg.toComb])
      · dsimp only [Mont.outW]; omega_using [hsz, hzl]) (by omega_using [hsz, hzl]), hz]
  have hEy₂ : wordsVal s₂.mem base K.E.y K.M.n < C.p := by rw [ey₂]; exact Nat.mod_lt _ hp0
  refine WP.seq (WP.mono (subC_ok (hL.wkOk hfn).toCallCfg hs₂ (o := K.neg) (a := K.zero) (b := K.E.y)
    (hL.wsl _ (by tcomb_mem)) (hL.wsl _ (by tcomb_mem)) (hL.wsl _ (by tcomb_mem))
    (by rw [hz₂]; exact hp0) hEy₂) fun s₃ ⟨k₃, e₃⟩ => ?_)
  have hs₃ : Scr s₃ base size _ := k₃.scr hs₂
  have U₃ := k₃.unch
  have hwkx := hL.wsl K.E.x (by tcomb_mem)
  have hwky := hL.wsl K.E.y (by tcomb_mem)
  have hwkz := hL.wsl K.E.z (by tcomb_mem)
  have hwkbits := hL.wk_bits
  have hx₃ : s₃.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i) := by
    rw [k₃.gpr _ esi_not_clob, k₂.gpr _ (by decide), hx₁]
  have hbits₃ : ∀ t < K.w * st * nc, s₃.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0 := by
    intro t ht
    have ht' : t < K.kbytes := by omega_using [ht, hkb]
    have hbw := hL.bits_w
    rw [U₃.byte (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · have := hbw (K.neg, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [ht', this]
        · have := hbw (K.M.tmp, 8 * K.M.n) (by simp [combW, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [ht', this]
        · dsimp only; omega_using [hwkbits, ht']
        · dsimp only [Mont.outW]; omega_using [hsz, hbits', ht']) (by omega_using [hsz, hbits', ht']),
      U₂.byte (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · have := hbw (K.E.x, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [ht', this]
        · have := hbw (K.E.y, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [ht', this]
        · have := hbw (K.E.z, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [ht', this]
        · dsimp only [Mont.outW]; omega_using [hsz, hbits', ht']) (by omega_using [hsz, hbits', ht'])]
    exact hbits t ht'
  refine WP.seq (WP.mono (hsignMask_ok K hs₃ (B := B) (by omega_arith) hws hi hc hbN hc8 hi10 hx₃ hbits₃)
    fun s₄ ⟨x₄, k₄⟩ => ?_)
  have hs₄ := hs₃.of_keeps k₄.keeps (by decide)
  refine WP.mono (selWords_ok hs₄ (!hTop B K.w st c i) x₄ (o := K.E.y)
    (a := K.E.y) (b := K.neg) hEy hEy hneg (Or.inl (Nat.le_refl _))
      (by have := ap (x := K.E.y) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); omega_using [this])) fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  -- The values.
  have m₄ : s₄.mem = s₃.mem := k₄.2.1
  have vx : wordsVal s₅.mem base K.E.x K.M.n = wordsVal s₂.mem base K.E.x K.M.n := by
    rw [O₅.wordsVal (ap (x := K.E.x) (y := K.E.y) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)) (by omega_using [hsz, hEx]), m₄, U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · have := ap (x := K.E.x) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); dsimp only; omega_using [this]
      · have := htmp K.E.x (by tcomb_mem); dsimp only; omega_using [this]
      · dsimp only; omega_using [hwkx]
      · dsimp only [Mont.outW]; omega_using [hsz, hEx]) (by omega_using [hsz, hEx])]
  have vz : wordsVal s₅.mem base K.E.z K.M.n = wordsVal s₂.mem base K.E.z K.M.n := by
    rw [O₅.wordsVal (ap (x := K.E.z) (y := K.E.y) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)) (by omega_using [hsz, hEz]), m₄, U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · have := ap (x := K.E.z) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); dsimp only; omega_using [this]
      · have := htmp K.E.z (by tcomb_mem); dsimp only; omega_using [this]
      · dsimp only; omega_using [hwkz]
      · dsimp only [Mont.outW]; omega_using [hsz, hEz]) (by omega_using [hsz, hEz])]
  have vy₃ : wordsVal s₃.mem base K.E.y K.M.n = wordsVal s₂.mem base K.E.y K.M.n :=
    U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · have := ap (x := K.E.y) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); dsimp only; omega_using [this]
      · have := htmp K.E.y (by tcomb_mem); dsimp only; omega_using [this]
      · dsimp only; omega_using [hwky]
      · dsimp only [Mont.outW]; omega_using [hsz, hEy]) (by omega_using [hsz, hEy])
  have vy : wordsVal s₅.mem base K.E.y K.M.n = if (!hTop B K.w st c i) then
      (0 + C.p - wordsVal s₂.mem base K.E.y K.M.n) % C.p else wordsVal s₂.mem base K.E.y K.M.n := by
    rw [e₅, m₄, e₃, hz₂, vy₃]
  -- The point the selected entry represents.
  have hR : Rep C (tmv C K.M.n base s₂ K.E.x) (tmv C K.M.n base s₂ K.E.y) (tmv C K.M.n base s₂ K.E.z)
      (ptN C (combAt tbl c (hIdx B K.w st c i))) := by
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [ex₂, ey₂, ez₂, toM_mont hunit, toM_mont hunit, hone]
    exact rep_affine' hC _ _
  have hcl : ∀ r ∈ [Reg.eax, .ecx, .edx, .ebx], r ∈ clob := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp [clob]
    · simp [clob]
    · simp [clob]
    · simp [clob]
  refine ⟨⟨hs₄.of_keeps k₅ (by decide), ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (((((CKeeps.regs k₁).mono hcl).trans (k₂.mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h <;> simp [h]))).trans
      ⟨k₃.gpr, k₃.rd, k₃.wr⟩).trans ((CKeeps.regs k₄).mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h <;> simp [h]))).trans
      (k₅.mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h]))
  · refine ((U₂.trans (U₃.trans (m₄ ▸ O₅.unch))).mono ?_)
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hw ⊢
    (repeat' (obtain rfl | hw := hw)) <;> simp only [true_or, or_true]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [vx, ex₂]; exact Nat.mod_lt _ hp0
    · rw [vy]; split
      · exact Nat.mod_lt _ hp0
      · exact hEy₂
    · rw [vz, ez₂]; exact hone_lt
  · have ex : tmv C K.M.n base s₅ K.E.x = tmv C K.M.n base s₂ K.E.x := by
      show toM _ _ _ = toM _ _ _; rw [vx]
    have ez : tmv C K.M.n base s₅ K.E.z = tmv C K.M.n base s₂ K.E.z := by
      show toM _ _ _ = toM _ _ _; rw [vz]
    rw [ex, ez, hQ]
    cases ht : hTop B K.w st c i
    · have hy : tmv C K.M.n base s₅ K.E.y = -tmv C K.M.n base s₂ K.E.y := by
        show toM _ _ _ = -toM _ _ _
        rw [vy, ht]
        simp only [Bool.not_false, ↓reduceIte]
        rw [toM_sub (by omega_using [hEy₂]), toM_zero]
        grind
      rw [hy]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Rep.negY hR
    · have hy : tmv C K.M.n base s₅ K.E.y = tmv C K.M.n base s₂ K.E.y := by
        show toM _ _ _ = toM _ _ _
        rw [vy, ht]; rfl
      rw [hy]
      simp only [↓reduceIte]
      exact hR
  · show toM _ _ _ = 1
    rw [vz, ez₂, hone]

/-- The signed entry of comb `c` in round `i` (`esi = c + 2²² i`): selected
from its table, and negated for a clear top tooth. -/
theorem hentry_ok {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size B st nc i c : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hH : HLay K size st nc) (hC : Law C)
    (hV : HVals K C P st nc tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size (Mont.mulDepth K.F))
    (hM : ModOkW K.M size C.p s.mem base) (hi : i < st) (hc : c < nc)
    (hx : s.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (hbits : ∀ t < K.kbytes, s.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hTs : (s.mem.readW (off base K.ptr) 32).setWidth 64 = T)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hout : ∀ q < (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl).length, ∀ b < 8,
      size ≤ ofs base (T + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 b))
    (hstk : K.selFn = true →
      Region.Disjoint ⟨T, 8 * (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl).length⟩ (below (s.gpr .esp) 4)) :
    WP isa (K.hentry st) s fun s' => EPost K C P base size (hDig B K.w st c i) s s' ∧
      tmv C K.M.n base s' K.E.z = 1 :=
  hentryT_ok hH.lay.elay hH.w2 (Nat.le_of_eq hH.kbytes.symm) hH.st10 hH.nc8 hC hV.hamb.len hV.hamb.lenH hV.hamb.lt
    hV.unit hV.one_lt hV.one hV.fn hpn hs hM hi hc hx (hctr_rowR (by have := hH.nc8; omega_arith) hH.rowWrap) hbits hz hTs hTM hout
    (hDig_pt hV.hamb (by have := hH.w2; omega_arith) hc B i) hstk

theorem EPost.flags {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size : Nat} {z' : Int}
    {s s' t : State} (E : EPost K C P base size z' s s') (f : Fupd s' t) : EPost K C P base size z' s t :=
  ⟨E.scr.of_keeps (f.keeps []) (by decide), E.keep.trans (f.keeps clob), by rw [f.mem]; exact E.unch,
    fun x hx => by rw [f.mem]; exact E.lt x hx,
    by show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _; rw [f.mem]; exact E.rep⟩

/-! ## The rounds -/

/-- What the rounds keep, before the first entry: the scratch, `esi = j`, and
only `powClob` and `combWx` changed since `s₀`. -/
structure HPre (K : TCombCfg) (base : Addr) (size : Nat) (s₀ : State) (j : Nat) (s : State) : Prop where
  scr : Scr s base size (Mont.mulDepth K.F)
  esi : s.gpr .esi = BitVec.ofNat 32 j
  keep : KeepRegs (powClob) s₀ s
  unch : Unch base (combWx K) s₀.mem s.mem

/-- And `A` represents `[z]P`, reduced. -/
structure HCore (K : TCombCfg) (C : Curve) (P : Point C) (base : Addr) (size : Nat) (s₀ : State) (z : Int)
    (j : Nat) (s : State) : Prop extends HPre K base size s₀ j s where
  lt : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z) (zmul z P)

theorem HLay.kJ {K : TCombCfg} {size st nc : Nat} (hH : HLay K size st nc) : K.kbytes = K.w * K.J := by
  rw [hH.kbytes, hH.J, Nat.mul_assoc]

section Derived

variable {K : TCombCfg} {C : Curve} {base : Addr} {size B : Nat} {T : Addr} {ws : List (BitVec 64)}
  {s₀ s : State} {j : Nat}

theorem HPre.mod (hL : TCombLay K size) (hM : ModOkW K.M size C.p s₀.mem base) (I : HPre K base size s₀ j s) :
    ModOkW K.M size C.p s.mem base := by
  have hn := I.scr.nowrap
  exact hM.unch I.unch (fun w hw => tcombW_mo hL hM w (List.mem_append_left _ hw)) (by omega_using [hn])

theorem HPre.bits (hL : TCombLay K size) (hkJ : K.kbytes = K.w * K.J)
    (hF : TCombFixed K C base size s₀ B T ws) (I : HPre K base size s₀ j s) :
    ∀ t < K.kbytes, s.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0 := fun t ht => by
  have hn := I.scr.nowrap
  rw [I.unch.byte (combW_bits hL (by omega_using [ht, hkJ])) (by have := hL.bits; omega_using [this, ht, hn])]
  exact hF.bits t ht

theorem HPre.tsym (hL : TCombLay K size) (hF : TCombFixed K C base size s₀ B T ws) (I : HPre K base size s₀ j s) :
    (s.mem.readW (off base K.ptr) 32).setWidth 64 = T := by
  have hn := I.scr.nowrap
  rw [unch_read32 I.unch (by have := hL.ptr_le; omega_using [hn, this]) (combW_ptr hL)]
  exact hF.tsym

theorem HPre.ro (hL : TCombLay K size) (I : HPre K base size s₀ j s) :
    ∀ x ∈ combRo K.toComb, wordsVal s.mem base x K.M.n = wordsVal s₀.mem base x K.M.n := fun x hx => by
  have hn := I.scr.nowrap
  exact I.unch.wordsVal (fun w hw => tcombW_ro hL hx w (List.mem_append_left _ hw))
    (by have := hL.comb.lay.le x (combRo_slots x hx); dsimp only [TCombCfg.toComb] at this; omega_using [hn, this])

theorem HPre.zero (hL : TCombLay K size) (hF : TCombFixed K C base size s₀ B T ws) (I : HPre K base size s₀ j s) :
    wordsVal s.mem base K.zero K.M.n = 0 := by
  rw [I.ro hL K.zero (by simp [combRo, TCombCfg.toComb]), hF.zero]

end Derived

/-- Code that changes only registers of `powClob` but `edi` and `esp`, and no
memory, keeps the invariant, with `esi = j'`. -/
theorem HCore.regs {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size : Nat} {s₀ s t : State}
    {z : Int} {j j' : Nat} {rs : List Reg} (hrs : ∀ r ∈ rs, r ∈ powClob) (hedi : Reg.edi ∉ rs)
    (hesp : Reg.esp ∉ rs) (I : HCore K C P base size s₀ z j s) (k : KeepRegs rs s t) (m : t.mem = s.mem)
    (g : t.gpr .esi = BitVec.ofNat 32 j') : HCore K C P base size s₀ z j' t :=
  ⟨⟨I.scr.of_keeps k hedi hesp, g, I.keep.trans (k.mono hrs), by rw [m]; exact I.unch⟩,
    fun x hx => by rw [m]; exact I.lt x hx,
    by show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _; rw [m]; exact I.rep⟩

/-- `A = A + E`: `[z + z']P`, from `A = [z]P` at `s` and `E = [z']P` at
`s₃`, where only the entry's slots changed. -/
theorem addH_ok {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc B : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    {s₀ s s₃ : State} (hM : ModOkW K.M size C.p s₀.mem base) {ws : List (BitVec 64)}
    (hF : TCombFixed K C base size s₀ B T ws)
    {f : CombForm} (hf : FormOk C f) (hb3 : tmv C K.M.n base s₀ K.S.b3 = Fin.ofNat C.p (f.b3 C.b))
    (aff : Bool) {z z' : Int} {j j' : Nat} (hI : HCore K C P base size s₀ z j s)
    (E₃ : EPost K C P base size z' s s₃) (hz : aff = true → tmv C K.M.n base s₃ K.E.z = 1)
    (he : s₃.gpr .esi = BitVec.ofNat 32 j') :
    WP isa (K.addH f aff) s₃ (HCore K C P base size s₀ (z + z') j') := by
  have hL := hH.lay
  have hn := hI.scr.nowrap
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hsz : size ≤ 2 ^ 64 := by have := hL.sz; omega_using [this]
  obtain hX : ∀ x ∈ combWs K.toComb, ∀ w ∈ [(K.wk, 64 * K.M.n), Mont.outW],
      x + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x := by
    intro x hx w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact .inl (hL.wsl x (combWs_slots _ x hx))
    · have h1 := hle x (combWs_slots _ x hx); have := hL.sz
      exact .inl (by dsimp only [Mont.outW]; omega_using [h1, this])
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n), (K.wk, 64 * K.M.n), Mont.outW], w ∈ combWx K := fun w hw =>
    (List.mem_append.mp (show w ∈ combEntryW K.toComb ++ [(K.wk, 64 * K.M.n), Mont.outW] from hw)).elim
      (fun h => List.mem_append_left _ (combEntryW_sub w h)) (fun h => List.mem_append_right _ h)
  obtain U₁₃ : Unch base (combWx K) s.mem s₃.mem := E₃.unch.mono hEW
  obtain U₃ : Unch base (combWx K) s₀.mem s₃.mem :=
    (hI.unch.trans U₁₃).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw <;> exact hw
  obtain P₃ : HPre K base size s₀ j' s₃ :=
    ⟨E₃.scr, he, hI.keep.trans (E₃.keep.mono clob_powClob), U₃⟩
  obtain hM₃ : ModOkW K.M size C.p s₃.mem base := P₃.mod hL hM
  obtain hAx : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    hL.comb.wordsVal_entryX hsz hX E₃.unch
  obtain hro := P₃.ro hL
  obtain hSl : ∀ x ∈ rcbR K.S K.A K.E, x ∈ combSlots K.toComb := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem
  obtain hlt₃ : ∀ x ∈ rcbR K.S K.A K.E, wordsVal s₃.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · exact E₃.lt _ (by simp)
    · exact E₃.lt _ (by simp)
    · exact E₃.lt _ (by simp)
  obtain I₃ : Inv K.M base size C.p (· ∈ combSlots K.toComb) (rcbR K.S K.A K.E) (tmv C K.M.n base s₃) s₃ (Mont.mulDepth K.F) :=
    ⟨E₃.scr, hM₃, hSl, hlt₃, fun _ _ => rfl⟩
  obtain hSl' : ∀ x ∈ rcbW K.S K.D ++ rcbR K.S K.A K.E, x ∈ combSlots K.toComb := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [combSlots, List.mem_append, TCombCfg.toComb]; exact Or.inr hx
    · exact hSl x hx
  unfold TCombCfg.addH
  rw [ops_eq]
  refine WP.seq (WP.mono (ofN_ok hL.comb.lay (hL.wkOk hV.fn) hV.unit (formN_ok f aff) hL.comb.add hSl' I₃
    (fun _ h => h)) fun s₄ ⟨P₄, I₄, t₄⟩ => ?_)
  dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
  have hs₄ := I₄.scr
  obtain hb₄ : s₄.gpr .esi = BitVec.ofNat 32 j' := by rw [P₄.gpr _ esi_not_clob, he]
  obtain U₄ : Unch base (combWx K) s₃.mem s₄.mem := P₄.unch.mono fun w hw => by
    simp only [progW, combWx, combW, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with ⟨y, hy, rfl⟩ | h | h | h
    · exact Or.inl (Or.inl ⟨y, by simp only [combWs, List.mem_append, TCombCfg.toComb]; exact Or.inr hy, rfl⟩)
    · exact Or.inl (Or.inr (by rw [h]; rfl))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain hDv : ∀ x ∈ [K.D.x, K.D.y, K.D.z], x ∈ [K.D.x, K.D.y, K.D.z] ++ rcbR K.S K.A K.E :=
    fun x hx => List.mem_append_left _ hx
  obtain hDlt : ∀ x ∈ [K.D.x, K.D.y, K.D.z], wordsVal s₄.mem base x K.M.n < C.p := fun x hx => I₄.lt x (hDv x hx)
  -- `A = D`.
  refine WP.mono (copyPt_ok hs₄ (n := K.M.n) (o := K.A) (a := K.D)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> tcomb_mem) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    (by nd_ne hnd)) fun s₅ ⟨ax₅, ay₅, az₅, k₅, O₅⟩ => ?_
  obtain hs₅ := hs₄.of_keepRegs k₅ (by decide)
  obtain U₅ : Unch base (combWx K) s₄.mem s₅.mem := O₅.mono fun w hw =>
    List.mem_append_left _ (combSelW_A_sub (K := K.toComb) w hw)
  obtain U : Unch base (combWx K) s.mem s₅.mem :=
    (U₁₃.trans (U₄.trans U₅)).mono fun w hw => by
      simp only [List.mem_append] at hw; rcases hw with h | h | h <;> exact h
  obtain hcl : ∀ r ∈ [Reg.eax], r ∈ powClob := by
    intro r hr; rw [List.mem_singleton.mp hr]; exact clob_powClob _ (by simp [clob])
  refine ⟨⟨hs₅, by rw [k₅.1 _ (by decide), hb₄], ?_, ?_⟩, ?_, ?_⟩
  · obtain c₄ : KeepRegs (powClob) s₃ s₄ := Keeps.mono ⟨P₄.gpr, P₄.rd, P₄.wr⟩ clob_powClob
    exact P₃.keep.trans (c₄.trans (k₅.mono hcl))
  · exact (hI.unch.trans U).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw <;> exact hw
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ax₅]; exact hDlt _ (by simp)
    · rw [ay₅]; exact hDlt _ (by simp)
    · rw [az₅]; exact hDlt _ (by simp)
  · -- The point.
    obtain e : ∀ {x y : Nat}, wordsVal s₅.mem base x K.M.n = wordsVal s₄.mem base y K.M.n →
        tmv C K.M.n base s₅ x = tmv C K.M.n base s₄ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
    obtain eA : ∀ x ∈ [K.A.x, K.A.y, K.A.z], tmv C K.M.n base s₃ x = tmv C K.M.n base s x :=
      fun x hx => by show toM _ _ _ = toM _ _ _; rw [hAx x hx]
    rw [e ax₅, e ay₅, e az₅]
    obtain hD : (tmv C K.M.n base s₄ K.D.x, tmv C K.M.n base s₄ K.D.y, tmv C K.M.n base s₄ K.D.z) =
        (runOps (formN f aff) (fun y => tmv C K.M.n base s₃ (rcbσ K.S K.A K.E K.D y)) 6,
          runOps (formN f aff) (fun y => tmv C K.M.n base s₃ (rcbσ K.S K.A K.E K.D y)) 7,
          runOps (formN f aff) (fun y => tmv C K.M.n base s₃ (rcbσ K.S K.A K.E K.D y)) 8) := by
      rw [← t₄]
      show (toM _ _ _, toM _ _ _, toM _ _ _) = _
      rw [I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp))]
    obtain ha : tmv C K.M.n base s₃ K.S.a = Fin.ofNat C.p C.a := by
      show toM _ _ _ = _
      rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.a
    obtain hb : tmv C K.M.n base s₃ K.S.b3 = Fin.ofNat C.p (f.b3 C.b) := by
      show toM _ _ _ = _
      rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hb3
    obtain h1 : Rep C (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y) (tmv C K.M.n base s₃ K.A.z)
        (zmul z P) := by
      rw [eA _ (by simp), eA _ (by simp), eA _ (by simp)]; exact hI.rep
    simp only [Prod.mk.injEq] at hD
    obtain ⟨d₁, d₂, d₃⟩ := hD
    rw [d₁, d₂, d₃]
    obtain hP := hV.hamb.onP
    rw [← hC.add_zmul hP]
    exact formN_rep hC hf (hC.onCurve_zmul hP z) (hC.onCurve_zmul hP z') ha hb hz h1 E₃.rep

/-- `A = E`: `[z']P`, from `E = [z']P` at `s₃`, where only the entry's slots
changed since `s`. -/
theorem firstH_ok {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc : Nat}
    (hH : HLay K size st nc) {s₀ s s₃ : State} {z' : Int} {j j' : Nat}
    (hI : HPre K base size s₀ j s) (E₃ : EPost K C P base size z' s s₃)
    (he : s₃.gpr .esi = BitVec.ofNat 32 j') :
    WP isa (.block (copyPt K.M.n K.A K.E)) s₃ (HCore K C P base size s₀ z' j') := by
  have hL := hH.lay
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n), (K.wk, 64 * K.M.n), Mont.outW], w ∈ combWx K := fun w hw =>
    (List.mem_append.mp (show w ∈ combEntryW K.toComb ++ [(K.wk, 64 * K.M.n), Mont.outW] from hw)).elim
      (fun h => List.mem_append_left _ (combEntryW_sub w h)) (fun h => List.mem_append_right _ h)
  refine WP.mono (copyPt_ok E₃.scr (n := K.M.n) (o := K.A) (a := K.E)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> tcomb_mem) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    (by nd_ne hnd)) fun s₅ ⟨ax₅, ay₅, az₅, k₅, O₅⟩ => ?_
  obtain U₅ : Unch base (combWx K) s₃.mem s₅.mem := O₅.mono fun w hw =>
    List.mem_append_left _ (combSelW_A_sub (K := K.toComb) w hw)
  obtain hcl : ∀ r ∈ [Reg.eax], r ∈ powClob := by
    intro r hr; rw [List.mem_singleton.mp hr]; exact clob_powClob _ (by simp [clob])
  refine ⟨⟨E₃.scr.of_keepRegs k₅ (by decide), by rw [k₅.1 _ (by decide), he],
    hI.keep.trans ((E₃.keep.mono clob_powClob).trans (k₅.mono hcl)),
    (hI.unch.trans ((E₃.unch.mono hEW).trans U₅)).mono fun w hw => by
      simp only [List.mem_append] at hw; rcases hw with h | h | h <;> exact h⟩, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ax₅]; exact E₃.lt _ (by simp)
    · rw [ay₅]; exact E₃.lt _ (by simp)
    · rw [az₅]; exact E₃.lt _ (by simp)
  · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [ax₅, ay₅, az₅]; exact E₃.rep

/-- `ZF` for the round's last comb, `c = 0`, from `esi = c + 2²² i`. -/
theorem hlast_ok (s : State) {c i : Nat} (hc : c < 256)
    (g : s.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i)) :
    WP isa (.block TCombCfg.hlast) s fun t => t.zf = some (decide (c = 0)) ∧ CKeeps [.eax] s t := by
  crun [TCombCfg.hlast, g]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · rw [RegUpd.zf_setReg, RegUpd.zf_arithFlags, hctr_and hc, ofNat_beq_zero (by omega_arith)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]

private theorem SpOk.ofLoop {b : Prog isa} {cc : Cond} {n : Nat} (h : SpOk (.loop b cc) n) : SpOk b n :=
  ⟨NoSp.loop h.1, h.2⟩

private theorem SpOk.ofIteE {c : Cond} {a b : Prog isa} {n : Nat} (h : SpOk (.ite c a b) n) : SpOk b n :=
  ⟨fun i hi => h.1 i (List.mem_append_right _ hi), Nat.le_trans (Nat.le_max_right _ _) h.2⟩

/-- Comb `c` of round `i`, from `esi = c + 1 + 2²² i`: its signed entry to
`A` if it is the first (then `z = 0`), else added to `A`, and `ZF` for
`c = 0`. -/
theorem stepH_ok {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc B : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {f : CombForm} (hf : FormOk C f) (hb3 : tmv C K.M.n base s₀ K.S.b3 = Fin.ofNat C.p (f.b3 C.b))
    (hsp : SpOk (K.stepH st nc f) (20 + Mont.mulDepth K.F)) {s : State} {c i : Nat} {z : Int}
    (I : HPre K base size s₀ (TCombCfg.hctr (c + 1) i) s)
    (tb : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (first : TCombCfg.hctr c i = TCombCfg.hctr (nc - 1) (st - 1) → z = 0)
    (rest : TCombCfg.hctr c i ≠ TCombCfg.hctr (nc - 1) (st - 1) →
      HCore K C P base size s₀ z (TCombCfg.hctr (c + 1) i) s)
    (hi : i < st) (hc : c < nc) :
    WP isa (K.stepH st nc f) s fun t =>
      (HCore K C P base size s₀ (z + hDig B K.w st c i) (TCombCfg.hctr c i) t ∧
        TblMem t T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) ∧ t.zf = some (decide (c = 0)) := by
  have hL := hH.lay
  have hnc8 := hH.nc8
  have hst10 := hH.st10
  obtain hsp₀ : s.gpr .esp = s₀.gpr .esp := I.keep.1 _ (by decide)
  have hwr₀ : s.wr = s₀.wr := I.keep.2.2
  refine WP.withSp hsp (by rw [hsp₀]; exact hF.sp_lo) ?_
  unfold TCombCfg.stepH
  refine WP.seq (wp_decCounter (j := TCombCfg.hctr (c + 1) i) (by unfold TCombCfg.hctr; omega_arith) I.esi
    fun s₁ e₁ k₁ m₁ => WP.block_nil ?_)
  rw [show TCombCfg.hctr (c + 1) i - 1 = TCombCfg.hctr c i by unfold TCombCfg.hctr; omega_arith] at e₁
  obtain hesi : ∀ r ∈ [Reg.esi], r ∈ powClob := fun r hr => by
    rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..
  obtain I₁ : HPre K base size s₀ (TCombCfg.hctr c i) s₁ :=
    ⟨I.scr.of_keeps k₁ (by decide), e₁, I.keep.trans (k₁.mono hesi), by rw [m₁]; exact I.unch⟩
  refine WP.seq (WP.mono (hentry_ok hH hC hV hpn I₁.scr (I₁.mod hL hM) hi hc e₁ (I₁.bits hL hH.kJ hF)
    (I₁.zero hL hF) (I₁.tsym hL hF) (tb.unch (by rw [k₁.2.1, k₁.2.2]) (fun _ _ _ _ => by rw [m₁])) hF.out
    fun _ => hF.apart4 (I₁.keep.1 _ (by decide)))
    fun s₃ ⟨E₃, zE₃⟩ => ?_)
  obtain he₃ : s₃.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [E₃.keep.1 _ esi_not_clob, e₁]
  obtain hv32 : TCombCfg.hctr c i < 2 ^ 32 := by unfold TCombCfg.hctr; omega_arith
  obtain htop : TCombCfg.hctr (nc - 1) (st - 1) < 2 ^ 32 := by unfold TCombCfg.hctr; omega_arith
  refine WP.seq (wp_cmpS rfl fun s₄ F₄ z₄ => WP.block_nil ?_)
  rw [he₃, ofNat_sub_beq hv32 htop] at z₄
  obtain E₄ := E₃.flags F₄
  obtain zE₄ : tmv C K.M.n base s₄ K.E.z = 1 := by
    show toM _ _ _ = 1; rw [F₄.mem]; exact zE₃
  obtain he₄ : s₄.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [F₄.gpr]; exact he₃
  obtain mid : WP isa (.ite .e (.block (copyPt K.M.n K.A K.E)) (K.addH f true)) s₄
      (HCore K C P base size s₀ (z + hDig B K.w st c i) (TCombCfg.hctr c i)) := by
    refine WP.ite _ z₄ (fun h => ?_) (fun h => ?_)
    · rw [first (of_decide_eq_true h), Int.zero_add]
      exact firstH_ok hH I₁ E₄ he₄
    · obtain R := rest (of_decide_eq_false h)
      exact addH_ok hH hC hV hM hF hf hb3 true
        ⟨I₁, fun x hx => by rw [m₁]; exact R.lt x hx,
          by show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _; rw [m₁]; exact R.rep⟩ E₄ (fun _ => zE₄) he₄
  refine WP.seq (WP.mono mid fun s₅ I₅ => ?_)
  refine WP.mono (hlast_ok s₅ (by omega_arith) I₅.esi) fun t ⟨zt, kt⟩ fr => ?_
  obtain It := I₅.regs (rs := [.eax]) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact clob_powClob _ (by simp [clob])) (by decide) (by decide)
    kt.keeps kt.2.1 (by rw [kt.1 _ (by decide)]; exact I₅.esi)
  exact ⟨⟨It, hF.tblAt hwr₀ hsp₀ tb (by rw [It.keep.2.1, It.keep.2.2, I.keep.2.1, I.keep.2.2]) fr⟩, zt⟩

/-- `A = 2 A`: `E = A`, then `A = A + E`. -/
theorem dblH_ok {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc B : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {f : CombForm} (hf : FormOk C f) (hb3 : tmv C K.M.n base s₀ K.S.b3 = Fin.ofNat C.p (f.b3 C.b))
    (hsp : SpOk (K.dblH f) (20 + Mont.mulDepth K.F)) {s : State} {z : Int} {j : Nat} (I : HCore K C P base size s₀ z j s)
    (tb : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) :
    WP isa (K.dblH f) s fun t => HCore K C P base size s₀ (2 * z) j t ∧
      TblMem t T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) := by
  have hL := hH.lay
  obtain hsp₀ : s.gpr .esp = s₀.gpr .esp := I.keep.1 _ (by decide)
  have hwr₀ : s.wr = s₀.wr := I.keep.2.2
  refine WP.withSp hsp (by rw [hsp₀]; exact hF.sp_lo) ?_
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  unfold TCombCfg.dblH
  refine WP.seq (WP.mono (copyPt_ok I.scr (n := K.M.n) (o := K.E) (a := K.A)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> tcomb_mem) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    (by nd_ne hnd)) fun u ⟨ex, ey, ez, ku, Ou⟩ => ?_)
  obtain E : EPost K C P base size z s u := by
    refine ⟨I.scr.of_keepRegs ku (by decide), ku.mono fun r hr => by
        rw [List.mem_singleton.mp hr]; simp [clob],
      Ou.mono fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with h | h | h <;> simp [h], ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [ex]; exact I.lt _ (by simp)
      · rw [ey]; exact I.lt _ (by simp)
      · rw [ez]; exact I.lt _ (by simp)
    · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
      rw [ex, ey, ez]; exact I.rep
  refine WP.mono (addH_ok hH hC hV hM hF hf hb3 false I E (fun h => Bool.noConfusion h) (by rw [ku.1 _ (by decide)]; exact I.esi)) fun t It fr => ?_
  rw [← Int.two_mul] at It
  exact ⟨It, hF.tblAt hwr₀ hsp₀ tb (by rw [It.keep.2.1, It.keep.2.2, I.keep.2.1, I.keep.2.2]) fr⟩

/-- The invariant of the loop over round `i`'s combs at `jc`, `A` doubled from
`[z₀]P`: before the first entry (comb `nc` of round `st - 1`, with `z₀ = 0`),
or `A` holding the combs from `jc` up added; and the tables. -/
def HLoop (K : TCombCfg) (C : Curve) (P : Point C) (base : Addr) (size B st nc : Nat) (T : Addr)
    (tbl : List (List (Nat × Nat))) (s₀ : State) (i : Nat) (z₀ : Int) (jc : Nat) (s : State) : Prop :=
  ((i = st - 1 ∧ jc = nc ∧ z₀ = 0 ∧ HPre K base size s₀ (TCombCfg.hctr jc i) s) ∨
    ((i = st - 1 → jc < nc) ∧
      HCore K C P base size s₀ (z₀ + hPartT B K.w st nc i jc) (TCombCfg.hctr jc i) s)) ∧
  TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)

/-- One comb of round `i`, from the invariant at `jc = j`: the invariant at `j - 1`, with `ZF`
set at the round's last. -/
theorem stepLoop_ok {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc B : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {f : CombForm} (hf : FormOk C f) (hb3 : tmv C K.M.n base s₀ K.S.b3 = Fin.ofNat C.p (f.b3 C.b))
    (hsp : SpOk (K.stepH st nc f) (20 + Mont.mulDepth K.F)) {i : Nat} (hi : i < st) {z₀ : Int} {j : Nat} {s : State}
    (h1 : 1 ≤ j) (h2 : j ≤ nc) (L : HLoop K C P base size B st nc T tbl s₀ i z₀ j s) :
    WP isa (K.stepH st nc f) s fun t =>
      HLoop K C P base size B st nc T tbl s₀ i z₀ (j - 1) t ∧ t.zf = some (decide (j - 1 = 0)) := by
  have hnc8 := hH.nc8
  obtain e : TCombCfg.hctr (j - 1 + 1) i = TCombCfg.hctr j i := by rw [Nat.sub_add_cancel h1]
  obtain eP : z₀ + hPartT B K.w st nc i j + hDig B K.w st (j - 1) i =
      z₀ + hPartT B K.w st nc i (j - 1) := by
    rw [hPartT_step h1 h2]; omega_arith
  obtain hne : i = st - 1 → j - 1 < nc := fun _ => by omega_arith
  obtain ⟨L, tb⟩ := L
  rcases L with ⟨ei, ej, ez, Pt⟩ | ⟨hlt, It⟩
  · refine WP.mono (stepH_ok hH hC hV hpn hM hF hf hb3 hsp (z := z₀ + hPartT B K.w st nc i j) (c := j - 1)
      (by rw [e]; exact Pt) tb (fun _ => by rw [ej, hPartT_top, ez, Int.add_zero])
      (fun hf => absurd (by rw [ei, ej]) hf) hi (by omega_arith))
      fun t' ⟨⟨I', tb'⟩, z'⟩ => ⟨⟨.inr ⟨hne, by rw [eP] at I'; exact I'⟩, tb'⟩, z'⟩
  · refine WP.mono (stepH_ok hH hC hV hpn hM hF hf hb3 hsp (z := z₀ + hPartT B K.w st nc i j) (c := j - 1)
      (by rw [e]; exact It.toHPre) tb (fun hf => absurd hf ?_) (fun _ => by rw [e]; exact It) hi
      (by omega_arith))
      fun t' ⟨⟨I', tb'⟩, z'⟩ => ⟨⟨.inr ⟨hne, by rw [eP] at I'; exact I'⟩, tb'⟩, z'⟩
    unfold TCombCfg.hctr
    intro eq
    obtain hi' : i = st - 1 := by omega_arith
    obtain hj' := hlt hi'
    omega_arith

/-- The invariant at comb `jc` gives the scratch, `esi` and what changed. -/
theorem HLoop.pre {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size B st nc : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} {s₀ : State} {i : Nat} {z₀ : Int} {jc : Nat} {s : State}
    (L : HLoop K C P base size B st nc T tbl s₀ i z₀ jc s) : HPre K base size s₀ (TCombCfg.hctr jc i) s := by
  rcases L.1 with ⟨-, -, -, Pt⟩ | ⟨-, It⟩
  · exact Pt
  · exact It.toHPre

/-- A round's combs from the last down: their digits added to `A`. -/
theorem roundLoop_ok {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc B : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {f : CombForm} (hf : FormOk C f) (hb3 : tmv C K.M.n base s₀ K.S.b3 = Fin.ofNat C.p (f.b3 C.b))
    (hsp : SpOk (K.stepH st nc f) (20 + Mont.mulDepth K.F)) {i : Nat} (hi : i < st) {z₀ : Int} {s : State}
    (I : HLoop K C P base size B st nc T tbl s₀ i z₀ nc s) :
    WP isa (.loop (K.stepH st nc f) .ne) s fun t =>
      HCore K C P base size s₀ (z₀ + hRound B K.w st nc i) (TCombCfg.hctr 0 i) t ∧
        TblMem t T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) := by
  have hnc1 := hH.nc1
  refine countLoop_ok (Inv := HLoop K C P base size B st nc T tbl s₀ i z₀)
    (fun j t h1 h2 L => stepLoop_ok hH hC hV hpn hM hF hf hb3 hsp hi h1 h2 L)
    (fun t L => ?_) hnc1 I
  obtain ⟨L, tb⟩ := L
  rcases L with ⟨-, ej, -, -⟩ | ⟨-, It⟩
  · exact absurd ej (by omega_arith)
  · rw [hPartT_zero] at It; exact ⟨It, tb⟩

/-- The rounds' invariant before round `k - 1`, `A` doubled from `[hHi k]P`
(`HLoop` at comb `nc`), and after round `0`, `A = [hHi 0]P` and `esi = 0`. -/
def HRounds (K : TCombCfg) (C : Curve) (P : Point C) (base : Addr) (size B st nc : Nat) (T : Addr)
    (tbl : List (List (Nat × Nat))) (s₀ : State) (k : Nat) (s : State) : Prop :=
  if k = 0 then HCore K C P base size s₀ (hHi B K.w st nc 0) 0 s ∧
    TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)
  else HLoop K C P base size B st nc T tbl s₀ (k - 1) (2 * hHi B K.w st nc k) nc s

/-- `esi = nc + 2²² (i - 1)` from `esi = 2²² i`, with `ZF` clear. -/
theorem nextRound_ok (s : State) {i nc : Nat} (hi : 1 ≤ i) (hi10 : i < 1024) (hnc : nc < 256) (hnc1 : 1 ≤ nc)
    (g : s.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr 0 i)) :
    WP isa (.block [.alu .sub .esi (.imm (BitVec.ofNat 32 4194304)), .alu .add .esi (.imm (BitVec.ofNat 32 nc)),
      testCounter]) s fun t =>
      t.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr nc (i - 1)) ∧ t.zf = some false ∧ CKeeps [.esi] s t := by
  refine wp_subS rfl fun s₁ u₁ _ => wp_addS rfl fun s₂ u₂ _ => ?_
  obtain g₂ : s₂.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr nc (i - 1)) := by
    rw [u₂.gpr, u₁.gpr, g]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, TCombCfg.hctr]
    omega_arith
  refine wp_testCounter (by unfold TCombCfg.hctr; omega_arith) g₂ fun t f z => WP.block_nil
    ⟨by rw [f.gpr]; exact g₂, by rw [z, decide_eq_false (by unfold TCombCfg.hctr; omega_arith)], ?_⟩
  refine ⟨fun r hr => ?_, by rw [f.mem, u₂.mem, u₁.mem], by rw [f.rd, u₂.rd, u₁.rd], by rw [f.wr, u₂.wr, u₁.wr]⟩
  have hr' : r ≠ .esi := by simpa using hr
  rw [f.gpr, u₂.other r hr', u₁.other r hr']

/-- Round `k - 1`, and the doubling and counter for the next. -/
theorem roundH_ok {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc B : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {f : CombForm} (hf : FormOk C f) (hb3 : tmv C K.M.n base s₀ K.S.b3 = Fin.ofNat C.p (f.b3 C.b))
    (hsp : SpOk (K.roundH st nc f) (20 + Mont.mulDepth K.F)) {k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ st) {s : State}
    (I : HRounds K C P base size B st nc T tbl s₀ k s) :
    WP isa (K.roundH st nc f) s fun t =>
      HRounds K C P base size B st nc T tbl s₀ (k - 1) t ∧ t.zf = some (decide (k - 1 = 0)) := by
  have hst10 := hH.st10
  have hnc8 := hH.nc8
  have hnc1 := hH.nc1
  unfold TCombCfg.roundH
  rw [HRounds, ite_eq_right (by omega_arith : ¬ k = 0)] at I
  refine WP.seq (WP.mono (roundLoop_ok hH hC hV hpn hM hF hf hb3 (SpOk.ofLoop hsp.left) (i := k - 1)
    (by omega_arith) I) fun s₁ ⟨I₁, tb₁⟩ => ?_)
  obtain eH : 2 * hHi B K.w st nc k + hRound B K.w st nc (k - 1) = hHi B K.w st nc (k - 1) := by
    have e := hHi_step (B := B) (t := K.w) (s := st) (nc := nc) (r := k - 1) (by omega_arith)
    rw [Nat.sub_add_cancel h1] at e
    omega_arith
  rw [eH] at I₁
  refine WP.seq (wp_testCounter (by unfold TCombCfg.hctr; omega_arith) I₁.esi fun s₂ f₂ z₂ => WP.block_nil ?_)
  obtain I₂ := I₁.regs (rs := []) (fun _ h => nomatch h) (by decide) (by decide) (f₂.keeps []) f₂.mem
    (by rw [f₂.gpr]; exact I₁.esi)
  obtain tb₂ := tb₁.unch (by rw [f₂.rd, f₂.wr]) (fun _ _ _ _ => by rw [f₂.mem])
  refine WP.ite _ z₂ (fun h => ?_) (fun h => ?_)
  · obtain hk : k - 1 = 0 := by have := of_decide_eq_true h; unfold TCombCfg.hctr at this; omega_arith
    refine WP.block_nil ⟨?_, by rw [z₂, h, decide_eq_true hk]⟩
    rw [HRounds, ite_eq_left hk]
    rw [hk, show TCombCfg.hctr 0 0 = 0 from rfl] at I₂
    exact ⟨I₂, tb₂⟩
  · obtain hk : k - 1 ≠ 0 := by have := of_decide_eq_false h; unfold TCombCfg.hctr at this; omega_arith
    refine WP.seq (WP.mono (dblH_ok hH hC hV hM hF hf hb3 (SpOk.ofIteE hsp.right.right).left I₂ tb₂)
      fun s₃ ⟨I₃, tb₃⟩ => ?_)
    refine WP.mono (nextRound_ok s₃ (i := k - 1) (by omega_arith) (by omega_arith) hnc8 hnc1 I₃.esi)
      fun t ⟨gt, zt, kt⟩ => ⟨?_, ?_⟩
    · rw [HRounds, ite_eq_right hk]
      refine ⟨.inr ⟨fun e => by omega_arith, ?_⟩, tb₃.unch (by rw [kt.2.2.1, kt.2.2.2]) (fun _ _ _ _ => by rw [kt.2.1])⟩
      rw [hPartT_top, Int.add_zero]
      exact I₃.regs (rs := [.esi]) (fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..)
        (by decide) (by decide) kt.keeps kt.2.1 gt
    · rw [zt, decide_eq_false hk]

/-- The rounds' start: `esi = hctr nc (st - 1)`, before the first entry. -/
theorem combHInit_ok {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc B : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hH : HLay K size st nc) {s : State} (hs : Scr s base size (Mont.mulDepth K.F))
    (hF : TCombFixed K C base size s B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) :
    WP isa (.block [.mov .esi (.imm (BitVec.ofNat 32 (TCombCfg.hctr nc (st - 1))))]) s
      (HRounds K C P base size B st nc T tbl s st) :=
  wp_movi fun s₁ u₁ => WP.block_nil (by
    rw [HRounds, ite_eq_right (by have := hH.st1; omega_arith)]
    exact ⟨.inl ⟨rfl, rfl, by rw [hHi_top, Int.mul_zero],
      ⟨hs.of_keeps u₁.keeps (by decide), u₁.gpr,
        u₁.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..,
        by rw [u₁.mem]; exact Unch.refl _ _ _⟩⟩,
      hF.tbl.unch (by rw [u₁.rd, u₁.wr]) (fun _ _ _ _ => by rw [u₁.mem])⟩)

/-- After the rounds: `A = [hHi 0]P`. -/
theorem HRounds.done {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc B : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} {s₀ t : State} (hL : TCombLay K size)
    (hM : ModOkW K.M size C.p s₀.mem base) (I : HRounds K C P base size B st nc T tbl s₀ 0 t) :
    KeepRegs (powClob) s₀ t ∧ Unch base (combWx K) s₀.mem t.mem ∧
      ModOkW K.M size C.p t.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal t.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base t K.A.x) (tmv C K.M.n base t K.A.y) (tmv C K.M.n base t K.A.z)
        (zmul (hHi B K.w st nc 0) P) := by
  rw [HRounds, ite_eq_left rfl] at I
  exact ⟨I.1.keep, I.1.unch, I.1.toHPre.mod hL hM, I.1.lt, I.1.rep⟩

/-- Hamburg's signed comb: `A = [hHi 0]P` from the `w st nc` bits of `B` at
`K.bits`, reduced, with only the registers of `powClob` and the memory of
`combWx` changed. -/
theorem combH_ok {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc B : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size (Mont.mulDepth K.F))
    (hM : ModOkW K.M size C.p s.mem base)
    (hF : TCombFixed K C base size s B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {f : CombForm} (hf : FormOk C f) (hb3 : tmv C K.M.n base s K.S.b3 = Fin.ofNat C.p (f.b3 C.b))
    (hsp : SpOk (K.combH st nc f) (20 + Mont.mulDepth K.F)) :
    WP isa (K.combH st nc f) s fun s' => KeepRegs (powClob) s s' ∧ Unch base (combWx K) s.mem s'.mem ∧
      ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHi B K.w st nc 0) P) := by
  unfold TCombCfg.combH
  refine WP.seq (WP.mono (combHInit_ok (P := P) hH hs hF) fun s₁ I₀ => ?_)
  refine WP.mono (countLoop_ok (Inv := HRounds K C P base size B st nc T tbl s)
    (fun k t h1 h2 I => roundH_ok hH hC hV hpn hM hF hf hb3 (SpOk.ofLoop hsp.right) h1 h2 I)
    (fun t I => I) hH.st1 I₀) fun t I => HRounds.done hH.lay hM I

end VG.Proof.Weierstrass.X86.TCombH
