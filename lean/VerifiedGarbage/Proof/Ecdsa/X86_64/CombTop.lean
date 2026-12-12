module

public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombHJ
public import VerifiedGarbage.Proof.Weierstrass.HambTop
import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# x86-64: the signed comb with XYZZ additions and a narrower top comb, for `[k]G`

`Cfg.gMulGT`: the full combs of `gtab` (`combCfgGT`) and the top comb of
`gtop` (`topCfg`), XYZZ additions, the doubling for any `a`. Their layouts
(`tcombLayGT`, `tcombLayGTop`) are those of one configuration at an offset into the
table of bits (`cfgAt`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdsa.X86_64.Cfg
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open Spec.Weierstrass

variable {c : Cfg}

/-- `combCfgGT`'s slots, `w` teeth, `J` combs, `kb` bytes of bits at `off` into the table of bits. -/
def cfgAt (c : Cfg) (d : CombData) (s w J kb off : Nat) (ts : String) : TCombCfg :=
  { c.combCfgGT d s with w := w, J := J, kbytes := kb, bits := bitsAt c.n 0 + off, tsym := ts }

theorem combCfgGT_eq (c : Cfg) (d : CombData) (s : Nat) :
    c.combCfgGT d s = cfgAt c d s d.w (s * d.tbl.length) (d.w * (s * d.tbl.length)) 0 d.tsym := rfl

theorem topCfg_eq (c : Cfg) (d : CombData) {s : Nat} (hs : 1 ≤ s) (t : Nat) (ts : String) :
    (c.combCfgGT d s).topCfg s t ts = cfgAt c d s t s (t * s) (d.tbl.length * (d.w * s)) ts := by
  simp only [TCombCfg.topCfg, cfgAt, Cfg.combCfgGT, Cfg.combCfgG, Cfg.combCfg, bitsAt]
  rw [Nat.mul_div_cancel_left _ (by omega_using [hs])]

theorem combSlotsAt_eq (c : Cfg) (d : CombData) (s w J kb off : Nat) (ts : String) :
    combSlots (cfgAt c d s w J kb off ts).toComb = [AP, AP, ZERO, RX, RY,
      RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ].map c.sl := rfl

theorem combWAt_eq (c : Cfg) (d : CombData) (s w J kb off : Nat) (ts : String) :
    combW (cfgAt c d s w J kb off ts).toComb = combW (c.combCfg d).toComb := rfl

/-- The layout of `cfgAt`, its bits within `hPrep`'s table of `64 (n + 1)` bytes. -/
theorem tcombLayAt (hc : BaseCfgOk c) {d : CombData} {s w J kb off : Nat} {ts : String}
    (hn8 : c.n ≤ 8) (hw : 1 ≤ w ∧ w < 9) (hkb : kb ≤ w * J) (hJ : 1 ≤ J ∧ J ≤ 4096)
    (hfit : off + 4 * J ≤ 64 * c.n + 64) (hfitk : off + kb + 8 * ((w * J - kb + 7) / 8) ≤ 64 * c.n + 64) :
    TCombLay (cfgAt c d s w J kb off ts) size := by
  have hn := hc.n0
  have h7 := hc.n10
  obtain h9 : c.n ≠ 9 := by omega_arith
  have hb0 := bitsAt_eq c 0
  have hzw : (cfgAt c d s w J kb off ts).zw = (w * J - kb + 7) / 8 := rfl
  have hbits : (cfgAt c d s w J kb off ts).bits = bitsAt c.n 0 + off := rfl
  have hkbE : (cfgAt c d s w J kb off ts).kbytes = kb := rfl
  have hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by decide
  have hTMP := tmp_apart_hbits c h9
  refine ⟨⟨?_, rcbApart_of hn (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (lr := [AP, AP, RX, RY, RZ, TX, TY, TZ]) rfl rfl (by decide) (by decide), ?_,
    map_sl_nodup hn (l := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (by decide),
    by rw [TCombCfg.toComb_J]; exact hJ, ?_, ?_, ?_⟩, hw, hkb, ?_, ?_, ?_, ⟨hn, by show c.n ≤ 14; omega_arith⟩, ?_, ?_⟩
  · exact lay_map hc rfl rfl rfl (l := [AP, AP, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3,
      T4, T5, DX, DY, DZ]) (by decide)
  · exact map_sl_disj hn (l₁ := [AP, AP, ZERO])
      (l₂ := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (by decide)
  · rw [TCombCfg.toComb_J]; show bitsAt c.n 0 + off + 4 * J ≤ 8192; rw [hb0]; omega_arith
  · show bitsAt c.n 0 + off + 3 < 4096; rw [hb0]; omega_arith
  · intro w' hw'
    rw [combWAt_eq, combW_eq] at hw'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw'
    rw [TCombCfg.toComb_J]
    show bitsAt c.n 0 + off + 4 * J ≤ c.sl i ∨ c.sl i + 8 * c.n ≤ bitsAt c.n 0 + off
    by_cases hT : i = TMP
    · subst hT
      rcases hTMP with h | h
      · exact Or.inr (by omega_arith)
      · exact Or.inl (by omega_arith)
    · have := sl_below_bits c (hl i hi) 0 0 (.inl hT); exact Or.inr (by omega_arith)
  · rw [hzw, hbits]; show bitsAt c.n 0 + off + kb + 8 * ((w * J - kb + 7) / 8) ≤ 8192; rw [hb0]; omega_arith
  · intro w' hw'
    rw [combWAt_eq, combW_eq] at hw'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw'
    rw [hbits, hzw]
    by_cases hT : i = TMP
    · subst hT
      rcases hTMP with h | h
      · exact Or.inr (by dsimp only; omega_arith)
      · exact Or.inl (by dsimp only; omega_arith)
    · have := sl_below_bits c (hl i hi) 0 0 (.inl hT); exact Or.inr (by dsimp only; omega_arith)
  · intro x hx
    rw [hbits, hzw]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · refine Or.inr ?_
      rw [Nat.add_assoc]; exact sl_below_bits c (i := MP) (by decide) 0 (off + kb)
    · rw [combSlotsAt_eq] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have : ∀ i ∈ [AP, AP, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ],
        i < 45 := by decide
      refine Or.inr ?_
      rw [Nat.add_assoc]
      exact sl_below_bits c (this i hi) 0 (off + kb) (.inl fun h => by subst h; exact absurd hi (by decide))
  · show c.sl 21 = c.sl 20 + 8 * c.n
    simp (disch := sl_ne) only [sl_eq]; rw [Nat.mul_succ]; omega_using []
  · show 16 * c.n * 2 ^ (w - 1) < 2 ^ 31
    have : 2 ^ (w - 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega_arith)
    have : 16 * c.n * 2 ^ (w - 1) ≤ 16 * 9 * 2 ^ 7 := Nat.mul_le_mul (by omega_arith) this
    omega_arith

end VG.Proof.Ecdsa.X86_64
