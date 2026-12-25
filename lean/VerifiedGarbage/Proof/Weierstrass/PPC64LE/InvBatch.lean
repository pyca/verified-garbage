module

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.InvWords
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Divstep.State
import VerifiedGarbage.Proof.Divstep.Batch
import VerifiedGarbage.Proof.Divstep.Packed
import VerifiedGarbage.Proof.Bignum.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import VerifiedGarbage.Proof.Divstep.Tc
import Mathlib.Tactic.NormNum.Basic

/-!
# Inversion by divsteps on PPC64LE: a batch

The slots of the inversion (`InvLay`), the state of the divsteps in memory
(`IInv`), a batch's `59` divsteps on the low words (`words_ok`), and a batch:
the divsteps, then `f`, `g`, `a`, `b` updated by their matrix, as
`Divstep.batchS` (`batch_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE

open VG VG.PPC64LE VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Inv VG.Proof.Mont.PPC64LE
open VG.Proof.Bignum.PPC64LE (Keep WP.keep)
open VG.Proof.Mont (word off Outside wordsVal)
open VG.Proof.Weierstrass (Unch)

/-- The inversion's slots: the result, the input, the table's `6 n + 6` words and
the own working space's `n + 7`, apart from each other and from the modulus,
at offsets of whole words. -/
structure InvLay (P : InvCfg) (size : Nat) : Prop where
  n2 : 2 ≤ P.M.n
  n10 : P.M.n < 10
  acc : P.acc + 8 * P.M.n ≤ size
  base : P.base + 8 * P.M.n ≤ size
  tbl : P.tbl + 48 * (P.M.n + 1) ≤ size
  wk : P.wk + 8 * (P.M.n + 7) ≤ size
  mo : P.M.mo + 8 * P.M.n ≤ size
  acc4 : P.acc % 4 = 0
  base4 : P.base % 4 = 0
  tbl4 : P.tbl % 4 = 0
  wk4 : P.wk % 4 = 0
  mo4 : P.M.mo % 4 = 0
  tbl_wk : P.tbl + 48 * (P.M.n + 1) ≤ P.wk ∨ P.wk + 8 * (P.M.n + 7) ≤ P.tbl
  mo_tbl : P.M.mo + 8 * P.M.n ≤ P.tbl ∨ P.tbl + 48 * (P.M.n + 1) ≤ P.M.mo
  mo_wk : P.M.mo + 8 * P.M.n ≤ P.wk ∨ P.wk + 8 * (P.M.n + 7) ≤ P.M.mo
  base_tbl : P.base + 8 * P.M.n ≤ P.tbl ∨ P.tbl + 48 * (P.M.n + 1) ≤ P.base
  base_wk : P.base + 8 * P.M.n ≤ P.wk ∨ P.wk + 8 * (P.M.n + 7) ≤ P.base
  acc_tbl : P.acc + 8 * P.M.n ≤ P.tbl ∨ P.tbl + 48 * (P.M.n + 1) ≤ P.acc
  acc_mo : P.acc + 8 * P.M.n ≤ P.M.mo ∨ P.M.mo + 8 * P.M.n ≤ P.acc

/-- The slots, from the table and the own working space. -/
theorem slots (P : InvCfg) :
    P.L = P.M.n + 1 ∧ P.sF = P.tbl ∧ P.sG = P.tbl + 8 * P.M.n + 8 ∧ P.sA = P.tbl + 16 * P.M.n + 16 ∧
      P.sB = P.tbl + 24 * P.M.n + 24 ∧ P.sNF = P.tbl + 32 * P.M.n + 32 ∧ P.sNG = P.tbl + 40 * P.M.n + 40 ∧
      P.sT = P.wk ∧ P.sM = P.wk + 8 * P.M.n + 16 ∧ P.sE = P.wk + 8 * P.M.n + 48 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩ <;>
    simp only [InvCfg.L, InvCfg.sG, InvCfg.sA, InvCfg.sB, InvCfg.sNF, InvCfg.sNG, InvCfg.sM, InvCfg.sE] <;> omega

/-- The state of the divsteps in memory: `E = ~d` at `sE`, `f`, `g`, `a`, `b`
(two's complement, `n + 1` words). -/
structure IInv (P : InvCfg) (base : Addr) (I : Divstep.IState) (s : State) : Prop where
  d : word s.mem base P.sE = ~~~BitVec.ofInt 64 I.d
  f : (wordsVal s.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = I.f % ((2 ^ (64 * P.L) : Nat) : Int)
  g : (wordsVal s.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = I.g % ((2 ^ (64 * P.L) : Nat) : Int)
  a : (wordsVal s.mem base P.sA P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = I.a % ((2 ^ (64 * P.L) : Nat) : Int)
  b : (wordsVal s.mem base P.sB P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = I.b % ((2 ^ (64 * P.L) : Nat) : Int)

/-- The low word of numbers of `L` words congruent modulo `2^(64 L)`. -/
theorem low_cong {L : Nat} (hL : 1 ≤ L) {m : Mem} {base : Addr} {d : Nat} {x : Int}
    (h : (wordsVal m base d L : Int) % ((2 ^ (64 * L) : Nat) : Int) = x % ((2 ^ (64 * L) : Nat) : Int)) :
    ((word m base d).toNat : Int) % 2 ^ 64 = x % 2 ^ 64 := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  obtain hdvd : ((2 : Int) ^ 64) ∣ ((2 ^ (64 * (k + 1)) : Nat) : Int) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_dvd_pow 2 (by omega)
  obtain low : ((word m base d).toNat : Int) % 2 ^ 64 = (wordsVal m base d (k + 1) : Int) % 2 ^ 64 := by
    rw [wordsVal]; push_cast; rw [Int.add_mul_emod_self_left]
  rw [low, ← Int.emod_emod_of_dvd _ hdvd, h, Int.emod_emod_of_dvd _ hdvd]

/-- `omega` on the slots and the layout, named `eL` … `eE`, `n2`, `htbl`, `hwk`, `hsm`. -/
macro "slot_omega" : tactic =>
  `(tactic| ((try simp only [eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE] at *); omega))

/-- A batch's start: the low words of `f`, `g` at `[sT]`, `[sT + 8]`, and `r11 = E`. -/
theorem batchStart_ok {P : InvCfg} {s : State} {base : Addr} {size : Nat} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hF4 : P.sF % 4 = 0) (hG4 : P.sG % 4 = 0) (hT4 : P.sT % 4 = 0)
    (hE4 : P.sE % 4 = 0) (hF : P.sF + 8 ≤ size) (hG : P.sG + 8 ≤ size) (hT : P.sT + 16 ≤ size)
    (hE : P.sE + 8 ≤ size) :
    WP isa (.block P.batchStart) s fun t =>
      (t.mem = (s.mem.writeW (off base P.sT) (word s.mem base P.sF)).writeW (off base (P.sT + 8))
          (word (s.mem.writeW (off base P.sT) (word s.mem base P.sF)) base P.sG) ∧
        t.gpr .r11 = word t.mem base P.sE) ∧ Keep [.r4, .r11] s t := by
  refine WP.keep [.r4, .r11] ?_ rfl
  have a1 : (P.sT + 8) % 4 = 0 := by omega
  have b1 : P.sT + 8 + 8 ≤ size := by omega
  have b0 : P.sT + 8 ≤ size := by omega
  wsrun [InvCfg.batchStart, copy, ldw (base := base) (size := size), stw (base := base) (size := size), hs, h3,
    hF4, hG4, hT4, hE4, hF, hG, hE, a1, b0, b1]

/-- A batch's words: `59` divsteps from the low words of `f`, `g`, in chunks,
leave `E` and the matrix at `[sE]`, `[sM]`. -/
theorem words_ok {P : InvCfg} {base : Addr} {size : Nat} (hL : InvLay P size) {s : State} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) {I : Divstep.IState} (hI : IInv P base I s) (hd : |I.d| ≤ 2 ^ 30)
    (hf1 : I.f % 2 = 1) :
    WP isa (.block P.words) s fun t =>
      (word t.mem base P.sE = ~~~BitVec.ofInt 64 (Divstep.msteps 59 (Divstep.MSt.init I.d I.f I.g)).d ∧
        word t.mem base P.sM = BitVec.ofInt 64 (Divstep.msteps 59 (Divstep.MSt.init I.d I.f I.g)).u ∧
        word t.mem base (P.sM + 8) = BitVec.ofInt 64 (Divstep.msteps 59 (Divstep.MSt.init I.d I.f I.g)).v ∧
        word t.mem base (P.sM + 16) = BitVec.ofInt 64 (Divstep.msteps 59 (Divstep.MSt.init I.d I.f I.g)).q ∧
        word t.mem base (P.sM + 24) = BitVec.ofInt 64 (Divstep.msteps 59 (Divstep.MSt.init I.d I.f I.g)).r ∧
        Outside base P.wk (8 * (P.M.n + 7)) s.mem t.mem) ∧ Keep chunkRegs s t := by
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have hsm := hs.small
  have t4 := hL.tbl4; have w4 := hL.wk4; have tw := hL.tbl_wk
  set T0 := Divstep.MSt.init I.d I.f I.g with hT0
  have f0 : T0.f % 2 = 1 := hf1
  obtain odd : ∀ k, (Divstep.msteps k T0).f % 2 = 1 := Divstep.msteps_f_odd f0
  obtain dd : ∀ k, |(Divstep.msteps k T0).d| ≤ 2 ^ 30 + 2 * k := fun k => by
    have := Divstep.msteps_d T0 k
    rw [show T0.d = I.d from rfl] at this
    linarith
  rw [InvCfg.words]
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (batchStart_ok hs h3 (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)) fun s₁ ⟨⟨m₁, r₁⟩, k₁⟩ => ?_
  obtain hs₁ : Ws s₁ base size := k₁.kp.ws hs
  obtain h3₁ : s₁.gpr .r3 = off base 0 := by rw [k₁.gpr .r3 (by decide), h3]
  obtain O₁ : Outside base P.sT 16 s.mem s₁.mem := by
    rw [m₁]
    exact ((Proof.Mont.writeW_outside (d := P.sT) _ _ _ (by slot_omega)).mono (le_refl _) (by omega)).trans
      ((Proof.Mont.writeW_outside (d := P.sT + 8) _ _ _ (by slot_omega)).mono (by omega) (by omega))
  obtain c₁ : ChunkAt base P.sT P.sM 64 true T0 s₁ := by
    refine ⟨?_, ?_, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd h (by decide)⟩
    · rw [r₁, O₁.word (by slot_omega) (by slot_omega), hI.d]; rfl
    · rw [m₁, word_apart _ _ _ (by omega) (by slot_omega) (by slot_omega), Proof.Mont.word_writeW_self]
      exact low_cong (by omega) hI.f
    · rw [m₁, Proof.Mont.word_writeW_self, word_apart _ _ _ (by slot_omega) (by slot_omega) (by slot_omega)]
      exact low_cong (by omega) hI.g
  rw [WP.block_append_iff]
  refine WP.mono (pchunk_ok hs₁ h3₁ (n := 15) (K := 64) (last := false) ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) f0
    (by rw [show T0.d = I.d from rfl]; push_cast; linarith) c₁)
    fun s₂ ⟨d₂, u₂, v₂, q₂, r₂, w₂, k₂, o₂⟩ => ?_
  obtain hs₂ : Ws s₂ base size := k₂.kp.ws hs₁
  obtain h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr .r3 (by decide), h3₁]
  obtain ⟨f₂, g₂⟩ := w₂ rfl
  rw [WP.block_append_iff]
  refine WP.mono (pchunk_ok hs₂ h3₂ (n := 15) (K := 49) (first := false) (last := false) ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (odd 15)
    (by have := dd 15; norm_num at this ⊢; linarith)
    ⟨d₂, f₂, g₂, fun h => absurd h (by decide), fun _ => ⟨u₂, v₂, q₂, r₂⟩⟩)
    fun s₃ ⟨d₃, u₃, v₃, q₃, r₃, w₃, k₃, o₃⟩ => ?_
  obtain hs₃ : Ws s₃ base size := k₃.kp.ws hs₂
  obtain h3₃ : s₃.gpr .r3 = off base 0 := by rw [k₃.gpr .r3 (by decide), h3₂]
  obtain ⟨f₃, g₃⟩ := w₃ rfl
  rw [← Divstep.msteps_add] at d₃ u₃ v₃ q₃ r₃ f₃ g₃
  rw [WP.block_append_iff]
  refine WP.mono (pchunk_ok hs₃ h3₃ (n := 15) (K := 34) (first := false) (last := false) ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (odd 30)
    (by have := dd 30; norm_num at this ⊢; linarith)
    ⟨d₃, f₃, g₃, fun h => absurd h (by decide), fun _ => ⟨u₃, v₃, q₃, r₃⟩⟩)
    fun s₄ ⟨d₄, u₄, v₄, q₄, r₄, w₄, k₄, o₄⟩ => ?_
  obtain hs₄ : Ws s₄ base size := k₄.kp.ws hs₃
  obtain h3₄ : s₄.gpr .r3 = off base 0 := by rw [k₄.gpr .r3 (by decide), h3₃]
  obtain ⟨f₄, g₄⟩ := w₄ rfl
  rw [← Divstep.msteps_add] at d₄ u₄ v₄ q₄ r₄ f₄ g₄
  rw [WP.block_append_iff]
  refine WP.mono (pchunk_ok hs₄ h3₄ (n := 14) (K := 19) (first := false) (last := true) ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (odd 45)
    (by have := dd 45; norm_num at this ⊢; linarith)
    ⟨d₄, f₄, g₄, fun h => absurd h (by decide), fun _ => ⟨u₄, v₄, q₄, r₄⟩⟩)
    fun s₅ ⟨d₅, u₅, v₅, q₅, r₅, _, k₅, o₅⟩ => ?_
  rw [← Divstep.msteps_add] at d₅ u₅ v₅ q₅ r₅
  obtain hs₅ : Ws s₅ base size := k₅.kp.ws hs₄
  obtain h3₅ : s₅.gpr .r3 = off base 0 := by rw [k₅.gpr .r3 (by decide), h3₄]
  have e4 : P.sE % 4 = 0 := by slot_omega
  have e8 : P.sE + 8 ≤ size := by slot_omega
  refine wp_step (stw hs₅ h3₅ e4 e8) (WP.block_nil ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩)
  · simp only [wm, Proof.Mont.word_writeW_self]; exact d₅
  all_goals try (simp only [wm]; rw [word_apart _ _ _ (by slot_omega) (by slot_omega) (by slot_omega)])
  · exact u₅
  · exact v₅
  · exact q₅
  · exact r₅
  · simp only [wm]
    have span : ∀ {mm mm' : Mem}, Outside base P.sT (P.sM + 32 - P.sT) mm mm' →
        Outside base P.wk (8 * (P.M.n + 7)) mm mm' := fun h => h.mono (by slot_omega) (by slot_omega)
    exact ((((O₁.mono (by slot_omega) (by slot_omega)).trans (span o₂)).trans (span o₃)).trans
      ((span o₄).trans (span o₅))).trans ((Proof.Mont.writeW_outside (d := P.sE) _ _ _ (by slot_omega)).mono
        (by slot_omega) (by slot_omega))
  · exact ((((k₁.mono (by decide)).trans' k₂).trans' k₃).trans' k₄).trans' (k₅.trans' ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩)

/-- A coefficient of a batch's matrix is below `2^62` in magnitude. -/
theorem coef_natAbs {u : Int} (h : |u| ≤ 2 ^ 59) : (BitVec.ofInt 64 u).toInt.natAbs ≤ 2 ^ 62 := by
  rw [Divstep.toInt_small h]
  have := Int.natCast_natAbs u
  rw [abs_le] at h
  omega

/-- `[dst] = y / 2^59` modulo `2^(64 L)`, for `[src] ≡ y` with `|y| < 2^(64 L - 1)`
a multiple of `2^59`. -/
theorem shrM_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {dst src L : Nat} (hd4 : dst % 4 = 0) (hs4 : src % 4 = 0) (hL : 1 ≤ L)
    (hsrc : src + 8 * L ≤ size) (hdst : dst + 8 * L ≤ size) (hsep : dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst) {y z : Int}
    (hy : (wordsVal s.mem base src L : Int) % ((2 ^ (64 * L) : Nat) : Int) = y % ((2 ^ (64 * L) : Nat) : Int))
    (hy1 : -((2 ^ (64 * (L - 1)) * 2 ^ 63 : Nat) : Int) ≤ y) (hy2 : y < ((2 ^ (64 * (L - 1)) * 2 ^ 63 : Nat) : Int))
    (hz : y = 2 ^ 59 * z) :
    WP isa (.block (shr59 dst src L)) s fun t =>
      ((wordsVal t.mem base dst L : Int) % ((2 ^ (64 * L) : Nat) : Int) = z % ((2 ^ (64 * L) : Nat) : Int) ∧
        Outside base dst (8 * L) s.mem t.mem) ∧ Keep [.r0, .r4, .r5] s t := by
  refine WP.mono (shr59_ok hs h3 hd4 hs4 hL hsrc hdst hsep) fun t ⟨⟨e, O⟩, k⟩ => ⟨⟨?_, O⟩, k⟩
  obtain ⟨j, rfl⟩ : ∃ j, L = j + 1 := ⟨L - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hy1 hy2 ⊢
  obtain hQ : 2 ^ (64 * (j + 1)) = 2 * (2 ^ (64 * j) * 2 ^ 63) := by
    rw [Proof.Mont.pow64_succ, show (2 : Nat) ^ 64 = 2 * 2 ^ 63 from rfl]; ring
  rw [VG.Proof.Weierstrass.sext, Nat.add_sub_cancel, VG.Proof.Weierstrass.sgnW_top, hQ] at e
  rw [hQ] at hy ⊢
  exact Divstep.shr_nat (c := 2 ^ 59) (B := 2 ^ 64) rfl rfl (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    (by have := Proof.Mont.wordsVal_lt s.mem base src (j + 1); rw [hQ] at this; exact this) hy hy1 hy2 hz e

/-- Half a batch's update of `f`, `g`: `[dst] = ([w] f + [w'] g) / 2^59` (`L` words, signed). -/
theorem fHalf_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {w w' T x y dst L : Nat} {u v : Int} (hu : word s.mem base w = BitVec.ofInt 64 u)
    (hv : word s.mem base w' = BitVec.ofInt 64 v) (huv : |u| + |v| ≤ 2 ^ 59) (hL : 1 ≤ L)
    (hw4 : w % 4 = 0) (hw'4 : w' % 4 = 0) (hT4 : T % 4 = 0) (hx4 : x % 4 = 0) (hy4 : y % 4 = 0) (hd4 : dst % 4 = 0)
    (hw : w + 8 ≤ size) (hw' : w' + 8 ≤ size) (hx : x + 8 * L ≤ size) (hy : y + 8 * L ≤ size)
    (hT : T + 8 * L ≤ size) (hd : dst + 8 * L ≤ size)
    (hTx : T + 8 * L ≤ x ∨ x + 8 * L ≤ T) (hTy : T + 8 * L ≤ y ∨ y + 8 * L ≤ T)
    (hdT : dst + 8 * L ≤ T ∨ T + 8 * L ≤ dst) {p : Nat} {f g : Int}
    (hf : (wordsVal s.mem base x L : Int) % ((2 ^ (64 * L) : Nat) : Int) = f % ((2 ^ (64 * L) : Nat) : Int))
    (hg : (wordsVal s.mem base y L : Int) % ((2 ^ (64 * L) : Nat) : Int) = g % ((2 ^ (64 * L) : Nat) : Int))
    (hfb : |f| ≤ p) (hgb : |g| ≤ p) (hp : p < 2 ^ (64 * (L - 1))) (hdiv : 2 ^ 59 ∣ u * f + v * g) :
    WP isa (.block (linR w w' T x y L L ++ shr59 dst T L)) s fun t =>
      ((wordsVal t.mem base dst L : Int) % ((2 ^ (64 * L) : Nat) : Int) =
        ((u * f + v * g) / 2 ^ 59) % ((2 ^ (64 * L) : Nat) : Int) ∧
        Unch base [(T, 8 * L), (dst, 8 * L)] s.mem t.mem) ∧ Keep [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10] s t := by
  have hsm := hs.small
  obtain bu : |u| ≤ 2 ^ 59 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) huv
  obtain bv : |v| ≤ 2 ^ 59 := le_trans (le_add_of_nonneg_left (abs_nonneg _)) huv
  rw [WP.block_append_iff]
  refine WP.mono (linR_ok hs h3 (k := L) (K := L) (le_refl _) (by omega) hw4 hw'4 hT4 hx4 hy4 hw hw' hx hy hT hTx hTy
    (by rw [hu]; exact coef_natAbs bu) (by rw [hv]; exact coef_natAbs bv)) fun s₁ ⟨⟨e₁, O₁⟩, k₁⟩ => ?_
  rw [hu, hv, Divstep.toInt_small bu, Divstep.toInt_small bv, Divstep.cong_comb hf hg] at e₁
  obtain ⟨b1, b2⟩ := Divstep.comb_range (A := 2 ^ (64 * (L - 1))) huv hfb hgb hp
  refine WP.mono (shrM_ok (k₁.kp.ws hs) (by rw [k₁.gpr .r3 (by decide), h3]) (dst := dst) (src := T) hd4 hT4 hL hT hd
    hdT e₁ b1 b2 (Int.mul_ediv_cancel' hdiv).symm) fun t ⟨⟨e, O⟩, k⟩ =>
      ⟨⟨e, O₁.unch.trans O.unch⟩, k₁.trans' (k.mono (by decide))⟩

/-- Half a batch's update of `a`, `b`: `[dst] = mredRaw ([w] a + [w'] b)` (`n + 1` words, signed). -/
theorem abHalf_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {M : Impl.Mont.Mod} {p : Nat} (hM : Proof.Mont.ModOkW M size p s.mem base)
    {w w' T x y dst : Nat} {u v : Int} (hu : word s.mem base w = BitVec.ofInt 64 u)
    (hv : word s.mem base w' = BitVec.ofInt 64 v) (huv : |u| + |v| ≤ 2 ^ 59)
    (hw4 : w % 4 = 0) (hw'4 : w' % 4 = 0) (hT4 : T % 4 = 0) (hx4 : x % 4 = 0) (hy4 : y % 4 = 0) (hd4 : dst % 4 = 0)
    (hm4 : M.mo % 4 = 0) (hw : w + 8 ≤ size) (hw' : w' + 8 ≤ size) (hx : x + 8 * (M.n + 1) ≤ size)
    (hy : y + 8 * (M.n + 1) ≤ size) (hT : T + 8 * (M.n + 2) ≤ size) (hd : dst + 8 * (M.n + 1) ≤ size)
    (hTx : T + 8 * (M.n + 2) ≤ x ∨ x + 8 * (M.n + 1) ≤ T) (hTy : T + 8 * (M.n + 2) ≤ y ∨ y + 8 * (M.n + 1) ≤ T)
    (hdT : dst + 8 * (M.n + 1) ≤ T ∨ T + 8 * (M.n + 2) ≤ dst)
    (hTm : T + 8 * (M.n + 2) ≤ M.mo ∨ M.mo + 8 * M.n ≤ T) {a b : Int}
    (ha : (wordsVal s.mem base x (M.n + 1) : Int) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) =
      a % ((2 ^ (64 * (M.n + 1)) : Nat) : Int))
    (hb : (wordsVal s.mem base y (M.n + 1) : Int) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) =
      b % ((2 ^ (64 * (M.n + 1)) : Nat) : Int))
    (ha0 : |a| ≤ 2 * p) (hb0 : |b| ≤ 2 * p) :
    WP isa (.block (linR w w' T x y (M.n + 1) (M.n + 1) ++ mredS M dst T)) s fun t =>
      ((wordsVal t.mem base dst (M.n + 1) : Int) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) =
        Divstep.mredRaw p M.minv.toNat (u * a + v * b) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) ∧
        Unch base [(T, 8 * (M.n + 2)), (dst, 8 * (M.n + 1))] s.mem t.mem) ∧
        Keep [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10] s t := by
  have hsm := hs.small
  obtain bu : |u| ≤ 2 ^ 59 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) huv
  obtain bv : |v| ≤ 2 ^ 59 := le_trans (le_add_of_nonneg_left (abs_nonneg _)) huv
  rw [WP.block_append_iff]
  refine WP.mono (linR_ok hs h3 (k := M.n + 1) (K := M.n + 1) (le_refl _) (by omega) hw4 hw'4 hT4 hx4 hy4 hw hw' hx hy
    (by omega) (by omega) (by omega)
    (by rw [hu]; exact coef_natAbs bu) (by rw [hv]; exact coef_natAbs bv)) fun s₁ ⟨⟨e₁, O₁⟩, k₁⟩ => ?_
  rw [hu, hv, Divstep.toInt_small bu, Divstep.toInt_small bv, Divstep.cong_comb ha hb] at e₁
  obtain hM₁ := hM.unch O₁.unch (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega) hs.nowrap
  obtain hT' : |u * a + v * b| ≤ 2 ^ 63 * (p : Int) := by
    have := Divstep.comb_le huv ha0 hb0
    obtain hp0 : (0 : Int) ≤ p := Int.natCast_nonneg _
    exact le_trans this (by linarith)
  refine WP.mono (mredS_ok (k₁.kp.ws hs) (by rw [k₁.gpr .r3 (by decide), h3]) hM₁ hd4 hT4 hm4 hT hd hTm hdT hT' e₁)
    fun t ⟨⟨e, O⟩, k⟩ => ⟨⟨e, ?_⟩, k₁.trans' (k.mono (by decide))⟩
  refine Unch.cover (O₁.unch.trans O) ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, exists_eq_or_imp, exists_eq_left]
  omega

/-- A batch's update of `f`, `g`, by the matrix at `[sM]`. -/
theorem fgUpd_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hp : p < 2 ^ (64 * P.M.n)) {u v q r f g : Int}
    (hU : word s.mem base P.sM = BitVec.ofInt 64 u) (hV : word s.mem base (P.sM + 8) = BitVec.ofInt 64 v)
    (hQ : word s.mem base (P.sM + 16) = BitVec.ofInt 64 q) (hR : word s.mem base (P.sM + 24) = BitVec.ofInt 64 r)
    (huv : |u| + |v| ≤ 2 ^ 59) (hqr : |q| + |r| ≤ 2 ^ 59)
    (hF : (wordsVal s.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = f % ((2 ^ (64 * P.L) : Nat) : Int))
    (hG : (wordsVal s.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = g % ((2 ^ (64 * P.L) : Nat) : Int))
    (hf : |f| ≤ p) (hg : |g| ≤ p) (hdf : 2 ^ 59 ∣ u * f + v * g) (hdg : 2 ^ 59 ∣ q * f + r * g) :
    WP isa (.block P.fgUpdate) s fun t =>
      ((wordsVal t.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        ((u * f + v * g) / 2 ^ 59) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      (wordsVal t.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        ((q * f + r * g) / 2 ^ 59) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      Unch base [(P.sF, 16 * P.L), (P.sNF, 16 * P.L), (P.sT, 8 * P.L)] s.mem t.mem) ∧
      Keep [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10] s t := by
  have hsm := hs.small
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have t4 := hL.tbl4; have w4 := hL.wk4
  have tw := hL.tbl_wk
  obtain hp' : p < 2 ^ (64 * (P.L - 1)) := by rw [eL, Nat.add_sub_cancel]; exact hp
  rw [InvCfg.fgUpdate, show ∀ (a b c d e f : List Instr), a ++ b ++ c ++ d ++ e ++ f = (a ++ b) ++ ((c ++ d) ++ (e ++ f))
    from fun _ _ _ _ _ _ => by simp only [List.append_assoc], WP.block_append_iff]
  refine WP.mono (fHalf_ok hs h3 hU hV huv (L := P.L) (T := P.sT) (x := P.sF) (y := P.sG) (dst := P.sNF) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) hF hG hf hg hp' hdf) fun s₁ ⟨⟨e₁, U₁⟩, k₁⟩ => ?_
  obtain hs₁ : Ws s₁ base size := k₁.kp.ws hs
  obtain h3₁ : s₁.gpr .r3 = off base 0 := by rw [k₁.gpr .r3 (by decide), h3]
  obtain rd : ∀ d, (∀ w ∈ [(P.sT, 8 * P.L), (P.sNF, 8 * P.L)], d + 8 ≤ w.1 ∨ w.1 + w.2 ≤ d) → d + 8 ≤ size →
      word s₁.mem base d = word s.mem base d := fun d hd hd' => U₁.word hd (by omega)
  obtain rF : wordsVal s₁.mem base P.sF P.L = wordsVal s.mem base P.sF P.L :=
    U₁.wordsVal (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)
  obtain rG : wordsVal s₁.mem base P.sG P.L = wordsVal s.mem base P.sG P.L :=
    U₁.wordsVal (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)
  rw [WP.block_append_iff]
  refine WP.mono (fHalf_ok hs₁ h3₁ (w := P.sM + 16) (w' := P.sM + 24)
    (by rw [rd _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)]; exact hQ)
    (by rw [rd _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)]; exact hR) hqr (L := P.L) (T := P.sT) (x := P.sF) (y := P.sG) (dst := P.sNG)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by rw [rF]; exact hF) (by rw [rG]; exact hG) hf hg hp' hdg)
    fun s₂ ⟨⟨e₂, U₂⟩, k₂⟩ => ?_
  obtain hs₂ : Ws s₂ base size := k₂.kp.ws hs₁
  obtain h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr .r3 (by decide), h3₁]
  obtain rNF : wordsVal s₂.mem base P.sNF P.L = wordsVal s₁.mem base P.sNF P.L :=
    U₂.wordsVal (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok P.L hs₂ h3₂ (o := P.sF) (a := P.sNF) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega)) fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain rNG : wordsVal s₃.mem base P.sNG P.L = wordsVal s₂.mem base P.sNG P.L :=
    O₃.wordsVal (by slot_omega) (by slot_omega)
  refine WP.mono (copy_ok P.L (k₃.ws hs₂) (k₃.at h3₂) (o := P.sG) (a := P.sNG) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega)) fun t ⟨e₄, k₄, O₄⟩ => ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [O₄.wordsVal (by slot_omega) (by slot_omega), e₃, rNF]; exact e₁
  · rw [e₄, rNG]; exact e₂
  · refine Unch.cover (((U₁.trans U₂).trans O₃.unch).trans O₄.unch) ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, exists_eq_or_imp, exists_eq_left]
    slot_omega
  · exact ((k₁.trans' k₂).trans' (k₃.keep.mono (by decide))).trans' (k₄.keep.mono (by decide))

/-- A batch's update of `a`, `b`, by the matrix at `[sM]`. -/
theorem abUpd_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hM : Proof.Mont.ModOkW P.M size p s.mem base) {u v q r a b : Int}
    (hU : word s.mem base P.sM = BitVec.ofInt 64 u) (hV : word s.mem base (P.sM + 8) = BitVec.ofInt 64 v)
    (hQ : word s.mem base (P.sM + 16) = BitVec.ofInt 64 q) (hR : word s.mem base (P.sM + 24) = BitVec.ofInt 64 r)
    (huv : |u| + |v| ≤ 2 ^ 59) (hqr : |q| + |r| ≤ 2 ^ 59)
    (hA : (wordsVal s.mem base P.sA P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = a % ((2 ^ (64 * P.L) : Nat) : Int))
    (hB : (wordsVal s.mem base P.sB P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = b % ((2 ^ (64 * P.L) : Nat) : Int))
    (ha : |a| ≤ 2 * p) (hb : |b| ≤ 2 * p) :
    WP isa (.block P.abUpdate) s fun t =>
      ((wordsVal t.mem base P.sA P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        Divstep.mredRaw p P.M.minv.toNat (u * a + v * b) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      (wordsVal t.mem base P.sB P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        Divstep.mredRaw p P.M.minv.toNat (q * a + r * b) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      Unch base [(P.sA, 16 * P.L), (P.sNF, 8 * P.L), (P.sT, 8 * (P.M.n + 2))] s.mem t.mem) ∧
      Keep [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10] s t := by
  have hsm := hs.small
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have t4 := hL.tbl4; have w4 := hL.wk4
  have tw := hL.tbl_wk; have mt := hL.mo_tbl; have mw := hL.mo_wk; have m4 := hL.mo4; have hmo := hL.mo
  rw [InvCfg.abUpdate, show ∀ (a b c d e : List Instr), a ++ b ++ c ++ d ++ e = (a ++ b) ++ ((c ++ d) ++ e)
    from fun _ _ _ _ _ => by simp only [List.append_assoc], WP.block_append_iff]
  refine WP.mono (abHalf_ok hs h3 hM hU hV huv (T := P.sT) (x := P.sA) (y := P.sB) (dst := P.sNF) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) m4 (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) hA hB ha hb) fun s₁ ⟨⟨e₁, U₁⟩, k₁⟩ => ?_
  obtain hs₁ : Ws s₁ base size := k₁.kp.ws hs
  obtain h3₁ : s₁.gpr .r3 = off base 0 := by rw [k₁.gpr .r3 (by decide), h3]
  obtain hM₁ := hM.unch U₁ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega) hn
  obtain rd : ∀ d, (∀ w ∈ [(P.sT, 8 * (P.M.n + 2)), (P.sNF, 8 * (P.M.n + 1))], d + 8 ≤ w.1 ∨ w.1 + w.2 ≤ d) →
      d + 8 ≤ size → word s₁.mem base d = word s.mem base d := fun d hd hd' => U₁.word hd (by omega)
  obtain rA : wordsVal s₁.mem base P.sA (P.M.n + 1) = wordsVal s.mem base P.sA (P.M.n + 1) :=
    U₁.wordsVal (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)
  obtain rB : wordsVal s₁.mem base P.sB (P.M.n + 1) = wordsVal s.mem base P.sB (P.M.n + 1) :=
    U₁.wordsVal (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)
  rw [eL] at hA hB
  rw [WP.block_append_iff]
  refine WP.mono (abHalf_ok hs₁ h3₁ hM₁ (w := P.sM + 16) (w' := P.sM + 24)
    (by rw [rd _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)]; exact hQ)
    (by rw [rd _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)]; exact hR) hqr (T := P.sT) (x := P.sA) (y := P.sB) (dst := P.sB)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) m4 (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by rw [rA]; exact hA) (by rw [rB]; exact hB) ha hb)
    fun s₂ ⟨⟨e₂, U₂⟩, k₂⟩ => ?_
  obtain hs₂ : Ws s₂ base size := k₂.kp.ws hs₁
  obtain h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr .r3 (by decide), h3₁]
  obtain rNF : wordsVal s₂.mem base P.sNF (P.M.n + 1) = wordsVal s₁.mem base P.sNF (P.M.n + 1) :=
    U₂.wordsVal (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)
  refine WP.mono (copy_ok P.L hs₂ h3₂ (o := P.sA) (a := P.sNF) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega)) fun t ⟨e₃, k₃, O₃⟩ => ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [e₃, eL, rNF]; exact e₁
  · rw [eL, O₃.wordsVal (by slot_omega) (by slot_omega)]; exact e₂
  · refine Unch.cover ((U₁.trans U₂).trans O₃.unch) ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, exists_eq_or_imp, exists_eq_left]
    slot_omega
  · exact (k₁.trans' k₂).trans' (k₃.keep.mono (by decide))

/-- `omega` on a frame's list of regions, from the slots. -/
macro "cover_omega" : tactic =>
  `(tactic| (simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]; slot_omega))

/-- The registers a batch writes. -/
abbrev batchRegs : List Reg := [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12, .r31]

/-- A batch: `59` divsteps, `f`, `g`, `a`, `b` updated as `Divstep.batchS`,
the count `r31` less one. -/
theorem batch_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hM : Proof.Mont.ModOkW P.M size p s.mem base) {I : Divstep.IState}
    (hI : IInv P base I s) (hd : |I.d| ≤ 2 ^ 30) (hf1 : I.f % 2 = 1) (hf : |I.f| ≤ p) (hg : |I.g| ≤ p)
    (ha : |I.a| ≤ 2 * p) (hb : |I.b| ≤ 2 * p) {j : Nat} (hj : 1 ≤ j) (hj' : j < 2 ^ 64)
    (hc : s.gpr .r31 = BitVec.ofNat 64 j) :
    WP isa P.batch s fun t =>
      (IInv P base (Divstep.batchS 59 p P.M.minv.toNat I) t ∧ t.gpr .r31 = BitVec.ofNat 64 (j - 1) ∧
        Unch base [(P.tbl, 48 * P.L), (P.wk, 8 * (P.M.n + 7))] s.mem t.mem) ∧ Keep batchRegs s t := by
  have hsm := hs.small
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have t4 := hL.tbl4; have w4 := hL.wk4
  have tw := hL.tbl_wk; have mt := hL.mo_tbl; have mw := hL.mo_wk; have hmo := hL.mo
  obtain hp : p < 2 ^ (64 * P.M.n) := hM.val ▸ Proof.Mont.wordsVal_lt _ _ _ _
  obtain ⟨buv, bqr⟩ := Divstep.msteps_bnd I.d I.f I.g 59
  obtain ⟨mf, mg⟩ := Divstep.msteps_mat (d := I.d) (g := I.g) hf1 59
  rw [InvCfg.batch, List.append_assoc (P.words ++ _), List.append_assoc P.words, WP.block_append_iff]
  refine WP.mono (words_ok hL hs h3 hI hd hf1) fun s₂ ⟨⟨hD, hU, hV, hQ, hR, O₂⟩, k₂⟩ => ?_
  obtain hs₂ : Ws s₂ base size := k₂.kp.ws hs
  obtain h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr .r3 (by decide), h3]
  obtain hM₂ := hM.unch O₂.unch (by cover_omega) hn
  rw [WP.block_append_iff]
  refine WP.mono (fgUpd_ok hL hs₂ h3₂ hp hU hV hQ hR buv bqr
    (by rw [O₂.wordsVal (by slot_omega) (by slot_omega)]; exact hI.f)
    (by rw [O₂.wordsVal (by slot_omega) (by slot_omega)]; exact hI.g) hf hg ⟨_, mf.symm⟩ ⟨_, mg.symm⟩)
    fun s₃ ⟨⟨eF₃, eG₃, U₃⟩, k₃⟩ => ?_
  obtain hs₃ : Ws s₃ base size := k₃.kp.ws hs₂
  obtain h3₃ : s₃.gpr .r3 = off base 0 := by rw [k₃.gpr .r3 (by decide), h3₂]
  obtain hM₃ := hM₂.unch U₃ (by cover_omega) hn
  rw [WP.block_append_iff]
  refine WP.mono (abUpd_ok hL hs₃ h3₃ hM₃
    (by rw [U₃.word (by cover_omega) (by slot_omega)]; exact hU)
    (by rw [U₃.word (by cover_omega) (by slot_omega)]; exact hV)
    (by rw [U₃.word (by cover_omega) (by slot_omega)]; exact hQ)
    (by rw [U₃.word (by cover_omega) (by slot_omega)]; exact hR) buv bqr
    (by rw [U₃.wordsVal (by cover_omega) (by slot_omega), O₂.wordsVal (by slot_omega) (by slot_omega)]; exact hI.a)
    (by rw [U₃.wordsVal (by cover_omega) (by slot_omega), O₂.wordsVal (by slot_omega) (by slot_omega)]; exact hI.b)
    ha hb) fun s₄ ⟨⟨eA₄, eB₄, U₄⟩, k₄⟩ => ?_
  obtain c₄ : s₄.gpr .r31 = BitVec.ofNat 64 j := by
    rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide), hc]
  refine wp_step (exec_subi (by decide) (by decide)) (WP.block_nil ?_)
  obtain e31 : s₄.gpr .r31 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (j - 1) := by
    rw [c₄]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [e31]
  obtain kw := Keep.write s₄ .r31 (BitVec.ofNat 64 (j - 1))
  have mt : (s₄.write .r31 (BitVec.ofNat 64 (j - 1))).mem = s₄.mem := rfl
  have ct : (s₄.write .r31 (BitVec.ofNat 64 (j - 1))).gpr .r31 = BitVec.ofNat 64 (j - 1) := by
    simp only [write_gpr, ite_true]
  generalize s₄.write .r31 (BitVec.ofNat 64 (j - 1)) = t at kw mt ct ⊢
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ct, ?_⟩, ?_⟩
  · simp only [Divstep.batchS]
    rw [mt, U₄.word (by cover_omega) (by slot_omega), U₃.word (by cover_omega) (by slot_omega)]; exact hD
  · simp only [Divstep.batchS]
    rw [mt, U₄.wordsVal (by cover_omega) (by slot_omega)]; exact eF₃
  · simp only [Divstep.batchS]
    rw [mt, U₄.wordsVal (by cover_omega) (by slot_omega)]; exact eG₃
  · simp only [Divstep.batchS]
    rw [mt]; exact eA₄
  · simp only [Divstep.batchS]
    rw [mt]; exact eB₄
  · rw [mt]; exact Unch.cover ((O₂.unch.trans U₃).trans U₄) (by cover_omega)
  · exact (((k₂.mono (by decide)).trans' (k₃.mono (by decide))).trans' (k₄.mono (by decide))).trans'
      (kw.mono (by decide))

end VG.Proof.Weierstrass.PPC64LE
