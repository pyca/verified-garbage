module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvBatchStart
public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvRed
public import VerifiedGarbage.Proof.Divstep.TcS
public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvPacked
public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvSpec
import VerifiedGarbage.Proof.Divstep.Tc
import VerifiedGarbage.Proof.Divstep.Batch
import VerifiedGarbage.Proof.Weierstrass.AArch64.InvWords
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AArch64.CallInline
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Weierstrass.AArch64.Loop
import Mathlib.Tactic.LinearCombination
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Lit
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inversion by divsteps on AArch64: a batch

The signed linear combinations of a batch as integers modulo the words'
range (`linM_ok`), the shift by 59 of a multiple of `2^59` (`shrM_ok`), and a
batch: `59` divsteps on the low words, then `f`, `g`, `a`, `b` updated by
their matrix, as `Divstep.batch` (`batch_ok`). For `InvCfg.inv`, the same with
`a`, `b` signed in `n + 1` words: two functions update both numbers of a pair
in place, a word of each at a time (`updRow_ok`), the first dividing them by
`2^59` (`fgFn_ok`) and the second reducing them by one word of Montgomery
reduction, left signed (`abFn_ok`, `Divstep.mredRaw`); a signed number in
`(-p, 2p)` is brought into `[0, p)` at the end (`normC_ok`, `Divstep.norm`),
and a batch is as `Divstep.batchS` (`batchS_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

/-- `[T] = u [x] + v [y]` modulo `2^(64 K)`, for words `u`, `v` (signed) in `w`, `w'`. -/
theorem linM_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (h12 : s.gpr .x12 = 0)
    {w w' : Reg} (hw : w ∉ [Reg.x0, .x2, .x3, .x8, .x9, .x10, .x12, .x16, .x17])
    (hw' : w' ∉ [Reg.x0, .x2, .x3, .x8, .x9, .x10, .x12, .x16, .x17])
    {T x y k K : Nat} (h1 : 1 ≤ k) (hkK : k ≤ K) (hK : 2 ≤ K) (hk' : K ≤ k + 1)
    (hx : x + 8 * k ≤ size) (hx8 : x % 8 = 0) (hy : y + 8 * k ≤ size) (hy8 : y % 8 = 0)
    (hT : T + 8 * K ≤ size) (hT8 : T % 8 = 0)
    (hTx : T + 8 * K ≤ x ∨ x + 8 * k ≤ T) (hTy : T + 8 * K ≤ y ∨ y + 8 * k ≤ T) :
    WP isa (.block (maskOf .x16 w ++ maskOf .x17 w' ++ lin w w' .x16 .x17 T x y k K)) s fun t =>
      (wordsVal t.mem base T K : Int) % ((2 ^ (64 * K) : Nat) : Int) =
        ((s.gpr w).toInt * wordsVal s.mem base x k + (s.gpr w').toInt * wordsVal s.mem base y k) %
          ((2 ^ (64 * K) : Nat) : Int) ∧
      KeepRegs [.x2, .x3, .x8, .x9, .x10, .x16, .x17] s t ∧ Outside base T (8 * K) s.mem t.mem := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw hw'
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (maskOf_ok s (d := .x16) (r := w) h12 (by decide)) fun s₁ ⟨g₁, m₁, k₁, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (maskOf_ok s₁ (d := .x17) (r := w') (by rw [k₁.gpr _ (by decide), h12]) (by decide))
    fun s₂ ⟨g₂, m₂, k₂, _⟩ => ?_
  obtain hs₂ := (hs.of_keeps k₁ (by decide)).of_keeps k₂ (by decide)
  obtain ew : s₂.gpr w = s.gpr w := by
    rw [k₂.gpr _ (by simp [hw.2.2.2.2.2.2.2.2]), k₁.gpr _ (by simp [hw.2.2.2.2.2.2.2.1])]
  obtain ew' : s₂.gpr w' = s.gpr w' := by
    rw [k₂.gpr _ (by simp [hw'.2.2.2.2.2.2.2.2]), k₁.gpr _ (by simp [hw'.2.2.2.2.2.2.2.1])]
  obtain g₁' : (s₂.gpr .x16).toNat = sgnW (s.gpr w) := by rw [k₂.gpr _ (by decide), g₁]
  obtain g₂' : (s₂.gpr .x17).toNat = sgnW (s.gpr w') := by rw [g₂, k₁.gpr _ (by simp [hw'.2.2.2.2.2.2.2.1])]
  obtain m₂' : s₂.mem = s.mem := by rw [k₂.mem, k₁.mem]
  refine WP.mono (lin_ok hs₂ (w := w) (w' := w') (mw := .x16) (mw' := .x17)
    (by simp [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1])
    (by simp [hw'.1, hw'.2.1, hw'.2.2.1, hw'.2.2.2.1, hw'.2.2.2.2.1, hw'.2.2.2.2.2.1])
    (by decide) (by decide) (by rw [k₂.gpr _ (by decide)]; exact m₁) m₂
    (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide), h12]) h1 hkK hK hk' hx hx8 hy hy8 hT hT8 hTx hTy)
    fun t ⟨e, kt, O⟩ => ⟨?_, ((Keeps.regs k₁).mono (by decide)).trans (((Keeps.regs k₂).mono (by decide)).trans
      (kt.mono (by decide))), by rw [← m₂']; exact O⟩
  rw [masked_sgn g₁', masked_sgn g₂', ew, ew', m₂'] at e
  obtain e' := congrArg (Nat.cast : Nat → Int) e
  push_cast at e'
  rw [← Divstep.toInt_sgn, ← Divstep.toInt_sgn]
  refine Divstep.lin_words (X' := wordsVal s.mem base x (K - 1)) (Y' := wordsVal s.mem base y (K - 1)) ?_ ?_ ?_
  · have := shifted_cong s.mem base x (k := k) (K := K) (by omega_using [hk']) (by omega_using [hK]); push_cast at this; exact this
  · have := shifted_cong s.mem base y (k := k) (K := K) (by omega_using [hk']) (by omega_using [hK]); push_cast at this; exact this
  · push_cast; convert e' using 3

/-! ## The shift -/

/-- `[dst] = y / 2^59` modulo `2^(64 L)`, for `[src] ≡ y` with `|y| < 2^(64 L - 1)`
a multiple of `2^59`. -/
theorem shrM_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (h12 : s.gpr .x12 = 0)
    {dst src L : Nat} (hL : 1 ≤ L)
    (hsrc : src + 8 * L ≤ size) (hs8 : src % 8 = 0) (hdst : dst + 8 * L ≤ size) (hd8 : dst % 8 = 0)
    (hsep : dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst) {y z : Int}
    (hy : (wordsVal s.mem base src L : Int) % ((2 ^ (64 * L) : Nat) : Int) = y % ((2 ^ (64 * L) : Nat) : Int))
    (hy1 : -((2 ^ (64 * (L - 1)) * 2 ^ 63 : Nat) : Int) ≤ y) (hy2 : y < ((2 ^ (64 * (L - 1)) * 2 ^ 63 : Nat) : Int))
    (hz : y = 2 ^ 59 * z) :
    WP isa (.block (shr59 dst src L)) s fun t =>
      (wordsVal t.mem base dst L : Int) % ((2 ^ (64 * L) : Nat) : Int) = z % ((2 ^ (64 * L) : Nat) : Int) ∧
      KeepRegs [.x2, .x3, .x8, .x9] s t ∧ Outside base dst (8 * L) s.mem t.mem := by
  refine WP.mono (shr59_ok hs h12 hL hsrc hs8 hdst hd8 hsep) fun t ⟨e, k, O⟩ => ⟨?_, k, O⟩
  obtain ⟨j, rfl⟩ : ∃ j, L = j + 1 := ⟨L - 1, by omega_using [hL]⟩
  simp only [Nat.add_sub_cancel] at hy1 hy2 ⊢
  obtain hQ : 2 ^ (64 * (j + 1)) = 2 * (2 ^ (64 * j) * 2 ^ 63) := by
    rw [pow64_succ, show (2 : Nat) ^ 64 = 2 * 2 ^ 63 from rfl]; ring
  rw [sext, Nat.add_sub_cancel, sgnW_top, hQ] at e
  rw [hQ] at hy ⊢
  exact Divstep.shr_nat (c := 2 ^ 59) (B := 2 ^ 64) rfl rfl (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    (by have := wordsVal_lt s.mem base src (j + 1); rw [hQ] at this; exact this) hy hy1 hy2 hz e

theorem modOk_out {M : Mod} {size p : Nat} {mem mem' : Mem} {base : Addr} (hM : ModOkA M size p mem base) {o len : Nat}
    (hO : Outside base o len mem mem') (hsep : o + len ≤ M.mo ∨ M.mo + 8 * M.n ≤ o) (hn : base.toNat + size ≤ 2 ^ 64) :
    ModOkA M size p mem' base :=
  ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep, by rw [hO.wordsVal (by omega_using [hsep]) (by have := hM.mo; omega_using [hn, this])]; exact hM.val,
    hM.inv, hM.red, hM.call⟩

/-- Half a batch's update of `f`, `g`: `[dst] = (u f + v g) / 2^59` (`L` words, signed). -/
theorem fHalf_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (h12 : s.gpr .x12 = 0)
    {w w' : Reg} (hw : w ∉ [Reg.x0, .x2, .x3, .x8, .x9, .x10, .x12, .x16, .x17])
    (hw' : w' ∉ [Reg.x0, .x2, .x3, .x8, .x9, .x10, .x12, .x16, .x17])
    {u v : Int} (hu : s.gpr w = BitVec.ofInt 64 u) (hv : s.gpr w' = BitVec.ofInt 64 v) (huv : |u| + |v| ≤ 2 ^ 59)
    {T x y dst L : Nat} (hL : 2 ≤ L) (hx : x + 8 * L ≤ size) (hx8 : x % 8 = 0) (hy : y + 8 * L ≤ size)
    (hy8 : y % 8 = 0) (hT : T + 8 * L ≤ size) (hT8 : T % 8 = 0) (hd : dst + 8 * L ≤ size) (hd8 : dst % 8 = 0)
    (hTx : T + 8 * L ≤ x ∨ x + 8 * L ≤ T) (hTy : T + 8 * L ≤ y ∨ y + 8 * L ≤ T)
    (hdT : dst + 8 * L ≤ T ∨ T + 8 * L ≤ dst) {p : Nat} {f g : Int}
    (hf : (wordsVal s.mem base x L : Int) % ((2 ^ (64 * L) : Nat) : Int) = f % ((2 ^ (64 * L) : Nat) : Int))
    (hg : (wordsVal s.mem base y L : Int) % ((2 ^ (64 * L) : Nat) : Int) = g % ((2 ^ (64 * L) : Nat) : Int))
    (hfb : |f| ≤ p) (hgb : |g| ≤ p) (hp : p < 2 ^ (64 * (L - 1))) (hdiv : 2 ^ 59 ∣ u * f + v * g) :
    WP isa (.block ((maskOf .x16 w ++ maskOf .x17 w' ++ lin w w' .x16 .x17 T x y L L) ++ shr59 dst T L)) s
      fun t =>
        (wordsVal t.mem base dst L : Int) % ((2 ^ (64 * L) : Nat) : Int) =
          ((u * f + v * g) / 2 ^ 59) % ((2 ^ (64 * L) : Nat) : Int) ∧
        KeepRegs [.x2, .x3, .x8, .x9, .x10, .x16, .x17] s t ∧ Unch base [(T, 8 * L), (dst, 8 * L)] s.mem t.mem := by
  have hn := hs.nowrap
  rw [WP.block_append_iff]
  refine WP.mono (linM_ok hs h12 hw hw' (k := L) (K := L) (by omega_using [hL]) (Nat.le_refl _) hL (by omega_using []) hx hx8 hy hy8
    hT hT8 hTx hTy) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [hu, hv, Divstep.toInt_small (le_trans (le_add_of_nonneg_right (abs_nonneg _)) huv),
    Divstep.toInt_small (le_trans (le_add_of_nonneg_left (abs_nonneg _)) huv), Divstep.cong_comb hf hg] at e₁
  obtain ⟨b1, b2⟩ := Divstep.comb_range (A := 2 ^ (64 * (L - 1))) huv hfb hgb hp
  refine WP.mono (shrM_ok hs₁ (by rw [k₁.gpr _ (by decide), h12]) (dst := dst) (src := T) (by omega_using [hL]) hT hT8 hd hd8
    hdT e₁ b1 b2 (Int.mul_ediv_cancel' hdiv).symm) fun t ⟨e, k, O⟩ =>
      ⟨e, k₁.trans (k.mono (by decide)), (O₁.unch.trans O.unch).mono fun w hw => by simpa using hw⟩

/-- Half a batch's update of `a`, `b`: `[dst] = mred (u a + v b)` (`n` words). -/
theorem abHalf_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {p : Nat}
    (hM : ModOkA M size p s.mem base) (hmo8 : M.mo % 8 = 0) (h12 : s.gpr .x12 = 0)
    {w w' : Reg} (hw : w ∉ [Reg.x0, .x2, .x3, .x8, .x9, .x10, .x12, .x16, .x17])
    (hw' : w' ∉ [Reg.x0, .x2, .x3, .x8, .x9, .x10, .x12, .x16, .x17])
    {u v : Int} (hu : s.gpr w = BitVec.ofInt 64 u) (hv : s.gpr w' = BitVec.ofInt 64 v) (huv : |u| + |v| ≤ 2 ^ 59)
    {T x y dst : Nat} (hx : x + 8 * M.n ≤ size) (hx8 : x % 8 = 0) (hy : y + 8 * M.n ≤ size)
    (hy8 : y % 8 = 0) (hT : T + 8 * (M.n + 2) ≤ size) (hT8 : T % 8 = 0) (hd : dst + 8 * M.n ≤ size)
    (hd8 : dst % 8 = 0) (hTx : T + 8 * (M.n + 2) ≤ x ∨ x + 8 * M.n ≤ T) (hTy : T + 8 * (M.n + 2) ≤ y ∨ y + 8 * M.n ≤ T)
    (hdT : dst + 8 * M.n ≤ T ∨ T + 8 * (M.n + 2) ≤ dst) (hTm : T + 8 * (M.n + 2) ≤ M.mo ∨ M.mo + 8 * M.n ≤ T)
    {a b : Int} (ha : (wordsVal s.mem base x M.n : Int) = a) (hb : (wordsVal s.mem base y M.n : Int) = b)
    (ha0 : |a| ≤ p) (hb0 : |b| ≤ p) :
    WP isa (.block ((maskOf .x16 w ++ maskOf .x17 w' ++ lin w w' .x16 .x17 T x y M.n (M.n + 1)) ++ mredC M dst T)) s
      fun t =>
        (wordsVal t.mem base dst M.n : Int) = Divstep.mred p M.minv.toNat (u * a + v * b) ∧
        KeepRegs [.x2, .x3, .x8, .x9, .x10, .x16, .x17] s t ∧
        Unch base [(T, 8 * (M.n + 2)), (dst, 8 * M.n)] s.mem t.mem := by
  have hn := hs.nowrap
  have hn0 := hM.n0
  rw [WP.block_append_iff]
  refine WP.mono (linM_ok hs h12 hw hw' (k := M.n) (K := M.n + 1) (by omega_using [hn0]) (by omega_using []) (by omega_using [hn0]) (by omega_using []) hx hx8
    hy hy8 (by omega_using [hT]) hT8 (by omega_using [hTx]) (by omega_using [hTy])) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [hu, hv, Divstep.toInt_small (le_trans (le_add_of_nonneg_right (abs_nonneg _)) huv),
    Divstep.toInt_small (le_trans (le_add_of_nonneg_left (abs_nonneg _)) huv), ha, hb] at e₁
  obtain hM₁ := modOk_out hM O₁ (by omega_using [hTm]) hn
  obtain hT' : |u * a + v * b| ≤ 2 ^ 63 * (p : Int) := by
    have := Divstep.comb_le huv ha0 hb0
    exact le_trans this (Int.mul_le_mul_of_nonneg_right (by omega_using []) (Int.natCast_nonneg _))
  refine WP.mono (mredC_ok hs₁ hM₁ hmo8 (by rw [k₁.gpr _ (by decide), h12]) hT hT8 hd hd8 hTm hdT hT' e₁)
    fun t ⟨e, k, m₁, Ot, Od⟩ => ⟨e, k₁.trans k, ?_⟩
  exact ((O₁.mono (n' := 8 * (M.n + 2)) (Nat.le_refl _) (by omega_using [])).unch.trans (Ot.unch.trans Od.unch)).mono
    fun w hw => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with h | h | h <;> simp [h]

/-! ## A batch -/

/-- The update of `f`, `g`, staged in `[nf]`, `[ng]`, through `[t]`. -/
abbrev fgCodeAt (P : InvCfg) (nf ng t : Nat) : List Instr :=
  ((maskOf .x16 .x4 ++ maskOf .x17 .x5 ++ lin .x4 .x5 .x16 .x17 t P.sF P.sG P.L P.L) ++ shr59 nf t P.L) ++
  (((maskOf .x16 .x6 ++ maskOf .x17 .x7 ++ lin .x6 .x7 .x16 .x17 t P.sF P.sG P.L P.L) ++ shr59 ng t P.L) ++
  (copyW P.sF nf P.L ++ copyW P.sG ng P.L))

/-- The update of `f`, `g`. -/
abbrev fgCode (P : InvCfg) : List Instr := fgCodeAt P P.sNF P.sNG P.sT

/-- The update of `a`, `b`. -/
abbrev abCode (P : InvCfg) : List Instr :=
  ((maskOf .x16 .x4 ++ maskOf .x17 .x5 ++ lin .x4 .x5 .x16 .x17 P.sT P.sA P.sB P.M.n (P.M.n + 1)) ++
    mredC P.M P.sNF P.sT) ++
  (((maskOf .x16 .x6 ++ maskOf .x17 .x7 ++ lin .x6 .x7 .x16 .x17 P.sT P.sA P.sB P.M.n (P.M.n + 1)) ++
    mredC P.M P.sB P.sT) ++ copyW P.sA P.sNF P.M.n)

theorem update_eq (P : InvCfg) :
    (.movz .x .x12 0 0 :: P.fgUpdate) ++ P.abUpdate = ([.movz .x .x12 0 0] : List Instr) ++ (fgCode P ++ abCode P) := by
  simp only [fgCode, abCode, InvCfg.fgUpdate, InvCfg.fgUpdateAt, InvCfg.abUpdate, InvCfg.L, List.append_assoc, List.cons_append,
    List.nil_append]

theorem Unch.wv2 {base : Addr} {a b : Nat × Nat} {m m' : Mem} (h : Unch base [a, b] m m') {d k : Nat}
    (h1 : d + 8 * k ≤ a.1 ∨ a.1 + a.2 ≤ d) (h2 : d + 8 * k ≤ b.1 ∨ b.1 + b.2 ≤ d) (hd : d + 8 * k ≤ 2 ^ 64) :
    wordsVal m' base d k = wordsVal m base d k :=
  h.wordsVal (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact h1
    · exact h2) hd

/-- A batch's words: `59` packed divsteps from the low words of `f`, `g` (`L` words at
`F`, `G`) leave `d` and the matrix in `x1`, `x4`–`x7`. -/
theorem wordsAt_ok {D : Prog isa} (hD : DivOk D) {F G L : Nat} {base : Addr} {size : Nat} {s : State} (hs : Scr s base size)
    (hL : 1 ≤ L) (hF : F + 8 ≤ size) (hF8 : F % 8 = 0) (hG : G + 8 ≤ size) (hG8 : G % 8 = 0) {d f g : Int}
    (h1 : s.gpr .x1 = BitVec.ofInt 64 d)
    (hf : (wordsVal s.mem base F L : Int) % ((2 ^ (64 * L) : Nat) : Int) = f % ((2 ^ (64 * L) : Nat) : Int))
    (hg : (wordsVal s.mem base G L : Int) % ((2 ^ (64 * L) : Nat) : Int) = g % ((2 ^ (64 * L) : Nat) : Int))
    (hd : |d| ≤ 2 ^ 30) (hf1 : f % 2 = 1)
    {j : Nat} (hj : 1 ≤ j) (hj' : j < 2 ^ 64) (h19 : s.gpr .x19 = BitVec.ofNat 64 j) :
    WP isa (.block (InvCfg.batchStartAt F G)) s fun s₁ => WP isa D s₁ fun t =>
      let m := Divstep.msteps 59 (Divstep.MSt.init d f g)
      t.gpr .x1 = BitVec.ofInt 64 m.d ∧ t.gpr .x4 = BitVec.ofInt 64 m.u ∧ t.gpr .x5 = BitVec.ofInt 64 m.v ∧
      t.gpr .x6 = BitVec.ofInt 64 m.q ∧ t.gpr .x7 = BitVec.ofInt 64 m.r ∧
      t.gpr .x19 = BitVec.ofNat 64 (j - 1) ∧ t.mem = s.mem ∧
      KeepRegs [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x16, .x17, .x19] s t := by
  refine WP.mono (batchStart_ok hs hF hF8 hG hG8 hj hj' h19)
    fun s₁ ⟨c19, _, _, c2, c3, _, _, _, _, m₁, k₁⟩ => ?_
  obtain hdvd : ((2 : Int) ^ 64) ∣ ((2 ^ (64 * L) : Nat) : Int) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_dvd_pow 2 (by omega_using [hL])
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega_using [hL]⟩
  obtain low : ∀ (m : Mem) (d : Nat), ((word m base d).toNat : Int) % 2 ^ 64 =
      (wordsVal m base d (k + 1) : Int) % 2 ^ 64 := fun m d => by
    rw [wordsVal]; push_cast; rw [Int.add_mul_emod_self_left]
  refine WP.mono (hD s₁ (g := g) hd hf1 (by rw [k₁.gpr _ (by decide)]; exact h1)
    (by rw [c2, low, ← Int.emod_emod_of_dvd _ hdvd, hf, Int.emod_emod_of_dvd _ hdvd])
    (by rw [c3, low, ← Int.emod_emod_of_dvd _ hdvd, hg, Int.emod_emod_of_dvd _ hdvd]))
    fun t ⟨hD, hU, hV, hQ, hR, k₂⟩ => ?_
  exact ⟨hD, hU, hV, hQ, hR, by rw [k₂.gpr _ (by decide), c19], by rw [k₂.mem, m₁],
    (k₁.mono (by decide)).trans ((Keeps.regs k₂).mono (by decide))⟩

/-- `wordsAt_ok` for the slots of `batch`. -/
theorem words_ok {D : Prog isa} (hD : DivOk D) {P : InvCfg} {base : Addr} {size : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    {I : Divstep.IState} (hI : IInv P base I s) (hd : |I.d| ≤ 2 ^ 30) (hf1 : I.f % 2 = 1)
    {j : Nat} (hj : 1 ≤ j) (hj' : j < 2 ^ 64) (h19 : s.gpr .x19 = BitVec.ofNat 64 j) :
    WP isa (.block P.batchStart) s fun s₁ => WP isa D s₁ fun t =>
      let m := Divstep.msteps 59 (Divstep.MSt.init I.d I.f I.g)
      t.gpr .x1 = BitVec.ofInt 64 m.d ∧ t.gpr .x4 = BitVec.ofInt 64 m.u ∧ t.gpr .x5 = BitVec.ofInt 64 m.v ∧
      t.gpr .x6 = BitVec.ofInt 64 m.q ∧ t.gpr .x7 = BitVec.ofInt 64 m.r ∧
      t.gpr .x19 = BitVec.ofNat 64 (j - 1) ∧ t.mem = s.mem ∧
      KeepRegs [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x16, .x17, .x19] s t := by
  obtain ⟨eL, eF, eG, -, -, -, -, -⟩ := slots P
  obtain n4 := hL.n4; have htbl := hL.tbl; have htbl8 := hL.tbl8
  exact wordsAt_ok hD hs (by omega_using [eL]) (by omega_using [eF, n4, htbl]) (by omega_using [eF, htbl8])
    (by omega_using [eG, n4, htbl]) (by omega_using [eG, htbl8]) hI.d hI.f hI.g hd hf1 hj hj' h19

/-- A batch's update of `f`, `g`, by the matrix in `x4`–`x7`, staged in `[nf]`, `[ng]`
through `[t]`, past `g` in the table. -/
theorem fgUpdAt_ok {P : InvCfg} {nf ng t : Nat} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hnf : P.sG + 8 * P.L ≤ nf) (hng : nf + 8 * P.L ≤ ng) (htt : ng + 8 * P.L ≤ t)
    (hte : t + 8 * P.L ≤ P.tbl + 9 * (8 * P.M.n)) (hnf8 : nf % 8 = 0) (hng8 : ng % 8 = 0) (ht8 : t % 8 = 0)
    (hp : p < 2 ^ (64 * P.M.n)) (h12 : s.gpr .x12 = 0) {u v q r f g : Int}
    (h4 : s.gpr .x4 = BitVec.ofInt 64 u) (h5 : s.gpr .x5 = BitVec.ofInt 64 v)
    (h6 : s.gpr .x6 = BitVec.ofInt 64 q) (h7 : s.gpr .x7 = BitVec.ofInt 64 r)
    (huv : |u| + |v| ≤ 2 ^ 59) (hqr : |q| + |r| ≤ 2 ^ 59)
    (hF : (wordsVal s.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = f % ((2 ^ (64 * P.L) : Nat) : Int))
    (hG : (wordsVal s.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = g % ((2 ^ (64 * P.L) : Nat) : Int))
    (hf : |f| ≤ p) (hg : |g| ≤ p) (hdf : 2 ^ 59 ∣ u * f + v * g) (hdg : 2 ^ 59 ∣ q * f + r * g) :
    WP isa (.block (fgCodeAt P nf ng t)) s fun t' =>
      (wordsVal t'.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        ((u * f + v * g) / 2 ^ 59) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      (wordsVal t'.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        ((q * f + r * g) / 2 ^ 59) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      KeepRegs [.x2, .x3, .x8, .x9, .x10, .x16, .x17] s t' ∧
      Unch base [(t, 8 * P.L), (nf, 8 * P.L), (ng, 8 * P.L), (P.sF, 8 * P.L), (P.sG, 8 * P.L)] s.mem t'.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, -, -, -, -, -⟩ := slots P
  obtain n4 := hL.n4; have htbl := hL.tbl; have htbl8 := hL.tbl8
  obtain hp' : p < 2 ^ (64 * (P.L - 1)) := by rw [eL, Nat.add_sub_cancel]; exact hp
  rw [WP.block_append_iff]
  refine WP.mono (fHalf_ok hs h12 (w := .x4) (w' := .x5) (by decide) (by decide) h4 h5 huv
    (T := t) (x := P.sF) (y := P.sG) (dst := nf) (L := P.L) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
    (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
    hF hG hf hg hp' hdf) fun s₁ ⟨e₁, k₁, U₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  obtain rF : wordsVal s₁.mem base P.sF P.L = wordsVal s.mem base P.sF P.L :=
    Unch.wv2 U₁ (Or.inl (show P.sF + 8 * P.L ≤ t by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])) (Or.inl (show P.sF + 8 * P.L ≤ nf by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]))
      (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
  obtain rG : wordsVal s₁.mem base P.sG P.L = wordsVal s.mem base P.sG P.L :=
    Unch.wv2 U₁ (Or.inl (show P.sG + 8 * P.L ≤ t by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])) (Or.inl (show P.sG + 8 * P.L ≤ nf by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]))
      (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
  rw [WP.block_append_iff]
  refine WP.mono (fHalf_ok hs₁ (by rw [k₁.gpr _ (by decide), h12]) (w := .x6) (w' := .x7) (by decide) (by decide)
    (by rw [k₁.gpr _ (by decide)]; exact h6) (by rw [k₁.gpr _ (by decide)]; exact h7) hqr
    (T := t) (x := P.sF) (y := P.sG) (dst := ng) (L := P.L) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
    (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
    (by rw [rF]; exact hF) (by rw [rG]; exact hG) hf hg hp' hdg) fun s₂ ⟨e₂, k₂, U₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain rNF : wordsVal s₂.mem base nf P.L = wordsVal s₁.mem base nf P.L :=
    Unch.wv2 U₂ (Or.inl (show nf + 8 * P.L ≤ t by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])) (Or.inl (show nf + 8 * P.L ≤ ng by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]))
      (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
  rw [WP.block_append_iff]
  refine WP.mono (copyW_ok hs₂ (dst := P.sF) (src := nf) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) P.L (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
    (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])) fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  obtain rNG : wordsVal s₃.mem base ng P.L = wordsVal s₂.mem base ng P.L := O₃.wordsVal (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
  refine WP.mono (copyW_ok hs₃ (dst := P.sG) (src := ng) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) P.L (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
    (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])) fun t' ⟨e₄, k₄, O₄⟩ => ⟨?_, ?_, ?_, ?_⟩
  · rw [O₄.wordsVal (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]), e₃, rNF]; exact e₁
  · rw [e₄, rNG]; exact e₂
  · exact (k₁.trans k₂).trans ((k₃.trans k₄).mono (by decide))
  · refine ((U₁.trans U₂).trans (O₃.unch.trans O₄.unch)).mono fun w hw => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with h | h | h | h | h | h <;> simp only [h, true_or, or_true]

/-- A batch's update of `f`, `g`, by the matrix in `x4`–`x7`. -/
theorem fgUpd_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hp : p < 2 ^ (64 * P.M.n)) (h12 : s.gpr .x12 = 0) {u v q r f g : Int}
    (h4 : s.gpr .x4 = BitVec.ofInt 64 u) (h5 : s.gpr .x5 = BitVec.ofInt 64 v)
    (h6 : s.gpr .x6 = BitVec.ofInt 64 q) (h7 : s.gpr .x7 = BitVec.ofInt 64 r)
    (huv : |u| + |v| ≤ 2 ^ 59) (hqr : |q| + |r| ≤ 2 ^ 59)
    (hF : (wordsVal s.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = f % ((2 ^ (64 * P.L) : Nat) : Int))
    (hG : (wordsVal s.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = g % ((2 ^ (64 * P.L) : Nat) : Int))
    (hf : |f| ≤ p) (hg : |g| ≤ p) (hdf : 2 ^ 59 ∣ u * f + v * g) (hdg : 2 ^ 59 ∣ q * f + r * g) :
    WP isa (.block (fgCode P)) s fun t =>
      (wordsVal t.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        ((u * f + v * g) / 2 ^ 59) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      (wordsVal t.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        ((q * f + r * g) / 2 ^ 59) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      KeepRegs [.x2, .x3, .x8, .x9, .x10, .x16, .x17] s t ∧
      Unch base [(P.sT, 8 * P.L), (P.sNF, 8 * P.L), (P.sNG, 8 * P.L), (P.sF, 8 * P.L), (P.sG, 8 * P.L)] s.mem t.mem := by
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT⟩ := slots P
  obtain n4 := hL.n4; have htbl8 := hL.tbl8
  exact fgUpdAt_ok hL hs (by omega_using [eL, eG, eNF]) (by omega_using [eL, eNF, eNG])
    (by omega_using [eL, eNG, eT]) (by omega_using [eL, eT, n4]) (by omega_using [eNF, htbl8])
    (by omega_using [eNG, htbl8]) (by omega_using [eT, htbl8]) hp h12 h4 h5 h6 h7 huv hqr hF hG hf hg hdf hdg

/-- A batch's update of `a`, `b`, by the matrix in `x4`–`x7`. -/
theorem abUpd_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size p s.mem base) (h12 : s.gpr .x12 = 0) {u v q r a b : Int}
    (h4 : s.gpr .x4 = BitVec.ofInt 64 u) (h5 : s.gpr .x5 = BitVec.ofInt 64 v)
    (h6 : s.gpr .x6 = BitVec.ofInt 64 q) (h7 : s.gpr .x7 = BitVec.ofInt 64 r)
    (huv : |u| + |v| ≤ 2 ^ 59) (hqr : |q| + |r| ≤ 2 ^ 59)
    (hA : (wordsVal s.mem base P.sA P.M.n : Int) = a) (hB : (wordsVal s.mem base P.sB P.M.n : Int) = b)
    (ha : |a| ≤ p) (hb : |b| ≤ p) :
    WP isa (.block (abCode P)) s fun t =>
      (wordsVal t.mem base P.sA P.M.n : Int) = Divstep.mred p P.M.minv.toNat (u * a + v * b) ∧
      (wordsVal t.mem base P.sB P.M.n : Int) = Divstep.mred p P.M.minv.toNat (q * a + r * b) ∧
      KeepRegs [.x2, .x3, .x8, .x9, .x10, .x16, .x17] s t ∧
      Unch base [(P.sT, 8 * (P.M.n + 2)), (P.sNF, 8 * P.M.n), (P.sB, 8 * P.M.n), (P.sA, 8 * P.M.n)] s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT⟩ := slots P
  obtain n4 := hL.n4; have htbl := hL.tbl; have htbl8 := hL.tbl8; have hmt := hL.mo_tbl; have hmo := hM.mo
  rw [WP.block_append_iff]
  refine WP.mono (abHalf_ok hs hM hL.mo8 h12 (w := .x4) (w' := .x5) (by decide) (by decide) h4 h5 huv
    (T := P.sT) (x := P.sA) (y := P.sB) (dst := P.sNF) (by omega_using [eA, n4, htbl]) (by omega_using [eA, htbl8]) (by omega_using [eB, n4, htbl]) (by omega_using [eB, htbl8]) (by omega_using [eT, n4, htbl])
    (by omega_using [eT, htbl8]) (by omega_using [eNF, n4, htbl]) (by omega_using [eNF, htbl8]) (by omega_using [eA, eT]) (by omega_using [eB, eT]) (by omega_using [eNF, eT]) (by omega_using [eT, n4, hmt]) hA hB ha hb)
    fun s₁ ⟨e₁, k₁, U₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  obtain rA : wordsVal s₁.mem base P.sA P.M.n = wordsVal s.mem base P.sA P.M.n :=
    Unch.wv2 U₁ (Or.inl (show P.sA + 8 * P.M.n ≤ P.sT by omega_using [eA, eT]))
      (Or.inl (show P.sA + 8 * P.M.n ≤ P.sNF by omega_using [eA, eNF])) (by omega_using [eA, n4, htbl, hn])
  obtain rB : wordsVal s₁.mem base P.sB P.M.n = wordsVal s.mem base P.sB P.M.n :=
    Unch.wv2 U₁ (Or.inl (show P.sB + 8 * P.M.n ≤ P.sT by omega_using [eB, eT]))
      (Or.inl (show P.sB + 8 * P.M.n ≤ P.sNF by omega_using [eB, eNF])) (by omega_using [eB, n4, htbl, hn])
  obtain M₁ : ModOkA P.M size p s₁.mem base := ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep,
    by rw [Unch.wv2 U₁ (by dsimp only; omega_using [eT, n4, hmt]) (by dsimp only; omega_using [eNF, hmt]) (by omega_using [hn, hmo])]; exact hM.val, hM.inv, hM.red, hM.call⟩
  rw [WP.block_append_iff]
  refine WP.mono (abHalf_ok hs₁ M₁ hL.mo8 (by rw [k₁.gpr _ (by decide), h12]) (w := .x6) (w' := .x7) (by decide)
    (by decide) (by rw [k₁.gpr _ (by decide)]; exact h6) (by rw [k₁.gpr _ (by decide)]; exact h7) hqr
    (T := P.sT) (x := P.sA) (y := P.sB) (dst := P.sB) (by omega_using [eA, n4, htbl]) (by omega_using [eA, htbl8]) (by omega_using [eB, n4, htbl]) (by omega_using [eB, htbl8]) (by omega_using [eT, n4, htbl])
    (by omega_using [eT, htbl8]) (by omega_using [eB, n4, htbl]) (by omega_using [eB, htbl8]) (by omega_using [eA, eT]) (by omega_using [eB, eT]) (by omega_using [eB, eT]) (by omega_using [eT, n4, hmt])
    (by rw [rA]; exact hA) (by rw [rB]; exact hB) ha hb) fun s₂ ⟨e₂, k₂, U₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain rNF : wordsVal s₂.mem base P.sNF P.M.n = wordsVal s₁.mem base P.sNF P.M.n :=
    Unch.wv2 U₂ (Or.inl (show P.sNF + 8 * P.M.n ≤ P.sT by omega_using [eNF, eT]))
      (Or.inr (show P.sB + 8 * P.M.n ≤ P.sNF by omega_using [eB, eNF])) (by omega_using [eNF, n4, htbl, hn])
  refine WP.mono (copyW_ok hs₂ (dst := P.sA) (src := P.sNF) (by omega_using [eNF, htbl8]) (by omega_using [eA, htbl8]) P.M.n (by omega_using [eNF, n4, htbl]) (by omega_using [eA, n4, htbl])
    (by omega_using [eA, eNF])) fun t ⟨e₃, k₃, O₃⟩ => ⟨?_, ?_, ?_, ?_⟩
  · rw [e₃, rNF]; exact e₁
  · rw [O₃.wordsVal (by omega_using [eA, eB]) (by omega_using [eB, n4, htbl, hn])]; exact e₂
  · exact (k₁.trans k₂).trans (k₃.mono (by decide))
  · refine ((U₁.trans U₂).trans O₃.unch).mono fun w hw => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with h | h | h | h | h <;> simp only [h, true_or, or_true]

/-- A batch: `59` divsteps on the low words, then `f`, `g`, `a`, `b` by their matrix. -/
theorem batch_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size p s.mem base) {I : Divstep.IState} (hI : IInv P base I s)
    (hd : |I.d| ≤ 2 ^ 30) (hf1 : I.f % 2 = 1) (hf : |I.f| ≤ p) (hg : |I.g| ≤ p)
    (ha : |I.a| ≤ p) (hb : |I.b| ≤ p) {j : Nat} (hj : 1 ≤ j) (hj' : j < 2 ^ 64)
    (h19 : s.gpr .x19 = BitVec.ofNat 64 j) :
    WP isa P.batch s fun t =>
      IInv P base (Divstep.batch 59 p P.M.minv.toNat I) t ∧ t.gpr .x19 = BitVec.ofNat 64 (j - 1) ∧
      KeepRegs [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x16, .x17, .x19] s t ∧
      Unch base (batchW P) s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT⟩ := slots P
  obtain n4 := hL.n4; have htbl := hL.tbl; have htbl8 := hL.tbl8
  obtain ⟨buv, bqr⟩ := Divstep.msteps_bnd I.d I.f I.g 59
  obtain ⟨mf, mg⟩ := Divstep.msteps_mat (d := I.d) (g := I.g) hf1 59
  rw [InvCfg.batch]
  refine WP.seq (WP.mono (words_ok pwords_divOk hL hs hI hd hf1 hj hj' h19) fun s₁ h₁ => WP.seq (WP.mono h₁ fun s₂ h₂ => ?_))
  obtain ⟨hD, hU, hV, hQ, hR, c19, m₂, k₂⟩ := h₂
  obtain hs₂ := hs.of_keepRegs k₂ (by decide)
  rw [update_eq, WP.block_append_iff]
  refine WP.mono (movzI_ok s₂ .x12 0) fun s₃ ⟨c12, k₃⟩ => ?_
  obtain hs₃ := hs₂.of_keeps k₃ (by decide)
  obtain z₃ : s₃.gpr .x12 = 0 := by rw [c12]; rfl
  obtain m₃ : s₃.mem = s.mem := by rw [k₃.mem, m₂]
  rw [WP.block_append_iff]
  refine WP.mono (fgUpd_ok hL hs₃ (hM.val ▸ wordsVal_lt _ _ _ _ : p < 2 ^ (64 * P.M.n)) z₃ (u := _) (v := _) (q := _) (r := _)
    (by rw [k₃.gpr _ (by decide)]; exact hU) (by rw [k₃.gpr _ (by decide)]; exact hV)
    (by rw [k₃.gpr _ (by decide)]; exact hQ) (by rw [k₃.gpr _ (by decide)]; exact hR) buv bqr
    (by rw [m₃]; exact hI.f) (by rw [m₃]; exact hI.g) hf hg ⟨_, mf.symm⟩ ⟨_, mg.symm⟩)
    fun s₄ ⟨eF₄, eG₄, k₄, U₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  have g₄ : ∀ r ∉ [Reg.x2, .x3, .x8, .x9, .x10, .x16, .x17], s₄.gpr r = s₃.gpr r := k₄.gpr
  obtain rd₄ : ∀ {d k : Nat}, d + 8 * k ≤ P.sNF → P.sG + 8 * P.L ≤ d → d + 8 * k ≤ size →
      wordsVal s₄.mem base d k = wordsVal s₃.mem base d k := fun h1 h2 h3 =>
    U₄.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
        omega_using [eNF, eT, h1, eNG, eF, eG, h2]) (by omega_using [h3, hn])
  obtain M₄ : ModOkA P.M size p s₄.mem base := ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep,
    by
      rw [U₄.wordsVal (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        have hmt := hL.mo_tbl
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
          omega_using [eL, eT, hmt, n4, eNF, eNG, eF, eG]) (by have := hM.mo; omega_using [this, hn]), m₃]
      exact hM.val, hM.inv, hM.red, hM.call⟩
  refine WP.mono (abUpd_ok hL hs₄ M₄ (by rw [g₄ _ (by decide), z₃]) (u := _) (v := _) (q := _) (r := _)
    (by rw [g₄ _ (by decide), k₃.gpr _ (by decide)]; exact hU) (by rw [g₄ _ (by decide), k₃.gpr _ (by decide)]; exact hV)
    (by rw [g₄ _ (by decide), k₃.gpr _ (by decide)]; exact hQ) (by rw [g₄ _ (by decide), k₃.gpr _ (by decide)]; exact hR)
    buv bqr (by rw [rd₄ (by omega_using [eA, eNF]) (by omega_using [eL, eG, eA]) (by omega_using [eA, n4, htbl]), m₃]; exact hI.a)
    (by rw [rd₄ (by omega_using [eB, eNF]) (by omega_using [eL, eG, eB]) (by omega_using [eB, n4, htbl]), m₃]; exact hI.b) ha hb) fun t ⟨eA₅, eB₅, k₅, U₅⟩ => ?_
  obtain rd₅ : ∀ {d k : Nat}, d + 8 * k ≤ P.sA → d + 8 * k ≤ size →
      wordsVal t.mem base d k = wordsVal s₄.mem base d k := fun h1 h3 =>
    U₅.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> dsimp only <;>
        omega_using [eA, eT, h1, eNF, eB]) (by omega_using [h3, hn])
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [Divstep.batch]
    rw [k₅.gpr _ (by decide), g₄ _ (by decide), k₃.gpr _ (by decide)]; exact hD
  · simp only [Divstep.batch]
    rw [rd₅ (by omega_using [eL, eF, eA]) (by omega_using [eL, eF, n4, htbl])]; exact eF₄
  · simp only [Divstep.batch]
    rw [rd₅ (by omega_using [eL, eG, eA]) (by omega_using [eL, eG, n4, htbl])]; exact eG₄
  · simp only [Divstep.batch]; exact eA₅
  · simp only [Divstep.batch]; exact eB₅
  · rw [k₅.gpr _ (by decide), g₄ _ (by decide), k₃.gpr _ (by decide)]; exact c19
  · refine (((k₂.mono ?_).trans ((Keeps.regs k₃).mono ?_)).trans (k₄.mono ?_)).trans (k₅.mono ?_) <;> decide
  · have U := U₄.trans U₅
    rw [m₃] at U
    refine (U.outside fun w hw => ?_).unch
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
      omega_using [eL, eT, eNF, eNG, eF, eG, eB, eA]

/-! ## Signed coefficients -/

/-- `[t + 8]` (`n + 1` words) holding `r ∈ (-p, 2p)` becomes `norm p r`, in `[0, p)`. -/
theorem normC_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {p : Nat}
    (hM : ModOkA M size p s.mem base) (hmo8 : M.mo % 8 = 0) (h12 : s.gpr .x12 = 0) {t : Nat}
    (ht : t + 8 * (M.n + 2) ≤ size) (ht8 : t % 8 = 0) (htm : t + 8 * (M.n + 2) ≤ M.mo ∨ M.mo + 8 * M.n ≤ t)
    {r : Int} (hr0 : -(p : Int) < r) (hr1 : r < 2 * p)
    (hR : (wordsVal s.mem base (t + 8) (M.n + 1) : Int) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) =
      r % ((2 ^ (64 * (M.n + 1)) : Nat) : Int)) :
    WP isa (.block (normC M t)) s fun u =>
      (wordsVal u.mem base (t + 8) (M.n + 1) : Int) = Divstep.norm p r ∧
      KeepRegs [.x2, .x3, .x9] s u ∧ Outside base (t + 8) (8 * (M.n + 1)) s.mem u.mem := by
  have hn := hs.nowrap
  have hP : wordsVal s.mem base M.mo M.n = p := hM.val
  have hmo := hM.mo
  simp only [normC, List.append_assoc]
  -- `r`'s sign.
  rw [WP.block_append_iff]
  refine WP.mono (ld_ok hs (d := t + 8 * (M.n + 1)) (by omega_arith) (by omega_arith) .x3) fun s₃ ⟨l₃, k₃, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sgnMask_ok s₃ (by rw [k₃.gpr _ (by decide), h12])) fun s₄ ⟨g₄, mk₄, k₄, _⟩ => ?_
  obtain hs₄ := (hs.of_keeps k₃ (by decide)).of_keeps k₄ (by decide)
  obtain z₄ : s₄.gpr .x12 = 0 := by rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), h12]
  obtain m₄ : s₄.mem = s.mem := by rw [k₄.mem, k₃.mem]
  -- `R₁ = R + (p if negative)`.
  rw [WP.block_append_iff]
  refine WP.mono (chainAdd_ok hs₄ (m := some .x9) ⟨by decide, mk₄⟩ z₄ (d := t + 8) (mo := M.mo) (n := M.n) hmo
    hmo8 (by omega_arith) (by omega_arith) (by omega_arith)) fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  obtain hs₅ := hs₄.of_keepRegs k₅ (by decide)
  obtain z₅ : s₅.gpr .x12 = 0 := by rw [k₅.gpr _ (by decide), z₄]
  obtain P₅ : wordsVal s₅.mem base M.mo M.n = p := by rw [O₅.wordsVal (by omega_arith) (by omega_arith), m₄, hP]
  -- `R₂ = R₁ - p`.
  rw [WP.block_append_iff]
  refine WP.mono (chainSub_ok hs₅ z₅ (d := t + 8) (mo := M.mo) (n := M.n) hmo hmo8 (by omega_arith) (by omega_arith)
    (by omega_arith)) fun s₆ ⟨e₆, k₆, O₆⟩ => ?_
  obtain hs₆ := hs₅.of_keepRegs k₆ (by decide)
  obtain z₆ : s₆.gpr .x12 = 0 := by rw [k₆.gpr _ (by decide), z₅]
  obtain P₆ : wordsVal s₆.mem base M.mo M.n = p := by rw [O₆.wordsVal (by omega_arith) (by omega_arith), P₅]
  -- `R₂`'s sign.
  rw [WP.block_append_iff]
  refine WP.mono (ld_ok hs₆ (d := t + 8 * (M.n + 1)) (by omega_arith) (by omega_arith) .x3) fun s₇ ⟨l₇, k₇, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sgnMask_ok s₇ (by rw [k₇.gpr _ (by decide), z₆])) fun s₈ ⟨g₈, mk₈, k₈, _⟩ => ?_
  obtain hs₈ := (hs₆.of_keeps k₇ (by decide)).of_keeps k₈ (by decide)
  obtain z₈ : s₈.gpr .x12 = 0 := by rw [k₈.gpr _ (by decide), k₇.gpr _ (by decide), z₆]
  obtain m₈ : s₈.mem = s₆.mem := by rw [k₈.mem, k₇.mem]
  -- `R₃ = R₂ + (p if negative)`.
  refine WP.mono (chainAdd_ok hs₈ (m := some .x9) ⟨by decide, mk₈⟩ z₈ (d := t + 8) (mo := M.mo) (n := M.n) hmo
    hmo8 (by omega_arith) (by omega_arith) (by omega_arith)) fun u ⟨e₉, k₉, O₉⟩ => ?_
  refine ⟨?_, ((((((Keeps.regs k₃).mono (by decide)).trans ((Keeps.regs k₄).mono (by decide))).trans
    (k₅.mono (by decide))).trans (k₆.mono (by decide))).trans ((Keeps.regs k₇).mono (by decide))).trans
    (((Keeps.regs k₈).mono (by decide)).trans (k₉.mono (by decide))), fun x hx => ?_⟩
  rotate_left
  · rw [O₉ x hx, m₈, O₆ x hx, O₅ x hx, m₄]
  -- The arithmetic.
  obtain hpA : p < 2 ^ (64 * M.n) := hP ▸ wordsVal_lt _ _ _ _
  obtain hQ : 2 ^ (64 * (M.n + 1)) = 2 ^ (64 * M.n) * 2 ^ 64 := by rw [pow64_succ, Nat.mul_comm]
  obtain l₃' : s₃.gpr .x3 = word s.mem base (t + 8 + 8 * M.n) := by
    rw [l₃, show t + 8 * (M.n + 1) = t + 8 + 8 * M.n by omega_arith]
  obtain l₇' : s₇.gpr .x3 = word s₆.mem base (t + 8 + 8 * M.n) := by
    rw [l₇, show t + 8 * (M.n + 1) = t + 8 + 8 * M.n by omega_arith]
  exact Divstep.norm_nat (A := 2 ^ (64 * M.n)) (B := 2 ^ 64) (H := 2 ^ 63) (p := p) (r := r)
    (R := wordsVal s.mem base (t + 8) (M.n + 1)) (R₁ := wordsVal s₅.mem base (t + 8) (M.n + 1))
    (R₂ := wordsVal s₆.mem base (t + 8) (M.n + 1)) (R₃ := wordsVal u.mem base (t + 8) (M.n + 1))
    rfl rfl (Nat.two_pow_pos _) hpA hr0 hr1 (hQ ▸ wordsVal_lt _ _ _ _) (by rw [← hQ]; exact hR)
    (by rw [e₅]; simp only [mk]; rw [masked_top (by rw [g₄, l₃']), m₄, hP, hQ])
    (hQ ▸ wordsVal_lt _ _ _ _) (by rw [P₅, hQ] at e₆; exact e₆)
    (by rw [e₉]; simp only [mk]; rw [masked_top (by rw [g₈, l₇']), m₈, P₆, hQ])

/-! ## A batch's update, called -/

/-- The signed product of a word and a signed word, from the unsigned one. -/
theorem toInt_mul_toNat (w a : BitVec 64) :
    w.toInt * (a.toNat : Int) = (w.toNat * a.toNat : Nat) - 2 ^ 64 * (if 2 ^ 63 ≤ w.toNat then (a.toNat : Int) else 0) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := w.isLt
  by_cases h : 2 ^ 63 ≤ w.toNat
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega_using [h])), ite_eq_left_of_eq_true _ _ (eq_true h),
      Int.sub_mul, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega_using [h])), ite_eq_right_of_eq_false _ _ (eq_false h),
      Int.natCast_mul, Int.mul_zero, Int.sub_zero]

/-- `d = r`'s sign, as a mask. -/
theorem asr63 (v : BitVec 64) : (v.sshiftRight 63).toNat = sgnW v ∧ IsMask (v.sshiftRight 63) := by
  have hv : (v.sshiftRight 63).toNat = sgnW v := by
    have := v.isLt
    have hi := congrArg (· % (2 : Int) ^ 64) (BitVec.toInt_sshiftRight (x := v) (n := 63))
    rw [Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at hi
    have := (v.sshiftRight 63).isLt
    unfold sgnW
    split at hi <;> split at hi <;> split <;> omega_arith
  refine ⟨hv, ?_⟩
  unfold sgnW at hv; split at hv
  · exact Or.inr (BitVec.eq_of_toNat_eq (by rw [hv, BitVec.toNat_allOnes]))
  · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [hv]; rfl))

/-- The registers a row's word needs other than those it computes in. -/
abbrev RowReg (r : Reg) : Prop := r ∉ [Reg.x2, .x3, .x8, .x16, .x17]

/-- `x8 + 2^64 x16 ≡ w x2` modulo `2^128`, signed in `w`. -/
theorem updMul_ok (s : State) {w m : Reg} (hw : RowReg w) (hm' : RowReg m) (h : (s.gpr m).toNat = sgnW (s.gpr w))
    (hm : IsMask (s.gpr m)) :
    WP isa (.block [.mul .x .x8 w .x2, .umulh .x16 w .x2, .logic .and .x .x17 .x2 m, .sub .x .x16 .x16 .x17]) s fun t =>
      (((t.gpr .x8).toNat : Int) + 2 ^ 64 * (t.gpr .x16).toNat -
        (s.gpr w).toInt * (s.gpr .x2).toNat) % 2 ^ 128 = 0 ∧ Keeps [.x8, .x16, .x17] s t := by
  simp only [RowReg, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw hm'
  obtain hP := umulh_le (s.gpr w) (s.gpr .x2)
  obtain hand : (s.gpr .x2 &&& s.gpr m).toNat = if 2 ^ 63 ≤ (s.gpr w).toNat then (s.gpr .x2).toNat else 0 := by
    rw [and_mask hm, masked_sgn h]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
    reduceCtorEq, ↓reduceIte, Option.some.injEq, exists_eq_left', hw, hm']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · rw [toInt_mul_toNat]
    obtain h1 : (s.gpr w * s.gpr .x2).toNat = ((s.gpr w).toNat * (s.gpr .x2).toNat) % 2 ^ 64 := mul_toNat _ _
    rw [h1, BitVec.toNat_sub, hand, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hP (by decide))]
    have := (s.gpr .x2).isLt
    have hd := Nat.mod_add_div ((s.gpr w).toNat * (s.gpr .x2).toNat) (2 ^ 64)
    generalize (s.gpr w).toNat * (s.gpr .x2).toNat = P at *
    generalize (s.gpr .x2).toNat = a at *
    by_cases hs : 2 ^ 63 ≤ (s.gpr w).toNat
    · simp only [hs, ↓reduceIte]
      omega_arith
    · simp only [hs, ↓reduceIte]
      omega_arith
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ↓reduceIte]

/-- `x8 + 2^64 x16` plus `w x3` modulo `2^128`, signed in `w`. -/
theorem updMla_ok (s : State) {w m : Reg} (hw : RowReg w) (hm' : RowReg m) (h : (s.gpr m).toNat = sgnW (s.gpr w))
    (hm : IsMask (s.gpr m)) :
    WP isa (.block [.mul .x .x17 w .x3, .adds .x .x8 .x8 .x17, .umulh .x17 w .x3, .adc .x .x16 .x16 .x17,
      .logic .and .x .x17 .x3 m, .sub .x .x16 .x16 .x17]) s fun t =>
      (((t.gpr .x8).toNat : Int) + 2 ^ 64 * (t.gpr .x16).toNat -
        ((s.gpr .x8).toNat + 2 ^ 64 * (s.gpr .x16).toNat + (s.gpr w).toInt * (s.gpr .x3).toNat)) % 2 ^ 128 = 0 ∧
      Keeps [.x8, .x16, .x17] s t := by
  simp only [RowReg, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw hm'
  obtain hP := umulh_le (s.gpr w) (s.gpr .x3)
  obtain hand : (s.gpr .x3 &&& s.gpr m).toNat = if 2 ^ 63 ≤ (s.gpr w).toNat then (s.gpr .x3).toNat else 0 := by
    rw [and_mask hm, masked_sgn h]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
    RegUpd.gpr_addWithCarry, RegUpd.c_addWithCarry, RegUpd.c_write, reduceCtorEq, ↓reduceIte, Option.some.injEq,
    exists_eq_left', hw, hm']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · rw [toInt_mul_toNat]
    obtain h1 : (s.gpr w * s.gpr .x3).toNat = ((s.gpr w).toNat * (s.gpr .x3).toNat) % 2 ^ 64 := mul_toNat _ _
    simp only [BitVec.toNat_add, BitVec.toNat_sub, hand, BitVec.toNat_ofNat, h1, Bool.toNat,
      Bool.cond_decide, Bool.cond_false, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hP (by decide : 2 ^ 64 - 2 < 2 ^ 64))]
    have := (s.gpr .x3).isLt; have := (s.gpr .x8).isLt; have := (s.gpr .x16).isLt
    have hd := Nat.mod_add_div ((s.gpr w).toNat * (s.gpr .x3).toNat) (2 ^ 64)
    dsimp only [Size.bits]
    generalize (s.gpr w).toNat * (s.gpr .x3).toNat = P at *
    generalize (s.gpr .x3).toNat = a at *
    generalize (s.gpr .x8).toNat = l at *
    generalize (s.gpr .x16).toNat = h at *
    by_cases hs : 2 ^ 63 ≤ (s.gpr w).toNat
    all_goals
      simp only [hs, ↓reduceIte]
      split <;> omega_arith
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, RegUpd.gpr_addWithCarry, hr.1, hr.2.1, hr.2.2, ↓reduceIte]

/-- `x8 + 2^64 x16` plus the signed carry `c` modulo `2^128`, into `x8 + 2^64 c`. -/
theorem updCarry_ok (s : State) {c : Reg} (hc : RowReg c) :
    WP isa (.block [.asr .x .x17 c 63, .adds .x .x8 .x8 c, .adc .x c .x16 .x17]) s fun t =>
      (((t.gpr .x8).toNat : Int) + 2 ^ 64 * (t.gpr c).toNat -
        ((s.gpr .x8).toNat + 2 ^ 64 * (s.gpr .x16).toNat + (s.gpr c).toInt)) % 2 ^ 128 = 0 ∧
      Keeps [.x8, .x17, c] s t := by
  simp only [RowReg, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
  have hc' : ¬ Reg.x8 = c := fun h => hc.2.2.1 h.symm
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
    RegUpd.gpr_addWithCarry, RegUpd.c_addWithCarry, reduceCtorEq, ↓reduceIte, Option.some.injEq,
    exists_eq_left', show 63 < Size.x.bits from by decide, hc, hc']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_add, (asr63 _).1, sgnW, BitVec.toNat_ofNat, Bool.toNat,
      Bool.cond_decide, Bool.cond_false, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    have := (s.gpr .x8).isLt; have := (s.gpr .x16).isLt; have := (s.gpr c).isLt
    dsimp only [Size.bits]
    generalize (s.gpr c).toNat = c at *
    generalize (s.gpr .x8).toNat = l at *
    generalize (s.gpr .x16).toNat = h at *
    split <;> split <;> split <;> omega_arith
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, RegUpd.gpr_addWithCarry, hr.1, hr.2.1, hr.2.2, ↓reduceIte]

/-- A number modulo `2^128` of less than 127 bits, signed. -/
theorem lin_exact {l h V : Int} {hw : BitVec 64} (hl0 : 0 ≤ l) (hl : l < 2 ^ 64) (hh : h = hw.toNat)
    (e : (l + 2 ^ 64 * h - V) % 2 ^ 128 = 0) (h1 : -2 ^ 126 ≤ V) (h2 : V ≤ 2 ^ 126) :
    l + 2 ^ 64 * hw.toInt = V := by
  subst hh
  have := hw.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega_arith

/-- A row's signed product by a word. -/
theorem mul_bound {w : Int} {a : Nat} (ha : a < 2 ^ 64) : -(2 ^ 64 * |w|) ≤ w * a ∧ w * a ≤ 2 ^ 64 * |w| := by
  have h : |w * (a : Int)| ≤ 2 ^ 64 * |w| := by
    rw [abs_mul, Int.mul_comm, abs_of_nonneg (Int.natCast_nonneg a)]
    exact Int.mul_le_mul_of_nonneg_right (by omega_arith) (abs_nonneg w)
  exact ⟨by have := neg_abs_le (w * (a : Int)); omega_arith, le_trans (le_abs_self _) h⟩

/-- A row's registers: its two entries of the matrix, the masks of their signs, small enough, and
a small carry. -/
structure RowOk (w w' m m' c : Reg) (s : State) : Prop where
  sgn : (s.gpr m).toNat = sgnW (s.gpr w)
  mask : IsMask (s.gpr m)
  sgn' : (s.gpr m').toNat = sgnW (s.gpr w')
  mask' : IsMask (s.gpr m')
  bnd : |(s.gpr w).toInt| + |(s.gpr w').toInt| ≤ 2 ^ 59
  c : |(s.gpr c).toInt| ≤ 2 ^ 60

theorem RowOk.congr {w w' m m' c : Reg} {s t : State} (h : RowOk w w' m m' c s)
    (hr : ∀ r ∈ [w, w', m, m'], t.gpr r = s.gpr r) (hc : |(t.gpr c).toInt| ≤ 2 ^ 60) : RowOk w w' m m' c t := by
  obtain ⟨a, b, a', b', bd, -⟩ := h
  have ew := hr w (by simp); have ew' := hr w' (by simp); have em := hr m (by simp); have em' := hr m' (by simp)
  exact ⟨by rw [em, ew]; exact a, by rw [em]; exact b, by rw [em', ew']; exact a', by rw [em']; exact b',
    by rw [ew, ew']; exact bd, hc⟩

/-- The registers of a row are apart. -/
abbrev RowSep (w w' m m' c : Reg) : Prop :=
  RowReg w ∧ RowReg w' ∧ RowReg m ∧ RowReg m' ∧ RowReg c

/-- A row's next word: `x8 + 2^64 c = w x2 + w' x3 + c`, the carries signed. -/
theorem updRow_ok (s : State) {w w' m m' c : Reg} (hr : RowSep w w' m m' c) (hs : RowOk w w' m m' c s) :
    WP isa (.block (updRow w w' m m' c)) s fun t =>
      ((t.gpr .x8).toNat : Int) + 2 ^ 64 * (t.gpr c).toInt =
        (s.gpr w).toInt * (s.gpr .x2).toNat + (s.gpr w').toInt * (s.gpr .x3).toNat + (s.gpr c).toInt ∧
      |(t.gpr c).toInt| ≤ 2 ^ 60 ∧ Keeps [.x8, .x16, .x17, c] s t := by
  obtain ⟨qw, qw', qm, qm', qc⟩ := hr
  obtain ⟨h10, hm, h11, hm', hw, hc⟩ := hs
  have ne : ∀ {r}, RowReg r → r ∉ [Reg.x8, .x16, .x17] := fun h h' => h (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h' ⊢; rcases h' with h' | h' | h' <;> simp only [h', true_or, or_true])
  rw [updRow, List.append_assoc, WP.block_append_iff]
  refine WP.mono (updMul_ok s qw qm h10 hm) fun s₁ ⟨e₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (updMla_ok s₁ qw' qm' (by rw [k₁.gpr _ (ne qm'), k₁.gpr _ (ne qw')]; exact h11)
    (by rw [k₁.gpr _ (ne qm')]; exact hm')) fun s₂ ⟨e₂, k₂⟩ => ?_
  rw [k₁.gpr _ (ne qw'), k₁.gpr .x3 (by decide)] at e₂
  refine WP.mono (updCarry_ok s₂ qc) fun t ⟨e₃, k₃⟩ => ?_
  rw [k₂.gpr _ (ne qc), k₁.gpr _ (ne qc)] at e₃
  obtain ⟨a1, a2⟩ := mul_bound (w := (s.gpr w).toInt) (s.gpr .x2).isLt
  obtain ⟨b1, b2⟩ := mul_bound (w := (s.gpr w').toInt) (s.gpr .x3).isLt
  obtain ⟨c1, c2⟩ := abs_le.mp hc
  obtain hl := (t.gpr .x8).isLt
  obtain e : ((t.gpr .x8).toNat : Int) + 2 ^ 64 * (t.gpr c).toInt =
      (s.gpr w).toInt * (s.gpr .x2).toNat + (s.gpr w').toInt * (s.gpr .x3).toNat + (s.gpr c).toInt := by
    refine lin_exact (Int.natCast_nonneg _) (by omega_using [hl]) rfl ?_ (by omega_using [a1, b1, c1, hw])
      (by omega_using [a2, b2, c2, hw])
    generalize (s.gpr w).toInt * ((s.gpr .x2).toNat : Int) = P at *
    generalize (s.gpr w').toInt * ((s.gpr .x3).toNat : Int) = P' at *
    omega_using [e₁, e₂, e₃]
  refine ⟨e, abs_le.mpr ?_, ((k₁.mono ?_).trans (k₂.mono ?_)).trans (k₃.mono ?_)⟩
  · generalize (s.gpr w).toInt * ((s.gpr .x2).toNat : Int) = P at *
    generalize (s.gpr w').toInt * ((s.gpr .x3).toNat : Int) = P' at *
    constructor
    · omega_using [e, a1, b1, c1, hw, hl]
    · omega_using [e, a2, b2, c2, hw, hl]
  all_goals
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with rfl | rfl | rfl <;> simp only [true_or, or_true]

/-- A working space, whatever `x0` holds. -/
structure Wsp (s : State) (base : Addr) (size : Nat) : Prop where
  wr : (⟨base, size⟩ : Region) ∈ s.wr
  nowrap : base.toNat + size ≤ 2 ^ 64

theorem Wsp.of_scr {s : State} {base : Addr} {size : Nat} (h : Scr s base size) : Wsp s base size := ⟨h.wr, h.nowrap⟩

theorem Wsp.congr {s t : State} {base : Addr} {size : Nat} (h : Wsp s base size) (e : t.wr = s.wr) :
    Wsp t base size := ⟨e ▸ h.wr, h.nowrap⟩

theorem Wsp.contains {s : State} {base : Addr} {size : Nat} (h : Wsp s base size) {d : Nat} (hd : d + 8 ≤ size) :
    (⟨base, size⟩ : Region).Contains (off base d) 8 :=
  Offset.contains_base base hd (by have := h.nowrap; omega_using [this, hd])

/-- A load through a pointer into the working space. -/
theorem ldAt_ok {s : State} {base : Addr} {size : Nat} (hs : Wsp s base size) {t r : Reg} {p o : Nat}
    (hr : s.gpr r = off base p) (ho : o % 8 = 0 ∧ o < 32768) (hd : p + o + 8 ≤ size) :
    WP isa (.block [.ldr .x t r o]) s fun s' => s'.gpr t = word s.mem base (p + o) ∧ Keeps [t] s s' := by
  apply WP.of_runBlock
  have e : s.gpr r + BitVec.ofNat 64 o = off base (p + o) := by rw [hr]; exact Offset.add_add base p o
  simp only [runBlock_cons, exec_ldr_x (s := s) (t := t) (n := r) (off := o) ho
    (by rw [e]; exact ⟨_, List.mem_append_right _ hs.wr, hs.contains hd⟩), e, runStep_some, runBlock_nil,
    RegUpd.gpr_write_self, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, ⟨fun r' hr' => ?_, rfl, rfl, rfl, rfl⟩⟩
  simp only [List.mem_singleton] at hr'
  exact RegUpd.gpr_write_of_ne _ _ _ hr'

/-- A store through a pointer into the working space. -/
theorem stAt_ok {s : State} {base : Addr} {size : Nat} (hs : Wsp s base size) {t r : Reg} {p o : Nat}
    (hr : s.gpr r = off base p) (ho : o % 8 = 0 ∧ o < 32768) (hd : p + o + 8 ≤ size) :
    WP isa (.block [.str .x t r o]) s fun s' => s' = { s with mem := s.mem.writeW (off base (p + o)) (s.gpr t) } := by
  apply WP.of_runBlock
  have e : s.gpr r + BitVec.ofNat 64 o = off base (p + o) := by rw [hr]; exact Offset.add_add base p o
  simp only [runBlock_cons, exec_str_x (s := s) (t := t) (n := r) (off := o) ho
    (by rw [e]; exact ⟨_, hs.wr, hs.contains hd⟩), e, runStep_some, runBlock_nil, Option.some.injEq,
    exists_eq_left']

/-- The masks of the matrix's signs, and no carries. -/
theorem updHead_ok (s : State) (h : |(s.gpr .x4).toInt| + |(s.gpr .x5).toInt| ≤ 2 ^ 59)
    (h' : |(s.gpr .x6).toInt| + |(s.gpr .x7).toInt| ≤ 2 ^ 59) : WP isa (.block updHead) s fun t =>
    RowOk .x4 .x5 .x9 .x10 .x13 t ∧ RowOk .x6 .x7 .x11 .x12 .x14 t ∧ t.gpr .x13 = 0 ∧ t.gpr .x14 = 0 ∧
      Keeps [.x9, .x10, .x11, .x12, .x13, .x14] s t := by
  apply WP.of_runBlock
  simp only [updHead, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
    reduceCtorEq, ↓reduceIte, Option.some.injEq, exists_eq_left', show 63 < Size.x.bits from by decide,
    show 16 * 0 < Size.x.bits from by decide]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by decide, by decide, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  case refine_13 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr, ↓reduceIte]
  all_goals simp only [RegUpd.gpr_write, reduceCtorEq, ↓reduceIte]
  all_goals first
    | exact (asr63 _).1
    | exact (asr63 _).2
    | with_reducible assumption
    | decide

/-- The two rows' next words, loaded. -/
theorem updLoad_ok {s : State} {base : Addr} {size : Nat} (hs : Wsp s base size) {r : Reg} {p q : Nat}
    (h1 : s.gpr r = off base p) (h2 : s.gpr .x21 = off base q) (hp : p + 16 ≤ size) (hq : q + 16 ≤ size) :
    WP isa (.block (updLoad r)) s fun t => t.gpr .x2 = word s.mem base (p + 8) ∧
      t.gpr .x3 = word s.mem base (q + 8) ∧ Keeps [.x2, .x3] s t := by
  rw [updLoad, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (ldAt_ok hs h1 (by decide) (by omega_using [hp])) fun s₁ ⟨l₁, k₁⟩ => ?_
  refine WP.mono (ldAt_ok (hs.congr k₁.wr) (p := q) (o := 8) (by rw [k₁.gpr _ (by decide)]; exact h2) (by decide) (by omega_using [hq]))
    fun t ⟨l₂, k₂⟩ => ⟨?_, ?_, (k₁.mono (by decide)).trans (k₂.mono (by decide))⟩
  · rw [k₂.gpr _ (by decide)]; exact l₁
  · rw [l₂, k₁.mem]

/-- The combination `W + 2^(64 i) c = u X + v Y` of `i` words, for its carry `c`. -/
def RowVal (u v : Int) (i X Y : Nat) (c : Int) (W : Nat) : Prop :=
  W < 2 ^ (64 * i) ∧ (W : Int) + 2 ^ (64 * i) * c = u * X + v * Y

theorem RowVal.succ {u v c c' : Int} {i X Y W x y l : Nat} (h : RowVal u v i X Y c W) (hl : l < 2 ^ 64)
    (e : (l : Int) + 2 ^ 64 * c' = u * x + v * y + c) :
    RowVal u v (i + 1) (X + 2 ^ (64 * i) * x) (Y + 2 ^ (64 * i) * y) c' (W + 2 ^ (64 * i) * l) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · rw [pow64_succ]
    calc W + 2 ^ (64 * i) * l < 2 ^ (64 * i) + 2 ^ (64 * i) * l := Nat.add_lt_add_right h1 _
      _ = 2 ^ (64 * i) * (l + 1) := by ring
      _ ≤ 2 ^ (64 * i) * 2 ^ 64 := Nat.mul_le_mul_left _ hl
      _ = _ := Nat.mul_comm _ _
  · push_cast
    rw [show (2 : Int) ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 by rw [Nat.mul_add, pow_add]]
    linear_combination h2 + 2 ^ (64 * i) * e

/-- The combination's congruence. -/
theorem RowVal.cong {u v c : Int} {i X Y W : Nat} (h : RowVal u v i X Y c W) :
    (W : Int) % ((2 ^ (64 * i) : Nat) : Int) = (u * X + v * Y) % ((2 ^ (64 * i) : Nat) : Int) := by
  rw [← h.2]; push_cast; rw [Int.add_mul_emod_self_left]

/-! ### `f` and `g` -/

/-- A row's word of `fgFn`: `l` the next word of the combination, and `e` stored,
the word before shifted by `59` with its low bits. -/
theorem fgRow_ok {s : State} {base : Addr} {size : Nat} (hs : Wsp s base size) {w w' m m' c l d : Reg}
    (hr : RowSep w w' m m' c) (hl : RowReg l ∧ l ≠ c) (hd : RowReg d ∧ d ≠ c) (ho : RowOk w w' m m' c s) {p : Nat}
    (hp : s.gpr d = off base p) (hp' : p + 8 ≤ size) :
    WP isa (.block (fgRow w w' m m' c l d)) s fun t => ∃ e : BitVec 64,
      ((t.gpr l).toNat : Int) + 2 ^ 64 * (t.gpr c).toInt =
        (s.gpr w).toInt * (s.gpr .x2).toNat + (s.gpr w').toInt * (s.gpr .x3).toNat + (s.gpr c).toInt ∧
      |(t.gpr c).toInt| ≤ 2 ^ 60 ∧ t.mem = s.mem.writeW (off base p) e ∧
      e.toNat = ((s.gpr l).toNat / 2 ^ 59 + 2 ^ 5 * (t.gpr l).toNat) % 2 ^ 64 ∧
      KeepRegs [.x8, .x16, .x17, c, l] s t := by
  obtain ⟨hl, hlc⟩ := hl; obtain ⟨hd, hdc⟩ := hd
  have hl0 := hl; have hd0 := hd; have hc0 := hr.2.2.2.2
  simp only [RowReg, List.mem_cons, List.not_mem_nil, or_false, not_or] at hl hd hc0
  rw [fgRow, WP.block_append_iff]
  refine WP.mono (updRow_ok s hr ho) fun s₁ ⟨e₁, c₁, k₁⟩ => ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (extr59_ok s₁ .x17 .x8 l) fun s₂ ⟨e₂, k₂, _⟩ => ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (stAt_ok (t := .x17) (hs.congr (k₂.wr.trans k₁.wr)) (r := d) (p := p) (o := 0)
    (by rw [k₂.gpr _ (by simp [hd]), k₁.gpr _ (by simp [hd, hdc])]; exact hp) (by decide) hp') fun s₃ e₃ => ?_
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, Option.some.injEq,
    exists_eq_left']
  have g₃ : s₃.gpr = s₂.gpr := by rw [e₃]
  have hcl : ¬ c = l := fun h => hlc h.symm
  have x8 : s₂.gpr .x8 = s₁.gpr .x8 := k₂.gpr _ (by decide)
  refine ⟨s₂.gpr .x17, ?_, ?_, ?_, ?_, ⟨fun r hr => ?_, ?_, ?_, ?_⟩⟩
  · rw [RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne _ _ _ hcl, BitVec.setWidth_eq, g₃, x8, k₂.gpr _ (by simp [hc0])]
    exact e₁
  · rw [RegUpd.gpr_write_of_ne _ _ _ hcl, g₃, k₂.gpr _ (by simp [hc0])]; exact c₁
  · rw [RegUpd.mem_write, e₃, k₂.mem, k₁.mem, Nat.add_zero]
  · rw [e₂, RegUpd.gpr_write_self, BitVec.setWidth_eq, g₃, x8, k₁.gpr l (by simp [hl, hlc])]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [RegUpd.gpr_write_of_ne _ _ _ hr.2.2.2.2, g₃, k₂.gpr _ (by simp [hr]), k₁.gpr _ (by simp [hr])]
  · rw [RegUpd.rd_write, e₃]; exact k₂.rd.trans k₁.rd
  · rw [RegUpd.wr_write, e₃]; exact k₂.wr.trans k₁.wr
  · rw [RegUpd.sp_write, e₃]; exact k₂.sp.trans k₁.sp

/-- What a row of `fgFn` has stored after `i` words of the combination `W`: `W / 2^59`'s
words below its last, which is in `l`. -/
def FgOut (mem : Mem) (base : Addr) (d i W l : Nat) : Prop :=
  ∀ k, i = k + 1 → wordsVal mem base d k = W / 2 ^ 59 % 2 ^ (64 * k) ∧ l = W / 2 ^ (64 * k)

theorem FgOut.succ {mem mem' : Mem} {base : Addr} {d i W l q e : Nat} (h : FgOut mem base d i W l)
    (hW : W < 2 ^ (64 * i)) (he : e = (l / 2 ^ 59 + 2 ^ 5 * q) % 2 ^ 64)
    (hm : ∀ k, i = k + 1 → wordsVal mem' base d i = wordsVal mem base d k + 2 ^ (64 * k) * e) :
    FgOut mem' base d (i + 1) (W + 2 ^ (64 * i) * q) q := by
  intro k hk
  obtain rfl : k = i := by omega_using [hk]
  refine ⟨?_, by rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hW, Nat.zero_add]⟩
  cases k with
  | zero => simp only [wordsVal, Nat.mul_zero, Nat.pow_zero, Nat.mod_one]
  | succ j =>
    obtain ⟨h1, h2⟩ := h j rfl
    have key := shr_arith j (W % 2 ^ (64 * j)) (W / 2 ^ (64 * j)) q (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [Nat.mod_add_div] at key
    rw [hm j rfl, h1, he, h2, pow64_succ, Nat.mul_comm (2 ^ 64)]
    exact key.symm

/-- The registers both updates change; `abFn` changes `x0` and `x1` too. -/
abbrev updRegs : List Reg :=
  [.x2, .x3, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21, .x22, .x23, .x24, .x25]

/-- What `fgFn` keeps from the loop's entry `s`, with `j` words of `L` left. -/
structure FgInv (base : Addr) (F G L : Nat) (s : State) (j : Nat) (t : State) : Prop where
  pf : t.gpr .x24 = off base (F + 8 * (L - j))
  pg : t.gpr .x21 = off base (G + 8 * (L - j))
  cnt : t.gpr .x22 = BitVec.ofNat 64 j
  r1 : RowOk .x4 .x5 .x9 .x10 .x13 t
  r2 : RowOk .x6 .x7 .x11 .x12 .x14 t
  v1 : ∃ W, RowVal (s.gpr .x4).toInt (s.gpr .x5).toInt (L - j) (wordsVal s.mem base (F + 8) (L - j))
    (wordsVal s.mem base (G + 8) (L - j)) (t.gpr .x13).toInt W ∧ FgOut t.mem base (F + 8) (L - j) W (t.gpr .x15).toNat
  v2 : ∃ W, RowVal (s.gpr .x6).toInt (s.gpr .x7).toInt (L - j) (wordsVal s.mem base (F + 8) (L - j))
    (wordsVal s.mem base (G + 8) (L - j)) (t.gpr .x14).toInt W ∧ FgOut t.mem base (G + 8) (L - j) W (t.gpr .x23).toNat
  keep : KeepRegs updRegs s t
  out : Unch base [(F, 8 * (L - j)), (G, 8 * (L - j))] s.mem t.mem

/-- The top word of `i + 1` stored at `d + 8 i - 8`. -/
theorem store_top {mem mem' : Mem} {base : Addr} {d k : Nat} {e : BitVec 64}
    (O : wordsVal mem' base d k = wordsVal mem base d k) (w : word mem' base (d + 8 * k) = e) :
    wordsVal mem' base d (k + 1) = wordsVal mem base d k + 2 ^ (64 * k) * e.toNat := by
  rw [wordsVal_succ_top, O, w]

theorem ptr_next {base : Addr} {p i : Nat} {t : State} {r : Reg} (h : t.gpr r = off base (p + 8 * i)) :
    t.gpr r + BitVec.ofNat 64 8 = off base (p + 8 * (i + 1)) := by
  rw [h]; exact Offset.add_add base (p + 8 * i) 8

theorem cnt_next {t : State} {r : Reg} {j : Nat} (h : t.gpr r = BitVec.ofNat 64 j) (hj : 1 ≤ j) :
    t.gpr r - BitVec.ofNat 64 1 = BitVec.ofNat 64 (j - 1) := by
  rw [h]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega_using [hj]

/-- A word of `fgFn`. -/
theorem fgStep_ok {s : State} {base : Addr} {size F G L j : Nat} (hs : Wsp s base size)
    (hF : F + 8 * (L + 1) ≤ size) (hG : G + 8 * (L + 1) ≤ size) (hFG : F + 8 * (L + 1) ≤ G)
    (hj : 1 ≤ j) (hjL : j ≤ L) {t : State} (I : FgInv base F G L s j t) :
    WP isa (.block fgStep) t fun u => FgInv base F G L s (j - 1) u := by
  have hn := hs.nowrap
  obtain ⟨i, rfl⟩ : ∃ i, L = i + j := ⟨L - j, by omega_using [hjL]⟩
  have ei : i + j - (j - 1) = i + 1 := by omega_using [hj]
  obtain ⟨pf, pg, cnt, r1, r2, ⟨W1, v1, o1⟩, ⟨W2, v2, o2⟩, K, O⟩ := I
  rw [Nat.add_sub_cancel] at pf pg v1 o1 v2 o2 O
  have ht := hs.congr K.wr
  rw [fgStep, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (updLoad_ok ht pf pg (by omega_using [hF, hj]) (by omega_using [hG, hj])) fun s₁ ⟨lx, ly, k₁⟩ => ?_
  have h₁ := ht.congr k₁.wr
  rw [WP.block_append_iff]
  refine WP.mono (fgRow_ok h₁ (by decide) (by decide) (by decide)
    (r1.congr (fun r hr => k₁.gpr r (by revert r; decide)) (by rw [k₁.gpr _ (by decide)]; exact r1.c))
    (p := F + 8 * i) (by rw [k₁.gpr _ (by decide)]; exact pf) (by omega_using [hF, hj]))
    fun s₂ ⟨e, e₂, c₂, m₂, l₂, k₂⟩ => ?_
  have h₂ := h₁.congr k₂.wr
  have g₂ : ∀ r ∉ [Reg.x2, .x3, .x8, .x16, .x17, .x13, .x15], s₂.gpr r = t.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [k₂.gpr r (by simp [hr]), k₁.gpr r (by simp [hr])]
  rw [WP.block_append_iff]
  refine WP.mono (fgRow_ok h₂ (by decide) (by decide) (by decide)
    (r2.congr (fun r hr => g₂ r (by revert r; decide)) (by rw [g₂ _ (by decide)]; exact r2.c))
    (p := G + 8 * i) (by rw [g₂ _ (by decide)]; exact pg) (by omega_using [hG, hj]))
    fun s₃ ⟨f, e₃, c₃, m₃, l₃, k₃⟩ => ?_
  have g₃ : ∀ r ∉ [Reg.x2, .x3, .x8, .x16, .x17, .x13, .x15, .x14, .x23], s₃.gpr r = t.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [k₃.gpr r (by simp [hr]), g₂ r (by simp [hr])]
  -- The loaded words are the entry's.
  have rd : ∀ d, d = F ∨ d = G → word t.mem base (d + 8 * i + 8) = word s.mem base (d + 8 + 8 * i) := fun d hd => by
    rw [show d + 8 * i + 8 = d + 8 + 8 * i by omega_using []]
    refine O.word (fun w hw => ?_) (by rcases hd with rfl | rfl <;> omega_using [hF, hG, hn, hj])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> rcases hd with rfl | rfl <;> omega_using [hFG, hj]
  rw [k₁.gpr .x4 (by decide), k₁.gpr .x5 (by decide), k₁.gpr .x13 (by decide), lx, ly, rd F (.inl rfl), rd G (.inr rfl),
    K.gpr .x4 (by decide), K.gpr .x5 (by decide)] at e₂
  rw [g₂ .x6 (by decide), g₂ .x7 (by decide), g₂ .x14 (by decide), k₂.gpr .x2 (by decide), k₂.gpr .x3 (by decide), lx, ly,
    rd F (.inl rfl), rd G (.inr rfl), K.gpr .x6 (by decide), K.gpr .x7 (by decide)] at e₃
  rw [k₁.gpr .x15 (by decide)] at l₂
  rw [g₂ .x23 (by decide)] at l₃
  -- The memory.
  rw [m₂, k₁.mem] at m₃
  have OF := writeW_outside t.mem base (d := F + 8 * i) e (by omega_using [hF, hn, hj])
  have OG := writeW_outside (t.mem.writeW (off base (F + 8 * i)) e) base (d := G + 8 * i) f (by omega_using [hG, hn, hj])
  rw [← m₃] at OG
  have wF : word s₃.mem base (F + 8 * i) = e := by
    rw [OG.word (by omega_using [hFG, hj]) (by omega_using [hF, hn, hj]), word_writeW_self]
  have wG : word s₃.mem base (G + 8 * i) = f := by rw [m₃, word_writeW_self]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write,
    reduceCtorEq, ↓reduceIte, Option.some.injEq, exists_eq_left', show (8 : Nat) < 4096 by decide,
    show (1 : Nat) < 4096 by decide]
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨W1 + 2 ^ (64 * i) * (s₂.gpr .x15).toNat, ?_, ?_⟩,
    ⟨W2 + 2 ^ (64 * i) * (s₃.gpr .x23).toNat, ?_, ?_⟩, ?_, ?_⟩
  all_goals try rw [ei]
  all_goals try simp only [RegUpd.gpr_write, RegUpd.mem_write, reduceCtorEq, ↓reduceIte]
  · rw [g₃ _ (by decide)]; exact ptr_next pf
  · rw [g₃ _ (by decide)]; exact ptr_next pg
  · rw [g₃ _ (by decide)]; exact cnt_next cnt hj
  · refine r1.congr (fun r hr => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp only [RegUpd.gpr_write, reduceCtorEq, ↓reduceIte] <;> exact g₃ _ (by decide)
    · simp only [RegUpd.gpr_write, reduceCtorEq, ↓reduceIte]; rw [k₃.gpr _ (by decide)]; exact c₂
  · refine r2.congr (fun r hr => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp only [RegUpd.gpr_write, reduceCtorEq, ↓reduceIte] <;> exact g₃ _ (by decide)
    · simp only [RegUpd.gpr_write, reduceCtorEq, ↓reduceIte]; exact c₃
  · rw [k₃.gpr .x13 (by decide), wordsVal_succ_top, wordsVal_succ_top]
    exact v1.succ (BitVec.isLt _) e₂
  · rw [k₃.gpr .x15 (by decide)]
    refine o1.succ v1.1 l₂ fun k hk => ?_
    subst hk
    refine store_top ?_ (by rw [show F + 8 + 8 * k = F + 8 * (k + 1) by omega_using []]; exact wF)
    rw [OG.wordsVal (by omega_using [hFG, hj]) (by omega_using [hF, hn, hj]),
      OF.wordsVal (by omega_using []) (by omega_using [hF, hn, hj])]
  · rw [wordsVal_succ_top, wordsVal_succ_top]
    exact v2.succ (BitVec.isLt _) e₃
  · refine o2.succ v2.1 l₃ fun k hk => ?_
    subst hk
    refine store_top ?_ (by rw [show G + 8 + 8 * k = G + 8 * (k + 1) by omega_using []]; exact wG)
    rw [OG.wordsVal (by omega_using []) (by omega_using [hG, hn, hj]),
      OF.wordsVal (by omega_using [hFG, hj]) (by omega_using [hG, hn, hj])]
  · refine K.trans ⟨fun r hr => ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_write, hr, ↓reduceIte]
      exact g₃ r (by simp [hr])
    · simp only [RegUpd.rd_write]; exact k₃.rd.trans (k₂.rd.trans k₁.rd)
    · simp only [RegUpd.wr_write]; exact k₃.wr.trans (k₂.wr.trans k₁.wr)
    · simp only [RegUpd.sp_write]; exact k₃.sp.trans (k₂.sp.trans k₁.sp)
  · intro x hx
    have h1 := hx (F, 8 * (i + 1)) (by simp)
    have h2 := hx (G, 8 * (i + 1)) (by simp)
    dsimp only at h1 h2
    rw [OG x (by omega_using [h2]), OF x (by omega_using [h1])]
    refine O x fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> omega_using [h1, h2]

theorem asr59 (v : BitVec 64) : (v.sshiftRight 59).toNat = (v.toNat / 2 ^ 59 + 2 ^ 5 * sgnW v) % 2 ^ 64 := by
  have := v.isLt
  have hi := congrArg (· % (2 : Int) ^ 64) (BitVec.toInt_sshiftRight (x := v) (n := 59))
  rw [Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at hi
  have := (v.sshiftRight 59).isLt
  unfold sgnW
  split at hi <;> split at hi <;> split <;> omega_arith

/-- `s = r >> 59`, stored. -/
theorem fgTop_ok {s : State} {base : Addr} {size : Nat} (hs : Wsp s base size) {l d : Reg} (hd : d ≠ .x17) {p : Nat}
    (hp : s.gpr d = off base p) (hp' : p + 8 ≤ size) :
    WP isa (.block [.asr .x .x17 l 59, .str .x .x17 d 0]) s fun t => ∃ e : BitVec 64,
      t.mem = s.mem.writeW (off base p) e ∧ e.toNat = ((s.gpr l).toNat / 2 ^ 59 + 2 ^ 5 * sgnW (s.gpr l)) % 2 ^ 64 ∧
      KeepRegs [.x17] s t := by
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (Q := fun t : State => t.gpr .x17 = (s.gpr l).sshiftRight 59 ∧ Keeps [.x17] s t) ?_ fun s₁ ⟨e₁, k₁⟩ => ?_
  · apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write_self, BitVec.setWidth_eq,
      ↓reduceIte, Option.some.injEq, exists_eq_left', show 59 < Size.x.bits from by decide]
    refine ⟨trivial, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
    simp only [List.mem_singleton] at hr
    exact RegUpd.gpr_write_of_ne _ _ _ hr
  refine WP.mono (stAt_ok (t := .x17) (hs.congr k₁.wr) (r := d) (p := p) (o := 0)
    (by rw [k₁.gpr _ (by simpa using hd)]; exact hp) (by decide) hp') fun t et =>
    ⟨(s.gpr l).sshiftRight 59, ?_, asr59 _, (Keeps.regs k₁).trans (KeepRegs.of_st et)⟩
  rw [et, k₁.mem, e₁, Nat.add_zero]

/-- A row of `fgFn`, its top word stored. -/
theorem FgOut.top {mem mem' : Mem} {base : Addr} {d k W e : Nat} {l : BitVec 64} (h : FgOut mem base d (k + 1) W l.toNat)
    (hW : W < 2 ^ (64 * (k + 1))) (he : e = (l.toNat / 2 ^ 59 + 2 ^ 5 * sgnW l) % 2 ^ 64)
    (hm : wordsVal mem' base d (k + 1) = wordsVal mem base d k + 2 ^ (64 * k) * e) {y z : Int}
    (hy : (W : Int) % ((2 ^ (64 * (k + 1)) : Nat) : Int) = y % ((2 ^ (64 * (k + 1)) : Nat) : Int))
    (hy1 : -((2 ^ (64 * k) * 2 ^ 63 : Nat) : Int) ≤ y) (hy2 : y < ((2 ^ (64 * k) * 2 ^ 63 : Nat) : Int))
    (hz : y = 2 ^ 59 * z) :
    (wordsVal mem' base d (k + 1) : Int) % ((2 ^ (64 * (k + 1)) : Nat) : Int) = z % ((2 ^ (64 * (k + 1)) : Nat) : Int) := by
  obtain ⟨h1, h2⟩ := h k rfl
  have hQ : 2 ^ (64 * (k + 1)) = 2 * (2 ^ (64 * k) * 2 ^ 63) := by
    rw [pow64_succ, show (2 : Nat) ^ 64 = 2 * 2 ^ 63 from rfl]; ring
  have key := shr_arith k (W % 2 ^ (64 * k)) (W / 2 ^ (64 * k)) (sgnW l) (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [Nat.mod_add_div] at key
  have hs : sgnW l = if 2 ^ (64 * k) * 2 ^ 63 ≤ W then 2 ^ 64 - 1 else 0 := by
    rw [sgnW, h2]
    exact if_congr (by rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), Nat.mul_comm]) rfl rfl
  rw [hQ] at hy hW ⊢
  refine Divstep.shr_nat (c := 2 ^ 59) (B := 2 ^ 64) (H := 2 ^ (64 * k) * 2 ^ 63) (V := W) rfl rfl
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) hW hy hy1 hy2 hz ?_
  rw [hm, h1, he, h2, ← key, ← hs, show 2 * (2 ^ (64 * k) * 2 ^ 63) = 2 ^ (64 * k) * 2 ^ 64 by ring]

/-- `f`, `g` updated in place. -/
theorem fgFn_ok {s : State} {base : Addr} {size F G L : Nat} (hs : Wsp s base size)
    (hF : F + 8 * (L + 1) ≤ size) (hG : G + 8 * (L + 1) ≤ size) (hFG : F + 8 * (L + 1) ≤ G) (hL : 1 ≤ L) (hL' : L < 2 ^ 16)
    (h24 : s.gpr .x24 = off base F) (h21 : s.gpr .x21 = off base G) (h22 : s.gpr .x22 = BitVec.ofNat 64 L)
    {u v q r f g : Int} (h4 : (s.gpr .x4).toInt = u) (h5 : (s.gpr .x5).toInt = v)
    (h6 : (s.gpr .x6).toInt = q) (h7 : (s.gpr .x7).toInt = r) (huv : |u| + |v| ≤ 2 ^ 59) (hqr : |q| + |r| ≤ 2 ^ 59)
    (hf : (wordsVal s.mem base (F + 8) L : Int) % ((2 ^ (64 * L) : Nat) : Int) = f % ((2 ^ (64 * L) : Nat) : Int))
    (hg : (wordsVal s.mem base (G + 8) L : Int) % ((2 ^ (64 * L) : Nat) : Int) = g % ((2 ^ (64 * L) : Nat) : Int))
    {p : Nat} (hfb : |f| ≤ p) (hgb : |g| ≤ p) (hp : p < 2 ^ (64 * (L - 1)))
    (hdf : 2 ^ 59 ∣ u * f + v * g) (hdg : 2 ^ 59 ∣ q * f + r * g) :
    WP isa fgFn s fun t =>
      (wordsVal t.mem base (F + 8) L : Int) % ((2 ^ (64 * L) : Nat) : Int) =
        ((u * f + v * g) / 2 ^ 59) % ((2 ^ (64 * L) : Nat) : Int) ∧
      (wordsVal t.mem base (G + 8) L : Int) % ((2 ^ (64 * L) : Nat) : Int) =
        ((q * f + r * g) / 2 ^ 59) % ((2 ^ (64 * L) : Nat) : Int) ∧
      KeepRegs updRegs s t ∧ Unch base [(F, 8 * (L + 1)), (G, 8 * (L + 1))] s.mem t.mem := by
  have hn := hs.nowrap
  subst h4 h5 h6 h7
  refine WP.seq (WP.mono (updHead_ok s huv hqr) fun s₁ ⟨r1, r2, z1, z2, k₁⟩ => WP.seq ?_)
  refine countLoopR_ok (n := L) (by omega_using [hL']) (Inv := fun j t => FgInv base F G L s j t)
    (fun j t h1 h2 I => WP.mono (fgStep_ok hs hF hG hFG h1 h2 I) fun u I => ⟨I, I.cnt⟩) (fun t I => ?_) hL ?_
  swap
  · refine ⟨?_, ?_, ?_, r1, r2, ⟨0, ?_, ?_⟩, ⟨0, ?_, ?_⟩, (Keeps.regs k₁).mono (by decide), ?_⟩
    · rw [Nat.sub_self, k₁.gpr _ (by decide)]; exact h24
    · rw [Nat.sub_self, k₁.gpr _ (by decide)]; exact h21
    · rw [k₁.gpr _ (by decide)]; exact h22
    · rw [Nat.sub_self, z1]; simp [RowVal, wordsVal]
    · intro k hk; omega_using [hk]
    · rw [Nat.sub_self, z2]; simp [RowVal, wordsVal]
    · intro k hk; omega_using [hk]
    · rw [k₁.mem]; exact Unch.refl _ _ _
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega_using [hL]⟩
  obtain ⟨pf, pg, -, -, -, ⟨W1, v1, o1⟩, ⟨W2, v2, o2⟩, K, O⟩ := I
  rw [Nat.sub_zero] at pf pg v1 o1 v2 o2 O
  rw [Nat.add_sub_cancel] at hp
  have ht := hs.congr K.wr
  rw [show fgEnd = [.asr .x .x17 .x15 59, .str .x .x17 .x24 0] ++ [.asr .x .x17 .x23 59, .str .x .x17 .x21 0] from rfl,
    WP.block_append_iff]
  refine WP.mono (fgTop_ok ht (by decide) pf (by omega_using [hF])) fun s₂ ⟨e, m₂, l₂, k₂⟩ => ?_
  refine WP.mono (fgTop_ok (ht.congr k₂.wr) (d := .x21) (p := G + 8 * (k + 1)) (by decide) (by rw [k₂.gpr _ (by decide)]; exact pg)
    (by omega_using [hG])) fun s₃ ⟨e', m₃, l₃, k₃⟩ => ?_
  rw [k₂.gpr _ (by decide)] at l₃
  rw [m₂] at m₃
  have OF := writeW_outside t.mem base (d := F + 8 * (k + 1)) e (by omega_using [hF, hn])
  have OG := writeW_outside (t.mem.writeW (off base (F + 8 * (k + 1))) e) base (d := G + 8 * (k + 1)) e' (by omega_using [hG, hn])
  rw [← m₃] at OG
  obtain ⟨b1, b2⟩ := Divstep.comb_range (A := 2 ^ (64 * k)) huv hfb hgb hp
  obtain ⟨b1', b2'⟩ := Divstep.comb_range (A := 2 ^ (64 * k)) hqr hfb hgb hp
  refine ⟨?_, ?_, K.trans ((k₂.trans k₃).mono (by decide)), fun x hx => ?_⟩
  · refine o1.top v1.1 l₂ ?_ (v1.cong.trans (Divstep.cong_comb hf hg)) b1 b2 (Int.mul_ediv_cancel' hdf).symm
    refine store_top ?_ ?_
    · rw [OG.wordsVal (by omega_using [hFG]) (by omega_using [hF, hn]), OF.wordsVal (by omega_using []) (by omega_using [hF, hn])]
    · rw [show F + 8 + 8 * k = F + 8 * (k + 1) by omega_using [], OG.word (by omega_using [hFG]) (by omega_using [hF, hn]),
        word_writeW_self]
  · refine o2.top v2.1 l₃ ?_ (v2.cong.trans (Divstep.cong_comb hf hg)) b1' b2' (Int.mul_ediv_cancel' hdg).symm
    refine store_top ?_ ?_
    · rw [OG.wordsVal (by omega_using []) (by omega_using [hG, hn]), OF.wordsVal (by omega_using [hFG]) (by omega_using [hG, hn])]
    · rw [show G + 8 + 8 * k = G + 8 * (k + 1) by omega_using [], m₃, word_writeW_self]
  · have h1 := hx (F, 8 * (k + 1 + 1)) (by simp)
    have h2 := hx (G, 8 * (k + 1 + 1)) (by simp)
    dsimp only at h1 h2
    rw [OG x (by omega_using [h2]), OF x (by omega_using [h1])]
    refine O x fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> omega_using [h1, h2]

/-! ### `a` and `b` -/

/-- `x8 + k [x1] + h`, its carry in `h`. -/
theorem abRed_ok {s : State} {base : Addr} {size : Nat} (hs : Wsp s base size) {k h : Reg} (hk : RowReg k) (hh : RowReg h)
    {p : Nat} (hp : s.gpr .x1 = off base p) (hp' : p + 8 ≤ size) :
    WP isa (.block (abRed k h)) s fun t =>
      (t.gpr .x8).toNat + 2 ^ 64 * (t.gpr h).toNat =
        (s.gpr .x8).toNat + (s.gpr k).toNat * (word s.mem base p).toNat + (s.gpr h).toNat ∧
      Keeps [.x8, .x16, .x17, h] s t := by
  simp only [RowReg, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk hh
  rw [abRed, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (ldAt_ok hs hp (o := 0) (by decide) hp') fun s₁ ⟨l₁, k₁⟩ => ?_
  rw [Nat.add_zero] at l₁
  have g8 := k₁.gpr .x8 (by decide); have gk := k₁.gpr k (by simp [hk]); have gh := k₁.gpr h (by simp [hh])
  rw [← l₁, ← g8, ← gk, ← gh]
  have hh' : ¬ Reg.x8 = h := fun e => hh.2.2.1 e.symm
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
    RegUpd.gpr_addWithCarry, RegUpd.c_addWithCarry, CondCode.holds, reduceCtorEq, ↓reduceIte,
    Option.some.injEq, exists_eq_left', hk, hh, hh']
  refine ⟨?_, ⟨fun r hr => ?_, k₁.mem, k₁.rd, k₁.wr, k₁.sp⟩⟩
  · have hP := umulh_le (s₁.gpr k) (s₁.gpr .x17)
    have h1 : (s₁.gpr k * s₁.gpr .x17).toNat = ((s₁.gpr k).toNat * (s₁.gpr .x17).toNat) % 2 ^ 64 := mul_toNat _ _
    have hd := Nat.mod_add_div ((s₁.gpr k).toNat * (s₁.gpr .x17).toNat) (2 ^ 64)
    have hsum : (s₁.gpr k).toNat * (s₁.gpr .x17).toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (Nat.le_pred_of_lt (BitVec.isLt _)) (Nat.le_pred_of_lt (BitVec.isLt _))
    have := (s₁.gpr .x8).isLt; have := (s₁.gpr h).isLt
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.toNat, Bool.cond_false, Nat.add_zero, BitVec.toNat_add,
      h1, BitVec.toNat_ofNat, Nat.mod_mod, Nat.zero_mod]
    dsimp only [Size.bits]
    generalize (s₁.gpr k).toNat * (s₁.gpr .x17).toNat = P at *
    generalize (s₁.gpr .x8).toNat = l at *
    generalize (s₁.gpr h).toNat = c at *
    have one : BitVec.toNat (1 : BitVec 64) = 1 := rfl
    split <;> split <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, one] <;> omega_arith
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, RegUpd.gpr_addWithCarry, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ↓reduceIte]
    exact k₁.gpr r (by simp [hr])

/-- A row's word of `abFn`. -/
theorem abRow_ok {s : State} {base : Addr} {size : Nat} (hs : Wsp s base size) {w w' m m' c k h d : Reg}
    (hr : RowSep w w' m m' c) (hk : RowReg k ∧ k ≠ c) (hh : RowReg h ∧ h ≠ c) (hd : RowReg d ∧ d ≠ c ∧ d ≠ h)
    (h1 : c ≠ .x1) (ho : RowOk w w' m m' c s) {p o : Nat} (hp : s.gpr d = off base p) (hp' : p + 8 ≤ size)
    (hm : s.gpr .x1 = off base o) (hm' : o + 8 ≤ size) :
    WP isa (.block (abRow w w' m m' c k h d)) s fun t => ∃ (l : Nat) (e : BitVec 64), l < 2 ^ 64 ∧
      (l : Int) + 2 ^ 64 * (t.gpr c).toInt =
        (s.gpr w).toInt * (s.gpr .x2).toNat + (s.gpr w').toInt * (s.gpr .x3).toNat + (s.gpr c).toInt ∧
      |(t.gpr c).toInt| ≤ 2 ^ 60 ∧
      e.toNat + 2 ^ 64 * (t.gpr h).toNat = l + (s.gpr k).toNat * (word s.mem base o).toNat + (s.gpr h).toNat ∧
      t.mem = s.mem.writeW (off base p) e ∧ KeepRegs [.x8, .x16, .x17, c, h] s t := by
  obtain ⟨hk, hkc⟩ := hk; obtain ⟨hh, hhc⟩ := hh; obtain ⟨hd, hdc, hdh⟩ := hd
  have hk0 := hk; have hh0 := hh; have hc := hr.2.2.2.2
  simp only [RowReg, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk hh hd hc
  have h1' : ¬ Reg.x1 = c := fun e => h1 e.symm
  have hch : ¬ c = h := fun e => hhc e.symm
  rw [abRow, List.append_assoc, WP.block_append_iff]
  refine WP.mono (updRow_ok s hr ho) fun s₁ ⟨e₁, c₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (abRed_ok (hs.congr k₁.wr) hk0 hh0 (by rw [k₁.gpr _ (by simp [h1'])]; exact hm) hm') fun s₂ ⟨e₂, k₂⟩ => ?_
  rw [k₁.gpr k (by simp [hk, hkc]), k₁.gpr h (by simp [hh, hhc]), k₁.mem] at e₂
  refine WP.mono (stAt_ok (t := .x8) (hs.congr (k₂.wr.trans k₁.wr)) (r := d) (p := p) (o := 0)
    (by rw [k₂.gpr _ (by simp [hd, hdh]), k₁.gpr _ (by simp [hd, hdc])]; exact hp) (by decide) hp') fun t et => ?_
  have g : t.gpr = s₂.gpr := by rw [et]
  have gc : t.gpr c = s₁.gpr c := by rw [g, k₂.gpr _ (by simp [hc, hch])]
  refine ⟨(s₁.gpr .x8).toNat, s₂.gpr .x8, BitVec.isLt _, by rw [gc]; exact e₁, by rw [gc]; exact c₁, by rw [g]; exact e₂,
    by rw [et, k₂.mem, k₁.mem, Nat.add_zero], KeepRegs.trans ⟨fun r hr => ?_, k₂.rd.trans k₁.rd, k₂.wr.trans k₁.wr,
      k₂.sp.trans k₁.sp⟩ (KeepRegs.of_st et)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  rw [k₂.gpr _ (by simp [hr]), k₁.gpr _ (by simp [hr])]

/-- What `abFn` keeps from its entry `s` through its loop, with `j` words of `n` left, for the factors `K₁`, `K₂`. -/
structure AbInv (base : Addr) (A B o n : Nat) (K₁ K₂ : BitVec 64) (s : State) (j : Nat) (t : State) : Prop where
  pa : t.gpr .x0 = off base (A + 8 * (n - j))
  pb : t.gpr .x21 = off base (B + 8 * (n - j))
  pm : t.gpr .x1 = off base (o + 8 * (n - j))
  cnt : t.gpr .x22 = BitVec.ofNat 64 j
  k1 : t.gpr .x24 = K₁
  k2 : t.gpr .x25 = K₂
  r1 : RowOk .x4 .x5 .x9 .x10 .x13 t
  r2 : RowOk .x6 .x7 .x11 .x12 .x14 t
  v1 : ∃ W, RowVal (s.gpr .x4).toInt (s.gpr .x5).toInt (n - j) (wordsVal s.mem base (A + 8) (n - j))
    (wordsVal s.mem base (B + 8) (n - j)) (t.gpr .x13).toInt W ∧
    wordsVal t.mem base A (n - j) + 2 ^ (64 * (n - j)) * (t.gpr .x15).toNat = W + K₁.toNat * wordsVal s.mem base o (n - j)
  v2 : ∃ W, RowVal (s.gpr .x6).toInt (s.gpr .x7).toInt (n - j) (wordsVal s.mem base (A + 8) (n - j))
    (wordsVal s.mem base (B + 8) (n - j)) (t.gpr .x14).toInt W ∧
    wordsVal t.mem base B (n - j) + 2 ^ (64 * (n - j)) * (t.gpr .x23).toNat = W + K₂.toNat * wordsVal s.mem base o (n - j)
  keep : KeepRegs (.x0 :: .x1 :: updRegs) s t
  out : Unch base [(A, 8 * (n - j)), (B, 8 * (n - j))] s.mem t.mem

/-- The next word of a reduction. -/
theorem red_arith {S A h W k P e h' l w : Nat} (e₁ : S + A * h = W + k * P) (e₂ : e + 2 ^ 64 * h' = l + k * w + h) :
    S + A * e + 2 ^ 64 * A * h' = W + A * l + k * (P + A * w) := by
  zify at e₁ e₂ ⊢
  linear_combination e₁ + (A : Int) * e₂

/-- A word of `abFn`. -/
theorem abStep_ok {s : State} {base : Addr} {size A B o n j : Nat} {K₁ K₂ : BitVec 64} (hs : Wsp s base size)
    (hA : A + 8 * (n + 2) ≤ size) (hB : B + 8 * (n + 2) ≤ size) (hAB : A + 8 * (n + 2) ≤ B) (ho : o + 8 * n ≤ size)
    (hoA : o + 8 * n ≤ A ∨ A + 8 * (n + 2) ≤ o) (hoB : o + 8 * n ≤ B ∨ B + 8 * (n + 2) ≤ o)
    (hj : 1 ≤ j) (hjn : j ≤ n) {t : State} (I : AbInv base A B o n K₁ K₂ s j t) :
    WP isa (.block abStep) t fun u => AbInv base A B o n K₁ K₂ s (j - 1) u := by
  have hn := hs.nowrap
  obtain ⟨i, rfl⟩ : ∃ i, n = i + j := ⟨n - j, by omega_using [hjn]⟩
  have ei : i + j - (j - 1) = i + 1 := by omega_using [hj]
  obtain ⟨pa, pb, pm, cnt, q1, q2, r1, r2, ⟨W1, v1, o1⟩, ⟨W2, v2, o2⟩, K, O⟩ := I
  rw [Nat.add_sub_cancel] at pa pb pm v1 o1 v2 o2 O
  have ht := hs.congr K.wr
  rw [abStep, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (updLoad_ok ht pa pb (by omega_using [hA, hj]) (by omega_using [hB, hj])) fun s₁ ⟨lx, ly, k₁⟩ => ?_
  have h₁ := ht.congr k₁.wr
  rw [WP.block_append_iff]
  refine WP.mono (abRow_ok h₁ (by decide) (by decide) (by decide) (by decide) (by decide)
    (r1.congr (fun r hr => k₁.gpr r (by revert r; decide)) (by rw [k₁.gpr _ (by decide)]; exact r1.c))
    (p := A + 8 * i) (o := o + 8 * i) (by rw [k₁.gpr _ (by decide)]; exact pa) (by omega_using [hA, hj])
    (by rw [k₁.gpr _ (by decide)]; exact pm) (by omega_using [ho, hj]))
    fun s₂ ⟨l, e, hl, e₂, c₂, x₂, m₂, k₂⟩ => ?_
  have h₂ := h₁.congr k₂.wr
  have g₂ : ∀ r ∉ [Reg.x2, .x3, .x8, .x16, .x17, .x13, .x15], s₂.gpr r = t.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [k₂.gpr r (by simp [hr]), k₁.gpr r (by simp [hr])]
  rw [WP.block_append_iff]
  refine WP.mono (abRow_ok h₂ (by decide) (by decide) (by decide) (by decide) (by decide)
    (r2.congr (fun r hr => g₂ r (by revert r; decide)) (by rw [g₂ _ (by decide)]; exact r2.c))
    (p := B + 8 * i) (o := o + 8 * i) (by rw [g₂ _ (by decide)]; exact pb) (by omega_using [hB, hj])
    (by rw [g₂ _ (by decide)]; exact pm) (by omega_using [ho, hj]))
    fun s₃ ⟨l', f, hl', e₃, c₃, x₃, m₃, k₃⟩ => ?_
  have g₃ : ∀ r ∉ [Reg.x2, .x3, .x8, .x16, .x17, .x13, .x15, .x14, .x23], s₃.gpr r = t.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [k₃.gpr r (by simp [hr]), g₂ r (by simp [hr])]
  -- The loaded words are the entry's.
  have rd : ∀ d, d = A ∨ d = B → word t.mem base (d + 8 * i + 8) = word s.mem base (d + 8 + 8 * i) := fun d hd => by
    rw [show d + 8 * i + 8 = d + 8 + 8 * i by omega_using []]
    refine O.word (fun w hw => ?_) (by rcases hd with rfl | rfl <;> omega_using [hA, hB, hn, hj])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> rcases hd with rfl | rfl <;> omega_using [hAB, hj]
  have rm : word t.mem base (o + 8 * i) = word s.mem base (o + 8 * i) := O.word (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> omega_using [hoA, hoB, hj]) (by omega_using [ho, hn, hj])
  have OF := writeW_outside t.mem base (d := A + 8 * i) e (by omega_using [hA, hn, hj])
  have rm₂ : word s₂.mem base (o + 8 * i) = word s.mem base (o + 8 * i) := by
    rw [m₂, k₁.mem, OF.word (by omega_using [hoA, hj]) (by omega_using [ho, hn, hj]), rm]
  rw [k₁.gpr .x4 (by decide), k₁.gpr .x5 (by decide), k₁.gpr .x13 (by decide), lx, ly, rd A (.inl rfl), rd B (.inr rfl),
    K.gpr .x4 (by decide), K.gpr .x5 (by decide)] at e₂
  rw [g₂ .x6 (by decide), g₂ .x7 (by decide), g₂ .x14 (by decide), k₂.gpr .x2 (by decide), k₂.gpr .x3 (by decide), lx, ly,
    rd A (.inl rfl), rd B (.inr rfl), K.gpr .x6 (by decide), K.gpr .x7 (by decide)] at e₃
  rw [k₁.gpr .x24 (by decide), k₁.gpr .x15 (by decide), k₁.mem, rm, q1] at x₂
  rw [g₂ .x25 (by decide), g₂ .x23 (by decide), rm₂, q2] at x₃
  -- The memory.
  rw [m₂, k₁.mem] at m₃
  have OG := writeW_outside (t.mem.writeW (off base (A + 8 * i)) e) base (d := B + 8 * i) f (by omega_using [hB, hn, hj])
  rw [← m₃] at OG
  have wF : word s₃.mem base (A + 8 * i) = e := by
    rw [OG.word (by omega_using [hAB, hj]) (by omega_using [hA, hn, hj]), word_writeW_self]
  have wG : word s₃.mem base (B + 8 * i) = f := by rw [m₃, word_writeW_self]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write,
    reduceCtorEq, ↓reduceIte, Option.some.injEq, exists_eq_left', show (8 : Nat) < 4096 by decide,
    show (1 : Nat) < 4096 by decide]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨W1 + 2 ^ (64 * i) * l, ?_, ?_⟩,
    ⟨W2 + 2 ^ (64 * i) * l', ?_, ?_⟩, ?_, ?_⟩
  all_goals try rw [ei]
  all_goals try simp only [RegUpd.gpr_write, RegUpd.mem_write, reduceCtorEq, ↓reduceIte]
  · rw [g₃ _ (by decide)]; exact ptr_next pa
  · rw [g₃ _ (by decide)]; exact ptr_next pb
  · rw [g₃ _ (by decide)]; exact ptr_next pm
  · rw [g₃ _ (by decide)]; exact cnt_next cnt hj
  · rw [g₃ _ (by decide)]; exact q1
  · rw [g₃ _ (by decide)]; exact q2
  · refine r1.congr (fun r hr => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp only [RegUpd.gpr_write, reduceCtorEq, ↓reduceIte] <;> exact g₃ _ (by decide)
    · simp only [RegUpd.gpr_write, reduceCtorEq, ↓reduceIte]; rw [k₃.gpr _ (by decide)]; exact c₂
  · refine r2.congr (fun r hr => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp only [RegUpd.gpr_write, reduceCtorEq, ↓reduceIte] <;> exact g₃ _ (by decide)
    · simp only [RegUpd.gpr_write, reduceCtorEq, ↓reduceIte]; exact c₃
  · rw [k₃.gpr .x13 (by decide), wordsVal_succ_top, wordsVal_succ_top]
    exact v1.succ hl e₂
  · rw [k₃.gpr .x15 (by decide), store_top (mem := t.mem) (e := e) ?_ wF, pow64_succ, wordsVal_succ_top s.mem base o]
    · exact red_arith o1 x₂
    · rw [OG.wordsVal (by omega_using [hAB, hj]) (by omega_using [hA, hn, hj]),
        OF.wordsVal (by omega_using []) (by omega_using [hA, hn, hj])]
  · rw [wordsVal_succ_top, wordsVal_succ_top]
    exact v2.succ hl' e₃
  · rw [store_top (mem := t.mem) (e := f) ?_ wG, pow64_succ, wordsVal_succ_top s.mem base o]
    · exact red_arith o2 x₃
    · rw [OG.wordsVal (by omega_using []) (by omega_using [hB, hn, hj]),
        OF.wordsVal (by omega_using [hAB, hj]) (by omega_using [hB, hn, hj])]
  · refine K.trans ⟨fun r hr => ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_write, hr, ↓reduceIte]
      exact g₃ r (by simp [hr])
    · simp only [RegUpd.rd_write]; exact k₃.rd.trans (k₂.rd.trans k₁.rd)
    · simp only [RegUpd.wr_write]; exact k₃.wr.trans (k₂.wr.trans k₁.wr)
    · simp only [RegUpd.sp_write]; exact k₃.sp.trans (k₂.sp.trans k₁.sp)
  · intro x hx
    have h1 := hx (A, 8 * (i + 1)) (by simp)
    have h2 := hx (B, 8 * (i + 1)) (by simp)
    dsimp only at h1 h2
    rw [OG x (by omega_using [h2]), OF x (by omega_using [h1])]
    refine O x fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> omega_using [h1, h2]

/-- The Montgomery factors of the two rows, for `m` in `x8`. -/
theorem abHead_ok {s : State} {base : Addr} {size : Nat} (hs : Wsp s base size) {A B : Nat}
    (h0 : s.gpr .x0 = off base A) (h21 : s.gpr .x21 = off base B) (hA : A + 16 ≤ size) (hB : B + 16 ≤ size) :
    WP isa (.block abHead) s fun t =>
      (t.gpr .x24).toNat = ((s.gpr .x4).toNat * (word s.mem base (A + 8)).toNat +
        (s.gpr .x5).toNat * (word s.mem base (B + 8)).toNat) % 2 ^ 64 * (s.gpr .x8).toNat % 2 ^ 64 ∧
      (t.gpr .x25).toNat = ((s.gpr .x6).toNat * (word s.mem base (A + 8)).toNat +
        (s.gpr .x7).toNat * (word s.mem base (B + 8)).toNat) % 2 ^ 64 * (s.gpr .x8).toNat % 2 ^ 64 ∧
      t.gpr .x15 = 0 ∧ t.gpr .x23 = 0 ∧ Keeps [.x2, .x3, .x24, .x25, .x15, .x23] s t := by
  rw [abHead, WP.block_append_iff]
  refine WP.mono (updLoad_ok hs h0 h21 hA hB) fun s₁ ⟨lx, ly, k₁⟩ => ?_
  rw [← lx, ← ly, ← k₁.gpr .x4 (by decide), ← k₁.gpr .x5 (by decide), ← k₁.gpr .x6 (by decide), ← k₁.gpr .x7 (by decide),
    ← k₁.gpr .x8 (by decide)]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
    reduceCtorEq, ↓reduceIte, Option.some.injEq, exists_eq_left', show 16 * 0 < Size.x.bits from by decide]
  refine ⟨?_, ?_, by decide, by decide, ⟨fun r hr => ?_, k₁.mem, k₁.rd, k₁.wr, k₁.sp⟩⟩
  · simp only [BitVec.toNat_mul, BitVec.toNat_add, Size.bits, Nat.mod_mul_mod, Nat.add_mod_mod, Nat.mod_add_mod]
  · simp only [BitVec.toNat_mul, BitVec.toNat_add, Size.bits, Nat.mod_mul_mod, Nat.add_mod_mod, Nat.mod_add_mod]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr, ↓reduceIte]
    exact k₁.gpr r (by simp [hr])

/-- A row's two top words. -/
theorem abTop_ok {s : State} {base : Addr} {size : Nat} (hs : Wsp s base size) {w w' c h d : Reg}
    (hw' : RowReg w') (hc : RowReg c) (hh : RowReg h) (hd : RowReg d) {p : Nat}
    (hp : s.gpr d = off base p) (hp' : p + 16 ≤ size) :
    WP isa (.block (abTop w w' c h d)) s fun t => ∃ (T : Nat) (e e' : BitVec 64), T < 2 ^ 64 ∧
      (T : Int) % 2 ^ 64 = ((s.gpr w).toInt * (s.gpr .x2).toNat + (s.gpr w').toInt * (s.gpr .x3).toNat + (s.gpr c).toInt) % 2 ^ 64 ∧
      e.toNat + 2 ^ 64 * e'.toNat = (T + 2 ^ 64 * (if 2 ^ 63 ≤ T then 2 ^ 64 - 1 else 0) + (s.gpr h).toNat) % 2 ^ 128 ∧
      t.mem = (s.mem.writeW (off base p) e).writeW (off base (p + 8)) e' ∧ KeepRegs [.x8, .x16] s t := by
  simp only [RowReg, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw' hc hh hd
  rw [show abTop w w' c h d = [.mul .x .x8 w .x2, .madd .x .x8 w' .x3 .x8, .add .x .x8 .x8 c, .asr .x .x16 .x8 63,
    .adds .x .x8 .x8 h, .csinc .x .x16 .x16 .x16 .lo] ++ ([.str .x .x8 d 0] ++ [.str .x .x16 d 8]) from rfl,
    WP.block_append_iff]
  refine WP.mono (Q := fun t : State => ∃ T : BitVec 64, T = s.gpr c + (s.gpr w * s.gpr .x2 + s.gpr w' * s.gpr .x3) ∧
      (t.gpr .x8).toNat + 2 ^ 64 * (t.gpr .x16).toNat =
        (T.toNat + 2 ^ 64 * (if 2 ^ 63 ≤ T.toNat then 2 ^ 64 - 1 else 0) + (s.gpr h).toNat) % 2 ^ 128 ∧
      Keeps [.x8, .x16] s t) ?_ fun s₁ ⟨T, eT, e₁, k₁⟩ => ?_
  · apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
      RegUpd.gpr_addWithCarry, RegUpd.c_addWithCarry, CondCode.holds, reduceCtorEq, ↓reduceIte,
      Option.some.injEq, exists_eq_left', hw', hc, hh, show 63 < Size.x.bits from by decide]
    refine ⟨_, rfl, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
    · have eT : s.gpr w * s.gpr .x2 + s.gpr w' * s.gpr .x3 + s.gpr c =
        s.gpr c + (s.gpr w * s.gpr .x2 + s.gpr w' * s.gpr .x3) := BitVec.add_comm _ _
      simp only [eT]
      generalize s.gpr c + (s.gpr w * s.gpr .x2 + s.gpr w' * s.gpr .x3) = T
      have := T.isLt; have := (s.gpr h).isLt
      have a := (asr63 T).1
      rw [sgnW] at a
      have one : BitVec.toNat (1 : BitVec 64) = 1 := rfl
      have key : ∀ q : BitVec 64, (q + 1).toNat = (q.toNat + 1) % 2 ^ 64 := fun q => by rw [BitVec.toNat_add, one]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.toNat, Bool.cond_false, Nat.add_zero, BitVec.toNat_add,
        BitVec.toNat_ofNat, Nat.mod_mod, Nat.zero_mod]
      dsimp only [Size.bits]
      generalize T.sshiftRight 63 = q at *
      split <;> (try simp only [key]) <;> split at a <;> rename_i h1 h2 <;> simp only [h2, ↓reduceIte] <;> omega_arith
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_write, RegUpd.gpr_addWithCarry, hr, ↓reduceIte]
  rw [WP.block_append_iff]
  have h₁ := hs.congr k₁.wr
  have hd₁ : s₁.gpr d = off base p := by rw [k₁.gpr _ (by simp [hd])]; exact hp
  refine WP.mono (stAt_ok (t := .x8) h₁ hd₁ (o := 0) (by decide) (by omega_using [hp'])) fun s₂ e₂ => ?_
  refine WP.mono (stAt_ok (s := s₂) (t := .x16) (h₁.congr (by rw [e₂])) (r := d) (p := p) (o := 8) (by rw [e₂]; exact hd₁) (by decide)
    (by omega_using [hp'])) fun t et => ?_
  refine ⟨T.toNat, s₁.gpr .x8, s₁.gpr .x16, BitVec.isLt _, ?_, e₁, by rw [et, e₂, k₁.mem, Nat.add_zero],
    ((Keeps.regs k₁).trans (KeepRegs.of_st e₂)).trans (KeepRegs.of_st et)⟩
  have hi : ∀ v : BitVec 64, ∃ z : Int, v.toInt = v.toNat + 2 ^ 64 * z := fun v => by
    rw [BitVec.toInt_eq_toNat_cond]; split
    · exact ⟨0, by omega_arith⟩
    · exact ⟨-1, by omega_arith⟩
  obtain ⟨z1, i1⟩ := hi (s.gpr w); obtain ⟨z2, i2⟩ := hi (s.gpr w'); obtain ⟨z3, i3⟩ := hi (s.gpr c)
  rw [eT, i1, i2, i3]
  simp only [BitVec.toNat_add, BitVec.toNat_mul]
  push_cast
  rw [show ((s.gpr w).toNat + 18446744073709551616 * z1) * ((s.gpr .x2).toNat : Int) +
      ((s.gpr w').toNat + 18446744073709551616 * z2) * (s.gpr .x3).toNat + ((s.gpr c).toNat + 18446744073709551616 * z3) =
    (s.gpr c).toNat + ((s.gpr w).toNat * (s.gpr .x2).toNat + (s.gpr w').toNat * (s.gpr .x3).toNat) +
      18446744073709551616 * (z1 * (s.gpr .x2).toNat + z2 * (s.gpr .x3).toNat + z3) by ring, Int.add_mul_emod_self_left]
  simp only [Int.emod_emod_of_dvd _ (dvd_refl _), Int.add_emod_emod, Int.emod_add_emod]

/-- A row of `abFn`: the words from the second are the combination's reduction. -/
theorem ab_arith {u v c a b : Int} {n X Y W S K p m T h x y V F : Nat} (v1 : RowVal u v n X Y c W)
    (o1 : S + 2 ^ (64 * n) * h = W + K * p) (hS : S < 2 ^ (64 * n)) (hT : T < 2 ^ 64)
    (eT : (T : Int) % 2 ^ 64 = (u * x + v * y + c) % 2 ^ 64)
    (hF : F = (T + 2 ^ 64 * (if 2 ^ 63 ≤ T then 2 ^ 64 - 1 else 0) + h) % 2 ^ 128)
    (hV : V = (S + 2 ^ (64 * n) * F) / 2 ^ 64) (hp : 0 < p) (hpA : p < 2 ^ (64 * n)) (hm : (p * m + 1) % 2 ^ 64 = 0)
    (ha : ((X + 2 ^ (64 * n) * x : Nat) : Int) % ((2 ^ (64 * (n + 1)) : Nat) : Int) = a % ((2 ^ (64 * (n + 1)) : Nat) : Int))
    (hb : ((Y + 2 ^ (64 * n) * y : Nat) : Int) % ((2 ^ (64 * (n + 1)) : Nat) : Int) = b % ((2 ^ (64 * (n + 1)) : Nat) : Int))
    (ht : |u * a + v * b| ≤ 2 ^ 63 * p)
    (hK : K = ((u * a + v * b) % 2 ^ 64).toNat * m % 2 ^ 64) :
    (V : Int) % ((2 ^ (64 * (n + 1)) : Nat) : Int) = Divstep.mredRaw p m (u * a + v * b) % ((2 ^ (64 * (n + 1)) : Nat) : Int) := by
  obtain ⟨hW, eW⟩ := v1
  have hA : 0 < 2 ^ (64 * n) := Nat.two_pow_pos _
  have hQ : 2 ^ (64 * (n + 1)) = 2 ^ (64 * n) * 2 ^ 64 := by rw [pow64_succ, Nat.mul_comm]
  obtain ⟨z, hz⟩ : ∃ z : Int, (T : Int) = u * x + v * y + c + 2 ^ 64 * z := by
    obtain ⟨z, hz⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eT)
    exact ⟨z, by linear_combination hz⟩
  have hWt : ((W + 2 ^ (64 * n) * T : Nat) : Int) % ((2 ^ (64 * n) * 2 ^ 64 : Nat) : Int) =
      (u * a + v * b) % ((2 ^ (64 * n) * 2 ^ 64 : Nat) : Int) := by
    rw [← hQ, ← Divstep.cong_comb ha hb, hQ]
    rw [show ((W + 2 ^ (64 * n) * T : Nat) : Int) = u * ((X + 2 ^ (64 * n) * x : Nat) : Int) + v * ((Y + 2 ^ (64 * n) * y : Nat) : Int) +
      ((2 ^ (64 * n) * 2 ^ 64 : Nat) : Int) * z by push_cast; rw [hz]; linear_combination eW, Int.add_mul_emod_self_left]
  have hlt : W + 2 ^ (64 * n) * T < 2 ^ (64 * n) * 2 ^ 64 := by
    calc W + 2 ^ (64 * n) * T < 2 ^ (64 * n) + 2 ^ (64 * n) * T := Nat.add_lt_add_right hW _
      _ = 2 ^ (64 * n) * (T + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hT
  rw [hQ]
  refine Divstep.mredRaw_nat (A := 2 ^ (64 * n)) (B := 2 ^ 64) (H := 2 ^ 63) (W := W + 2 ^ (64 * n) * T) (k := K)
    (E := S + 2 ^ (64 * n) * F) rfl rfl hA hp hpA hm ht hlt hWt ?_ ?_ hV
  · have h := congrArg (· % (2 : Int) ^ 64) hWt
    have hd : (2 : Int) ^ 64 ∣ ((2 ^ (64 * n) * 2 ^ 64 : Nat) : Int) := ⟨2 ^ (64 * n), by push_cast; ring⟩
    simp only [Int.emod_emod_of_dvd _ hd] at h
    have h' : (((W + 2 ^ (64 * n) * T) % 2 ^ 64 : Nat) : Int) = (u * a + v * b) % 2 ^ 64 := by rw [← h]; push_cast; rfl
    rw [hK, ← h', Int.toNat_natCast]
  · have hc : (2 ^ (64 * n) * 2 ^ 63 ≤ W + 2 ^ (64 * n) * T) ↔ 2 ^ 63 ≤ T := by
      constructor
      · intro h
        by_contra hlt
        have h1 := Nat.mul_le_mul_left (2 ^ (64 * n)) (show T + 1 ≤ 2 ^ 63 by omega_using [hlt])
        rw [Nat.mul_add] at h1
        omega_using [h, h1, hW]
      · intro h; exact Nat.le_add_left_of_le (Nat.mul_le_mul_left _ h)
    simp only [hc]
    generalize (if 2 ^ 63 ≤ T then 2 ^ 64 - 1 else 0) = g at *
    rw [hF, show 2 ^ (64 * n) * 2 ^ 64 * 2 ^ 64 = 2 ^ (64 * n) * 2 ^ 128 by ring,
      show W + 2 ^ (64 * n) * T + 2 ^ (64 * n) * 2 ^ 64 * g + K * p = S + 2 ^ (64 * n) * (T + 2 ^ 64 * g + h) by
        rw [show W + 2 ^ (64 * n) * T + 2 ^ (64 * n) * 2 ^ 64 * g + K * p =
          W + K * p + (2 ^ (64 * n) * T + 2 ^ (64 * n) * 2 ^ 64 * g) by ring, ← o1]; ring,
      Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hS, Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt hS, Nat.zero_add]

/-- The low word of a combination, from its operands' low words. -/
theorem low_comb {w w' x y : BitVec 64} {Q : Int} (hQ : (2 : Int) ^ 64 ∣ Q) {X Y a b : Int}
    (hx : X % 2 ^ 64 = x.toNat) (hy : Y % 2 ^ 64 = y.toNat) (ha : X % Q = a % Q) (hb : Y % Q = b % Q) :
    ((w.toInt * a + w'.toInt * b) % 2 ^ 64).toNat = (w.toNat * x.toNat + w'.toNat * y.toNat) % 2 ^ 64 := by
  have ea : a % 2 ^ 64 = x.toNat := by rw [← hx, ← Int.emod_emod_of_dvd _ hQ, ← ha, Int.emod_emod_of_dvd _ hQ]
  have eb : b % 2 ^ 64 = y.toNat := by rw [← hy, ← Int.emod_emod_of_dvd _ hQ, ← hb, Int.emod_emod_of_dvd _ hQ]
  have hi : ∀ v : BitVec 64, v.toInt % 2 ^ 64 = (v.toNat : Int) := fun v => by
    have := v.isLt
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega_arith
  have : (w.toInt * a + w'.toInt * b) % 2 ^ 64 = (((w.toNat * x.toNat + w'.toNat * y.toNat) % 2 ^ 64 : Nat) : Int) := by
    rw [Int.add_emod, Int.mul_emod, Int.mul_emod w'.toInt, hi, hi, ea, eb]
    push_cast
    simp only [Int.add_emod_emod, Int.emod_add_emod]
  rw [this, Int.toNat_natCast]

/-- `a`, `b` updated in place. -/
theorem abFn_ok {s : State} {base : Addr} {size A B o n : Nat} (hs : Wsp s base size)
    (hA : A + 8 * (n + 2) ≤ size) (hB : B + 8 * (n + 2) ≤ size) (hAB : A + 8 * (n + 2) ≤ B) (ho : o + 8 * n ≤ size)
    (hoA : o + 8 * n ≤ A ∨ A + 8 * (n + 2) ≤ o) (hoB : o + 8 * n ≤ B ∨ B + 8 * (n + 2) ≤ o)
    (hn1 : 1 ≤ n) (hn' : n < 2 ^ 16)
    (h0 : s.gpr .x0 = off base A) (h21 : s.gpr .x21 = off base B) (h1 : s.gpr .x1 = off base o)
    (h22 : s.gpr .x22 = BitVec.ofNat 64 n)
    {u v q r a b : Int} (h4 : (s.gpr .x4).toInt = u) (h5 : (s.gpr .x5).toInt = v)
    (h6 : (s.gpr .x6).toInt = q) (h7 : (s.gpr .x7).toInt = r) (huv : |u| + |v| ≤ 2 ^ 59) (hqr : |q| + |r| ≤ 2 ^ 59)
    (ha : (wordsVal s.mem base (A + 8) (n + 1) : Int) % ((2 ^ (64 * (n + 1)) : Nat) : Int) =
      a % ((2 ^ (64 * (n + 1)) : Nat) : Int))
    (hb : (wordsVal s.mem base (B + 8) (n + 1) : Int) % ((2 ^ (64 * (n + 1)) : Nat) : Int) =
      b % ((2 ^ (64 * (n + 1)) : Nat) : Int))
    {p : Nat} (hp : wordsVal s.mem base o n = p) (hm : (p * (s.gpr .x8).toNat + 1) % 2 ^ 64 = 0)
    (ht : |u * a + v * b| ≤ 2 ^ 63 * p) (ht' : |q * a + r * b| ≤ 2 ^ 63 * p) :
    WP isa abFn s fun t =>
      (wordsVal t.mem base (A + 8) (n + 1) : Int) % ((2 ^ (64 * (n + 1)) : Nat) : Int) =
        Divstep.mredRaw p (s.gpr .x8).toNat (u * a + v * b) % ((2 ^ (64 * (n + 1)) : Nat) : Int) ∧
      (wordsVal t.mem base (B + 8) (n + 1) : Int) % ((2 ^ (64 * (n + 1)) : Nat) : Int) =
        Divstep.mredRaw p (s.gpr .x8).toNat (q * a + r * b) % ((2 ^ (64 * (n + 1)) : Nat) : Int) ∧
      t.gpr .x0 = off base (A + 8 * n) ∧
      KeepRegs (.x0 :: .x1 :: updRegs) s t ∧ Unch base [(A, 8 * (n + 2)), (B, 8 * (n + 2))] s.mem t.mem := by
  have hn := hs.nowrap
  subst h4 h5 h6 h7
  have hdvd : (2 : Int) ^ 64 ∣ ((2 ^ (64 * (n + 1)) : Nat) : Int) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_dvd_pow 2 (by omega_using [])
  have low : ∀ d, (wordsVal s.mem base d (n + 1) : Int) % 2 ^ 64 = (word s.mem base d).toNat := fun d =>
    (low_word s.mem base d (n + 1) (by omega_using [])).symm ▸ Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (by exact_mod_cast (word s.mem base d).isLt)
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (updHead_ok s huv hqr) fun s₁ ⟨r1, r2, z1, z2, k₁⟩ => ?_
  refine WP.mono (abHead_ok (A := A) (B := B) (hs.congr k₁.wr) (by rw [k₁.gpr _ (by decide)]; exact h0) (by rw [k₁.gpr _ (by decide)]; exact h21)
    (by omega_using [hA]) (by omega_using [hB])) fun s₂ ⟨e24, e25, z3, z4, k₂⟩ => WP.seq ?_
  rw [k₁.mem, k₁.gpr .x4 (by decide), k₁.gpr .x5 (by decide), k₁.gpr .x8 (by decide),
    ← low_comb hdvd (low _) (low _) ha hb] at e24
  rw [k₁.mem, k₁.gpr .x6 (by decide), k₁.gpr .x7 (by decide), k₁.gpr .x8 (by decide),
    ← low_comb hdvd (low _) (low _) ha hb] at e25
  have k : Keeps [.x9, .x10, .x11, .x12, .x13, .x14, .x2, .x3, .x24, .x25, .x15, .x23] s s₂ :=
    (k₁.mono (by decide)).trans (k₂.mono (by decide))
  refine countLoopR_ok (n := n) (by omega_using [hn'])
    (Inv := fun j t => AbInv base A B o n (s₂.gpr .x24) (s₂.gpr .x25) s j t)
    (fun j t h1 h2 I => WP.mono (abStep_ok hs hA hB hAB ho hoA hoB h1 h2 I) fun u I => ⟨I, I.cnt⟩) (fun t I => ?_) hn1 ?_
  swap
  · refine ⟨?_, ?_, ?_, ?_, rfl, rfl, r1.congr (fun r hr => k₂.gpr r (by revert r; decide)) (by rw [k₂.gpr _ (by decide)]; exact r1.c),
      r2.congr (fun r hr => k₂.gpr r (by revert r; decide)) (by rw [k₂.gpr _ (by decide)]; exact r2.c),
      ⟨0, ?_, ?_⟩, ⟨0, ?_, ?_⟩, (Keeps.regs k).mono (by decide), ?_⟩
    · rw [Nat.sub_self, k.gpr _ (by decide)]; exact h0
    · rw [Nat.sub_self, k.gpr _ (by decide)]; exact h21
    · rw [Nat.sub_self, k.gpr _ (by decide)]; exact h1
    · rw [k.gpr _ (by decide)]; exact h22
    · rw [Nat.sub_self, k₂.gpr _ (by decide), z1]; simp [RowVal, wordsVal]
    · rw [Nat.sub_self, z3]; simp [wordsVal]
    · rw [Nat.sub_self, k₂.gpr _ (by decide), z2]; simp [RowVal, wordsVal]
    · rw [Nat.sub_self, z4]; simp [wordsVal]
    · rw [k.mem]; exact Unch.refl _ _ _
  obtain ⟨pa, pb, -, -, -, -, -, -, ⟨W1, v1, o1⟩, ⟨W2, v2, o2⟩, K, O⟩ := I
  rw [Nat.sub_zero] at pa pb v1 o1 v2 o2 O
  rw [hp] at o1 o2
  have ht₀ := hs.congr K.wr
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (updLoad_ok ht₀ pa pb (by omega_using [hA]) (by omega_using [hB])) fun s₃ ⟨lx, ly, k₃⟩ => ?_
  have h₃ := ht₀.congr k₃.wr
  rw [WP.block_append_iff]
  refine WP.mono (abTop_ok h₃ (by decide) (by decide) (by decide) (by decide) (p := A + 8 * n)
    (by rw [k₃.gpr _ (by decide)]; exact pa) (by omega_using [hA])) fun s₄ ⟨T, e, f, hT, eT, eF, m₄, k₄⟩ => ?_
  refine WP.mono (abTop_ok (h₃.congr k₄.wr) (by decide) (by decide) (by decide) (by decide) (p := B + 8 * n)
    (by rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide)]; exact pb) (by omega_using [hB])) fun s₅ ⟨T', e', f', hT', eT', eF', m₅, k₅⟩ => ?_
  have rd : ∀ d, d = A ∨ d = B → word t.mem base (d + 8 * n + 8) = word s.mem base (d + 8 + 8 * n) := fun d hd => by
    rw [show d + 8 * n + 8 = d + 8 + 8 * n by omega_using []]
    refine O.word (fun w hw => ?_) (by rcases hd with rfl | rfl <;> omega_using [hA, hB, hn])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> rcases hd with rfl | rfl <;> omega_using [hAB]
  rw [k₃.gpr .x4 (by decide), k₃.gpr .x5 (by decide), k₃.gpr .x13 (by decide), lx, ly, rd A (.inl rfl), rd B (.inr rfl),
    K.gpr .x4 (by decide), K.gpr .x5 (by decide)] at eT
  rw [k₃.gpr .x15 (by decide)] at eF
  rw [k₄.gpr .x6 (by decide), k₄.gpr .x7 (by decide), k₄.gpr .x14 (by decide), k₄.gpr .x2 (by decide), k₄.gpr .x3 (by decide),
    k₃.gpr .x6 (by decide), k₃.gpr .x7 (by decide), k₃.gpr .x14 (by decide), lx, ly, rd A (.inl rfl), rd B (.inr rfl),
    K.gpr .x6 (by decide), K.gpr .x7 (by decide)] at eT'
  rw [k₄.gpr .x23 (by decide), k₃.gpr .x23 (by decide)] at eF'
  -- The memory.
  rw [k₃.mem] at m₄
  have O1 := writeW_outside t.mem base (d := A + 8 * n) e (by omega_using [hA, hn])
  have O2 := writeW_outside (t.mem.writeW (off base (A + 8 * n)) e) base (d := A + 8 * n + 8) f (by omega_using [hA, hn])
  have O3 := writeW_outside s₄.mem base (d := B + 8 * n) e' (by omega_using [hB, hn])
  have O4 := writeW_outside (s₄.mem.writeW (off base (B + 8 * n)) e') base (d := B + 8 * n + 8) f' (by omega_using [hB, hn])
  rw [← m₄] at O2
  rw [← m₅] at O4
  have top : ∀ (m : Mem) d, wordsVal m base (d + 8) (n + 1) =
      (wordsVal m base d n + 2 ^ (64 * n) * ((word m base (d + 8 * n)).toNat + 2 ^ 64 * (word m base (d + 8 * n + 8)).toNat)) / 2 ^ 64 :=
    fun m d => by
      have e1 : (word m base d).toNat + 2 ^ 64 * wordsVal m base (d + 8) (n + 1) =
        wordsVal m base d (n + 1) + 2 ^ (64 * (n + 1)) * (word m base (d + 8 * (n + 1))).toNat := wordsVal_succ_top m base d (n + 1)
      rw [wordsVal_succ_top m base d n, pow64_succ, show d + 8 * (n + 1) = d + 8 * n + 8 by omega_using []] at e1
      rw [show wordsVal m base d n + 2 ^ (64 * n) * ((word m base (d + 8 * n)).toNat + 2 ^ 64 * (word m base (d + 8 * n + 8)).toNat) =
        (word m base d).toNat + 2 ^ 64 * wordsVal m base (d + 8) (n + 1) by rw [e1]; ring, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (BitVec.isLt _), Nat.zero_add]
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [h, Nat.zero_mul] at hm; exact absurd hm (by decide)
    · exact h
  have hpA : p < 2 ^ (64 * n) := hp ▸ wordsVal_lt _ _ _ _
  refine ⟨?_, ?_, ?_, K.trans (((Keeps.regs k₃).mono (by decide)).trans ((k₄.trans k₅).mono (by decide))), fun x hx => ?_⟩
  · refine ab_arith v1 o1 (wordsVal_lt _ _ _ _) hT eT eF ?_ hp0 hpA hm (by rw [← wordsVal_succ_top]; exact ha)
      (by rw [← wordsVal_succ_top]; exact hb) ht e24
    rw [top, O4.wordsVal (by omega_using [hAB]) (by omega_using [hA, hn]), O3.wordsVal (by omega_using [hAB]) (by omega_using [hA, hn]),
      O2.wordsVal (by omega_using []) (by omega_using [hA, hn]), O1.wordsVal (by omega_using []) (by omega_using [hA, hn]),
      O4.word (by omega_using [hAB]) (by omega_using [hA, hn]), O3.word (by omega_using [hAB]) (by omega_using [hA, hn]),
      O2.word (by omega_using []) (by omega_using [hA, hn]), word_writeW_self,
      O4.word (by omega_using [hAB]) (by omega_using [hA, hn]), O3.word (by omega_using [hAB]) (by omega_using [hA, hn]), m₄, word_writeW_self]
  · refine ab_arith v2 o2 (wordsVal_lt _ _ _ _) hT' eT' eF' ?_ hp0 hpA hm (by rw [← wordsVal_succ_top]; exact ha)
      (by rw [← wordsVal_succ_top]; exact hb) ht' e25
    rw [top, O4.wordsVal (by omega_using []) (by omega_using [hB, hn]), O3.wordsVal (by omega_using []) (by omega_using [hB, hn]),
      O2.wordsVal (by omega_using [hAB]) (by omega_using [hB, hn]), O1.wordsVal (by omega_using [hAB]) (by omega_using [hB, hn]),
      O4.word (by omega_using []) (by omega_using [hB, hn]), word_writeW_self, m₅, word_writeW_self]
  · rw [k₅.gpr _ (by decide), k₄.gpr _ (by decide), k₃.gpr _ (by decide)]; exact pa
  · have h1 := hx (A, 8 * (n + 2)) (by simp)
    have h2 := hx (B, 8 * (n + 2)) (by simp)
    dsimp only at h1 h2
    rw [O4 x (by omega_using [h2]), O3 x (by omega_using [h2]), O2 x (by omega_using [h1]), O1 x (by omega_using [h1])]
    refine O x fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> omega_using [h1, h2]

/-! ## A batch with signed coefficients -/

/-- `r = x0 + o`. -/
theorem ptrTo_ok (s : State) (r : Reg) {base : Addr} (h0 : s.gpr .x0 = base) (hr : r ≠ .x0) {o : Nat} (ho : o < 2 ^ 16) :
    WP isa (.block (ptrTo r o)) s fun t => t.gpr r = off base o ∧ Keeps [r] s t := by
  unfold ptrTo
  split
  · rename_i h
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write_self, BitVec.setWidth_eq, h,
      ↓reduceIte, Option.some.injEq, exists_eq_left', h0]
    refine ⟨trivial, ⟨fun r' hr' => ?_, rfl, rfl, rfl, rfl⟩⟩
    simp only [List.mem_singleton] at hr'
    exact RegUpd.gpr_write_of_ne _ _ _ hr'
  · rw [← List.singleton_append, WP.block_append_iff]
    refine WP.mono (movzI_ok s r (BitVec.ofNat 16 o)) fun s₁ ⟨c, k⟩ => ?_
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write_self, BitVec.setWidth_eq,
      Option.some.injEq, exists_eq_left']
    refine ⟨?_, ⟨fun r' hr' => ?_, k.mem, k.rd, k.wr, k.sp⟩⟩
    · rw [c, k.gpr _ (by simpa using hr.symm), h0, BitVec.add_comm]
      refine congrArg (base + ·) (BitVec.eq_of_toNat_eq ?_)
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega_using [ho]
    · simp only [List.mem_singleton] at hr'
      exact (RegUpd.gpr_write_of_ne _ _ _ hr').trans (k.gpr _ (by simpa using hr'))

/-- `r = i`. -/
theorem movzN_ok (s : State) (r : Reg) {i : Nat} (hi : i < 2 ^ 16) :
    WP isa (.block [.movz .x r (BitVec.ofNat 16 i) 0]) s fun t => t.gpr r = BitVec.ofNat 64 i ∧ Keeps [r] s t :=
  WP.mono (movzI_ok s r _) fun t ⟨c, k⟩ => ⟨by
    rw [c]; refine BitVec.eq_of_toNat_eq ?_
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega_using [hi], k⟩

/-- The signed batches' slots, from the table area. -/
theorem slotsS (P : InvCfg) :
    P.L = P.M.n + 1 ∧ P.sFS = P.tbl + 8 ∧ P.sGS = P.tbl + 8 * (P.M.n + 3) ∧ P.sAS = P.tbl + 8 * (2 * P.M.n + 5) ∧
      P.sBS = P.tbl + 8 * (3 * P.M.n + 7) ∧ P.sD = P.tbl + 8 * (4 * P.M.n + 8) ∧ P.sR = P.tbl + 8 * (4 * P.M.n + 9) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [InvCfg.sR, InvCfg.sD, InvCfg.sBS, InvCfg.sAS, InvCfg.sGS, InvCfg.sFS, InvCfg.L] <;> omega_using []

/-- What a signed batch writes: the slots but the saved registers', `4 n + 9` words. -/
def batchWS (P : InvCfg) : List (Nat × Nat) := [(P.tbl, 8 * (4 * P.M.n + 9))]

/-- The signed batch state in memory: `d` in `x1`, `f`, `g`, `a`, `b` (two's
complement, `n + 1` words). -/
structure IInvS (P : InvCfg) (base : Addr) (I : Divstep.IState) (s : State) : Prop where
  d : s.gpr .x1 = BitVec.ofInt 64 I.d
  f : (wordsVal s.mem base P.sFS P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = I.f % ((2 ^ (64 * P.L) : Nat) : Int)
  g : (wordsVal s.mem base P.sGS P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = I.g % ((2 ^ (64 * P.L) : Nat) : Int)
  a : (wordsVal s.mem base P.sAS P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = I.a % ((2 ^ (64 * P.L) : Nat) : Int)
  b : (wordsVal s.mem base P.sBS P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = I.b % ((2 ^ (64 * P.L) : Nat) : Int)

/-- A seeded inversion's word `-m⁻¹ mod 2^64` is apart from its working slots. -/
def MdApart (P : InvCfg) : Prop := ∀ d, P.md = some d → d + 8 ≤ P.tbl ∨ P.tbl + 9 * (8 * P.M.n) ≤ d

private theorem fgCall_inl : (linked .v31 (.call "vg_inv_fg" fgFn)).inl.nrm = (fgFn : Prog isa).nrm := by kernel_rfl
private theorem fgCall_dirty : Dirty.okK [(.v31, 0)] (linked .v31 (.call "vg_inv_fg" fgFn)) = true := by kernel_rfl
private theorem abCall_inl : (linked .v31 (.call "vg_inv_ab" abFn)).inl.nrm = (abFn : Prog isa).nrm := by kernel_rfl
private theorem abCall_dirty : Dirty.okK [(.v31, 0)] (linked .v31 (.call "vg_inv_ab" abFn)) = true := by kernel_rfl

/-- A call that keeps `x30` in `v31` keeps what its function does. -/
private theorem keep_end {rs : List Reg} {s t r : State} (h : KeepRegs rs s t) (he : Dirty.End [(.v31, 0)] r t)
    (h30 : r.gpr .x30 = s.gpr .x30) (h16 : .x16 ∈ rs) (h17 : .x17 ∈ rs) : KeepRegs rs s r :=
  ⟨fun q hq => by
    by_cases e : q = .x30
    · rw [e]; exact h30
    · rw [he.gpr q (fun e => hq (e ▸ h16)) (fun e => hq (e ▸ h17)) e]; exact h.gpr q hq,
    he.rd.trans h.rd, he.wr.trans h.wr, he.sp.trans h.sp⟩

/-- A signed batch's update of `f`, `g`, by the matrix in `x4`–`x7`. -/
theorem fgUpdS_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hp : p < 2 ^ (64 * P.M.n)) {u v q r f g : Int}
    (h4 : s.gpr .x4 = BitVec.ofInt 64 u) (h5 : s.gpr .x5 = BitVec.ofInt 64 v)
    (h6 : s.gpr .x6 = BitVec.ofInt 64 q) (h7 : s.gpr .x7 = BitVec.ofInt 64 r)
    (huv : |u| + |v| ≤ 2 ^ 59) (hqr : |q| + |r| ≤ 2 ^ 59)
    (hF : (wordsVal s.mem base P.sFS P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = f % ((2 ^ (64 * P.L) : Nat) : Int))
    (hG : (wordsVal s.mem base P.sGS P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = g % ((2 ^ (64 * P.L) : Nat) : Int))
    (hf : |f| ≤ p) (hg : |g| ≤ p) (hdf : 2 ^ 59 ∣ u * f + v * g) (hdg : 2 ^ 59 ∣ q * f + r * g) :
    WP isa (.block P.fgArgs) s fun s₁ => WP isa (linked .v31 (.call "vg_inv_fg" fgFn)) s₁ fun t =>
      (wordsVal t.mem base P.sFS P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        ((u * f + v * g) / 2 ^ 59) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      (wordsVal t.mem base P.sGS P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        ((q * f + r * g) / 2 ^ 59) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      KeepRegs updRegs s t ∧ Outside base P.tbl (8 * (2 * P.M.n + 4)) s.mem t.mem := by
  obtain ⟨eL, eF, eG, -, -, -, -⟩ := slotsS P
  have n4 := hL.n4; have n10 := hL.n10; have htbl := hL.tbl; have hen := hs.enc
  rw [InvCfg.fgArgs, List.append_assoc, WP.block_append_iff]
  refine WP.mono (ptrTo_ok s .x24 hs.x0 (by decide) (o := P.sFS - 8) (by omega_arith)) fun s₁ ⟨c₁, k₁⟩ => ?_
  have hs₁ := hs.of_keeps k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ptrTo_ok s₁ .x21 hs₁.x0 (by decide) (o := P.sGS - 8) (by omega_arith)) fun s₂ ⟨c₂, k₂⟩ => ?_
  have hs₂ := hs₁.of_keeps k₂ (by decide)
  refine WP.mono (movzN_ok s₂ .x22 (i := P.L) (by omega_arith)) fun s₃ ⟨c₃, k₃⟩ => ?_
  have hs₃ := hs₂.of_keeps k₃ (by decide)
  have k : Keeps [.x21, .x22, .x24] s s₃ := ((k₁.mono (by decide)).trans (k₂.mono (by decide))).trans (k₃.mono (by decide))
  have e8 : P.sFS - 8 + 8 = P.sFS := by omega_arith
  have e8' : P.sGS - 8 + 8 = P.sGS := by omega_arith
  have small : ∀ {x y : Int}, |x| + |y| ≤ 2 ^ 59 → (BitVec.ofInt 64 x).toInt = x ∧ (BitVec.ofInt 64 y).toInt = y := fun h =>
    ⟨Divstep.toInt_small (le_trans (le_add_of_nonneg_right (abs_nonneg _)) h),
      Divstep.toInt_small (le_trans (le_add_of_nonneg_left (abs_nonneg _)) h)⟩
  refine WP.mono (WP.of_inlK _ fgCall_inl fgCall_dirty (fgFn_ok (F := P.sFS - 8) (G := P.sGS - 8) (L := P.L) (.of_scr hs₃)
    (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
    (by rw [k₃.gpr _ (by decide), k₂.gpr _ (by decide)]; exact c₁) (by rw [k₃.gpr _ (by decide)]; exact c₂) c₃
    (by rw [k.gpr _ (by decide), h4]; exact (small huv).1) (by rw [k.gpr _ (by decide), h5]; exact (small huv).2)
    (by rw [k.gpr _ (by decide), h6]; exact (small hqr).1) (by rw [k.gpr _ (by decide), h7]; exact (small hqr).2) huv hqr
    (by rw [k.mem, e8]; exact hF) (by rw [k.mem, e8']; exact hG) hf hg (by rw [eL, Nat.add_sub_cancel]; exact hp) hdf hdg))
    fun t ⟨s', ⟨e₁, e₂, k', O'⟩, he, h30⟩ => ?_
  rw [e8, ← he.mem] at e₁
  rw [e8', ← he.mem] at e₂
  refine ⟨e₁, e₂, ((Keeps.regs k).mono (by decide)).trans (keep_end k' he h30 (by decide) (by decide)), ?_⟩
  rw [he.mem, ← k.mem]
  refine O'.outside fun w hw => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> dsimp only <;> omega_arith

/-- A signed batch's update of `a`, `b`, by the matrix in `x4`–`x7`, `x1` kept. -/
theorem abUpdS_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size p s.mem base) {u v q r a b : Int}
    (h4 : s.gpr .x4 = BitVec.ofInt 64 u) (h5 : s.gpr .x5 = BitVec.ofInt 64 v)
    (h6 : s.gpr .x6 = BitVec.ofInt 64 q) (h7 : s.gpr .x7 = BitVec.ofInt 64 r)
    (huv : |u| + |v| ≤ 2 ^ 59) (hqr : |q| + |r| ≤ 2 ^ 59)
    (hA : (wordsVal s.mem base P.sAS P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = a % ((2 ^ (64 * P.L) : Nat) : Int))
    (hB : (wordsVal s.mem base P.sBS P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = b % ((2 ^ (64 * P.L) : Nat) : Int))
    (ha : |a| ≤ 2 * p) (hb : |b| ≤ 2 * p) (hmd : MdOk P.M P.md size s.mem base) (hda : MdApart P) :
    WP isa (.block P.abArgs) s fun s₁ => WP isa (linked .v31 (.call "vg_inv_ab" abFn)) s₁ fun s₂ =>
      WP isa (.block P.abBack) s₂ fun t =>
        (wordsVal t.mem base P.sAS P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
          Divstep.mredRaw p P.M.minv.toNat (u * a + v * b) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
        (wordsVal t.mem base P.sBS P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
          Divstep.mredRaw p P.M.minv.toNat (q * a + r * b) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
        t.gpr .x1 = s.gpr .x1 ∧ KeepRegs (.x1 :: updRegs) s t ∧
        Outside base (P.sAS - 8) (8 * (2 * P.M.n + 5)) s.mem t.mem := by
  obtain ⟨eL, -, -, eA, eB, eD, -⟩ := slotsS P
  have n4 := hL.n4; have n10 := hL.n10; have htbl := hL.tbl; have htbl8 := hL.tbl8; have hen := hs.enc; have hn := hs.nowrap
  have hmt := hL.mo_tbl; have hmo := hM.mo
  simp only [InvCfg.abArgs, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (st_ok hs (d := P.sD) (by omega_arith) (by omega_arith) .x1) fun s₁ e₁ => ?_
  have k₁ : KeepRegs [] s s₁ := KeepRegs.of_st e₁
  have hs₁ := hs.of_keepRegs k₁ (by decide)
  have O₁ : Outside base P.sD 8 s.mem s₁.mem := by rw [e₁]; exact writeW_outside _ _ _ (by omega_arith)
  have wD : word s₁.mem base P.sD = s.gpr .x1 := by rw [e₁]; exact word_writeW_self _ _ _ _
  rw [WP.block_append_iff]
  refine WP.mono (ptrTo_ok s₁ .x21 hs₁.x0 (by decide) (o := P.sBS - 8) (by omega_arith)) fun s₂ ⟨c₂, k₂⟩ => ?_
  have hs₂ := hs₁.of_keeps k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ptrTo_ok s₂ .x1 hs₂.x0 (by decide) (o := P.M.mo) (by omega_arith)) fun s₃ ⟨c₃, k₃⟩ => ?_
  have hs₃ := hs₂.of_keeps k₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (movzN_ok s₃ .x22 (i := P.M.n) (by omega_arith)) fun s₄ ⟨c₄, k₄⟩ => ?_
  have hs₄ := hs₃.of_keeps k₄ (by decide)
  have m₄ : s₄.mem = s₁.mem := by rw [k₄.mem, k₃.mem, k₂.mem]
  rw [WP.block_append_iff]
  refine WP.mono (minvCode_ok .x8 hs₄ (hmd.congr fun d e => by
    have h1 := hda d e; have h2 := (hmd d e).1
    rw [m₄, O₁.word (by omega_arith) (by omega_arith)])) fun s₅ ⟨c₅, k₅⟩ => ?_
  have hs₅ := hs₄.of_keeps k₅ (by decide)
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (movzN_ok s₅ .x24 (i := P.sAS - 8) (by omega_arith)) fun s₆ ⟨c₆, k₆⟩ => ?_
  have hs₆ := hs₅.of_keeps k₆ (by decide)
  have k : Keeps [.x1, .x21, .x22, .x8, .x24] s₁ s₆ := ((((k₂.mono (by decide)).trans (k₃.mono (by decide))).trans
    (k₄.mono (by decide))).trans (k₅.mono (by decide))).trans (k₆.mono (by decide))
  refine WP.mono (Q := fun t : State => t.gpr .x0 = off base (P.sAS - 8) ∧ Keeps [.x0] s₆ t) ?_ fun s₇ ⟨c₇, k₇⟩ => ?_
  · apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write_self, BitVec.setWidth_eq,
      Option.some.injEq, exists_eq_left', hs₆.x0, c₆]
    refine ⟨trivial, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
    simp only [List.mem_singleton] at hr
    exact RegUpd.gpr_write_of_ne _ _ _ hr
  have K : Keeps [.x0, .x1, .x21, .x22, .x8, .x24] s₁ s₇ := (k.mono (by decide)).trans (k₇.mono (by decide))
  have e8 : P.sAS - 8 + 8 = P.sAS := by omega_arith
  have e8' : P.sBS - 8 + 8 = P.sBS := by omega_arith
  have small : ∀ {x y : Int}, |x| + |y| ≤ 2 ^ 59 → (BitVec.ofInt 64 x).toInt = x ∧ (BitVec.ofInt 64 y).toInt = y := fun h =>
    ⟨Divstep.toInt_small (le_trans (le_add_of_nonneg_right (abs_nonneg _)) h),
      Divstep.toInt_small (le_trans (le_add_of_nonneg_left (abs_nonneg _)) h)⟩
  have hp0 : (0 : Int) < p := by
    have := hM.inv
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [h, Nat.zero_mul] at this; exact absurd this (by decide)
    · exact_mod_cast h
  have g7 : s₇.gpr .x8 = P.M.minv := by rw [k₇.gpr _ (by decide), k₆.gpr _ (by decide)]; exact c₅
  have hW : Wsp s₇ base size := (Wsp.of_scr hs₆).congr k₇.wr
  refine WP.mono (WP.of_inlK _ abCall_inl abCall_dirty (abFn_ok (A := P.sAS - 8) (B := P.sBS - 8) (o := P.M.mo) (n := P.M.n)
    (p := p) hW (by omega_arith) (by omega_arith) (by omega_arith) hmo (by omega_arith) (by omega_arith) (by omega_arith)
    (by omega_arith) c₇
    (by rw [k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (by decide), k₄.gpr _ (by decide), k₃.gpr _ (by decide)]; exact c₂)
    (by rw [k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (by decide), k₄.gpr _ (by decide)]; exact c₃)
    (by rw [k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (by decide)]; exact c₄)
    (by rw [K.gpr _ (by decide), k₁.gpr _ (by decide), h4]; exact (small huv).1)
    (by rw [K.gpr _ (by decide), k₁.gpr _ (by decide), h5]; exact (small huv).2)
    (by rw [K.gpr _ (by decide), k₁.gpr _ (by decide), h6]; exact (small hqr).1)
    (by rw [K.gpr _ (by decide), k₁.gpr _ (by decide), h7]; exact (small hqr).2) huv hqr
    (by rw [K.mem, e8, O₁.wordsVal (by omega_arith) (by omega_arith)]; exact hA)
    (by rw [K.mem, e8', O₁.wordsVal (by omega_arith) (by omega_arith)]; exact hB)
    (by rw [K.mem, O₁.wordsVal (by omega_arith) (by omega_arith)]; exact hM.val) (by rw [g7]; exact hM.inv)
    (Divstep.comb_le2 (N := 59) (by decide) hp0 huv ha hb) (Divstep.comb_le2 (N := 59) (by decide) hp0 hqr ha hb)))
    fun t ⟨s', ⟨e₁, e₂, x0, k', O'⟩, he, h30⟩ => ?_
  rw [e8, ← he.mem, g7] at e₁
  rw [e8', ← he.mem, g7] at e₂
  have Kt := keep_end k' he h30 (by decide) (by decide)
  have x0t : t.gpr .x0 = off base (P.sAS - 8 + 8 * P.M.n) := by
    rw [he.gpr _ (by decide) (by decide) (by decide)]; exact x0
  rw [← he.mem, K.mem] at O'
  -- `x0` and `x1` back.
  rw [show P.abBack = [.movz .x .x17 (BitVec.ofNat 16 (P.sAS - 8 + 8 * P.M.n)) 0] ++ ([.sub .x .x0 .x0 .x17] ++ [ld .x1 P.sD]) from rfl,
    WP.block_append_iff]
  refine WP.mono (movzN_ok t .x17 (i := P.sAS - 8 + 8 * P.M.n) (by omega_arith)) fun t₁ ⟨d₁, l₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun u : State => u.gpr .x0 = base ∧ Keeps [.x0] t₁ u) ?_ fun t₂ ⟨d₂, l₂⟩ => ?_
  · apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write_self, BitVec.setWidth_eq,
      Option.some.injEq, exists_eq_left', d₁, l₁.gpr .x0 (by decide), x0t]
    refine ⟨BitVec.add_sub_cancel _ _, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
    simp only [List.mem_singleton] at hr
    exact RegUpd.gpr_write_of_ne _ _ _ hr
  have ht₂ : Scr t₂ base size := ⟨d₂, by rw [l₂.wr, l₁.wr, Kt.wr]; exact hW.wr, hn, hen⟩
  have mt : t₂.mem = t.mem := by rw [l₂.mem, l₁.mem]
  have wt : word t₂.mem base P.sD = s.gpr .x1 := by
    rw [mt, O'.word (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega_arith) (by omega_arith), wD]
  refine WP.mono (ld_ok ht₂ (d := P.sD) (by omega_arith) (by omega_arith) .x1) fun z ⟨lz, kz, _⟩ => ?_
  refine ⟨by rw [kz.mem, mt]; exact e₁, by rw [kz.mem, mt]; exact e₂, lz.trans wt, ⟨fun r hr => ?_, ?_, ?_, ?_⟩, fun x hx => ?_⟩
  · by_cases h0 : r = .x0
    · rw [h0, kz.gpr _ (by decide), d₂, hs.x0]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [kz.gpr _ (by simp [hr]), l₂.gpr _ (by simp [h0]), l₁.gpr _ (by simp [hr]), Kt.gpr _ (by simp [hr, h0]),
        K.gpr _ (by simp [hr, h0]), k₁.gpr _ (by simp)]
  · rw [kz.rd, l₂.rd, l₁.rd, Kt.rd, K.rd, k₁.rd]
  · rw [kz.wr, l₂.wr, l₁.wr, Kt.wr, K.wr, k₁.wr]
  · rw [kz.sp, l₂.sp, l₁.sp, Kt.sp, K.sp, k₁.sp]
  · rw [kz.mem, mt, O' x fun w hw => ?_, O₁ x (by omega_arith)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> omega_arith

/-- A signed batch: `59` divsteps on the low words, then `f`, `g`, `a`, `b` by their matrix. -/
theorem batchS_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size p s.mem base) {I : Divstep.IState} (hI : IInvS P base I s)
    (hd : |I.d| ≤ 2 ^ 30) (hf1 : I.f % 2 = 1) (hf : |I.f| ≤ p) (hg : |I.g| ≤ p)
    (ha : |I.a| ≤ 2 * p) (hb : |I.b| ≤ 2 * p) {j : Nat} (hj : 1 ≤ j) (hj' : j < 2 ^ 64)
    (h19 : s.gpr .x19 = BitVec.ofNat 64 j) (hmd : MdOk P.M P.md size s.mem base) (hda : MdApart P) :
    WP isa P.batchS s fun t =>
      IInvS P base (Divstep.batchS 59 p P.M.minv.toNat I) t ∧ t.gpr .x19 = BitVec.ofNat 64 (j - 1) ∧
      KeepRegs [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19,
        .x21, .x22, .x23, .x24, .x25] s t ∧
      Unch base (batchWS P) s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eD, -⟩ := slotsS P
  have n4 := hL.n4; have htbl := hL.tbl; have htbl8 := hL.tbl8; have hmt := hL.mo_tbl; have hmo := hM.mo
  obtain ⟨buv, bqr⟩ := Divstep.msteps_bnd I.d I.f I.g 59
  obtain ⟨mf, mg⟩ := Divstep.msteps_mat (d := I.d) (g := I.g) hf1 59
  rw [InvCfg.batchS]
  refine WP.seq (WP.mono (wordsAt_ok divsteps_divOk hs (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
    (by omega_arith) hI.d hI.f hI.g hd hf1 hj hj' h19) fun s₁ h₁ => WP.seq (WP.mono h₁ fun s₂ h₂ => ?_))
  obtain ⟨hD, hU, hV, hQ, hR, c19, m₂, k₂⟩ := h₂
  have hs₂ := hs.of_keepRegs k₂ (by decide)
  refine WP.seq (WP.mono (fgUpdS_ok hL hs₂ (hM.val ▸ wordsVal_lt _ _ _ _ : p < 2 ^ (64 * P.M.n)) hU hV hQ hR buv bqr
    (by rw [m₂]; exact hI.f) (by rw [m₂]; exact hI.g) hf hg ⟨_, mf.symm⟩ ⟨_, mg.symm⟩)
    fun s₃ h₃ => WP.seq (WP.mono h₃ fun s₄ ⟨eF₄, eG₄, k₄, O₄⟩ => ?_))
  have hs₄ := hs₂.of_keepRegs k₄ (by decide)
  rw [m₂] at O₄
  have M₄ : ModOkA P.M size p s₄.mem base := ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep,
    by rw [O₄.wordsVal (by omega_arith) (by omega_arith)]; exact hM.val, hM.inv, hM.red, hM.call⟩
  refine WP.seq (WP.mono (abUpdS_ok hL hs₄ M₄ (by rw [k₄.gpr _ (by decide)]; exact hU) (by rw [k₄.gpr _ (by decide)]; exact hV)
    (by rw [k₄.gpr _ (by decide)]; exact hQ) (by rw [k₄.gpr _ (by decide)]; exact hR) buv bqr
    (by rw [O₄.wordsVal (by omega_arith) (by omega_arith)]; exact hI.a)
    (by rw [O₄.wordsVal (by omega_arith) (by omega_arith)]; exact hI.b) ha hb
    (hmd.congr fun d e => by
      have h1 := hda d e; have h2 := (hmd d e).1
      rw [O₄.word (by omega_arith) (by omega_arith)]) hda)
    fun s₅ h₅ => WP.seq (WP.mono h₅ fun s₆ h₆ => WP.mono h₆ fun t ⟨eA₅, eB₅, x1, k₅, O₅⟩ => ?_))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [Divstep.batchS]
    rw [x1, k₄.gpr _ (by decide)]; exact hD
  · simp only [Divstep.batchS]
    rw [O₅.wordsVal (by omega_arith) (by omega_arith)]; exact eF₄
  · simp only [Divstep.batchS]
    rw [O₅.wordsVal (by omega_arith) (by omega_arith)]; exact eG₄
  · simp only [Divstep.batchS]; exact eA₅
  · simp only [Divstep.batchS]; exact eB₅
  · rw [k₅.gpr _ (by decide), k₄.gpr _ (by decide)]; exact c19
  · refine ((k₂.mono ?_).trans (k₄.mono ?_)).trans (k₅.mono ?_) <;> decide
  · refine Outside.unch (o := P.tbl) (m := s.mem) (m' := t.mem) fun x hx => ?_
    rw [O₅ x (by omega_arith), O₄ x (by omega_arith)]

end VG.Proof.Weierstrass.AArch64
