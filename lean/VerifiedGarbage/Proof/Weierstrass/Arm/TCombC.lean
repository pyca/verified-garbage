module

public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombHC
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombAI
public import VerifiedGarbage.Proof.Weierstrass.HambCheckS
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
# Hamburg's signed comb with the top combs undoubled, on 32-bit ARM

`combC` and `combCI` (`Impl/Weierstrass/Arm/TCombHC.lean`): `TCombA.lean`'s
`combB` and `TCombAI.lean`'s `combBI`, but the tops' accumulator `T` is never
doubled. Round `i`'s top entry, `2^i` times comb `J - 1`'s, is read from
row `J - 1 + i` of the table `tbl ++ S`, whose rows past the combs' are the
scaled rows `S` (`HambS`), through the row in `r6` (`hentryR_ok`,
`hentryFR_ok`); `T` holds `[2^i (2 hAccT (i + 1))]P` before round `i`'s top
comb, which the doublings of `combB` make `[2 hAccT (i + 1)]P`, and both end
with `[hAccT 0]P`. The incomplete additions into `T` are exact as `combB`'s
are, scaled by `2^i` (`hamb_topC_ne`).
-/

-- separate module: the comb with the top combs undoubled, which only the signatures' generators
-- (`Proof/Ecdsa/Arm/HCombC.lean`) use.

@[expose] public section

namespace VG.Proof.Weierstrass.Arm.TCombC

open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.Weierstrass.Arm.Point VG.Impl.Mont.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.X25519.Arm
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Impl.Weierstrass.Arm.Mont (own)
open VG.Proof.Weierstrass.Arm.Point VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH
open VG.Proof.Weierstrass.Arm.TCombHI VG.Proof.Weierstrass.Arm.TCombA VG.Proof.Weierstrass.Arm.TCombAI
open Spec.Weierstrass

/-! ## The selection of the row in `r6` -/

private theorem val32_congr_at {m m' : Mem} {base base' : Addr} {d d' : Nat} :
    ∀ {k : Nat}, (∀ i < k, w32 m base (d + 4 * i) = w32 m' base' (d' + 4 * i)) →
      val32 m base d k = val32 m' base' d' k
  | 0, _ => rfl
  | k + 1, h => by
    rw [val32_succ, val32_succ, h k (Nat.lt_succ_self _),
      val32_congr_at fun i hi => h i (by omega_using [hi])]

theorem selectSetupR_ok (K : TCombCfg) {s : State} {base : Addr} {size j : Nat}
    (hs : Scr s base size) (ho : K.Q.x + 16 * K.L.M.n ≤ size)
    (gj : BitVec.ofNat 32 (16 * K.L.M.n * K.H) * s.gpr .r6 = BitVec.ofNat 32 (16 * K.L.M.n * K.H * j))
    (enc : encodable (BitVec.ofNat 32 (16 * K.L.M.n * K.H)) = true) :
    WP isa (.block K.selectSetupR) s fun t =>
      t.gpr .r8 = s.syms K.tsym + BitVec.ofNat 32 (16 * K.L.M.n * K.H * j) ∧
      t.gpr .r7 = 1 ∧ (∀ i < 4 * K.L.M.n, w32 t.mem base (K.Q.x + 4 * i) = 0) ∧
      Rest [.r4, .r7, .r8] s t ∧ Outside base K.Q.x (16 * K.L.M.n) s.mem t.mem := by
  have hy : K.Q.y = K.Q.x + 8 * K.L.M.n := rfl
  have hn := hs.nowrap
  unfold TCombCfg.selectSetupR
  simp only [List.cons_append]
  refine WP.cons (s' := s.setReg .r8 (s.syms K.tsym)) rfl ?_
  let s₁ := s.setReg .r8 (s.syms K.tsym)
  obtain u₁ : Upd s s₁ .r8 (s.syms K.tsym) := Upd.setReg _ _ _
  refine wp_mov (op2_imm enc) fun s₂ u₂ => wp_mul fun s₃ u₃ =>
    wp_dp (op2_reg _ _) fun s₄ u₄ => ?_
  obtain k₁₂ : Rest [.r4, .r8] s s₂ := (u₁.rest (by simp)).trans (u₂.rest (by simp))
  obtain k₃₄ : Rest [.r4, .r8] s₂ s₄ := (u₃.rest (by simp)).trans (u₄.rest (by simp))
  obtain k₄ := k₁₂.trans k₃₄
  obtain hs₄ := hs.of_rest k₄ (by decide)
  obtain mem₄ : s₄.mem = s.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  obtain g₈ : s₄.gpr .r8 = s.syms K.tsym + BitVec.ofNat 32 (16 * K.L.M.n * K.H * j) := by
    rw [u₄.gpr, dpVal, u₃.other .r8 (by decide), u₂.other .r8 (by decide), u₁.gpr,
      u₃.gpr, u₂.gpr, u₂.other .r6 (by decide), u₁.other .r6 (by decide), gj]
  rw [List.append_assoc, setConst_eq]
  refine VG.Proof.X25519.Arm.WP.append
    (constSteps_ok hs₄ (o := K.Q.x) (x := 0) (2 * K.L.M.n) (by omega_using [ho]))
    fun s₅ ⟨vx, k₅, Ox⟩ => ?_
  obtain hs₅ := hs₄.of_rest k₅ (by decide)
  rw [setConst_eq]
  refine VG.Proof.X25519.Arm.WP.append
    (constSteps_ok hs₅ (o := K.Q.y) (x := 0) (2 * K.L.M.n) (by rw [hy]; omega_using [ho]))
    fun s₆ ⟨vy, k₆, Oy⟩ => ?_
  refine wp_mov (op2_imm (by decide)) fun s₇ u₇ => WP.block_nil ?_
  have mem₇ : s₇.mem = s₆.mem := u₇.mem
  obtain k₄₇ : Rest [.r4, .r7] s₄ s₇ := (k₅.mono (by simp)).trans
    ((k₆.mono (by simp)).trans (u₇.rest (by simp)))
  refine ⟨?_, u₇.gpr, ?_, (k₄.mono (by simp)).trans (k₄₇.mono (by simp)), ?_⟩
  · rw [k₄₇.gpr .r8 (by decide), g₈]
  · intro i hi
    rw [mem₇]
    by_cases hx : i < 2 * K.L.M.n
    · rw [Oy.w32 (by rw [hy]; omega_using [hx]) (by omega_using [ho, hn, hi]), vx i hx]
      simp only [Nat.zero_shiftRight, Nat.zero_mod]
    · have hyi : i - 2 * K.L.M.n < 2 * K.L.M.n := by omega_using [hi]
      rw [show K.Q.x + 4 * i = K.Q.y + 4 * (i - 2 * K.L.M.n) by rw [hy]; omega_using [hx], vy _ hyi]
      simp only [Nat.zero_shiftRight, Nat.zero_mod]
  · rw [mem₇, ← mem₄]
    exact (Ox.mono (Nat.le_refl _) (by omega_using [])).trans
      (Oy.mono (by rw [hy]; omega_using []) (by rw [hy]; omega_using []))

theorem selectRowR_ok (K : TCombCfg) {s : State} {base X : Addr} {size a j : Nat}
    (hs : Scr s base size) (hq : K.Q.x + 24 * K.L.M.n ≤ size)
    (hzle : K.zero + 8 * K.L.M.n ≤ size)
    (hza : K.zero + 8 * K.L.M.n ≤ K.Q.x ∨ K.Q.x + 24 * K.L.M.n ≤ K.zero)
    (hone : K.one < 2 ^ (64 * K.L.M.n)) (hz : wordsVal s.mem base K.zero K.L.M.n = 0)
    (hn : 1 ≤ K.L.M.n) (hH : K.H + 1 < 2 ^ 31) (ha : a ≤ K.H)
    (ga : s.gpr .r9 = BitVec.ofNat 32 a)
    (gj : BitVec.ofNat 32 (16 * K.L.M.n * K.H) * s.gpr .r6 = BitVec.ofNat 32 (16 * K.L.M.n * K.H * j))
    (hX : State.addr (s.syms K.tsym + BitVec.ofNat 32 (16 * K.L.M.n * K.H * j)) = X)
    (fit : X.toNat + 16 * K.L.M.n * K.H ≤ 2 ^ 32)
    (hr : InRegions (s.rd ++ s.wr) X (16 * K.L.M.n * K.H))
    (hd : Region.Disjoint ⟨X, 16 * K.L.M.n * K.H⟩ ⟨base, size⟩)
    (er : encodable (BitVec.ofNat 32 (16 * K.L.M.n * K.H)) = true)
    (es : encodable (BitVec.ofNat 32 (16 * K.L.M.n)) = true)
    (eh : encodable (BitVec.ofNat 32 (K.H + 1)) = true) :
    WP isa K.selectR s fun t =>
      wordsVal t.mem base K.Q.x K.L.M.n =
        (if a = 0 then 0 else wordsVal s.mem X (16 * K.L.M.n * (a - 1)) K.L.M.n) ∧
      wordsVal t.mem base K.Q.y K.L.M.n =
        (if a = 0 then K.one else wordsVal s.mem X (16 * K.L.M.n * (a - 1) + 8 * K.L.M.n) K.L.M.n) ∧
      wordsVal t.mem base K.Q.z K.L.M.n = (if a = 0 then 0 else K.one) ∧
      Rest [.r4, .r5, .r7, .r8, .r10] s t ∧ Outside base K.Q.x (24 * K.L.M.n) s.mem t.mem := by
  have hy : K.Q.y = K.Q.x + 8 * K.L.M.n := rfl
  have small := hs.small
  obtain hHp : 1 ≤ K.H := Nat.two_pow_pos _
  obtain span : 16 * K.L.M.n * (a - 1) + 16 * K.L.M.n ≤ 16 * K.L.M.n * K.H := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega_using [ha, hHp])
  unfold TCombCfg.selectR
  rw [WP.seq_iff]
  refine WP.mono (selectSetupR_ok K hs (by omega_using [hq]) gj er) fun s₁ ⟨p₁, g₁, z₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_rest k₁ (by decide)
  obtain hx₁ : State.addr (s₁.gpr .r8) = X := by rw [p₁]; exact hX
  obtain hr₁ : InRegions (s₁.rd ++ s₁.wr) X (16 * K.L.M.n * K.H) := by rw [k₁.rd, k₁.wr]; exact hr
  obtain ga₁ : s₁.gpr .r9 = BitVec.ofNat 32 a := by rw [k₁.gpr .r9 (by decide), ga]
  rw [WP.seq_iff]
  refine WP.mono (scan_loop_ok K hs₁ hx₁ (by omega_using [hq]) (by have := hs.small; omega_using [hq, small])
    fit hr₁ hd hn hH ha ga₁ es eh g₁ z₁) fun s₂ I => ?_
  obtain keep₂ : Rest [.r4, .r5, .r7, .r8, .r10] s s₂ := (k₁.mono (by simp)).trans I.keep
  obtain hs₂ := hs.of_rest keep₂ (by decide)
  obtain source : ∀ i < 4 * K.L.M.n,
      w32 s₁.mem X (16 * K.L.M.n * (a - 1) + 4 * i) = w32 s.mem X (16 * K.L.M.n * (a - 1) + 4 * i) := by
    intro i hi
    apply congrArg BitVec.toNat
    exact (outside_frame (size := size) O₁ (by omega_using [hq])).readW
      (r := ⟨X, 16 * K.L.M.n * K.H⟩)
      (Offset.contains_base (d := 16 * K.L.M.n * (a - 1) + 4 * i) (n := 4) X (by omega_using [span, hi])
        (by omega_using [fit, span, hi]))
      (fun r hr' => by rcases List.mem_singleton.mp hr' with rfl; exact hd) (by decide)
  obtain raw : ∀ i < 4 * K.L.M.n, w32 s₂.mem base (K.Q.x + 4 * i) =
      if a = 0 then 0 else w32 s.mem X (16 * K.L.M.n * (a - 1) + 4 * i) := by
    intro i hi
    rw [I.val i hi, source i hi]
    by_cases zero : a = 0
    · have no : ¬(1 ≤ a ∧ a < K.H + 1) := by omega_using [zero]
      rw [ite_eq_right_of_eq_false _ _ (eq_false no)]
      simp only [zero, ↓reduceIte]
    · have one : 1 ≤ a := by omega_using [zero]
      obtain last : a < K.H + 1 := by omega_using [ha]
      simp only [zero, one, last, and_self, ↓reduceIte]
  obtain x₂ : wordsVal s₂.mem base K.Q.x K.L.M.n =
      if a = 0 then 0 else wordsVal s.mem X (16 * K.L.M.n * (a - 1)) K.L.M.n := by
    simp only [wordsVal_eq_val32]
    by_cases zero : a = 0
    · simp only [zero, ↓reduceIte]
      exact val32_of_shifts _ _ _ _ 0 (Nat.two_pow_pos _) fun i hi => by
        rw [raw i (by omega_using [hi])]
        simp only [zero, ↓reduceIte, Nat.zero_shiftRight, Nat.zero_mod]
    · simp only [zero, ↓reduceIte]
      exact val32_congr_at fun i hi => by rw [raw i (by omega_using [hi])]; simp only [zero, ↓reduceIte]
  obtain y₂ : wordsVal s₂.mem base K.Q.y K.L.M.n =
      if a = 0 then 0 else wordsVal s.mem X (16 * K.L.M.n * (a - 1) + 8 * K.L.M.n) K.L.M.n := by
    simp only [wordsVal_eq_val32]
    obtain word : ∀ i < 2 * K.L.M.n, w32 s₂.mem base (K.Q.y + 4 * i) =
        if a = 0 then 0 else w32 s.mem X (16 * K.L.M.n * (a - 1) + 8 * K.L.M.n + 4 * i) := by
      intro i hi
      obtain e := raw (2 * K.L.M.n + i) (by omega_using [hi])
      rw [show K.Q.x + 4 * (2 * K.L.M.n + i) = K.Q.y + 4 * i by rw [hy]; omega_using [],
        show 16 * K.L.M.n * (a - 1) + 4 * (2 * K.L.M.n + i) = 16 * K.L.M.n * (a - 1) + 8 * K.L.M.n + 4 * i by
          omega_using []] at e
      exact e
    by_cases zero : a = 0
    · simp only [zero, ↓reduceIte]
      exact val32_of_shifts _ _ _ _ 0 (Nat.two_pow_pos _) fun i hi => by
        rw [word i hi]
        simp only [zero, ↓reduceIte, Nat.zero_shiftRight, Nat.zero_mod]
    · simp only [zero, ↓reduceIte]
      exact val32_congr_at fun i hi => by rw [word i hi]; simp only [zero, ↓reduceIte]
  obtain zero₂ : wordsVal s₂.mem base K.zero K.L.M.n = 0 := by
    rw [I.unch.wordsVal (by omega_using [hza]) (by omega_using [hzle, small]),
      O₁.wordsVal (by omega_using [hza]) (by omega_using [hzle, small]), hz]
  refine WP.mono (selectTail_ok K (a := a) hs₂ hq hzle hza hone (by omega_using [hH, ha])
    (by rw [keep₂.gpr .r9 (by decide), ga]) zero₂) fun s₃ ⟨x₃, y₃, z₃, k₃, O₃⟩ => ?_
  refine ⟨by rw [x₃, x₂], ?_, z₃, keep₂.trans (k₃.mono (by simp)), ?_⟩
  · rw [y₃, y₂]
    by_cases zero : a = 0 <;> simp only [zero, ↓reduceIte]
  · exact ((O₁.mono (Nat.le_refl _) (by omega_using [])).trans
      (I.unch.mono (Nat.le_refl _) (by omega_using []))).trans O₃

/-- `selectTable_ok` for row `j` of a table of `J` rows, from the row in `r6`. -/
theorem selectTableR_ok (K : TCombCfg) {s : State} {base T : Addr} {size a j R p J : Nat}
    {tbl : List (List (Nat × Nat))}
    (hs : Scr s base size) (hq : K.Q.x + 24 * K.L.M.n ≤ size)
    (hzle : K.zero + 8 * K.L.M.n ≤ size)
    (hza : K.zero + 8 * K.L.M.n ≤ K.Q.x ∨ K.Q.x + 24 * K.L.M.n ≤ K.zero)
    (hone : K.one < 2 ^ (64 * K.L.M.n)) (hz : wordsVal s.mem base K.zero K.L.M.n = 0)
    (hn : 1 ≤ K.L.M.n) (hH : K.H + 1 < 2 ^ 31) (ha : a ≤ K.H)
    (ga : s.gpr .r9 = BitVec.ofNat 32 a)
    (gj : BitVec.ofNat 32 (16 * K.L.M.n * K.H) * s.gpr .r6 = BitVec.ofNat 32 (16 * K.L.M.n * K.H * j))
    (hT : TableMem s T (tcombWords K.L.M.n R p tbl)) (sym : State.addr (s.syms K.tsym) = T)
    (hJ : tbl.length = J) (hRows : ∀ j < J, (tbl.getD j []).length = K.H) (hj : j < J)
    (hp : 0 < p) (hpfit : p ≤ 2 ^ (64 * K.L.M.n))
    (hd : Region.Disjoint ⟨T, 8 * (tcombWords K.L.M.n R p tbl).length⟩ ⟨base, size⟩)
    (er : encodable (BitVec.ofNat 32 (16 * K.L.M.n * K.H)) = true)
    (es : encodable (BitVec.ofNat 32 (16 * K.L.M.n)) = true)
    (eh : encodable (BitVec.ofNat 32 (K.H + 1)) = true) :
    WP isa K.selectR s fun t =>
      wordsVal t.mem base K.Q.x K.L.M.n =
        (if a = 0 then 0 else (combAt tbl j (a - 1)).1 * R % p) ∧
      wordsVal t.mem base K.Q.y K.L.M.n =
        (if a = 0 then K.one else (combAt tbl j (a - 1)).2 * R % p) ∧
      wordsVal t.mem base K.Q.z K.L.M.n = (if a = 0 then 0 else K.one) ∧
      Rest [.r4, .r5, .r7, .r8, .r10] s t ∧ Outside base K.Q.x (24 * K.L.M.n) s.mem t.mem := by
  obtain total := table_bytes (n := K.L.M.n) (R := R) (p := p) hJ hRows
  let X := off T (16 * K.L.M.n * K.H * j)
  obtain row := hT.row total hj hd
  change X.toNat + 16 * K.L.M.n * K.H ≤ 2 ^ 32 ∧
    InRegions (s.rd ++ s.wr) X (16 * K.L.M.n * K.H) ∧
    Region.Disjoint ⟨X, 16 * K.L.M.n * K.H⟩ ⟨base, size⟩ at row
  obtain hHp : 1 ≤ K.H := Nat.two_pow_pos _
  obtain span : 16 * K.L.M.n * K.H * j + 16 * K.L.M.n * K.H ≤ 8 * (tcombWords K.L.M.n R p tbl).length := by
    rw [total, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hj
  obtain pos : 0 < 16 * K.L.M.n * K.H := Nat.mul_pos (by omega_using [hn]) hHp
  obtain ptr : State.addr (s.syms K.tsym + BitVec.ofNat 32 (16 * K.L.M.n * K.H * j)) = X := by
    have fit := hT.fit
    obtain sn : (s.syms K.tsym).toNat = T.toNat := by rw [← sym, addr_toNat]
    rw [VG.Arm.addr_add (by rw [sn]; omega_using [span, pos, fit, sn]), sym]
  obtain entry := hT.entry hJ hRows hj (show a - 1 < K.H by omega_using [ha, hHp])
    (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hpfit) (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hpfit)
  rw [Nat.mul_comm j (16 * K.L.M.n * K.H)] at entry
  change wordsVal s.mem X (16 * K.L.M.n * (a - 1)) K.L.M.n = (combAt tbl j (a - 1)).1 * R % p ∧
    wordsVal s.mem X (16 * K.L.M.n * (a - 1) + 8 * K.L.M.n) K.L.M.n = (combAt tbl j (a - 1)).2 * R % p at entry
  refine WP.mono (selectRowR_ok K hs hq hzle hza hone hz hn hH ha ga gj ptr
    row.1 row.2.1 row.2.2 er es eh) fun t ⟨x, y, z, keep, unch⟩ => ?_
  exact ⟨by rw [x, entry.1], by rw [y, entry.2], z, keep, unch⟩

/-! ## The signed entry of the row in `r6` -/

/-- `hentry_ok` for the entry of row `j` of a table `F` (the row in `r6`), whose
signed point is `[D]P` (`hE`). -/
theorem hentryR_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl F : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr} {B i c j J' : Nat}
    (inp : HCurveInputs K C tbl base T B hb st s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (htF : TableMem s T (tableWords K C F)) (hFl : F.length = J') (hFr : ∀ j < J', (F.getD j []).length = K.H)
    (hj : j < J') (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C F).length⟩ ⟨base, 4096⟩)
    (gj : BitVec.ofNat 32 (16 * K.L.M.n * K.H) * s.gpr .r6 = BitVec.ofNat 32 (16 * K.L.M.n * K.H * j))
    {D : Int} (hE : zmul D P = if hTop B K.w st c i then ptN C (combAt F j (hIdx B K.w st c i))
      else negPt (ptN C (combAt F j (hIdx B K.w st c i)))) :
    WP isa (K.hentryR hb st) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul D P) ∧ tmv C K.L.M.n base t K.Q.z = 1 ∧
      (∀ x ∈ [K.P.x, K.P.y, K.P.z, K.O.x, K.O.y, K.O.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) := by
  unfold TCombCfg.hentryR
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
  refine WP.seq (WP.mono_syms (selectTableR_ok K (a := hIdx B K.w st c i + 1) iu.scr
    (by simp only [TCombCfg.Q, ptAt, h.qBase]; omega_using [hl]) (by omega_using [hl, zlo])
    (.inl (by rw [qx]; exact Nat.le_trans zlo (oAt_le_qAt _))) (Nat.lt_of_lt_of_le h.one_lt hfit) iu.zero
    (by have := h.layout.n3; omega_using [this]) h.halfBound (by omega_using [hidx, hHd]) gu
    (by rw [ku.keep.gpr .r6 (by decide)]; exact gj)
    ⟨htF.fit, by rw [ku.keep.rd, ku.keep.wr]; exact htF.readable, by rw [ku.mem]; exact htF.words⟩ iu.symbol
    hFl hFr hj hp hfit hdF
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
        (ptN C (combAt F j (hIdx B K.w st c i))) := by
      rw [xv, yv, zv, toM_mont h.unit, toM_mont h.unit, h.one]
      exact rep_affine' hC _ _
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [xt, yt, zt, hE]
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

/-- `hentryF_ok` for the entry of row `j` of a table `F` (the row in `r6`), whose
signed point is `[D]P` (`hE`). -/
theorem hentryFR_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl F : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : HConfigI K C P tbl st hb bAt) (hC : Law C) {s : State} {base T : Addr} {B i c j J' : Nat}
    (inp : HCurveInputsI K C tbl base T B hb st bAt s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (htF : TableMem s T (tableWords K C F)) (hFl : F.length = J') (hFr : ∀ j < J', (F.getD j []).length = K.H)
    (hj : j < J') (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C F).length⟩ ⟨base, 4096⟩)
    (gj : BitVec.ofNat 32 (16 * K.L.M.n * K.H) * s.gpr .r6 = BitVec.ofNat 32 (16 * K.L.M.n * K.H * j))
    {D : Int} (hE : zmul D P = if hTop B K.w st c i then ptN C (combAt F j (hIdx B K.w st c i))
      else negPt (ptN C (combAt F j (hIdx B K.w st c i)))) :
    WP isa (K.hentryFR hb st) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (ladWx K.L (own K.L.M.n)) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul D P) ∧ tmv C K.L.M.n base t K.Q.z = 1 := by
  unfold TCombCfg.hentryFR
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
  refine WP.seq (WP.mono_syms (selectTableR_ok K (a := hIdx B K.w st c i + 1) iu.scr
    (by omega_using [hqz, qz, hown]) (by omega_using [zr, hown]) qzr
    (Nat.lt_of_lt_of_le h.one_lt hfit) iu.zero
    (by have := h.modulus.n3; omega_using [this]) h.halfBound (by omega_using [hidx, hHd]) gu
    (by rw [ku.keep.gpr .r6 (by decide)]; exact gj)
    ⟨htF.fit, by rw [ku.keep.rd, ku.keep.wr]; exact htF.readable, by rw [ku.mem]; exact htF.words⟩ iu.symbol
    hFl hFr hj hp hfit hdF h.encRow h.encEntry h.encH) fun v ⟨xv, yv, zv, kv, ov⟩ syv => ?_)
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
        (ptN C (combAt F j (hIdx B K.w st c i))) := by
      rw [xv, yv, zv, toM_mont h.unit, toM_mont h.unit, h.one]
      exact rep_affine' hC _ _
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [xt, yt, zt, hE]
    cases ht : hTop B K.w st c i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [toM_negY ylt]
      exact Rep.negY hR
    · simp only [↓reduceIte]
      exact hR
  · show toM _ _ _ = _
    rw [zt, zv]
    exact h.one

/-! ## The row -/

/-- `r6` = the row of comb `c` in round `i` (`r11 = c + 2²² i`): `J - 1 + i`
for the top comb, else `c`. -/
theorem hrow_ok (K : TCombCfg) {s : State} {c i : Nat} (hc : c < 256) (hJ : K.J - 1 < 256) (hi : i < 1024)
    (enc : encodable (BitVec.ofNat 32 (K.J - 1)) = true)
    (g : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i)) :
    WP isa K.hrow s fun t =>
      t.gpr .r6 = BitVec.ofNat 32 (if c = K.J - 1 then K.J - 1 + i else c) ∧ RegOnly [.r4, .r6] s t := by
  unfold TCombCfg.hrow
  refine WP.seq (WP.mono (hcIs_ok hc hJ enc g) fun u ⟨zu, ku⟩ => ?_)
  obtain gu : u.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [ku.keep.gpr .r11 (by decide), g]
  by_cases ht : c = K.J - 1
  · apply WP.ite true (by change some u.z = some true; rw [zu, decide_eq_true ht])
    · intro _
      refine wp_mov (op2_lsr ⟨by decide, by decide⟩) fun s₁ u₁ => wp_dp (op2_imm enc) fun s₂ u₂ =>
        WP.block_nil ⟨?_, ⟨(ku.keep.mono (by simp)).trans ((u₁.rest (by simp)).trans (u₂.rest (by simp))),
          by rw [u₂.mem, u₁.mem, ku.mem]⟩⟩
      rw [u₂.gpr, dpVal, u₁.gpr, gu, hctr_shr hc hi]
      simp only [ht, ↓reduceIte]
      rw [show K.J - 1 + i = i + (K.J - 1) from Nat.add_comm _ _, BitVec.ofNat_add]
    · intro e; cases e
  · apply WP.ite false (by change some u.z = some false; rw [zu, decide_eq_false ht])
    · intro e; cases e
    · intro _
      refine wp_dp (op2_imm (by decide)) fun s₁ u₁ =>
        WP.block_nil ⟨?_, ⟨(ku.keep.mono (by simp)).trans (u₁.rest (by simp)), by rw [u₁.mem, ku.mem]⟩⟩
      rw [u₁.gpr, dpVal, gu, hctr_and hc]; simp only [ht, ↓reduceIte]

/-- The row's offset in a table of rows of `m` bytes. -/
theorem row_mul (m j : Nat) : BitVec.ofNat 32 m * BitVec.ofNat 32 j = BitVec.ofNat 32 (m * j) := by
  rw [← BitVec.ofNat_mul]

/-! ## The table and its scaled rows -/

theorem getD_append_left' {α : Type} {a b : List α} {i : Nat} {d : α} (h : i < a.length) :
    (a ++ b).getD i d = a.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' {α : Type} {a b : List α} {i : Nat} {d : α} (h : a.length ≤ i) :
    (a ++ b).getD i d = b.getD (i - a.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem tableWords_append (K : TCombCfg) (C : Curve) (a b : List (List (Nat × Nat))) :
    tableWords K C (a ++ b) = tableWords K C a ++ tableWords K C b := by
  simp only [tableWords, tcombWords, List.flatMap_append]

theorem tableMem_prefix {s : State} {T : Addr} {a b : List (BitVec 64)} (h : TableMem s T (a ++ b)) :
    TableMem s T a := by
  obtain ⟨fit, ⟨r, hr, hc⟩, words⟩ := h
  rw [List.length_append] at fit hc
  refine ⟨by omega_using [fit], ⟨r, hr, ?_⟩, fun i hi => ?_⟩
  · simp only [Region.Contains] at hc ⊢; omega_using [hc]
  · rw [words i (by rw [List.length_append]; omega_using [hi]), getD_append_left' hi]

theorem combAt_append_left {a b : List (List (Nat × Nat))} {j : Nat} (hj : j < a.length) (m : Nat) :
    combAt (a ++ b) j m = combAt a j m := by
  rw [combAt, combAt, getD_append_left' hj]

theorem combAt_append_right {a b : List (List (Nat × Nat))} {j : Nat} (hj : a.length ≤ j) (m : Nat) :
    combAt (a ++ b) j m = combAt b (j - a.length) m := by
  rw [combAt, combAt, getD_append_right' hj]

/-- Comb `c`'s signed point is its row's entry in `tbl ++ S`. -/
theorem hDig_ptF {C : Curve} {P : Point C} {J t s : Nat} {tbl S : List (List (Nat × Nat))}
    (hT : HambOk C P J t s tbl) (ht : 1 ≤ t) {c : Nat} (hc : c < J) (B i : Nat) :
    zmul (hDig B t s c i) P = if hTop B t s c i then ptN C (combAt (tbl ++ S) c (hIdx B t s c i))
      else negPt (ptN C (combAt (tbl ++ S) c (hIdx B t s c i))) := by
  rw [combAt_append_left (by rw [hT.len]; exact hc), hDig_pt hT ht hc]

/-- Round `i`'s top digit, `2^i` times, is the entry of row `J - 1 + i` of
`tbl ++ S`. -/
theorem hDig_topF {C : Curve} {P : Point C} {J t s : Nat} {tbl S : List (List (Nat × Nat))}
    (hT : HambOk C P J t s tbl) (hS : HambS C P J t s S) (ht : 1 ≤ t) (hJ : 1 ≤ J) {i : Nat} (hi : i < s)
    (B : Nat) :
    zmul (2 ^ i * hDig B t s (J - 1) i) P =
      if hTop B t s (J - 1) i then ptN C (combAt (tbl ++ S) (J - 1 + i) (hIdx B t s (J - 1) i))
      else negPt (ptN C (combAt (tbl ++ S) (J - 1 + i) (hIdx B t s (J - 1) i))) := by
  obtain e : zmul (2 ^ i * hVal t s (J - 1) (hIdx B t s (J - 1) i)) P =
      ptN C (combAt (tbl ++ S) (J - 1 + i) (hIdx B t s (J - 1) i)) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [Int.pow_zero, Int.one_mul, Nat.add_zero, combAt_append_left (by rw [hT.len]; omega_using [hJ])]
      exact hT.entry _ (by omega_using [hJ]) _ (hIdx_lt _ _ _ _ _)
    · rw [combAt_append_right (by rw [hT.len]; omega_using [hJ, hi0]), hT.len,
        show J - 1 + i - J = i - 1 by omega_using [hJ, hi0]]
      have := hS.entry (i - 1) (by omega_using [hi, hi0]) _ (hIdx_lt B t s (J - 1) i)
      rwa [Nat.sub_add_cancel hi0] at this
  rw [hDig_eq ht, ← e]
  cases hTop B t s (J - 1) i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← zmul_neg]; congr 1; grind
  · simp only [↓reduceIte, Int.one_mul]

/-- `HambOk` and `HambS` give `tbl ++ S`'s shape. -/
theorem lenF {C : Curve} {P : Point C} {J t s : Nat} {tbl S : List (List (Nat × Nat))}
    (hT : HambOk C P J t s tbl) (hS : HambS C P J t s S) :
    (tbl ++ S).length = J + (s - 1) ∧ ∀ j < J + (s - 1), ((tbl ++ S).getD j []).length = 2 ^ (t - 1) := by
  refine ⟨by rw [List.length_append, hT.len, hS.len], fun j hj => ?_⟩
  by_cases h : j < J
  · rw [getD_append_left' (by rw [hT.len]; exact h)]; exact hT.lenH j h
  · rw [getD_append_right' (by rw [hT.len]; omega_using [h]), hT.len]
    exact hS.lenH _ (by omega_using [h, hj])

/-! ## The tops' accumulator, scaled -/

/-- `hamb_top_ne` times `2^i`: before round `i`'s top comb, `T` is not `±` its
entry, and below the first round, not the point at infinity. -/
theorem hamb_topC_ne {C : Curve} (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n (G C) = .infinity) (hn0 : 0 < C.n)
    (hcop : ∀ m, 0 < m → m < C.n → Nat.gcd m C.n = 1) (hodd : C.n % 2 = 1) {t s nc : Nat}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hcn : 2 ^ (t * s) ≤ C.n) {i : Nat} (hi : i < s) (B : Nat) :
    zmul (2 ^ i * (2 * hAccT B t s nc (i + 1))) P ≠ zmul (2 ^ i * hDig B t s (nc - 1) i) P ∧
      zmul (2 ^ i * (2 * hAccT B t s nc (i + 1))) P ≠ negPt (zmul (2 ^ i * hDig B t s (nc - 1) i) P) ∧
      (i + 1 < s → zmul (2 ^ i * (2 * hAccT B t s nc (i + 1))) P ≠ .infinity) := by
  refine ⟨fun h => ?_, fun h => ?_, fun hi1 h => ?_⟩
  · refine (hamb_top_safe (nc := nc) hs ht hodd hcn hi B (σ := -1) (Or.inr rfl)).1 ?_
    have := hC.zmul_dvd_half hP h2 hn hn0 hcop h
    rw [← Int.mul_sub] at this
    have := dvd_of_dvd_two_pow hodd i this
    rwa [Int.neg_one_mul, ← Int.sub_eq_add_neg]
  · refine (hamb_top_safe (nc := nc) hs ht hodd hcn hi B (σ := 1) (Or.inl rfl)).1 ?_
    rw [← zmul_neg] at h
    have := hC.zmul_dvd_half hP h2 hn hn0 hcop h
    rw [show ∀ a b : Int, 2 ^ i * a - -(2 ^ i * b) = 2 ^ i * (a + 1 * b) from fun a b => by grind] at this
    exact dvd_of_dvd_two_pow hodd i this
  · refine (hamb_top_safe (nc := nc) hs ht hodd hcn hi B (σ := 1) (Or.inl rfl)).2 hi1 ?_
    have h0 : zmul 0 P = .infinity := by simp [zmul, Spec.Weierstrass.mul]
    have := hC.zmul_dvd_half hP h2 hn hn0 hcop (h.trans h0.symm)
    rw [Int.sub_zero] at this
    exact dvd_of_dvd_two_pow hodd i this

private theorem b3_neC {f : CombForm} (h : f ≠ .m3) (b : Nat) : f.b3 b = 3 * b := by
  cases f
  · rfl
  · exact absurd rfl h
  · rfl

/-! ## The comb with the point functions (`combC`) -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl S : List (List (Nat × Nat))} {st hb : Nat}

/-- The table with its scaled rows, kept where only the comb's slots change. -/
theorem tabF_keep (h : HConfig K C P tbl st hb) {base T : Addr} {s t : State} {rs : List Reg}
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 4096⟩)
    (ht : TableMem s T (tableWords K C (tbl ++ S))) (keep : Rest rs s t)
    (mem : Unch base (loopWrites K) s.mem t.mem) : TableMem t T (tableWords K C (tbl ++ S)) :=
  ht.of_frame (by rw [keep.rd, keep.wr]) (outside_frame
    ((mem.cover h.layout.loop_cover).outside (o := 0) (n := 4096) h.layout.bounded) (Nat.le_refl _))
    (by simpa only [List.mem_singleton, forall_eq] using hdF)

/-- Before comb `c` of round `i`: `BInv`, but `O` holds the tops'
`[2^i (2 hAccT (i + 1))]P` (below round `st - 1`), and after round `i`'s top
comb `[2^i (2 hAccT (i + 1) + hDig (J - 1) i)]P`; and the table with its
scaled rows. -/
def BInvC (K : TCombCfg) (C : Curve) (P : Point C) (tbl S : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (i c : Nat) (s : State) : Prop :=
  ABase K C tbl base T B hb st s₀ (TCombCfg.hctr c i) s ∧ TableMem s T (tableWords K C (tbl ++ S)) ∧
  ((1 ≤ c ∨ i + 1 < st) → JAt K C base s K.P
    (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min c (K.J - 1))) P)) ∧
  ((i + 1 < st ∨ c = K.J) → JAt K C base s K.O
    (zmul (2 ^ i * (2 * hAccT B K.w st K.J (i + 1)) +
      (if c = K.J then 2 ^ i * hDig B K.w st (K.J - 1) i else 0)) P)) ∧
  (1 ≤ c → QOk K C base s)

/-- The top comb: `O` is loaded with the entry in round `st - 1`, and else
the entry, `2^i` times the top comb's, added to it in place. -/
theorem topC_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st) {w : State}
    {base T : Addr} {B i : Nat} (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hi : i < st) (iw : HCurveInputs K C tbl base T B hb st w)
    (gw : w.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr (K.J - 1) i))
    (qa : QAt K C base w (zmul (2 ^ i * hDig B K.w st (K.J - 1) i) P)) (lp : PLt K C base w.mem K.P)
    (jo : i + 1 < st → JAt K C base w K.O (zmul (2 ^ i * (2 * hAccT B K.w st K.J (i + 1))) P)) :
    WP isa (.seq (.block (hIs (K.J - 1) (st - 1))) (.ite .eq (.block (copyPt K.L.M.n K.O K.Q))
      (opsCall K.F "jmadd_o" (jmaddIP sId oId qId) K.u))) w
      fun a => Rest cl w a ∧ Unch base (loopWrites K) w.mem a.mem ∧
        PV K a.mem base K.P = PV K w.mem base K.P ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
        JAt K C base a K.O
          (zmul (2 ^ i * (2 * hAccT B K.w st K.J (i + 1)) + 2 ^ i * hDig B K.w st (K.J - 1) i) P) := by
  have hJ8 := h.J8
  have hs10 := h.st10
  obtain hP := h.hamb.onP
  refine WP.seq (WP.mono_syms (hIs_ok h.encRound h.encLast (by unfold TCombCfg.hctr; omega_using [hJ8, hs10, hi])
    (by unfold TCombCfg.hctr; omega_using [hJ8, hs10, hi]) gw) fun w₂ ⟨z₂, k₂⟩ sy₂ => ?_)
  obtain m₂ : w₂.mem = w.mem := k₂.mem
  obtain iw₂ := h.keep iw hd k₂.keep (by decide) (by rw [m₂]; exact Unch.refl _ _ _) sy₂
  obtain e₂ : ∀ p, PV K w₂.mem base p = PV K w.mem base p := fun p => by rw [m₂]
  obtain back : ∀ a : State, Rest cl w₂ a → Unch base (loopWrites K) w₂.mem a.mem →
      Rest cl w a ∧ Unch base (loopWrites K) w.mem a.mem := fun a ka ua =>
    ⟨(k₂.keep.mono (by simp)).trans ka, by rw [← m₂]; exact ua⟩
  by_cases hl : i = st - 1
  · apply WP.ite true (by change some w₂.z = some true; rw [z₂, decide_eq_true (by rw [hl])])
    · intro _
      refine WP.mono (copy4_ok h.layout h.qBase iw₂.scr .o .q) fun a ⟨ka, ua, ca⟩ =>
        ⟨(back a (ka.mono (by simp)) ua).1, (back a (ka.mono (by simp)) ua).2, (ca .p).trans (e₂ _),
          (ca .q).trans (e₂ _), ?_⟩
      rw [show i + 1 = st by omega_using [hl, hi], hAccT_top, Int.mul_zero, Int.mul_zero, Int.zero_add]
      exact (qa.congr (e₂ _)).jat.congr (ca .o)
    · intro e; cases e
  · apply WP.ite false (by
      change some w₂.z = some false
      rw [z₂, decide_eq_false fun e => hl (by unfold TCombCfg.hctr at e; omega_using [e, hJ8])])
    · intro e; cases e
    · intro _
      have hi1 : i + 1 < st := by omega_using [hl, hi]
      have hJ2 := h.J2
      obtain ⟨hne, -, hT0⟩ := hamb_topC_ne hC hP h.hamb.dbl hS.nG hS.n0 hS.cop hS.odd (t := K.w) (s := st)
        (nc := K.J) h.st1 (by have := h.w2; omega_using [this])
        (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
          rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega_using [hJ2]))) hS.bound) hi B
      refine WP.mono (jmaddO_ok h hC hS.am3 iw₂ (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
        ((jo hi1).congr (e₂ _)) (lp.congr (e₂ _)) (qa.congr (e₂ _)) (hT0 hi1) hne)
        fun a ⟨ka, ua, _, qa', pa, ra⟩ =>
        ⟨(back a (ka.mono (by simp)) ua).1, (back a (ka.mono (by simp)) ua).2, pa.trans (e₂ _),
          qa'.trans (e₂ _), ?_⟩
      rw [← hC.add_zmul hP]; exact ra

/-- Comb `c` of round `i`: its row, its entry, then the branch, then the
counter. -/
theorem stepC_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st)
    (hSc : HambS C P K.J K.w st S) {s₀ s : State} {base T : Addr} {B i c : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 4096⟩)
    (hi : i < st) (hc : c < K.J) (I : BInvC K C P tbl S base T B hb st s₀ i c s) :
    WP isa (K.stepC hb st) s fun t =>
      BInvC K C P tbl S base T B hb st s₀ i (c + 1) t ∧ t.z = decide (c + 1 = K.J) := by
  apply WP.of_syms
  unfold TCombCfg.stepC
  obtain ⟨Ib, IF, Ip, Ir, -⟩ := I
  have hJ8 := h.J8
  have hJ2 := h.J2
  have hs10 := h.st10
  obtain hc8 : c < 256 := by omega_using [hc, hJ8]
  obtain hi10 : i < 1024 := by omega_using [hi, hs10]
  obtain hw1 : 1 ≤ K.w := by have := h.w2; omega_using [this]
  -- The row.
  refine WP.seq (WP.mono_syms (hrow_ok K hc8 (by omega_using [hJ8]) hi10 h.encLast Ib.r11)
    fun u ⟨g6, ku⟩ syu => ?_)
  obtain mu : u.mem = s.mem := ku.mem
  obtain Uu : Unch base (loopWrites K) s.mem u.mem := by rw [mu]; exact Unch.refl _ _ _
  obtain Ibu := Ib.next h hd (ku.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])) Uu
    (by rw [ku.keep.gpr .r11 (by decide)]; exact Ib.r11) syu
  obtain IFu := tabF_keep h hdF IF ku.keep Uu
  obtain eu : ∀ p, PV K u.mem base p = PV K s.mem base p := fun p => by rw [mu]
  obtain ⟨hFl, hFr⟩ := lenF h.hamb hSc
  -- The entry.
  refine WP.seq (WP.mono_syms (hentryR_ok K h hC Ibu.inp hi hc Ibu.r11 hd IFu hFl hFr
    (j := if c = K.J - 1 then K.J - 1 + i else c) (by split <;> omega_using [hc, hi]) hdF
    (by rw [g6, row_mul])
    (D := if c = K.J - 1 then 2 ^ i * hDig B K.w st (K.J - 1) i else hDig B K.w st c i) (by
      by_cases ht : c = K.J - 1
      · simp only [ht, ↓reduceIte]; exact hDig_topF h.hamb hSc hw1 (by omega_using [hJ2]) hi B
      · simp only [ht, ↓reduceIte]; exact hDig_ptF (S := S) h.hamb hw1 hc B i))
    fun v ⟨kv, ov, _, lv, pv, zv, pk⟩ syv => ?_)
  obtain gv : v.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kv.gpr .r11 (by decide), Ibu.r11]
  obtain iv := h.keep Ibu.inp hd kv (by decide) ov syv
  obtain epv : PV K v.mem base K.P = PV K s.mem base K.P := (PV.of_words fun x hx => pk x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)).trans
    (eu _)
  obtain eov : PV K v.mem base K.O = PV K s.mem base K.O := (PV.of_words fun x hx => pk x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)).trans
    (eu _)
  refine WP.seq (WP.mono_syms (hcIs_ok hc8 (by omega_using [hJ8]) h.encLast gv) fun w ⟨zw, kw⟩ syw => ?_)
  obtain mw : w.mem = v.mem := kw.mem
  obtain iw := h.keep iv hd kw.keep (by decide) (by rw [mw]; exact Unch.refl _ _ _) syw
  obtain gw : w.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kw.keep.gpr .r11 (by decide), gv]
  obtain ewv : ∀ p, PV K w.mem base p = PV K v.mem base p := fun p => by rw [mw]
  obtain qw : QAt K C base w (zmul (if c = K.J - 1 then 2 ^ i * hDig B K.w st (K.J - 1) i
      else hDig B K.w st c i) P) :=
    QAt.congr (s := v) (ewv _) ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  obtain branch : WP isa (.ite .eq
      (.seq (.block (hIs (K.J - 1) (st - 1))) (.ite .eq (.block (copyPt K.L.M.n K.O K.Q))
        (opsCall K.F "jmadd_o" (jmaddIP sId oId qId) K.u)))
      (.seq (.block (hIs 0 (st - 1))) (.ite .eq (.block (copyPt K.L.M.n K.P K.Q))
        (opsCall K.F "jmadd" (jmaddIP sId pId qId) K.u)))) w fun a =>
      Rest cl w a ∧ Unch base (loopWrites K) w.mem a.mem ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
      ((1 ≤ c + 1 ∨ i + 1 < st) → JAt K C base a K.P
        (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min (c + 1) (K.J - 1))) P)) ∧
      ((i + 1 < st ∨ c + 1 = K.J) → JAt K C base a K.O
        (zmul (2 ^ i * (2 * hAccT B K.w st K.J (i + 1)) +
          (if c + 1 = K.J then 2 ^ i * hDig B K.w st (K.J - 1) i else 0)) P)) := by
    by_cases ht : c = K.J - 1
    · apply WP.ite true (by change some w.z = some true; rw [zw, decide_eq_true ht])
      · intro _
        simp only [ht, ↓reduceIte] at qw
        rw [ht] at gw
        obtain lpw : PLt K C base w.mem K.P :=
          (Ip (.inl (by omega_using [ht, hJ2]))).1.congr ((ewv _).trans epv)
        refine WP.mono (topC_ok h hC hS hd hi iw gw qw lpw fun hi1 => ?_) fun a ⟨ka, ua, pa, qa, ra⟩ =>
          ⟨ka, ua, qa, fun _ => ?_, fun _ => ?_⟩
        · obtain j := Ir (.inl hi1)
          rw [ite_eq_right (by omega_using [ht, hJ2]), Int.add_zero] at j
          exact j.congr ((ewv _).trans eov)
        · obtain j := Ip (.inl (by omega_using [ht, hJ2]))
          rw [show min (c + 1) (K.J - 1) = min c (K.J - 1) by omega_using [ht, hJ2]]
          exact j.congr (pa.trans ((ewv _).trans epv))
        · rw [ite_eq_left (by omega_using [ht, hJ2])]
          exact ra
      · intro e; cases e
    · apply WP.ite false (by change some w.z = some false; rw [zw, decide_eq_false ht])
      · intro e; cases e
      · intro _
        simp only [ht, ↓reduceIte] at qw
        refine WP.mono (lowB_ok h hC hS hd hi (by omega_using [ht, hc]) iw gw qw fun hg => ?_)
          fun a ⟨ka, ua, oa, qa, pa⟩ => ⟨ka, ua, qa, fun _ => ?_, fun hg => ?_⟩
        · obtain j := Ip hg
          rw [show min c (K.J - 1) = c by omega_using [ht, hc]] at j
          exact j.congr ((ewv _).trans epv)
        · rw [show min (c + 1) (K.J - 1) = c + 1 by omega_using [ht, hc]]; exact pa
        · obtain hi1 : i + 1 < st := hg.resolve_right (by omega_using [ht, hc])
          obtain j := Ir (.inl hi1)
          rw [ite_eq_right (by omega_using [hc])] at j
          rw [ite_eq_right (by omega_using [ht, hc])]
          exact j.congr (oa.trans ((ewv _).trans eov))
  refine WP.seq (WP.mono_syms branch fun a ⟨ka, ua, qa, pa, ra⟩ sya => ?_)
  obtain ga : a.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [ka.gpr .r11 (by decide), gw]
  refine WP.mono_syms (incr_ok hc hJ8 hi10 h.encJ ga) fun t ⟨gt, zt, kt⟩ syt _ => ?_
  obtain kut : Rest powClob u t :=
    (kv.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob, VG.Proof.Mont.Arm.clob])).trans
      ((kw.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
      ((ka.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
      (kt.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))))
  obtain uut : Unch base (loopWrites K) u.mem t.mem := by
    rw [kt.mem]
    exact unch_lw ov (by rw [← mw]; exact ua)
  refine ⟨⟨Ibu.next h hd kut uut gt (by rw [syt, sya, syw, syv]), tabF_keep h hdF IFu kut uut, ?_, ?_, ?_⟩, zt⟩
  · intro g; exact (pa g).congr (by rw [kt.mem])
  · intro g; exact (ra g).congr (by rw [kt.mem])
  · intro _; exact (qw.1.congr qa).congr (by rw [kt.mem])

/-- A round's combs from the first up. -/
theorem stepLoopC_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st)
    (hSc : HambS C P K.J K.w st S) {s₀ s : State} {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 4096⟩)
    (hi : i < st) (I : BInvC K C P tbl S base T B hb st s₀ i 0 s) :
    WP isa (.loop (K.stepC hb st) .ne) s fun t => BInvC K C P tbl S base T B hb st s₀ i K.J t := by
  have hJ2 := h.J2
  refine countLoop_ok (Inv := fun j t => BInvC K C P tbl S base T B hb st s₀ i (K.J - j) t)
    (n := K.J) (fun j t h1 h2 L => ?_) (fun t L => by rw [Nat.sub_zero] at L; exact L) (by omega_using [hJ2])
    (by rw [Nat.sub_self]; exact I)
  refine WP.mono (stepC_ok h hC hS hSc (c := K.J - j) hd hdF hi (by omega_using [h1, h2]) L)
    fun t' ⟨I', z'⟩ => ⟨?_, ?_⟩
  · rw [show K.J - (j - 1) = K.J - j + 1 by omega_using [h1, h2]]; exact I'
  · rw [z']; exact decide_eq_decide.mpr ⟨fun e => by omega_using [e, h1, h2], fun e => by omega_using [e, h1, h2]⟩

/-- Before round `k - 1` (`r11 = 2²² k`): below round `st - 1`, `P` holds
`[hAccJ k]P`, `O` `[2^k hAccT k]P`, and `Q` an affine entry; and the table
with its scaled rows. -/
def BRoundsC (K : TCombCfg) (C : Curve) (P : Point C) (tbl S : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (k : Nat) (s : State) : Prop :=
  ABase K C tbl base T B hb st s₀ (TCombCfg.hctr 0 k) s ∧ TableMem s T (tableWords K C (tbl ++ S)) ∧
  (k < st → JAt K C base s K.P (zmul (hAccJ B K.w st K.J k) P) ∧
    JAt K C base s K.O (zmul (2 ^ k * hAccT B K.w st K.J k) P) ∧ QOk K C base s)

/-- Round `k - 1`: `P` doubled (below round `st - 1`), its combs, and the
counter. -/
theorem roundC_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st)
    (hSc : HambS C P K.J K.w st S) {s₀ : State} {base T : Addr} {B k : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 4096⟩)
    (h1 : 1 ≤ k) (h2 : k ≤ st) {s : State} (I : BRoundsC K C P tbl S base T B hb st s₀ k s) :
    WP isa (K.roundC hb st) s fun t =>
      BRoundsC K C P tbl S base T B hb st s₀ (k - 1) t ∧ t.z = decide (k - 1 = 0) := by
  apply WP.of_syms
  unfold TCombCfg.roundC
  obtain ⟨Ib, IF, Ia⟩ := I
  have hJ2 := h.J2
  obtain hP := h.hamb.onP
  obtain g : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr 0 (k - 1 + 1)) := by
    rw [Nat.sub_add_cancel h1]; exact Ib.r11
  obtain e2 : ∀ x : Int, 2 ^ (k - 1) * (2 * x) = 2 ^ k * x := fun x => by
    rw [show (2 : Int) ^ k = 2 ^ (k - 1) * 2 by rw [← Int.pow_succ]; congr 1; omega_using [h1]]; grind
  refine WP.seq (WP.mono_syms (startA_ok (i := k - 1) (by omega_using [h1, h2]) h.st10 h.encRound g)
    fun u ⟨gu, zu, ku⟩ syu => ?_)
  obtain mu : u.mem = s.mem := ku.mem
  obtain Uu : Unch base (loopWrites K) s.mem u.mem := by rw [mu]; exact Unch.refl _ _ _
  obtain eu : ∀ p, PV K u.mem base p = PV K s.mem base p := fun p => by rw [mu]
  obtain Ibu := Ib.next h hd (ku.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])) Uu gu syu
  obtain IFu := tabF_keep h hdF IF ku.keep Uu
  obtain hI0 : WP isa (.ite .eq (.block []) (opsCall K.F "jdbl" (dblJMulT sId pId) K.u)) u fun v =>
      v.syms = u.syms → BInvC K C P tbl S base T B hb st s₀ (k - 1) 0 v := by
    by_cases hl : k - 1 = st - 1
    · apply WP.ite true (by change some u.z = some true; rw [zu, decide_eq_true hl])
      · intro _
        exact WP.block_nil fun _ => ⟨Ibu, IFu, fun g => absurd g (by omega_using [hl, h1, h2]),
          fun g => absurd g (by omega_using [hl, h1, h2, hJ2]), fun g => absurd g (by decide)⟩
      · intro e; cases e
    · apply WP.ite false (by change some u.z = some false; rw [zu, decide_eq_false hl])
      · intro e; cases e
      · intro _
        have hk : k < st := by omega_using [hl, h1, h2]
        obtain ⟨jp, jr, qo⟩ := Ia hk
        refine WP.mono_syms (dblP_ok h hC hS.am3 Ibu.inp (hC.onCurve_zmul hP _) (jp.congr (eu _))
          (qo.1.congr (eu _)))
          fun v ⟨kv, uv, _, _, ov, pv⟩ syv _ =>
            ⟨Ibu.next h hd (kv.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])) uv
              (by rw [kv.gpr .r11 (by decide), gu]) syv, tabF_keep h hdF IFu kv uv, fun _ => ?_, fun _ => ?_,
              fun g => absurd g (by decide)⟩
        · rw [show 2 * hAccJ B K.w st K.J (k - 1 + 1) + hPre B K.w st (k - 1) (min 0 (K.J - 1)) =
              hAccJ B K.w st K.J k + hAccJ B K.w st K.J k by
            rw [Nat.sub_add_cancel h1, Nat.zero_min, show hPre B K.w st (k - 1) 0 = 0 by simp [hPre, isum]]
            omega_using [], ← hC.add_zmul hP]
          exact pv
        · rw [ite_eq_right (by omega_using [hJ2]), Int.add_zero, Nat.sub_add_cancel h1, e2]
          exact (jr.congr (eu _)).congr ov
  refine WP.seq (WP.mono_syms hI0 fun v Iv syv => ?_)
  refine WP.seq (WP.mono_syms (stepLoopC_ok h hC hS hSc hd hdF (by omega_using [h1, h2]) (Iv syv))
    fun w Iw _ => ?_)
  obtain ⟨Iwb, IwF, Iwp, Iwr, Iwq⟩ := Iw
  refine WP.mono_syms (endA_ok (i := k - 1) (by have := h.st10; omega_using [h1, h2, this]) h.encJ Iwb.r11)
    fun t ⟨gt, zt, kt⟩ syt _ => ⟨⟨Iwb.next h hd (kt.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))
      (by rw [kt.mem]; exact Unch.refl _ _ _) gt syt,
      tabF_keep h hdF IwF kt.keep (by rw [kt.mem]; exact Unch.refl _ _ _), fun _ => ⟨?_, ?_, ?_⟩⟩, zt⟩
  · obtain j := Iwp (.inl (by omega_using [hJ2]))
    rw [show 2 * hAccJ B K.w st K.J (k - 1 + 1) + hPre B K.w st (k - 1) (min K.J (K.J - 1)) =
      hAccJ B K.w st K.J (k - 1) by
        rw [hAccJ_step (by omega_using [h1, h2] : k - 1 < st), show min K.J (K.J - 1) = K.J - 1 by
          omega_using [hJ2]]
        omega_using []] at j
    exact j.congr (by rw [kt.mem])
  · obtain j := Iwr (.inr rfl)
    rw [ite_eq_left rfl, show 2 ^ (k - 1) * (2 * hAccT B K.w st K.J (k - 1 + 1)) +
        2 ^ (k - 1) * hDig B K.w st (K.J - 1) (k - 1) = 2 ^ (k - 1) * hAccT B K.w st K.J (k - 1) by
        rw [hAccT_step (by omega_using [h1, h2] : k - 1 < st)]; grind] at j
    exact j.congr (by rw [kt.mem])
  · exact (Iwq (by omega_using [hJ2])).congr (by rw [kt.mem])

theorem combC_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl S : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st) (hSc : HambS C P K.J K.w st S)
    (encTop : encodable (BitVec.ofNat 32 (4194304 * st)) = true) {s : State} {base T : Addr} {B : Nat}
    (hs : Scr s base 4096) (hf : Far s base 8192)
    (ht : TableMem s T (tableWords K C (tbl ++ S))) (sym : State.addr (s.syms K.tsym) = T)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 4096⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p) :
    WP isa (K.combC hb st (CombForm.ofA C.p C.a) bm) s fun t =>
      Rest powClob s t ∧ Unch base (writes K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (zmul (hHi B K.w st K.J 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combC
  have hk3 := h.layout.n3
  have hk6 := h.layout.n6
  obtain hl := lay_nums hk3 hk6
  have low := h.layout.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨-, -, -, zlo, -⟩ := low
  have hbE := h.bitsEnd
  rw [tableWords_append] at ht hdF
  obtain htT := tableMem_prefix ht
  obtain hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩ :=
    hdF.sub_left (Region.sub_prefix (by rw [List.length_append]; omega_using []))
  rw [← tableWords_append] at ht hdF
  -- The set-up: `a` and `3b` (`b` for `a = -3`) to the point functions' slots, `r11 = 2²² st`.
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt h.modulus.m_lt)
  obtain setup : WP isa (.block (ladderSetup K.L ++ K.formSetup (CombForm.ofA C.p C.a) bm ++
      [.mov .r11 (.imm (BitVec.ofNat 32 (4194304 * st)))]))
      s fun u' =>
      Rest [.r4, .r11] s u' ∧ Unch base (writes K) s.mem u'.mem ∧
        wordsVal u'.mem base (Impl.Weierstrass.Point.aAt K.L.M.n) K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p ∧
        wordsVal u'.mem base (Impl.Weierstrass.Point.b3At K.L.M.n) K.L.M.n =
          (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p ∧
        u'.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr 0 st) := by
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
      · rw [bm' hf3, cp.2.2.2.2, coeffB, b3_neC hf3]
    exact wp_mov (op2_imm encTop) fun u' uu => WP.block_nil
      ⟨(ku.mono (by simp)).trans ((k₂.mono (by simp)).trans (uu.rest (by simp))),
        by rw [uu.mem]; exact ou₂.mono fun w hw' => by rw [List.mem_singleton] at hw'; subst hw'; simp [writes],
        by rw [uu.mem]; exact ua,
        by rw [uu.mem]; exact ub,
        by rw [uu.gpr, TCombCfg.hctr, Nat.zero_add]⟩
  refine WP.seq (WP.mono_syms setup fun u' ⟨ku', ou', ua, ub, gu'⟩ syu' => ?_)
  obtain frame : Frame [⟨base, 4096⟩] s.mem u'.mem := outside_frame
    (ou'.outside (o := 0) (n := 4096) h.layout.bounded) (Nat.le_refl _)
  obtain iu : HCurveInputs K C tbl base T B hb st u' := by
    refine ⟨hs.of_rest ku' (by decide), hf.of_rest ku',
      htT.of_frame (by rw [ku'.rd, ku'.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd),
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
  obtain I₀ : BRoundsC K C P tbl S base T B hb st s st u' :=
    ⟨⟨iu, gu', ku'.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]), ou'⟩,
      ht.of_frame (by rw [ku'.rd, ku'.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hdF),
      fun g => absurd g (Nat.lt_irrefl _)⟩
  refine WP.seq (WP.mono_syms (countLoop_ok (Inv := BRoundsC K C P tbl S base T B hb st s)
    (fun k t h1 h2 I => roundC_ok h hC hS hSc hd hdF h1 h2 I) (fun t I => I) h.st1 I₀)
    fun t ⟨Ib, _, Ia⟩ syt => ?_)
  obtain ⟨jp, jr, qo⟩ := Ia h.st1
  rw [Int.pow_zero, Int.one_mul] at jr
  obtain hP := h.hamb.onP
  have hJ2 := h.J2
  obtain hw1 : 1 ≤ K.w := by have := h.w2; omega_using [this]
  -- Neither accumulator is `O`.
  obtain hA0 : zmul (hAccJ B K.w st K.J 0) P ≠ .infinity := by
    obtain ⟨-, hne, -⟩ := hamb_acc_ne (c := K.J - 2) hC hP h.hamb.dbl hS.nG hS.n0 hS.cop hS.odd h.st1 hw1 hJ2
      hS.bound h.st1 (by omega_using [hJ2]) B
    obtain e := zmul_add_ne_inf hC hP hne
    rwa [Int.add_assoc, ← hPre_succ, show K.J - 2 + 1 = K.J - 1 by omega_using [hJ2], Int.add_comm,
      Nat.zero_add, ← hAccJ_step h.st1] at e
  obtain hT0 : zmul (hAccT B K.w st K.J 0) P ≠ .infinity := by
    obtain ⟨-, hne, -⟩ := hamb_top_ne (nc := K.J) hC hP h.hamb.dbl hS.nG hS.n0 hS.cop hS.odd h.st1 hw1
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega_using [hJ2]))) hS.bound) h.st1 B
    obtain e := zmul_add_ne_inf hC hP hne
    rwa [Int.add_comm, Nat.zero_add, ← hAccT_step h.st1] at e
  refine WP.mono_syms (sumB_ok h hC hd Ib.inp (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _) jp jr qo.1 hA0 hT0)
    fun t' ⟨kt, ut, rt⟩ syt' _ => ⟨Ib.keep.trans (kt.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])),
      (Ib.unch.trans (ut.cover h.layout.loop_cover)).cover fun w hw => ⟨w, by
        simpa only [List.mem_append, or_self] using hw, Nat.le_refl _, Nat.le_refl _⟩, rt.1, ?_⟩
  rw [hHi_split (by omega_using [hJ2]), ← hC.add_zmul hP]
  exact rt.2

end

/-! ## The comb with the formulas inlined (`combCI`) -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl S : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

/-- The table with its scaled rows, kept where only the comb's slots change. -/
theorem tabFI_keep (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) {base T : Addr} {s t : State}
    {rs : List Reg} (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 4096⟩)
    (ht : TableMem s T (tableWords K C (tbl ++ S))) (keep : Rest rs s t)
    (mem : Unch base (lwA K A) s.mem t.mem) : TableMem t T (tableWords K C (tbl ++ S)) := by
  have hown := h.layout.wk.le
  have bounded := h.layout.bounded
  obtain hle := hA.le
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hle
  obtain ⟨lx, ly, lz⟩ := hle
  exact ht.of_frame (by rw [keep.rd, keep.wr]) (outside_frame
    (mem.outside (o := 0) (n := 4096) fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact bounded w hw
      · simp only [wA, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> exact ⟨Nat.zero_le _, by dsimp only; omega_using [lx, ly, lz, hown]⟩)
    (Nat.le_refl _)) (by simpa only [List.mem_singleton, forall_eq] using hdF)

/-- `A = 2 A` in place. -/
theorem dblAI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C) (ha3 : AM3 C)
    {s : State} {base T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s) {X : Point C}
    (hX : onCurve C X = true) (ja : JAt K C base s A X) :
    WP isa (fprog K.F (dblJMulT K.L.S A) K.u) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q ∧ PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧
      JAt K C base t A (Spec.Weierstrass.add X X) := by
  obtain oA := dbl_out K.L.S A
  refine WP.mono (fprogI_ok h hA iv _ [A.x, A.y, A.z]
    (fun op hop x hx => slA_W_A x (dbl_slots _ _ op hop x hx)) (fun x hx => slA_A x hx)
    (by simp [dblJMulT, readsOk, FOp.ins, FOp.out])
    (fun op hop => rcbW_A _ (oA op hop)) (fun x hx => ?_))
    fun t ⟨kt, ut, vt, ft⟩ => ⟨kt, ut,
      PV.of_words fun x hx => ft x (slA_Q h x hx) fun op hop => notOut oA (Q_notA hA hx) op hop,
      PV.of_words fun x hx => ft x (slA_R x hx) fun op hop => notOut oA (R_notA h hA hx) op hop, ?_⟩
  · obtain la := ja.1
    simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at la hx
    rcases hx with rfl | rfl | rfl
    exacts [la.1, la.2.1, la.2.2]
  · obtain vA : ∀ x ∈ [A.x, A.y, A.z], wordsVal t.mem base x K.L.M.n < C.p ∧
        tmv C K.L.M.n base t x = runOps (dblJMulT K.L.S A) (tmv C K.L.M.n base s) x := fun x hx =>
      vt x ((mem_validAfter _ _).mpr (.inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])))
    refine ⟨fun x hx => (vA x hx).1, ?_⟩
    rw [(vA _ (by simp)).2, (vA _ (by simp)).2, (vA _ (by simp)).2]
    exact InvJ.dbl' hC ha3 hX ja.2 (dbl_runA hA.dA _)

/-- Before comb `c` of round `i`: `BInvI`, but `R` holds the tops'
`[2^i (2 hAccT (i + 1))]P` (below round `st - 1`), and after round `i`'s top
comb `[2^i (2 hAccT (i + 1) + hDig (J - 1) i)]P`; and the table with its
scaled rows. -/
def BInvCI (K : TCombCfg) (C : Curve) (P : Point C) (tbl S : List (List (Nat × Nat))) (base T : Addr)
    (B hb st bAt : Nat) (A : Pt) (s₀ : State) (i c : Nat) (s : State) : Prop :=
  ABaseI K C tbl base T B hb st bAt A s₀ (TCombCfg.hctr c i) s ∧ TableMem s T (tableWords K C (tbl ++ S)) ∧
  ((1 ≤ c ∨ i + 1 < st) → JAt K C base s A
    (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min c (K.J - 1))) P)) ∧
  ((i + 1 < st ∨ c = K.J) → JAt K C base s K.L.R
    (zmul (2 ^ i * (2 * hAccT B K.w st K.J (i + 1)) +
      (if c = K.J then 2 ^ i * hDig B K.w st (K.J - 1) i else 0)) P)) ∧
  (1 ≤ c → QOk K C base s)

/-- The top comb: `R` is loaded with the entry in round `st - 1`, and else
the entry, `2^i` times the top comb's, added to it in place. -/
theorem topCI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C) (hS : HSafe C K.J K.w st)
    {w : State} {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hi : i < st) (iw : HCurveInputsI K C tbl base T B hb st bAt w)
    (gw : w.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr (K.J - 1) i))
    (qa : QAt K C base w (zmul (2 ^ i * hDig B K.w st (K.J - 1) i) P))
    (jr : i + 1 < st → JAt K C base w K.L.R (zmul (2 ^ i * (2 * hAccT B K.w st K.J (i + 1))) P)) :
    WP isa (.seq (.block (hIs (K.J - 1) (st - 1))) (.ite .eq (.block (copyPt K.L.M.n K.L.R K.Q))
      (fprog K.F (jmaddIP K.L.S K.L.R K.Q) K.u))) w
      fun a => Rest VG.Proof.Weierstrass.Arm.Mont.callClob w a ∧ Unch base (lwA K A) w.mem a.mem ∧
        PV K a.mem base A = PV K w.mem base A ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
        JAt K C base a K.L.R
          (zmul (2 ^ i * (2 * hAccT B K.w st K.J (i + 1)) + 2 ^ i * hDig B K.w st (K.J - 1) i) P) := by
  have hJ8 := h.J8
  have hs10 := h.st10
  obtain hP := h.hamb.onP
  refine WP.seq (WP.mono_syms (hIs_ok h.encRound h.encLast (by unfold TCombCfg.hctr; omega_using [hJ8, hs10, hi])
    (by unfold TCombCfg.hctr; omega_using [hJ8, hs10, hi]) gw) fun w₂ ⟨z₂, k₂⟩ sy₂ => ?_)
  obtain m₂ : w₂.mem = w.mem := k₂.mem
  obtain iw₂ := keepA h hA iw hd k₂.keep (by decide) (by rw [m₂]; exact Unch.refl _ _ _) sy₂
  obtain e₂ : ∀ p, PV K w₂.mem base p = PV K w.mem base p := fun p => by rw [m₂]
  obtain back : ∀ a : State, Rest VG.Proof.Weierstrass.Arm.Mont.callClob w₂ a → Unch base (lwA K A) w₂.mem a.mem →
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob w a ∧ Unch base (lwA K A) w.mem a.mem := fun a ka ua =>
    ⟨(k₂.keep.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob])).trans ka,
      by rw [← m₂]; exact ua⟩
  by_cases hl : i = st - 1
  · apply WP.ite true (by change some w₂.z = some true; rw [z₂, decide_eq_true (by rw [hl])])
    · intro _
      obtain ⟨rxy, rxz, ryz⟩ := h.layout.lad.rne
      refine WP.mono (copyI_ok h hA iw₂.scr (o := K.L.R) (a := K.Q) slA_R (slA_Q h) ⟨rxy, rxz, ryz⟩ (R_ne_Q hA))
        fun a ⟨ka, oa, ca, kp⟩ =>
        ⟨(back a (ka.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob]))
            ((Outs.unch oa).mono fun w hw => List.mem_append_left _ (List.mem_append_left _ (mem_ladW_R w hw)))).1,
          (back a (ka.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob]))
            ((Outs.unch oa).mono fun w hw => List.mem_append_left _ (List.mem_append_left _ (mem_ladW_R w hw)))).2,
          (PV.of_words fun x hx => kp x (slA_A x hx) fun hr =>
            A_ne_lad h hA hx (R_lad hr) rfl).trans (e₂ _),
          (PV.of_words fun x hx => kp x (slA_Q h x hx) fun hr => R_ne_Q hA x hr x hx rfl).trans (e₂ _), ?_⟩
      rw [show i + 1 = st by omega_using [hl, hi], hAccT_top, Int.mul_zero, Int.mul_zero, Int.zero_add]
      exact (qa.congr (e₂ _)).jat.congr ca
    · intro e; cases e
  · apply WP.ite false (by
      change some w₂.z = some false
      rw [z₂, decide_eq_false fun e => hl (by unfold TCombCfg.hctr at e; omega_using [e, hJ8])])
    · intro e; cases e
    · intro _
      have hi1 : i + 1 < st := by omega_using [hl, hi]
      have hJ2 := h.J2
      obtain ⟨hne, -, hT0⟩ := hamb_topC_ne hC hP h.hamb.dbl hS.nG hS.n0 hS.cop hS.odd (t := K.w) (s := st)
        (nc := K.J) h.st1 (by have := h.w2; omega_using [this])
        (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
          rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega_using [hJ2]))) hS.bound) hi B
      refine WP.mono (jmaddRI_ok h hA hC hS.am3 iw₂ (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
        ((jr hi1).congr (e₂ _)) (qa.congr (e₂ _)) (hT0 hi1) hne)
        fun a ⟨ka, ua, qa', pa, ra⟩ =>
        ⟨(back a ka ua).1, (back a ka ua).2, pa.trans (e₂ _), qa'.trans (e₂ _), ?_⟩
      rw [← hC.add_zmul hP]; exact ra

/-- Comb `c` of round `i`: its row, its entry, then the branch, then the
counter. -/
theorem stepCI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C) (hS : HSafe C K.J K.w st)
    (hSc : HambS C P K.J K.w st S) {s₀ s : State} {base T : Addr} {B i c : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 4096⟩)
    (hi : i < st) (hc : c < K.J) (I : BInvCI K C P tbl S base T B hb st bAt A s₀ i c s) :
    WP isa (K.stepCI hb st A) s fun t =>
      BInvCI K C P tbl S base T B hb st bAt A s₀ i (c + 1) t ∧ t.z = decide (c + 1 = K.J) := by
  apply WP.of_syms
  unfold TCombCfg.stepCI
  obtain ⟨Ib, IF, Ip, Ir, -⟩ := I
  have hJ8 := h.J8
  have hJ2 := h.J2
  have hs10 := h.st10
  obtain hc8 : c < 256 := by omega_using [hc, hJ8]
  obtain hi10 : i < 1024 := by omega_using [hi, hs10]
  obtain hw1 : 1 ≤ K.w := by have := h.w2; omega_using [this]
  -- The row.
  refine WP.seq (WP.mono_syms (hrow_ok K hc8 (by omega_using [hJ8]) hi10 h.encLast Ib.r11)
    fun u ⟨g6, ku⟩ syu => ?_)
  obtain mu : u.mem = s.mem := ku.mem
  obtain Uu : Unch base (lwA K A) s.mem u.mem := by rw [mu]; exact Unch.refl _ _ _
  obtain Ibu := Ib.next h hA hd (ku.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])) Uu
    (by rw [ku.keep.gpr .r11 (by decide)]; exact Ib.r11) syu
  obtain IFu := tabFI_keep h hA hdF IF ku.keep Uu
  obtain eu : ∀ p, PV K u.mem base p = PV K s.mem base p := fun p => by rw [mu]
  obtain ⟨hFl, hFr⟩ := lenF h.hamb hSc
  -- The entry.
  refine WP.seq (WP.mono_syms (hentryFR_ok K h hC Ibu.inp hi hc Ibu.r11 hd IFu hFl hFr
    (j := if c = K.J - 1 then K.J - 1 + i else c) (by split <;> omega_using [hc, hi]) hdF
    (by rw [g6, row_mul])
    (D := if c = K.J - 1 then 2 ^ i * hDig B K.w st (K.J - 1) i else hDig B K.w st c i) (by
      by_cases ht : c = K.J - 1
      · simp only [ht, ↓reduceIte]; exact hDig_topF h.hamb hSc hw1 (by omega_using [hJ2]) hi B
      · simp only [ht, ↓reduceIte]; exact hDig_ptF (S := S) h.hamb hw1 hc B i))
    fun v ⟨kv, ov, rv, lv, pv, zv⟩ syv => ?_)
  obtain gv : v.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kv.gpr .r11 (by decide), Ibu.r11]
  obtain iv := keepA h hA Ibu.inp hd kv (by decide) (unch_lwA_of ov) syv
  obtain erv : PV K v.mem base K.L.R = PV K s.mem base K.L.R := (PV.of_words rv).trans (eu _)
  obtain eav : PV K v.mem base A = PV K s.mem base A := (PV.of_words fun x hx => by
    obtain hle := hA.le x hx
    have own := h.layout.wk.le
    have nw := Ibu.inp.scr.nowrap
    exact ov.wordsVal (hA.wx x hx) (by omega_using [hle, own, nw])).trans (eu _)
  refine WP.seq (WP.mono_syms (hcIs_ok hc8 (by omega_using [hJ8]) h.encLast gv) fun w ⟨zw, kw⟩ syw => ?_)
  obtain mw : w.mem = v.mem := kw.mem
  obtain iw := keepA h hA iv hd kw.keep (by decide) (by rw [mw]; exact Unch.refl _ _ _) syw
  obtain gw : w.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kw.keep.gpr .r11 (by decide), gv]
  obtain ewv : ∀ p, PV K w.mem base p = PV K v.mem base p := fun p => by rw [mw]
  obtain qw : QAt K C base w (zmul (if c = K.J - 1 then 2 ^ i * hDig B K.w st (K.J - 1) i
      else hDig B K.w st c i) P) :=
    QAt.congr (s := v) (ewv _) ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  obtain branch : WP isa (.ite .eq
      (.seq (.block (hIs (K.J - 1) (st - 1))) (.ite .eq (.block (copyPt K.L.M.n K.L.R K.Q))
        (fprog K.F (jmaddIP K.L.S K.L.R K.Q) K.u)))
      (.seq (.block (hIs 0 (st - 1))) (.ite .eq (.block (copyPt K.L.M.n A K.Q))
        (fprog K.F (jmaddIP K.L.S A K.Q) K.u)))) w fun a =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob w a ∧ Unch base (lwA K A) w.mem a.mem ∧
      PV K a.mem base K.Q = PV K w.mem base K.Q ∧
      ((1 ≤ c + 1 ∨ i + 1 < st) → JAt K C base a A
        (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min (c + 1) (K.J - 1))) P)) ∧
      ((i + 1 < st ∨ c + 1 = K.J) → JAt K C base a K.L.R
        (zmul (2 ^ i * (2 * hAccT B K.w st K.J (i + 1)) +
          (if c + 1 = K.J then 2 ^ i * hDig B K.w st (K.J - 1) i else 0)) P)) := by
    by_cases ht : c = K.J - 1
    · apply WP.ite true (by change some w.z = some true; rw [zw, decide_eq_true ht])
      · intro _
        simp only [ht, ↓reduceIte] at qw
        rw [ht] at gw
        refine WP.mono (topCI_ok h hA hC hS hd hi iw gw qw fun hi1 => ?_) fun a ⟨ka, ua, pa, qa, ra⟩ =>
          ⟨ka, ua, qa, fun _ => ?_, fun _ => ?_⟩
        · obtain j := Ir (.inl hi1)
          rw [ite_eq_right (by omega_using [ht, hJ2]), Int.add_zero] at j
          exact j.congr ((ewv _).trans erv)
        · obtain j := Ip (.inl (by omega_using [ht, hJ2]))
          rw [show min (c + 1) (K.J - 1) = min c (K.J - 1) by omega_using [ht, hJ2]]
          exact j.congr (pa.trans ((ewv _).trans eav))
        · rw [ite_eq_left (by omega_using [ht, hJ2])]
          exact ra
      · intro e; cases e
    · apply WP.ite false (by change some w.z = some false; rw [zw, decide_eq_false ht])
      · intro e; cases e
      · intro _
        simp only [ht, ↓reduceIte] at qw
        refine WP.mono (lowBI_ok h hA hC hS hd hi (by omega_using [ht, hc]) iw gw qw fun hg => ?_)
          fun a ⟨ka, ua, ra, qa, pa⟩ => ⟨ka, ua, qa, fun _ => ?_, fun hg => ?_⟩
        · obtain j := Ip hg
          rw [show min c (K.J - 1) = c by omega_using [ht, hc]] at j
          exact j.congr ((ewv _).trans eav)
        · rw [show min (c + 1) (K.J - 1) = c + 1 by omega_using [ht, hc]]; exact pa
        · obtain hi1 : i + 1 < st := hg.resolve_right (by omega_using [ht, hc])
          obtain j := Ir (.inl hi1)
          rw [ite_eq_right (by omega_using [hc])] at j
          rw [ite_eq_right (by omega_using [ht, hc])]
          exact j.congr (ra.trans ((ewv _).trans erv))
  refine WP.seq (WP.mono_syms branch fun a ⟨ka, ua, qa, pa, ra⟩ sya => ?_)
  obtain ga : a.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [ka.gpr .r11 (by decide), gw]
  refine WP.mono_syms (incr_ok hc hJ8 hi10 h.encJ ga) fun t ⟨gt, zt, kt⟩ syt _ => ?_
  obtain kut : Rest powClob u t :=
    (kv.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob, VG.Proof.Mont.Arm.clob])).trans
      ((kw.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
      ((ka.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob, VG.Proof.Mont.Arm.clob])).trans
      (kt.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))))
  obtain uut : Unch base (lwA K A) u.mem t.mem := by
    rw [kt.mem]
    exact unch_lwA (unch_lwA_of ov) (by rw [← mw]; exact ua)
  refine ⟨⟨Ibu.next h hA hd kut uut gt (by rw [syt, sya, syw, syv]), tabFI_keep h hA hdF IFu kut uut, ?_, ?_, ?_⟩,
    zt⟩
  · intro g; exact (pa g).congr (by rw [kt.mem])
  · intro g; exact (ra g).congr (by rw [kt.mem])
  · intro _; exact (qw.1.congr qa).congr (by rw [kt.mem])

/-- A round's combs from the first up. -/
theorem stepLoopCI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C)
    (hS : HSafe C K.J K.w st) (hSc : HambS C P K.J K.w st S) {s₀ s : State} {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 4096⟩)
    (hi : i < st) (I : BInvCI K C P tbl S base T B hb st bAt A s₀ i 0 s) :
    WP isa (.loop (K.stepCI hb st A) .ne) s fun t => BInvCI K C P tbl S base T B hb st bAt A s₀ i K.J t := by
  have hJ2 := h.J2
  refine countLoop_ok (Inv := fun j t => BInvCI K C P tbl S base T B hb st bAt A s₀ i (K.J - j) t)
    (n := K.J) (fun j t h1 h2 L => ?_) (fun t L => by rw [Nat.sub_zero] at L; exact L) (by omega_using [hJ2])
    (by rw [Nat.sub_self]; exact I)
  refine WP.mono (stepCI_ok h hA hC hS hSc (c := K.J - j) hd hdF hi (by omega_using [h1, h2]) L)
    fun t' ⟨I', z'⟩ => ⟨?_, ?_⟩
  · rw [show K.J - (j - 1) = K.J - j + 1 by omega_using [h1, h2]]; exact I'
  · rw [z']; exact decide_eq_decide.mpr ⟨fun e => by omega_using [e, h1, h2], fun e => by omega_using [e, h1, h2]⟩

/-- Before round `k - 1` (`r11 = 2²² k`): below round `st - 1`, `A` holds
`[hAccJ k]P`, `R` `[2^k hAccT k]P`, and `Q` an affine entry; and the table
with its scaled rows. -/
def BRoundsCI (K : TCombCfg) (C : Curve) (P : Point C) (tbl S : List (List (Nat × Nat))) (base T : Addr)
    (B hb st bAt : Nat) (A : Pt) (s₀ : State) (k : Nat) (s : State) : Prop :=
  ABaseI K C tbl base T B hb st bAt A s₀ (TCombCfg.hctr 0 k) s ∧ TableMem s T (tableWords K C (tbl ++ S)) ∧
  (k < st → JAt K C base s A (zmul (hAccJ B K.w st K.J k) P) ∧
    JAt K C base s K.L.R (zmul (2 ^ k * hAccT B K.w st K.J k) P) ∧ QOk K C base s)

/-- Round `k - 1`: `A` doubled (below round `st - 1`), its combs, and the
counter. -/
theorem roundCI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C)
    (hS : HSafe C K.J K.w st) (hSc : HambS C P K.J K.w st S) {s₀ : State} {base T : Addr} {B k : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 4096⟩)
    (h1 : 1 ≤ k) (h2 : k ≤ st) {s : State} (I : BRoundsCI K C P tbl S base T B hb st bAt A s₀ k s) :
    WP isa (K.roundCI hb st A) s fun t =>
      BRoundsCI K C P tbl S base T B hb st bAt A s₀ (k - 1) t ∧ t.z = decide (k - 1 = 0) := by
  apply WP.of_syms
  unfold TCombCfg.roundCI
  obtain ⟨Ib, IF, Ia⟩ := I
  have hJ2 := h.J2
  obtain hP := h.hamb.onP
  obtain g : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr 0 (k - 1 + 1)) := by
    rw [Nat.sub_add_cancel h1]; exact Ib.r11
  obtain e2 : ∀ x : Int, 2 ^ (k - 1) * (2 * x) = 2 ^ k * x := fun x => by
    rw [show (2 : Int) ^ k = 2 ^ (k - 1) * 2 by rw [← Int.pow_succ]; congr 1; omega_using [h1]]; grind
  refine WP.seq (WP.mono_syms (startA_ok (i := k - 1) (by omega_using [h1, h2]) h.st10 h.encRound g)
    fun u ⟨gu, zu, ku⟩ syu => ?_)
  obtain mu : u.mem = s.mem := ku.mem
  obtain Uu : Unch base (lwA K A) s.mem u.mem := by rw [mu]; exact Unch.refl _ _ _
  obtain eu : ∀ p, PV K u.mem base p = PV K s.mem base p := fun p => by rw [mu]
  obtain Ibu := Ib.next h hA hd (ku.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])) Uu gu syu
  obtain IFu := tabFI_keep h hA hdF IF ku.keep Uu
  obtain hI0 : WP isa (.ite .eq (.block []) (fprog K.F (dblJMulT K.L.S A) K.u)) u
      fun v => v.syms = u.syms → BInvCI K C P tbl S base T B hb st bAt A s₀ (k - 1) 0 v := by
    by_cases hl : k - 1 = st - 1
    · apply WP.ite true (by change some u.z = some true; rw [zu, decide_eq_true hl])
      · intro _
        exact WP.block_nil fun _ => ⟨Ibu, IFu, fun g => absurd g (by omega_using [hl, h1, h2]),
          fun g => absurd g (by omega_using [hl, h1, h2, hJ2]), fun g => absurd g (by decide)⟩
      · intro e; cases e
    · apply WP.ite false (by change some u.z = some false; rw [zu, decide_eq_false hl])
      · intro e; cases e
      · intro _
        have hk : k < st := by omega_using [hl, h1, h2]
        obtain ⟨ja, jr, -⟩ := Ia hk
        refine WP.mono_syms (dblAI_ok h hA hC hS.am3 Ibu.inp (hC.onCurve_zmul hP _) (ja.congr (eu _)))
          fun v ⟨kv, uv, _, rv, pv⟩ syv _ =>
            ⟨Ibu.next h hA hd (kv.mono clob_powClob) uv
              (by rw [kv.gpr .r11 (by decide), gu]) syv, tabFI_keep h hA hdF IFu kv uv, fun _ => ?_, fun _ => ?_,
              fun g => absurd g (by decide)⟩
        · rw [show 2 * hAccJ B K.w st K.J (k - 1 + 1) + hPre B K.w st (k - 1) (min 0 (K.J - 1)) =
              hAccJ B K.w st K.J k + hAccJ B K.w st K.J k by
            rw [Nat.sub_add_cancel h1, Nat.zero_min, show hPre B K.w st (k - 1) 0 = 0 by simp [hPre, isum]]
            omega_using [], ← hC.add_zmul hP]
          exact pv
        · rw [ite_eq_right (by omega_using [hJ2]), Int.add_zero, Nat.sub_add_cancel h1, e2]
          exact (jr.congr (eu _)).congr rv
  refine WP.seq (WP.mono_syms hI0 fun v Iv syv => ?_)
  refine WP.seq (WP.mono_syms (stepLoopCI_ok h hA hC hS hSc hd hdF (by omega_using [h1, h2]) (Iv syv))
    fun w Iw _ => ?_)
  obtain ⟨Iwb, IwF, Iwp, Iwr, Iwq⟩ := Iw
  refine WP.mono_syms (endA_ok (i := k - 1) (by have := h.st10; omega_using [h1, h2, this]) h.encJ Iwb.r11)
    fun t ⟨gt, zt, kt⟩ syt _ => ⟨⟨Iwb.next h hA hd (kt.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))
      (by rw [kt.mem]; exact Unch.refl _ _ _) gt syt,
      tabFI_keep h hA hdF IwF kt.keep (by rw [kt.mem]; exact Unch.refl _ _ _), fun _ => ⟨?_, ?_, ?_⟩⟩, zt⟩
  · obtain j := Iwp (.inl (by omega_using [hJ2]))
    rw [show 2 * hAccJ B K.w st K.J (k - 1 + 1) + hPre B K.w st (k - 1) (min K.J (K.J - 1)) =
      hAccJ B K.w st K.J (k - 1) by
        rw [hAccJ_step (by omega_using [h1, h2] : k - 1 < st), show min K.J (K.J - 1) = K.J - 1 by
          omega_using [hJ2]]
        omega_using []] at j
    exact j.congr (by rw [kt.mem])
  · obtain j := Iwr (.inr rfl)
    rw [ite_eq_left rfl, show 2 ^ (k - 1) * (2 * hAccT B K.w st K.J (k - 1 + 1)) +
        2 ^ (k - 1) * hDig B K.w st (K.J - 1) (k - 1) = 2 ^ (k - 1) * hAccT B K.w st K.J (k - 1) by
        rw [hAccT_step (by omega_using [h1, h2] : k - 1 < st)]; grind] at j
    exact j.congr (by rw [kt.mem])
  · exact (Iwq (by omega_using [hJ2])).congr (by rw [kt.mem])

end

/-- `combBI_ok` with the top combs undoubled: `R = [hHi 0]P` from the
`w st J` bits of `B` at `hb`, with the table `tbl ++ S`. -/
theorem combCI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl S : List (List (Nat × Nat))} {st hb bAt : Nat}
    {A : Pt} (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C) (hS : HSafe C K.J K.w st)
    (hSc : HambS C P K.J K.w st S)
    (encTop : encodable (BitVec.ofNat 32 (4194304 * st)) = true) {s : State} {base T : Addr} {B : Nat}
    (hs : Scr s base 4096) (hf : Far s base 8192) (hM : ModOkW K.L.M 4096 C.p s.mem base)
    (ht : TableMem s T (tableWords K C (tbl ++ S))) (sym : State.addr (s.syms K.tsym) = T)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 4096⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p) :
    WP isa (K.combCI hb st (CombForm.ofA C.p C.a) bAt bm A) s fun t =>
      Rest powClob s t ∧ Unch base ((bAt, 8 * K.L.M.n) :: lwA K A) s.mem t.mem ∧
      ModOkW K.L.M 4096 C.p t.mem base ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (zmul (hHi B K.w st K.J 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combCI
  have hown := h.layout.wk.le
  have nowrap := hs.nowrap
  have hlo := h.bitsLow
  have hend := h.bitsEnd
  obtain hbL := h.bLe
  obtain ⟨lo, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨-, -, -, -, -, -, -, z, a, -⟩ := lo
  rw [tableWords_append] at ht hdF
  obtain htT := tableMem_prefix ht
  obtain hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩ :=
    hdF.sub_left (Region.sub_prefix (by rw [List.length_append]; omega_using []))
  rw [← tableWords_append] at ht hdF
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt h.modulus.m_lt)
  -- For `a = -3`, `b` to `bAt`; `r11 = 2²² st`.
  obtain setup : WP isa (.block (K.formSetupI (CombForm.ofA C.p C.a) bAt bm ++
      [.mov .r11 (.imm (BitVec.ofNat 32 (4194304 * st)))])) s fun u' =>
      Rest [.r4, .r11] s u' ∧ Outside base bAt (8 * K.L.M.n) s.mem u'.mem ∧
      (CombForm.ofA C.p C.a = .m3 → wordsVal u'.mem base bAt K.L.M.n = bm) ∧
      (CombForm.ofA C.p C.a ≠ .m3 → u'.mem = s.mem) ∧
      u'.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr 0 st) :=
    VG.Proof.X25519.Arm.WP.append (formSetupI_ok K hs _ (by omega_using [hbL, hown]) bmlt)
      fun u ⟨ku, ob, bv, bm'⟩ =>
    wp_mov (op2_imm encTop) fun u' uu => WP.block_nil
      ⟨(ku.mono (by simp)).trans (uu.rest (by simp)),
        by rw [uu.mem]; exact ob,
        fun e => by rw [uu.mem]; exact bv e,
        fun e => by rw [uu.mem]; exact bm' e,
        by rw [uu.gpr, TCombCfg.hctr, Nat.zero_add]⟩
  refine WP.seq (WP.mono_syms setup fun u' ⟨ku', ob, bv, bm', gu'⟩ syu' => ?_)
  obtain ou' : Unch base [(bAt, 8 * K.L.M.n)] s.mem u'.mem := ob.unch
  obtain apB : ∀ x, (bAt + 8 * K.L.M.n ≤ x ∨ x + 8 * K.L.M.n ≤ bAt) →
      ∀ w ∈ [(bAt, 8 * K.L.M.n)], x + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x := by
    intro x hx w hw'
    rw [List.mem_singleton] at hw'
    subst hw'
    exact hx.symm
  obtain frame : Frame [⟨base, 4096⟩] s.mem u'.mem := outside_frame
    (ou'.outside (o := 0) (n := 4096) (fun w hw' => by
      rw [List.mem_singleton] at hw'; subst hw'; dsimp only; omega_using [hbL, hown])) (Nat.le_refl _)
  obtain iu : HCurveInputsI K C tbl base T B hb st bAt u' := by
    refine ⟨hs.of_rest ku' (by decide), hf.of_rest ku',
      ⟨hM.n0, hM.mo, hM.tmp, hM.sep, by
        rw [ou'.wordsVal (apB _ h.bMo) (by have := hM.mo; omega_using [this, nowrap])]; exact hM.val,
        hM.inv, hM.red⟩,
      htT.of_frame (by rw [ku'.rd, ku'.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd),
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
  obtain I₀ : BRoundsCI K C P tbl S base T B hb st bAt A u' st u' :=
    ⟨⟨iu, gu', Rest.refl _ _, Unch.refl _ _ _⟩,
      ht.of_frame (by rw [ku'.rd, ku'.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hdF),
      fun g => absurd g (Nat.lt_irrefl _)⟩
  refine WP.seq (WP.mono_syms (countLoop_ok (Inv := BRoundsCI K C P tbl S base T B hb st bAt A u')
    (fun k t h1 h2 I => roundCI_ok h hA hC hS hSc hd hdF h1 h2 I) (fun t I => I) h.st1 I₀)
    fun t ⟨Ib, _, Ia⟩ syt => ?_)
  obtain ⟨ja, jr, -⟩ := Ia h.st1
  rw [Int.pow_zero, Int.one_mul] at jr
  obtain hP := h.hamb.onP
  have hJ2 := h.J2
  obtain hw1 : 1 ≤ K.w := by have := h.w2; omega_using [this]
  -- Neither accumulator is `O`.
  obtain hA0 : zmul (hAccJ B K.w st K.J 0) P ≠ .infinity := by
    obtain ⟨-, hne, -⟩ := hamb_acc_ne (t := K.w) (s := st) (nc := K.J) (i := 0) (c := K.J - 2) hC hP
      h.hamb.dbl hS.nG hS.n0 hS.cop hS.odd h.st1 hw1 hJ2 hS.bound h.st1 (by omega_using [hJ2]) B
    obtain e := zmul_add_ne_inf hC hP hne
    rwa [Int.add_assoc, ← hPre_succ, show K.J - 2 + 1 = K.J - 1 by omega_using [hJ2], Int.add_comm,
      ← hAccJ_step (r := 0) h.st1] at e
  obtain hT0 : zmul (hAccT B K.w st K.J 0) P ≠ .infinity := by
    obtain ⟨-, hne, -⟩ := hamb_top_ne (t := K.w) (s := st) (nc := K.J) (i := 0) hC hP h.hamb.dbl hS.nG hS.n0
      hS.cop hS.odd h.st1 hw1
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega_using [hJ2]))) hS.bound) h.st1 B
    obtain e := zmul_add_ne_inf hC hP hne
    rwa [Int.add_comm, ← hAccT_step (r := 0) h.st1] at e
  refine WP.mono_syms (sumI_ok h hA hC Ib.inp (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _) ja jr hA0 hT0)
    fun t' ⟨kt, ut, rt⟩ syt' _ => ⟨(ku'.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
      (Ib.keep.trans (kt.mono clob_powClob)),
      (ou'.trans (unch_lwA Ib.unch ut)).cover fun w hw' =>
        ⟨w, by simpa only [List.singleton_append] using hw', Nat.le_refl _, Nat.le_refl _⟩,
      (keepA h hA Ib.inp hd kt (by decide) ut (by rw [syt'])).mod, rt.1, ?_⟩
  rw [hHi_split (by omega_using [hJ2]), ← hC.add_zmul hP]
  exact rt.2

end VG.Proof.Weierstrass.Arm.TCombC
