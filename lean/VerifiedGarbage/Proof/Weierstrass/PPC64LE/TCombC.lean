module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombHC
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombAI
public import VerifiedGarbage.Proof.Weierstrass.HambCheckS
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Pow
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Mont.PPC64LE.Row
import VerifiedGarbage.Proof.Weierstrass.Env

/-!
# Hamburg's signed comb with the top combs undoubled, on PPC64LE

`combC` and `combCI` (`Impl/Weierstrass/PPC64LE/TCombHC.lean`): `TCombA.lean`'s
`combB` and `TCombAI.lean`'s `combBI`, but the tops' accumulator `T` is never
doubled. Round `i`'s top entry, `2^i` times comb `J - 1`'s, is read from
row `J - 1 + i` of the table `tbl ++ S`, whose rows past the combs' are the
scaled rows `S` (`HambS`), through the row in `r12` (`hentryR_ok`,
`hentryFR_ok`); `T` holds `[2^i (2 hAccT (i + 1))]P` before round `i`'s top
comb, which the doublings of `combB` make `[2 hAccT (i + 1)]P`, and both end
with `[hAccT 0]P`. The incomplete additions into `T` are exact as `combB`'s
are, scaled by `2^i` (`hamb_topC_ne`, `Proof/Weierstrass/HambSafe.lean`).
-/

-- separate module: the comb with the top combs undoubled, which only the signatures' generators use.

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE.TCombC

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Point
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Point VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb
  VG.Proof.Weierstrass.PPC64LE.TCombH VG.Proof.Weierstrass.PPC64LE.TCombHI VG.Proof.Weierstrass.PPC64LE.TCombA
  VG.Proof.Weierstrass.PPC64LE.TCombAI
open VG.Impl.Weierstrass.Point (elemBytes ownAt aAt b3At oAt pAt qAt)
open VG.Impl.Weierstrass.PPC64LE.Mont (own)
open Spec.Weierstrass

/-! ## The signed entry of the row in `r12` -/

/-- `hentryER_ok` (round `i` from `r30 = i + 1`, `hb ≥ 1`) for the entry of row `j` of a table `F` (the row in `r12`),
whose signed point is `[D]P` (`hE`). -/
theorem hentryRI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl F : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : HConfigIR K C st hb bAt) (hC : Law C) {s : State} {base T : Addr} {B i c j J' : Nat}
    (inp : HCurveInputsI K C tbl base T B hb st bAt s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r31 = BitVec.ofNat 64 c) (g30 : s.gpr .r30 = BitVec.ofNat 64 (i + 1)) (hb1 : 1 ≤ hb)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (htF : TableMem s T (tableWords K C F)) (hFl : F.length = J') (hFr : ∀ j < J', (F.getD j []).length = K.H)
    (hj : j < J') (hJ' : J' < 2 ^ 32) (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C F).length⟩ ⟨base, 8192⟩)
    (gj : s.gpr .r12 = BitVec.ofNat 64 j)
    {D : Int} (hE : zmul D P = if hTop B K.w st c i then ptN C (combAt F j (hIdx B K.w st c i))
      else negPt (ptN C (combAt F j (hIdx B K.w st c i)))) :
    WP isa (K.hentryR30 hb st) s fun t =>
      Rk fnClob s t ∧ Unch base (ladWx K.L) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul D P) ∧ tmv C K.L.M.n base t K.Q.z = 1 := by
  unfold TCombCfg.hentryR30
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain hfit : C.p ≤ 2 ^ (64 * K.L.M.n) := Nat.le_of_lt h.modulus.m_lt
  obtain hn1 : 1 ≤ K.L.M.n := by
    refine Nat.pos_of_ne_zero fun e => ?_
    have := h.modulus.m_lt
    rw [e] at this
    have := h.odd
    omega_arith
  obtain ⟨hown, lo, hqy, hqz, qap, -, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo qap
  obtain ⟨⟨rx, -⟩, ⟨ry, -⟩, ⟨rz, -⟩, ⟨qx, hq4⟩, ⟨qy, -⟩, ⟨qz, -⟩, ⟨ng, -⟩, ⟨zr, hz4⟩, -, -⟩ := lo
  obtain ⟨qrx, qry, qrz, qzr, -⟩ := qap
  have nowrap := inp.wsr.nowrap
  have hbE := h.bitsEnd
  obtain hH15 : K.H + 1 ≤ 2 ^ 15 := by
    have := h.row
    have := Nat.le_mul_of_pos_left K.H (show 0 < 16 * K.L.M.n by omega_using [hn1])
    omega_arith
  refine WP.seq (WP.mono_syms (hdigitR_ok K inp.wsr.ws inp.wsr.at3 h.w2 h.w9 h.ws15 hi hc hbE hb1 gc g30 inp.bits)
    fun u ⟨gu, ku, mu⟩ syu => ?_)
  obtain iu : HCurveInputsI K C tbl base T B hb st bAt u :=
    h.keep inp hd (ku.rk (rs' := fnClob)) (by decide) (by rw [mu]; exact Unch.refl _ _ _) syu
  obtain hidx := hIdx_lt B K.w st c i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  obtain htFu : TableMem u T (tableWords K C F) :=
    ⟨htF.fit, by rw [ku.rd, ku.wr]; exact htF.readable, by rw [mu]; exact htF.words⟩
  refine WP.seq (WP.mono_syms (selectTableR_ok K (row := .r12) (by decide) (by decide)
    (a := hIdx B K.w st c i + 1) iu.wsr hq4 hz4
    (by omega_using [hown, qx, hqz, qz]) (by omega_using [hown, zr]) qzr
    (Nat.lt_of_lt_of_le h.one_lt hfit) iu.zero hn1 h.n18 hH15 h.row
    (by omega_using [hidx, hHd]) gu (by rw [ku.g]; exact gj) htFu iu.symbol hFl hFr hj hJ' hp hfit hdF)
    fun v ⟨xv, yv, zv, kv, ov⟩ syv => ?_)
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at xv yv zv
  obtain ov3 := unch_three ov.unch
  obtain ouv : Unch base (ladWx K.L) u.mem v.mem :=
    ov3.cover fun w hw => h.layout.entry_cover w (List.mem_append_right _ hw)
  obtain iv : HCurveInputsI K C tbl base T B hb st bAt v := h.keep iu hd kv (by decide) ouv syv
  obtain ylt : wordsVal v.mem base K.Q.y K.L.M.n < C.p := by rw [yv]; exact Nat.mod_lt _ hp
  obtain oldR : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z],
      wordsVal v.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain lowx : x + 8 * K.L.M.n ≤ own K.L.M.n := by rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    obtain qx' : x + 8 * K.L.M.n ≤ K.Q.x ∨ K.Q.x + 24 * K.L.M.n ≤ x := by
      rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    rw [ov.unch.wordsVal (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega_using [qx'])
      (by omega_using [hown, lowx]), mu]
  obtain ⟨mn, mo⟩ := h.layout.neg_own
  obtain an := h.bitsApart _ mn
  obtain ao := h.bitsApart _ mo
  dsimp only at an ao
  obtain mask : ∀ a, Rk fnClob v a → Unch base [(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] v.mem a.mem →
      WP isa (.block (K.hsignMaskR hb st)) a fun b =>
        b.gpr .r10 = (if hTop B K.w st c i = true then 0 else BitVec.allOnes 64) ∧ Kp [.r4, .r6, .r10] a b ∧
          b.mem = a.mem := by
    intro a ka ma
    obtain wa := iv.wsr.of_rk ka
    refine WP.mono (hsignMaskR_ok K wa.ws wa.at3 (by have := h.w2; omega_using [this]) h.ws15 hi hc
      hbE hb1 (by rw [ka.g, kv.g, ku.g]; exact gc) (by rw [ka.g, kv.g, ku.g]; exact g30) fun q hq => ?_)
      fun t ⟨v', k', m'⟩ => ⟨v', k'.mono (by decide), m'⟩
    rw [ma.byte (fun w hw' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        · rcases an with e | e
          · exact .inl (by omega_using [e, hq])
          · exact .inr (by omega_using [e])
        · rcases ao with e | e
          · exact .inl (by omega_using [e, hq])
          · exact .inr (by omega_using [e])) (by omega_using [hbE, hq]), iv.bits q hq]
  refine WP.mono (negateI_ok K (hTop B K.w st c i = true) h.layout iv.wsr h.fieldM h.fieldK h.modulus iv.zero ylt
    mask) fun t ⟨kt, ot, rt, xt, yt, zt⟩ => ?_
  refine ⟨((ku.rk (rs' := fnClob)).trans ((kv.mono (by decide)).trans kt)), ?_,
    fun x hx => (rt x hx).trans (oldR x hx), ?_, ?_, ?_⟩
  · have ou : Unch base (ladWx K.L) s.mem u.mem := by rw [mu]; exact Unch.refl _ _ _
    exact (ou.trans (ouv.trans (ot.cover fun w hw => h.layout.entry_cover w
      (List.mem_append_left _ hw)))).cover fun w hw' => ⟨w, by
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

/-! ## The row, and the table with its scaled rows -/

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

end VG.Proof.Weierstrass.PPC64LE.TCombC
