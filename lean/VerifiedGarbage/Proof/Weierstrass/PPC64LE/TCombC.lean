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

private theorem layH_lin {k : Nat} (hk3 : 3 ≤ k) (hk6 : k ≤ 6) :
    ownAt k + 64 + 6 * elemBytes k = own k ∧ own k + 64 * k = 4096 ∧ elemBytes k = 8 * k ∧
    b3At k + elemBytes k = ownAt k ∧ aAt k + elemBytes k = b3At k ∧
    qAt k + 3 * elemBytes k = aAt k ∧ pAt k + 3 * elemBytes k = qAt k ∧
    oAt k + 3 * elemBytes k = pAt k ∧ 1000 ≤ oAt k :=
  let ⟨a, b, c, d, e, f, g, h, i, _⟩ := lay_nums hk3 hk6
  ⟨a, b, c, d, e, f, g, h, i⟩

/-- `hentry_ok` for the entry of row `j` of a table `F` (the row in `r12`),
whose signed point is `[D]P` (`hE`). -/
theorem hentryR_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl F : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr} {B i c j J' : Nat}
    (inp : HCurveInputs K C tbl base T B hb st s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r31 = BitVec.ofNat 64 c)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (htF : TableMem s T (tableWords K C F)) (hFl : F.length = J') (hFr : ∀ j < J', (F.getD j []).length = K.H)
    (hj : j < J') (hJ' : J' < 2 ^ 32) (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C F).length⟩ ⟨base, 8192⟩)
    (gj : s.gpr .r12 = BitVec.ofNat 64 j)
    {D : Int} (hE : zmul D P = if hTop B K.w st c i then ptN C (combAt F j (hIdx B K.w st c i))
      else negPt (ptN C (combAt F j (hIdx B K.w st c i)))) :
    WP isa (K.hentryR hb st i) s fun t =>
      Rk fnClob s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul D P) ∧ tmv C K.L.M.n base t K.Q.z = 1 ∧
      (∀ x ∈ [K.P.x, K.P.y, K.P.z, K.O.x, K.O.y, K.O.z],
        wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) := by
  unfold TCombCfg.hentryR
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
  refine WP.seq (WP.mono_syms (hdigit_ok K inp.wsr.ws inp.wsr.at3 h.w2 h.w9 h.ws15 hi hc
    (by omega_using [hbE]) gc inp.bits) fun u ⟨gu, ku, mu⟩ syu => ?_)
  obtain iu : HCurveInputs K C tbl base T B hb st u :=
    h.keep inp hd (ku.rk (rs' := fnClob)) (by decide) (by rw [mu]; exact Unch.refl _ _ _) syu
  obtain hidx := hIdx_lt B K.w st c i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  obtain htFu : TableMem u T (tableWords K C F) :=
    ⟨htF.fit, by rw [ku.rd, ku.wr]; exact htF.readable, by rw [mu]; exact htF.words⟩
  refine WP.seq (WP.mono_syms (selectTableR_ok K (row := .r12) (by decide) (by decide)
    (a := hIdx B K.w st c i + 1) iu.wsr hq4 h.layout.al.1
    (by omega_using [hl, hqx]) (by omega_using [hl, zlo]) (.inl (by omega_using [hqx, zlo]))
    (Nat.lt_of_lt_of_le h.one_lt hfit) iu.zero
    (by have := h.layout.point.k3; omega_using [this]) (by have := h.layout.point.k6; omega_using [hl]) hH15 h.row
    (by omega_using [hidx, hHd]) gu (by rw [ku.g]; exact gj) htFu iu.symbol hFl hFr hj hJ' hp hfit hdF)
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
      WP isa (.block (K.hsignMask hb st i)) a fun b =>
        b.gpr .r10 = (if hTop B K.w st c i = true then 0 else BitVec.allOnes 64) ∧ Kp [.r4, .r6, .r10] a b ∧
          b.mem = a.mem := by
    intro a ka ma
    obtain wa := iv.wsr.of_rk ka
    refine WP.mono (hsignMask_ok K wa.ws wa.at3 (by have := h.w2; omega_using [this]) h.ws15 hi hc
      (by omega_using [hbE]) (by rw [ka.g, kv.g, ku.g]; exact gc) fun q hq => ?_)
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
      obtain ⟨-, -, he, -, -, -, hp, ho, -, -⟩ := lay_nums h.layout.point.k3 h.layout.point.k6
      simp only [TCombCfg.P, TCombCfg.O, ptAt, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega_using [he, hp, ho, hqx]
    rw [pt x hx, ov.wordsVal (.inl px) (by omega_using [hl, px, hqx, hqa, hown]), mu]


/-- `hentryI_ok` for the entry of row `j` of a table `F` (the row in `r12`),
whose signed point is `[D]P` (`hE`). -/
theorem hentryRI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl F : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : HConfigIR K C st hb bAt) (hC : Law C) {s : State} {base T : Addr} {B i c j J' : Nat}
    (inp : HCurveInputsI K C tbl base T B hb st bAt s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r31 = BitVec.ofNat 64 c)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (htF : TableMem s T (tableWords K C F)) (hFl : F.length = J') (hFr : ∀ j < J', (F.getD j []).length = K.H)
    (hj : j < J') (hJ' : J' < 2 ^ 32) (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C F).length⟩ ⟨base, 8192⟩)
    (gj : s.gpr .r12 = BitVec.ofNat 64 j)
    {D : Int} (hE : zmul D P = if hTop B K.w st c i then ptN C (combAt F j (hIdx B K.w st c i))
      else negPt (ptN C (combAt F j (hIdx B K.w st c i)))) :
    WP isa (K.hentryR hb st i) s fun t =>
      Rk fnClob s t ∧ Unch base (ladWx K.L) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul D P) ∧ tmv C K.L.M.n base t K.Q.z = 1 := by
  unfold TCombCfg.hentryR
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
  refine WP.seq (WP.mono_syms (hdigit_ok K inp.wsr.ws inp.wsr.at3 h.w2 h.w9 h.ws15 hi hc hbE gc inp.bits)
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
      WP isa (.block (K.hsignMask hb st i)) a fun b =>
        b.gpr .r10 = (if hTop B K.w st c i = true then 0 else BitVec.allOnes 64) ∧ Kp [.r4, .r6, .r10] a b ∧
          b.mem = a.mem := by
    intro a ka ma
    obtain wa := iv.wsr.of_rk ka
    refine WP.mono (hsignMask_ok K wa.ws wa.at3 (by have := h.w2; omega_using [this]) h.ws15 hi hc
      hbE (by rw [ka.g, kv.g, ku.g]; exact gc) fun q hq => ?_)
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

/-- `r12` is the row of comb `c = r31` in round `i`: `J - 1 + i` for the top
comb, else `c`. -/
theorem hrow_ok (K : TCombCfg) {s : State} {c i : Nat} (hc : c < 2 ^ 15) (hJ : K.J - 1 < 2 ^ 15)
    (hi : K.J - 1 + i < 2 ^ 15) (g : s.gpr .r31 = BitVec.ofNat 64 c) :
    WP isa (K.hrow i) s fun t =>
      t.gpr .r12 = BitVec.ofNat 64 (if c = K.J - 1 then K.J - 1 + i else c) ∧ Kp [.r6, .r12] s t ∧
        t.mem = s.mem := by
  unfold TCombCfg.hrow
  refine WP.seq (WP.mono (cIs_ok hJ g) fun u ⟨zu, ku, mu⟩ => ?_)
  obtain gu : u.gpr .r31 = BitVec.ofNat 64 c := by rw [ku.g, g]
  apply WP.ite (decide (c = K.J - 1)) (eval_zero_sub zu (by omega_using [hc]) (by omega_using [hJ]))
  · intro hd'
    obtain ht : c = K.J - 1 := of_decide_eq_true hd'
    refine wp_step (exec_li hi) (WP.block_nil ⟨?_, (ku.mono (by decide)).trans (Kp.write _ _ (by decide)), mu⟩)
    simp only [write_gpr, ht, ↓reduceIte]
  · intro hd'
    obtain ht : c ≠ K.J - 1 := of_decide_eq_false hd'
    refine wp_step (exec_addi (by decide) (by decide))
      (WP.block_nil ⟨?_, (ku.mono (by decide)).trans (Kp.write _ _ (by decide)), mu⟩)
    simp only [write_gpr, gu, ht, ↓reduceIte, BitVec.add_zero]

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
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 8192⟩)
    (ht : TableMem s T (tableWords K C (tbl ++ S))) (keep : Rk rs s t)
    (mem : Unch base (loopWrites K) s.mem t.mem) : TableMem t T (tableWords K C (tbl ++ S)) :=
  ht.unch (by rw [keep.rd, keep.wr]) mem (fun w hw => by have := h.layout.loop_bounded w hw; omega_using [this])
    hdF

/-- Before comb `c` of round `i`: `BInv`, but `O` holds the tops'
`[2^i (2 hAccT (i + 1))]P` (below round `st - 1`), and after round `i`'s top
comb `[2^i (2 hAccT (i + 1) + hDig (J - 1) i)]P`; and the table with its
scaled rows. -/
def BInvC (K : TCombCfg) (C : Curve) (P : Point C) (tbl S : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (i c : Nat) (s : State) : Prop :=
  ABase K C tbl base T B hb st s₀ s ∧ TableMem s T (tableWords K C (tbl ++ S)) ∧
  s.gpr .r31 = BitVec.ofNat 64 c ∧
  ((1 ≤ c ∨ i + 1 < st) → JAt K C base s K.P
    (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min c (K.J - 1))) P)) ∧
  ((i + 1 < st ∨ c = K.J) → JAt K C base s K.O
    (zmul (2 ^ i * (2 * hAccT B K.w st K.J (i + 1)) +
      (if c = K.J then 2 ^ i * hDig B K.w st (K.J - 1) i else 0)) P)) ∧
  (1 ≤ c → QOk K C base s)

/-- The top comb: `O` is loaded with the entry in round `st - 1`, and else
the entry, `2^i` times the top comb's, added to it in place. -/
theorem topC_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st) {w : State}
    {base T : Addr} {B i : Nat} (hi : i < st) (iw : HCurveInputs K C tbl base T B hb st w)
    (qa : QAt K C base w (zmul (2 ^ i * hDig B K.w st (K.J - 1) i) P)) (lp : PLt K C base w.mem K.P)
    (jo : i + 1 < st → JAt K C base w K.O (zmul (2 ^ i * (2 * hAccT B K.w st K.J (i + 1))) P)) :
    WP isa (if decide (i + 1 = st) then .block (copyPt K.L.M.n K.O K.Q)
      else opsCall K.F "jmadd_o" (jmaddIP sId oId qId)) w
      fun a => Rk fnClob w a ∧ Unch base (loopWrites K) w.mem a.mem ∧
        PV K a.mem base K.P = PV K w.mem base K.P ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
        JAt K C base a K.O
          (zmul (2 ^ i * (2 * hAccT B K.w st K.J (i + 1)) + 2 ^ i * hDig B K.w st (K.J - 1) i) P) := by
  obtain hP := h.hamb.onP
  by_cases hl : i + 1 = st
  · simp only [decide_eq_true hl, ↓reduceIte]
    refine WP.mono (copy4_ok h.layout iw.wsr .o .q) fun a ⟨ka, ua, ca⟩ =>
      ⟨ka.rk (by decide), ua, ca .p, ca .q, ?_⟩
    rw [hl, hAccT_top, Int.mul_zero, Int.mul_zero, Int.zero_add]
    exact qa.jat.congr (ca .o)
  · simp only [decide_eq_false hl, Bool.false_eq_true, ↓reduceIte]
    have hi1 : i + 1 < st := by omega_using [hl, hi]
    have hJ2 := h.J2
    obtain ⟨hne, -, hT0⟩ := hamb_topC_ne hC hP h.hamb.dbl hS.nG hS.n0 hS.cop hS.odd (t := K.w) (s := st)
      (nc := K.J) h.st1 (by have := h.w2; omega_using [this])
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega_using [hJ2]))) hS.bound) hi B
    refine WP.mono (jmaddO_ok h hC hS.am3 iw (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
      (jo hi1) lp qa (hT0 hi1) hne) fun a ⟨ka, ua, _, qa', pa, ra⟩ => ⟨ka, ua, pa, qa', ?_⟩
    rw [← hC.add_zmul hP]; exact ra

/-- Comb `c` of round `i`: its row, its entry, then the branch, then the counter. -/
theorem stepC_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st)
    (hSc : HambS C P K.J K.w st S) (hJst : K.J + st < 2 ^ 15) {s₀ s : State} {base T : Addr} {B i c : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 8192⟩)
    (hi : i < st) (hc : c < K.J) (I : BInvC K C P tbl S base T B hb st s₀ i c s) :
    WP isa (K.stepC hb st i (decide (i + 1 = st))) s fun t =>
      BInvC K C P tbl S base T B hb st s₀ i (c + 1) t ∧ t.gpr .r6 = BitVec.ofNat 64 (c + 1) - BitVec.ofNat 64 K.J := by
  apply WP.of_syms
  unfold TCombCfg.stepC
  obtain ⟨Ib, IF, Ig, Ip, Ir, -⟩ := I
  have hJ2 := h.J2
  have hJ15 := h.J15
  obtain hw1 : 1 ≤ K.w := by have := h.w2; omega_using [this]
  -- The row.
  refine WP.seq (WP.mono_syms (hrow_ok K (i := i) (by omega_using [hc, hJ15]) (by omega_using [hJ15])
    (by omega_using [hJst, hi]) Ig) fun u ⟨g12, ku, mu⟩ syu => ?_)
  obtain Uu : Unch base (loopWrites K) s.mem u.mem := by rw [mu]; exact Unch.refl _ _ _
  obtain iu := h.keep Ib.inp hd (ku.rk (rs' := fnClob)) (by decide) Uu syu
  obtain IFu := tabF_keep h hdF IF (ku.rk (rs' := fnClob)) Uu
  obtain gu : u.gpr .r31 = BitVec.ofNat 64 c := by rw [ku.g, Ig]
  obtain eu : ∀ p, PV K u.mem base p = PV K s.mem base p := fun p => by rw [mu]
  obtain ⟨hFl, hFr⟩ := lenF h.hamb hSc
  -- The entry.
  refine WP.seq (WP.mono_syms (hentryR_ok K h hC iu hi hc gu hd IFu hFl hFr
    (j := if c = K.J - 1 then K.J - 1 + i else c) (by split <;> omega_using [hc, hi]) (by omega_using [hJst])
    hdF g12
    (D := if c = K.J - 1 then 2 ^ i * hDig B K.w st (K.J - 1) i else hDig B K.w st c i) (by
      by_cases ht : c = K.J - 1
      · simp only [ht, ↓reduceIte]; exact hDig_topF h.hamb hSc hw1 (by omega_using [hJ2]) hi B
      · simp only [ht, ↓reduceIte]; exact hDig_ptF (S := S) h.hamb hw1 hc B i))
    fun v ⟨kv, ov, _, lv, pv, zv, pk⟩ syv => ?_)
  obtain gv : v.gpr .r31 = BitVec.ofNat 64 c := by rw [kv.g, gu]
  obtain iv := h.keep iu hd kv (by decide) ov syv
  obtain epv : PV K v.mem base K.P = PV K s.mem base K.P := (PV.of_words fun x hx => pk x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)).trans
    (eu _)
  obtain eov : PV K v.mem base K.O = PV K s.mem base K.O := (PV.of_words fun x hx => pk x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)).trans
    (eu _)
  refine WP.seq (WP.mono_syms (cIs_ok (v := K.J - 1) (by omega_using [hJ15]) gv) fun w ⟨zw, kw, mw⟩ syw => ?_)
  obtain iw := h.keep iv hd (kw.rk (rs' := fnClob)) (by decide) (by rw [mw]; exact Unch.refl _ _ _) syw
  obtain gw : w.gpr .r31 = BitVec.ofNat 64 c := by rw [kw.g, gv]
  obtain ewv : ∀ p, PV K w.mem base p = PV K v.mem base p := fun p => by rw [mw]
  obtain qw : QAt K C base w (zmul (if c = K.J - 1 then 2 ^ i * hDig B K.w st (K.J - 1) i
      else hDig B K.w st c i) P) :=
    QAt.congr (s := v) (ewv _) ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  obtain branch : WP isa (.ite (.zero .d .r6)
      (if decide (i + 1 = st) then .block (copyPt K.L.M.n K.O K.Q)
        else opsCall K.F "jmadd_o" (jmaddIP sId oId qId))
      (if decide (i + 1 = st) then
        .ite (.zero .d .r31) (.block (copyPt K.L.M.n K.P K.Q)) (opsCall K.F "jmadd" (jmaddIP sId pId qId))
        else opsCall K.F "jmadd" (jmaddIP sId pId qId))) w fun a =>
      Rk fnClob w a ∧ Unch base (loopWrites K) w.mem a.mem ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
      ((1 ≤ c + 1 ∨ i + 1 < st) → JAt K C base a K.P
        (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min (c + 1) (K.J - 1))) P)) ∧
      ((i + 1 < st ∨ c + 1 = K.J) → JAt K C base a K.O
        (zmul (2 ^ i * (2 * hAccT B K.w st K.J (i + 1)) +
          (if c + 1 = K.J then 2 ^ i * hDig B K.w st (K.J - 1) i else 0)) P)) := by
    apply WP.ite (decide (c = K.J - 1)) (eval_zero_sub zw (by omega_using [hc, hJ15]) (by omega_using [hJ15]))
    · intro hd'
      obtain ht : c = K.J - 1 := of_decide_eq_true hd'
      simp only [ht, ↓reduceIte] at qw
      obtain lpw : PLt K C base w.mem K.P :=
        (Ip (.inl (by omega_using [ht, hJ2]))).1.congr ((ewv _).trans epv)
      refine WP.mono (topC_ok h hC hS hi iw qw lpw fun hi1 => ?_) fun a ⟨ka, ua, pa, qa, ra⟩ =>
        ⟨ka, ua, qa, fun _ => ?_, fun _ => ?_⟩
      · obtain j := Ir (.inl hi1)
        rw [ite_eq_right (by omega_using [ht, hJ2]), Int.add_zero] at j
        exact j.congr ((ewv _).trans eov)
      · obtain j := Ip (.inl (by omega_using [ht, hJ2]))
        rw [show min (c + 1) (K.J - 1) = min c (K.J - 1) by omega_using [ht, hJ2]]
        exact j.congr (pa.trans ((ewv _).trans epv))
      · rw [ite_eq_left (by omega_using [ht, hJ2])]
        exact ra
    · intro hd'
      obtain ht : c ≠ K.J - 1 := of_decide_eq_false hd'
      simp only [ht, ↓reduceIte] at qw
      refine WP.mono (lowB_ok h hC hS hi (by omega_using [ht, hc]) iw gw qw fun hg => ?_)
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
  obtain ga : a.gpr .r31 = BitVec.ofNat 64 c := by rw [ka.g, gw]
  refine WP.mono_syms (cNext_ok hJ15 ga) fun t ⟨gt, zt, kt, mt⟩ syt _ => ?_
  obtain kst : Rk powClob s t := (ku.rk (by decide)).trans ((kv.mono (by decide)).trans ((kw.rk (by decide)).trans
    ((ka.mono (by decide)).trans (kt.rk (by decide)))))
  obtain ust : Unch base (loopWrites K) s.mem t.mem := by
    rw [mt, ← mu]
    exact unch_lw ov (by rw [← mw]; exact ua)
  refine ⟨⟨Ib.next h hd kst ust (by rw [syt, sya, syw, syv, syu]), tabF_keep h hdF IF kst ust, gt, ?_, ?_, ?_⟩, zt⟩
  · intro g; exact (pa g).congr (by rw [mt])
  · intro g; exact (ra g).congr (by rw [mt])
  · intro _; exact (qw.1.congr qa).congr (by rw [mt])

/-- A round's combs from the first up. -/
theorem stepLoopC_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st)
    (hSc : HambS C P K.J K.w st S) (hJst : K.J + st < 2 ^ 15) {s₀ s : State} {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 8192⟩)
    (hi : i < st) (I : BInvC K C P tbl S base T B hb st s₀ i 0 s) :
    WP isa (.loop (K.stepC hb st i (decide (i + 1 = st))) (.nonzero .d .r6)) s
      fun t => BInvC K C P tbl S base T B hb st s₀ i K.J t := by
  have hJ2 := h.J2
  exact upLoop_ok (Inv := BInvC K C P tbl S base T B hb st s₀ i)
    (fun c t hc L => stepC_ok h hC hS hSc hJst hd hdF hi hc L)
    (fun t L => L) (by omega_using [hJ2]) (by have := h.J15; omega_using [this]) I

/-- Before round `k - 1`: below round `st - 1`, `P` holds `[hAccJ k]P`, `O`
`[2^k hAccT k]P`, and `Q` an affine entry; and the table with its scaled
rows. -/
def BRoundsC (K : TCombCfg) (C : Curve) (P : Point C) (tbl S : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (k : Nat) (s : State) : Prop :=
  ABase K C tbl base T B hb st s₀ s ∧ TableMem s T (tableWords K C (tbl ++ S)) ∧
  (k < st → JAt K C base s K.P (zmul (hAccJ B K.w st K.J k) P) ∧
    JAt K C base s K.O (zmul (2 ^ k * hAccT B K.w st K.J k) P) ∧ QOk K C base s)

/-- Round `i`: `P` doubled (below round `st - 1`), then its combs. -/
theorem roundC_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st)
    (hSc : HambS C P K.J K.w st S) (hJst : K.J + st < 2 ^ 15) {s₀ : State} {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 8192⟩) (hi : i < st)
    {s : State} (I : BRoundsC K C P tbl S base T B hb st s₀ (i + 1) s) :
    WP isa (K.roundC hb st i) s fun t => BRoundsC K C P tbl S base T B hb st s₀ i t := by
  apply WP.of_syms
  unfold TCombCfg.roundC
  obtain ⟨Ib, IF, Ia⟩ := I
  have hJ2 := h.J2
  obtain hP := h.hamb.onP
  obtain e2 : ∀ x : Int, 2 ^ i * (2 * x) = 2 ^ (i + 1) * x := fun x => by rw [Int.pow_succ]; grind
  obtain hI0 : WP isa (if i + 1 = st then .block [] else opsCall K.F "jdbl" (dblJMulT sId pId)) s fun v =>
      v.syms = s.syms → ABase K C tbl base T B hb st s₀ v ∧ TableMem v T (tableWords K C (tbl ++ S)) ∧
        (i + 1 < st → JAt K C base v K.P (zmul (2 * hAccJ B K.w st K.J (i + 1)) P) ∧
          JAt K C base v K.O (zmul (2 ^ i * (2 * hAccT B K.w st K.J (i + 1))) P) ∧ QOk K C base v) := by
    by_cases hl : i + 1 = st
    · simp only [hl, ↓reduceIte]
      exact WP.block_nil fun _ => ⟨Ib, IF, fun g => absurd g (by omega_using [hl])⟩
    · simp only [hl, ↓reduceIte]
      have hk : i + 1 < st := by omega_using [hl, hi]
      obtain ⟨jp, jr, qo⟩ := Ia hk
      refine WP.mono_syms (dblP_ok h hC hS.am3 Ib.inp (hC.onCurve_zmul hP _) jp qo.1)
        fun v ⟨kv, uv, _, qv, ov, pv⟩ syv _ =>
          ⟨Ib.next h hd (kv.mono (by decide)) uv syv, tabF_keep h hdF IF kv uv, fun _ => ⟨?_, ?_, qo.congr qv⟩⟩
      · rw [show 2 * hAccJ B K.w st K.J (i + 1) = hAccJ B K.w st K.J (i + 1) + hAccJ B K.w st K.J (i + 1) by
          omega_using [], ← hC.add_zmul hP]
        exact pv
      · rw [e2]; exact jr.congr ov
  refine WP.seq (WP.mono_syms hI0 fun v Iv syv => ?_)
  obtain ⟨Ivb, IvF, Iva⟩ := Iv syv
  refine WP.seq (wp_step (exec_li (by decide)) (WP.block_nil ?_))
  generalize hu : v.write .r31 (BitVec.ofNat 64 0) = u
  obtain ku : Kp [.r31] v u := by rw [← hu]; exact Kp.write _ _ (by decide)
  obtain mu : u.mem = v.mem := by rw [← hu]; rfl
  obtain eu : ∀ p, PV K u.mem base p = PV K v.mem base p := fun p => by rw [mu]
  obtain Uu : Unch base (loopWrites K) v.mem u.mem := by rw [mu]; exact Unch.refl _ _ _
  obtain I0 : BInvC K C P tbl S base T B hb st s₀ i 0 u := by
    refine ⟨Ivb.next h hd (ku.rk (by decide)) Uu (by rw [← hu]; rfl),
      tabF_keep h hdF IvF (ku.rk (rs' := powClob)) Uu,
      by rw [← hu]; simp only [write_gpr, ite_true], fun g => ?_, fun g => ?_, fun g => absurd g (by decide)⟩
    · obtain hk : i + 1 < st := g.resolve_left (by decide)
      rw [Nat.zero_min, show hPre B K.w st i 0 = 0 by simp [hPre, isum], Int.add_zero]
      exact (Iva hk).1.congr (eu _)
    · obtain hk : i + 1 < st := g.resolve_right (by omega_using [hJ2])
      rw [ite_eq_right (by omega_using [hJ2]), Int.add_zero]
      exact (Iva hk).2.1.congr (eu _)
  refine WP.mono_syms (stepLoopC_ok h hC hS hSc hJst hd hdF hi I0) fun w Iw _ _ => ?_
  obtain ⟨Iwb, IwF, -, Iwp, Iwr, Iwq⟩ := Iw
  refine ⟨Iwb, IwF, fun _ => ⟨?_, ?_, Iwq (by omega_using [hJ2])⟩⟩
  · obtain j := Iwp (.inl (by omega_using [hJ2]))
    rw [show 2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min K.J (K.J - 1)) = hAccJ B K.w st K.J i by
        rw [hAccJ_step hi, show min K.J (K.J - 1) = K.J - 1 by omega_using [hJ2]]
        omega_using []] at j
    exact j
  · obtain j := Iwr (.inr rfl)
    rw [ite_eq_left rfl, show 2 ^ i * (2 * hAccT B K.w st K.J (i + 1)) + 2 ^ i * hDig B K.w st (K.J - 1) i =
        2 ^ i * hAccT B K.w st K.J i by rw [hAccT_step hi]; grind] at j
    exact j

/-- The rounds `k - 1` down to `0`. -/
theorem roundsC_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st)
    (hSc : HambS C P K.J K.w st S) (hJst : K.J + st < 2 ^ 15) {s₀ : State} {base T : Addr} {B : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 8192⟩) :
    ∀ k, k ≤ st → ∀ {s : State}, BRoundsC K C P tbl S base T B hb st s₀ k s →
      WP isa (K.roundsC hb st k) s fun t => BRoundsC K C P tbl S base T B hb st s₀ 0 t
  | 0, _, _, I => WP.block_nil I
  | k + 1, hk, _, I => by
    rw [TCombCfg.roundsC]
    exact WP.seq (WP.mono (roundC_ok h hC hS hSc hJst hd hdF (by omega_using [hk]) I) fun t It =>
      roundsC_ok h hC hS hSc hJst hd hdF k (by omega_using [hk]) It)

/-- `combB_ok` with the top combs undoubled, from the table with its scaled
rows `S`. -/
theorem combC_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl S : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st) (hSc : HambS C P K.J K.w st S)
    (hJst : K.J + st < 2 ^ 15) {s : State} {base T : Addr} {B : Nat}
    (hw : WsReg s base) (ht : TableMem s T (tableWords K C (tbl ++ S))) (sym : s.syms K.tsym = T)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p) :
    WP isa (K.combC hb st (CombForm.ofA C.p C.a) bm) s fun t =>
      Rk powClob s t ∧ Unch base (writes K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (zmul (hHi B K.w st K.J 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combC
  rw [tableWords_append] at ht hdF
  obtain htT := tableMem_prefix ht
  obtain hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩ :=
    hdF.sub_left (Region.sub_prefix (by rw [List.length_append]; omega_using []))
  rw [← tableWords_append] at ht hdF
  have hk3 := h.layout.point.k3
  have hk6 := h.layout.point.k6
  obtain ⟨h1, h2, he, hb3, ha, hq, hp, ho, h1000, -⟩ := lay_nums hk3 hk6
  have low := h.layout.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨-, -, -, zlo, -⟩ := low
  have nowrap := hw.nowrap
  have hbE := h.bitsEnd
  -- The set-up: `a` and `3b` (`b` for `a = -3`) to the point functions' slots.
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt h.modulus.m_lt)
  refine WP.seq (wp_append (WP.mono_syms (ladderSetup_ok hw h.layout.point) fun u₀ ⟨ku₀, ou₀, cp⟩ syu₀ => ?_))
  refine WP.mono_syms (formSetup_ok K h.layout (hw.of_kp ku₀) (CombForm.ofA C.p C.a) bmlt)
    fun u ⟨ku₁, ob, bv, bm'⟩ syu₁ => ?_
  obtain ku : Kp [.r4, .r11] s u := (ku₀.mono (by decide)).trans (ku₁.mono (by decide))
  obtain syu : u.syms = s.syms := by rw [syu₁, syu₀]
  obtain ou : Unch base (writes K) s.mem u.mem := by
    refine (ou₀.trans ob.unch).cover fun w hw' => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨_, by simp [writes], Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(oAt K.L.M.n, 4096 - oAt K.L.M.n), by simp [writes], by dsimp only; omega_using [hb3, ha, hq, hp, ho],
        by dsimp only; omega_using [h1, h2, he, hb3, ha, hq, hp, ho]⟩
  obtain ua : wordsVal u.mem base (aAt K.L.M.n) K.L.M.n = wordsVal s.mem base K.L.S.a K.L.M.n := by
    rw [ob.wordsVal (.inl (by omega_using [he, hb3, ha])) (by omega_using [h1, h2, he, hb3, ha, nowrap]), cp.2.2.2.1]
  obtain ub : wordsVal u.mem base (b3At K.L.M.n) K.L.M.n =
      (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p := by
    by_cases hf3 : CombForm.ofA C.p C.a = .m3
    · rw [bv hf3, hbm, hf3]; rfl
    · rw [bm' hf3, cp.2.2.2.2, coeffB, b3_neC hf3]
  obtain iu : HCurveInputs K C tbl base T B hb st u := by
    refine ⟨hw.of_kp ku, htT.unch (by rw [ku.rd, ku.wr]) ou (fun w hw' => by
        have := h.layout.bounded w hw'; omega_using [this]) hd, by rw [syu]; exact sym, ?_, ?_, ?_, ?_⟩
    · rw [ou.wordsVal (by
        intro r hr
        simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact h.layout.zeroApart _ (by simp)
        · exact h.layout.zeroApart _ (by simp)
        · exact h.layout.zeroApart _ (by simp)
        · exact (h.layout.negApart K.zero (by simp)).symm
        · exact .inl zlo) (by omega_using [h1, h2, he, hb3, ha, hq, hp, ho, zlo]), zero]
    · intro q hq'
      rw [ou.byte (fun w hw' => by
          rcases h.bitsApart w hw' with e | e
          · exact .inl (by omega_using [e, hq'])
          · exact .inr (by omega_using [e])) (by omega_using [hbE, hq']), bits q hq']
    · rw [ua]; exact coeffA
    · exact ub
  obtain I₀ : BRoundsC K C P tbl S base T B hb st s st u :=
    ⟨⟨iu, (ku.rk (by decide)), ou⟩, ht.unch (by rw [ku.rd, ku.wr]) ou (fun w hw' => by
        have := h.layout.bounded w hw'; omega_using [this]) hdF, fun g => absurd g (Nat.lt_irrefl _)⟩
  refine WP.seq (WP.mono_syms (roundsC_ok h hC hS hSc hJst hd hdF st (Nat.le_refl _) I₀)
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
    fun t' ⟨kt, ut, rt⟩ _ _ => ⟨Ib.keep.trans (kt.mono (by decide)),
      (Ib.unch.trans (ut.cover h.layout.loop_cover)).cover fun w hw => ⟨w, by
        simpa only [List.mem_append, or_self] using hw, Nat.le_refl _, Nat.le_refl _⟩, rt.1, ?_⟩
  rw [hHi_split (by omega_using [hJ2]), ← hC.add_zmul hP]
  exact rt.2

end

/-! ## The comb with the formulas inlined (`combCI`) -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl S : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

/-- The table with its scaled rows, kept where only the comb's slots change. -/
theorem tabFI_keep (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) {base T : Addr} {s t : State}
    {rs : List Reg} (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 8192⟩)
    (ht : TableMem s T (tableWords K C (tbl ++ S))) (keep : Rk rs s t)
    (mem : Unch base (lwA K A) s.mem t.mem) : TableMem t T (tableWords K C (tbl ++ S)) := by
  obtain ⟨hown, -, -⟩ := h.layout.nums
  obtain hle := hA.le
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hle
  obtain ⟨lx, ly, lz⟩ := hle
  exact ht.unch (by rw [keep.rd, keep.wr]) mem (fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · have := h.layout.wx w hw; omega_using [this]
      · simp only [wA, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega_using [lx, ly, lz, hown]) hdF

/-- `A = 2 A` in place. -/
theorem dblAI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C) (ha3 : AM3 C)
    {s : State} {base T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s) {X : Point C}
    (hX : onCurve C X = true) (ja : JAt K C base s A X) :
    WP isa (fprog K.F (dblJMulT K.L.S A)) s fun t =>
      Rk fnClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q ∧ PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧
      JAt K C base t A (Spec.Weierstrass.add X X) := by
  obtain oA := dbl_out K.L.S A
  refine WP.mono (fprogI_ok h hA iv _ [A.x, A.y, A.z]
    (fun op hop x hx => slA_W_A x (dbl_slots _ _ op hop x hx)) (fun x hx => slA_A x hx)
    (by simp [dblJMulT, readsOk, FOp.ins, FOp.out]) (fun op hop => rcbW_A _ (oA op hop)) (fun x hx => ?_))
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
  ABaseI K C tbl base T B hb st bAt A s₀ s ∧ TableMem s T (tableWords K C (tbl ++ S)) ∧
  s.gpr .r31 = BitVec.ofNat 64 c ∧
  ((1 ≤ c ∨ i + 1 < st) → JAt K C base s A
    (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min c (K.J - 1))) P)) ∧
  ((i + 1 < st ∨ c = K.J) → JAt K C base s K.L.R
    (zmul (2 ^ i * (2 * hAccT B K.w st K.J (i + 1)) +
      (if c = K.J then 2 ^ i * hDig B K.w st (K.J - 1) i else 0)) P)) ∧
  (1 ≤ c → QOk K C base s)

/-- The top comb: `R` is loaded with the entry in round `st - 1`, and else
the entry, `2^i` times the top comb's, added to it in place. -/
theorem topCI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C) (hS : HSafe C K.J K.w st)
    {w : State} {base T : Addr} {B i : Nat} (hi : i < st) (iw : HCurveInputsI K C tbl base T B hb st bAt w)
    (qa : QAt K C base w (zmul (2 ^ i * hDig B K.w st (K.J - 1) i) P))
    (jr : i + 1 < st → JAt K C base w K.L.R (zmul (2 ^ i * (2 * hAccT B K.w st K.J (i + 1))) P)) :
    WP isa (if decide (i + 1 = st) then .block (copyPt K.L.M.n K.L.R K.Q)
      else fprog K.F (jmaddIP K.L.S K.L.R K.Q)) w
      fun a => Rk fnClob w a ∧ Unch base (lwA K A) w.mem a.mem ∧
        PV K a.mem base A = PV K w.mem base A ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
        JAt K C base a K.L.R
          (zmul (2 ^ i * (2 * hAccT B K.w st K.J (i + 1)) + 2 ^ i * hDig B K.w st (K.J - 1) i) P) := by
  obtain hP := h.hamb.onP
  by_cases hl : i + 1 = st
  · simp only [decide_eq_true hl, ↓reduceIte]
    obtain ⟨rxy, rxz, ryz⟩ := h.layout.lad.lay.rne
    obtain ra := r_al h
    obtain qa4 := q_al h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ra qa4
    refine WP.mono (copyI_ok h hA iw.wsr (o := K.L.R) (a := K.Q) slA_R (slA_Q h) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨ra.1, ra.2.1, ra.2.2, qa4.1, qa4.2.1, qa4.2.2⟩) ⟨rxy, rxz, ryz⟩ (R_ne_Q hA))
      fun a ⟨ka, oa, ca, kp⟩ =>
      ⟨ka.rk (by decide), (show Unch base _ w.mem a.mem from oa).mono fun w hw =>
          List.mem_append_left _ (List.mem_append_left _ (mem_ladW_R w hw)),
        PV.of_words fun x hx => kp x (slA_A x hx) fun hr => A_ne_lad h hA hx (R_lad hr) rfl,
        PV.of_words fun x hx => kp x (slA_Q h x hx) fun hr => R_ne_Q hA x hr x hx rfl, ?_⟩
    rw [hl, hAccT_top, Int.mul_zero, Int.mul_zero, Int.zero_add]
    exact qa.jat.congr ca
  · simp only [decide_eq_false hl, Bool.false_eq_true, ↓reduceIte]
    have hi1 : i + 1 < st := by omega_using [hl, hi]
    have hJ2 := h.J2
    obtain ⟨hne, -, hT0⟩ := hamb_topC_ne hC hP h.hamb.dbl hS.nG hS.n0 hS.cop hS.odd (t := K.w) (s := st)
      (nc := K.J) h.st1 (by have := h.w2; omega_using [this])
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega_using [hJ2]))) hS.bound) hi B
    refine WP.mono (jmaddRI_ok h hA hC hS.am3 iw (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
      (jr hi1) qa (hT0 hi1) hne) fun a ⟨ka, ua, qa', pa, ra⟩ => ⟨ka, ua, pa, qa', ?_⟩
    rw [← hC.add_zmul hP]; exact ra

/-- Comb `c` of round `i`: its row, its entry, then the branch, then the counter. -/
theorem stepCI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C) (hS : HSafe C K.J K.w st)
    (hSc : HambS C P K.J K.w st S) (hJst : K.J + st < 2 ^ 15) {s₀ s : State} {base T : Addr} {B i c : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 8192⟩)
    (hi : i < st) (hc : c < K.J) (I : BInvCI K C P tbl S base T B hb st bAt A s₀ i c s) :
    WP isa (K.stepCI hb st i (decide (i + 1 = st)) A) s fun t =>
      BInvCI K C P tbl S base T B hb st bAt A s₀ i (c + 1) t ∧
        t.gpr .r6 = BitVec.ofNat 64 (c + 1) - BitVec.ofNat 64 K.J := by
  apply WP.of_syms
  unfold TCombCfg.stepCI
  obtain ⟨Ib, IF, Ig, Ip, Ir, -⟩ := I
  have hJ2 := h.J2
  have hJ15 := h.J15
  obtain hw1 : 1 ≤ K.w := by have := h.w2; omega_using [this]
  obtain ⟨hown, -, -⟩ := h.layout.nums
  obtain hle := hA.le
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hle
  -- The row.
  refine WP.seq (WP.mono_syms (hrow_ok K (i := i) (by omega_using [hc, hJ15]) (by omega_using [hJ15])
    (by omega_using [hJst, hi]) Ig) fun u ⟨g12, ku, mu⟩ syu => ?_)
  obtain Uu : Unch base (lwA K A) s.mem u.mem := by rw [mu]; exact Unch.refl _ _ _
  obtain iu := keepA h hA Ib.inp hd (ku.rk (rs' := fnClob)) (by decide) Uu syu
  obtain IFu := tabFI_keep h hA hdF IF (ku.rk (rs' := fnClob)) Uu
  obtain gu : u.gpr .r31 = BitVec.ofNat 64 c := by rw [ku.g, Ig]
  obtain eu : ∀ p, PV K u.mem base p = PV K s.mem base p := fun p => by rw [mu]
  obtain ⟨hFl, hFr⟩ := lenF h.hamb hSc
  -- The entry.
  refine WP.seq (WP.mono_syms (hentryRI_ok K (P := P) h.toHConfigIR hC iu hi hc gu hd IFu hFl hFr
    (j := if c = K.J - 1 then K.J - 1 + i else c) (by split <;> omega_using [hc, hi]) (by omega_using [hJst])
    hdF g12
    (D := if c = K.J - 1 then 2 ^ i * hDig B K.w st (K.J - 1) i else hDig B K.w st c i) (by
      by_cases ht : c = K.J - 1
      · simp only [ht, ↓reduceIte]; exact hDig_topF h.hamb hSc hw1 (by omega_using [hJ2]) hi B
      · simp only [ht, ↓reduceIte]; exact hDig_ptF (S := S) h.hamb hw1 hc B i))
    fun v ⟨kv, ov, rv, lv, pv, zv⟩ syv => ?_)
  have nwv := Ib.inp.wsr.nowrap
  obtain gv : v.gpr .r31 = BitVec.ofNat 64 c := by rw [kv.g, gu]
  obtain iv := keepA h hA iu hd kv (by decide) (unch_lwA_of ov) syv
  obtain eav : PV K v.mem base A = PV K s.mem base A := (PV.of_words fun x hx =>
    ov.wordsVal (hA.wx x hx) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega_using [hle, hown])).trans (eu _)
  obtain erv : PV K v.mem base K.L.R = PV K s.mem base K.L.R := (PV.of_words rv).trans (eu _)
  refine WP.seq (WP.mono_syms (cIs_ok (v := K.J - 1) (by omega_using [hJ15]) gv) fun w ⟨zw, kw, mw⟩ syw => ?_)
  obtain iw := keepA h hA iv hd (kw.rk (rs' := fnClob)) (by decide) (by rw [mw]; exact Unch.refl _ _ _) syw
  obtain gw : w.gpr .r31 = BitVec.ofNat 64 c := by rw [kw.g, gv]
  obtain ewv : ∀ p, PV K w.mem base p = PV K v.mem base p := fun p => by rw [mw]
  obtain qw : QAt K C base w (zmul (if c = K.J - 1 then 2 ^ i * hDig B K.w st (K.J - 1) i
      else hDig B K.w st c i) P) :=
    QAt.congr (s := v) (ewv _) ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  obtain branch : WP isa (.ite (.zero .d .r6)
      (if decide (i + 1 = st) then .block (copyPt K.L.M.n K.L.R K.Q)
        else fprog K.F (jmaddIP K.L.S K.L.R K.Q))
      (if decide (i + 1 = st) then
        .ite (.zero .d .r31) (.block (copyPt K.L.M.n A K.Q)) (fprog K.F (jmaddIP K.L.S A K.Q))
        else fprog K.F (jmaddIP K.L.S A K.Q))) w fun a =>
      Rk fnClob w a ∧ Unch base (lwA K A) w.mem a.mem ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
      ((1 ≤ c + 1 ∨ i + 1 < st) → JAt K C base a A
        (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min (c + 1) (K.J - 1))) P)) ∧
      ((i + 1 < st ∨ c + 1 = K.J) → JAt K C base a K.L.R
        (zmul (2 ^ i * (2 * hAccT B K.w st K.J (i + 1)) +
          (if c + 1 = K.J then 2 ^ i * hDig B K.w st (K.J - 1) i else 0)) P)) := by
    apply WP.ite (decide (c = K.J - 1)) (eval_zero_sub zw (by omega_using [hc, hJ15]) (by omega_using [hJ15]))
    · intro hd'
      obtain ht : c = K.J - 1 := of_decide_eq_true hd'
      simp only [ht, ↓reduceIte] at qw
      refine WP.mono (topCI_ok h hA hC hS hi iw qw fun hi1 => ?_) fun a ⟨ka, ua, pa, qa, ra⟩ =>
        ⟨ka, ua, qa, fun _ => ?_, fun _ => ?_⟩
      · obtain j := Ir (.inl hi1)
        rw [ite_eq_right (by omega_using [ht, hJ2]), Int.add_zero] at j
        exact j.congr ((ewv _).trans erv)
      · obtain j := Ip (.inl (by omega_using [ht, hJ2]))
        rw [show min (c + 1) (K.J - 1) = min c (K.J - 1) by omega_using [ht, hJ2]]
        exact j.congr (pa.trans ((ewv _).trans eav))
      · rw [ite_eq_left (by omega_using [ht, hJ2])]
        exact ra
    · intro hd'
      obtain ht : c ≠ K.J - 1 := of_decide_eq_false hd'
      simp only [ht, ↓reduceIte] at qw
      refine WP.mono (lowBI_ok h hA hC hS hi (by omega_using [ht, hc]) iw gw qw fun hg => ?_)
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
  obtain ga : a.gpr .r31 = BitVec.ofNat 64 c := by rw [ka.g, gw]
  refine WP.mono_syms (cNext_ok hJ15 ga) fun t ⟨gt, zt, kt, mt⟩ syt _ => ?_
  obtain kst : Rk powClob s t := (ku.rk (by decide)).trans ((kv.mono (by decide)).trans ((kw.rk (by decide)).trans
    ((ka.mono (by decide)).trans (kt.rk (by decide)))))
  obtain ust : Unch base (lwA K A) s.mem t.mem := by
    rw [mt, ← mu]
    exact unch_lwA (unch_lwA_of ov) (by rw [← mw]; exact ua)
  refine ⟨⟨Ib.next h hA hd kst ust (by rw [syt, sya, syw, syv, syu]), tabFI_keep h hA hdF IF kst ust, gt, ?_, ?_,
    ?_⟩, zt⟩
  · intro g; exact (pa g).congr (by rw [mt])
  · intro g; exact (ra g).congr (by rw [mt])
  · intro _; exact (qw.1.congr qa).congr (by rw [mt])

/-- A round's combs from the first up. -/
theorem stepLoopCI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C)
    (hS : HSafe C K.J K.w st) (hSc : HambS C P K.J K.w st S) (hJst : K.J + st < 2 ^ 15) {s₀ s : State}
    {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 8192⟩)
    (hi : i < st) (I : BInvCI K C P tbl S base T B hb st bAt A s₀ i 0 s) :
    WP isa (.loop (K.stepCI hb st i (decide (i + 1 = st)) A) (.nonzero .d .r6)) s
      fun t => BInvCI K C P tbl S base T B hb st bAt A s₀ i K.J t := by
  have hJ2 := h.J2
  exact upLoop_ok (Inv := BInvCI K C P tbl S base T B hb st bAt A s₀ i)
    (fun c t hc L => stepCI_ok h hA hC hS hSc hJst hd hdF hi hc L) (fun t L => L) (by omega_using [hJ2])
    (by have := h.J15; omega_using [this]) I

/-- Before round `k - 1`: below round `st - 1`, `A` holds `[hAccJ k]P`, `R`
`[2^k hAccT k]P`, and `Q` an affine entry; and the table with its scaled
rows. -/
def BRoundsCI (K : TCombCfg) (C : Curve) (P : Point C) (tbl S : List (List (Nat × Nat))) (base T : Addr)
    (B hb st bAt : Nat) (A : Pt) (s₀ : State) (k : Nat) (s : State) : Prop :=
  ABaseI K C tbl base T B hb st bAt A s₀ s ∧ TableMem s T (tableWords K C (tbl ++ S)) ∧
  (k < st → JAt K C base s A (zmul (hAccJ B K.w st K.J k) P) ∧
    JAt K C base s K.L.R (zmul (2 ^ k * hAccT B K.w st K.J k) P) ∧ QOk K C base s)

/-- Round `i`: `A` doubled (below round `st - 1`), then its combs. -/
theorem roundCI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C)
    (hS : HSafe C K.J K.w st) (hSc : HambS C P K.J K.w st S) (hJst : K.J + st < 2 ^ 15) {s₀ : State}
    {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 8192⟩) (hi : i < st)
    {s : State} (I : BRoundsCI K C P tbl S base T B hb st bAt A s₀ (i + 1) s) :
    WP isa (K.roundCI hb st i A) s fun t => BRoundsCI K C P tbl S base T B hb st bAt A s₀ i t := by
  apply WP.of_syms
  unfold TCombCfg.roundCI
  obtain ⟨Ib, IF, Ia⟩ := I
  have hJ2 := h.J2
  obtain hP := h.hamb.onP
  obtain e2 : ∀ x : Int, 2 ^ i * (2 * x) = 2 ^ (i + 1) * x := fun x => by rw [Int.pow_succ]; grind
  obtain hI0 : WP isa (if i + 1 = st then .block [] else fprog K.F (dblJMulT K.L.S A))
      s fun v => v.syms = s.syms → ABaseI K C tbl base T B hb st bAt A s₀ v ∧
        TableMem v T (tableWords K C (tbl ++ S)) ∧
        (i + 1 < st → JAt K C base v A (zmul (2 * hAccJ B K.w st K.J (i + 1)) P) ∧
          JAt K C base v K.L.R (zmul (2 ^ i * (2 * hAccT B K.w st K.J (i + 1))) P) ∧ QOk K C base v) := by
    by_cases hl : i + 1 = st
    · simp only [hl, ↓reduceIte]
      exact WP.block_nil fun _ => ⟨Ib, IF, fun g => absurd g (by omega_using [hl])⟩
    · simp only [hl, ↓reduceIte]
      have hk : i + 1 < st := by omega_using [hl, hi]
      obtain ⟨ja, jr, qo⟩ := Ia hk
      refine WP.mono_syms (dblAI_ok h hA hC hS.am3 Ib.inp (hC.onCurve_zmul hP _) ja)
        fun v ⟨kv, uv, qv, rv, av⟩ syv _ =>
          ⟨Ib.next h hA hd (kv.mono (by decide)) uv syv, tabFI_keep h hA hdF IF kv uv,
            fun _ => ⟨?_, ?_, qo.congr qv⟩⟩
      · rw [show 2 * hAccJ B K.w st K.J (i + 1) = hAccJ B K.w st K.J (i + 1) + hAccJ B K.w st K.J (i + 1) by
          omega_using [], ← hC.add_zmul hP]
        exact av
      · rw [e2]; exact jr.congr rv
  refine WP.seq (WP.mono_syms hI0 fun v Iv syv => ?_)
  obtain ⟨Ivb, IvF, Iva⟩ := Iv syv
  refine WP.seq (wp_step (exec_li (by decide)) (WP.block_nil ?_))
  generalize hu : v.write .r31 (BitVec.ofNat 64 0) = u
  obtain ku : Kp [.r31] v u := by rw [← hu]; exact Kp.write _ _ (by decide)
  obtain mu : u.mem = v.mem := by rw [← hu]; rfl
  obtain eu : ∀ p, PV K u.mem base p = PV K v.mem base p := fun p => by rw [mu]
  obtain Uu : Unch base (lwA K A) v.mem u.mem := by rw [mu]; exact Unch.refl _ _ _
  obtain I0 : BInvCI K C P tbl S base T B hb st bAt A s₀ i 0 u := by
    refine ⟨Ivb.next h hA hd (ku.rk (by decide)) Uu (by rw [← hu]; rfl),
      tabFI_keep h hA hdF IvF (ku.rk (rs' := powClob)) Uu,
      by rw [← hu]; simp only [write_gpr, ite_true], fun g => ?_, fun g => ?_, fun g => absurd g (by decide)⟩
    · obtain hk : i + 1 < st := g.resolve_left (by decide)
      rw [Nat.zero_min, show hPre B K.w st i 0 = 0 by simp [hPre, isum], Int.add_zero]
      exact (Iva hk).1.congr (eu _)
    · obtain hk : i + 1 < st := g.resolve_right (by omega_using [hJ2])
      rw [ite_eq_right (by omega_using [hJ2]), Int.add_zero]
      exact (Iva hk).2.1.congr (eu _)
  refine WP.mono_syms (stepLoopCI_ok h hA hC hS hSc hJst hd hdF hi I0) fun w Iw _ _ => ?_
  obtain ⟨Iwb, IwF, -, Iwp, Iwr, Iwq⟩ := Iw
  refine ⟨Iwb, IwF, fun _ => ⟨?_, ?_, Iwq (by omega_using [hJ2])⟩⟩
  · obtain j := Iwp (.inl (by omega_using [hJ2]))
    rw [show 2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min K.J (K.J - 1)) = hAccJ B K.w st K.J i by
        rw [hAccJ_step hi, show min K.J (K.J - 1) = K.J - 1 by omega_using [hJ2]]
        omega_using []] at j
    exact j
  · obtain j := Iwr (.inr rfl)
    rw [ite_eq_left rfl, show 2 ^ i * (2 * hAccT B K.w st K.J (i + 1)) + 2 ^ i * hDig B K.w st (K.J - 1) i =
        2 ^ i * hAccT B K.w st K.J i by rw [hAccT_step hi]; grind] at j
    exact j

/-- The rounds `k - 1` down to `0`. -/
theorem roundsCI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C)
    (hS : HSafe C K.J K.w st) (hSc : HambS C P K.J K.w st S) (hJst : K.J + st < 2 ^ 15) {s₀ : State}
    {base T : Addr} {B : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 8192⟩) :
    ∀ k, k ≤ st → ∀ {s : State}, BRoundsCI K C P tbl S base T B hb st bAt A s₀ k s →
      WP isa (K.roundsCI hb st A k) s fun t => BRoundsCI K C P tbl S base T B hb st bAt A s₀ 0 t
  | 0, _, _, I => WP.block_nil I
  | k + 1, hk, _, I => by
    rw [TCombCfg.roundsCI]
    exact WP.seq (WP.mono (roundCI_ok h hA hC hS hSc hJst hd hdF (by omega_using [hk]) I) fun t It =>
      roundsCI_ok h hA hC hS hSc hJst hd hdF k (by omega_using [hk]) It)

/-- `combBI_ok` with the top combs undoubled, from the table with its scaled
rows `S`. -/
theorem combCI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl S : List (List (Nat × Nat))}
    {st hb bAt : Nat} {A : Pt} (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C)
    (hS : HSafe C K.J K.w st) (hSc : HambS C P K.J K.w st S) (hJst : K.J + st < 2 ^ 15)
    {s : State} {base T : Addr} {B : Nat} (hw : WsReg s base)
    (ht : TableMem s T (tableWords K C (tbl ++ S))) (sym : s.syms K.tsym = T)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ S)).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p) :
    WP isa (K.combCI hb st (CombForm.ofA C.p C.a) bAt bm A) s fun t =>
      Rk powClob s t ∧ Unch base ((bAt, 8 * K.L.M.n) :: lwA K A) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (zmul (hHi B K.w st K.J 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combCI
  rw [tableWords_append] at ht hdF
  obtain htT := tableMem_prefix ht
  obtain hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩ :=
    hdF.sub_left (Region.sub_prefix (by rw [List.length_append]; omega_using []))
  rw [← tableWords_append] at ht hdF
  have nowrap := hw.nowrap
  have hbE := h.bitsEnd
  obtain ho : own K.L.M.n ≤ 4096 := Nat.sub_le _ _
  obtain hbL := h.bLe
  obtain ⟨-, lo, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨-, -, -, -, -, -, -, ⟨z, -⟩, ⟨a, -⟩, ⟨b, -⟩⟩ := lo
  -- For `a = -3`, `b` to `bAt`.
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt h.modulus.m_lt)
  refine WP.seq (WP.mono_syms (formSetupI_ok K hw (CombForm.ofA C.p C.a)
    (by omega_using [hbL, ho]) bmlt) fun u ⟨ku, ob, bv, bm'⟩ syu => ?_)
  obtain ou : Unch base [(bAt, 8 * K.L.M.n)] s.mem u.mem := ob.unch
  obtain apB : ∀ x, (bAt + 8 * K.L.M.n ≤ x ∨ x + 8 * K.L.M.n ≤ bAt) →
      ∀ w ∈ [(bAt, 8 * K.L.M.n)], x + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x := by
    intro x hx w hw'
    rw [List.mem_singleton] at hw'
    subst hw'
    exact hx.symm
  obtain iu : HCurveInputsI K C tbl base T B hb st bAt u := by
    refine ⟨hw.of_kp ku, htT.unch (by rw [ku.rd, ku.wr]) ou (fun w hw' => by
        rw [List.mem_singleton] at hw'; subst hw'; dsimp only; omega_using [hbL, ho]) hd,
      by rw [syu]; exact sym, ?_, ?_, ?_, ?_⟩
    · rw [ou.wordsVal (apB _ h.bZero) (by omega_using [z, ho]), zero]
    · intro q hq
      rw [ou.byte (fun w hw' => by
          rw [List.mem_singleton] at hw'; subst hw'; dsimp only
          rcases h.bBits with e | e
          · exact .inl (by omega_using [e, hq])
          · exact .inr (by omega_using [e])) (by omega_using [hbE, hq]), bits q hq]
    · rw [ou.wordsVal (apB _ (h.bSlots _ (ladR_slots K.L _ (by simp [ladR, ladRo])))) (by omega_using [a, ho]),
        coeffA]
    · by_cases hf3 : CombForm.ofA C.p C.a = .m3
      · rw [hf3]
        show wordsVal u.mem base bAt K.L.M.n = C.b * 2 ^ (64 * K.L.M.n) % C.p
        rw [bv hf3, hbm]
      · obtain ⟨e1, e2⟩ := formSI_b3_ne K hf3 bAt C.b
        rw [e1, e2, bm' hf3, coeffB]
  obtain I₀ : BRoundsCI K C P tbl S base T B hb st bAt A u st u :=
    ⟨⟨iu, Rk.refl _ _, Unch.refl _ _ _⟩, ht.unch (by rw [ku.rd, ku.wr]) ou (fun w hw' => by
        rw [List.mem_singleton] at hw'; subst hw'; dsimp only; omega_using [hbL, ho]) hdF,
      fun g => absurd g (Nat.lt_irrefl _)⟩
  refine WP.seq (WP.mono_syms (roundsCI_ok h hA hC hS hSc hJst hd hdF st (Nat.le_refl _) I₀)
    fun t ⟨Ib, _, Ia⟩ syt => ?_)
  obtain ⟨ja, jr, -⟩ := Ia h.st1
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
  refine WP.mono_syms (sumI_ok h hA hC Ib.inp (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _) ja jr hA0 hT0)
    fun t' ⟨kt, ut, rt⟩ _ _ => ⟨(ku.rk (by decide)).trans (Ib.keep.trans (kt.mono (by decide))),
      (ou.trans (Ib.unch.trans ut)).cover fun w hw => ⟨w, by
        rcases List.mem_append.mp hw with h1 | h1
        · rw [List.mem_singleton] at h1; subst h1; exact List.mem_cons_self
        · rcases List.mem_append.mp h1 with h2 | h2 <;> exact List.mem_cons_of_mem _ h2,
        Nat.le_refl _, Nat.le_refl _⟩, rt.1, ?_⟩
  rw [hHi_split (by omega_using [hJ2]), ← hC.add_zmul hP]
  exact rt.2

end

end VG.Proof.Weierstrass.PPC64LE.TCombC
