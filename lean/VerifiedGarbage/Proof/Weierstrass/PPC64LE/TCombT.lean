module

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombR
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombS
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Weierstrass.Env

/-!
# Hamburg's comb of any number of rounds with a top comb, by the point functions, on PPC64LE

`TCombCfg.combTL` (`Impl/Weierstrass/PPC64LE/TCombT.lean`): `roundsT_ok`
(`Proof/Weierstrass/PPC64LE/TCombR.lean`) for the XYZZ accumulator in the point functions' `P` and
`O.z` (`ZAt`), with the additions, the doubling and the change of coordinates of
`Proof/Weierstrass/PPC64LE/TCombS.lean`. The top comb's row, of any width, is the last of the table
read in rows of its own length (`topF`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE.TCombT

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Point
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Point VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb
  VG.Proof.Weierstrass.PPC64LE.TCombH VG.Proof.Weierstrass.PPC64LE.TCombA VG.Proof.Weierstrass.PPC64LE.TCombC
  VG.Proof.Weierstrass.PPC64LE.TCombS VG.Proof.Weierstrass.PPC64LE.TCombR
open VG.Proof.Weierstrass.PPC64LE.TCombZ (at30 at30_r30 at30_write at30_final)
open VG.Impl.Weierstrass.Point (elemBytes ownAt aAt b3At oAt pAt qAt)
open VG.Impl.Weierstrass.PPC64LE.Mont (own)
open Spec.Weierstrass

/-! ## The table in rows of the top comb's length -/

/-- The full combs' entries in `M` rows of `k`, then the top comb's row. -/
def topF (k M : Nat) (tbl : List (List (Nat × Nat))) (rowT : List (Nat × Nat)) : List (List (Nat × Nat)) :=
  chunkS k M tbl.flatten ++ [rowT]

theorem topF_length (k M : Nat) (tbl : List (List (Nat × Nat))) (rowT : List (Nat × Nat)) :
    (topF k M tbl rowT).length = M + 1 := by
  rw [topF, List.length_append, chunkS_length, List.length_singleton]

theorem flatten_length {H : Nat} : ∀ {tbl : List (List (Nat × Nat))}, (∀ c < tbl.length, (tbl.getD c []).length = H) →
    tbl.flatten.length = tbl.length * H
  | [], _ => by simp
  | t :: tbl, h => by
    have h0 := h 0 (by simp)
    have ih := flatten_length (tbl := tbl) fun c hc => h (c + 1) (by simpa using hc)
    rw [List.getD_cons_zero] at h0
    rw [List.flatten_cons, List.length_append, ih, h0, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm _ _

theorem topF_words (n R p : Nat) {k M : Nat} {tbl : List (List (Nat × Nat))} (rowT : List (Nat × Nat))
    (h : tbl.flatten.length = k * M) : tcombWords n R p (topF k M tbl rowT) = tcombWords n R p (tbl ++ [rowT]) := by
  unfold tcombWords topF
  rw [List.flatMap_append, List.flatMap_append, chunkS_flatMap, ← h, List.take_length]
  simp only [List.flatMap_def, List.map_flatten, List.flatten_flatten, List.map_map]
  rfl

theorem topF_top (k M : Nat) (tbl : List (List (Nat × Nat))) (rowT : List (Nat × Nat)) (m : Nat) :
    combAt (topF k M tbl rowT) M m = combAt [rowT] 0 m := by
  have hl : (chunkS k M tbl.flatten).length = M := chunkS_length ..
  simp only [combAt, topF, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega_using [hl]), hl, Nat.sub_self]

theorem topF_rows {k M : Nat} {tbl : List (List (Nat × Nat))} {rowT : List (Nat × Nat)}
    (h : tbl.flatten.length = k * M) (ht : rowT.length = k) :
    ∀ j < M + 1, ((topF k M tbl rowT).getD j []).length = k := by
  have hl : (chunkS k M tbl.flatten).length = M := chunkS_length ..
  intro j hj
  simp only [topF, List.getD_eq_getElem?_getD]
  by_cases e : j < M
  · rw [List.getElem?_append_left (by omega_using [hl, e]), ← List.getD_eq_getElem?_getD]
    exact chunkS_getD_length k M _ (Nat.le_of_eq h.symm) j e
  · obtain rfl : j = M := by omega_using [hj, e]
    rw [List.getElem?_append_right (by omega_using [hl]), hl, Nat.sub_self]
    exact ht

/-! ## The parts of a round -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {rowT : List (Nat × Nat)}
  {st hb w' : Nat}

/-- The rows of the comb's table, and what its top comb needs of its shape. -/
structure TopRows (K : TCombCfg) (C : Curve) (P : Point C) (rowT : List (Nat × Nat)) (st w' : Nat) : Prop where
  rows : HRows C (zmul (2 ^ (K.J * K.w * st)) P) 1 w' st [rowT]
  w1 : 1 ≤ w'
  dvd : 2 ^ (w' - 1) * K.topRowT w' = K.J * K.H
  row15 : K.topRowT w' + 1 < 2 ^ 15

/-- The comb's configuration: the full combs' (`HConfig`), the top comb's (`TConfig`), and its row. -/
structure STopT (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (rowT : List (Nat × Nat))
    (st hb w' : Nat) : Prop where
  cfg : HConfig K C P tbl st hb
  top : TConfig (K.topK w') C st (hb + K.w * st * K.J)
  lw : loopWrites (K.topK w') = loopWrites K
  row : TopRows K C P rowT st w'

/-- The top comb's signed entry, in the table's last row. -/
theorem TopRows.entry (h : TopRows K C P rowT st w') (hC : Law C) (hP : onCurve C P = true)
    (tbl : List (List (Nat × Nat))) (k M B' i : Nat) :
    zmul (hTopD B' w' st (K.J * K.w * st) i) P =
      if hTop B' w' st 0 i then ptN C (combAt (topF k M tbl rowT) M (hIdx B' w' st 0 i))
      else negPt (ptN C (combAt (topF k M tbl rowT) M (hIdx B' w' st 0 i))) := by
  rw [topF_top, hTopD, ← hC.zmul_mul hP]
  exact hDig_ptR h.rows h.w1 Nat.one_pos B' i

theorem TopRows.lenT (h : TopRows K C P rowT st w') : rowT.length = 2 ^ (w' - 1) := h.rows.lenH 0 Nat.one_pos

theorem TopRows.flat (h : TopRows K C P rowT st w') (ht : HambOk C P K.J K.w st tbl) :
    tbl.flatten.length = 2 ^ (w' - 1) * K.topRowT w' := by
  rw [h.dvd, ← ht.len]
  exact flatten_length fun c hc => ht.lenH c (by rw [← ht.len]; exact hc)

/-- What every part of a round keeps, with `r30 = r`: the full combs' inputs, the top comb's (the
bits of `B` from `st w J` on, the whole table), and what is not the comb's since `s₀`. -/
def EAt (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (rowT : List (Nat × Nat)) (base T : Addr)
    (B hb w' st : Nat) (s₀ : State) (r : Nat) (s : State) : Prop :=
  ABase K C tbl base T B hb st (at30 s₀ r) s ∧
  HInputs (K.topK w') base T (tableWords K C (tbl ++ [rowT])) (B / 2 ^ (K.J * K.w * st)) (hb + K.w * st * K.J)
    ((K.topK w').w * st * (K.topK w').J) (C.a * 2 ^ (64 * K.L.M.n) % C.p)
    ((CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p) s

theorem EAt.next (h : STopT K C P tbl rowT st hb w') {base T : Addr} {B r : Nat} {s₀ s t : State}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ [rowT])).length⟩ ⟨base, 8192⟩)
    (e : EAt K C tbl rowT base T B hb w' st s₀ r s) (k : Rk powClob s t) (U : Unch base (loopWrites K) s.mem t.mem)
    (sy : t.syms = s.syms) : EAt K C tbl rowT base T B hb w' st s₀ r t :=
  ⟨e.1.next h.cfg hd k U sy, h.top.keep e.2 hdw k (by decide) (by rw [h.lw]; exact U) sy⟩

/-- `roundsT`'s parts, by the point functions. -/
theorem roundOps (h : STopT K C P tbl rowT st hb w') (hC : Law C) (hb1 : 1 ≤ hb) {base T : Addr} {B : Nat} {s₀ : State}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ [rowT])).length⟩ ⟨base, 8192⟩) :
    RoundOps K C P hb w' st B (B / 2 ^ (K.J * K.w * st)) (K.J * K.w * st)
      (opsCall K.F "zdbla" (dblZAIP sId pId oId.z))
      (.block (copyPt K.L.M.n K.P K.Q ++ copy K.L.M.n K.O.z K.Q.z))
      (opsCall K.F "zmadd" (maddZIP sId pId qId oId.z))
      (EAt K C tbl rowT base T B hb w' st s₀)
      (fun z s => ZAt K C base s (zmul z P) ∧ QOk K C base s) (fun d s => QAt K C base s (zmul d P)) := by
  obtain hP := h.cfg.hamb.onP
  refine { r30 := fun e => at30_r30 e.1.keep, wrE := ?_, wr30 := ?_, wrZ := fun _ _ z => ⟨z.1.congr rfl rfl, z.2.congr rfl⟩,
           wrQ := fun _ _ q => q.congr rfl, entry := ?_, top := ?_, dbl := ?_, load := ?_, add := ?_ }
  · intro r s g v hg e
    refine e.next h hd hdw ((Kp.write _ _ (rs := [.r6, .r12, .r31]) hg).rk (rs' := powClob) (by decide)) (Unch.refl _ _ _) rfl
  · intro a s b e
    obtain k : Rk [.r30] s (s.write .r30 (BitVec.ofNat 64 b)) :=
      (Kp.write s (BitVec.ofNat 64 b) (rs := [.r30]) (by decide)).rk (rs' := [.r30])
    exact ⟨⟨h.cfg.keep e.1.inp hd k (by decide) (Unch.refl _ _ _) rfl, at30_write e.1.keep, e.1.unch⟩,
      h.top.keep e.2 hdw k (by decide) (Unch.refl _ _ _) rfl⟩
  · intro i c s hi hc e g31
    refine WP.mono_syms (hentry30_ok K h.cfg hC e.1.inp hi hc g31 (at30_r30 e.1.keep) hb1 hd)
      fun t ⟨kt, ot, _, lt, pt, zt, pk⟩ syt => ?_
    refine ⟨e.next h hd hdw (kt.mono (by decide)) ot syt, kt.g (by decide), ⟨⟨lt, zt⟩, ⟨lt, pt⟩⟩,
      fun z hz => ⟨hz.1.congr (PV.of_words fun x hx => pk x ?_) (pk _ (by simp)), ⟨lt, zt⟩⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp
  · intro i s hi e g31 g12
    obtain hfl := h.row.flat h.cfg.hamb
    have hrow := h.row.row15
    obtain hw : tableWords (K.topK w') C (topF (2 ^ (w' - 1)) (K.topRowT w') tbl rowT) =
        tableWords K C (tbl ++ [rowT]) := topF_words _ _ _ _ hfl
    refine WP.mono_syms (hentryTR_ok (K.topK w') h.top hC (F := topF (2 ^ (w' - 1)) (K.topRowT w') tbl rowT)
      (J' := K.topRowT w' + 1) (j := K.topRowT w') (c := 0) e.2 hi Nat.one_pos g31 (at30_r30 e.1.keep)
      (by omega_using [hb1]) hdw (by rw [hw]; exact e.2.table) (topF_length ..) (topF_rows hfl h.row.lenT)
      (Nat.lt_succ_self _) (by omega_using [hrow]) (by rw [hw]; exact hdw) g12
      (h.row.entry hC hP tbl _ _ _ i)) fun t ⟨kt, ot, _, lt, pt, zt, pk⟩ syt => ?_
    refine ⟨e.next h hd hdw (kt.mono (by decide)) (by rw [← h.lw]; exact ot) syt, ⟨⟨lt, zt⟩, ⟨lt, pt⟩⟩,
      fun z hz => ⟨hz.1.congr (PV.of_words fun x hx => pk x ?_)
        (pk K.O.z (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), ⟨lt, zt⟩⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · intro r z s e hz
    refine WP.mono_syms (zdblA_ok h.cfg hC e.1.inp (hC.onCurve_zmul hP _) hz.1 hz.2.1)
      fun t ⟨kt, ut, _, qt, pt⟩ syt => ⟨e.next h hd hdw (kt.mono (by decide)) ut syt, ?_, hz.2.congr qt⟩
    rw [Int.two_mul, ← hC.add_zmul hP]; exact pt
  · intro r d s e hq
    rw [WP.block_append_iff]
    refine WP.mono_syms (copy4_ok h.cfg.layout e.1.inp.wsr .p .q) fun u ⟨ku, uu, cu⟩ syu => ?_
    obtain eu := e.next h hd hdw (ku.rk (by decide)) uu syu
    refine WP.mono_syms (copyOz_ok h.cfg.layout eu.1.inp.wsr) fun t ⟨kt, ut, et, pt, qt⟩ syt => ?_
    exact ⟨eu.next h hd hdw (kt.rk (by decide)) ut syt,
      ZAt.of_q hq (pt.trans (cu .p)) (et.trans (congrArg (fun x : Nat × Nat × Nat => x.2.2) (cu .q))),
      hq.1.congr (qt.trans (cu .q))⟩
  · intro r z d s e hz hq h0 hne
    refine WP.mono_syms (zmaddPA_ok h.cfg hC e.1.inp (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _) hz.1 hq h0 hne)
      fun t ⟨kt, ut, _, qt, pt⟩ syt => ⟨e.next h hd hdw (kt.mono (by decide)) ut syt, kt.g (by decide), ?_, hq.1.congr qt⟩
    rw [← hC.add_zmul hP]; exact pt

/-! ## The comb -/

/-- The bits of `B` that the comb reads: the full combs', then the top comb's. -/
theorem bits_split {B hb q t : Nat} {base : Addr} {m : Mem}
    (bits : ∀ j < q + t, m (off base (hb + j)) = if B.testBit j then 1 else 0) :
    (∀ j < q, m (off base (hb + j)) = if B.testBit j then 1 else 0) ∧
    ∀ j < t, m (off base (hb + q + j)) = if (B / 2 ^ q).testBit j then 1 else 0 :=
  ⟨fun j hj => bits j (by omega_using [hj]), fun j hj => by
    rw [Nat.testBit_div_two_pow, Nat.add_assoc, bits _ (by omega_using [hj]), Nat.add_comm q j]⟩

/-- The signed comb of `st` rounds with a top comb: `R = [hHiT 0]P`, from the `st (w J + w')` bits
of `B` at `hb`, reduced, with only the registers of `powClob`, `r30` and the memory of `writes`
changed, for `B` whose additions are safe (`HSafeT`). -/
theorem combTL_ok (h : STopT K C P tbl rowT st hb w') (hC : Law C) (hb1 : 1 ≤ hb) (hord : ZDvd C P)
    {s : State} {base T : Addr} {B : Nat}
    (hw : WsReg s base) (ht : TableMem s T (tableWords K C (tbl ++ [rowT]))) (sym : s.syms K.tsym = T)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ [rowT])).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < K.w * st * K.J + w' * st, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p)
    (hS : HSafeT C B (B / 2 ^ (K.J * K.w * st)) K.w w' st K.J (K.J * K.w * st) True) :
    WP isa (K.combTL hb w' st (CombForm.ofA C.p C.a) bm) s fun t =>
      Rk (.r30 :: powClob) s t ∧ Unch base (writes K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (zmul (hHiT B (B / 2 ^ (K.J * K.w * st)) K.w w' st K.J (K.J * K.w * st) 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combTL
  obtain hc := h.cfg
  have eq : K.J * K.w * st = K.w * st * K.J := by rw [Nat.mul_comm K.J, Nat.mul_right_comm]
  obtain ⟨bitsF, bitsT⟩ := bits_split bits
  rw [← eq] at bitsT
  obtain hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩ := by
    rw [tableWords_append] at hdw
    exact hdw.sub_left (Region.sub_prefix (by
      rw [List.length_append]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
  obtain htT : TableMem s T (tableWords K C tbl) := by rw [tableWords_append] at ht; exact tableMem_prefix ht
  have hk3 := hc.layout.point.k3
  have hk6 := hc.layout.point.k6
  obtain ⟨h1, h2, he, hb3, ha, hq, hp, ho, h1000, -⟩ := lay_nums hk3 hk6
  have low := hc.layout.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨-, -, -, zlo, -⟩ := low
  have nowrap := hw.nowrap
  have hbE := hc.bitsEnd
  have hbT := h.top.bitsEnd
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt hc.modulus.m_lt)
  refine WP.seq ((WP.block_append_iff ..).mpr (WP.mono_syms (ladderSetup_ok hw hc.layout.point) fun u₀ ⟨ku₀, ou₀, cp⟩ syu₀ => ?_))
  refine WP.mono_syms (formSetup_ok K hc.layout (hw.of_kp ku₀) (CombForm.ofA C.p C.a) bmlt)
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
  obtain ua : wordsVal u.mem base (aAt K.L.M.n) K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p := by
    rw [ob.wordsVal (.inl (by omega_using [he, hb3, ha])) (by omega_using [h1, h2, he, hb3, ha, nowrap]), cp.2.2.2.1,
      coeffA]
  obtain ub : wordsVal u.mem base (b3At K.L.M.n) K.L.M.n =
      (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p := by
    by_cases hf3 : CombForm.ofA C.p C.a = .m3
    · rw [bv hf3, hbm, hf3]; rfl
    · rw [bm' hf3, cp.2.2.2.2, coeffB, b3_neS hf3]
  obtain zu : wordsVal u.mem base K.zero K.L.M.n = 0 := by
    rw [ou.wordsVal (by
        intro r hr
        simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact hc.layout.zeroApart _ (by simp)
        · exact hc.layout.zeroApart _ (by simp)
        · exact hc.layout.zeroApart _ (by simp)
        · exact (hc.layout.negApart K.zero (by simp)).symm
        · exact .inl zlo) (by omega_using [h1, h2, he, hb3, ha, hq, hp, ho, zlo]), zero]
  obtain hbd : ∀ w ∈ writes K, w.1 + w.2 ≤ 8192 := fun w hw' => by
    have := hc.layout.bounded w hw'; omega_using [this]
  obtain iu : HCurveInputs K C tbl base T B hb st u :=
    ⟨hw.of_kp ku, htT.unch (by rw [ku.rd, ku.wr]) ou hbd hd, by rw [syu]; exact sym, zu, fun q hq' => by
      rw [ou.byte (fun w hw' => by
          rcases hc.bitsApart w hw' with e | e
          · exact .inl (by omega_using [e, hq'])
          · exact .inr (by omega_using [e])) (by omega_using [hbE, hq']), bitsF q hq'], ua, ub⟩
  obtain tu : EAt K C tbl rowT base T B hb w' st s st (u.write .r30 (BitVec.ofNat 64 st)) := by
    obtain k : Kp [.r30] u (u.write .r30 (BitVec.ofNat 64 st)) := Kp.write _ _ (by decide)
    refine ⟨⟨hc.keep iu hd (k.rk (rs' := [.r30])) (by decide) (Unch.refl _ _ _) rfl, ?_, ou⟩,
      ⟨(hw.of_kp ku).of_kp k, ht.unch (by rw [k.rd, k.wr, ku.rd, ku.wr]) ou hbd hdw, by
        show u.syms _ = T; rw [syu]; exact sym, zu, ?_, ua, ub⟩⟩
    · refine ⟨fun r hr => ?_, ku.rd, ku.wr, ku.sp⟩
      by_cases e : r = .r30
      · subst e; simp only [write_gpr, ite_true]
      · simp only [write_gpr, e, ↓reduceIte]
        exact ku.g (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun e' => hr (e' ▸ by decide), fun e' => hr (e' ▸ by decide)⟩)
    · intro q hq'
      obtain hq2 : q < w' * st := by simpa [TCombCfg.topK] using hq'
      show u.mem _ = _
      rw [ou.byte (fun w hw' => by
          rcases h.top.bitsApart w hw' with e | e
          · exact .inl (by omega_using [e, hq'])
          · exact .inr (by omega_using [e])) (by omega_using [hbT, hq']), ← eq]
      exact bitsT q hq2
  refine WP.seq (WP.mono_syms (roundsT_ok (roundOps h hC hb1 hd hdw) hc.st1 (by
      have a := hc.ws15
      have b := hc.w2
      have c : st ≤ K.w * st := Nat.le_mul_of_pos_left st (by omega_using [b])
      omega_using [a, c]) (by have := hc.J2; omega_using [this]) hc.J15 (by
      have := h.row.row15; omega_using [this]) hord hS tu) fun y ⟨Ey, Zy, Qy⟩ _ => ?_)
  -- Homogeneous coordinates, `R`, and `O`.
  refine WP.seq (WP.mono_syms (ztohS_ok hc hC Ey.1.inp Zy Qy.1) fun t ⟨kt, ut, qt, lt, rt⟩ syt => ?_)
  obtain abt := Ey.1.next hc hd (kt.mono (by decide)) ut syt
  refine WP.mono_syms (outS_ok hc hC hd abt.inp lt rt (Qy.congr qt)) fun t' ⟨kt', ut', lt', rt'⟩ _ _ =>
    ⟨at30_final (abt.keep.trans (kt'.mono (by decide))), ?_, lt', rt'⟩
  exact (abt.unch.trans (ut'.cover hc.layout.loop_cover)).cover fun w hw => ⟨w, by
    simpa only [List.mem_append, or_self] using hw, Nat.le_refl _, Nat.le_refl _⟩

end

end VG.Proof.Weierstrass.PPC64LE.TCombT
