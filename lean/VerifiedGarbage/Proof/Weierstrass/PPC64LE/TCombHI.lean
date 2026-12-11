module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombHI
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombH
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombI
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Pow
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Weierstrass.Env

/-!
# Hamburg's signed comb's `[k]G` with the addition inlined, on PPC64LE

`combHI` (`Impl/Weierstrass/PPC64LE/TCombHI.lean`), for coordinates of more
than 6 words, on the ladder's layout (`LayoutI`), over the bits of `B` at
`hb`: the digit and sign of comb `c` in round `i` (`hdigit_ok`,
`hsignMask_ok`), its signed entry selected to the ladder's `T`
(`hentryI_ok`: the point `[hDig]P` of `Proof/Weierstrass/Hamburg.lean`), the
additions inlined (`addI_gen`), the invariant of the rounds (`HInvI`), and
`combHI_ok`: `R = [hHi 0]P`, reduced, with only the registers of `powClob`
and the ladder's writes (`ladWx`) changed.
-/

-- separate module: the signed comb of the curves of more than 6 words, which each one's configuration imports

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE.TCombHI

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Point
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Point VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb
  VG.Proof.Weierstrass.PPC64LE.TCombH
open VG.Impl.Weierstrass.PPC64LE.Mont (own)
open Spec.Weierstrass

/-! ## The configuration, and what the additions keep -/

/-- The side conditions of a signed comb with the addition inlined, of `J`
combs of `w` teeth `st` apart, over the `w st J` bits of `B` at `hb`, from
the point `P`. -/
structure HConfigI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (st hb : Nat) :
    Prop where
  layout : LayoutI K
  fieldK : K.F.k = K.L.M.n
  fieldM : K.F.m = C.p
  modulus : ModOk K.L.M.n C.p
  odd : C.p % 2 = 1
  unit : UnitMod C.p (2 ^ (64 * K.L.M.n))
  hamb : HambOk C P K.J K.w st tbl
  one_lt : K.one < C.p
  one : toM C.p (2 ^ (64 * K.L.M.n)) K.one = 1
  w2 : 2 ≤ K.w
  w9 : K.w < 9
  st1 : 1 ≤ st
  J2 : 2 ≤ K.J
  J15 : K.J < 2 ^ 15
  ws15 : K.w * st < 2 ^ 15
  bitsEnd : hb + K.w * st * K.J ≤ 8192
  bitsApart : ∀ r ∈ ladWx K.L, hb + K.w * st * K.J ≤ r.1 ∨ r.1 + r.2 ≤ hb
  row : 16 * K.L.M.n * K.H < 2 ^ 15
  n18 : K.L.M.n ≤ 18

/-- What every addition keeps: the working space, the table, zero, the bits of
`B`, and the ladder's `a` and `3b` (in Montgomery's form). -/
structure HInputsI (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr) (B hb N : Nat)
    (s : State) : Prop where
  wsr : WsReg s base
  table : TableMem s T (tableWords K C tbl)
  symbol : s.syms K.tsym = T
  zero : wordsVal s.mem base K.zero K.L.M.n = 0
  bits : ∀ q < N, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0
  coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p
  coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p

/-- `HInputsI` for the comb's `w st J` bits. -/
abbrev HCurveInputsI (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr) (B hb st : Nat)
    (s : State) : Prop :=
  HInputsI K C tbl base T B hb (K.w * st * K.J) s

theorem HConfigI.keep {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfigI K C P tbl st hb) {base T : Addr} {B : Nat} {s t : State} {rs : List Reg}
    (i : HCurveInputsI K C tbl base T B hb st s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (keep : Rk rs s t) (r3 : Reg.r3 ∉ rs) (mem : Unch base (ladWx K.L) s.mem t.mem)
    (syms : t.syms = s.syms) : HCurveInputsI K C tbl base T B hb st t := by
  obtain ⟨-, lo, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨-, -, -, -, -, -, -, ⟨z, -⟩, ⟨a, -⟩, ⟨b, -⟩⟩ := lo
  obtain ho := own_lt K.L.M.n
  have nowrap := i.wsr.nowrap
  have hbE := h.bitsEnd
  obtain ro : ∀ x ∈ [K.L.S.a, K.L.S.b3], ∀ w ∈ ladWx K.L, x + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h.layout.lad.apart_wx (ladR_slots K.L _ (by simp [ladR, ladRo])) (h.layout.lad.lay.ro _ (by simp [ladRo]))
    · exact h.layout.lad.apart_wx (ladR_slots K.L _ (by simp [ladR, ladRo])) (h.layout.lad.lay.ro _ (by simp [ladRo]))
  refine ⟨i.wsr.of_rk keep r3, i.table.unch (by rw [keep.rd, keep.wr]) mem
    (fun w hw => by have := h.layout.wx w hw; omega_using [this]) hd, by rw [syms]; exact i.symbol, ?_, ?_, ?_, ?_⟩
  · rw [mem.wordsVal h.layout.zeroW (by omega_using [z, ho]), i.zero]
  · intro j hj
    rw [mem.byte (fun w hw => by rcases h.bitsApart w hw with e | e
                                 · exact .inl (by omega_using [e, hj])
                                 · exact .inr (by omega_using [e])) (by omega_using [hbE, hj]),
      i.bits j hj]
  · rw [mem.wordsVal (ro _ (by simp)) (by omega_using [a, ho]), i.coeffA]
  · rw [mem.wordsVal (ro _ (by simp)) (by omega_using [b, ho]), i.coeffB]

/-- `-y`'s slot and the own working space are among the ladder's writes. -/
theorem _root_.VG.Proof.Weierstrass.PPC64LE.TComb.LayoutI.neg_own {K : TCombCfg} (h : LayoutI K) :
    (K.neg, 8 * K.L.M.n) ∈ ladWx K.L ∧ (own K.L.M.n, 64 * K.L.M.n) ∈ ladWx K.L := by
  refine ⟨?_, own_ladWx K.L⟩
  rw [h.negD]
  apply mem_ladWx
  mem_list

/-! ## The signed entry -/

/-- The entry of comb `c = r31` in round `i`, signed, in the ladder's `T`:
`[hDig B w st c i]P`. -/
theorem hentryI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfigI K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr} {B i c : Nat}
    (inp : HCurveInputsI K C tbl base T B hb st s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r31 = BitVec.ofNat 64 c)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) :
    WP isa (K.hentry hb st i) s fun t =>
      Rk fnClob s t ∧ Unch base (ladWx K.L) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul (hDig B K.w st c i) P) := by
  unfold TCombCfg.hentry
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
  obtain iu : HCurveInputsI K C tbl base T B hb st u :=
    h.keep inp hd (ku.rk (rs' := fnClob)) (by decide) (by rw [mu]; exact Unch.refl _ _ _) syu
  obtain hidx := hIdx_lt B K.w st c i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  refine WP.seq (WP.mono_syms (selectTable_ok K (a := hIdx B K.w st c i + 1) iu.wsr hq4 hz4
    (by omega_using [hown, qx, hqz, qz]) (by omega_using [hown, zr]) qzr
    (Nat.lt_of_lt_of_le h.one_lt hfit) iu.zero hn1 h.n18 hH15 h.row
    (by omega_using [hidx, hHd]) gu (by rw [ku.g]; exact gc) iu.table iu.symbol h.hamb.len h.hamb.lenH hc
    (by have := h.J15; omega_using [this]) hp hfit hd)
    fun v ⟨xv, yv, zv, kv, ov⟩ syv => ?_)
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at xv yv zv
  obtain ov3 := unch_three ov.unch
  obtain ouv : Unch base (ladWx K.L) u.mem v.mem :=
    ov3.cover fun w hw => h.layout.entry_cover w (List.mem_append_right _ hw)
  obtain iv : HCurveInputsI K C tbl base T B hb st v := h.keep iu hd kv (by decide) ouv syv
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
    fun x hx => (rt x hx).trans (oldR x hx), ?_, ?_⟩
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

/-! ## The rounds -/

/-- The signed comb's invariant: `R` represents `[z]P`, `r31 = j`, the
inputs are kept, and only `powClob` and the ladder's writes changed since
`s₀`. -/
structure HInvI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (z : Int) (j : Nat) (s : State) : Prop where
  inp : HCurveInputsI K C tbl base T B hb st s
  lt : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal s.mem base x K.L.M.n < C.p
  rep : Rep C (tmv C K.L.M.n base s K.L.R.x) (tmv C K.L.M.n base s K.L.R.y) (tmv C K.L.M.n base s K.L.R.z)
    (zmul z P)
  r31 : s.gpr .r31 = BitVec.ofNat 64 j
  keep : Rk powClob s₀ s
  unch : Unch base (ladWx K.L) s₀.mem s.mem

/-- `R = R + Q` inlined, from the invariant at `s` and `Q = [z']P` at `v`,
where only `fnClob` and the ladder's writes but `R` changed. -/
theorem hsumI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfigI K C P tbl st hb) (hC : Law C) {s₀ s v : State} {base T : Addr} {B j : Nat} {z z' : Int}
    (I : HInvI K C P tbl base T B hb st s₀ z j s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (kv : Rk fnClob s v) (ov : Unch base (ladWx K.L) s.mem v.mem)
    (rv : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal v.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n)
    (lv : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal v.mem base x K.L.M.n < C.p)
    (pv : Rep C (tmv C K.L.M.n base v K.Q.x) (tmv C K.L.M.n base v K.Q.y) (tmv C K.L.M.n base v K.Q.z)
      (zmul z' P))
    (syv : v.syms = s.syms) :
    WP isa K.addI v fun t => t.syms = v.syms → HInvI K C P tbl base T B hb st s₀ (z + z') j t := by
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain iv : HCurveInputsI K C tbl base T B hb st v := h.keep I.inp hd kv (by decide) ov syv
  obtain hlt : ∀ x ∈ rcbR K.L.S K.L.R K.Q, wordsVal v.mem base x K.L.M.n < C.p := by
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨iv.coeffA ▸ Nat.mod_lt _ hp, iv.coeffB ▸ Nat.mod_lt _ hp,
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
  obtain hP := h.hamb.onP
  unfold TCombCfg.addI
  refine WP.mono_syms (addI_gen h.layout.lad (h.layout.qT ▸ h.layout.apart) hq
    (by rw [h.fieldK, h.fieldM]; exact h.modulus) h.fieldK h.fieldM h.unit iv.wsr hlt)
    fun t ⟨kt, ot, lt, et⟩ syt syt' => ?_
  obtain keep : Rk powClob s₀ t :=
    I.keep.trans ((kv.mono (by decide)).trans (kt.mono (by decide)))
  obtain unchL : Unch base (ladWx K.L) s.mem t.mem :=
    (ov.trans ot).cover fun w hw' => ⟨w, by
      simpa only [List.mem_append, or_self] using hw', Nat.le_refl _, Nat.le_refl _⟩
  refine ⟨h.keep I.inp hd ((kv.mono (by decide)).trans (kt.mono (by decide)) : Rk powClob s t) (by decide)
      unchL (by rw [syt', syv]), lt, ?_, by rw [kt.g, kv.g]; exact I.r31, keep,
    (I.unch.trans unchL).cover fun w hw' => ⟨w, by
      simpa only [List.mem_append, or_self] using hw', Nat.le_refl _, Nat.le_refl _⟩⟩
  obtain pa : Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y)
      (tmv C K.L.M.n base t K.L.R.z) (Spec.Weierstrass.add (zmul z P) (zmul z' P)) := by
    apply hC.add (hC.onCurve_zmul hP z) (hC.onCurve_zmul hP z') rrep pv
    rw [et]
    show rcbAddC C _ _ _ _ _ _ = VG.Proof.Weierstrass.rcbAdd (toM _ _ _) (toM _ _ _) _ _ _ _ _ _
    rw [iv.coeffA, iv.coeffB, toM_mont h.unit, toM_mont h.unit]
  rw [hC.add_zmul hP] at pa
  exact pa

/-- Comb `j - 1` of round `i`: its digit added to `R`. -/
theorem stepHI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfigI K C P tbl st hb) (hC : Law C) {s₀ s : State} {base T : Addr} {B i j : Nat} {z : Int}
    (I : HInvI K C P tbl base T B hb st s₀ z j s) (hi : i < st) (hj : 1 ≤ j) (hJ : j ≤ K.J)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) :
    WP isa (K.stepHI hb st i) s fun t => HInvI K C P tbl base T B hb st s₀ (z + hDig B K.w st (j - 1) i) (j - 1) t := by
  apply WP.of_syms
  unfold TCombCfg.stepHI
  refine WP.seq (wp_decCounter hj I.r31 (WP.block_nil ?_))
  generalize hu : s.write .r31 (BitVec.ofNat 64 (j - 1)) = u
  obtain ku : Kp [.r31] s u := by rw [← hu]; exact Kp.write _ _ (by decide)
  obtain gu : u.gpr .r31 = BitVec.ofNat 64 (j - 1) := by rw [← hu]; simp only [write_gpr, ite_true]
  obtain mu : u.mem = s.mem := by rw [← hu]; rfl
  obtain syu : u.syms = s.syms := by rw [← hu]; rfl
  obtain Iu : HInvI K C P tbl base T B hb st s₀ z (j - 1) u := by
    refine ⟨h.keep I.inp hd (ku.rk (rs' := [.r31])) (by decide) (by rw [mu]; exact Unch.refl _ _ _) syu,
      fun x hx => by rw [mu]; exact I.lt x hx, ?_, gu, I.keep.trans (ku.rk (by decide)), by rw [mu]; exact I.unch⟩
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [mu]; exact I.rep
  refine WP.seq (WP.mono_syms (hentryI_ok K h hC Iu.inp hi (by omega_using [hj, hJ]) gu hd)
    fun v ⟨kv, ov, rv, lv, pv⟩ syv => ?_)
  exact WP.mono_syms (hsumI_ok K h hC Iu hd kv ov rv lv pv syv) fun t ht syt _ => ht syt

/-- `r31 = v` keeps the invariant. -/
theorem HInvI.setR31 {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfigI K C P tbl st hb) {s₀ s : State} {base T : Addr} {B j v : Nat} {z : Int}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (I : HInvI K C P tbl base T B hb st s₀ z j s) (hv : v < 2 ^ 15) :
    WP isa (.block [.li .r31 v]) s fun t => HInvI K C P tbl base T B hb st s₀ z v t := by
  refine wp_step (exec_li hv) (WP.block_nil ?_)
  obtain ku : Kp [.r31] s (s.write .r31 (BitVec.ofNat 64 v)) := Kp.write _ _ (by decide)
  refine ⟨h.keep I.inp hd (ku.rk (rs' := [.r31])) (by decide) (Unch.refl _ _ _) rfl,
    fun x hx => I.lt x hx, I.rep, by simp only [write_gpr, ite_true], I.keep.trans (ku.rk (by decide)), I.unch⟩

/-- The slots of `R` and the entry's, from the layout: aligned, in the
working space and apart. -/
theorem _root_.VG.Proof.Weierstrass.PPC64LE.TComb.LayoutI.rq {K : TCombCfg} (h : LayoutI K) :
    (∀ d ∈ [K.Q.x, K.Q.y, K.Q.z, K.L.R.x, K.L.R.y, K.L.R.z], d % 4 = 0) ∧
    (∀ d ∈ [K.Q.x, K.Q.y, K.Q.z, K.L.R.x, K.L.R.y, K.L.R.z], d + 8 * K.L.M.n ≤ 8192) ∧
    (K.L.R.x + 8 * K.L.M.n ≤ K.L.R.y ∨ K.L.R.y + 8 * K.L.M.n ≤ K.L.R.x) ∧
    (K.L.R.x + 8 * K.L.M.n ≤ K.L.R.z ∨ K.L.R.z + 8 * K.L.M.n ≤ K.L.R.x) ∧
    (K.L.R.y + 8 * K.L.M.n ≤ K.L.R.z ∨ K.L.R.z + 8 * K.L.M.n ≤ K.L.R.y) ∧
    (K.Q.x + 8 * K.L.M.n ≤ K.Q.y ∨ K.Q.y + 8 * K.L.M.n ≤ K.Q.x) ∧
    (K.Q.x + 8 * K.L.M.n ≤ K.Q.z ∨ K.Q.z + 8 * K.L.M.n ≤ K.Q.x) ∧
    (K.Q.y + 8 * K.L.M.n ≤ K.Q.z ∨ K.Q.z + 8 * K.L.M.n ≤ K.Q.y) ∧
    (∀ d ∈ [K.L.R.x, K.L.R.y, K.L.R.z], ∀ e ∈ [K.Q.x, K.Q.y, K.Q.z],
      d + 8 * K.L.M.n ≤ e ∨ e + 8 * K.L.M.n ≤ d) := by
  obtain ⟨hown, lo, hqy, hqz, qap, -, -⟩ := h.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo qap
  obtain ⟨⟨rx, rx4⟩, ⟨ry, ry4⟩, ⟨rz, rz4⟩, ⟨qx, qx4⟩, ⟨qy, qy4⟩, ⟨qz, qz4⟩, -, -, -, -⟩ := lo
  obtain ⟨qrx, qry, qrz, -, -⟩ := qap
  obtain hn := h.lad.lay.rne
  obtain hp : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], ∀ y ∈ [K.L.R.x, K.L.R.y, K.L.R.z], x ≠ y →
      x + 8 * K.L.M.n ≤ y ∨ y + 8 * K.L.M.n ≤ x := fun x hx y hy hne =>
    h.lad.lay.lay.apart x y (ladPts_slots K.L x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h | h <;> simp [h]))
      (ladPts_slots K.L y (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; rcases hy with h | h | h <;> simp [h])) hne
  obtain ⟨rxy, rxz, ryz⟩ := hn
  refine ⟨?_, ?_, hp _ (by simp) _ (by simp) rxy, hp _ (by simp) _ (by simp) rxz, hp _ (by simp) _ (by simp) ryz,
    by omega_using [hqy], by omega_using [hqz], by omega_using [hqy, hqz], ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨qx4, qy4, qz4, rx4, ry4, rz4⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega_using [hown, rx, ry, rz, qx, qy, qz]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega_using [hqy, hqz, qrx, qry, qrz]

/-- `R = 2 R`: `Q = R`, then `R = R + Q`. -/
theorem dblHI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfigI K C P tbl st hb) (hC : Law C) {s₀ s : State} {base T : Addr} {B j : Nat} {z : Int}
    (I : HInvI K C P tbl base T B hb st s₀ z j s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) :
    WP isa K.dblHI s fun t => HInvI K C P tbl base T B hb st s₀ (2 * z) j t := by
  apply WP.of_syms
  unfold TCombCfg.dblHI
  obtain ⟨al, le, rxy, rxz, ryz, qxy, qxz, qyz, rq⟩ := h.layout.rq
  obtain ⟨-, -, hqy', hqz', -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at al le
  obtain ⟨qx4, qy4, qz4, rx4, ry4, rz4⟩ := al
  have nowrap := I.inp.wsr.nowrap
  refine WP.seq (WP.mono_syms (copyPt_ok I.inp.wsr.ws I.inp.wsr.at3 (n := K.L.M.n) (o := K.Q) (a := K.L.R)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨qx4, qy4, qz4, rx4, ry4, rz4⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact le)
    ⟨qxy, qxz, qyz⟩
    (fun d hd e he => (rq e he d hd).symm))
    fun u ⟨qx, qy, qz, ku, outs⟩ syu => ?_)
  have U : Unch base [(K.Q.x, 8 * K.L.M.n), (K.Q.y, 8 * K.L.M.n), (K.Q.z, 8 * K.L.M.n)] s.mem u.mem := outs
  obtain ou : Unch base (ladWx K.L) s.mem u.mem := U.cover fun w hw' => by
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
      rcases hx with rfl | rfl | rfl <;> omega_using [le])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨rq x hx _ (by simp), rq x hx _ (by simp), rq x hx _ (by simp)⟩
  refine WP.mono_syms (hsumI_ok K h hC (z' := z) I hd (ku.rk (by decide)) ou ru ?_ ?_ syu) fun t ht syt _ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [qx, qy, qz]
    exact ⟨I.lt _ (by simp), I.lt _ (by simp), I.lt _ (by simp)⟩
  · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [qx, qy, qz]; exact I.rep
  · obtain I' := ht syt
    rw [← Int.two_mul] at I'
    exact I'

/-- A round's combs from `n` down: their digits added to `R`. -/
theorem roundLoopI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfigI K C P tbl st hb) (hC : Law C) {s₀ : State} {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hi : i < st) {z₀ : Int} {n : Nat} (hn1 : 1 ≤ n) (hnn : n ≤ K.J) {s : State}
    (I : HInvI K C P tbl base T B hb st s₀ (z₀ + hPartT B K.w st K.J i n) n s) :
    WP isa (.loop (K.stepHI hb st i) more) s fun t =>
      HInvI K C P tbl base T B hb st s₀ (z₀ + hRound B K.w st K.J i) 0 t := by
  obtain hJ := h.J15
  exact countLoop_ok (Inv := fun j t => HInvI K C P tbl base T B hb st s₀ (z₀ + hPartT B K.w st K.J i j) j t)
    (fun j t I => I.r31)
    (fun j t h1 h2 I => WP.mono (stepHI_ok K h hC I hi h1 (Nat.le_trans h2 hnn) hd) fun t' I' => by
        have e : z₀ + hPartT B K.w st K.J i j + hDig B K.w st (j - 1) i = z₀ + hPartT B K.w st K.J i (j - 1) := by
          rw [hPartT_step h1 (Nat.le_trans h2 hnn)]; omega_using []
        rw [e] at I'; exact I')
    (fun t I => by rw [hPartT_zero] at I; exact I) hn1 (by omega_using [hnn, hJ]) I

/-- The rounds `i - 1` down to `0`, each after a doubling: from `R = [hHi i]P`,
`R = [hHi 0]P`. -/
theorem roundsHI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfigI K C P tbl st hb) (hC : Law C) {s₀ : State} {base T : Addr} {B : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) :
    ∀ i, i < st → ∀ {j : Nat} {s : State}, HInvI K C P tbl base T B hb st s₀ (hHi B K.w st K.J i) j s →
      WP isa (K.roundsHI hb st i) s fun t => ∃ j', HInvI K C P tbl base T B hb st s₀ (hHi B K.w st K.J 0) j' t
  | 0, _, j, s, I => WP.block_nil ⟨j, I⟩
  | i + 1, hi, j, s, I => by
    rw [TCombCfg.roundsHI]
    refine WP.seq (WP.mono (dblHI_ok K h hC I hd) fun s₁ I₁ => ?_)
    refine WP.seq (WP.mono (I₁.setR31 h hd h.J15) fun s₂ I₂ => ?_)
    obtain I₂' : HInvI K C P tbl base T B hb st s₀
        (2 * hHi B K.w st K.J (i + 1) + hPartT B K.w st K.J i K.J) K.J s₂ := by
      rw [hPartT_top, Int.add_zero]; exact I₂
    refine WP.seq (WP.mono (roundLoopI_ok K h hC hd (by omega_using [hi])
      (by have := h.J2; omega_using [this]) (Nat.le_refl _) I₂') fun s₃ I₃ => ?_)
    rw [show 2 * hHi B K.w st K.J (i + 1) + hRound B K.w st K.J i = hHi B K.w st K.J i by
      rw [hHi_step (r := i) (by omega_using [hi])]; omega_using []] at I₃
    exact roundsHI_ok K h hC hd i (by omega_using [hi]) I₃

/-- The signed comb with the addition inlined: `R = [hHi 0]P` from the
`w st J` bits of `B` at `hb`, reduced, with only the registers of `powClob`
and the ladder's writes changed. -/
theorem combHI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfigI K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr} {B : Nat} (hw : WsReg s base)
    (ht : TableMem s T (tableWords K C tbl)) (sym : s.syms K.tsym = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p) :
    WP isa (K.combHI hb st) s fun t =>
      Rk powClob s t ∧ Unch base (ladWx K.L) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (zmul (hHi B K.w st K.J 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combHI
  obtain ⟨al, le, rxy, rxz, ryz, -, -, -, rq⟩ := h.layout.rq
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at al le
  obtain ⟨qx4, qy4, qz4, rx4, ry4, rz4⟩ := al
  have nowrap := hw.nowrap
  have hJ := h.J15
  have hJ2 := h.J2
  -- `r31 = J - 1`.
  refine WP.seq (wp_step (exec_li (by omega_using [hJ])) (WP.block_nil ?_))
  generalize hu' : s.write .r31 (BitVec.ofNat 64 (K.J - 1)) = u'
  obtain ku' : Kp [.r31] s u' := by rw [← hu']; exact Kp.write _ _ (by decide)
  obtain gu' : u'.gpr .r31 = BitVec.ofNat 64 (K.J - 1) := by rw [← hu']; simp only [write_gpr, ite_true]
  obtain mu' : u'.mem = s.mem := by rw [← hu']; rfl
  obtain syu' : u'.syms = s.syms := by rw [← hu']; rfl
  obtain iu : HCurveInputsI K C tbl base T B hb st u' := by
    refine ⟨hw.of_kp ku', ?_, by rw [syu']; exact sym, by rw [mu']; exact zero, by rw [mu']; exact bits,
      by rw [mu']; exact coeffA, by rw [mu']; exact coeffB⟩
    exact ht.unch (by rw [(ku'.rk (rs' := [.r31])).rd, (ku'.rk (rs' := [.r31])).wr])
      (show Unch base (ladWx K.L) s.mem u'.mem by rw [mu']; exact Unch.refl _ _ _)
      (fun w hw' => by have := h.layout.wx w hw'; omega_using [this]) hd
  -- The first entry, to `R`.
  refine WP.seq (WP.mono_syms (hentryI_ok K h hC iu (i := st - 1) (c := K.J - 1) (by have := h.st1; omega_using [this])
    (by omega_using [hJ2]) gu' hd) fun v ⟨kv, ov, rv, lv, pv⟩ syv => ?_)
  obtain wv := iu.wsr.of_rk kv
  refine WP.seq (WP.mono_syms (copyPt_ok wv.ws wv.at3 (n := K.L.M.n) (o := K.L.R) (a := K.Q)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨rx4, ry4, rz4, qx4, qy4, qz4⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨le.2.2.2.1, le.2.2.2.2.1, le.2.2.2.2.2, le.1, le.2.1, le.2.2.1⟩)
    ⟨rxy, rxz, ryz⟩ rq)
    fun w ⟨wx, wy, wz, kw, outs⟩ syw => ?_)
  have Uw : Unch base [(K.L.R.x, 8 * K.L.M.n), (K.L.R.y, 8 * K.L.M.n), (K.L.R.z, 8 * K.L.M.n)] v.mem w.mem := outs
  obtain I₅ : HInvI K C P tbl base T B hb st s
      (2 * hHi B K.w st K.J (st - 1 + 1) + hPartT B K.w st K.J (st - 1) (K.J - 1)) (K.J - 1) w := by
    rw [Nat.sub_add_cancel h.st1, hHi_top, Int.mul_zero, Int.zero_add,
      hPartT_step (by omega_using [hJ2]) (Nat.le_refl _), hPartT_top, Int.add_zero]
    obtain unchW : Unch base (ladWx K.L) v.mem w.mem := Uw.cover fun r hr => by
      rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hr
      exact ⟨r, by rcases hr with rfl | rfl | rfl <;> exact mem_ladWx (by mem_list), Nat.le_refl _, Nat.le_refl _⟩
    obtain unchL : Unch base (ladWx K.L) u'.mem w.mem :=
      (ov.trans unchW).cover fun r hr => ⟨r, by
        simpa only [List.mem_append, or_self] using hr, Nat.le_refl _, Nat.le_refl _⟩
    obtain kvw : Rk fnClob u' w := kv.trans (kw.rk (by decide))
    refine ⟨h.keep iu hd kvw (by decide) unchL (by rw [syw, syv]), ?_, ?_, ?_,
      (ku'.rk (by decide)).trans (kvw.mono (by decide)), by rw [← mu']; exact unchL⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [wx, wy, wz]
      exact ⟨lv _ (by simp), lv _ (by simp), lv _ (by simp)⟩
    · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
      rw [wx, wy, wz]; exact pv
    · rw [kw.g, kv.g]; exact gu'
  -- The rounds.
  refine WP.seq (WP.mono (roundLoopI_ok K h hC hd (by have := h.st1; omega_using [this]) (by omega_using [hJ2])
    (by omega_using []) I₅) fun s₆ I₆ => ?_)
  rw [show 2 * hHi B K.w st K.J (st - 1 + 1) + hRound B K.w st K.J (st - 1) = hHi B K.w st K.J (st - 1) by
    rw [hHi_step (r := st - 1) (by have := h.st1; omega_using [this])]; omega_using []] at I₆
  exact WP.mono (roundsHI_ok K h hC hd (st - 1) (by have := h.st1; omega_using [this]) I₆)
    fun t ⟨_, I'⟩ _ => ⟨I'.keep, I'.unch, I'.lt, I'.rep⟩

end VG.Proof.Weierstrass.PPC64LE.TCombHI
