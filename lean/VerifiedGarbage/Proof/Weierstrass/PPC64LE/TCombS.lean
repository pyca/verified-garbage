module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombS
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombC
public import VerifiedGarbage.Proof.Weierstrass.HambShort
public import VerifiedGarbage.Proof.Weierstrass.JacMaddAny
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Mont.PPC64LE.Row
import VerifiedGarbage.Proof.Weierstrass.Env

/-!
# Hamburg's signed comb with one accumulator and a narrower top comb, on PPC64LE

`combS` (`Impl/Weierstrass/PPC64LE/TCombS.lean`): two rounds of `J` combs of
`w` teeth and a top comb of `w'`, the rounds' widths `ts = J × w ++ [w']`
(`Proof/Weierstrass/HambShort.lean`), into one Jacobian accumulator in the
point functions' `P`. Every addition is the incomplete mixed one
(`jmaddPA_ok`, `InvJ.maddAny`, for any `a`), exact by `gamb_r1` and `gamb_r0`
but the last, which the caller's `LastSafe` makes exact; the one doubling is
dbl-2007-bl's, for any `a` (`dblAP_ok`, `InvJ.dblAny`). The top comb's entry
is read by the comb of `w'` teeth from row `J 2^(w - w')` of the table in rows
of `2^(w' - 1)` entries (`hentryT_ok`).
-/

-- separate module: the comb of one accumulator and a narrower top comb, which only the generators of the
-- curves on it use.

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE.TCombS

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Point
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Point VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb
  VG.Proof.Weierstrass.PPC64LE.TCombH VG.Proof.Weierstrass.PPC64LE.TCombA VG.Proof.Weierstrass.PPC64LE.TCombC
open VG.Impl.Weierstrass.Point (elemBytes ownAt aAt b3At oAt pAt qAt)
open VG.Impl.Weierstrass.PPC64LE.Mont (own)
open Spec.Weierstrass

/-! ## The doubling for any `a`, in place -/

/-- `dblJAIP` on the numbered slots of `ofN`: the point at `6, 7, 8`, `a` at `9`. -/
def dblAN : List FOp := dblJAIP ⟨9, 10, 0, 1, 2, 3, 4, 5⟩ ⟨6, 7, 8⟩

theorem dblAN_out : ∀ op ∈ dblAN, op.out < 9 := by decide

theorem dblAN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps dblAN e 6, runOps dblAN e 7, runOps dblAN e 8) = dblJAF (e 9) (e 6) (e 7) (e 8) := by
  simp only [dblAN, dblJAIP, runOps, List.foldl, FOp.run, Fun.update_apply, dblJAF, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- `p = 2 p` in place, by `dblJAIP`, on slots as `RcbApart` has them. -/
theorem dblA_runA {F : Type _} [Lean.Grind.CommRing F] {S : RcbSlots} {d q p : Pt} (h : RcbApart S d q p)
    (E : Nat → F) :
    (runOps (dblJAIP S p) E p.x, runOps (dblJAIP S p) E p.y, runOps (dblJAIP S p) E p.z) =
      dblJAF (E S.a) (E p.x) (E p.y) (E p.z) := by
  have key := runOps_rename (rcbσ S d q p) dblAN E fun op hop => h.inj (dblAN_out op hop)
  show (runOps (dblAN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 6),
      runOps (dblAN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 7),
      runOps (dblAN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 8)) =
    dblJAF (E (rcbσ S d q p 9)) (E (rcbσ S d q p 6)) (E (rcbσ S d q p 7)) (E (rcbσ S d q p 8))
  rw [congrFun key 6, congrFun key 7, congrFun key 8]
  exact dblAN_run (fun y => E (rcbσ S d q p y))

theorem dblAP_okW : OpsOkW rIds (dblJAIP sId pId) := ⟨by decide, by decide, by decide, by decide⟩

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

theorem eb_A (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 9 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base (aAt K.L.M.n) K.L.M.n) := by
  rw [Eb, enc_9]

/-- `P = 2 P` in place, on any curve. -/
theorem dblAP_ok (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} (hA : onCurve C A = true)
    (jp : JAt K C base s K.P A) (lq : PLt K C base s.mem K.Q) :
    WP isa (opsCall K.F "jdbla" (dblJAIP sId pId)) s fun t => Rk fnClob s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PV K t.mem base K.O = PV K s.mem base K.O ∧ JAt K C base t K.P (Spec.Weierstrass.add A A) := by
  refine WP.mono (callW4_ok h.layout iv.wsr h.fieldM h.fieldK h.modulus h.odd "jdbla" dblAP_okW
    (bounds8 h iv jp.1 lq)) fun t ⟨kt, ut, rt, qt, ot, _, vt⟩ =>
      ⟨kt, ut, rt, qt, ot (by decide), pLt_of fun j h1 h2 => (vt j h2 (by
        simp only [dblJAIP, sId, pId, validAfter, FOp.out, rIds, List.mem_cons, List.not_mem_nil, or_false]
        omega_using [h1, h2])).1, ?_⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r := dblA_runA (F := Fin C.p) (S := sId) apartP (Eb K.L.M.n C.p false s.mem base)
  obtain ea : Eb K.L.M.n C.p false s.mem base sId.a = Fin.ofNat C.p C.a := by
    show Eb K.L.M.n C.p false s.mem base 9 = _
    rw [eb_A, iv.coeffA, toM_mont h.unit]
  rw [ea] at r
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [← eb_P0, ← eb_P1, ← eb_P2, e3, e4, e5]
  obtain d := InvJ.dblAny hC hA (by rw [eb_P0, eb_P1, eb_P2]; exact jp.2 :
    InvJ C (Eb K.L.M.n C.p false s.mem base 3) (Eb K.L.M.n C.p false s.mem base 4)
      (Eb K.L.M.n C.p false s.mem base 5) A)
  rw [show (runOps (dblJAIP sId pId) (Eb K.L.M.n C.p false s.mem base) 3) = _ from r.1,
    show (runOps (dblJAIP sId pId) (Eb K.L.M.n C.p false s.mem base) 4) = _ from r.2.1,
    show (runOps (dblJAIP sId pId) (Eb K.L.M.n C.p false s.mem base) 5) = _ from r.2.2]
  exact d

/-- `P = P + Q` in place by the incomplete Jacobian mixed addition, on any
curve, for `P` neither `O` nor the entry. -/
theorem jmaddPA_ok (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A E : Point C}
    (hA : onCurve C A = true) (hE : onCurve C E = true)
    (jp : JAt K C base s K.P A) (qa : QAt K C base s E) (hA0 : A ≠ .infinity) (hne : A ≠ E) :
    WP isa (opsCall K.F "jmadd" (jmaddIP sId pId qId)) s fun t => Rk fnClob s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PV K t.mem base K.O = PV K s.mem base K.O ∧ JAt K C base t K.P (Spec.Weierstrass.add A E) := by
  refine WP.mono (callW4_ok h.layout iv.wsr h.fieldM h.fieldK h.modulus h.odd "jmadd" jmaddP_okW
    (bounds8 h iv jp.1 qa.1.1)) fun t ⟨kt, ut, rt, qt, ot, _, vt⟩ =>
      ⟨kt, ut, rt, qt, ot (by decide), pLt_of fun j h1 h2 => (vt j h2 (by
        simp only [jmaddIP, sId, pId, qId, validAfter, FOp.out, rIds, List.mem_cons, List.not_mem_nil, or_false]
        omega_using [h1, h2])).1, ?_⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r : (runOps (jmaddIP sId pId qId) (Eb K.L.M.n C.p false s.mem base) 3, runOps (jmaddIP sId pId qId) (Eb K.L.M.n C.p false s.mem base) 4,
      runOps (jmaddIP sId pId qId) (Eb K.L.M.n C.p false s.mem base) 5) =
      maddJF (Eb K.L.M.n C.p false s.mem base 3) (Eb K.L.M.n C.p false s.mem base 4) (Eb K.L.M.n C.p false s.mem base 5) (Eb K.L.M.n C.p false s.mem base 6) (Eb K.L.M.n C.p false s.mem base 7) :=
    jmaddIP_runA apartP _
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  rw [eb_P0, r.1] at e3
  rw [eb_P1, r.2.1] at e4
  rw [eb_P2, r.2.2] at e5
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [e3, e4, e5, eb_P0, eb_P1, eb_P2, eb_Q0 h.layout, eb_Q1 h.layout]
  obtain eE := entry_affine hC qa.2.2 qa.1.2
  subst eE
  exact InvJ.maddAny hC hA hE jp.2 (invJ_z_ne jp.2 hA0) hne

/-! ## The top comb's entry -/

private theorem layH_linS {k : Nat} (hk3 : 3 ≤ k) (hk6 : k ≤ 6) :
    ownAt k + 64 + 6 * elemBytes k = own k ∧ own k + 64 * k = 4096 ∧ elemBytes k = 8 * k ∧
    b3At k + elemBytes k = ownAt k ∧ aAt k + elemBytes k = b3At k ∧
    qAt k + 3 * elemBytes k = aAt k ∧ pAt k + 3 * elemBytes k = qAt k ∧
    oAt k + 3 * elemBytes k = pAt k ∧ 1000 ≤ oAt k :=
  let ⟨a, b, c, d, e, f, g, h, i, _⟩ := lay_nums hk3 hk6
  ⟨a, b, c, d, e, f, g, h, i⟩

/-- `HConfig`'s side conditions of a comb's code, without its table's: those
the signed entry needs, for the top comb of `w'` teeth (`J = 1`). -/
structure TConfig (K : TCombCfg) (C : Curve) (st hb : Nat) : Prop where
  layout : Layout K
  fieldK : K.F.k = K.L.M.n
  fieldM : K.F.m = C.p
  modulus : ModOk K.L.M.n C.p
  unit : UnitMod C.p (2 ^ (64 * K.L.M.n))
  one_lt : K.one < C.p
  one : toM C.p (2 ^ (64 * K.L.M.n)) K.one = 1
  w2 : 2 ≤ K.w
  w9 : K.w < 9
  J15 : K.J < 2 ^ 15
  ws15 : K.w * st < 2 ^ 15
  bitsEnd : hb + K.w * st * K.J ≤ 4096
  bitsApart : ∀ r ∈ writes K, hb + K.w * st * K.J ≤ r.1 ∨ r.1 + r.2 ≤ hb
  row : 16 * K.L.M.n * K.H < 2 ^ 15

theorem TConfig.loopApart {K : TCombCfg} {C : Curve} {st hb : Nat} (h : TConfig K C st hb) :
    ∀ r ∈ loopWrites K, hb + K.w * st * K.J ≤ r.1 ∨ r.1 + r.2 ≤ hb := by
  intro r hr
  obtain ⟨t, ht, h1, h2⟩ := h.layout.loop_cover r hr
  rcases h.bitsApart t ht with e | e
  · exact .inl (by omega_using [e, h1])
  · exact .inr (by omega_using [e, h2])

theorem TConfig.keep {K : TCombCfg} {C : Curve} {st hb : Nat} (h : TConfig K C st hb) {base T : Addr}
    {ws : List (BitVec 64)} {B a b : Nat} {s t : State} {rs : List Reg}
    (i : HInputs K base T ws B hb (K.w * st * K.J) a b s)
    (hd : Region.Disjoint ⟨T, 8 * ws.length⟩ ⟨base, 8192⟩)
    (keep : Rk rs s t) (r3 : Reg.r3 ∉ rs) (mem : Unch base (loopWrites K) s.mem t.mem)
    (syms : t.syms = s.syms) : HInputs K base T ws B hb (K.w * st * K.J) a b t :=
  i.keep h.layout h.loopApart (by have := h.bitsEnd; omega_using [this]) hd keep r3 mem syms

theorem hentryT_ok (K : TCombCfg) {C : Curve} {P : Point C} {F : List (List (Nat × Nat))} {st hb : Nat}
    (h : TConfig K C st hb) (hC : Law C) {s : State} {base T : Addr} {ws : List (BitVec 64)} {B i c j J' a b : Nat}
    (inp : HInputs K base T ws B hb (K.w * st * K.J) a b s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r31 = BitVec.ofNat 64 c)
    (hd : Region.Disjoint ⟨T, 8 * ws.length⟩ ⟨base, 8192⟩)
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
  obtain hl := layH_linS h.layout.point.k3 h.layout.point.k6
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
  obtain iu : HInputs K base T ws B hb (K.w * st * K.J) a b u :=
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
  obtain iv : HInputs K base T ws B hb (K.w * st * K.J) a b v := h.keep iu hd kv (by decide) ouv syv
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


end

/-! ## The rounds -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {hb hbT : Nat}

/-- Before comb `j - 1` of a round (`r31 = j`): the inputs of the full combs
(`K`) and of the top comb (`Kt`, of `B'` at `hbT`) kept, `P` holding a
Jacobian triple of `[z]P`, `Q` below `p`. -/
structure SInv (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (Kt : TCombCfg)
    (ws : List (BitVec 64)) (base T : Addr) (B B' hb hbT : Nat) (s₀ : State) (z : Int) (j : Nat) (s : State) :
    Prop where
  ab : ABase K C tbl base T B hb 2 s₀ s
  top : HInputs Kt base T ws B' hbT (Kt.w * 2 * Kt.J) (C.a * 2 ^ (64 * K.L.M.n) % C.p)
    ((CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p) s
  r31 : s.gpr .r31 = BitVec.ofNat 64 j
  acc : JAt K C base s K.P (zmul z P)
  q : QOk K C base s

/-- `SInv` after a step that changed only `fnClob` and `loopWrites`. -/
theorem SInv.next (h : HConfig K C P tbl 2 hb) {Kt : TCombCfg} (hT : TConfig Kt C 2 hbT)
    (hLw : loopWrites Kt = loopWrites K) {ws : List (BitVec 64)} {base T : Addr} {B B' : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * ws.length⟩ ⟨base, 8192⟩)
    {s₀ s t : State} {z z' : Int} {j j' : Nat} (I : SInv K C P tbl Kt ws base T B B' hb hbT s₀ z j s)
    (k : Rk powClob s t) (U : Unch base (loopWrites K) s.mem t.mem) (sy : t.syms = s.syms)
    (g : t.gpr .r31 = BitVec.ofNat 64 j') (ja : JAt K C base t K.P (zmul z' P)) (lq : QOk K C base t) :
    SInv K C P tbl Kt ws base T B B' hb hbT s₀ z' j' t :=
  ⟨I.ab.next h hd k U sy, hT.keep I.top hdw k (by decide) (by rw [hLw]; exact U) sy, g, ja, lq⟩

/-- Comb `j - 1` of round `i`: `r31 -= 1`, its entry added to `P`, for a sum
`[z]P` neither `O` nor the entry. -/
theorem stepS_ok (h : HConfig K C P tbl 2 hb) (hC : Law C) {Kt : TCombCfg} (hT : TConfig Kt C 2 hbT)
    (hLw : loopWrites Kt = loopWrites K) {ws : List (BitVec 64)} {base T : Addr} {B B' i j : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * ws.length⟩ ⟨base, 8192⟩)
    {s₀ s : State} {z : Int} (I : SInv K C P tbl Kt ws base T B B' hb hbT s₀ z j s)
    (hi : i < 2) (hj : 1 ≤ j) (hJ : j ≤ K.J)
    (h0 : zmul z P ≠ .infinity) (hne : zmul z P ≠ zmul (hDig B K.w 2 (j - 1) i) P) :
    WP isa (K.stepS hb i) s fun t =>
      SInv K C P tbl Kt ws base T B B' hb hbT s₀ (z + hDig B K.w 2 (j - 1) i) (j - 1) t := by
  apply WP.of_syms
  unfold TCombCfg.stepS
  refine WP.seq (wp_decCounter hj I.r31 (WP.block_nil ?_))
  generalize hu : s.write .r31 (BitVec.ofNat 64 (j - 1)) = u
  obtain ku : Kp [.r31] s u := by rw [← hu]; exact Kp.write _ _ (by decide)
  obtain gu : u.gpr .r31 = BitVec.ofNat 64 (j - 1) := by rw [← hu]; simp only [write_gpr, ite_true]
  obtain mu : u.mem = s.mem := by rw [← hu]; rfl
  obtain syu : u.syms = s.syms := by rw [← hu]; rfl
  obtain Iu : SInv K C P tbl Kt ws base T B B' hb hbT s₀ z (j - 1) u :=
    I.next h hT hLw hd hdw (ku.rk (by decide)) (by rw [mu]; exact Unch.refl _ _ _) syu gu
      (I.acc.congr (by rw [mu])) (I.q.congr (by rw [mu]))
  obtain hP := h.hamb.onP
  refine WP.seq (WP.mono_syms (hentry_ok K h hC Iu.ab.inp hi (by omega_using [hj, hJ]) gu hd)
    fun v ⟨kv, ov, _, lv, pv, zv, pk⟩ syv => ?_)
  obtain iv := h.keep Iu.ab.inp hd kv (by decide) ov syv
  obtain epv : PV K v.mem base K.P = PV K u.mem base K.P := PV.of_words fun x hx => pk x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)
  obtain qv : QAt K C base v (zmul (hDig B K.w 2 (j - 1) i) P) := ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  refine WP.mono_syms (jmaddPA_ok h hC iv (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
    (Iu.acc.congr epv) qv h0 hne) fun t ⟨kt, ut, _, qt, _, pt⟩ syt _ => ?_
  refine Iu.next h hT hLw hd hdw ((kv.mono (by decide)).trans (kt.mono (by decide)))
    (unch_lw ov ut) (by rw [syt, syv]) (by rw [kt.g, kv.g]; exact gu) ?_ (qv.1.congr qt)
  rw [← hC.add_zmul hP]; exact pt

end

end VG.Proof.Weierstrass.PPC64LE.TCombS
