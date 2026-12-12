module

public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombA
public import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Weierstrass.Arm.Loop
import VerifiedGarbage.Proof.Framework.Arm.Syms

/-!
# Hamburg's signed comb with one accumulator and no tail, on 32-bit ARM

`combS` (`Impl/Weierstrass/Arm/TCombH.lean`): two rounds, each round's combs
from the top down, into the point functions' `P` in Jacobian coordinates
(`SInv`): the first entry loaded, every other added in place by the incomplete
mixed addition, `P` doubled between the rounds, then to homogeneous
coordinates and `R = P`. For `2^N < 2 n` (`HSafe2`), every addition is of
points neither `O` nor equal (`hamb2_r1`, `hamb2_r0`) but the last, which is
when `n ∤ hHi 0 - 2 d` for the last comb's digit `d` (`hamb2_last`); with
`n ∤ hHi 0` too (`SGood`), `R = [hHi 0]P` (`combS_ok`). Whatever the scalar,
`R`'s words are reduced: the caller sets the result where `SGood` fails.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.Arm.TCombS

open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.Weierstrass.Arm.Point VG.Impl.Mont.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.X25519.Arm
open VG.Proof.Weierstrass.Arm.Point VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH
open VG.Proof.Weierstrass.Arm.TCombA
open Spec.Weierstrass

/-- What the comb of two rounds needs of the curve: `a = -3`, `[n]G = O`, `n`
prime and odd, and `2^N < 2 n` for its `N = 2 w J` bits. -/
structure HSafe2 (C : Curve) (J w : Nat) : Prop where
  am3 : AM3 C
  nG : mul C.n (G C) = .infinity
  n0 : 0 < C.n
  cop : ∀ m, 0 < m → m < C.n → Nat.gcd m C.n = 1
  odd : C.n % 2 = 1
  bound : 2 ^ (J * w * 2) < 2 * C.n

/-- The scalars whose `[k]G` the comb gives: its last addition is of distinct
points, and the sum is not `O`. -/
def SGood (C : Curve) (B w J : Nat) : Prop :=
  ¬ (C.n : Int) ∣ (hHi B w 2 J 0 - 2 * hDig B w 2 0 0) ∧ ¬ (C.n : Int) ∣ hHi B w 2 J 0

section
variable {C : Curve} {J w : Nat}

/-- Distinct multiples, from `n ∤ a - b`. -/
theorem zmul_ne_of {P : Point C} (hC : Law C) (hP : onCurve C P = true) (h2 : Spec.Weierstrass.add P P = G C)
    (hS : HSafe2 C J w) {a b : Int} (h : ¬ (C.n : Int) ∣ a - b) : zmul a P ≠ zmul b P := fun e =>
  h (hC.zmul_dvd_half hP h2 hS.nG hS.n0 hS.cop e)

/-- Not `O`, from `n ∤ a`. -/
theorem zmul_ne_inf_of {P : Point C} (hC : Law C) (hP : onCurve C P = true) (h2 : Spec.Weierstrass.add P P = G C)
    (hS : HSafe2 C J w) {a : Int} (h : ¬ (C.n : Int) ∣ a) : zmul a P ≠ .infinity := by
  intro e
  refine zmul_ne_of hC hP h2 hS (a := a) (b := 0) (by rw [Int.sub_zero]; exact h) ?_
  rw [e]
  show _ = (if (0 : Int) ≤ 0 then mul (0 : Int).toNat P else _)
  rw [ite_eq_left (Int.le_refl 0)]
  show _ = mul 0 P
  rw [Spec.Weierstrass.mul]; simp

end

/-! ## The point functions, where the accumulator's value may be lost -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- `P = P + Q` in place: `P`'s words reduced, and its value where `g` makes
the addition exact. -/
theorem jmaddPG_ok (h : HConfig K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A E : Point C} {g : Prop}
    (hA : onCurve C A = true) (hE : onCurve C E = true) (lp : PLt K C base s.mem K.P)
    (jp : g → JAt K C base s K.P A) (qa : QAt K C base s E) (hsafe : g → A ≠ .infinity ∧ A ≠ E) :
    WP isa (opsCall K.F "jmadd" (jmaddIP sId pId qId) K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem K.P ∧ (g → JAt K C base t K.P (Spec.Weierstrass.add A E)) := by
  refine WP.mono (callW4_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "jmadd" jmaddP_okW
    (bounds8 h iv lp qa.1.1)) fun t ⟨kt, ut, rt, qt, _, _, vt⟩ => ?_
  obtain lt : PLt K C base t.mem K.P := pLt_of fun j h1 h2 => (vt j h2 (by
    simp only [jmaddIP, sId, pId, qId, validAfter, FOp.out, rIds, List.mem_cons, List.not_mem_nil, or_false]
    omega_using [h1, h2])).1
  refine ⟨kt, ut, rt, qt, lt, fun hg => ⟨lt, ?_⟩⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r := jmaddIP_run (Eb K.L.M.n C.p false s.mem base)
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  rw [eb_P0, r.1] at e3
  rw [eb_P1, r.2.1] at e4
  rw [eb_P2, r.2.2] at e5
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [e3, e4, e5, eb_P0, eb_P1, eb_P2, eb_Q0 h.qBase, eb_Q1 h.qBase]
  obtain eE := entry_affine hC qa.2.2 qa.1.2
  subst eE
  obtain ⟨hA0, hne⟩ := hsafe hg
  exact InvJ.madd hC ha3 hA hE (jp hg).2 (invJ_z_ne (jp hg).2 hA0) hne

/-- `P = 2 P` in place: `P`'s words reduced, and its value where `g`. -/
theorem dblPG_ok (h : HConfig K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} {g : Prop} (hA : onCurve C A = true)
    (lp : PLt K C base s.mem K.P) (jp : g → JAt K C base s K.P A) (lq : PLt K C base s.mem K.Q) :
    WP isa (opsCall K.F "jdbl" (dblJMulT sId pId) K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem K.P ∧ (g → JAt K C base t K.P (Spec.Weierstrass.add A A)) := by
  refine WP.mono (callW4_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "jdbl" dblP_okW
    (bounds8 h iv lp lq)) fun t ⟨kt, ut, rt, qt, _, _, vt⟩ => ?_
  obtain lt : PLt K C base t.mem K.P := pLt_of fun j h1 h2 => (vt j h2 (by
    simp only [dblJMulT, sId, pId, validAfter, FOp.out, rIds, List.mem_cons, List.not_mem_nil, or_false]
    omega_using [h1, h2])).1
  refine ⟨kt, ut, rt, qt, lt, fun hg => ⟨lt, ?_⟩⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r := dblP_run (Eb K.L.M.n C.p false s.mem base)
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [← eb_P0, ← eb_P1, ← eb_P2, e3, e4, e5]
  refine InvJ.dbl' hC ha3 hA ?_ r
  rw [eb_P0, eb_P1, eb_P2]
  exact (jp hg).2

/-- `P` to homogeneous coordinates in place: its words reduced, and its value
where `g` (for `A` not `O`). -/
theorem tohPG_ok (h : HConfig K C P tbl st hb) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} {g : Prop}
    (lp : PLt K C base s.mem K.P) (jp : g → JAt K C base s K.P A) (lq : PLt K C base s.mem K.Q)
    (hA0 : g → A ≠ .infinity) :
    WP isa (opsCall K.F "jtoh" (jtohIP sId pId) K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧ PLt K C base t.mem K.P ∧ (g → HAt K C base t K.P A) := by
  refine WP.mono (callW4_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "jtoh" tohP_okW
    (bounds8 h iv lp lq)) fun t ⟨kt, ut, _, _, _, _, vt⟩ => ?_
  obtain lt : PLt K C base t.mem K.P := pLt_of fun j h1 h2 => (vt j h2 (by
    simp only [jtohIP, sId, pId, validAfter, FOp.out, rIds, List.mem_cons, List.not_mem_nil, or_false]
    omega_using [h1, h2])).1
  refine ⟨kt, ut, lt, fun hg => ⟨lt, ?_⟩⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r := tohP_run (Eb K.L.M.n C.p false s.mem base)
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [← eb_P0, ← eb_P1, ← eb_P2, e3, e4, e5, r.1, r.2.1, r.2.2, eb_P0, eb_P1, eb_P2]
  exact invJ_rep (jp hg).2 (hA0 hg)

end

/-! ## A comb's step -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- The accumulator's invariant: `P`'s words reduced and, where `g`, a
Jacobian triple of `[z]P`; `Q` an affine entry's reduced words. -/
structure SInv (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (g : Prop) (z : Int) (j : Nat) (s : State) : Prop where
  ab : ABase K C tbl base T B hb st s₀ j s
  lp : PLt K C base s.mem K.P
  acc : g → JAt K C base s K.P (zmul z P)
  lq : PLt K C base s.mem K.Q

/-- `r11 = v` and `r4` written keep it. -/
theorem SInv.reg (h : HConfig K C P tbl st hb) {s₀ s t : State} {base T : Addr} {B j v : Nat} {g : Prop}
    {z : Int} (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (I : SInv K C P tbl base T B hb st s₀ g z j s) (k : Rest [.r4, .r11] s t) (m : t.mem = s.mem)
    (gv : t.gpr .r11 = BitVec.ofNat 32 v) (sy : t.syms = s.syms) :
    SInv K C P tbl base T B hb st s₀ g z v t := by
  refine ⟨I.ab.next h hd (k.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])) (by rw [m]; exact Unch.refl _ _ _)
    gv sy, ?_, fun hg => (I.acc hg).congr (by rw [m]), ?_⟩
  · exact (I.lp.congr (p' := K.P) (by rw [m]))
  · exact (I.lq.congr (p' := K.Q) (by rw [m]))

/-- The next comb `c` of round `i`, from `r11 = c + 1 + 2²² i`: its signed
entry to `P` if it is the first (then `z = 0`), else added to `P` in place,
exact where `g` makes it so, and `Z` for `c = 0`. -/
theorem stepS_ok (h : HConfig K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {g : Prop}
    {s₀ s : State} {base T : Addr} {B i c : Nat} {z : Int}
    (I : ABase K C tbl base T B hb st s₀ (TCombCfg.hctr (c + 1) i) s)
    (first : TCombCfg.hctr c i = TCombCfg.hctr (K.J - 1) (st - 1) → z = 0)
    (rest : TCombCfg.hctr c i ≠ TCombCfg.hctr (K.J - 1) (st - 1) →
      SInv K C P tbl base T B hb st s₀ g z (TCombCfg.hctr (c + 1) i) s)
    (safe : TCombCfg.hctr c i ≠ TCombCfg.hctr (K.J - 1) (st - 1) → g →
      zmul z P ≠ .infinity ∧ zmul z P ≠ zmul (hDig B K.w st c i) P)
    (hi : i < st) (hc : c < K.J)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩) :
    WP isa (K.stepS hb st) s fun t =>
      SInv K C P tbl base T B hb st s₀ g (z + hDig B K.w st c i) (TCombCfg.hctr c i) t ∧ t.z = decide (c = 0) := by
  apply WP.of_syms
  unfold TCombCfg.stepS
  have hJ8 := h.J8
  have hs10 := h.st10
  obtain hP := h.hamb.onP
  obtain hc8 : c < 256 := by omega_using [hc, hJ8]
  obtain e1 : TCombCfg.hctr (c + 1) i - 1 = TCombCfg.hctr c i := by unfold TCombCfg.hctr; omega_using []
  obtain dec : WP isa (.block [decCounter]) s fun u =>
      u.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) ∧ RegOnly [.r11] s u :=
    wp_decCounter (by unfold TCombCfg.hctr; omega_using []) I.r11 fun u up =>
      WP.block_nil ⟨by rw [up.gpr, e1], ⟨up.rest (by simp), up.mem⟩⟩
  refine WP.seq (WP.mono_syms dec fun u ⟨gu, ku⟩ syu => ?_)
  obtain Iu : ABase K C tbl base T B hb st s₀ (TCombCfg.hctr c i) u :=
    I.next h hd (ku.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])) (by rw [ku.mem]; exact Unch.refl _ _ _)
      gu syu
  refine WP.seq (WP.mono_syms (hentry_ok K h hC Iu.inp hi hc gu hd) fun v ⟨kv, ov, rv, lv, pv, zv, pk⟩ syv => ?_)
  obtain gv : v.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kv.gpr .r11 (by decide), gu]
  obtain iv := h.keep Iu.inp hd kv (by decide) ov syv
  obtain epv : PV K v.mem base K.P = PV K u.mem base K.P := PV.of_words fun x hx => pk x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)
  obtain htop : TCombCfg.hctr (K.J - 1) (st - 1) < 2 ^ 32 := by
    unfold TCombCfg.hctr; omega_using [hJ8, hs10]
  obtain hv32 : TCombCfg.hctr c i < 2 ^ 32 := by unfold TCombCfg.hctr; omega_using [hc8, hi, hs10]
  refine WP.seq (WP.mono_syms (hfirst_ok K h.encRound h.encLast hv32 htop gv) fun w ⟨zw, kw⟩ syw => ?_)
  obtain mw : w.mem = v.mem := kw.mem
  obtain iw := h.keep iv hd kw.keep (by decide) (by rw [mw]; exact Unch.refl _ _ _) syw
  obtain gw : w.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kw.keep.gpr .r11 (by decide), gv]
  obtain ewv : ∀ p, PV K w.mem base p = PV K v.mem base p := fun p => by rw [mw]
  obtain qw : QAt K C base w (zmul (hDig B K.w st c i) P) :=
    QAt.congr (s := v) (ewv _) ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  obtain branch : WP isa (.ite .eq (.block (copyPt K.L.M.n K.P K.Q))
      (opsCall K.F "jmadd" (jmaddIP sId pId qId) K.u)) w fun a =>
      Rest cl w a ∧ Unch base (loopWrites K) w.mem a.mem ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
      PLt K C base a.mem K.P ∧ (g → JAt K C base a K.P (zmul (z + hDig B K.w st c i) P)) := by
    by_cases hf : TCombCfg.hctr c i = TCombCfg.hctr (K.J - 1) (st - 1)
    · apply WP.ite true (by change some w.z = some true; rw [zw, decide_eq_true hf])
      · intro _
        refine WP.mono (copy4_ok h.layout h.qBase iw.scr .p .q) fun a ⟨ka, ua, ca⟩ =>
          ⟨ka.mono (by simp), ua, ca .q, ?_, fun _ => ?_⟩
        · exact qw.1.1.congr (ca .p)
        · rw [first hf, Int.zero_add]
          exact qw.jat.congr (ca .p)
      · intro e; cases e
    · apply WP.ite false (by change some w.z = some false; rw [zw, decide_eq_false hf])
      · intro e; cases e
      · intro _
        obtain Is := rest hf
        obtain epw : PV K w.mem base K.P = PV K s.mem base K.P :=
          (ewv _).trans (epv.trans (by rw [ku.mem]))
        refine WP.mono (jmaddPG_ok h hC ha3 iw (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
          (Is.lp.congr epw) (fun hg => (Is.acc hg).congr epw) qw (safe hf))
          fun a ⟨ka, ua, _, qa, la, ja⟩ => ⟨ka.mono (by simp), ua, qa, la, fun hg => ?_⟩
        rw [← hC.add_zmul hP]; exact ja hg
  refine WP.seq (WP.mono_syms branch fun a ⟨ka, ua, qa, la, ja⟩ sya => ?_)
  obtain ga : a.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [ka.gpr .r11 (by decide), gw]
  refine WP.mono_syms (hlast_ok hc8 ga) fun t ⟨zt, kt⟩ syt _ => ⟨⟨?_, ?_, ?_, ?_⟩, zt⟩
  · refine Iu.next h hd ?_ ?_ (by rw [kt.keep.gpr .r11 (by decide), ga]) (by rw [syt, sya, syw, syv])
    · exact (kv.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob, VG.Proof.Mont.Arm.clob])).trans
        ((kw.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
        ((ka.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
        (kt.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))))
    · rw [kt.mem]
      exact unch_lw ov (by rw [← mw]; exact ua)
  · exact la.congr (p' := K.P) (by rw [kt.mem])
  · intro hg; exact (ja hg).congr (by rw [kt.mem])
  · exact (qw.1.1.congr qa).congr (p' := K.Q) (by rw [kt.mem])

end

end VG.Proof.Weierstrass.Arm.TCombS
