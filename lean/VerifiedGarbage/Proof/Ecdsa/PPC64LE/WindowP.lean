module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.WindowP
public import VerifiedGarbage.Impl.Ecdsa.P192.PPC64LE
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.WindowAll
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.P192
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Mont.PPC64LE.Loop
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Pow

/-!
# `[k]P` by windows over the point functions, on PPC64LE, for P-192

`WindowP.Cfg.body p192` (`Impl/Ecdsa/PPC64LE/WindowP.lean`), the function
`vg_p192_windows`, computes `R = [k]P` for the point `P` the point
functions' `Q` holds and `k`'s bits at `bitsAt 3 0` (`body_ok`):

* `ptOp_ok`: a call of a point function, by `Point.ptCall_ok`
  (`Proof/Weierstrass/PPC64LE/LadderP.lean`), puts in `O` a representative of
  the sum of the points its operands represent (`Rep.add`, the complete
  formulas);
* the table (`build_ok`): `[e]P` in entry `e` (`WAll.TabTo`);
* the scan (`scan_ok`): the entry of the nibble to `Q`, every word selected
  under the mask of the entry's index;
* `R = 16 R` (`quad_ok`) and a window (`step_ok`), as `WAll.step_ok`
  computes it (`Window.wstep`).

The numbers are P-192's: three words, the point functions' `O`, `P`, `Q`,
`a` and `3 b` at `3432`, `3504`, `3576`, `3648` and `3672`, their own working
space from `3696`, the table from `4672`, `72` bytes an entry, and `r30`
kept at `1160`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.PPC64LE.WinP

open VG VG.PPC64LE VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Impl.Ecdsa.PPC64LE
open VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Mont
open VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE VG.Proof.Weierstrass.PPC64LE.Mont
open VG.Proof.Weierstrass.PPC64LE.Point (tmv ptCall_ok)
open VG.Spec.Weierstrass (Point Fe mul onCurve)
open VG.Proof.Ecdsa.PPC64LE.WAll (PtOk TabTo)

/-- P-192's curve. -/
abbrev C : Spec.Weierstrass.Curve := p192.C

/-- The point functions' `O`, `P` and `Q`, and table entry `e`. -/
theorem oP_eq : WindowP.Cfg.oP p192 = ⟨3432, 3456, 3480⟩ := rfl
theorem pP_eq : WindowP.Cfg.pP p192 = ⟨3504, 3528, 3552⟩ := rfl
theorem qP_eq : WindowP.Cfg.qP p192 = ⟨3576, 3600, 3624⟩ := rfl
theorem ent_eq (e : Nat) : Window.Cfg.entry p192 e = ⟨4672 + 72 * e, 4672 + 72 * e + 24, 4672 + 72 * e + 48⟩ := by
  simp only [Window.Cfg.entry, Window.Cfg.tblAt, Window.Cfg.eb, bitsAt]
  refine Pt.mk.injEq _ _ _ _ _ _ ▸ ⟨?_, ?_, ?_⟩ <;> rfl

/-- What the point functions read of the constants: `a` and `3 b` at
`3648` and `3672`, below `p`, standing for the curve's. -/
structure PF (base : Addr) (s : State) : Prop where
  a : tmv C 3 base s 3648 = Fin.ofNat C.p C.a
  b : tmv C 3 base s 3672 = Fin.ofNat C.p (3 * C.b)
  la : wordsVal s.mem base 3648 3 < C.p
  lb : wordsVal s.mem base 3672 3 < C.p

theorem PF.of_eq {base : Addr} {s s' : State} (h : PF base s)
    (ea : wordsVal s'.mem base 3648 3 = wordsVal s.mem base 3648 3)
    (eb : wordsVal s'.mem base 3672 3 = wordsVal s.mem base 3672 3) : PF base s' :=
  ⟨by simp only [tmv]; rw [ea]; exact h.a, by simp only [tmv]; rw [eb]; exact h.b, by rw [ea]; exact h.la,
    by rw [eb]; exact h.lb⟩

/-- The point functions' slots, for three words. -/
theorem encF (i : Nat) (hi : i < 11) :
    Impl.Weierstrass.PPC64LE.Point.enc 3 false i = [3432, 3456, 3480, 3504, 3528, 3552, 3576, 3600, 3624, 3648, 3672][i]'(by simpa using hi) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega_arith
theorem encT (i : Nat) (hi : i < 11) :
    Impl.Weierstrass.PPC64LE.Point.enc 3 true i = [3432, 3456, 3480, 3504, 3528, 3552, 3504, 3528, 3552, 3648, 3672][i]'(by simpa using hi) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega_arith

theorem spk : p192.SP.k = 3 := rfl

theorem ebv [NeZero p192.SP.m] (dbl : Bool) (t : State) (base : Addr) (x : Nat) :
    Point.Eb p192.SP.k p192.SP.m dbl t.mem base x = tmv C 3 base t (Impl.Weierstrass.PPC64LE.Point.enc 3 dbl x) :=
  rfl
theorem pn : p192.n = 3 := rfl
theorem spm : p192.SP.m = C.p := rfl

/-- What a point function writes: `O` and its own working space. -/
abbrev ptOut : List (Nat × Nat) := [(3432, 72), (3696, 400)]

/-- A call of a point function, `O = P + P` (`dbl`) or `O = P + Q`: `O`
represents the sum. -/
theorem ptOp_ok (hL : Law C) (dbl : Bool) {base : Addr} {s : State} (hw : WsReg s base) (hF : PF base s)
    {P Q : Point C} (hP : PtOk p192 base s (WindowP.Cfg.pP p192) P)
    (hQ : PtOk p192 base s (if dbl then WindowP.Cfg.pP p192 else WindowP.Cfg.qP p192) Q)
    (hPo : onCurve C P = true) (hQo : onCurve C Q = true) :
    WP isa (Point.ptCall p192.SP dbl) s fun s' => Rk fnClob s s' ∧ Outs base ptOut s.mem s'.mem ∧
      PtOk p192 base s' (WindowP.Cfg.oP p192) (Spec.Weierstrass.add P Q) := by
  have hM : ModOk p192.SP.k p192.SP.m := p192_ok.fp
  haveI : NeZero p192.SP.m := ⟨p192_ok.fpm ▸ NeZero.ne _⟩
  obtain ⟨rP, lPx, lPy, lPz⟩ := hP
  obtain ⟨rQ, lQx, lQy, lQz⟩ := hQ
  obtain ⟨fa, fb, la, lb⟩ := hF
  simp only [pP_eq, pn] at lPx lPy lPz
  have hlt : ∀ x ∈ Point.rIds, wordsVal s.mem base (Impl.Weierstrass.PPC64LE.Point.enc p192.SP.k dbl x) p192.SP.k < p192.SP.m := by
    intro x hx
    rw [spk, spm]
    simp only [Point.rIds, List.mem_cons, List.not_mem_nil, or_false] at hx
    cases dbl
    · simp only [Bool.false_eq_true, ↓reduceIte, qP_eq, pn] at lQx lQy lQz
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [encF _ (by decide)]
      exacts [lPx, lPy, lPz, lQx, lQy, lQz, la, lb]
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [encT _ (by decide)]
      exacts [lPx, lPy, lPz, lPx, lPy, lPz, la, lb]
  refine WP.mono (ptCall_ok (S := p192.SP) hM (by decide +kernel) (by decide) (by decide) dbl (a0 := false) hw hlt)
    fun s' ⟨K, O, L, E⟩ => ⟨K, O, ?_, L 0 (by decide), L 1 (by decide), L 2 (by decide)⟩
  simp only [Point.ptVal, Bool.false_eq_true, ↓reduceIte, ebv] at E
  simp only [pP_eq, pn] at rP
  rw [oP_eq, pn]
  cases dbl
  · simp only [Bool.false_eq_true, ↓reduceIte, qP_eq, pn] at rQ
    rw [encF 0 (by decide), encF 1 (by decide), encF 2 (by decide), encF 3 (by decide), encF 4 (by decide),
      encF 5 (by decide), encF 6 (by decide), encF 7 (by decide), encF 8 (by decide), encF 9 (by decide),
      encF 10 (by decide)] at E
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at E
    rw [fa, fb] at E
    exact Rep.add hL hPo hQo rP rQ E.symm
  · simp only [↓reduceIte, pP_eq, pn] at rQ
    rw [encT 0 (by decide), encT 1 (by decide), encT 2 (by decide), encT 3 (by decide), encT 4 (by decide),
      encT 5 (by decide), encT 6 (by decide), encT 7 (by decide), encT 8 (by decide), encT 9 (by decide),
      encT 10 (by decide)] at E
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at E
    rw [fa, fb] at E
    exact Rep.add hL hPo hQo rP rQ E.symm

end VG.Proof.Ecdsa.PPC64LE.WinP
