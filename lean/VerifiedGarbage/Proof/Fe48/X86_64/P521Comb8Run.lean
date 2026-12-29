module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Comb8Out
public import VerifiedGarbage.Proof.Fe48.X86_64.P521Comb8Res

-- separate module: the eight-lane comb's proof is a chain of modules (`P521Comb8Seg`, `Front`, `Mid`, `Out`, `Run`), so that a change rebuilds only the modules after it

/-!
# The P-521 comb of eight lanes: the whole comb

The halves' and the tail's atoms are their statements' values (`half_res`, `tail_atom`), which give `[k]G`
(`res8_ok`, from `P521Digits.comb8_result`); and the whole code, from the front to the conversion (`comb8_ok`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Comb8

open VG VG.X86_64 VG.Impl.Fe48.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.P521.HComb (lv leaf_pt)
open VG.Proof.Fe48.X86_64.P521 (Cv)
open VG.Spec.P521 (p)

section Result
attribute [local irreducible] VG.Spec.P521.p

/-- Half `h`'s statements' variables: atom `4 v + k`. -/
def EH (xy : Nat → Nat → Fin p × Fin p) (B h v k : Nat) : Fin p := Eh xy B h (4 * v + k)

theorem half_vals (xy : Nat → Nat → Fin p × Fin p) (B h : Nat) : ∀ k < 4,
    P384Tree.run (EH xy B h) P521Tree8.halfProg.1 P521Tree8.halfProg.2.1.x k =
      (P521Tree8.HV.D (EH xy B h) 0 k).1 ∧
    P384Tree.run (EH xy B h) P521Tree8.halfProg.1 P521Tree8.halfProg.2.1.n k =
      (P521Tree8.HV.D (EH xy B h) 0 k).2 ∧
    P384Tree.run (EH xy B h) P521Tree8.halfProg.1 P521Tree8.halfProg.2.2 k = P521Tree8.HV.G4 (EH xy B h) k := by
  intro k hk
  have hv : ∀ v < 22, P384Tree.Val (EH xy B h) { next := 22 } v (EH xy B h v) := fun v hv => ⟨hv, fun _ _ => rfl⟩
  have hw := (P521Tree8.half_wp hv).2
  unfold P521Tree8.halfProg
  generalize VG.Impl.Fe48.X86_64.P521Tree8.half.run { next := 22 } = c at hw
  exact ⟨hw.1.val k hk, hw.2.1.val k hk, hw.2.2.val k hk⟩

theorem tail_vals {m : Nat} [NeZero m] (E₀ : Nat → Nat → Fin m) : ∀ k < 4,
    P384Tree.run E₀ P521Tree8.tailProg.1 P521Tree8.tailProg.2 k = P521Tree8.Tl.fin E₀ k := by
  intro k hk
  have hv : ∀ v < 6, P384Tree.Val E₀ { next := 6 } v (E₀ v) := fun v hv => ⟨hv, fun _ _ => rfl⟩
  have hw := (P521Tree8.tail_wp hv).2
  unfold P521Tree8.tailProg
  generalize VG.Impl.Fe48.X86_64.P521Tree8.tail.run { next := 6 } = c at hw
  exact hw.val k hk

open VG.Proof.Fe48.X86_64.P521Half (hS12 resI) in
/-- The halves' results: `x`, `n` and the scale of each lane's sum. -/
theorem half_res {xy : Nat → Nat → Fin p × Fin p} {B h : Nat} : ∀ i < 12,
    evF (Eh xy B h) (hS12.getD (resI.getD i 0) []) =
      [(P521Tree8.HV.D (EH xy B h) 0 (i % 4)).1, (P521Tree8.HV.D (EH xy B h) 0 (i % 4)).2,
        P521Tree8.HV.G4 (EH xy B h) (i % 4)].getD (i / 4) 0 := by
  intro i hi
  have hZ : ∀ a, P521Half.zAt a = true → Eh xy B h a = 0 := fun a ha => by
    have : a = 88 ∨ a = 89 ∨ a = 90 := by simp only [P521Half.zAt, Bool.or_eq_true, beq_iff_eq] at ha; omega
    rw [Eh_low (by omega)]
    simp only [E0h, show ¬ a < 88 by omega, show a ≠ 91 by omega, ↓reduceIte]
  rw [P521Half.fin_eq hZ (envO_ok _ 92 _ P521Half.hO_ok) i hi]
  obtain ⟨vx, vn, vg⟩ := half_vals xy B h (i % 4) (by omega)
  rcases (by omega : i / 4 = 0 ∨ i / 4 = 1 ∨ i / 4 = 2) with e | e | e <;>
    simp only [e, P521Half.resV, List.getD_cons_zero, List.getD_cons_succ]
  · exact vx
  · exact vn
  · exact vg

/-- The tail's variables before its statements: the halves' results. -/
theorem tail_atom {xy : Nat → Nat → Fin p × Fin p} {B v l : Nat} (hv : v < 6) (hl : l < 4) :
    EtO xy B (4 * v + l) = [(P521Tree8.HV.D (EH xy B (v / 3)) 0 l).1, (P521Tree8.HV.D (EH xy B (v / 3)) 0 l).2,
      P521Tree8.HV.G4 (EH xy B (v / 3)) l].getD (v % 3) 0 := by
  rw [EtO, envO_low _ 28 _ P521Tail.hO_ok _ (by omega)]
  simp only [Et, show 4 * v + l < 24 by omega, ↓reduceIte]
  rw [show (4 * v + l) / 12 = v / 3 by omega, show (4 * v + l) / 4 % 3 = v % 3 by omega,
    show (4 * v + l) % 4 = l by omega, half_res _ (by omega),
    show (4 * (v % 3) + l) % 4 = l by omega, show (4 * (v % 3) + l) / 4 = v % 3 by omega]

/-- `tail_atom` of the three results of half `h`, each stated without the list. -/
theorem tail_atoms {xy : Nat → Nat → Fin p × Fin p} {B h l : Nat} (hh : h < 2) (hl : l < 4) :
    EtO xy B (4 * (3 * h) + l) = (P521Tree8.HV.D (EH xy B h) 0 l).1 ∧
    EtO xy B (4 * (3 * h + 1) + l) = (P521Tree8.HV.D (EH xy B h) 0 l).2 ∧
    EtO xy B (4 * (3 * h + 2) + l) = P521Tree8.HV.G4 (EH xy B h) l := by
  refine ⟨(tail_atom (by omega) hl).trans ?_, (tail_atom (by omega) hl).trans ?_, (tail_atom (by omega) hl).trans ?_⟩
  · rw [show 3 * h / 3 = h by omega, show 3 * h % 3 = 0 by omega, List.getD_cons_zero]
  · rw [show (3 * h + 1) / 3 = h by omega, show (3 * h + 1) % 3 = 1 by omega, List.getD_cons_succ, List.getD_cons_zero]
  · rw [show (3 * h + 2) / 3 = h by omega, show (3 * h + 2) % 3 = 2 by omega, List.getD_cons_succ, List.getD_cons_succ,
      List.getD_cons_zero]

/-- Half `h`'s leaves are its digits. -/
theorem half_leaves {xy : Nat → Nat → Fin p × Fin p} {P : Point Cv} (hL : Law Cv)
    (hent : ∀ c < 22, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 4 c e) P)) {B h : Nat} (hh : h < 2) :
    ∀ l < 4, ∀ t < 11, P521Tree.LP (P521Tree8.HV.o (EH xy B h)) l t =
      zmul (Terms.wsum B (P521Digits.W.leaf l h t)) P := by
  intro l hl t ht
  simp only [P521Tree.LP, P521Tree8.HV.o, EH]
  rw [Eh_low (by omega), Eh_low (by omega)]
  simp only [E0h, show 4 * (2 * t) + l < 88 by omega, show 4 * (2 * t + 1) + l < 88 by omega, ↓reduceIte]
  rw [show 44 * h + 4 * ((4 * (2 * t) + l) / 8) + (4 * (2 * t) + l) % 4 = 44 * h + (l + 4 * t) by omega,
    show 44 * h + 4 * ((4 * (2 * t + 1) + l) / 8) + (4 * (2 * t + 1) + l) % 4 = 44 * h + (l + 4 * t) by omega,
    show (4 * (2 * t) + l) / 4 % 2 = 0 by omega, show (4 * (2 * t + 1) + l) / 4 % 2 = 1 by omega,
    P521Digits.wsum_leaf]
  have e := (leaf_pt hL hent (B := B) (r := h) (j := l + 4 * t) (by omega)).symm
  rwa [show (l + 4 * t) / 2 = l / 2 + 2 * t by omega, show (l + 4 * t) % 2 = l % 2 by omega] at e

/-- The comb's atoms give `[k]G` at a nonzero scale `W`. -/
theorem res8_ok {xy : Nat → Nat → Fin p × Fin p} {P : Point Cv} (h : Terms.Half Cv P)
    (hordP : mul Cv.n P = .infinity) (ha : AM3 Cv)
    (hent : ∀ c < 22, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 4 c e) P))
    {k : Nat} (hk0 : 0 < k) (hk : k < Cv.n) :
    ∃ W : Fe Cv, W ≠ 0 ∧ (∀ i < 3, evF (EtO xy (k + VG.Proof.P521.hc0)) (P521Tail.hS10.getD i []) =
      [afx (mul k (G Cv)) * W, afy (mul k (G Cv)) * W, W].getD i 0) ∧
      mul k (G Cv) = .affine (afx (mul k (G Cv))) (afy (mul k (G Cv))) := by
  have hZ : ∀ a, P521Tail.zAt a = true → EtO xy (k + VG.Proof.P521.hc0) a = 0 := fun a ha => by
    have : a = 24 ∨ a = 25 ∨ a = 26 := by simp only [P521Tail.zAt, Bool.or_eq_true, beq_iff_eq] at ha; omega
    rw [EtO, envO_low _ 28 _ P521Tail.hO_ok _ (by omega)]
    simp only [Et, show ¬ a < 24 by omega, show a ≠ 27 by omega, ↓reduceIte]
  have hfin := P521Tail.fin_eq hZ (envO_ok _ 28 _ P521Tail.hO_ok)
  have h2 : (2 : Fe Cv) ≠ 0 := fun h => absurd (congrArg Fin.val h) (by decide +kernel)
  have hn : Spec.P521.curve.n = Cv.n := rfl
  have r0 := P521Digits.comb8_result (C := Cv) h
  have r1 := @r0 hordP ha h2 hn k hk0 hk
  have r2 := r1 (E₀ := EH xy (k + VG.Proof.P521.hc0) 0) (E₁ := EH xy (k + VG.Proof.P521.hc0) 1)
  have r4 := r2 (Et := fun v l => EtO xy (k + VG.Proof.P521.hc0) (4 * v + l))
    (half_leaves h.law hent (by decide)) (half_leaves h.law hent (by decide))
  have r5 := r4 (fun l hl => tail_atoms (h := 0) (by decide) hl) (fun l hl => tail_atoms (h := 1) (by decide) hl)
  refine Exists.elim r5 fun W hWa => ?_
  refine ⟨W, hWa.1, fun i hi => ?_, hWa.2.2⟩
  exact (hfin i (by omega)).trans ((tail_vals _ i (by omega)).trans (hWa.2.1 i hi))

end Result

/-! ## The whole comb -/

/-- What the comb writes. -/
def fW8 : List (Nat × Nat) := VG.Proof.Fe48.X86_64.P521.Comb.fW ++ [(3328, 21248)]

section Comb
variable {base : Addr}
open VG.Proof.Fe48.X86_64.P521.HComb (HTab Far24 wpAssoc wpUnder)
open VG.Proof.Fe48.X86_64.P521 (tm)
open VG.Impl.Fe48.X86_64.P521Comb8 (combCode init mid reset halfZ late out KT4 leaves)
attribute [local irreducible] VG.Spec.P521.p
open VG.Impl.Fe48.X86_64.P521.Comb (KC)

theorem comb8_ok {M : Impl.Mont.Mod} (h : VG.Proof.Fe48.X86_64.P521.MP M)
    (htI : (VG.Impl.Fe48.X86_64.P521.toW M).inlineAll = (VG.Impl.Fe48.X86_64.P521.toW M).inline)
    {T : Addr} {xy : Nat → Nat → Fin p × Fin p} {P : Point Cv} {s : State} (hs : Scr s base 8192)
    (hS : Scr s base 24576) (hF : Far24 base T 101376) (hM : ModOkW M 8192 p s.mem base) (hT : HTab base T xy s)
    (hH : Terms.Half Cv P) (hordP : mul Cv.n P = .infinity) (ha : AM3 Cv)
    (hent : ∀ c < 22, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 4 c e) P))
    {k : Nat} (hk : wordsVal s.mem base 2296 9 = k) :
    WP isa (combCode M).inlineAll s fun t => KeepRegs (powClob 9) s t ∧ Unch base fW8 s.mem t.mem ∧
      ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
      (0 < k → k < Cv.n → Rep Cv (tm base t.mem 1072) (tm base t.mem 1144) (tm base t.mem 1216) (mul k (G Cv))) := by
  have e : (combCode M).inlineAll = .seq (.block init) (.seq leaves.inlineAll (.seq (.block mid)
      (.seq leaves.inlineAll (.seq (.block reset) (.seq (halfZ P521Half.stepsH0).inlineAll
      (.seq (late 5568).inlineAll (.seq (.block reset) (.seq (halfZ P521Half.stepsH1).inlineAll
      (.seq (late 11552).inlineAll (.seq (.block reset) (.seq (halfZ P521Half.stepsH2).inlineAll
      (.seq (.block (out ++ P521Tree.setR10 KT4 ++ VG.Impl.Fe48.X86_64.LanesK.kInit))
      (.seq (P521C6.steps P521Tail.stepsT).inlineAll
      (.seq (.block (P521Tree.setR10 KC)) (VG.Impl.Fe48.X86_64.P521.toW M).inlineAll)))))))))))))) := by
    rfl
  rw [e]
  refine wpUnder (fun _ h => wpUnder (fun _ h => wpAssoc h) (wpAssoc h)) (wpAssoc ?_)
  refine WP.seq (WP.mono (front8_ok hs hS hF hT (B := k + VG.Proof.P521.hc0) (by rw [hk]; rfl))
    fun d ⟨cd, hed, Sd, hbd, hLd, cwd, kwd, kd, Ud, _⟩ => ?_)
  refine wpUnder (fun _ h => wpUnder (fun _ h => wpUnder (fun _ h => wpUnder (fun _ h => wpUnder
    (fun _ h => wpUnder (fun _ h => wpAssoc h) (wpAssoc h)) (wpAssoc h)) (wpAssoc h)) (wpAssoc h)) (wpAssoc h))
    (wpAssoc ?_)
  refine WP.seq (WP.mono (mid8_ok hF cd hed Sd hbd hLd cwd kwd) fun f ⟨Mf, Hf⟩ => ?_)
  refine WP.seq (WP.mono (out8_ok Mf.s24) fun g ⟨g10, kg, kk, _, Ug, Wg⟩ => ?_)
  have Sg : Scr g base 24576 := Mf.s24.of_keepRegs kg (by decide)
  have sg8 : Scr g base 8192 := Mf.s8.of_keepRegs kg (by decide)
  have ti := tiT (B := k + VG.Proof.P521.hc0) Mf.s24.rdi Hf Wg Mf.kw Sg g10 kk
  have Usg : Unch base (frW8 ++ miW8 ++ outW) s.mem g.mem := (Ud.trans Mf.unch).trans Ug
  refine WP.mono (tailBack_ok h htI (E := EtO xy (k + VG.Proof.P521.hc0)) (envO_ok _ 28 _ P521Tail.hO_ok) ti sg8
      (Mf.kat.unch Ug (by decide)) (hM.unch Usg (by rw [h.n, h.mo]; decide) hs.nowrap))
    fun t ⟨Kt, Ut, Mt, Lt, Rt⟩ => ?_
  refine ⟨((kd.mono (by decide)).trans ((Mf.keep.mono (by decide)).trans (kg.mono (by decide)))).trans Kt,
    (Usg.trans Ut).cover (by decide), Mt, Lt, fun hk0 hkn => ?_⟩
  refine Exists.elim (res8_ok hH hordP ha hent hk0 hkn) fun W hWa => ?_
  have ex : (tm base t.mem 1072 : Fe Cv) = (2 : Fe Cv) * (afx (mul k (G Cv)) * W) :=
    (Rt 0 (by decide)).trans (congrArg (fun x => 2 * x) (hWa.2.1 0 (by decide)))
  have ey : (tm base t.mem 1144 : Fe Cv) = (2 : Fe Cv) * (afy (mul k (G Cv)) * W) :=
    (Rt 1 (by decide)).trans (congrArg (fun x => 2 * x) (hWa.2.1 1 (by decide)))
  have ez : (tm base t.mem 1216 : Fe Cv) = (2 : Fe Cv) * W :=
    (Rt 2 (by decide)).trans (congrArg (fun x => 2 * x) (hWa.2.1 2 (by decide)))
  have hr := VG.Proof.Fe48.X86_64.P521C6.rep2 hH.law (fun h => absurd (congrArg Fin.val h) (by decide +kernel)) hWa.1
    ex ey ez rfl rfl
  rw [hWa.2.2]
  exact hr

end Comb

end VG.Proof.Fe48.X86_64.P521Comb8
