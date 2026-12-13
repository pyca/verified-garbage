module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.WinSelV
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowBase
import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowTable
import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowQuad
import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowSum
import VerifiedGarbage.Proof.Weierstrass.AArch64.AddCall
import VerifiedGarbage.Proof.Weierstrass.AArch64.SetConst
import VerifiedGarbage.Proof.Weierstrass.AArch64.Loop
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset

/-!
# The window method on AArch64, its additions calls of a complete addition

`WinCfg.windowC add`, for any `a`: every addition and doubling is `add`, which
adds `E` to `R` into `R` and `D` for any points they represent (`WAddAt`; a call
of a complete addition, which changes `x30`). The table (`buildC_ok`: `P`, then
`[m + 1]P = P + [m]P`), then, from `R = O`, iterations (`stepC_ok`) that multiply
`R` by 16 (`quadC_ok`: four doublings `E = R`, `R = R + E`) and add the digit's
entry (`selV_ok`, `winEntryRP_ok`): `R` represents `[k - 8 Σ_{i<J} 16^i]P`
(`windowC_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)
open Spec.Weierstrass

/-- `ad` adds `E` to `R`, into `R` and `D`, at the state `s`, for any points of
the curve they represent; it changes only `x30`, `clob`'s registers, `R`, `D`,
the formulas' temporaries and the temporary area. -/
def WAddAt (K : WinCfg) (C : Curve) (base : Addr) (size : Nat) (ad : Prog isa) (s : State) : Prop :=
  ∀ {P Q : Point C}, Scr s base size → ModOkA K.M size C.p s.mem base →
    (∀ x ∈ [K.R.x, K.R.y, K.R.z, K.E.x, K.E.y, K.E.z], wordsVal s.mem base x K.M.n < C.p) →
    onCurve C P = true → onCurve C Q = true →
    Rep C (tmv C K.M.n base s K.R.x) (tmv C K.M.n base s K.R.y) (tmv C K.M.n base s K.R.z) P →
    Rep C (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.E.z) Q →
    WP isa ad s fun t => Scr t base size ∧ KeepRegs (.x30 :: clob K.M.n) s t ∧
      Unch base (([K.R.x, K.R.y, K.R.z] ++ rcbW K.S K.D).map (·, 8 * K.M.n) ++ [(K.M.tmp, 8 * K.M.n)])
        s.mem t.mem ∧
      (∀ x ∈ [K.R.x, K.R.y, K.R.z, K.D.x, K.D.y, K.D.z], wordsVal t.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base t K.R.x) (tmv C K.M.n base t K.R.y) (tmv C K.M.n base t K.R.z) (add P Q) ∧
      Rep C (tmv C K.M.n base t K.D.x) (tmv C K.M.n base t K.D.y) (tmv C K.M.n base t K.D.z) (add P Q)

/-- `BuildInv` for additions that change `x30`. -/
structure BuildInvC (K : WinCfg) (C : Curve) (base : Addr) (size : Nat) (P : Point C) (s₀ : State)
    (m : Nat) (s : State) : Prop where
  scr : Scr s base size
  keep : KeepRegs (.x30 :: .x19 :: clob K.M.n) s₀ s
  unch : Unch base (winW K) s₀.mem s.mem
  mod : ModOkA K.M size C.p s.mem base
  tbl : TblOk K C base P m s

/-- `BuildInvE` for additions that change `x30`. -/
structure BuildInvEC (K : WinCfg) (C : Curve) (base : Addr) (size : Nat) (P : Point C) (s₀ : State)
    (m : Nat) (s : State) : Prop where
  inv : BuildInvC K C base size P s₀ m s
  lt : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.E.z) (mul m P)
  x19 : s.gpr .x19 = BitVec.ofNat 64 (8 - m)

theorem buildStepC_ok {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    (hA : WinA K) (hC : Law C) {P : Point C}
    (hP : onCurve C P = true) {s₀ : State} (hF : WinFixed K C base s₀ P k) {m : Nat} (h1 : 1 ≤ m)
    (h7 : m ≤ 7) {s : State} (hI : BuildInvEC K C base size P s₀ m s) {ad : Prog isa}
    (hadd : ∀ t, Unch base (winW K) s₀.mem t.mem → WAddAt K C base size ad t) :
    WP isa (WinCfg.buildStep K none (some ad)) s fun s' =>
      BuildInvEC K C base size P s₀ (m + 1) s' ∧ s'.gpr .x19 = BitVec.ofNat 64 (8 - (m + 1)) := by
  have hn := hI.inv.scr.nowrap
  rw [WinCfg.buildStep]
  refine WP.seq (WP.mono (decCounter_ok s (j := 8 - m) (by omega_using [h7]) (by omega_using []) hI.x19) fun s₁ ⟨x₁, k₁⟩ => ?_)
  obtain hs₁ := hI.inv.scr.of_keeps k₁ (by decide)
  have m₁ : s₁.mem = s.mem := k₁.mem
  obtain ro_lt : ∀ x ∈ winRo K, wordsVal s₁.mem base x K.M.n < C.p := fun x hx => by
    rw [m₁, hL.ro_val hI.inv.unch hn hx]; exact hF.ro_lt x hx
  obtain pRo : ∀ x ∈ [K.P.x, K.P.y, K.P.z], x ∈ winRo K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [winRo]
  obtain tP : ∀ x ∈ [K.P.x, K.P.y, K.P.z], wordsVal s₁.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
    fun x hx => by rw [m₁, hL.ro_val hI.inv.unch hn (pRo x hx)]
  obtain rO : ∀ y ∈ [K.R.x, K.R.y, K.R.z], y ∈ winOther K := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]
  obtain ⟨rxy, rxz, ryz, hRE, -⟩ := hL.other_ne
  obtain slR : ∀ x ∈ [K.R.x, K.R.y, K.R.z, K.P.x, K.P.y, K.P.z], x ∈ winSlots K := by
    intro x hx
    rcases List.mem_append.mp (show x ∈ [K.R.x, K.R.y, K.R.z] ++ [K.P.x, K.P.y, K.P.z] from hx) with h | h
    · exact winOther_mem (rO x h)
    · exact winRo_slots K x (pRo x h)
  obtain W : WP isa (WinCfg.addEP K none (some ad)) s₁ fun s₂ => Scr s₂ base size ∧
      KeepRegs (.x30 :: clob K.M.n) s₁ s₂ ∧
      Unch base (([K.R.x, K.R.y, K.R.z] ++ rcbW K.S K.D).map (·, 8 * K.M.n) ++ [(K.M.tmp, 8 * K.M.n)])
        s₁.mem s₂.mem ∧
      (∀ x ∈ [K.D.x, K.D.y, K.D.z], wordsVal s₂.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s₂ K.D.x) (tmv C K.M.n base s₂ K.D.y) (tmv C K.M.n base s₂ K.D.z)
        (mul (m + 1) P) := by
    rw [WinCfg.addEP]
    refine WP.seq (WP.mono (copyPt_ok hs₁ (o := K.R) (a := K.P) (n := K.M.n)
      (fun x hx => hL.lay.le x (slR x hx)) (fun x hx => hA.sl x (slR x hx))
      (fun x hx y hy hxy => hL.lay.apart x y (slR x (List.mem_append_left [K.P.x, K.P.y, K.P.z] hx)) (slR y hy) hxy)
      (fun x hx h => hL.ro x (pRo x h) (rO x hx)) ⟨rxy, rxz, ryz⟩) fun t ⟨c1, c2, c3, kt, Ut⟩ => ?_)
    obtain hst := hs₁.of_keepRegs kt (by decide)
    obtain UR : Unch base [(K.R.x, 8 * K.M.n), (K.R.y, 8 * K.M.n), (K.R.z, 8 * K.M.n)] s.mem t.mem := by
      rw [← m₁]; exact Ut
    obtain hRw : ∀ w ∈ [(K.R.x, 8 * K.M.n), (K.R.y, 8 * K.M.n), (K.R.z, 8 * K.M.n)], w ∈ winW K := by
      intro w h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [winW, List.mem_append, List.mem_map]
      rcases h with rfl | rfl | rfl <;> exact Or.inl ⟨_, winOther_ws K _ (rO _ (by simp)), rfl⟩
    obtain Ut0 : Unch base (winW K) s₀.mem t.mem :=
      (hI.inv.unch.trans UR).mono fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · exact h
        · exact hRw w h
    obtain hMt : ModOkA K.M size C.p t.mem base := hI.inv.mod.unch (UR.mono hRw) (winW_mo hL hI.inv.mod) hn
    -- `R` represents `P`, and `E` still `[m]P`.
    obtain b64 : ∀ x ∈ winSlots K, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
      have := hL.lay.le x hx; omega_using [hn, this]
    obtain eE : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal t.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
      intro x hx
      obtain hxo : x ∈ winOther K := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]
      refine UR.wordsVal (fun w hw => ?_) (b64 x (winOther_mem hxo))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      obtain neRE : ∀ y ∈ [K.R.x, K.R.y, K.R.z], x ≠ y := fun y hy e => hRE y hy (by
        rw [← e]; refine List.mem_append_left _ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with h | h | h <;> simp [h])
      rcases hw with rfl | rfl | rfl <;> dsimp only <;>
        exact hL.apart₂ (winOther_ws K _ hxo) (winOther_ws K _ (rO _ (by simp))) (neRE _ (by simp))
    obtain eR : ∀ x ∈ [(K.R.x, K.P.x), (K.R.y, K.P.y), (K.R.z, K.P.z)],
        wordsVal t.mem base x.1 K.M.n = wordsVal s₀.mem base x.2 K.M.n := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [c1, tP _ (by simp)]
      · rw [c2, tP _ (by simp)]
      · rw [c3, tP _ (by simp)]
    obtain hlt : ∀ x ∈ [K.R.x, K.R.y, K.R.z, K.E.x, K.E.y, K.E.z], wordsVal t.mem base x K.M.n < C.p := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [eR (K.R.x, K.P.x) (by simp)]; exact hF.ro_lt _ (by simp [winRo])
      · rw [eR (K.R.y, K.P.y) (by simp)]; exact hF.ro_lt _ (by simp [winRo])
      · rw [eR (K.R.z, K.P.z) (by simp)]; exact hF.ro_lt _ (by simp [winRo])
      · rw [eE _ (by simp)]; exact hI.lt _ (by simp)
      · rw [eE _ (by simp)]; exact hI.lt _ (by simp)
      · rw [eE _ (by simp)]; exact hI.lt _ (by simp)
    obtain repR : Rep C (tmv C K.M.n base t K.R.x) (tmv C K.M.n base t K.R.y) (tmv C K.M.n base t K.R.z)
        (mul 1 P) := by
      show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
      rw [eR (K.R.x, K.P.x) (by simp), eR (K.R.y, K.P.y) (by simp), eR (K.R.z, K.P.z) (by simp), mul_one_pt]
      exact hF.pt
    obtain repE : Rep C (tmv C K.M.n base t K.E.x) (tmv C K.M.n base t K.E.y) (tmv C K.M.n base t K.E.z)
        (mul m P) := by
      show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
      rw [eE _ (by simp), eE _ (by simp), eE _ (by simp)]
      exact hI.rep
    refine WP.mono (hadd t Ut0 hst hMt hlt (hC.onCurve_mul hP 1) (hC.onCurve_mul hP m) repR repE)
      fun s₂ ⟨sc, kr, U, lt, _, rD⟩ => ⟨sc, (kt.mono fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; simp [clob]).trans kr, (Ut.trans U).mono fun w hw => ?_,
        fun x hx => lt x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
                             rcases hx with h | h | h <;> simp [h]), ?_⟩
    · rcases List.mem_append.mp hw with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        simp only [List.mem_append, List.mem_map, List.mem_cons]
        rcases h with rfl | rfl | rfl <;> simp
      · exact h
    · rw [hC.add_mul_mul hP, Nat.add_comm] at rD
      exact rD
  refine WP.seq (WP.mono W fun s₂ ⟨hs₂, k₂, U₂, dlt, dRep⟩ => ?_)
  -- `E = D`.
  obtain eO : ∀ y ∈ [K.E.x, K.E.y, K.E.z, K.D.x, K.D.y, K.D.z], y ∈ winOther K := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]
  obtain ⟨-, -, -, -, exy, exz, eyz, hED, -, -⟩ := hL.other_ne
  obtain hEd : ∀ x ∈ [K.E.x, K.E.y, K.E.z], x ∉ [K.D.x, K.D.y, K.D.z] := by
    intro x hx hd
    refine hED x hx (List.mem_cons_of_mem _ ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [rcbW]
  refine WP.seq (WP.mono (copyPt_ok hs₂ (o := K.E) (a := K.D) (n := K.M.n)
    (fun x hx => hL.lay.le x (winOther_mem (eO x hx))) (fun x hx => hA.sl x (winOther_mem (eO x hx)))
    (fun x hx y hy hxy => hL.apart₂ (winOther_ws K x (eO x (List.mem_append_left [K.D.x, K.D.y, K.D.z] hx)))
      (winOther_ws K y (eO y hy)) hxy) hEd ⟨exy, exz, eyz⟩) fun s₃ ⟨e1, e2, e3, k₃, U₃⟩ => ?_)
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  obtain x₃ : s₃.gpr .x19 = BitVec.ofNat 64 (7 - m) := by
    rw [k₃.gpr _ (by decide), k₂.gpr _ (fun h => by
    rcases List.mem_cons.mp h with h | h
    · exact absurd h (by decide)
    · exact x19_not_clob _ h), x₁]; congr 1; omega_using []
  -- `D` into entry `m + 1`.
  refine WP.mono (storeEntry_ok hL hA (i := 7 - m) (by omega_using [h1]) hs₃ x₃)
    fun s₄ ⟨f1, f2, f3, k₄, U₄⟩ => ?_
  rw [show 8 - (7 - m) = m + 1 by omega_using [h7]] at f1 f2 f3 U₄
  obtain b64 : ∀ x ∈ winSlots K, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := hL.lay.le x hx; omega_using [hn, this]
  obtain sT := tblPt_slots K (m := m + 1) (by omega_using []) (by omega_using [h7])
  -- `D` is kept by the copy into `E`, and `E` by the store.
  obtain dE : ∀ x ∈ [K.D.x, K.D.y, K.D.z], wordsVal s₃.mem base x K.M.n = wordsVal s₂.mem base x K.M.n := by
    intro x hx
    refine U₃.wordsVal (fun w hw => ?_) (b64 x (winOther_mem (eO x (List.mem_append_right [K.E.x, K.E.y, K.E.z] hx))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain hxE : ∀ y ∈ [K.E.x, K.E.y, K.E.z], x ≠ y := fun y hy hxy => hEd y hy (hxy ▸ hx)
    rcases hw with rfl | rfl | rfl <;> dsimp only <;>
      exact hL.apart₂ (winOther_ws K x (eO x (List.mem_append_right [K.E.x, K.E.y, K.E.z] hx)))
        (winOther_ws K _ (eO _ (by simp))) (hxE _ (by simp))
  obtain tE : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s₄.mem base x K.M.n = wordsVal s₃.mem base x K.M.n := by
    intro x hx
    refine U₄.wordsVal (fun w hw => ?_) (b64 x (winOther_mem (eO x (List.mem_append_left [K.D.x, K.D.y, K.D.z] hx))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain hxo : x ∈ winRo K ++ winOther K := List.mem_append_right _ (eO x (List.mem_append_left [K.D.x, K.D.y, K.D.z] hx))
    rcases hw with rfl | rfl | rfl <;> dsimp only
    · obtain ⟨i, hi, e, -, -⟩ := tblPt_mem K (m := m + 1) (by omega_using []) (by omega_using [h7]) _ (by simp : (K.tblPt (m + 1)).x ∈ _)
      rw [e]; exact hL.tbl_apart hxo hi
    · obtain ⟨i, hi, e, -, -⟩ := tblPt_mem K (m := m + 1) (by omega_using []) (by omega_using [h7]) _ (by simp : (K.tblPt (m + 1)).y ∈ _)
      rw [e]; exact hL.tbl_apart hxo hi
    · obtain ⟨i, hi, e, -, -⟩ := tblPt_mem K (m := m + 1) (by omega_using []) (by omega_using [h7]) _ (by simp : (K.tblPt (m + 1)).z ∈ _)
      rw [e]; exact hL.tbl_apart hxo hi
  obtain vEx : wordsVal s₄.mem base K.E.x K.M.n = wordsVal s₂.mem base K.D.x K.M.n := by
    rw [tE _ (by simp), e1]
  obtain vEy : wordsVal s₄.mem base K.E.y K.M.n = wordsVal s₂.mem base K.D.y K.M.n := by
    rw [tE _ (by simp), e2]
  obtain vEz : wordsVal s₄.mem base K.E.z K.M.n = wordsVal s₂.mem base K.D.z K.M.n := by
    rw [tE _ (by simp), e3]
  obtain vTx : wordsVal s₄.mem base (K.tblPt (m + 1)).x K.M.n = wordsVal s₂.mem base K.D.x K.M.n := by
    rw [f1, dE _ (by simp)]
  obtain vTy : wordsVal s₄.mem base (K.tblPt (m + 1)).y K.M.n = wordsVal s₂.mem base K.D.y K.M.n := by
    rw [f2, dE _ (by simp)]
  obtain vTz : wordsVal s₄.mem base (K.tblPt (m + 1)).z K.M.n = wordsVal s₂.mem base K.D.z K.M.n := by
    rw [f3, dE _ (by simp)]
  -- What the step writes: the addition's slots and temporary area, `E` and the entry.
  obtain UU := U₂.trans (U₃.trans U₄)
  obtain L2 : ∀ w ∈ ([K.R.x, K.R.y, K.R.z] ++ rcbW K.S K.D).map (·, 8 * K.M.n) ++ [(K.M.tmp, 8 * K.M.n)],
      w = (K.M.tmp, 8 * K.M.n) ∨ ∃ y ∈ winOther K, w = (y, 8 * K.M.n) := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      refine Or.inr ⟨y, ?_, rfl⟩
      rcases List.mem_append.mp hy with hy | hy
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]
      · exact List.mem_append_right _ hy
    · exact Or.inl (List.mem_singleton.mp h)
  obtain L3 : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)],
      ∃ y ∈ winOther K, w = (y, 8 * K.M.n) := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨_, by simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true], rfl⟩
    · exact ⟨_, by simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true], rfl⟩
    · exact ⟨_, by simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true], rfl⟩
  obtain L4 : ∀ w ∈ [((K.tblPt (m + 1)).x, 8 * K.M.n), ((K.tblPt (m + 1)).y, 8 * K.M.n),
      ((K.tblPt (m + 1)).z, 8 * K.M.n)], ∃ y ∈ [(K.tblPt (m + 1)).x, (K.tblPt (m + 1)).y,
        (K.tblPt (m + 1)).z], w = (y, 8 * K.M.n) := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨_, by simp, rfl⟩
    · exact ⟨_, by simp, rfl⟩
    · exact ⟨_, by simp, rfl⟩
  obtain split : ∀ {Q : Nat × Nat → Prop}, (w : Nat × Nat) →
      w ∈ ([K.R.x, K.R.y, K.R.z] ++ rcbW K.S K.D).map (·, 8 * K.M.n) ++ [(K.M.tmp, 8 * K.M.n)] ++
        ([(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)] ++
          [((K.tblPt (m + 1)).x, 8 * K.M.n), ((K.tblPt (m + 1)).y, 8 * K.M.n),
            ((K.tblPt (m + 1)).z, 8 * K.M.n)]) →
      Q (K.M.tmp, 8 * K.M.n) → (∀ y ∈ winOther K, Q (y, 8 * K.M.n)) →
      (∀ y ∈ [(K.tblPt (m + 1)).x, (K.tblPt (m + 1)).y, (K.tblPt (m + 1)).z], Q (y, 8 * K.M.n)) → Q w := by
    intro Q w hw qt qo qT
    rcases List.mem_append.mp hw with h | h
    · rcases L2 w h with rfl | ⟨y, hy, rfl⟩
      · exact qt
      · exact qo y hy
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨y, hy, rfl⟩ := L3 w h; exact qo y hy
      · obtain ⟨y, hy, rfl⟩ := L4 w h; exact qT y hy
  obtain U : Unch base (winW K) s.mem s₄.mem := by
    rw [← m₁]
    refine UU.mono fun w hw => split w hw (by simp [winW])
      (fun y hy => by simp only [winW, List.mem_append, List.mem_map]; exact Or.inl ⟨y, winOther_ws K y hy, rfl⟩)
      (fun y hy => by simp only [winW, List.mem_append, List.mem_map]; exact Or.inl ⟨y, (sT y hy).2, rfl⟩)
  obtain keep : KeepRegs (.x30 :: .x19 :: clob K.M.n) s s₄ := by
    obtain c1 : ∀ r ∈ [Reg.x1], r ∈ Reg.x30 :: Reg.x19 :: clob K.M.n := by intro r hr; simp at hr; subst hr; simp [clob]
    obtain c2 : ∀ r ∈ [Reg.x1, Reg.x2, Reg.x4], r ∈ Reg.x30 :: Reg.x19 :: clob K.M.n := by
      intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [clob]
    exact (((Keeps.regs k₁).mono fun r hr => by simp at hr; simp [hr]).trans
      ((k₂.mono fun r hr => by
          rcases List.mem_cons.mp hr with h | h
          · exact List.mem_cons.mpr (Or.inl h)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)).trans ((k₃.mono c1).trans (k₄.mono c2))))
  refine ⟨⟨⟨hs₃.of_keepRegs k₄ (by decide), hI.inv.keep.trans keep,
    (hI.inv.unch.trans U).mono fun w hw => by rcases List.mem_append.mp hw with h | h <;> exact h,
    hI.inv.mod.unch U (winW_mo hL hI.inv.mod) hn, fun j hj1 hjm => ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rcases Nat.lt_or_ge j (m + 1) with hj | hj
    · -- An entry built before keeps its numbers.
      obtain Tj := hI.inv.tbl j hj1 (by omega_using [hj])
      obtain sj := tblPt_slots K (m := j) hj1 (by omega_using [h7, hj])
      obtain e : ∀ x ∈ [(K.tblPt j).x, (K.tblPt j).y, (K.tblPt j).z],
          wordsVal s₄.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
        intro x hx
        rw [← m₁]
        obtain ⟨i, hi, hxi, -, -⟩ := tblPt_mem K hj1 (by omega_using [h7, hj]) x hx
        refine UU.wordsVal (fun w hw => split (Q := fun w =>
            x + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x) w hw
          (by rw [hxi]; exact hL.lay.tmp _ (by
            simp only [winSlots, List.mem_append]; exact Or.inr (winTbl_mem K hi)))
          (fun y hy => by rw [hxi]; exact (hL.tbl_apart (List.mem_append_right _ hy) hi).symm)
          (fun y hy => tbl_apart_entry (K := K) hj1 (by omega_using [h7, hj]) (by omega_using []) (by omega_using [h7]) (by omega_using [hj]) x hx
            y hy)) (b64 _ (sj _ hx).1)
      refine ⟨fun x hx => by rw [e x hx]; exact Tj.1 x hx, ?_⟩
      obtain ex : ∀ x ∈ [(K.tblPt j).x, (K.tblPt j).y, (K.tblPt j).z],
          tmv C K.M.n base s₄ x = tmv C K.M.n base s x := fun x hx => by
        show toM _ _ _ = toM _ _ _; rw [e x hx]
      rw [ex _ (by simp), ex _ (by simp), ex _ (by simp)]
      exact Tj.2
    · obtain rfl : j = m + 1 := by omega_using [hjm, hj]
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · rw [vTx]; exact dlt _ (by simp)
        · rw [vTy]; exact dlt _ (by simp)
        · rw [vTz]; exact dlt _ (by simp)
      · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
        rw [vTx, vTy, vTz]; exact dRep
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [vEx]; exact dlt _ (by simp)
    · rw [vEy]; exact dlt _ (by simp)
    · rw [vEz]; exact dlt _ (by simp)
  · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [vEx, vEy, vEz]; exact dRep
  · rw [k₄.gpr _ (by decide), x₃]; congr 1; omega_using []
  · rw [k₄.gpr _ (by decide), x₃]; congr 1; omega_using []

/-- The table `[1 … 8]P`. -/

theorem buildC_ok {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    (hA : WinA K) (hC : Law C) {P : Point C}
    (hP : onCurve C P = true) {s : State} (hs : Scr s base size) (hM : ModOkA K.M size C.p s.mem base)
    (hF : WinFixed K C base s P k) {ad : Prog isa}
    (hadd : ∀ t, Unch base (winW K) s.mem t.mem → WAddAt K C base size ad t) :
    WP isa (WinCfg.build K none (some ad)) s (BuildInvC K C base size P s 8) := by
  have hn := hs.nowrap
  obtain s1 := tblPt_slots K (m := 1) (Nat.le_refl _) (by omega_using [])
  obtain pRo : ∀ x ∈ [K.P.x, K.P.y, K.P.z], x ∈ winRo K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [winRo]
  obtain eO : ∀ x ∈ [K.E.x, K.E.y, K.E.z], x ∈ winOther K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]
  obtain b64 : ∀ x ∈ winSlots K, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := hL.lay.le x hx; omega_using [hn, this]
  -- `[1]P = P`.
  obtain tP : ∀ x ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z], ∀ y ∈ [K.P.x, K.P.y, K.P.z],
      x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := by
    intro x hx y hy
    obtain ⟨i, hi, rfl, -, -⟩ := tblPt_mem K (m := 1) (Nat.le_refl _) (by omega_using []) x hx
    exact (hL.tbl_apart (List.mem_append_left _ (pRo y hy)) hi).symm
  obtain ne1 : (K.tblPt 1).x ≠ (K.tblPt 1).y ∧ (K.tblPt 1).x ≠ (K.tblPt 1).z ∧
      (K.tblPt 1).y ≠ (K.tblPt 1).z := by
    rw [tblPt_x, tblPt_y, tblPt_z]
    exact ⟨hL.tbl_ne₂ (by omega_using []), hL.tbl_ne₂ (by omega_using []), hL.tbl_ne₂ (by omega_using [])⟩
  obtain slP : ∀ x ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z, K.P.x, K.P.y, K.P.z], x ∈ winSlots K := by
    intro x hx
    rcases List.mem_append.mp (show x ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z] ++
      [K.P.x, K.P.y, K.P.z] from hx) with h | h
    · exact (s1 x h).1
    · exact winRo_slots K x (pRo x h)
  rw [WinCfg.build]
  refine WP.seq ?_
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (copyPt_ok hs (o := K.tblPt 1) (a := K.P) (n := K.M.n)
    (fun x hx => hL.lay.le x (slP x hx)) (fun x hx => hA.sl x (slP x hx))
    (fun x hx y hy hxy => by
      rcases List.mem_append.mp (show y ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z] ++
        [K.P.x, K.P.y, K.P.z] from hy) with h | h
      · exact hL.apart₂ (s1 x hx).2 (s1 y h).2 hxy
      · exact tP x hx y h)
    (fun x hx h => by have := tP x hx x h; have := hL.n0; omega_arith) ne1) fun s₁ ⟨a1, a2, a3, k₁, U₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  -- `E = P`.
  obtain ⟨-, -, -, -, exy, exz, eyz, -⟩ := hL.other_ne
  obtain eP : ∀ x ∈ [K.E.x, K.E.y, K.E.z], ∀ y ∈ [K.P.x, K.P.y, K.P.z], x ≠ y := fun x hx y hy h =>
    hL.ro y (pRo y hy) (h ▸ eO x hx)
  obtain slE : ∀ x ∈ [K.E.x, K.E.y, K.E.z, K.P.x, K.P.y, K.P.z], x ∈ winSlots K := by
    intro x hx
    rcases List.mem_append.mp (show x ∈ [K.E.x, K.E.y, K.E.z] ++ [K.P.x, K.P.y, K.P.z] from hx) with h | h
    · exact winOther_mem (eO x h)
    · exact winRo_slots K x (pRo x h)
  rw [WP.block_append_iff]
  refine WP.mono (copyPt_ok hs₁ (o := K.E) (a := K.P) (n := K.M.n)
    (fun x hx => hL.lay.le x (slE x hx)) (fun x hx => hA.sl x (slE x hx))
    (fun x hx y hy hxy => hL.lay.apart x y (slE x (List.mem_append_left [K.P.x, K.P.y, K.P.z] hx)) (slE y hy) hxy)
    (fun x hx h => eP x hx x h rfl) ⟨exy, exz, eyz⟩) fun s₂ ⟨c1, c2, c3, k₂, U₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  refine WP.mono (setCounter_ok s₂ (j := 7) (by decide)) fun s₃ ⟨x₃, k₃⟩ => ?_
  -- The invariant for `[1]P`.
  obtain U : Unch base (winW K) s.mem s₃.mem := by
    rw [k₃.mem]
    refine (U₁.trans U₂).mono fun w hw => ?_
    rcases List.mem_append.mp hw with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [winW, List.mem_append, List.mem_map]
      rcases h with rfl | rfl | rfl
      · exact Or.inl ⟨_, (s1 _ (by simp)).2, rfl⟩
      · exact Or.inl ⟨_, (s1 _ (by simp)).2, rfl⟩
      · exact Or.inl ⟨_, (s1 _ (by simp)).2, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [winW, List.mem_append, List.mem_map]
      rcases h with rfl | rfl | rfl
      · exact Or.inl ⟨_, winOther_ws K _ (eO _ (by simp)), rfl⟩
      · exact Or.inl ⟨_, winOther_ws K _ (eO _ (by simp)), rfl⟩
      · exact Or.inl ⟨_, winOther_ws K _ (eO _ (by simp)), rfl⟩
  have m₃ : s₃.mem = s₂.mem := k₃.mem
  -- `[1]P` is kept by the copy into `E`.
  obtain kT : ∀ x ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z],
      wordsVal s₃.mem base x K.M.n = wordsVal s₁.mem base x K.M.n := by
    intro x hx
    rw [m₃]
    refine U₂.wordsVal (fun w hw => ?_) (b64 x (s1 x hx).1)
    obtain ⟨i, hi, rfl, -, -⟩ := tblPt_mem K (m := 1) (Nat.le_refl _) (by omega_using []) x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact (hL.tbl_apart (x := K.E.x) (List.mem_append_right _
      (by simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true])) hi).symm
    · exact (hL.tbl_apart (x := K.E.y) (List.mem_append_right _
      (by simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true])) hi).symm
    · exact (hL.tbl_apart (x := K.E.z) (List.mem_append_right _
      (by simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true])) hi).symm
  obtain kP : ∀ x ∈ [K.P.x, K.P.y, K.P.z], wordsVal s₁.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
    intro x hx
    refine U₁.wordsVal (fun w hw => ?_) (b64 x (winRo_slots K x (pRo x hx)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;>
      exact (tP _ (by simp) x hx).symm
  obtain c1' : ∀ r ∈ [Reg.x1], r ∈ Reg.x30 :: Reg.x19 :: clob K.M.n := by intro r hr; simp at hr; subst hr; simp [clob]
  obtain I₁ : BuildInvEC K C base size P s 1 s₃ := by
    refine ⟨⟨hs₂.of_keeps k₃ (by decide), ((k₁.mono c1').trans (k₂.mono c1')).trans
      ((Keeps.regs k₃).mono fun r hr => by simp at hr; simp [hr]), U, hM.unch U (winW_mo hL hM) hn,
      fun j hj1 hj => ?_⟩, fun x hx => ?_, ?_, by rw [x₃]⟩
    · obtain rfl : j = 1 := by omega_using [hj1, hj]
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · rw [kT _ (by simp), a1]; exact hF.ro_lt _ (by simp [winRo])
        · rw [kT _ (by simp), a2]; exact hF.ro_lt _ (by simp [winRo])
        · rw [kT _ (by simp), a3]; exact hF.ro_lt _ (by simp [winRo])
      · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
        rw [kT _ (by simp), kT _ (by simp), kT _ (by simp), a1, a2, a3, mul_one_pt]
        exact hF.pt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [m₃]
      rcases hx with rfl | rfl | rfl
      · rw [c1, kP _ (by simp)]; exact hF.ro_lt _ (by simp [winRo])
      · rw [c2, kP _ (by simp)]; exact hF.ro_lt _ (by simp [winRo])
      · rw [c3, kP _ (by simp)]; exact hF.ro_lt _ (by simp [winRo])
    · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
      rw [m₃, c1, c2, c3, kP _ (by simp), kP _ (by simp), kP _ (by simp), mul_one_pt]
      exact hF.pt
  exact countLoop_ok (Inv := fun j t => BuildInvEC K C base size P s (8 - j) t) (n := 7) (by decide)
    (fun j t h1 h2 hi => WP.mono (buildStepC_ok hL hA hC hP hF (m := 8 - j) (by omega_using [h2]) (by omega_using [h1]) hi hadd)
      fun u ⟨I, x⟩ => ⟨by rw [show 8 - (j - 1) = 8 - j + 1 by omega_using [h1, h2]]; exact I,
        by rw [x]; congr 1; omega_using [h2]⟩)
    (fun t hi => hi.inv) (by decide) I₁


end VG.Proof.Weierstrass.AArch64
