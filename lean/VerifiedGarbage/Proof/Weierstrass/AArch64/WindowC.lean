module
-- separate module: the window method by calls of any complete addition, for any curve, not only the verification's

public import VerifiedGarbage.Proof.Weierstrass.AArch64.WinSelV
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowBase
import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowEntry
import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowQuad
import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowSum
import VerifiedGarbage.Proof.Weierstrass.AArch64.AddCall
import VerifiedGarbage.Proof.Weierstrass.AArch64.SetConst
import VerifiedGarbage.Proof.Weierstrass.AArch64.Loop
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd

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


/-! ## The loop -/

/-- `WinSt` for additions that change `x30`. -/
structure WinStC (K : WinCfg) (C : Curve) (base : Addr) (size : Nat) (P : Point C) (s₀ s : State) :
    Prop where
  scr : Scr s base size
  keep : KeepRegs (.x30 :: combClob K.M.n) s₀ s
  unch : Unch base (winW K) s₀.mem s.mem
  mod : ModOkA K.M size C.p s.mem base
  tbl : TblOk K C base P 8 s

theorem combClob_x30 {n : Nat} : ∀ r ∈ combClob n, r ∈ Reg.x30 :: combClob n :=
  fun _ h => List.mem_cons_of_mem _ h

theorem clob_x30Comb {n : Nat} : ∀ r ∈ Reg.x30 :: clob n, r ∈ Reg.x30 :: combClob n := fun r h => by
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (clob_combClob r h)

theorem x19_not_x30Clob {n : Nat} : Reg.x19 ∉ Reg.x30 :: clob n := fun h => by
  rcases List.mem_cons.mp h with h | h
  · exact absurd h (by decide)
  · exact x19_not_clob _ h

/-- The state after a change of `loopW` only. -/
theorem WinStC.next {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    {P : Point C} {s₀ s s' : State} (h : WinStC K C base size P s₀ s) (hs' : Scr s' base size)
    (hk : KeepRegs (.x30 :: combClob K.M.n) s s') (hU : Unch base (loopW K) s.mem s'.mem) :
    WinStC K C base size P s₀ s' :=
  ⟨hs', h.keep.trans hk, (h.unch.trans hU).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact loopW_sub K w hw,
    h.mod.unch hU (fun w hw => winW_mo hL h.mod w (loopW_sub K w hw)) h.scr.nowrap,
    h.tbl.unch hL hU h.scr.nowrap⟩

theorem WinStC.zero {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    {P : Point C} {s₀ s : State} (h : WinStC K C base size P s₀ s) (hF : WinFixed K C base s₀ P k) :
    wordsVal s.mem base K.zero K.M.n = 0 := by
  rw [hL.ro_val h.unch h.scr.nowrap (by simp [winRo])]; exact hF.zero

/-- `WinInv` for additions that change `x30`. -/
structure WinInvC (K : WinCfg) (C : Curve) (base : Addr) (size k : Nat) (P : Point C) (s₀ s : State)
    (j : Nat) : Prop where
  st : WinStC K C base size P s₀ s
  x19 : s.gpr .x19 = BitVec.ofNat 64 j
  lt : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s K.R.x) (tmv C K.M.n base s K.R.y) (tmv C K.M.n base s K.R.z)
    (mul (winE k K.J j) P)

/-- The count of the doublings: `x19 = j + 4 · 2 ^ 32`. -/
theorem dblSet4_ok (s : State) {j : Nat} (hx : s.gpr .x19 = BitVec.ofNat 64 j) :
    WP isa (.block [.movz .x .x2 4 2, .add .x .x19 .x19 .x2]) s fun t =>
      t.gpr .x19 = BitVec.ofNat 64 (j + 2 ^ 32 * 4) ∧ Keeps [.x2, .x19] s t := by
  obtain c4 : (4 : BitVec 16).setWidth 64 <<< (16 * 2) = BitVec.ofNat 64 (2 ^ 32 * 4) := by
    apply BitVec.eq_of_toNat_eq; simp
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Size.bits, show 16 * 2 < 64 by decide, ite_true,
    c4, Option.some.injEq, exists_eq_left', read_x]
  simp (disch := decide) only [RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne, BitVec.setWidth_eq, hx]
  refine ⟨BitVec.ofNat_add_ofNat .., fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- One less doubling to count, of four: `x19 = j + 2 ^ 32 c` and `x2 = c`. -/
theorem dblCnt4_ok (s : State) {j c : Nat} (hj : j < 2 ^ 32) (hc : c < 4)
    (hx : s.gpr .x19 = BitVec.ofNat 64 (j + 2 ^ 32 * (c + 1))) :
    WP isa (.block [.movz .x .x2 1 2, .sub .x .x19 .x19 .x2, .lsr .x .x2 .x19 32]) s fun t =>
      t.gpr .x19 = BitVec.ofNat 64 (j + 2 ^ 32 * c) ∧ t.gpr .x2 = BitVec.ofNat 64 c ∧
      Keeps [.x2, .x19] s t := by
  obtain c1 : (1 : BitVec 16).setWidth 64 <<< (16 * 2) = BitVec.ofNat 64 (2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq; simp
  obtain e : BitVec.ofNat 64 (j + 2 ^ 32 * (c + 1)) - BitVec.ofNat 64 (2 ^ 32) =
      BitVec.ofNat 64 (j + 2 ^ 32 * c) := by
    rw [Nat.mul_succ, ← Nat.add_assoc, ← BitVec.ofNat_add_ofNat, BitVec.add_sub_cancel]
  obtain hlt : j + 2 ^ 32 * c < 2 ^ 64 := by omega_using [hj, hc]
  obtain l : BitVec.ofNat 64 (j + 2 ^ 32 * c) >>> 32 = BitVec.ofNat 64 c := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (by omega_using [hc]), Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hj, Nat.zero_add]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Size.bits, show 16 * 2 < 64 by decide,
    ite_true, c1, Option.some.injEq, exists_eq_left', read_x]
  simp (disch := decide) only [RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne, BitVec.setWidth_eq, hx, e, l]
  refine ⟨trivial, trivial, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

theorem rO_C {K : WinCfg} : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x ∈ winOther K := by
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]

theorem eO_C {K : WinCfg} : ∀ x ∈ [K.E.x, K.E.y, K.E.z], x ∈ winOther K := by
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]

/-- What an addition writes is what the loop writes. -/
theorem addW_loopW {K : WinCfg} :
    ∀ w ∈ ([K.R.x, K.R.y, K.R.z] ++ rcbW K.S K.D).map (·, 8 * K.M.n) ++ [(K.M.tmp, 8 * K.M.n)],
      w ∈ loopW K := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    refine List.mem_append_left _ (List.mem_map_of_mem ?_)
    rcases List.mem_append.mp hy with hy | hy
    · exact rO_C y hy
    · exact List.mem_append_right _ hy
  · exact List.mem_append_right _ h

/-- `R = 2R`: `E = R`, then the addition. -/
theorem dblC_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hA : WinA K) (hC : Law C) {P : Point C} (hP : onCurve C P = true) {s₀ s : State}
    (hS : WinStC K C base size P s₀ s) {e : Nat}
    (hlt : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s.mem base x K.M.n < C.p)
    (hR : Rep C (tmv C K.M.n base s K.R.x) (tmv C K.M.n base s K.R.y) (tmv C K.M.n base s K.R.z)
      (mul e P)) {ad : Prog isa}
    (hadd : ∀ t, Unch base (winW K) s₀.mem t.mem → WAddAt K C base size ad t) :
    WP isa (WinCfg.dblC K ad) s fun t => WinStC K C base size P s₀ t ∧
      KeepRegs (.x30 :: clob K.M.n) s t ∧
      (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal t.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base t K.R.x) (tmv C K.M.n base t K.R.y) (tmv C K.M.n base t K.R.z)
        (mul (2 * e) P) := by
  have hn := hS.scr.nowrap
  obtain ⟨-, -, -, hRE, exy, exz, eyz, -⟩ := hL.other_ne
  obtain sl : ∀ x ∈ [K.E.x, K.E.y, K.E.z, K.R.x, K.R.y, K.R.z], x ∈ winOther K := by
    intro x hx
    rcases List.mem_append.mp (show x ∈ [K.E.x, K.E.y, K.E.z] ++ [K.R.x, K.R.y, K.R.z] from hx) with h | h
    · exact eO_C x h
    · exact rO_C x h
  obtain hER : ∀ x ∈ [K.E.x, K.E.y, K.E.z], x ∉ [K.R.x, K.R.y, K.R.z] := fun x hx h =>
    hRE x h (List.mem_append_left _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h | h <;> simp [h]))
  rw [WinCfg.dblC]
  refine WP.seq (WP.mono (copyPt_ok hS.scr (o := K.E) (a := K.R) (n := K.M.n)
    (fun x hx => hL.lay.le x (winOther_mem (sl x hx))) (fun x hx => hA.sl x (winOther_mem (sl x hx)))
    (fun x hx y hy hxy => hL.apart₂ (winOther_ws K x (sl x (List.mem_append_left [K.R.x, K.R.y, K.R.z] hx)))
      (winOther_ws K y (sl y hy)) hxy) hER ⟨exy, exz, eyz⟩) fun t ⟨c1, c2, c3, kt, Ut⟩ => ?_)
  obtain hst := hS.scr.of_keepRegs kt (by decide)
  obtain UE : Unch base (loopW K) s.mem t.mem := Ut.mono fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact List.mem_append_left _ (List.mem_map_of_mem (eO_C _ (by simp)))
  obtain St : WinStC K C base size P s₀ t := hS.next hL hst (kt.mono fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; simp [combClob, clob]) UE
  -- `R` is kept by the copy.
  obtain eR : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal t.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
    intro x hx
    refine Ut.wordsVal (fun w hw => ?_) (by have := hL.lay.le x (winOther_mem (rO_C x hx)); omega_using [hn, this])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> dsimp only <;>
      exact hL.apart₂ (winOther_ws K x (rO_C x hx)) (winOther_ws K _ (eO_C _ (by simp)))
        (fun h => hER _ (by simp) (h ▸ hx))
  obtain hlt' : ∀ x ∈ [K.R.x, K.R.y, K.R.z, K.E.x, K.E.y, K.E.z], wordsVal t.mem base x K.M.n < C.p := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [eR _ (by simp)]; exact hlt _ (by simp)
    · rw [eR _ (by simp)]; exact hlt _ (by simp)
    · rw [eR _ (by simp)]; exact hlt _ (by simp)
    · rw [c1]; exact hlt _ (by simp)
    · rw [c2]; exact hlt _ (by simp)
    · rw [c3]; exact hlt _ (by simp)
  obtain repR : Rep C (tmv C K.M.n base t K.R.x) (tmv C K.M.n base t K.R.y) (tmv C K.M.n base t K.R.z)
      (mul e P) := by
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [eR _ (by simp), eR _ (by simp), eR _ (by simp)]; exact hR
  obtain repE : Rep C (tmv C K.M.n base t K.E.x) (tmv C K.M.n base t K.E.y) (tmv C K.M.n base t K.E.z)
      (mul e P) := by
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [c1, c2, c3]; exact hR
  refine WP.mono (hadd t St.unch St.scr St.mod hlt' (hC.onCurve_mul hP e) (hC.onCurve_mul hP e) repR repE)
    fun u ⟨su, ku, Uu, lu, ru, _⟩ => ⟨St.next hL su (ku.mono clob_x30Comb) (Uu.mono addW_loopW),
      (kt.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp [clob]).trans ku,
      fun x hx => lu x (List.mem_append_left [K.D.x, K.D.y, K.D.z] hx), ?_⟩
  rw [hC.add_mul_mul hP, ← Nat.two_mul] at ru
  exact ru

/-- `R = 16 R`: `[e]P` to `[16 e]P`. -/
theorem quadC_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hA : WinA K) (hC : Law C) {P : Point C} (hP : onCurve C P = true) {s₀ s : State}
    (hS : WinStC K C base size P s₀ s) {e j : Nat} (hj : j < 2 ^ 32)
    (hx : s.gpr .x19 = BitVec.ofNat 64 j)
    (hlt : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s.mem base x K.M.n < C.p)
    (hR : Rep C (tmv C K.M.n base s K.R.x) (tmv C K.M.n base s K.R.y) (tmv C K.M.n base s K.R.z)
      (mul e P)) {ad : Prog isa}
    (hadd : ∀ t, Unch base (winW K) s₀.mem t.mem → WAddAt K C base size ad t) :
    WP isa (WinCfg.quadC K ad) s fun s' =>
      WinStC K C base size P s₀ s' ∧ s'.gpr .x19 = s.gpr .x19 ∧
      (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.R.x) (tmv C K.M.n base s' K.R.y) (tmv C K.M.n base s' K.R.z)
        (mul (16 * e) P) := by
  obtain cc : ∀ r ∈ [Reg.x2, .x19], r ∈ Reg.x30 :: combClob K.M.n := by
    intro r hr
    simp only [combClob, clob, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl <;> simp
  rw [WinCfg.quadC]
  refine WP.seq (WP.mono (dblSet4_ok s hx) fun s₁ ⟨x₁, k₁⟩ => ?_)
  obtain hs₁ := hS.scr.of_keeps k₁ (by decide)
  obtain S₁ := hS.next hL hs₁ ((Keeps.regs k₁).mono cc) (by rw [k₁.mem]; exact Unch.refl _ _ _)
  obtain tm : ∀ x, tmv C K.M.n base s₁ x = tmv C K.M.n base s x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [k₁.mem]
  refine WP.loop (M := isa) (fun c t => 1 ≤ c ∧ c ≤ 4 ∧ WinStC K C base size P s₀ t ∧
      t.gpr .x19 = BitVec.ofNat 64 (j + 2 ^ 32 * c) ∧
      (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal t.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base t K.R.x) (tmv C K.M.n base t K.R.y) (tmv C K.M.n base t K.R.z)
        (mul (2 ^ (4 - c) * e) P))
    (fun c t ⟨hc, hc4, St, xt, lt, rt⟩ => ?_) 4 s₁
    ⟨by decide, Nat.le_refl _, S₁, x₁, by rw [k₁.mem]; exact hlt, by
      rw [tm, tm, tm, show 2 ^ (4 - 4) * e = e by simp]; exact hR⟩
  refine WP.seq (WP.mono (dblC_ok hL hA hC hP St lt rt hadd) fun t₁ ⟨S₂, k₂, l₂, r₂⟩ => ?_)
  obtain x₂ : t₁.gpr .x19 = BitVec.ofNat 64 (j + 2 ^ 32 * ((c - 1) + 1)) := by
    rw [k₂.gpr _ x19_not_x30Clob, xt, Nat.sub_add_cancel hc]
  refine WP.mono (dblCnt4_ok t₁ hj (by omega_using [hc, hc4]) x₂) fun t₂ ⟨x₃, y₃, k₃⟩ => ?_
  obtain S₃ := S₂.next hL (S₂.scr.of_keeps k₃ (by decide)) ((Keeps.regs k₃).mono cc)
    (by rw [k₃.mem]; exact Unch.refl _ _ _)
  obtain tm₃ : ∀ x, tmv C K.M.n base t₂ x = tmv C K.M.n base t₁ x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [k₃.mem]
  obtain l₃ : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal t₂.mem base x K.M.n < C.p := by
    rw [k₃.mem]; exact l₂
  obtain hpow : 2 * (2 ^ (4 - c) * e) = 2 ^ (4 - (c - 1)) * e := by
    rw [show 4 - (c - 1) = (4 - c) + 1 by omega_using [hc, hc4], Nat.pow_succ, ← Nat.mul_assoc,
      Nat.mul_comm 2]
  obtain r₃ : Rep C (tmv C K.M.n base t₂ K.R.x) (tmv C K.M.n base t₂ K.R.y) (tmv C K.M.n base t₂ K.R.z)
      (mul (2 ^ (4 - (c - 1)) * e) P) := by
    rw [tm₃, tm₃, tm₃, ← hpow]; exact r₂
  obtain ev : isa.eval (.nonzero .x .x2) t₂ = some (decide (c - 1 ≠ 0)) := by
    show some (t₂.read .x .x2 != 0) = _
    rw [read_x, y₃]
    rcases (by omega_using [hc, hc4] : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) with rfl | rfl | rfl | rfl <;> rfl
  by_cases h1 : c = 1
  · subst h1
    refine Or.inl ⟨ev, S₃, ?_, l₃, ?_⟩
    · rw [x₃, hx]; rfl
    · simpa using r₃
  · refine Or.inr ⟨by rw [ev, decide_eq_true (by omega_using [hc, h1])], c - 1, by omega_using [hc],
      by omega_using [hc, h1], by omega_using [hc4], S₃, x₃, l₃, r₃⟩

/-- An iteration. -/
theorem stepC_ok {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    (hA : WinA K) (hC : Law C) {P : Point C}
    (hP : onCurve C P = true) (hpn : C.p < 2 ^ (64 * K.M.n)) (hone_lt : K.one < C.p)
    (hone : toM C.p (2 ^ (64 * K.M.n)) K.one = 1) {s₀ : State} (hF : WinFixed K C base s₀ P k)
    (hk8 : 8 * geom K.J ≤ k) {j : Nat} {s : State} (hj : 1 ≤ j) (hjn : j ≤ K.J)
    (hI : WinInvC K C base size k P s₀ s j) {ad : Prog isa} (hsel : SelOkP K size (WinCfg.selV K))
    (hadd : ∀ t, Unch base (winW K) s₀.mem t.mem → WAddAt K C base size ad t) :
    WP isa (WinCfg.stepC K ad) s fun s' =>
      WinInvC K C base size k P s₀ s' (j - 1) ∧ s'.gpr .x19 = BitVec.ofNat 64 (j - 1) := by
  have hJ := hL.J
  rw [WinCfg.stepC]
  refine WP.seq (WP.mono (decCounter_ok s hj (by omega_using [hjn, hJ]) hI.x19) fun s₁ ⟨b₁, k₁⟩ => ?_)
  obtain hS₁ := hI.st.next hL (hI.st.scr.of_keeps k₁ (by decide))
    ((Keeps.regs k₁).mono (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp [combClob]))
    (by rw [k₁.mem]; exact Unch.refl _ _ _)
  obtain lt₁ : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s₁.mem base x K.M.n < C.p := by
    rw [k₁.mem]; exact hI.lt
  obtain rep₁ : Rep C (tmv C K.M.n base s₁ K.R.x) (tmv C K.M.n base s₁ K.R.y)
      (tmv C K.M.n base s₁ K.R.z) (mul (winE k K.J j) P) := by
    obtain e : ∀ x, tmv C K.M.n base s₁ x = tmv C K.M.n base s x := fun x => by
      show toM _ _ _ = toM _ _ _; rw [k₁.mem]
    rw [e, e, e]; exact hI.rep
  refine WP.seq (WP.mono (quadC_ok hL hA hC hP hS₁ (by omega_using [hjn, hJ]) b₁ lt₁ rep₁ hadd)
    fun s₅ ⟨S₅, x₅, l₅, r₅⟩ => ?_)
  obtain hx₅ : s₅.gpr .x19 = BitVec.ofNat 64 (j - 1) := by rw [x₅, b₁]
  obtain hz₅ := S₅.zero hL hF
  obtain hbits₅ : ∀ t < 4 * K.J, s₅.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0 :=
    fun t ht => by
      have := hL.bits
      rw [S₅.unch.byte (fun w hw => by have := hL.bits_w w hw; omega_using [ht, this]) (by have := S₅.scr.nowrap; omega_arith)]
      exact hF.bits t ht
  obtain EE := winEntryRP_ok hL hA (rep_infinity' hC) Rep.negY (P := P) hpn hone_lt hone S₅.scr S₅.mod
    (i := j - 1) (by omega_using [hjn, hJ]) hx₅ hbits₅ hz₅ S₅.tbl hsel
  refine WP.seq (WP.mono (WP.seq_iff.mp EE) fun s₆' h₆ => WP.seq (WP.mono h₆ fun s₆ E₆ => ?_))
  have hn := S₅.scr.nowrap
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ loopW K := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [loopW, List.mem_append, List.mem_map, List.mem_singleton]
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨_, winE_mem _ (by simp), rfl⟩
    · exact Or.inl ⟨_, winE_mem _ (by simp), rfl⟩
    · exact Or.inl ⟨_, winE_mem _ (by simp), rfl⟩
    · exact Or.inl ⟨_, winE_mem _ (by simp), rfl⟩
    · exact Or.inr rfl
  obtain S₆ := S₅.next hL E₆.scr (E₆.keep.mono combClob_x30) (E₆.unch.mono hEW)
  -- `R` is apart from what the entry writes.
  obtain ⟨-, -, -, hRo, -⟩ := hL.other_ne
  obtain eR : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s₆.mem base x K.M.n = wordsVal s₅.mem base x K.M.n := by
    intro x hx
    obtain hxw : x ∈ winWs K := winOther_ws K x (rO_C x hx)
    refine E₆.unch.wordsVal (fun w hw => ?_) (by
      have := hL.lay.le x (winWs_slots K x hxw); omega_using [hn, this])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain hne : ∀ y ∈ [K.E.x, K.E.y, K.E.z, K.neg], x ≠ y := fun y hy e => hRo x hx (by
      rw [e]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp)
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact hL.apart₂ hxw (winOther_ws K _ (winE_mem _ (by simp))) (hne _ (by simp))
    · exact hL.apart₂ hxw (winOther_ws K _ (winE_mem _ (by simp))) (hne _ (by simp))
    · exact hL.apart₂ hxw (winOther_ws K _ (winE_mem _ (by simp))) (hne _ (by simp))
    · exact hL.apart₂ hxw (winOther_ws K _ (winE_mem _ (by simp))) (hne _ (by simp))
    · exact hL.lay.tmp x (winWs_slots K x hxw)
  obtain lt₆ : ∀ x ∈ [K.R.x, K.R.y, K.R.z, K.E.x, K.E.y, K.E.z], wordsVal s₆.mem base x K.M.n < C.p := by
    intro x hx
    rcases List.mem_append.mp (show x ∈ [K.R.x, K.R.y, K.R.z] ++ [K.E.x, K.E.y, K.E.z] from hx) with h | h
    · rw [eR x h]; exact l₅ x h
    · exact E₆.lt x h
  obtain rep₆ : Rep C (tmv C K.M.n base s₆ K.R.x) (tmv C K.M.n base s₆ K.R.y)
      (tmv C K.M.n base s₆ K.R.z) (mul (16 * winE k K.J j) P) := by
    obtain e : ∀ x ∈ [K.R.x, K.R.y, K.R.z], tmv C K.M.n base s₆ x = tmv C K.M.n base s₅ x := fun x hx => by
      show toM _ _ _ = toM _ _ _; rw [eR x hx]
    rw [e _ (by simp), e _ (by simp), e _ (by simp)]; exact r₅
  refine WP.mono (hadd s₆ S₆.unch S₆.scr S₆.mod lt₆ (hC.onCurve_mul hP _)
    (onCurve_winPt hC hP k (j - 1)) rep₆ E₆.rep) fun s₇ ⟨sc₇, k₇, U₇, l₇, r₇, _⟩ => ?_
  obtain S₇ := S₆.next hL sc₇ (k₇.mono clob_x30Comb) (U₇.mono addW_loopW)
  obtain hadd' := win_add hC hP (k := k) (J := K.J) (j := j - 1) hk8 (by omega_using [hjn, hJ])
  rw [Nat.sub_add_cancel hj] at hadd'
  rw [hadd'] at r₇
  obtain hx₇ : s₇.gpr .x19 = BitVec.ofNat 64 (j - 1) := by rw [k₇.gpr _ x19_not_x30Clob, E₆.x19, hx₅]
  obtain l₇' : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s₇.mem base x K.M.n < C.p := fun x hx =>
    l₇ x (List.mem_append_left [K.D.x, K.D.y, K.D.z] hx)
  exact ⟨⟨S₇, hx₇, l₇', r₇⟩, hx₇⟩

/-- `[k - 8 Σ_{i<J} 16^i]P` into `R`, for `8 Σ_{i<J} 16^i ≤ k < 16^J` whose bits
are the table at `K.bits`; only `x30`, `combClob` and `winW` change. -/
theorem windowC_ok {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    (hA : WinA K) (hC : Law C) {P : Point C}
    (hP : onCurve C P = true) (hpn : C.p < 2 ^ (64 * K.M.n)) (hone_lt : K.one < C.p)
    (hone : toM C.p (2 ^ (64 * K.M.n)) K.one = 1) {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base) (hF : WinFixed K C base s P k) (hk : k < 16 ^ K.J)
    (hk8 : 8 * geom K.J ≤ k) {ad : Prog isa} (hsel : SelOkP K size (WinCfg.selV K))
    (hadd : ∀ t, Unch base (winW K) s.mem t.mem → WAddAt K C base size ad t) :
    WP isa (WinCfg.windowC K ad) s fun s' => KeepRegs (.x30 :: combClob K.M.n) s s' ∧
      Unch base (winW K) s.mem s'.mem ∧ ModOkA K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.R.x) (tmv C K.M.n base s' K.R.y) (tmv C K.M.n base s' K.R.z)
        (mul (k - 8 * geom K.J) P) := by
  have hn := hs.nowrap
  have hJ := hL.J
  rw [WinCfg.windowC]
  refine WP.seq (WP.mono (buildC_ok hL hA hC hP hs hM hF hadd) fun s₁ B => ?_)
  obtain S₁ : WinStC K C base size P s s₁ :=
    ⟨B.scr, B.keep.mono fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hr with rfl | hr
        · simp [combClob]
        · exact List.mem_cons_of_mem _ (clob_combClob r hr), B.unch, B.mod, B.tbl⟩
  obtain ⟨rxy, rxz, ryz, -⟩ := hL.other_ne
  obtain wR : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x ∈ winOther K := rO_C
  obtain le : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x + 8 * K.M.n ≤ size := fun x hx =>
    hL.lay.le x (winOther_mem (wR x hx))
  obtain al : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x % 8 = 0 := fun x hx => hA.sl x (winOther_mem (wR x hx))
  obtain ap := fun {x y} (hx : x ∈ [K.R.x, K.R.y, K.R.z]) (hy : y ∈ [K.R.x, K.R.y, K.R.z]) (h : x ≠ y) =>
    hL.apart₂ (winOther_ws K x (wR x hx)) (winOther_ws K y (wR y hy)) h
  obtain axy := ap (x := K.R.x) (y := K.R.y) (by simp) (by simp) rxy
  obtain axz := ap (x := K.R.x) (y := K.R.z) (by simp) (by simp) rxz
  obtain ayz := ap (x := K.R.y) (y := K.R.z) (by simp) (by simp) ryz
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hone_lt
  refine WP.seq ?_
  rw [WinCfg.init, List.append_assoc, List.append_assoc, WP.block_append_iff]
  obtain W1 := setConst_ok S₁.scr (n := K.M.n) (o := K.R.x) (x := 0) (le _ (by simp)) (al _ (by simp))
    (Nat.two_pow_pos _)
  refine WP.mono W1 fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  obtain hs₂ := S₁.scr.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  obtain W2 := setConst_ok hs₂ (n := K.M.n) (o := K.R.y) (x := K.one) (le _ (by simp)) (al _ (by simp))
    (Nat.lt_trans hone_lt hpn)
  refine WP.mono W2 fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  rw [WP.block_append_iff]
  obtain W3 := setConst_ok hs₃ (n := K.M.n) (o := K.R.z) (x := 0) (le _ (by simp)) (al _ (by simp))
    (Nat.two_pow_pos _)
  refine WP.mono W3 fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  refine WP.mono (setCounter_ok s₄ (j := K.J) (by omega_using [hJ])) fun s₅ ⟨b₅, k₅⟩ => ?_
  obtain hU : Unch base (loopW K) s₁.mem s₅.mem := by
    rw [k₅.mem]
    refine (O₂.unch.trans (O₃.unch.trans O₄.unch)).mono fun w hw => ?_
    simp only [List.mem_append, List.mem_singleton] at hw
    simp only [loopW, List.mem_append, List.mem_map, List.mem_singleton]
    refine Or.inl ⟨w.1, ?_, ?_⟩
    · rcases hw with rfl | rfl | rfl
      · exact wR _ (by simp)
      · exact wR _ (by simp)
      · exact wR _ (by simp)
    · rcases hw with rfl | rfl | rfl <;> rfl
  obtain c1 : ∀ r ∈ [Reg.x1], r ∈ Reg.x30 :: combClob K.M.n := fun r hr =>
    List.mem_cons_of_mem _ (combClob_mem (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hr))))
  obtain S₅ : WinStC K C base size P s s₅ := S₁.next hL (hs₄.of_keeps k₅ (by decide))
    ((((k₂.mono c1).trans (k₃.mono c1)).trans (k₄.mono c1)).trans
      ((Keeps.regs k₅).mono (by intro r hr; simp only [List.mem_singleton] at hr; subst hr
                                simp [combClob]))) hU
  obtain b64 : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := le x hx; omega_using [hn, this]
  obtain vx : wordsVal s₅.mem base K.R.x K.M.n = 0 := by
    rw [k₅.mem, O₄.wordsVal axz (b64 _ (by simp)), O₃.wordsVal axy (b64 _ (by simp)), e₂]
  obtain vy : wordsVal s₅.mem base K.R.y K.M.n = K.one := by
    rw [k₅.mem, O₄.wordsVal ayz (b64 _ (by simp)), e₃]
  obtain vz : wordsVal s₅.mem base K.R.z K.M.n = 0 := by rw [k₅.mem, e₄]
  obtain I₅ : WinInvC K C base size k P s s₅ K.J := by
    refine ⟨S₅, b₅, fun x hx => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [vx]; exact hp0
      · rw [vy]; exact hone_lt
      · rw [vz]; exact hp0
    · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
      rw [vx, vy, vz, toM_zero, hone, winE_top hk, mul_zero_pt']
      exact rep_infinity' hC
  exact countLoop_ok (Inv := fun j s' => WinInvC K C base size k P s s' j) (n := K.J) (by omega_using [hJ])
    (fun j s' h1 h2 hi => stepC_ok hL hA hC hP hpn hone_lt hone hF hk8 h1 h2 hi hsel hadd)
    (fun s' hi => ⟨hi.st.keep, hi.st.unch, hi.st.mod, hi.lt, by rw [← winE_zero]; exact hi.rep⟩)
    hJ.1 I₅


end VG.Proof.Weierstrass.AArch64
