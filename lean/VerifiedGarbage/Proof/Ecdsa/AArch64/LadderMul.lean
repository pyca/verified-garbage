module

public import VerifiedGarbage.Proof.Ecdsa.AArch64.GeneralMul
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Weierstrass.CombLay
import VerifiedGarbage.Proof.Framework.Apart

/-!
# `[k]G` by a call of the curve's ladder, on AArch64, for four words

A curve of four words whose `[k]G` and `[k]P` are calls of the general
complete ladder `vg_<curve>_mul` (`GeneralMul.mulAt`, `gMulAt_ok`; the Brainpool
curves of four words) states what that proof needs of its code once
(`LadderKit`: the ladder's layout and the function's registers and frames, by
`decide` and `lit_decide` on its own code), and these theorems follow for it:
`ladderG_ok`, the multiplication of the base point, and `ladderStage₂`, that
multiplication then `Z^(p-2)`, which signing and public-key derivation run.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass

/-- What `gMulAt_ok` needs of a curve of four words and its ladder's code,
besides `BaseCfgOk`. -/
structure LadderKit (c : Cfg) : Prop where
  n4 : c.n = 4
  a0 : c.C.a ≠ 0
  v : (GeneralMul.mulFn c).allInstrs (fun i => (!vclobbers i .v29) && keepsV i) = true
  nf : (GeneralMul.mulFn c).noFrames = true

variable {c : Cfg}

/-- What a multiplication of the base point by a call of the ladder writes. -/
abbrev ladderGW (c : Cfg) : List (Nat × Nat) := slW c [EXPP] ++ gMulW c

theorem ladderG_ok (hc : BaseCfgOk c) (hk : LadderKit c) (hC : Law c.C) (name : String)
    {base : Addr} {g : Reg → BitVec 64} {s : State} (hs : Scr s base (size c))
    (F : Fixed c base g s.mem) :
    WP isa (GeneralMul.mulAt c name GX GY) s fun s' => KeepRegs (powClob c.n) s s' ∧ Unch base (ladderGW c) s.mem s'.mem ∧
      Fixed c base g s'.mem ∧ ModOkA c.MP' (size c) c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      Rep c.C (tmv c.C c.n base s' (c.sl RX))
        (tmv c.C c.n base s' (c.sl RY))
        (tmv c.C c.n base s' (c.sl RZ)) (mul (sv c base s K) (G c.C)) := by
  have hp3 := hc.p_ge
  have hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_using [hp3])
  have eG : (Point.affine (tmv c.C c.n base s (c.sl GX)) (tmv c.C c.n base s (c.sl GY)) :
      Point c.C) = G c.C := by
    show Point.affine (toM _ _ (wordsVal s.mem base (c.sl GX) c.n))
      (toM _ _ (wordsVal s.mem base (c.sl GY) c.n)) = Point.affine _ _
    rw [F.gx, F.gy, toM_cmont hc, toM_cmont hc]
  have : Full c := ⟨size_of (by have := hk.n4; omega) (by have := hk.n4; omega)⟩
  have W := gMulAt_ok hc (.inl hk.n4) hk.a0 hC hk.v hk.nf
    (name := name) (px := GX) (py := GY) (by decide) (by decide)
    (by decide) (by decide) (by decide) hs F (lt_of_eq_of_lt F.gx (hmont _))
    (lt_of_eq_of_lt F.gy (hmont _)) (by rw [eG]; exact hc.onG)
  rw [eG] at W
  exact W

/-- `[k]G` by the ladder, then `Z^(p-2)`: from the first stage of signing or
of public-key derivation to the second (`St₁`, `St₂`). -/
theorem ladderStage₂ (hc : BaseCfgOk c) (hk : LadderKit c) (hC : Law c.C) (name : String)
    {s₀ : State} {base : Addr} {hs : Option Nat} {s : State} (hS : St₁ c hs s₀ base s)
    {rest : Prog isa} {Q : State → Prop} (h : ∀ s', St₂ c hs s₀ base s' → WP isa rest s' Q) :
    WP isa (.seq (GeneralMul.mulAt c name GX GY) (.seq c.pPow rest)) s Q := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hS.scr.nowrap
  have F := hS.fixed
  have W := ladderG_ok hc hk hC name hS.scr F
  refine WP.seq (WP.mono W fun s₅ h₅ => ?_)
  obtain ⟨K₅, U₅, F₅, M₅, L₅, R₅⟩ := h₅
  rw [hS.k] at R₅
  have hs₅ := hS.scr.of_keepRegs K₅ (x0_not_powClob h7)
  refine WP.seq (WP.mono (pPow_ok hc hs₅ M₅
    (L₅ (c.sl RZ) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))))
    fun s₆ ⟨K₆, U₆, lt₆, v₆⟩ => h s₆ ?_)
  have e₆ : ∀ {i}, i < 45 → i ∉ [ACC, TMP] →
      i ∉ [EXPP, RX, RY, RZ, ACC, PT, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] →
      sv c base s₆ i = sv c base s i := fun hi h₁ h₂ =>
    (sv_unch U₆ h7 hn hi (apart_chainWc hc hi h₁)).trans (sv_unch U₅ h7 hn hi
      (apart_append (apart_slW (fun h => h₂ (by simp_all))) (apart_gMulW hi (fun h => h₂ (by simp_all)) ⟨by omega_arith, by omega_arith⟩ h7 h0)))
  have r₆ : ∀ {i}, i < 45 → i ∉ [ACC, TMP] → sv c base s₆ i = sv c base s₅ i := fun hi h₁ =>
    sv_unch U₆ h7 hn hi (apart_chainWc hc hi h₁)
  refine ⟨⟨hs₅.of_keepRegs K₆ (x0_not_powClob h7), ?_, by rw [K₆.wr, K₅.wr, hS.wr],
    F₅.unch h7 hn (fixedOk_chainWc hc) U₆⟩,
    by rw [e₆ (by decide) (by decide) (by decide), hS.k],
    by rw [e₆ (by decide) (by decide) (by decide), hS.d],
    by rw [e₆ (by decide) (by decide) (by decide), hS.e],
    by rw [flag_unch_chain hc U₆ h7 h0 hn, flag_unch_gMulW U₅ h7 h0 hn (by decide), hS.flag], ?_, lt₆, ?_,
    ?_⟩
  · rw [K₆.gpr _ (x20_not_powClob h7), K₅.gpr _ (x20_not_powClob h7), hS.x20]
  · show _ → _ → Rep c.C (toM _ _ (sv c base s₆ RX)) (toM _ _ (sv c base s₆ RY)) (toM _ _ (sv c base s₆ RZ)) _
    rw [r₆ (i := RX) (by decide) (by decide), r₆ (i := RY) (by decide) (by decide),
      r₆ (i := RZ) (by decide) (by decide)]
    exact fun _ _ => R₅
  · show _ = toM _ _ (sv c base s₆ RZ) ^ _
    rw [r₆ (i := RZ) (by decide) (by decide)]
    exact v₆
  · rw [r₆ (i := RZ) (by decide) (by decide)]
    exact L₅ (c.sl RZ) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))

end VG.Proof.Ecdsa.AArch64
