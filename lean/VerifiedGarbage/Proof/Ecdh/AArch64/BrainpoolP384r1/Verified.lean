module

public import VerifiedGarbage.Impl.Ecdh.BrainpoolP384r1.AArch64
public import VerifiedGarbage.Proof.EcKey.AArch64.Scrub
public import VerifiedGarbage.Proof.Ecdh.AArch64.Main
public import VerifiedGarbage.Proof.Ecdsa.AArch64.BrainpoolP384r1.GMul
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Spec.EcKey.BrainpoolP384r1
public import VerifiedGarbage.Spec.Ecdh.BrainpoolP384r1
public import VerifiedGarbage.Spec.Ecdh.Generic
public import VerifiedGarbage.TCB.AArch64.Target
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.EcKey.Local
import VerifiedGarbage.Proof.Ecdh.AArch64.BrainpoolP384r1.Lit
import VerifiedGarbage.Proof.Ecdh.AArch64.Peer
import VerifiedGarbage.Proof.Ecdh.Exchange
import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
import VerifiedGarbage.Proof.Ecdsa.AArch64.BrainpoolP384r1.Config
import VerifiedGarbage.Proof.Ecdsa.AArch64.Finish
import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.AArch64.SetConst
import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb
meta import VerifiedGarbage.Impl.Ecdh.BrainpoolP384r1.AArch64
meta import VerifiedGarbage.Proof.Ecdh.AArch64.BrainpoolP384r1.Lit
meta import VerifiedGarbage.Proof.Ecdh.AArch64.Main
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.BrainpoolP384r1.Config
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.GetElem
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb
meta import VerifiedGarbage.Spec.EcKey.BrainpoolP384r1
meta import VerifiedGarbage.Spec.Ecdh.Generic
meta import VerifiedGarbage.TCB.AArch64.Target

/-! ### `Ecdh.AArch64.BrainpoolP384r1.Mul`, which only this module used -/

section

/-! # brainpoolP384r1 multiplication of a point, by a call of `vg_brainpoolp384r1_mul` -/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.BrainpoolP384r1

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.AArch64.BrainpoolP384r1
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass

open VG.Impl.Ecdh.AArch64 (PX PY)
open VG.Impl.Ecdh.AArch64.BrainpoolP384r1
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdsa.AArch64.BrainpoolP384r1

/-- A point that coordinates with `Z = 1` stand for is the affine point of
their `X` and `Y`. -/
theorem affine_of_rep_one {C : Curve} (hC : Law C) {X Y : Fe C} {P : Point C} (h : Rep C X Y 1 P) :
    P = .affine X Y := by
  cases P with
  | infinity => exact absurd h.2.2 hC.one_ne_zero
  | affine x y =>
    obtain ⟨-, hx, hy⟩ := h
    rw [Lean.Grind.Semiring.mul_one] at hx hy
    rw [hx, hy]

/-- What it writes: the call's. -/
abbrev qW : List (Nat × Nat) := gW

theorem qMul_ok (hc : BaseCfgOk brainpoolp384r1) (hC : Law brainpoolp384r1.C)
    {P : Point brainpoolp384r1.C} (hP : onCurve brainpoolp384r1.C P = true)
    {base : Addr} {g : Reg → BitVec 64} {s : State} (hs : Scr s base (size brainpoolp384r1))
    (F : Fixed brainpoolp384r1 base g s.mem)
    (hpx : sv brainpoolp384r1 base s PX < brainpoolp384r1.C.p) (hpy : sv brainpoolp384r1 base s PY < brainpoolp384r1.C.p)
    (hG : Rep brainpoolp384r1.C (tmv brainpoolp384r1.C brainpoolp384r1.n base s (brainpoolp384r1.sl PX))
      (tmv brainpoolp384r1.C brainpoolp384r1.n base s (brainpoolp384r1.sl PY)) (tmv brainpoolp384r1.C brainpoolp384r1.n base s (brainpoolp384r1.sl ONEP)) P) :
    WP isa qMul s fun s' => KeepRegs (powClob 6) s s' ∧
      Unch base qW s.mem s'.mem ∧ Fixed brainpoolp384r1 base g s'.mem ∧
      ModOkA brainpoolp384r1.MP' (size brainpoolp384r1) brainpoolp384r1.C.p s'.mem base ∧
      (∀ x ∈ [brainpoolp384r1.sl RX, brainpoolp384r1.sl RY, brainpoolp384r1.sl RZ], wordsVal s'.mem base x brainpoolp384r1.n < brainpoolp384r1.C.p) ∧
      Rep brainpoolp384r1.C (tmv brainpoolp384r1.C brainpoolp384r1.n base s' (brainpoolp384r1.sl RX))
        (tmv brainpoolp384r1.C brainpoolp384r1.n base s' (brainpoolp384r1.sl RY))
        (tmv brainpoolp384r1.C brainpoolp384r1.n base s' (brainpoolp384r1.sl RZ)) (mul (sv brainpoolp384r1 base s K) P) := by
  have hpR := unitMod_pow_two hc.p_odd (64 * brainpoolp384r1.n)
  have hone : tmv brainpoolp384r1.C brainpoolp384r1.n base s (brainpoolp384r1.sl ONEP) = 1 := by
    show toM _ _ (wordsVal s.mem base (brainpoolp384r1.sl ONEP) brainpoolp384r1.n) = 1
    rw [F.onep]; exact toM_one (m := brainpoolp384r1.C.p) (R := 2 ^ (64 * brainpoolp384r1.n)) hpR
  rw [hone] at hG
  have hPe := affine_of_rep_one hC hG
  have : Full brainpoolp384r1 := ⟨rfl⟩
  refine WP.mono (gMulAt_ok hc (.inr (.inr (.inl rfl))) (by decide) hC mulFn_v mulFn_nf
    (name := "vg_brainpoolp384r1_mul") (px := PX) (py := PY) (by decide) (by decide)
    (by decide) (by decide) (by decide) hs F hpx
    hpy (by rw [← hPe]; exact hP))
    fun s' ⟨K, U, F', M, L, R⟩ => ⟨K, U, F', M, L, by rw [← hPe] at R; exact R⟩

end VG.Proof.Ecdh.AArch64.BrainpoolP384r1

end

end

/-! # Peer multiplication followed by inversion -/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.BrainpoolP384r1

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdh.AArch64 VG.Impl.Ecdh.AArch64.BrainpoolP384r1
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdsa.AArch64.BrainpoolP384r1
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open Spec.Weierstrass

structure LadPost (base : Addr) (g : Reg → BitVec 64) (P : Point brainpoolp384r1.C) (k : Nat) (s s' : State) : Prop where
  scr : Scr s' base (size brainpoolp384r1)
  gpr : ∀ r, r ∉ powClob brainpoolp384r1.n → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  unch : Unch base (qW ++ chainWc brainpoolp384r1) s.mem s'.mem
  fixed : Fixed brainpoolp384r1 base g s'.mem
  q : Rep brainpoolp384r1.C (tmv brainpoolp384r1.C brainpoolp384r1.n base s' (brainpoolp384r1.sl RX)) (tmv brainpoolp384r1.C brainpoolp384r1.n base s' (brainpoolp384r1.sl RY))
    (tmv brainpoolp384r1.C brainpoolp384r1.n base s' (brainpoolp384r1.sl RZ)) (mul k P)
  acc_lt : sv brainpoolp384r1 base s' ACC < brainpoolp384r1.C.p
  acc : toM brainpoolp384r1.C.p (2 ^ (64 * brainpoolp384r1.n)) (sv brainpoolp384r1 base s' ACC) = tmv brainpoolp384r1.C brainpoolp384r1.n base s' (brainpoolp384r1.sl RZ) ^ (brainpoolp384r1.C.p - 2)
  rz_lt : sv brainpoolp384r1 base s' RZ < brainpoolp384r1.C.p

/-- `[d]P` by windows, then `Z^(p-2)`. -/
theorem ladPow_ok (hc : BaseCfgOk brainpoolp384r1) (hC : Law brainpoolp384r1.C) {base : Addr} {s : State} (hs : Scr s base (size brainpoolp384r1))
    {g : Reg → BitVec 64} (F : Fixed brainpoolp384r1 base g s.mem) {P : Point brainpoolp384r1.C} (hP : onCurve brainpoolp384r1.C P = true)
    (hpx : sv brainpoolp384r1 base s PX < brainpoolp384r1.C.p) (hpy : sv brainpoolp384r1 base s PY < brainpoolp384r1.C.p)
    (hrep : Rep brainpoolp384r1.C (tmv brainpoolp384r1.C brainpoolp384r1.n base s (brainpoolp384r1.sl PX)) (tmv brainpoolp384r1.C brainpoolp384r1.n base s (brainpoolp384r1.sl PY))
      (tmv brainpoolp384r1.C brainpoolp384r1.n base s (brainpoolp384r1.sl ONEP)) P)
    {rest : Prog isa} {R : State → Prop}
    (h : ∀ s', LadPost base g P (sv brainpoolp384r1 base s K) s s' → WP isa rest s' R) :
    WP isa (.seq qMul (.seq brainpoolp384r1.pPow rest)) s R := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have hpR := unitMod_pow_two hc.p_odd (64 * brainpoolp384r1.n)
  refine WP.seq (WP.mono (qMul_ok hc hC hP hs F hpx hpy hrep)
    fun s₃ ⟨K₃, U₃, F₃, M₃, L₃, R₃⟩ => ?_)
  have hs₃ := hs.of_keepRegs K₃ (x0_not_powClob h7)
  have rz₃ : wordsVal s₃.mem base (brainpoolp384r1.sl RZ) brainpoolp384r1.n < brainpoolp384r1.C.p := L₃ _ (by simp)
  refine WP.seq (WP.mono (pPow_ok hc hs₃ M₃ rz₃)
    fun s₄ ⟨K₄, U₄, lt₄, v₄⟩ => h s₄ ?_)
  have r₄ : ∀ {i}, i < 45 → i ∉ [ACC, TMP] → sv brainpoolp384r1 base s₄ i = sv brainpoolp384r1 base s₃ i := fun hi h₁ =>
    sv_unch U₄ h7 hn hi (apart_chainWc hc hi h₁)
  refine ⟨hs₃.of_keepRegs K₄ (x0_not_powClob h7), fun r hr => ?_, by rw [K₄.rd, K₃.rd],
    by rw [K₄.wr, K₃.wr], U₃.trans U₄, F₃.unch h7 hn (fixedOk_chainWc hc) U₄, ?_, lt₄, ?_, ?_⟩
  · rw [K₄.gpr r hr, K₃.gpr r hr]
  · show Rep _ (toM _ _ (sv brainpoolp384r1 base s₄ RX)) (toM _ _ (sv brainpoolp384r1 base s₄ RY)) (toM _ _ (sv brainpoolp384r1 base s₄ RZ)) _
    rw [r₄ (i := RX) (by decide) (by decide), r₄ (i := RY) (by decide) (by decide),
      r₄ (i := RZ) (by decide) (by decide)]
    exact R₃
  · show _ = toM _ _ (sv brainpoolp384r1 base s₄ RZ) ^ _
    rw [r₄ (i := RZ) (by decide) (by decide)]
    exact v₄
  · rw [r₄ (i := RZ) (by decide) (by decide)]; exact rz₃

end VG.Proof.Ecdh.AArch64.BrainpoolP384r1

end

/-! # brainpoolP384r1 ECDH with the general ladder -/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.BrainpoolP384r1

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdh.AArch64 VG.Impl.Ecdh.AArch64.BrainpoolP384r1
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdsa.AArch64.BrainpoolP384r1
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open Spec.Weierstrass

theorem exchange_ok (hc : BaseCfgOk brainpoolp384r1) (hC : Law brainpoolp384r1.C) {s₀ : State} (hp : EPre brainpoolp384r1 s₀) :
    WP isa Impl.Ecdh.AArch64.BrainpoolP384r1.exchange s₀ fun s' =>
      (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s₀.gpr r) ∧ EPost brainpoolp384r1 s₀ s' := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hsz := size_cases brainpoolp384r1
  obtain hpR := unitMod_pow_two hc.p_odd (64 * brainpoolp384r1.n)
  have hp3 := hc.p_ge
  unfold Impl.Ecdh.AArch64.BrainpoolP384r1.exchange
  refine WP.seq (WP.mono (args_ok s₀) fun s₁ ⟨x4₁, x6₁, x3₁, x2₁, k₁⟩ => ?_)
  obtain x1₁ : s₁.gpr .x1 = s₀.gpr .x1 := k₁.gpr _ (by decide)
  obtain x0₁ : s₁.gpr .x0 = s₀.gpr .x0 := k₁.gpr _ (by decide)
  obtain hrd₁ : s₁.rd ++ s₁.wr = s₀.rd ++ s₀.wr := by rw [k₁.rd, k₁.wr]
  have hl8 := hc.len8
  have hhi := hc.len_hi
  obtain hsp : SetupPre brainpoolp384r1 s₁ := by
    refine ⟨by rw [k₁.wr, hp.wr, x4₁]; simp, fun e he => ?_, fun e he => ?_, fun e he => ?_, ?_, ?_, ?_,
      by rw [x4₁]; exact hp.sc_fit⟩
    · rw [x3₁, hrd₁, hp.rd]
      exact ⟨_, by simp, Offset.contains_base _ he (by omega_arith)⟩
    · rw [x1₁, hrd₁, hp.rd]
      exact ⟨_, by simp, Offset.contains_base _ he (by omega_arith)⟩
    · rw [x2₁, hrd₁, hp.rd, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact ⟨⟨s₀.gpr .x2, 1 + 2 * brainpoolp384r1.C.len⟩, by simp, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
    · rw [x1₁, x4₁]; exact hp.d_sc
    · rw [x2₁, x4₁]; exact hp.peer_sc.sub_left (Offset.sub_base _ (by omega_arith))
    · rw [x3₁, x4₁]; exact hp.d_sc
  refine WP.seq (WP.mono (stage₁ hc (.inl rfl) hsp (rest := .block []) (Q := St₁ brainpoolp384r1 none s₁ (s₁.gpr .x4))
    fun _ S => WP.block_nil S) fun s₂ S₂ => ?_)
  rw [x4₁] at S₂
  have hn := S₂.scr.nowrap
  obtain hq₂ : s₂.gpr .x6 = s₀.gpr .x2 := by rw [S₂.gpr _ (by decide), x6₁]
  obtain hrw₂ : s₂.rd ++ s₂.wr = s₀.rd ++ s₀.wr := by rw [S₂.rd, S₂.wr, hrd₁]
  -- The peer's key.
  refine WP.seq (WP.mono (peer_ok hc S₂.scr hq₂ (by rw [hrw₂, hp.rd]; simp) hp.peer_sc)
    fun s₃ ⟨hs₃, k₃, U₃, r2₃, bp₃, y₃, f₃⟩ => ?_)
  obtain F₃ := S₂.fixed.unch h7 hn ((fixedOk_slW (l := [R2P, BP, QY]) (by decide)).append fixedOk_flag) U₃
  obtain e₃ : ∀ {i}, i < 45 → i ∉ [R2P, BP, QY] → i ≠ FLAG →
      sv brainpoolp384r1 (s₀.gpr .x3) s₃ i = sv brainpoolp384r1 (s₀.gpr .x3) s₂ i := fun hi hl hf =>
    sv_unch U₃ h7 hn hi (apart_append (apart_slW hl) (apart_flag h0 hf))
  obtain x₃ : sv brainpoolp384r1 (s₀.gpr .x3) s₃ E = sv brainpoolp384r1 (s₀.gpr .x3) s₂ E := e₃ (by decide) (by decide) (by decide)
  -- The peer's key has not changed.
  obtain W₂ : Outside (s₀.gpr .x3) 0 (size brainpoolp384r1) s₀.mem s₂.mem := fun x hx =>
    (S₂.unch x fun w hw => by rw [List.mem_singleton.mp hw]; exact hx).trans (congrFun k₁.mem x)
  obtain hq0 : s₂.mem (s₀.gpr .x2) = s₀.mem (s₀.gpr .x2) := by
    have := keep_of_disjoint' W₂ hp.peer_sc (by omega_arith) (i := 0) (by omega_arith) (by omega_arith)
    rwa [BitVec.add_zero] at this
  -- What the code checks of the peer's key so far.
  obtain hf₃ : word s₃.mem (s₀.gpr .x3) (brainpoolp384r1.sl FLAG) = mask (s₀.mem (s₀.gpr .x2) = 4) := by
    rw [f₃, S₂.flag, BitVec.allOnes_and, hq0]
  refine WP.seq (WP.mono (validate_ok hc hs₃ F₃ r2₃ bp₃ hf₃)
    fun s₄ ⟨hs₄, g₄, rd₄, wr₄, U₄, f₄, px_lt, py_lt, px, py⟩ => ?_)
  obtain F₄ := F₃.unch h7 hn ((fixedOk_slW (l := [QXM, QYM, TMP, W0, W1, W2, W3, PY]) (by decide)).append
    fixedOk_flag) U₄
  obtain e₄ : ∀ {i}, i < 45 → i ∉ [QXM, QYM, TMP, W0, W1, W2, W3, PY] → i ≠ FLAG →
      sv brainpoolp384r1 (s₀.gpr .x3) s₄ i = sv brainpoolp384r1 (s₀.gpr .x3) s₃ i := fun hi hl hf =>
    sv_unch U₄ h7 hn hi (apart_append (apart_slW hl) (apart_flag h0 hf))
  -- `[d]P`, then `Z^(p-2)`.
  obtain hk₄ : sv brainpoolp384r1 (s₀.gpr .x3) s₄ K = dk brainpoolp384r1 s₀ := by
    rw [e₄ (by decide) (by decide) (by decide), e₃ (by decide) (by decide) (by decide), S₂.k]
    simp only [kv, dk, k₁.mem, x3₁]
  refine ladPow_ok hc hC hs₄ F₄ (peerPt_onCurve hc _ _ _) px_lt py_lt
    (peerPt_rep hC _ _ _ px py |> fun h => by
      show Rep brainpoolp384r1.C (toM brainpoolp384r1.C.p (2 ^ (64 * brainpoolp384r1.n)) (sv brainpoolp384r1 (s₀.gpr .x3) s₄ PX))
        (toM brainpoolp384r1.C.p (2 ^ (64 * brainpoolp384r1.n)) (sv brainpoolp384r1 (s₀.gpr .x3) s₄ PY))
        (toM brainpoolp384r1.C.p (2 ^ (64 * brainpoolp384r1.n)) (wordsVal s₄.mem (s₀.gpr .x3) (brainpoolp384r1.sl ONEP) brainpoolp384r1.n)) _
      rw [F₄.onep, toM_one hpR]; exact h) fun s₅ L => ?_
  have hs₅ := L.scr
  have F₅ := L.fixed
  obtain aq : ∀ {i}, i < 45 → i ∉ [EXPP, BM, RX, RY, RZ, ACC, PT, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ,
      TMP] → i ≠ 54 ∧ i ≠ 61 ∧ i ≠ 82 → ∀ w ∈ qW, brainpoolp384r1.sl i + 8 * brainpoolp384r1.n ≤ w.1 ∨ w.1 + w.2 ≤ brainpoolp384r1.sl i :=
    fun hi hl ha => by
      obtain s₁ : ∀ x ∈ [EXPP], x ∈ [EXPP, BM, RX, RY, RZ, ACC, PT, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY,
        DZ, TMP] := by decide
      obtain s₃ : ∀ x ∈ [RX, RY, RZ, ACC, PT, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP],
        x ∈ [EXPP, BM, RX, RY, RZ, ACC, PT, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] := by decide
      exact apart_append (apart_slW (fun h => hl (s₁ _ h)) ha) (apart_gMulW hi (fun h => hl (s₃ _ h)) ha h7 h0)
  obtain e₅ : ∀ {i}, i < 45 → i ∉ [EXPP, BM, RX, RY, RZ, ACC, PT, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY,
      DZ, TMP] → i ∉ [ACC, TMP] →
      sv brainpoolp384r1 (s₀.gpr .x3) s₅ i = sv brainpoolp384r1 (s₀.gpr .x3) s₄ i :=
    fun hi h₁ h₂ => sv_unch L.unch h7 hn hi
      (apart_append (aq hi h₁ (by constructor <;> omega_arith)) (apart_chainWc hc hi h₂))
  have hflag₅ := f₄
  obtain hf₅ : word s₅.mem (s₀.gpr .x3) (brainpoolp384r1.sl FLAG) = word s₄.mem (s₀.gpr .x3) (brainpoolp384r1.sl FLAG) := by
    obtain hF := sl_le brainpoolp384r1 h7 (i := FLAG) (by decide)
    refine L.unch.word (fun w hw => ?_) (by omega_arith)
    obtain ha := apart_append (aq (i := FLAG) (by decide) (by decide) (by decide))
      (apart_chainWc hc (i := FLAG) (by decide) (by decide)) w hw
    rcases ha with ha | ha
    · exact .inl (by omega_arith)
    · exact .inr ha
  rw [← hf₅] at hflag₅
  obtain hx20₅ : s₅.gpr .x20 = s₀.gpr .x0 := by
    rw [L.gpr _ (x20_not_powClob h7), g₄ _ (x20_not_clob h7), k₃.gpr _ (by decide),
      S₂.x20, x0₁]
  obtain hw₅ : (⟨s₀.gpr .x0, brainpoolp384r1.C.len⟩ : Region) ∈ s₅.wr := by
    rw [L.wr, wr₄, k₃.wr, S₂.wr, k₁.wr, hp.wr]; simp
  refine WP.mono (middle_ok hc hs₅ F₅ L.acc_lt hflag₅ hx20₅ hp.out_fit hw₅ hp.out_sc)
    fun s' ⟨xv, hxl, hxv, bytes, ret, saved⟩ => ⟨fun r hr => ?_, ?_⟩
  · have hsv : ∀ r ∈ Cfg.saved.map Prod.fst, r ∉ [Reg.x2, .x3, .x4, .x6] := by decide
    rw [saved r hr, k₁.gpr r (hsv r hr)]
  -- The specification.
  obtain hlen : (Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x2) (1 + 2 * brainpoolp384r1.C.len)).length = 2 * brainpoolp384r1.C.len + 1 := by
    rw [length_bytesAt]; omega_arith
  obtain hb0 : (Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x2) (1 + 2 * brainpoolp384r1.C.len)).head? = some (s₀.mem (s₀.gpr .x2)) := by
    rw [peer_bytes]; rfl
  obtain hxs : ofBytes (((Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x2) (1 + 2 * brainpoolp384r1.C.len)).drop 1).take brainpoolp384r1.C.len) =
      sv brainpoolp384r1 (s₀.gpr .x3) s₃ E := by
    rw [peer_bytes, List.drop_one, List.tail_cons, List.take_left' (length_bytesAt _ _ _), x₃, S₂.e,
      shAt_none, Nat.shiftRight_zero]
    simp only [ev, k₁.mem, x2₁]
  obtain hys : ofBytes ((Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .x2) (1 + 2 * brainpoolp384r1.C.len)).drop (brainpoolp384r1.C.len + 1)) =
      sv brainpoolp384r1 (s₀.gpr .x3) s₃ QY := by
    rw [peer_bytes, List.drop_succ_cons, List.drop_left' (length_bytesAt _ _ _), y₃,
      bytesAt_keep W₂ (hp.peer_sc.sub_left (Offset.sub_base _ (by omega_arith))) (by omega_arith) (by omega_arith)]
  obtain hP' : ∀ h : Ecdh.Valid brainpoolp384r1.C (s₀.mem (s₀.gpr .x2)) (sv brainpoolp384r1 (s₀.gpr .x3) s₃ E) (sv brainpoolp384r1 (s₀.gpr .x3) s₃ QY),
      peerPt brainpoolp384r1 (s₀.mem (s₀.gpr .x2) = 4) (sv brainpoolp384r1 (s₀.gpr .x3) s₃ E) (sv brainpoolp384r1 (s₀.gpr .x3) s₃ QY) =
        .affine ⟨_, h.2.1⟩ ⟨_, h.2.2.1⟩ := fun h => by
    unfold peerPt; rw [dite_eq_left ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩]
  have hR := L.q
  rw [hk₄] at hR
  obtain hxoX : Fin.ofNat brainpoolp384r1.C.p xv = tmv brainpoolp384r1.C brainpoolp384r1.n (s₀.gpr .x3) s₅ (brainpoolp384r1.sl RX) *
      tmv brainpoolp384r1.C brainpoolp384r1.n (s₀.gpr .x3) s₅ (brainpoolp384r1.sl RZ) ^ (brainpoolp384r1.C.p - 2) := by rw [hxv, L.acc]
  obtain hspec := exchange_eq hC hlen hb0 hxs hys hP' hR hxl hxoX
  obtain hD₅ : sv brainpoolp384r1 (s₀.gpr .x3) s₅ D = dk brainpoolp384r1 s₀ := by
    rw [e₅ (by decide) (by decide) (by decide), e₄ (by decide) (by decide) (by decide),
      e₃ (by decide) (by decide) (by decide), S₂.d, shAt_none, Nat.shiftRight_zero]
    simp only [dv, dk, k₁.mem, x1₁]
  obtain hz : tmv brainpoolp384r1.C brainpoolp384r1.n (s₀.gpr .x3) s₅ (brainpoolp384r1.sl RZ) ≠ 0 ↔ sv brainpoolp384r1 (s₀.gpr .x3) s₅ RZ ≠ 0 :=
    not_congr (toM_eq_zero_iff hpR L.rz_lt)
  unfold EPost
  rw [hspec]
  by_cases hcond : (1 ≤ dk brainpoolp384r1 s₀ ∧ dk brainpoolp384r1 s₀ < brainpoolp384r1.C.n) ∧
      Ecdh.Valid brainpoolp384r1.C (s₀.mem (s₀.gpr .x2)) (sv brainpoolp384r1 (s₀.gpr .x3) s₃ E) (sv brainpoolp384r1 (s₀.gpr .x3) s₃ QY) ∧
      tmv brainpoolp384r1.C brainpoolp384r1.n (s₀.gpr .x3) s₅ (brainpoolp384r1.sl RZ) ≠ 0
  · have hok : ok brainpoolp384r1 (s₀.gpr .x3) s₅ (PeerOk brainpoolp384r1 (s₀.gpr .x3) s₃ ((s₀.mem (s₀.gpr .x2) = 4 ∧
        sv brainpoolp384r1 (s₀.gpr .x3) s₃ E < brainpoolp384r1.C.p) ∧ sv brainpoolp384r1 (s₀.gpr .x3) s₃ QY < brainpoolp384r1.C.p)) = true := by
      refine decide_eq_true ⟨⟨⟨⟨⟨hcond.2.1.1, hcond.2.1.2.1⟩, hcond.2.1.2.2.1⟩, hcond.2.1.2.2.2⟩, ?_, ?_⟩,
        hz.mp hcond.2.2⟩
      · rw [hD₅]; exact hcond.1.1
      · rw [hD₅]; exact hcond.1.2
    rw [ite_eq_left hcond]
    exact ⟨by rw [ret, hok]; rfl, by rw [bytes, hok]; rfl⟩
  · have hok : ok brainpoolp384r1 (s₀.gpr .x3) s₅ (PeerOk brainpoolp384r1 (s₀.gpr .x3) s₃ ((s₀.mem (s₀.gpr .x2) = 4 ∧
        sv brainpoolp384r1 (s₀.gpr .x3) s₃ E < brainpoolp384r1.C.p) ∧ sv brainpoolp384r1 (s₀.gpr .x3) s₃ QY < brainpoolp384r1.C.p)) = false := by
      refine decide_eq_false fun h => hcond ⟨⟨?_, ?_⟩, ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩,
        hz.mpr h.2⟩
      · rw [← hD₅]; exact h.1.2.1
      · rw [← hD₅]; exact h.1.2.2
    rw [ite_eq_right hcond]
    exact ⟨by rw [ret, hok]; rfl, by rw [bytes, hok]; rfl⟩

end VG.Proof.Ecdh.AArch64.BrainpoolP384r1

end

/-! ### `Ecdh.AArch64.BrainpoolP384r1.Contract`, which only this module used -/

section

/-!
# ECDH over brainpoolP384r1 on AArch64: the contract the proof is written against

The facts of `Spec.Ecdh.BrainpoolP384r1.exchangeApi`'s contract for AArch64, by name:
`vg_ecdh_brainpoolp384r1(out = x0, d = x1, peer = x2, scratch = x3)`, the result in
`w0`.
-/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.BrainpoolP384r1

open VG VG.AArch64 Spec.Weierstrass Spec.EcKey

/-- The shared secret of the private key at `d` and the public key at
`peer`, as the specification computes it. -/
abbrev ex (m : Mem) (d peer : Addr) : Option (List Byte) :=
  Spec.Ecdh.exchange Spec.BrainpoolP384r1.curve (ofBytes (bytesAt m d 48)) (bytesAt m peer 97)

def ecdhAArch64 : Contract AArch64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .x0, 48⟩
    let d : Region := ⟨s.gpr .x1, 48⟩
    let peer : Region := ⟨s.gpr .x2, 97⟩
    let scratch : Region := ⟨s.gpr .x3, 8192⟩
    s.rd = [d, peer] ∧ s.wr = [out, scratch] ∧ out.Disjoint scratch ∧ out.Disjoint d ∧
      out.Disjoint peer ∧ d.Disjoint scratch ∧ peer.Disjoint scratch ∧
      (s.gpr .x0).toNat + 48 ≤ 2 ^ 64 ∧ (s.gpr .x3).toNat + 8192 ≤ 2 ^ 64
  post s s' :=
    match ex s.mem (s.gpr .x1) (s.gpr .x2) with
    | some z => (s'.gpr .x0).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .x0) 48 = z
    | none => (s'.gpr .x0).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .x0) 48 = List.replicate 48 0
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧
    s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.sp = s₂.sp

/-- A state satisfying the precondition. -/
def satState : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 0x3000 | .x3 => 0x8000 | _ => 0
  sp := 0x20000
  mem _ := 0
  rd := [⟨0x2000, 48⟩, ⟨0x3000, 97⟩]
  wr := [⟨0x1000, 48⟩, ⟨0x8000, 8192⟩]

theorem implies :
    ecdhAArch64.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP384r1.inst AArch64.abi) := by
  exact
    { pre := by
        sig_implies_pre [Spec.EcKey.BrainpoolP384r1.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.BrainpoolP384r1.curve, Spec.EcKey.scratchWords, AArch64.abi,
          AArch64.argRegs, ecdhAArch64, ex]
      post := by
        intro s s' _ h
        sig_post [Spec.EcKey.BrainpoolP384r1.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.BrainpoolP384r1.curve, Spec.EcKey.scratchWords, AArch64.abi,
          AArch64.argRegs, ecdhAArch64, ex]
        simp only [ecdhAArch64, ex, Spec.BrainpoolP384r1.curve] at h
        revert h
        generalize Spec.Ecdh.exchange _ _ _ = q
        rcases q with _ | z <;> exact id
      pub := by
        sig_implies_pub [Spec.EcKey.BrainpoolP384r1.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.BrainpoolP384r1.curve, Spec.EcKey.scratchWords, AArch64.abi,
          AArch64.argRegs, ecdhAArch64, ex]
      sat := by
        sig_implies_sat [Spec.EcKey.BrainpoolP384r1.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.BrainpoolP384r1.curve, Spec.EcKey.scratchWords, AArch64.abi,
          AArch64.argRegs, satState] [satState] using satState }

end VG.Proof.Ecdh.AArch64.BrainpoolP384r1

end

end

/-!
# ECDH over brainpoolP384r1 on AArch64: `Verified`

brainpoolp384r1 is a curve the proof supports (`brainpoolp384r1_ok`, and `Law` for its group law,
which the registration file supplies: `Proof.BrainpoolP384r1.law`), so `exchange_ok`
gives the contract's postcondition; `x19` and `x20` are restored, and no
instruction writes the other callee-saved registers, `sp` or a SIMD register
(`abiPreserved_of`). Constant time by taint tracking: the only branches are on
loop counters, and every address is an argument plus a constant or a counter,
so not even the peer's key (which the contract would let leak) affects timing.
-/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.BrainpoolP384r1

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdh.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdsa.AArch64.BrainpoolP384r1

theorem pre_of {s : State} (h : ecdhAArch64.pre s) : EPre brainpoolp384r1 s := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h6, h7, h8, h9⟩

theorem post_of {s s' : State} (h : EPost brainpoolp384r1 s s') : ecdhAArch64.post s s' := by
  unfold EPost at h
  dsimp only [ecdhAArch64]
  revert h
  generalize hq : ex s.mem (s.gpr .x1) (s.gpr .x2) = q
  rw [show Spec.Ecdh.exchange brainpoolp384r1.C (dk brainpoolp384r1 s)
      (Spec.Ecdsa.bytesAt s.mem (s.gpr .x2) (1 + 2 * brainpoolp384r1.C.len)) = ex s.mem (s.gpr .x1) (s.gpr .x2) from rfl, hq]
  rcases q with _ | z <;> exact id

theorem ecdh_a64 (hL : Weierstrass.Law Spec.BrainpoolP384r1.curve) (hI : Weierstrass.AArch64.InvSounds) (s : State) (hs : ecdhAArch64.pre s) :
    ∃ t s', Exec isa VG.Impl.Ecdh.AArch64.BrainpoolP384r1.exchange s t s' ∧ abiPreserved s s' ∧ ecdhAArch64.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := exchange_ok (brainpoolp384r1_ok hI) hL (pre_of hs)
  exact ⟨t, s', he, abiPreserved_ofK he (by lit_decide) hsv, post_of hpost⟩

theorem ecdh_ct : ConstantTime isa ecdhAArch64.pre ecdhAArch64.pub VG.Impl.Ecdh.AArch64.BrainpoolP384r1.exchange :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0, .x1, .x2, .x3])
    (fun _ _ _ _ ⟨h0, h1, h2, h3, hsp⟩ => ⟨hsp, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3⟩) (by taint_decide)

theorem ecdh_verified (hL : Weierstrass.Law Spec.BrainpoolP384r1.curve) (hI : Weierstrass.AArch64.InvSounds) :
    Verified AArch64.target VG.Impl.Ecdh.AArch64.BrainpoolP384r1.exchange
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP384r1.inst AArch64.abi) :=
  Verified.of_correct (ecdh_a64 hL hI) ecdh_ct implies

/-- `exchange_scrubbed`, before the function is put in its frame. -/
theorem exchange_scrubbed.body (hL : Weierstrass.Law Spec.BrainpoolP384r1.curve) (hI : Weierstrass.AArch64.InvSounds) :
    VerifiedScrubbed AArch64.target VG.Impl.Ecdh.AArch64.Fn.exchangeBrainpoolP384r1.body
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP384r1.inst AArch64.abi) 32 :=
  VG.AArch64.Scrub.verifiedScrubbedAllC (api := Spec.Ecdh.BrainpoolP384r1.exchangeApi)
    { code := VG.Impl.Ecdh.AArch64.BrainpoolP384r1.exchange, verified := ecdh_verified hL hI } _
    (VG.Proof.EcKey.AArch64.Scrub.exchangeOk _) (by dsimp only; lit_decide)

/-- ECDH over brainpoolP384r1 as it is emitted, its cleanup included
(`Impl.Ecdh.AArch64.Fn.exchangeBrainpoolP384r1`), meets its contract in constant time and
returns without secret residue. -/
theorem exchange_scrubbed (hL : Weierstrass.Law Spec.BrainpoolP384r1.curve) (hI : Weierstrass.AArch64.InvSounds) :
    VerifiedScrubbed AArch64.target VG.Impl.Ecdh.AArch64.Fn.exchangeBrainpoolP384r1
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP384r1.inst AArch64.abi (16 * 2 + 16)) 32 :=
  AArch64.framed_recorded (d := 2) (K := fun n => Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP384r1.inst AArch64.abi n)
    .abi .abi (Proof.EcKey.exchange_local Spec.EcKey.BrainpoolP384r1.inst _ AArch64.abi)
    (exchange_scrubbed.body hL hI) (by lit_decide) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

end VG.Proof.Ecdh.AArch64.BrainpoolP384r1
