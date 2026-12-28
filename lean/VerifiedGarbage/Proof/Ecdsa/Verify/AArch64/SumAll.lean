module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum
import VerifiedGarbage.Proof.Framework.AArch64.Call
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Fixed
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowBase
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Points
import VerifiedGarbage.Proof.Weierstrass.Rcb0
import VerifiedGarbage.Proof.Ecdh.AArch64.Peer
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
import VerifiedGarbage.Proof.Ecdsa.AArch64.SlotOps
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Weierstrass.AArch64.Unch
import Batteries.Logic

/-!
# General complete addition for ECDSA verification on AArch64: for every configuration

`sum c` is `Impl.Ecdsa.Verify.AArch64.<Curve>.sum c`, which each curve's module
states, the same, for every configuration: the complete addition of `R` and
`T` with `a` and `3 b` (at `EXPP`), into `R`. `sum_full_ok` is its contract,
which `<Curve>/Sum.lean` restates for its own `sum`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.AArch64.JointKit

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.AArch64

variable {c : VG.Impl.Ecdsa.AArch64.Cfg}

abbrev slots := GeneralSum.slots
abbrev inlineSum := GeneralSum.inlineSum
abbrev sum := GeneralSum.sum

abbrev sumR : List Nat := [AP, EXPP, RX, RY, RZ, TX, TY, TZ]
abbrev sumSl : List Nat := sumR ++ [T0, T1, T2, T3, T4, T5, DX, DY, DZ]

/-- The slots `sum` writes: not `EM` or `T`, which the shared `sumW` (of the
addition by a call of `padd`) includes. -/
abbrev sumW : List Nat := [T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, RX, RY, RZ]

/-- Algorithm 1 is symmetric in the points it adds. -/
theorem rcbAdd_swap {F : Type} [Lean.Grind.CommRing F] (a b X1 Y1 Z1 X2 Y2 Z2 : F) :
    rcbAdd a b X1 Y1 Z1 X2 Y2 Z2 = rcbAdd a b X2 Y2 Z2 X1 Y1 Z1 := by
  have m : ∀ x y : F, x * y = y * x := Lean.Grind.CommRing.mul_comm
  simp only [rcbAdd]
  rw [m X1 X2, m Y1 Y2, m Z1 Z2, m (X1 + Y1), m (X1 + Z1), m (Y1 + Z1)]

/-- The addition's formula on numbered slots is Algorithm 1. -/
theorem formula_eq (c : VG.Impl.Ecdsa.AArch64.Cfg) : ∃ N, NumOk N ∧
    GeneralSum.formula c = ofN N (slots c) (c.pt RX RY RZ) (c.pt TX TY TZ) (c.pt DX DY DZ) ∧
    ∀ e : Nat → Fe c.C, (c.C.a = 0 → e 9 = 0) → (runOps N e 6, runOps N e 7, runOps N e 8) =
      rcbAdd (e 9) (e 10) (e 11) (e 12) (e 13) (e 14) (e 15) (e 16) := by
  unfold GeneralSum.formula
  split
  · next h => exact ⟨rcb0N, rcb0N_ok, rcb0_eq .., fun e h0 => by rw [rcb0N_run, rcbAdd0_eq, h0 h]⟩
  · exact ⟨rcbN, rcbN_ok, rcb_eq_rename .., fun e _ => rcbN_run e⟩

/-- `inlineSum_full_ok`, and `D`, through which it adds, holds the sum too. -/
theorem inlineSum_fullD_ok (hc : BaseCfgOk c) {s : State} {base : Addr} (hs : Scr s base (size c))
    (ha0 : c.C.a = 0 → tmv c.C c.n base s (c.sl AP) = 0)
    (hM : ModOkA c.MP' (size c) c.C.p s.mem base) (hlt : ∀ i ∈ sumR, sv c base s i < c.C.p) :
    WP isa (inlineSum c) s fun s' =>
      (KeepRegs (clob c.n) s s' ∧
      Scr s' base (size c) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ Unch base (slW c sumW) s.mem s'.mem ∧
      ModOkA c.MP' (size c) c.C.p s'.mem base ∧ (sv c base s' RZ < c.C.p ∧ sv c base s' RX < c.C.p ∧ sv c base s' RY < c.C.p) ∧
      (tmv c.C c.n base s' (c.sl RX), tmv c.C c.n base s' (c.sl RY), tmv c.C c.n base s' (c.sl RZ)) =
        rcbAdd (tmv c.C c.n base s (c.sl AP)) (tmv c.C c.n base s (c.sl EXPP))
          (tmv c.C c.n base s (c.sl TX)) (tmv c.C c.n base s (c.sl TY)) (tmv c.C c.n base s (c.sl TZ))
          (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY)) (tmv c.C c.n base s (c.sl RZ))) ∧
      (sv c base s' DX = sv c base s' RX ∧ sv c base s' DY = sv c base s' RY ∧
        sv c base s' DZ = sv c base s' RZ) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  have hL : Lay c.MP' (size c) (· ∈ sumSl.map c.sl) := lay_map hc rfl rfl rfl (by decide)
  have hA : RcbApart (slots c) (c.pt RX RY RZ) (c.pt TX TY TZ) (c.pt DX DY DZ) :=
    rcbApart_of h0 (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (lr := sumR) rfl rfl (by decide)
      (by decide)
  have hI : Inv c.MP' base (size c) c.C.p (· ∈ sumSl.map c.sl) (sumR.map c.sl)
      (fun x => toM c.C.p (2 ^ (64 * c.n)) (wordsVal s.mem base x c.n)) s := by
    refine ⟨hs, hM, fun x hx => ?_, fun x hx => ?_, fun _ _ => rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have sub : ∀ i ∈ sumR, i ∈ sumSl := by decide
      exact List.mem_map_of_mem (sub i hi)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact hlt i hi
  unfold inlineSum GeneralSum.inlineSum
  have hAl : Aligned c.MP' (· ∈ sumSl.map c.sl) := ⟨fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact sl_mod8 c i, MP'_A c,
    fun f m' h => (hc.call_p f m' h).2⟩
  have hLow : Low c.MP' (rcbW (slots c) (c.pt DX DY DZ) ++ rcbR (slots c) (c.pt RX RY RZ) (c.pt TX TY TZ)) :=
    Low.of_call fun _ _ _ x hx => by
      rw [show rcbW (slots c) (c.pt DX DY DZ) ++ rcbR (slots c) (c.pt RX RY RZ) (c.pt TX TY TZ) =
        ([T0, T1, T2, T3, T4, T5, DX, DY, DZ] ++ sumR).map c.sl from rfl] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have key : ∀ i ∈ [T0, T1, T2, T3, T4, T5, DX, DY, DZ] ++ sumR, i < 45 ∧ i ≠ TMP := by decide
      exact sl_own c hc.n10 (key i hi).1 (key i hi).2
  obtain ⟨N, hN, eN, runN⟩ := formula_eq c
  rw [eN]
  refine WP.seq (WP.mono (ofN_progs_ok (code := fun ops => match Mont.regsName c.n c.C.p with
      | some f => fprogL (some f) c.MP' ops .v31 1
      | none => fprogB c.MP' ops true)
    (fun ops {_ _ _} hI hS hLo hR => by
      split
      · exact fprogL_ok (by decide) hL hAl hpR ops hI hS hLo hR
      · exact fprogB_ok hL hAl hpR ops hI hS hLo hR)
    hN hA (fun x hx => ?_) hLow hI (fun x hx => hx)) fun s₁ ⟨k₁, I₁, t₁⟩ => ?_)
  · rw [show rcbW (slots c) (c.pt DX DY DZ) ++ rcbR (slots c) (c.pt RX RY RZ) (c.pt TX TY TZ) =
      ([T0, T1, T2, T3, T4, T5, DX, DY, DZ] ++ sumR).map c.sl from rfl] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have sub : ∀ i ∈ [T0, T1, T2, T3, T4, T5, DX, DY, DZ] ++ sumR, i ∈ sumSl := by decide
    exact List.mem_map_of_mem (sub i hi)
  have hs₁ := k₁.scr hs
  have hD : ∀ i ∈ [DX, DY, DZ], c.sl i ∈ [(c.pt DX DY DZ).x, (c.pt DX DY DZ).y, (c.pt DX DY DZ).z] ++
      sumR.map c.sl := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp [Cfg.pt]
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs₁ (o := RX) (a := DX) (by decide) (by decide) (by decide))
    fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs₂ (o := RY) (a := DY) (by decide) (by decide) (by decide))
    fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  have hs₃ := hs₂.of_keepRegs k₃ (by decide)
  refine WP.mono (copySl_ok hc hs₃ (o := RZ) (a := DZ) (by decide) (by decide) (by decide))
    fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  have o : ∀ {s s' : State} {j i : Nat}, Outside base (c.sl j) (8 * c.n) s.mem s'.mem → i < 45 → i ≠ j →
      j ≠ 54 ∧ j ≠ 61 ∧ j ≠ 82 → sv c base s' i = sv c base s i := fun O hi hij hj => VG.Proof.Ecdh.AArch64.sv_out O h7 hn hi hij hj
  have x₄ : sv c base s₄ RX = sv c base s₁ DX := by
    rw [o O₄ (by decide) (by decide) (by decide), o O₃ (by decide) (by decide) (by decide), e₂]
  have y₄ : sv c base s₄ RY = sv c base s₁ DY := by
    rw [o O₄ (by decide) (by decide) (by decide), e₃, o O₂ (by decide) (by decide) (by decide)]
  have z₄ : sv c base s₄ RZ = sv c base s₁ DZ := by
    rw [e₄, o O₃ (by decide) (by decide) (by decide), o O₂ (by decide) (by decide) (by decide)]
  have U₄ : Unch base (slW c sumW) s.mem s₄.mem := by
    have := (k₁.unch.trans (O₂.unch.trans (O₃.unch.trans O₄.unch)))
    refine this.mono fun w hw => ?_
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases hw with (⟨y, hy, rfl⟩ | hw) | hw | hw | hw
    · simp only [rcbW, slots, GeneralSum.slots, Cfg.rcbSlots, Cfg.pt, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [MP'_n]
    all_goals (subst hw; simp [MP'_n, MP'_tmp])
  have d₄ : ∀ {i}, i ∈ [DX, DY, DZ] → sv c base s₄ i = sv c base s₁ i := fun hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      rw [o O₄ (by decide) (by decide) (by decide), o O₃ (by decide) (by decide) (by decide),
        o O₂ (by decide) (by decide) (by decide)]
  refine ⟨⟨?_, hs₃.of_keepRegs k₄ (by decide), by rw [k₄.rd, k₃.rd, k₂.rd, k₁.rd],
    by rw [k₄.wr, k₃.wr, k₂.wr, k₁.wr], U₄, ?_, ?_, ?_⟩,
    by rw [d₄ (by simp), x₄], by rw [d₄ (by simp), y₄], by rw [d₄ (by simp), z₄]⟩
  · have c1 : ∀ r ∈ [Reg.x1], r ∈ clob c.n := by intro r hr; simp at hr; subst hr; simp [clob]
    exact (⟨k₁.gpr, k₁.rd, k₁.wr, k₁.sp⟩ : KeepRegs (clob c.n) s s₁).trans
      ((k₂.mono c1).trans ((k₃.mono c1).trans (k₄.mono c1)))
  · have hM₁ := I₁.mod
    refine ⟨hM₁.n0, hM₁.n10, hM₁.mo, hM₁.tmp, hM₁.sep, ?_, hM₁.inv, hM₁.red, hM₁.call⟩
    rw [U₄.wordsVal (fun w hw => ?_) (by have := hM₁.mo; omega_using [hn, this])]
    · exact hM.val
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      have ne : ∀ i ∈ sumW, MP ≠ i := by decide
      exact sl_apart c (ne i hi)
  · constructor
    · rw [z₄]; exact I₁.lt _ (hD DZ (by simp))
    · constructor
      · rw [x₄]; exact I₁.lt _ (hD DX (by simp))
      · rw [y₄]; exact I₁.lt _ (hD DY (by simp))
  · have vx := I₁.val _ (hD DX (by simp))
    have vy := I₁.val _ (hD DY (by simp))
    have vz := I₁.val _ (hD DZ (by simp))
    show (toM _ _ (sv c base s₄ RX), toM _ _ (sv c base s₄ RY), toM _ _ (sv c base s₄ RZ)) = _
    rw [x₄, y₄, z₄]
    exact (congr (congrArg Prod.mk vx) (congr (congrArg Prod.mk vy) vz)).trans ((t₁.trans (runN _ ha0)).trans (rcbAdd_swap ..))

theorem inlineSum_full_ok (hc : BaseCfgOk c) {s : State} {base : Addr} (hs : Scr s base (size c))
    (ha0 : c.C.a = 0 → tmv c.C c.n base s (c.sl AP) = 0)
    (hM : ModOkA c.MP' (size c) c.C.p s.mem base) (hlt : ∀ i ∈ sumR, sv c base s i < c.C.p) :
    WP isa (inlineSum c) s fun s' =>
      KeepRegs (clob c.n) s s' ∧
      Scr s' base (size c) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ Unch base (slW c sumW) s.mem s'.mem ∧
      ModOkA c.MP' (size c) c.C.p s'.mem base ∧ (sv c base s' RZ < c.C.p ∧ sv c base s' RX < c.C.p ∧ sv c base s' RY < c.C.p) ∧
      (tmv c.C c.n base s' (c.sl RX), tmv c.C c.n base s' (c.sl RY), tmv c.C c.n base s' (c.sl RZ)) =
        rcbAdd (tmv c.C c.n base s (c.sl AP)) (tmv c.C c.n base s (c.sl EXPP))
          (tmv c.C c.n base s (c.sl TX)) (tmv c.C c.n base s (c.sl TY)) (tmv c.C c.n base s (c.sl TZ))
          (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY)) (tmv c.C c.n base s (c.sl RZ)) :=
  WP.mono (inlineSum_fullD_ok hc hs ha0 hM hlt) fun _ h => h.1

/-- `sum_keep_ok`, and `D`, through which it adds, holds the sum too. -/
theorem sum_keepD_ok (hc : BaseCfgOk c) {s : State} {base : Addr} (hs : Scr s base (size c))
    (ha0 : c.C.a = 0 → tmv c.C c.n base s (c.sl AP) = 0)
    (hM : ModOkA c.MP' (size c) c.C.p s.mem base) (hlt : ∀ i ∈ sumR, sv c base s i < c.C.p) :
    WP isa (sum c) s fun s' =>
      (KeepRegs (.x30 :: clob c.n) s s' ∧ Scr s' base (size c) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ Unch base (slW c sumW) s.mem s'.mem ∧
      ModOkA c.MP' (size c) c.C.p s'.mem base ∧ (sv c base s' RZ < c.C.p ∧ sv c base s' RX < c.C.p ∧ sv c base s' RY < c.C.p) ∧
      (tmv c.C c.n base s' (c.sl RX), tmv c.C c.n base s' (c.sl RY), tmv c.C c.n base s' (c.sl RZ)) =
        rcbAdd (tmv c.C c.n base s (c.sl AP)) (tmv c.C c.n base s (c.sl EXPP))
          (tmv c.C c.n base s (c.sl TX)) (tmv c.C c.n base s (c.sl TY)) (tmv c.C c.n base s (c.sl TZ))
          (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY)) (tmv c.C c.n base s (c.sl RZ))) ∧
      (sv c base s' DX = sv c base s' RX ∧ sv c base s' DY = sv c base s' RY ∧
        sv c base s' DZ = sv c base s' RZ) := by
  rw [sum, GeneralSum.sum]
  split
  · have he : Scr s.callEntry base (size c) :=
      ⟨(State.callEntry_gpr s (by decide)).trans hs.x0, hs.wr, hs.nowrap, hs.enc⟩
    obtain ⟨tr, t, exec, ⟨link, post⟩, hD⟩ := inlineSum_fullD_ok hc he ha0 hM hlt
    have h30 : t.gpr .x30 = s.callEntry.gpr .x30 := link.gpr _ fun h => absurd (mem_clobAll h) (by decide)
    refine ⟨_, t, Exec.call (call_callEntry s) exec (by simp only [isa, ret, h30, ite_true]),
      ⟨⟨fun r hr => ?_, link.rd, link.wr, link.sp⟩, post⟩, hD⟩
    rw [link.gpr r fun h => hr (List.mem_cons_of_mem _ h), State.callEntry_gpr s (fun hl => hr ?_)]
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp [clob]
  · exact WP.mono (inlineSum_fullD_ok hc hs ha0 hM hlt) fun _ h =>
      ⟨⟨h.1.1.mono fun _ h => List.mem_cons_of_mem _ h, h.1.2⟩, h.2⟩

/-- `sum_full_ok`, with the registers `sum` keeps. -/
theorem sum_keep_ok (hc : BaseCfgOk c) {s : State} {base : Addr} (hs : Scr s base (size c))
    (ha0 : c.C.a = 0 → tmv c.C c.n base s (c.sl AP) = 0)
    (hM : ModOkA c.MP' (size c) c.C.p s.mem base) (hlt : ∀ i ∈ sumR, sv c base s i < c.C.p) :
    WP isa (sum c) s fun s' =>
      KeepRegs (.x30 :: clob c.n) s s' ∧ Scr s' base (size c) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ Unch base (slW c sumW) s.mem s'.mem ∧
      ModOkA c.MP' (size c) c.C.p s'.mem base ∧ (sv c base s' RZ < c.C.p ∧ sv c base s' RX < c.C.p ∧ sv c base s' RY < c.C.p) ∧
      (tmv c.C c.n base s' (c.sl RX), tmv c.C c.n base s' (c.sl RY), tmv c.C c.n base s' (c.sl RZ)) =
        rcbAdd (tmv c.C c.n base s (c.sl AP)) (tmv c.C c.n base s (c.sl EXPP))
          (tmv c.C c.n base s (c.sl TX)) (tmv c.C c.n base s (c.sl TY)) (tmv c.C c.n base s (c.sl TZ))
          (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY)) (tmv c.C c.n base s (c.sl RZ)) :=
  WP.mono (sum_keepD_ok hc hs ha0 hM hlt) fun _ h => h.1

theorem sum_full_ok (hc : BaseCfgOk c) {s : State} {base : Addr} (hs : Scr s base (size c))
    (ha0 : c.C.a = 0 → tmv c.C c.n base s (c.sl AP) = 0)
    (hM : ModOkA c.MP' (size c) c.C.p s.mem base) (hlt : ∀ i ∈ sumR, sv c base s i < c.C.p) :
    WP isa (sum c) s fun s' =>
      Scr s' base (size c) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ Unch base (slW c sumW) s.mem s'.mem ∧
      ModOkA c.MP' (size c) c.C.p s'.mem base ∧ (sv c base s' RZ < c.C.p ∧ sv c base s' RX < c.C.p ∧ sv c base s' RY < c.C.p) ∧
      (tmv c.C c.n base s' (c.sl RX), tmv c.C c.n base s' (c.sl RY), tmv c.C c.n base s' (c.sl RZ)) =
        rcbAdd (tmv c.C c.n base s (c.sl AP)) (tmv c.C c.n base s (c.sl EXPP))
          (tmv c.C c.n base s (c.sl TX)) (tmv c.C c.n base s (c.sl TY)) (tmv c.C c.n base s (c.sl TZ))
          (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY)) (tmv c.C c.n base s (c.sl RZ)) := by
  exact WP.mono (sum_keep_ok hc hs ha0 hM hlt) fun _ h => h.2

end VG.Proof.Ecdsa.Verify.AArch64.JointKit
