module

import VerifiedGarbage.Proof.Framework.AArch64.LaneSave
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Weierstrass.AArch64.AddCall
public import VerifiedGarbage.Proof.Weierstrass.AArch64.P521Point
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WinJStep
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowQuad

/-! # P-521's doubling in a window's loop -/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64.P521

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont
open VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Spec.Weierstrass

/-- The window's memory, as a program on its slots changes it. -/
theorem unch_of_keep {K : WinCfg} {base : Addr} {W : List Nat} {s t : State} (h : ProgKeep K.M base W s t)
    (hW : ∀ x ∈ W, x ∈ winOther K) : Unch base (loopW K) s.mem t.mem :=
  h.unch.mono fun w hw => by
    simp only [loopW, List.mem_append, List.mem_map, List.mem_singleton] at hw ⊢
    rcases hw with ⟨y, hy, rfl⟩ | rfl
    · exact Or.inl ⟨y, hW y hy, rfl⟩
    · exact Or.inr rfl

theorem double_spec {K : WinCfg} {C : Curve} {base : Addr} {size : Nat}
    (hsp : Impl.Weierstrass.AArch64.P521.supported K.M = true) (hL : WinLay K size)
    (hA : WinA K) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) {p o : Pt} (hAp : RcbApart K.S p p o)
    (hw : (∀ x ∈ rcbW K.S o ++ rcbR K.S p p, x ∈ winSlots K) ∧
      (∀ x ∈ rcbW K.S o, x ∈ winOther K) ∧
      ∀ x ∈ rcbW K.S o ++ rcbR K.S p p, x ∈ winRo K ++ winOther K) {V : List Nat}
    (hV : ∀ x ∈ rcbR K.S p p, x ∈ V) :
    DblSpec K C base size (Impl.Weierstrass.AArch64.P521.double K.M K.S p o) p o V := by
  intro E s hI
  have hN := doubleN_ok
  rw [Impl.Weierstrass.AArch64.P521.double]
  refine WP.mono (program_ok hsp hL.lay hA.al hp _ hI (doubleSteps_ok K.S p o)
    (by rw [double_eq]; exact fun op hop x hx => hw.1 x (ofN_slots op hop x hx))
    (by rw [double_eq]; exact readsOk_mono (ofN_readsOk hN K.S p p o) hV)) fun t ⟨k, I⟩ => ?_
  rw [double_eq] at k I
  refine ⟨⟨fun r hr => k.gpr r fun h => hr (List.mem_append_left _ h), k.rd, k.wr, k.sp⟩,
    unch_of_keep (k.mono fun w hw' => ?_) hw.2.1, _, I.sub fun x hx => ?_, ?_⟩
  · obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hw'
    exact ofN_out hN op hop
  · rw [mem_validAfter]
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inr (ofN_out_mem hN hx)
    · exact Or.inl hx
  · rw [dblJChoiceN_run]
    refine Eq.trans ?_ (doubleN_run fun y => E (rcbσ K.S p p o y))
    exact congr (congrArg Prod.mk (ofN_run hN hAp E 6))
      (congr (congrArg Prod.mk (ofN_run hN hAp E 7)) (ofN_run hN hAp E 8))

theorem doubles_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat}
    (hsp : Impl.Weierstrass.AArch64.P521.supported K.M = true)
    (hL : WinLay K size) (hA : WinA K) (hp : UnitMod C.p (2^(64*K.M.n))) :
    DblsOk K C base size (some (Impl.Weierstrass.AArch64.P521.double K.M K.S K.R K.D,
      Impl.Weierstrass.AArch64.P521.double K.M K.S K.D K.R)) := by
  intro d hd
  cases Option.some.inj hd
  obtain ⟨hRD,hDR,_⟩ := hL.rcbApart_winJ
  have hRo := pt_other (K := K) (p := K.R) (.inl rfl)
  have hDo := pt_other (K := K) (p := K.D) (.inr (.inr rfl))
  have hR : ∀ x ∈ [K.R.x,K.R.y,K.R.z], x ∈ winRo K ++ winOther K :=
    fun _ h => List.mem_append_right _ (hRo _ h)
  have hD : ∀ x ∈ [K.D.x,K.D.y,K.D.z], x ∈ winRo K ++ winOther K :=
    fun _ h => List.mem_append_right _ (hDo _ h)
  refine ⟨double_spec hsp hL hA hp hRD (winJ_sl hDo hR hR) ?_,
    double_spec hsp hL hA hp hDR (winJ_sl hRo hD hD) ?_⟩
  all_goals
    intro x hx
    simp only [rcbR,dblVR,List.mem_cons,List.not_mem_nil,or_false,List.mem_append] at hx ⊢
    rcases hx with h | h | h | h | h | h | h | h <;> simp only [h,true_or,or_true]

/-- A doubling called with its link saved meets the doubling's specification. -/
theorem callDouble_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat}
    {body : Prog isa} {p o : Pt} {V : List Nat} (name : String) (hn : K.M.n = 9)
    (hb : DblSpec K C base size body p o V)
    (hv : ∀ i ∈ instrs body, vclobbers i .v31 = false) :
    DblSpec K C base size (VG.Impl.Weierstrass.AArch64.P521.callDouble name body) p o V := by
  intro E s hi
  have h0 : Reg.x0 ∉ clob K.M.n ++ winSaved K.M.n := by rw [hn]; decide
  have h30 : Reg.x30 ∉ clob K.M.n ++ winSaved K.M.n := by rw [hn]; decide
  have links : ∀ r, r ≠ .x30 → r ∉ clob K.M.n ++ winSaved K.M.n → r ∉ linkRegs := by
    intro r hr hcl
    have : r ≠ .x16 ∧ r ≠ .x17 := by
      rw [hn] at hcl
      revert hcl; cases r <;> decide
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨this.1, this.2, hr⟩
  unfold VG.Impl.Weierstrass.AArch64.P521.callDouble
  refine WP.seq (WP.mono (insOf_ok [(.x30, .v31, 1)] s (by simp) (by decide)) fun a ⟨ag, am, ard, awr, asp, alane, _⟩ => ?_)
  have kas : KeepRegs [] s a := ⟨fun r _ => congrFun ag r, ard, awr, asp⟩
  have ia := hi.of_mem (hi.scr.of_keepRegs kas (by decide)) am
  have kc : KeepRegs linkRegs a a.callEntry := ⟨fun r hr => State.callEntry_gpr a hr, rfl, rfl, rfl⟩
  have ic := ia.of_mem (ia.scr.of_keepRegs kc (by decide)) rfl
  obtain ⟨tr, t, et, kt, ut, E', it, out⟩ := hb E a.callEntry ic
  have keep31 := Exec.vec hv et
  have ret : isa.ret a.callEntry t = some t := by
    simp only [isa, VG.AArch64.ret, kt.gpr _ h30, ite_true]
  refine WP.seq (show WP isa (.call name body) a _ from ⟨_, t, Exec.call (call_callEntry a) et ret, ?_⟩)
  refine WP.mono (umovOf_ok [(.x30, .v31, 1)] t (by simp) (by decide)) fun z ⟨zm, zrd, zwr, zsp, zl, zg⟩ => ?_
  have kz : KeepRegs (clob K.M.n ++ winSaved K.M.n) s z := by
    refine ⟨fun r hr => ?_, zrd.trans (kt.rd.trans ard), zwr.trans (kt.wr.trans awr), zsp.trans (kt.sp.trans asp)⟩
    by_cases heq : r = .x30
    · subst r
      rw [zl (.x30, .v31, 1) (by simp)]
      change laneOf t .v31 1 = _
      rw [laneOf, keep31]
      exact alane (.x30, .v31, 1) (by simp)
    · rw [zg r (by simpa using heq), kt.gpr r hr, State.callEntry_gpr a (links r heq hr), ag]
  refine ⟨kz, ?_, E', it.of_mem ?_ zm, out⟩
  · rw [zm]
    simpa only [State.callEntry_mem, am] using ut
  · exact it.scr.of_keepRegs (rs := [.x30]) ⟨fun r hr => zg r (by simpa using hr), zrd, zwr, zsp⟩ (by decide)

end VG.Proof.Weierstrass.AArch64.P521
