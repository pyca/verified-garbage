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

/-- The slots `0 … 8` that an in-place doubling of `p` writes; another is `a`'s. -/
def inσ (S : RcbSlots) (p : Pt) (i : Nat) : Nat := (rcbW S p).getD i S.a

/-- The doubling in place on the slots `0 … 8`, the coordinates `6, 7, 8`. -/
def inN : List FOp := flat (Impl.Weierstrass.AArch64.P521.doubleSteps ⟨9, 9, 0, 1, 2, 3, 4, 5⟩ ⟨6, 7, 8⟩ ⟨6, 7, 8⟩)

theorem inN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps inN e 6, runOps inN e 7, runOps inN e 8) = dblJF (e 6) (e 7) (e 8) := by
  simp only [inN, flat, Impl.Weierstrass.AArch64.P521.doubleSteps, List.flatMap_cons, List.flatMap_nil,
    Impl.Weierstrass.AArch64.P521.Step.ops, List.replicate, Nat.reduceSub,
    List.cons_append, List.nil_append, runOps_cons, runOps_nil, FOp.run, Fun.update_apply, dblJF, Prod.mk.injEq,
    Nat.reduceEqDiff, ite_true, ite_false]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem double_spec {K : WinCfg} {C : Curve} {base : Addr} {size : Nat}
    (hsp : Impl.Weierstrass.AArch64.P521.supported K.M = true) (hL : WinLay K size)
    (hA : WinA K) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) {V : List Nat} (hV : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x ∈ V) :
    DblSpec K C base size (Impl.Weierstrass.AArch64.P521.double K.M K.S K.R K.R) K.R K.R V := by
  intro E s hI
  obtain ⟨-, aDR, -⟩ := hL.rcbApart_winJ
  have hn : (rcbW K.S K.R).Nodup := aDR.nodup
  have ha : K.S.a ∉ rcbW K.S K.R := aDR.apart _ (List.mem_cons_self ..)
  have hinj : ∀ op ∈ inN, ∀ y, inσ K.S K.R y = inσ K.S K.R op.out → y = op.out := fun op hop y hy =>
    getD_append_inj (W := rcbW K.S K.R) (R := []) (d := K.S.a) hn (by simp) ha
      ((by decide : ∀ op ∈ inN, op.out < 9) op hop) y (by simpa [inσ] using hy)
  have he : flat (Impl.Weierstrass.AArch64.P521.doubleSteps K.S K.R K.R) = inN.map (FOp.rename (inσ K.S K.R)) := rfl
  have hmem : ∀ op ∈ inN, ∀ i ∈ op.out :: op.ins, i < 9 := by decide
  have hw : ∀ i, i < 9 → inσ K.S K.R i ∈ rcbW K.S K.R := fun i hi => by
    have h := getD_append_left (W := rcbW K.S K.R) (R := []) (d := K.S.a) (show i < (rcbW K.S K.R).length from hi)
    rw [List.append_nil] at h
    unfold inσ
    rw [h]
    exact List.getElem_mem _
  have hoth : ∀ x ∈ rcbW K.S K.R, x ∈ winOther K := (winJ_sl (o := K.R) (p := K.R) (q := K.R)
    (pt_other (K := K) (p := K.R) (.inl rfl)) (fun x h => List.mem_append_right _ (pt_other (K := K) (p := K.R) (.inl rfl) x h))
    (fun x h => List.mem_append_right _ (pt_other (K := K) (p := K.R) (.inl rfl) x h))).2.1
  have hops : ∀ op ∈ flat (Impl.Weierstrass.AArch64.P521.doubleSteps K.S K.R K.R), ∀ x ∈ op.out :: op.ins, x ∈ rcbW K.S K.R := fun op hop x hx => by
    rw [he] at hop
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hop
    have hx' : x ∈ (o.out :: o.ins).map (inσ K.S K.R) := by cases o <;> exact hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx'
    exact hw i (hmem o ho i hi)
  rw [Impl.Weierstrass.AArch64.P521.double]
  refine WP.mono (program_ok hsp hL.lay hA.al hp _ hI (doubleSteps_ok K.S K.R K.R)
    (fun op hop x hx => winOther_mem (hoth x (hops op hop x hx)))
    (readsOk_mono (show readsOk (flat (Impl.Weierstrass.AArch64.P521.doubleSteps K.S K.R K.R)) [K.R.x, K.R.y, K.R.z] = true by
      simp [flat, Impl.Weierstrass.AArch64.P521.doubleSteps, Impl.Weierstrass.AArch64.P521.Step.ops, readsOk, FOp.ins, FOp.out, List.replicate]) hV)) fun t ⟨k, I⟩ => ?_
  refine ⟨⟨fun r hr => k.gpr r fun h => hr (List.mem_append_left _ h), k.rd, k.wr, k.sp⟩,
    unch_of_keep (k.mono fun w hw' => ?_) hoth, _, I.sub fun x hx => ?_, ?_⟩
  · obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hw'
    exact hops op hop _ (List.mem_cons_self ..)
  · rw [mem_validAfter]
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (hV x hx)
    · exact Or.inl hx
  · rw [dblJChoiceN_run]
    have key := runOps_rename (inσ K.S K.R) inN E hinj
    rw [he]
    refine Eq.trans ?_ (inN_run fun y => E (inσ K.S K.R y))
    exact congr (congrArg Prod.mk (congrFun key 6)) (congr (congrArg Prod.mk (congrFun key 7)) (congrFun key 8))

/-- The doubling's field operations by `linProg`, the link in lane `l` of `v`, meet the doubling's specification. -/
theorem doubleLin_spec {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hA : WinA K) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) {V : List Nat} (hV : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x ∈ V)
    (F : Option WinCfg.LinFns) (v : VReg) (l : Nat) (hl : l < 2)
    (hf : ∀ G, F = some G → (progs ((Impl.Weierstrass.AArch64.P521.doubleOps K.S K.R K.R).map (WinCfg.opLin G K.M))).allInstrs
      (fun i => !vclobbers i v) = true) :
    DblSpec K C base size (WinCfg.linProg F K.M (Impl.Weierstrass.AArch64.P521.doubleOps K.S K.R K.R) v l) K.R K.R V := by
  intro E s hI
  obtain ⟨-, aDR, -⟩ := hL.rcbApart_winJ
  have hn : (rcbW K.S K.R).Nodup := aDR.nodup
  have ha : K.S.a ∉ rcbW K.S K.R := aDR.apart _ (List.mem_cons_self ..)
  have hinj : ∀ op ∈ inN, ∀ y, inσ K.S K.R y = inσ K.S K.R op.out → y = op.out := fun op hop y hy =>
    getD_append_inj (W := rcbW K.S K.R) (R := []) (d := K.S.a) hn (by simp) ha
      ((by decide : ∀ op ∈ inN, op.out < 9) op hop) y (by simpa [inσ] using hy)
  have he : Impl.Weierstrass.AArch64.P521.doubleOps K.S K.R K.R = inN.map (FOp.rename (inσ K.S K.R)) := rfl
  have hmem : ∀ op ∈ inN, ∀ i ∈ op.out :: op.ins, i < 9 := by decide
  have hw : ∀ i, i < 9 → inσ K.S K.R i ∈ rcbW K.S K.R := fun i hi => by
    have h := getD_append_left (W := rcbW K.S K.R) (R := []) (d := K.S.a) (show i < (rcbW K.S K.R).length from hi)
    rw [List.append_nil] at h
    unfold inσ
    rw [h]
    exact List.getElem_mem _
  have hoth : ∀ x ∈ rcbW K.S K.R, x ∈ winOther K := (winJ_sl (o := K.R) (p := K.R) (q := K.R)
    (pt_other (K := K) (p := K.R) (.inl rfl)) (fun x h => List.mem_append_right _ (pt_other (K := K) (p := K.R) (.inl rfl) x h))
    (fun x h => List.mem_append_right _ (pt_other (K := K) (p := K.R) (.inl rfl) x h))).2.1
  have hops : ∀ op ∈ Impl.Weierstrass.AArch64.P521.doubleOps K.S K.R K.R, ∀ x ∈ op.out :: op.ins, x ∈ rcbW K.S K.R :=
    fun op hop x hx => by
      rw [he] at hop
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hop
      have hx' : x ∈ (o.out :: o.ins).map (inσ K.S K.R) := by cases o <;> exact hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx'
      exact hw i (hmem o ho i hi)
  refine WP.mono (linProg_ok hL.lay hA.al hp _ hf hI
    (fun op hop x hx => winOther_mem (hoth x (hops op hop x hx)))
    (fun op hop => hA.low fun x hx => List.mem_append_right _ (hoth x (hops op hop x hx)))
    (readsOk_mono (show readsOk (Impl.Weierstrass.AArch64.P521.doubleOps K.S K.R K.R) [K.R.x, K.R.y, K.R.z] = true by
      simp [Impl.Weierstrass.AArch64.P521.doubleOps, Impl.Weierstrass.AArch64.P521.doubleSteps,
        Impl.Weierstrass.AArch64.P521.Step.ops, readsOk, FOp.ins, FOp.out, List.replicate]) hV) hl) fun t ⟨k, I⟩ => ?_
  refine ⟨⟨fun r hr => k.gpr r fun h => hr (List.mem_append_left _ h), k.rd, k.wr, k.sp⟩,
    unch_of_keep (k.mono fun w hw' => ?_) hoth, _, I.sub fun x hx => ?_, ?_⟩
  · obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hw'
    exact hops op hop _ (List.mem_cons_self ..)
  · rw [mem_validAfter]
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (hV x hx)
    · exact Or.inl hx
  · rw [dblJChoiceN_run]
    have key := runOps_rename (inσ K.S K.R) inN E hinj
    rw [he]
    refine Eq.trans ?_ (inN_run fun y => E (inσ K.S K.R y))
    exact congr (congrArg Prod.mk (congrFun key 6)) (congr (congrArg Prod.mk (congrFun key 7)) (congrFun key 8))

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
