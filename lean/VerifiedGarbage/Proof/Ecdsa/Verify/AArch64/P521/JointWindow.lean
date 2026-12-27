module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.P521Joint
public import VerifiedGarbage.Impl.Weierstrass.AArch64.P521Point
public import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.JointFinish
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WinJStep
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowQuad
public import VerifiedGarbage.Proof.Weierstrass.Joint
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.Checks
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.LaneSave
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Weierstrass.AArch64.AddCall
import VerifiedGarbage.Proof.Weierstrass.AArch64.Loop
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.CacheBuild
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.Digit
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.DigitCall
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.Table
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.TableCoZ
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.Window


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
def inN : List FOp := Impl.Weierstrass.AArch64.P521.doubleOps ⟨9, 9, 0, 1, 2, 3, 4, 5⟩ ⟨6, 7, 8⟩ ⟨6, 7, 8⟩

theorem inN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps inN e 6, runOps inN e 7, runOps inN e 8) = dblJF (e 6) (e 7) (e 8) := by
  simp only [inN, Impl.Weierstrass.AArch64.P521.doubleOps, Impl.Weierstrass.AArch64.P521.doubleSteps,
    List.flatMap_cons, List.flatMap_nil,
    Impl.Weierstrass.AArch64.P521.Step.ops, List.replicate, Nat.reduceSub,
    List.cons_append, List.nil_append, runOps_cons, runOps_nil, FOp.run, Fun.update_apply, dblJF, Prod.mk.injEq,
    Nat.reduceEqDiff, ite_true, ite_false]
  refine ⟨?_, ?_, ?_⟩ <;> grind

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

end

/-! ### `Ecdsa.Verify.AArch64.P521.JointLoop`, which this module and modules that import it used -/

section

@[expose] public section
namespace VG.Proof.Ecdsa.Verify.AArch64.P521.Joint
open VG.Impl.Weierstrass.AArch64.PubNaf
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.Verify.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass.AArch64.PubNaf
open Spec.Weierstrass

/-- The joint loop's doubling, called. -/
theorem dbl_spec {C : Curve} {base : Addr} (hL : NafLay P521Joint.K 8192)
 (hp : UnitMod C.p (2^(64*P521Joint.K.M.n))) :
 DblSpec P521Joint.K C base 8192 P521Joint.double P521Joint.K.R P521Joint.K.R (dblVR P521Joint.K) :=
 P521.callDouble_ok _ rfl (P521.doubleLin_spec hL.win hL.al hp (by simp [dblVR]) _ _ _ (by decide) (by
  intro G hG; cases hG; lit_decide)) (by
  intro i hi
  have h : P521Joint.doubleBody.allInstrs (fun i => !vclobbers i .v31) = true := by decide +kernel
  rw [Code.allInstrs_eq] at h
  simpa only [Bool.not_eq_true'] using List.all_eq_true.mp h i hi)

/-- Fixed-generator arithmetic also permits rebasing the ghost origin's registers for a call. -/
def FixedStep (C : Curve) (base : Addr) (P G : Point C) (s₀ : State) (u : Nat) : Prop :=
 ∀(g : VG.AArch64.Reg → BitVec 64) (s : State) (j : Nat) (A : Point C),j<577 → onCurve C A=true →
  s.syms=s₀.syms → JointDigitPost P521Joint.K C base 8192 P {s₀ with gpr := g} s j A →
  WP isa P521Joint.fixedDigit s fun t=>
   JointDigitPost P521Joint.K C base 8192 P {s₀ with gpr := g} t j (add A (FastNaf.point C G 7 u j))

theorem digitsBody_ok {C : Curve} {base : Addr} {P G A : Point C} {s₀ s : State} {u v j : Nat}
 (hL : NafLay P521Joint.K 8192) (hp : UnitMod C.p (2^(64*P521Joint.K.M.n))) (hC : Law C)
 (hM3 : AM3 C) (hone : P521Joint.K.one<C.p) (hP : onCurve C P=true)
 (hA : onCurve C A=true) (hF : NafFixed P521Joint.K C base s₀ P v)
 (fixed : FixedStep C base P G s₀ u) (hj : j<577) (sym : s.syms=s₀.syms)
 (h : JointDigitPost P521Joint.K C base 8192 P s₀ s j A) :
 WP isa P521Joint.digitsBody s fun t=>
  JointDigitPost P521Joint.K C base 8192 P s₀ t j
   (add (add A (FastNaf.point C P 5 v j)) (FastNaf.point C G 7 u j)) := by
 rw [P521Joint.digitsBody]
 refine WP.seq (WP.mono_syms (jointDigitR_ok hL hp hC hM3 hone hP hA hF hj h (fun _ h => jointDbl_ok hL hC hM3 hF hA (dbl_spec hL hp) h) add_lin)
  fun a ha sy=>?_)
 exact fixed s₀.gpr a j _ hj (hC.onCurve_add hA (Naf5.onCurve_point hC hP v j)) (sy.trans sym) ha

theorem digits_ok {C : Curve} {base : Addr} {P G A : Point C} {s₀ s : State} {u v j : Nat}
 (hL : NafLay P521Joint.K 8192) (hp : UnitMod C.p (2^(64*P521Joint.K.M.n))) (hC : Law C)
 (hM3 : AM3 C) (hone : P521Joint.K.one<C.p) (hP : onCurve C P=true)
 (hA : onCurve C A=true) (hF : NafFixed P521Joint.K C base s₀ P v)
 (fixed : FixedStep C base P G s₀ u) (hj : j<577) (sym : s.syms=s₀.syms)
 (h : JointDigitPost P521Joint.K C base 8192 P s₀ s j A) :
 WP isa P521Joint.digits s fun t=>
  JointDigitPost P521Joint.K C base 8192 P s₀ t j
   (add (add A (FastNaf.point C P 5 v j)) (FastNaf.point C G 7 u j)) := by
 unfold P521Joint.digits
 refine callDigits_wp _ (by decide) (by intro r; cases r <;> decide) ?_ ?_ sym h
 · have hv : P521Joint.digitsBody.allInstrs (fun i => !vclobbers i .v30) = true := by lit_decide
   rw [Code.allInstrs_eq] at hv
   exact fun i hi => by simpa only [Bool.not_eq_true'] using List.all_eq_true.mp hv i hi
 · intro g a sy ha
   exact digitsBody_ok hL hp hC hM3 hone hP hA
     ⟨hF.ro_lt, hF.zero, hF.pt, hF.digits⟩ (fun g' => fixed g') hj sy ha

theorem step_ok {C : Curve} {base : Addr} {P G : Point C} {s₀ s : State} {u v j : Nat}
 (hL : NafLay P521Joint.K 8192) (hp : UnitMod C.p (2^(64*P521Joint.K.M.n))) (hC : Law C)
 (hM3 : AM3 C) (hone : P521Joint.K.one<C.p) (hP : onCurve C P=true) (hG : onCurve C G=true)
 (hF : NafFixed P521Joint.K C base s₀ P v) (fixed : FixedStep C base P G s₀ u)
 (hj : j<521) (sym : s.syms=s₀.syms)
 (h : JointDigitPost P521Joint.K C base 8192 P s₀ s (j+1) (jointPoint G P u v (j+1))) :
 WP isa P521Joint.step s fun t=>
  JointDigitPost P521Joint.K C base 8192 P s₀ t j (jointPoint G P u v j) := by
 rw [P521Joint.step]
 apply WP.assoc
 refine WP.seq (WP.mono_syms (jointDouble_ok hL hC hM3 hF
  (jointPoint_curve hC hG hP u v (j+1)) (dbl_spec hL hp) (by change j<577; omega_using [hj]) h) fun a ha sy=>?_)
 refine WP.mono (digits_ok hL hp hC hM3 hone hP
  (hC.onCurve_add (jointPoint_curve hC hG hP u v (j+1)) (jointPoint_curve hC hG hP u v (j+1)))
  hF fixed (by omega_using [hj]) (sy.trans sym) ha) fun t ht=>?_
 rw [jointPoint_step hC hG hP] at ht
 exact ht

theorem loop_ok {C : Curve} {base : Addr} {P G : Point C} {s₀ s : State} {u v : Nat}
 (hL : NafLay P521Joint.K 8192) (hp : UnitMod C.p (2^(64*P521Joint.K.M.n))) (hC : Law C)
 (hM3 : AM3 C) (hone : P521Joint.K.one<C.p) (hP : onCurve C P=true) (hG : onCurve C G=true)
 (hF : NafFixed P521Joint.K C base s₀ P v) (fixed : FixedStep C base P G s₀ u)
 (sym : s.syms=s₀.syms)
 (h : JointDigitPost P521Joint.K C base 8192 P s₀ s 521 (jointPoint G P u v 521)) :
 WP isa (.loop P521Joint.step (.nonzero .x .x19)) s fun t=>
  JointDigitPost P521Joint.K C base 8192 P s₀ t 0 (add (mul u G) (mul v P)) ∧ t.syms=s₀.syms := by
 let I := fun j t=>JointDigitPost P521Joint.K C base 8192 P s₀ t j (jointPoint G P u v j) ∧ t.syms=s₀.syms
 apply countLoop_ok (Inv:=I) (n:=521) (by decide)
 · intro j a hj0 hjn hi
   have e : j-1+1=j := by omega_using [hj0]
   refine WP.mono_syms (step_ok (j:=j-1) hL hp hC hM3 hone hP hG hF fixed (by omega_using [hjn]) hi.2
    (by rw [e]; exact hi.1)) fun t ht sy=>?_
   exact ⟨⟨ht,sy.trans hi.2⟩,ht.x19⟩
 · intro t ht
   dsimp only [I] at ht
   rw [jointPoint_zero] at ht
   exact ht
 · decide
 · exact ⟨h,sym⟩
end VG.Proof.Ecdsa.Verify.AArch64.P521.Joint

end

end

@[expose] public section
namespace VG.Proof.Ecdsa.Verify.AArch64.P521.Joint
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.Verify.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass.AArch64.PubNaf
open Spec.Weierstrass
theorem window_ok {C : Curve} {base : Addr} {u v : Nat} (hL : NafLay P521Joint.K 8192)
    (hp : UnitMod C.p (2 ^ (64 * P521Joint.K.M.n))) (hC : Law C) (hM3 : AM3 C) (hpn : C.p < 2 ^ (64 * P521Joint.K.M.n))
    (hone_lt : P521Joint.K.one < C.p) (hone : toM C.p (2 ^ (64 * P521Joint.K.M.n)) P521Joint.K.one = 1) (hO : PrimeOrder C)
    (hn17 : 17 ≤ C.n) {P G : Point C} (hP : onCurve C P = true) (hG : onCurve C G=true) {s : State} (hs : Scr s base 8192)
    (hM : ModOkA P521Joint.K.M 8192 C.p s.mem base) (hF : NafFixed P521Joint.K C base s P v)
    (hz1 : tmv C P521Joint.K.M.n base s P521Joint.K.P.z = 1) (hv : v < 2 ^ 521) (hu : u < 2 ^ 521)
    (fixed : ∀t, Unch base (winW P521Joint.K ++ cacheW P521Joint.K) s.mem t.mem → t.rd=s.rd → t.wr=s.wr → t.syms=s.syms → FixedStep C base P G t u) :
    WP isa P521Joint.window s fun t => Scr t base 8192 ∧ KeepRegs (nafClob P521Joint.K.M.n) s t ∧
      Unch base (winW P521Joint.K ++ cacheW P521Joint.K) s.mem t.mem ∧ ModOkA P521Joint.K.M 8192 C.p t.mem base ∧
      (∀ x ∈ [P521Joint.K.R.x, P521Joint.K.R.y, P521Joint.K.R.z], wordsVal t.mem base x P521Joint.K.M.n < C.p) ∧
      Rep C (tmv C P521Joint.K.M.n base t P521Joint.K.R.x) (tmv C P521Joint.K.M.n base t P521Joint.K.R.y) (tmv C P521Joint.K.M.n base t P521Joint.K.R.z)
        (add (mul u G) (mul v P)) := by
  have hn := hs.nowrap
  rw [P521Joint.window]
  refine WP.seq (WP.mono_syms (table_ok hL table_lin hp hC hM3 hO hn17 hP hs hM hF hz1) fun s₁ S₁ sy₁ => ?_)
  -- The cache, from which the loop goes on.
  refine WP.seq (WP.mono_syms (cache_ok hL hp S₁.scr S₁.mod S₁.tbl)
    fun s₂ ⟨sc₂, k₂, U₂, M₂, T₂, C₂⟩ sy₂ => ?_)
  have U₀₂ : Unch base (winW P521Joint.K ++ cacheW P521Joint.K) s.mem s₂.mem := (S₁.unch.trans U₂).mono fun w hw => by
    simp only [List.mem_append] at hw ⊢
    rcases hw with hw | hw | hw
    · exact Or.inl hw
    · exact Or.inr hw
    · exact Or.inl (loopW_sub P521Joint.K w hw)
  have F₂ := hF.rebase hL U₀₂ hn
  have S₂ : NSt P521Joint.K C base 8192 P s₂ s₂ := ⟨sc₂, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, Unch.refl _ _ _, M₂, T₂⟩
  have fixed₂ := fixed s₂ U₀₂ (k₂.rd.trans S₁.keep.rd) (k₂.wr.trans S₁.keep.wr) (sy₂.trans sy₁)
  apply WP.seq
  refine WP.mono_syms (headR_ok (B := 521) hL hone_lt F₂ S₂ C₂ hv (by decide)) fun s₃ ⟨S₃,C₃,x₃,Dl₃,DJ₃⟩ sy₃ => ?_
  have top := jointPoint_topB (B:=521) (u:=u) (v:=v) G P hu hv
  change jointPoint G P u v 522 = .infinity at top
  have dj : InvJ C (tmv C P521Joint.K.M.n base s₃ P521Joint.K.R.x)
    (tmv C P521Joint.K.M.n base s₃ P521Joint.K.R.y) (tmv C P521Joint.K.M.n base s₃ P521Joint.K.R.z)
    (add (jointPoint G P u v 522) (jointPoint G P u v 522)) := by
    rw [top]
    have hz := Naf5.residual_zero_top hv
    change Naf5.residual v 522=0 at hz
    change InvJ C _ _ _ (mul (2*Naf5.residual v 522) P) at DJ₃
    rw [hz,Nat.mul_zero,Spec.Weierstrass.mul] at DJ₃
    exact DJ₃
  apply WP.seq
  refine WP.mono_syms (digits_ok hL hp hC hM3 hone_lt hP
    (hC.onCurve_add (jointPoint_curve hC hG hP u v 522) (jointPoint_curve hC hG hP u v 522))
    F₂ fixed₂ (j:=521) (by decide) sy₃ ⟨S₃,x₃,Dl₃,dj,C₃⟩) fun s₄ I₄ sy₄ => ?_
  rw [jointPoint_step hC hG hP] at I₄
  apply WP.seq
  refine WP.mono (loop_ok hL hp hC hM3 hone_lt hP hG F₂ fixed₂ (sy₄.trans sy₃) I₄) fun s₅ ⟨I₅,_⟩=>?_
  refine WP.mono (jointFinish_ok hL hp hC hpn hone_lt hone F₂ I₅.st I₅.rlt I₅.r) fun t ⟨S',l',r'⟩=>?_
  refine ⟨S'.scr,S₁.keep.trans (k₂.trans S'.keep),(U₀₂.trans S'.unch).mono fun w hw=>?_,S'.mod,l',r'⟩
  simp only [List.mem_append] at hw ⊢
  rcases hw with hw | hw
  · exact hw
  · exact Or.inl hw
end VG.Proof.Ecdsa.Verify.AArch64.P521.Joint
