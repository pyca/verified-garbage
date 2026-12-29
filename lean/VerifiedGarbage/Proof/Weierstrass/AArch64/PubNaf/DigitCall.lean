module

public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.DigitCall
public import VerifiedGarbage.Proof.Weierstrass.AArch64.JacTiming
public import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.JointFinish
import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.AArch64.Call
public import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Framework.AArch64.LaneSave
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved

@[expose] public section
namespace VG.Proof.Weierstrass.AArch64.PubNaf
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass
open VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass.AArch64.PubNaf
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass
open VG.Impl.Ecdsa.Verify.AArch64 Spec.Weierstrass

/-- A called body whose link is saved keeps the registers it keeps, and what it leaves in memory. -/
theorem callLink_ok {n : Nat} (hn : n = 9) {s : State} {body : Prog isa} {v : VReg} {Q : State → Prop} (name : String)
    (hv : ∀ i ∈ instrs body, vclobbers i v = false)
    (hb : ∀ a, KeepRegs linkRegs s a → a.mem = s.mem →
      WP isa body a fun t => KeepRegs (clob n ++ winSaved n) a t ∧ Q t)
    (hQ : ∀ t z, KeepRegs [.x30] t z → z.mem = t.mem → Q t → Q z) :
    WP isa (callDigits name body v) s fun t => KeepRegs (clob n ++ winSaved n) s t ∧ Q t := by
  subst hn
  have links : ∀ r, r ≠ .x30 → r ∉ clob 9 ++ winSaved 9 → r ∉ linkRegs := by
    intro r; cases r <;> decide
  unfold callDigits
  refine WP.seq (WP.mono (insOf_ok [(.x30, v, 1)] s (by simp) (by simp)) fun a ⟨ag, am, ard, awr, asp, alane, _⟩ => ?_)
  have ka : KeepRegs linkRegs s a.callEntry :=
    ⟨fun r hr => (State.callEntry_gpr a hr).trans (congrFun ag r), ard, awr, asp⟩
  obtain ⟨tr, t, et, kt, q⟩ := hb a.callEntry ka am
  have keep := Exec.vec hv et
  have ret : isa.ret a.callEntry t = some t := by
    simp only [isa, VG.AArch64.ret, kt.gpr .x30 (by decide), ite_true]
  refine WP.seq (show WP isa (.call name body) a _ from ⟨_, t, Exec.call (call_callEntry a) et ret, ?_⟩)
  refine WP.mono (umovOf_ok [(.x30, v, 1)] t (by simp) (by simp)) fun z ⟨zm, zrd, zwr, zsp, zl, zg⟩ => ?_
  refine ⟨⟨fun r hr => ?_, zrd.trans (kt.rd.trans ard), zwr.trans (kt.wr.trans awr), zsp.trans (kt.sp.trans asp)⟩,
    hQ t z ⟨fun r hr => zg r (by simpa using hr), zrd, zwr, zsp⟩ zm q⟩
  by_cases heq : r = .x30
  · subst r
    rw [zl (.x30, v, 1) (by simp)]
    change laneOf t v 1 = _
    rw [laneOf, keep]
    exact alane (.x30, v, 1) (by simp)
  · rw [zg r (by simpa using heq), kt.gpr r hr, ka.gpr r (links r heq hr)]

/-- A sum called with its link saved meets the sum's specification. -/
theorem AddSpec.call {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} {body : Prog isa} {v : VReg} (name : String)
    (hn : K.M.n = 9) (h : AddSpec K C base size body) (hv : ∀ i ∈ instrs body, vclobbers i v = false) :
    AddSpec K C base size (callDigits name body v) := by
  intro V E s P Q hI hV h2 h3 hP hQ hJP hJQ
  refine callLink_ok hn name hv (fun a ka am => ?_) fun t z k zm ⟨U, E', i, j⟩ =>
    ⟨zm ▸ U, E', i.of_mem (i.scr.of_keepRegs k (by decide)) zm, j⟩
  exact WP.mono (h V E a P Q (hI.of_mem (hI.scr.of_keepRegs ka (by decide)) am) hV h2 h3 hP hQ hJP hJQ)
    fun t ⟨k, U, r⟩ => ⟨k, am ▸ U, r⟩

/-- The concrete states of the link-save and restore instructions. -/
def savedDigitLink (s : State) (v : VReg := .v30) : State := s.setV v (setLane (s.v v) 64 1 (s.gpr .x30))
def restoredDigitLink (s : State) (v : VReg := .v30) : State := s.write .x .x30 (laneOf s v 1)

theorem savedDigitLink_exec (s : State) (v : VReg) :
    Exec isa (.block [.vop (.ins .d2 v 1 .x30)]) s [] (savedDigitLink s v) := by
  apply Exec.block
  simp only [execBlock, isa, exec_ins (s := s) (r := .x30) (v := v) (l := 1) (by decide)]
  rfl

theorem restoredDigitLink_exec (s : State) (v : VReg) :
    Exec isa (.block [.umov .x .x30 v 1]) s [] (restoredDigitLink s v) := by
  apply Exec.block
  simp only [execBlock, isa, exec_umov (s := s) (r := .x30) (v := v) (l := 1) (by decide)]
  rfl

theorem _root_.VG.Proof.Weierstrass.AArch64.FieldPair.digitSaved {M : Mod} {base : Addr} {size m : Nat} [NeZero m]
    {Sl : Nat → Prop} {V : List Nat} {E : Nat → Fin m} {s t : State}
    (h : FieldPair M base size m Sl V E s t) (v : VReg := .v30) :
    FieldPair M base size m Sl V E (savedDigitLink s v).callEntry (savedDigitLink t v).callEntry :=
  ⟨⟨⟨(State.callEntry_gpr _ (by decide)).trans h.left.scr.x0, h.left.scr.wr, h.left.scr.nowrap, h.left.scr.enc⟩,
      h.left.mod, h.left.sl, h.left.lt, h.left.val⟩,
    ⟨⟨(State.callEntry_gpr _ (by decide)).trans h.right.scr.x0, h.right.scr.wr, h.right.scr.nowrap, h.right.scr.enc⟩,
      h.right.mod, h.right.sl, h.right.lt, h.right.val⟩, h.sp⟩

/-- The link-save, call and restore add no leakage to the digit body's trace. -/
theorem callDigits_relCT {body : Prog isa} {P Q : State → State → Prop} (name : String) (v : VReg := .v30)
    (raw : RelCT isa P body Q) :
    RelCT isa (fun s t => P (savedDigitLink s v).callEntry (savedDigitLink t v).callEntry)
      (callDigits name body v)
      (fun s t => ∃ a b, Q a b ∧ s = restoredDigitLink a v ∧ t = restoredDigitLink b v) := by
  intro s t ts tt s' t' pre es et
  cases es with
  | seq ss sc => cases et with
    | seq st tc =>
      obtain ⟨rfl, rfl⟩ := Exec.det ss (savedDigitLink_exec s v)
      obtain ⟨rfl, rfl⟩ := Exec.det st (savedDigitLink_exec t v)
      cases sc with
      | seq cs rs => cases tc with
        | seq ct rt =>
          cases cs with
          | call ce bs re => cases ct with
            | call cf bt rf =>
              rw [call_callEntry, Option.some.injEq] at ce cf
              subst ce cf
              change (if _ then some _ else none) = some _ at re rf
              obtain ⟨_, he⟩ := Option.ite_none_right_eq_some.mp re
              obtain ⟨_, hf⟩ := Option.ite_none_right_eq_some.mp rf
              cases Option.some.inj he
              cases Option.some.inj hf
              obtain ⟨rfl, rfl⟩ := Exec.det rs (restoredDigitLink_exec _ v)
              obtain ⟨rfl, rfl⟩ := Exec.det rt (restoredDigitLink_exec _ v)
              obtain ⟨ht, hq⟩ := raw _ _ _ _ _ _ pre bs bt
              exact ⟨by simpa only [isa, List.map_nil, List.nil_append, List.append_nil] using ht,
                _, _, hq, rfl, rfl⟩

end VG.Proof.Weierstrass.AArch64.PubNaf
