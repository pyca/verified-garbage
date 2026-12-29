module
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.P256Bounds
public import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.Cache
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WinJStep
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.Digit
import VerifiedGarbage.Proof.Weierstrass.AArch64.NafDigit
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.AddC
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.Table
import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowQuad
@[expose] public section
namespace VG.Proof.Weierstrass.AArch64.PubNaf
open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Weierstrass.AArch64.PubNaf
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)
open Spec.Weierstrass
/-- The digit operation also accepts an accumulator involving a second public scalar. -/
structure JointDigitPost (K : WinCfg) (C : Curve) (base : Addr) (size : Nat) (P : Point C) (s₀ s : State)
    (j : Nat) (A : Point C) : Prop where
  st : NSt K C base size P s₀ s
  x19 : s.gpr .x19 = BitVec.ofNat 64 j
  rlt : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s.mem base x K.M.n < C.p
  r : InvJ C (tmv C K.M.n base s K.R.x) (tmv C K.M.n base s K.R.y) (tmv C K.M.n base s K.R.z) A
  cache : CacheOk K C base s

/-- What the sum `R = D + E` of a digit's step must do, `E`'s `Z²` and `Z³` in `R.y` and `R.z`: change only the
registers and the slots that a doubling does (`DblSpec`), and leave the sum in `R`. -/
def AddSpec (K : WinCfg) (C : Curve) (base : Addr) (size : Nat) (add : Prog isa) : Prop :=
  ∀ (V : List Nat) (E : Nat → Fe C) (s : State) (P Q : Point C),
    Inv K.M base size C.p (· ∈ winSlots K) V E s →
    (∀ x ∈ winRo K ++ [K.D.x, K.D.y, K.D.z, K.E.x, K.E.y, K.E.z, K.R.y, K.R.z], x ∈ V) →
    E K.R.y = E K.E.z * E K.E.z → E K.R.z = E K.E.z * (E K.E.z * E K.E.z) →
    onCurve C P = true → onCurve C Q = true →
    InvJ C (E K.D.x) (E K.D.y) (E K.D.z) P → InvJ C (E K.E.x) (E K.E.y) (E K.E.z) Q →
    WP isa add s fun t => KeepRegs (clob K.M.n ++ winSaved K.M.n) s t ∧ Unch base (loopW K) s.mem t.mem ∧
      ∃ E' : Nat → Fe C, Inv K.M base size C.p (· ∈ winSlots K) (dblVR K) E' t ∧
        InvJ C (E' K.R.x) (E' K.R.y) (E' K.R.z) (Spec.Weierstrass.add P Q)

/-- `addC` meets it, for a doubling that does what the window's does. -/
theorem addC_spec {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hW : WinLay K size) (hA : WinA K)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) (hM3 : AM3 C) (hone : K.one < C.p)
    {d : Prog isa} (hd : DblSpec K C base size d K.R K.R (dblVR K))
    {F : WinCfg.LinFns} (hf : LinKeeps F K.M (CachedJac.headAt K.S K.D K.E K.R.y K.R.z) ∧ LinKeeps F K.M (jacTail K.S K.D K.E K.R)) :
    AddSpec K C base size (addC K F d K.D K.E K.R) := by
  intro V E s P Q hI hV h2 h3 hP hQ hJP hJQ
  obtain ⟨-, a2, -, -, -, -, -, -⟩ := rcbApart_naf hW
  have sl := winJ_sl (o := K.R) (p := K.D) (q := K.E) (R_other K)
    (fun x hx => List.mem_append_right _ (D_other K x hx)) (fun x hx => List.mem_append_right _ (E_other K x hx))
  have hRV : ∀ x ∈ rcbR K.S K.D K.E, x ∈ V := by
    intro x hx
    apply hV
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h' | h' | h' | h' | h' | h' | h' | h' <;> subst h' <;> simp [winRo]
  refine addCB_ok hW.lay hA.al hp hC hM3 a2 sl.1 (hA.low sl.2.2) hI hRV (hV _ (by simp)) (hV _ (by simp))
    h2 h3 hone hP hQ hJP hJQ
    (Post := fun A t => KeepRegs (clob K.M.n ++ winSaved K.M.n) s t ∧ Unch base (loopW K) s.mem t.mem ∧
      (∃ E' : Nat → Fe C, Inv K.M base size C.p (· ∈ winSlots K) (dblVR K) E' t ∧
        InvJ C (E' K.R.x) (E' K.R.y) (E' K.R.z) A))
    (fun A t ⟨E', k, i, j⟩ => ?_) (fun t ht => ?_) hf
  · exact ⟨⟨fun r hr => k.gpr r fun h => hr (List.mem_append_left _ h), k.rd, k.wr, k.sp⟩,
      k.unch.mono fun w hw => by
        simp only [List.mem_append, List.mem_map, List.mem_singleton] at hw
        simp only [loopW, List.mem_append, List.mem_map, List.mem_singleton]
        rcases hw with ⟨y, hy, rfl⟩ | rfl
        · exact Or.inl ⟨y, sl.2.1 y hy, rfl⟩
        · exact Or.inr rfl,
      E', i.sub fun x hx => by
        simp only [dblVR, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        all_goals exact List.mem_append_right _ (hV _ (by simp [winRo])), j⟩
  · obtain ⟨k, u, E', i, j⟩ := ht
    refine WP.mono (hd E' t i) fun z ⟨k₂, u₂, E₂, i₂, v₂⟩ => ?_
    exact ⟨k.trans k₂, (u.trans u₂).mono (by simp), E₂, i₂.sub fun x hx => List.mem_append_right _ hx,
      InvJ.dbl' hC hM3 hP j (v₂.trans (dblJChoiceN_run (K.M.n == 4) _))⟩

theorem R_dblVR (K : WinCfg) : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x ∈ dblVR K := fun _ hx =>
  List.mem_append_left [K.S.a, K.S.b3, K.zero] hx

/-- The loop's contract after the sum. -/
theorem JointDigitPost.of_add {K : WinCfg} {C : Curve} {base : Addr} {size j : Nat} {P A : Point C} {s₀ s t : State}
    (hL : NafLay K size) (S : NSt K C base size P s₀ s) (x19 : s.gpr .x19 = BitVec.ofNat 64 j) (hc : CacheOk K C base s)
    (h : KeepRegs (clob K.M.n ++ winSaved K.M.n) s t ∧ Unch base (loopW K) s.mem t.mem ∧
      ∃ E' : Nat → Fe C, Inv K.M base size C.p (· ∈ winSlots K) (dblVR K) E' t ∧
        InvJ C (E' K.R.x) (E' K.R.y) (E' K.R.z) A) : JointDigitPost K C base size P s₀ t j A := by
  obtain ⟨k, U, E', I, J⟩ := h
  have n19 : Reg.x19 ∉ clob K.M.n ++ winSaved K.M.n := fun h =>
    (List.mem_append.mp h).elim (x19_not_clob _) (not_mem_winSaved (by decide))
  refine ⟨S.next hL.win I.scr (k.mono fun _ h => List.mem_cons_of_mem _ (winSaved_combClob h)) U,
    (k.gpr _ n19).trans x19, fun x hx => I.lt x (R_dblVR K x hx), ?_, CacheOk.unch hL.win hL.cache hc U S.scr.nowrap⟩
  rw [show tmv C K.M.n base t K.R.x = E' K.R.x from I.val _ (R_dblVR K _ (by simp)),
    show tmv C K.M.n base t K.R.y = E' K.R.y from I.val _ (R_dblVR K _ (by simp)),
    show tmv C K.M.n base t K.R.z = E' K.R.z from I.val _ (R_dblVR K _ (by simp))]
  exact J

end VG.Proof.Weierstrass.AArch64.PubNaf
