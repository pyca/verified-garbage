module

public import VerifiedGarbage.Impl.Ecdsa.P521.X86Comb
public import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
public import VerifiedGarbage.Proof.Ecdsa.X86.CombHamCT
public import VerifiedGarbage.Proof.Ecdsa.X86.CombTaint
public import VerifiedGarbage.Proof.Ecdsa.X86.P521.Verified
public import VerifiedGarbage.Proof.Framework.X86.RelCT
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
public import VerifiedGarbage.Proof.Framework.X86.SseTaintMono
public import VerifiedGarbage.Proof.Weierstrass.X86.TCombRcb
import VerifiedGarbage.Proof.Ecdsa.X86.GMul
import VerifiedGarbage.Proof.Ecdsa.X86.P521.CombLit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.P521.HComb4
import VerifiedGarbage.Proof.P521.Prime
import VerifiedGarbage.Proof.Weierstrass.HambCheck
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
import VerifiedGarbage.Proof.Weierstrass.X86.MontLit.P521
meta import VerifiedGarbage.Impl.Ecdsa.P521.X86Comb
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombHamCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.P521.CombLit
meta import VerifiedGarbage.Proof.Ecdsa.X86.P521.Verified
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData
meta import VerifiedGarbage.Proof.Framework.X86.SseTaintMono
meta import VerifiedGarbage.Proof.P521.HComb4
meta import VerifiedGarbage.Proof.P521.Prime
meta import VerifiedGarbage.Proof.Weierstrass.HambCheck
meta import VerifiedGarbage.Proof.Weierstrass.TCombWords
meta import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Weierstrass.X86.MontLit.P521

/-!
# ECDSA on x86 (32-bit): the constant time of the comb by complete additions

`[k]G` by `TCombCfg.comb` leaks the same for any two scalars
(`gMulRcb_rel`, the `GMulRel` its callers' stages take), for any curve, given
the taint checks of its code (`CombRcbCT`: the constant, the start and an
iteration, each a curve's own instructions, checked for it). An iteration
is checked from the taint in which the counter, the working space and the
word holding the tables' address are public, which the comb's invariant
(`TCombInv`, of both runs) gives again after it: the entries read are at the
address the table of iteration `esi` has, the same in both runs, and every
entry of it is read whatever the digit.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86
open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

/-- The taint checks of a curve's comb by complete additions: `3b` to `EM`
and the start, from the working space's address; an iteration, from the
comb's taint; and the stack an iteration uses. -/
structure CombRcbCT (c : Cfg) (d : CombData) : Prop where
  prep : RelCT isa (VG.X86.Taint.Agree (τr [.edi]))
    (.block (Impl.Weierstrass.X86.setConst c.n (c.sl EM) (c.mont (3 * c.C.b)))) (fun _ _ => True)
  init : RelCT isa (VG.X86.Taint.Agree (τr [.edi])) (.block (c.combCfg d).init) (fun _ _ => True)
  step : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep))) (c.combCfg d).step (fun _ _ => True)
  sp : SpOk (c.combCfg d).step (20 + c.dep)

/-- What is public on entry to every call of the field functions from an
iteration of the comb, checked from `combτAt scratchSecond` (`CombRcbCT.step`):
the stack pointer, the call's arguments and the working space's base. A
summary from it applies at each of those calls. -/
def combCallτ (scratchSecond : Bool) : VG.X86.Taint.T :=
  { regs := ⟨215⟩, flags := false, lens := 16 :: (combτAt scratchSecond).lens,
    bases := [(.edi, combRegion scratchSecond + 1, 0), (.esp, 0, 4)], slots := ⟨[65535]⟩,
    wbases := [(0, 0, combRegion scratchSecond + 1)], stk := [none, some 16], room := 20 }

variable {c : Cfg} {d : CombData} {scratchSecond : Bool}

/-- The comb's invariant supplies the public values an iteration's taint
check starts from, whatever the two scalars. -/
theorem combRcbInv_agree {base T : Addr} {s₀ t₀ s t : State} {k₁ k₂ j : Nat}
    (wf₁ : VG.X86.Taint.Wf (combτAt scratchSecond (20 + c.dep)) s₀) (wf₂ : VG.X86.Taint.Wf (combτAt scratchSecond (20 + c.dep)) t₀)
    (hw : s₀.wr = t₀.wr) (he : s₀.gpr .esp = t₀.gpr .esp)
    (h₁ : TCombInv (c.combCfg d) c.C base size k₁ T (c.combWords d) s₀ s j)
    (h₂ : TCombInv (c.combCfg d) c.C base size k₂ T (c.combWords d) t₀ t j) :
    VG.X86.Taint.Agree (combτAt scratchSecond (20 + c.dep)) s t := by
  have w₁ := combWf_keep wf₁ h₁.keep.wr (h₁.keep.gpr _ (by decide)) (h₁.keep.gpr _ (by decide))
  have w₂ := combWf_keep wf₂ h₂.keep.wr (h₂.keep.gpr _ (by decide)) (h₂.keep.gpr _ (by decide))
  refine combAgree w₁ w₂ (by rw [h₁.keep.wr, h₂.keep.wr, hw])
    (h₁.esi.trans h₂.esi.symm) (widen32_inj (h₁.scr.edi.trans h₂.scr.edi.symm))
    (by rw [h₁.keep.gpr _ (by decide), h₂.keep.gpr _ (by decide), he]) ?_
  have b₁ := w₁.bases (.edi, combRegion scratchSecond, 0) (List.mem_singleton_self _)
  have b₂ := w₂.bases (.edi, combRegion scratchSecond, 0) (List.mem_singleton_self _)
  change addr (s.gpr .edi) 0 = (VG.X86.Taint.region s (combRegion scratchSecond)).base at b₁
  change addr (t.gpr .edi) 0 = (VG.X86.Taint.region t (combRegion scratchSecond)).base at b₂
  simp only [addr, BitVec.add_zero] at b₁ b₂
  have b₁' : (VG.X86.Taint.region s (combRegion scratchSecond)).base = base := b₁.symm.trans h₁.scr.edi
  have b₂' : (VG.X86.Taint.region t (combRegion scratchSecond)).base = base := b₂.symm.trans h₂.scr.edi
  simp only [VG.X86.Taint.byteAddr, b₁', b₂']
  exact widen32_inj (h₁.tsym.trans h₂.tsym.symm)

/-- The comb's loop leaks the same for two scalars: the invariant gives the
public table address again after each iteration. -/
theorem combRcbLoop_rel (hL : TCombLay (c.combCfg d) size) (hT : TCombTop (c.combCfg d)) (hC : Law c.C)
    (hG : onCurve c.C (G c.C) = true) (hV : TCombVals (c.combCfg d) c.C d.tbl)
    (hpn : c.C.p < 2 ^ (64 * (c.combCfg d).M.n)) (ct : CombRcbCT c d)
    {base T : Addr} {s₀ t₀ : State} {k₁ k₂ : Nat}
    (hF₁ : TCombFixed (c.combCfg d) c.C base size s₀ k₁ T (c.combWords d))
    (hF₂ : TCombFixed (c.combCfg d) c.C base size t₀ k₂ T (c.combWords d))
    (hb₁ : tmv c.C (c.combCfg d).M.n base s₀ (c.combCfg d).S.b3 = Fin.ofNat c.C.p (3 * c.C.b))
    (hb₂ : tmv c.C (c.combCfg d).M.n base t₀ (c.combCfg d).S.b3 = Fin.ofNat c.C.p (3 * c.C.b))
    (wf₁ : VG.X86.Taint.Wf (combτAt scratchSecond (20 + c.dep)) s₀) (wf₂ : VG.X86.Taint.Wf (combτAt scratchSecond (20 + c.dep)) t₀)
    (hw : s₀.wr = t₀.wr) (he : s₀.gpr .esp = t₀.gpr .esp) (n : Nat) :
    RelCT isa (fun s t => 1 ≤ n ∧ n ≤ (c.combCfg d).J ∧
      TCombInv (c.combCfg d) c.C base size k₁ T (c.combWords d) s₀ s n ∧
      TCombInv (c.combCfg d) c.C base size k₂ T (c.combWords d) t₀ t n)
      (.loop (c.combCfg d).step .ne) (fun _ _ => True) := by
  let I := fun n s t => 1 ≤ n ∧ n ≤ (c.combCfg d).J ∧
      TCombInv (c.combCfg d) c.C base size k₁ T (c.combWords d) s₀ s n ∧
      TCombInv (c.combCfg d) c.C base size k₂ T (c.combWords d) t₀ t n
  refine RelCT.loop (M := isa) I (fun j => ?_) n
  have step : RelCT isa (I j) (c.combCfg d).step (fun _ _ => True) :=
    (ct.step scratchSecond).mono (fun _ _ h => combRcbInv_agree wf₁ wf₂ hw he h.2.2.1 h.2.2.2)
      (fun _ _ _ => trivial)
  have step' := step.wp (F₁ := fun (s : State) =>
      TCombInv (c.combCfg d) c.C base size k₁ T (c.combWords d) s₀ s (j - 1) ∧
        s.zf = some (decide (j - 1 = 0)))
    (F₂ := fun (t : State) =>
      TCombInv (c.combCfg d) c.C base size k₂ T (c.combWords d) t₀ t (j - 1) ∧
        t.zf = some (decide (j - 1 = 0)))
    (fun _ _ h => ⟨step_ok hL hT hC hG hV hpn hF₁ hb₁ h.1 h.2.1 h.2.2.1 ct.sp,
      step_ok hL hT hC hG hV hpn hF₂ hb₂ h.1 h.2.1 h.2.2.2 ct.sp⟩)
  intro s t tr₁ tr₂ s' t' h e₁ e₂
  obtain ⟨eqtr, _, ⟨i₁, z₁⟩, ⟨i₂, z₂⟩⟩ := step' _ _ _ _ _ _ h e₁ e₂
  have ev₁ : isa.eval .ne s' = some !decide (j - 1 = 0) := by change s'.zf.map (!·) = _; rw [z₁]; rfl
  have ev₂ : isa.eval .ne t' = some !decide (j - 1 = 0) := by change t'.zf.map (!·) = _; rw [z₂]; rfl
  refine ⟨eqtr, by rw [ev₁, ev₂], fun _ => trivial, fun ht => ?_⟩
  have hj' : j - 1 ≠ 0 := by
    rw [ev₁] at ht
    simpa using ht
  exact ⟨j - 1, by omega_using [hj'], by omega_using [hj'], by have := h.2.1; omega_using [this], i₁, i₂⟩

/-- `[k]G` by the comb by complete additions is constant time for two
arbitrary scalars when its working space's and tables' addresses agree. -/
theorem gMulRcb_rel (hc : CfgOk c) (hC : Law c.C) (hT : CombTbls c) (hcd : c.comb = some d)
    (hd : CombOk c d) (hj : d.jac = false) (ct : CombRcbCT c d) (hh : d.ham = false := by decide) :
    GMulRelB c d scratchSecond := by
  intro base g₁ g₂ s₀ t₀ k₁ k₂ hs₁ hs₂ F₁ F₂ hk₁ hk₂ hb₁ hb₂ hTM₁ hTM₂ hout hap₁ hap₂ hsp₁ hsp₂ hg wf₁
    wf₂ hw he
  have hgm : c.combBody d = .seq (.block (Impl.Weierstrass.X86.setConst c.n (c.sl EM) (c.mont (3 * c.C.b))))
      (c.combCfg d).comb := by
    unfold Cfg.combBody; rw [ite_eq_right (by rw [hh]; decide), ite_eq_right (by rw [hj]; decide)]
  rw [hgm]
  have hout₂ : ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs base ((g₂ .eax).setWidth 64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) := by
    rw [← hg]; exact hout
  have htop := hd.top hh hj
  have hL := tcombLay hc hd
  have hV := tcombVals hc hC ((hT d hcd).1 hh).1
  have hedi : ∀ {x y : State}, Scr x base size c.dep → Scr y base size c.dep →
      VG.X86.Taint.Agree (τr [.edi]) x y := fun hx hy =>
    agree_regs fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact widen32_inj (hx.edi.trans hy.edi.symm)
  have prep := ct.prep.mono (P' := fun s t => s = s₀ ∧ t = t₀)
    (fun s t h => by rcases h with ⟨rfl, rfl⟩; exact hedi hs₁ hs₂) (fun _ _ _ => trivial)
  have prep' := prep.wp (fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩
    exact ⟨combPrepare_ok hc hcd (3 * c.C.b) hs₁ F₁ hk₁ hb₁ hTM₁ hout hap₁ hsp₁,
      combPrepare_ok hc hcd (3 * c.C.b) hs₂ F₂ hk₂ hb₂ hTM₂ hout₂ hap₂ hsp₂⟩)
  refine prep'.seq ?_
  intro s t tr₁ tr₂ s' t' h e₁ e₂
  obtain ⟨_, ⟨K₁, S₁, M₁, T₁, _, v₁⟩, ⟨K₂, S₂, M₂, T₂, _, v₂⟩⟩ := h
  rw [← hg] at T₂
  have b3₁ : tmv c.C (c.combCfg d).M.n base s (c.combCfg d).S.b3 = Fin.ofNat c.C.p (3 * c.C.b) := by
    show toM c.C.p (2 ^ (64 * c.n)) (sv c base s EM) = _
    rw [v₁]; exact toM_cmont hc _
  have b3₂ : tmv c.C (c.combCfg d).M.n base t (c.combCfg d).S.b3 = Fin.ofNat c.C.p (3 * c.C.b) := by
    show toM c.C.p (2 ^ (64 * c.n)) (sv c base t EM) = _
    rw [v₂]; exact toM_cmont hc _
  have w₁ := combWf_keep wf₁ K₁.2.2 (K₁.1 _ (by decide)) (K₁.1 _ (by decide))
  have w₂ := combWf_keep wf₂ K₂.2.2 (K₂.1 _ (by decide)) (K₂.1 _ (by decide))
  have init := ct.init.mono (P' := fun x y => x = s ∧ y = t)
    (fun x y h => by rcases h with ⟨rfl, rfl⟩; exact hedi S₁ S₂) (fun _ _ _ => trivial)
  have init' := init.wp
    (F₁ := (TCombInv (c.combCfg d) c.C base size k₁ ((g₁ .eax).setWidth 64) (c.combWords d) s · (c.combCfg d).J))
    (F₂ := (TCombInv (c.combCfg d) c.C base size k₂ ((g₁ .eax).setWidth 64) (c.combWords d) t · (c.combCfg d).J))
    (fun _ _ h => by
      rcases h with ⟨rfl, rfl⟩
      exact ⟨init_ok hL hV hc.p_lt S₁ M₁ T₁, init_ok hL hV hc.p_lt S₂ M₂ T₂⟩)
  have hJ := hL.comb.J
  rw [Impl.Weierstrass.X86.TCombCfg.toComb_J] at hJ
  have loop := (combRcbLoop_rel hL ⟨htop.1, htop.2⟩ hC hc.onG hV hc.p_lt ct T₁ T₂ b3₁ b3₂ w₁ w₂
    (by rw [K₁.2.2, K₂.2.2, hw]) (by rw [K₁.1 _ (by decide), K₂.1 _ (by decide), he])
    (c.combCfg d).J).mono (P' := fun x y => True ∧
      TCombInv (c.combCfg d) c.C base size k₁ ((g₁ .eax).setWidth 64) (c.combWords d) s x (c.combCfg d).J ∧
      TCombInv (c.combCfg d) c.C base size k₂ ((g₁ .eax).setWidth 64) (c.combWords d) t y (c.combCfg d).J)
    (fun _ _ h => ⟨hJ.1, Nat.le_refl _, h.2.1, h.2.2⟩) (fun _ _ h => h)
  exact (init'.seq loop) _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂

end VG.Proof.Ecdsa.X86

end

/-!
# ECDSA over P-521 on x86 (32-bit): the comb

P-521 with Hamburg's signed comb of seven teeth, over its scalars' 528 bits
(`p521Comb`): the
comb's shape and tables, the taint checks of its code and of the stages of
the signature around it, and the stack the signature uses.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86.P521

open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

theorem p521Comb_ok (hI : Inv.InvSounds) : CfgOk p521Comb := ((p521_ok hI).withComb p521d).withHc4 true

theorem p521Comb_shape : CombOk p521Comb p521d :=
  ⟨show 1 ≤ 7 ∧ 7 < 9 by decide,
    show 64 * 9 ≤ 7 * 83 ∧ 7 * 83 ≤ 64 * 9 + 8 by decide,
    fun h => Bool.noConfusion h,
    fun _ _ => show 7 * (83 - 1) ≤ 64 * 9 ∧ 64 * 9 < 7 * 83 by decide,
    fun _ _ => ⟨by decide, by decide +kernel⟩,
    fun _ _ h => absurd h (by decide)⟩

/-- `a = -3`: the comb adds by the incomplete additions. -/
theorem combForm_m3 : p521Comb.combForm = .m3 := by
  unfold Cfg.combForm VG.Impl.Weierstrass.CombForm.ofA
  split
  · rename_i h; exact absurd h (by decide +kernel)
  · split
    · rfl
    · rename_i h; exact absurd h (by decide +kernel)

theorem p521Comb_tables (hL : Law p521Comb.C) : CombTbls p521Comb := by
  intro d hd
  have he : p521d = d := Option.some.inj hd
  subst d
  have hT := Proof.P521.hcomb4Ok hL
  refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨fun _ => ⟨by decide, ?_⟩, fun _ _ h => nomatch (show (none : Option (Nat × Nat)) = some _ from h)⟩⟩
  rw [HFacts, ite_eq_left (show p521Comb.hc4 = true from rfl)]
  exact ⟨_, _, _, rfl, hT.1, hT.2, combForm_m3,
    HSafe.of_prime hL hT.1.onP hT.1.dbl hT.1.ord (by unfold AM3; decide +kernel) Proof.P521.n_prime
      (by decide +kernel) (by decide +kernel), by decide, by decide⟩

abbrev p521W : List (BitVec 64) := p521Comb.combWords p521d

theorem p521Comb_consts : p521Comb.combConsts = [("VG_P521_COMB", p521W)] := rfl

theorem p521W_length : p521W.length = 25344 :=
  (Proof.Weierstrass.tcombWords_length (n := p521Comb.n) (R := p521Comb.R) (p := p521Comb.C.p)
    (H := 64) (J := 22) (tbl := Impl.P521.hcomb4 ++ Impl.P521.hcomb4S) (by rfl) (by decide)).trans rfl

/-- The bits of `B = k + c₀`. -/
def hprepCode : Prog isa := p521Comb.hPrep p521d.w
materialize_code hprepCode

/-- Hamburg's comb, and its pieces. -/
def hcombCode : Prog isa :=
  (p521Comb.hcombCfg p521d).combC 4 (p521Comb.hamNc p521d.w / 2) p521Comb.combForm
def hheadCode : Prog isa := (p521Comb.hcombCfg p521d).headC 4
def hstepCode : Prog isa := (p521Comb.hcombCfg p521d).stepC 4 (p521Comb.hamNc p521d.w / 2)
def htailCode : Prog isa := Impl.Weierstrass.X86.TCombCfg.tailB (p521Comb.hamNc p521d.w / 2)
def hsumCode : Prog isa := (p521Comb.hcombCfg p521d).sumB p521Comb.combForm
materialize_code hcombCode
materialize_code hheadCode
materialize_code hstepCode
materialize_code htailCode
materialize_code hsumCode

/-! The field functions modulo `p`, analysed once from what is public on
entry to their calls from an iteration (`combCallτ`), for each place of the
working space among the regions, in place of each call. -/

taint_summary mulSumF : sseTaint (combCallτ false)
  (Impl.Weierstrass.X86.Mont.mulFn Impl.Weierstrass.Mont.p521p.k Impl.Weierstrass.Mont.p521p.m)
taint_summary addSumF : sseTaint (combCallτ false)
  (Impl.Weierstrass.X86.Mont.addFn Impl.Weierstrass.Mont.p521p.k Impl.Weierstrass.Mont.p521p.m)
taint_summary subSumF : sseTaint (combCallτ false)
  (Impl.Weierstrass.X86.Mont.subFn Impl.Weierstrass.Mont.p521p.k Impl.Weierstrass.Mont.p521p.m)
taint_summary mulSumT : sseTaint (combCallτ true)
  (Impl.Weierstrass.X86.Mont.mulFn Impl.Weierstrass.Mont.p521p.k Impl.Weierstrass.Mont.p521p.m)
taint_summary addSumT : sseTaint (combCallτ true)
  (Impl.Weierstrass.X86.Mont.addFn Impl.Weierstrass.Mont.p521p.k Impl.Weierstrass.Mont.p521p.m)
taint_summary subSumT : sseTaint (combCallτ true)
  (Impl.Weierstrass.X86.Mont.subFn Impl.Weierstrass.Mont.p521p.k Impl.Weierstrass.Mont.p521p.m)

/-- The taint checks of the comb's code: a comb and the rest of a round with
the field functions' summaries. -/
theorem combCT : CombHamCT p521Comb p521d where
  prep := RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  hprep := by
    change RelCT isa _ hprepCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  comb := HCombRel.ofC rfl {
    init := fun b => by
      cases b <;> exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
    head := fun b => by
      change RelCT isa _ hheadCode _
      cases b
      · obtain ⟨_, hc⟩ : ∃ h, (sseTaint.check (combτAt false) hheadCode h).isSome = true := by
          native_taint_decide_sum [mulSumF, addSumF, subSumF]
        exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) hc
      · obtain ⟨_, hc⟩ : ∃ h, (sseTaint.check (combτAt true) hheadCode h).isSome = true := by
          native_taint_decide_sum [mulSumT, addSumT, subSumT]
        exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) hc
    step := fun b => by
      change RelCT isa _ hstepCode _
      cases b
      · obtain ⟨_, hc⟩ : ∃ h, (sseTaint.check (combτAt false) hstepCode h).isSome = true := by
          native_taint_decide_sum [mulSumF, addSumF, subSumF]
        exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) hc
      · obtain ⟨_, hc⟩ : ∃ h, (sseTaint.check (combτAt true) hstepCode h).isSome = true := by
          native_taint_decide_sum [mulSumT, addSumT, subSumT]
        exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) hc
    tail := fun b => by
      change RelCT isa _ htailCode _
      cases b <;> exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
    sum := fun b => by
      change RelCT isa _ hsumCode _
      cases b
      · obtain ⟨_, hc⟩ : ∃ h, (sseTaint.check (combτAt false) hsumCode h).isSome = true := by
          native_taint_decide_sum [mulSumF, addSumF, subSumF]
        exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) hc
      · obtain ⟨_, hc⟩ : ∃ h, (sseTaint.check (combτAt true) hsumCode h).isSome = true := by
          native_taint_decide_sum [mulSumT, addSumT, subSumT]
        exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) hc
    sp := by
      change SpOk hcombCode (20 + _)
      exact ⟨NoSp.of_all (by lit_decide), by lit_decide⟩ }

/-- The constant time of the comb, as the stages take it. -/
theorem p521Comb_gMul (hL : Law p521Comb.C) (hI : Inv.InvSounds) {scratchSecond : Bool} :
    GMulRel p521Comb p521d scratchSecond :=
  GMulRel.of_body (d := p521d) (p521Comb_ok hI) rfl
    (gMulHam_rel (p521Comb_ok hI) hL (p521Comb_tables hL) rfl p521Comb_shape rfl combCT)

def signPrepCode : Prog isa := p521Comb.signPrep
def signTailCode : Prog isa := p521Comb.signTail
materialize_code signPrepCode
materialize_code signTailCode

/-- The taint checks of the stages of the signature around the comb. -/
theorem signCT : SignStagesCT p521Comb where
  prep := by
    change RelCT isa _ signPrepCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  tail := by
    change RelCT isa _ signTailCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)

/-- No instruction of the signature writes `esp`, and its calls use 24 bytes of stack. -/
theorem signComb_sp : SpOk signP521Comb p521Comb.stk := ⟨NoSp.of_all (by lit_decide), by lit_decide⟩

end VG.Proof.Ecdsa.X86.P521
