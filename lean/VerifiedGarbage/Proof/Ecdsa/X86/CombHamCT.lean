module

public import VerifiedGarbage.Proof.Ecdsa.X86.CombTaint
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
public import VerifiedGarbage.Proof.Framework.X86.RelCT
public import VerifiedGarbage.Proof.Weierstrass.X86.TCombH
public import VerifiedGarbage.Proof.Weierstrass.CombForm
import VerifiedGarbage.Proof.Ecdsa.X86.GMul
import VerifiedGarbage.Proof.Ecdsa.X86.HComb
public import VerifiedGarbage.Proof.Weierstrass.X86.TCombC
import VerifiedGarbage.Proof.Weierstrass.X86.TComb

/-!
# ECDSA on x86 (32-bit): the constant time of Hamburg's comb

`[k]G` by Hamburg's signed comb (`TCombCfg.combH`, after `Cfg.hPrep`) leaks
the same for any two scalars (`gMulHam_rel`), for any curve, given the taint
checks of its pieces (`CombHamCT`: the constant and the bits of `B`, from the
working space's address; the counter's start, a comb and the rest of a round,
from the comb's taint, in which the counter, the working space and the word
holding the tables' address are public). The loops are not the taint
checker's, which loses the tables' address across the calls of the field's
functions: their invariants are the comb's own (`HLoop`, `HRounds`), which
keep that word and the counter in both runs (`combH_rel`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86
open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass VG.Impl.Weierstrass.X86
open VG.Impl.Weierstrass (CombForm)

/-- The rest of a round, after its combs (`TCombCfg.roundH`): but after round
`0`, `A = 2 A` and the counter for the next. -/
def hTail (K : TCombCfg) (nc : Nat) (f : CombForm) : Prog isa :=
  .seq (.block [Impl.Weierstrass.X86.testCounter]) <| .ite .e (.block []) <| .seq (K.dblH f) <|
  .block [.alu .sub .esi (.imm (BitVec.ofNat 32 4194304)), .alu .add .esi (.imm (BitVec.ofNat 32 nc)),
    Impl.Weierstrass.X86.testCounter]

theorem roundH_eq (K : TCombCfg) (st nc : Nat) (f : CombForm) :
    K.roundH st nc f = .seq (.loop (K.stepH st nc f) .ne) (hTail K nc f) := rfl

/-- Hamburg's comb (`Cfg.hcomb`) leaks the same in two runs from states that
hold its tables, the bits of two numbers and its form's `b3`, whose public
values agree wherever both runs are before a comb (`HPre`). -/
def HCombRel (c : Cfg) (d : CombData) : Prop :=
  ∀ (_ : CfgOk c) (_ : Law c.C) (_ : 7 ≤ d.w ∧ d.w < 9) (b : Bool) (_ : HFacts c d) {base T : Addr} {B₁ B₂ : Nat}
    {s₀ t₀ : State}, Scr s₀ base size c.dep → Scr t₀ base size c.dep →
    ModOkW c.MP' size c.C.p s₀.mem base → ModOkW c.MP' size c.C.p t₀.mem base →
    TCombFixed (c.hcombCfg d) c.C base size s₀ B₁ T (c.combWords d) →
    TCombFixed (c.hcombCfg d) c.C base size t₀ B₂ T (c.combWords d) →
    tmv c.C c.n base s₀ (c.sl EM) = Fin.ofNat c.C.p (c.combForm.b3 c.C.b) →
    tmv c.C c.n base t₀ (c.sl EM) = Fin.ofNat c.C.p (c.combForm.b3 c.C.b) →
    s₀.gpr .esi = 0 → t₀.gpr .esi = 0 →
    (∀ {j u v}, TCombH.HPre (c.hcombCfg d) base size s₀ j u → TCombH.HPre (c.hcombCfg d) base size t₀ j v →
      VG.X86.Taint.Agree (combτAt b (20 + c.dep)) u v) →
    RelCT isa (fun s t => s = s₀ ∧ t = t₀) (c.hcomb d) (fun _ _ => True)


/-- The taint checks of `combH`'s pieces: the counter's start, a comb and the
rest of a round, each from the comb's taint; and the stack the comb uses. -/
structure CombHCT (c : Cfg) (d : CombData) : Prop where
  init : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep)))
    (.block [.mov .esi (.imm (BitVec.ofNat 32 (TCombCfg.hctr (c.hamNc d.w) (2 - 1))))]) (fun _ _ => True)
  step : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep))) ((c.hcombCfg d).stepH 2 (c.hamNc d.w) c.combForm)
    (fun _ _ => True)
  tail : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep))) (hTail (c.hcombCfg d) (c.hamNc d.w) c.combForm)
    (fun _ _ => True)
  sp : SpOk ((c.hcombCfg d).combH 2 (c.hamNc d.w) c.combForm) (20 + c.dep)

/-- The taint checks of `combB`'s pieces: the counter's start, the start of a
round, a comb, the end of a round and the sum, each from the comb's taint;
and the stack the comb uses. -/
structure CombBCT (c : Cfg) (d : CombData) : Prop where
  init : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep)))
    (.block [.mov .esi (.imm (BitVec.ofNat 32 (4194304 * 2)))]) (fun _ _ => True)
  head : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep))) ((c.hcombCfg d).headB 2) (fun _ _ => True)
  step : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep))) ((c.hcombCfg d).stepB 2 (c.hamNc d.w))
    (fun _ _ => True)
  tail : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep))) (TCombCfg.tailB (c.hamNc d.w)) (fun _ _ => True)
  sum : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep))) ((c.hcombCfg d).sumB c.combForm) (fun _ _ => True)
  sp : SpOk ((c.hcombCfg d).combB 2 (c.hamNc d.w) c.combForm) (20 + c.dep)

/-- The taint checks of `combC`'s pieces, in four rounds of half the combs. -/
structure CombCCT (c : Cfg) (d : CombData) : Prop where
  init : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep)))
    (.block [.mov .esi (.imm (BitVec.ofNat 32 (4194304 * 4)))]) (fun _ _ => True)
  head : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep))) ((c.hcombCfg d).headC 4) (fun _ _ => True)
  step : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep))) ((c.hcombCfg d).stepC 4 (c.hamNc d.w / 2))
    (fun _ _ => True)
  tail : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep))) (TCombCfg.tailB (c.hamNc d.w / 2)) (fun _ _ => True)
  sum : ∀ b, RelCT isa (VG.X86.Taint.Agree (combτAt b (20 + c.dep))) ((c.hcombCfg d).sumB c.combForm) (fun _ _ => True)
  sp : SpOk ((c.hcombCfg d).combC 4 (c.hamNc d.w / 2) c.combForm) (20 + c.dep)

/-- The taint checks of a curve's Hamburg comb: its form's `b3` to `EM` and the bits of
`B`, from the working space's address; and the comb itself (`HCombRel`, from
its pieces' checks: `HCombRel.ofH`, `HCombRel.ofB`). -/
structure CombHamCT (c : Cfg) (d : CombData) : Prop where
  prep : RelCT isa (VG.X86.Taint.Agree (τr [.edi]))
    (.block (Impl.Weierstrass.X86.setConst c.n (c.sl EM) (c.mont (c.combForm.b3 c.C.b)))) (fun _ _ => True)
  hprep : RelCT isa (VG.X86.Taint.Agree (τr [.edi])) (c.hPrep d.w) (fun _ _ => True)
  comb : HCombRel c d
  /-- Hamburg's comb, not the comb of `TCombCfg.combS`. -/
  short : c.short = none := by rfl

variable {c : Cfg} {d : CombData} {scratchSecond : Bool}

/-- The public values the comb's taint checks start from: the same counter,
working space, stack and tables' address in both runs. -/
theorem combFixed_agree {base T : Addr} {s₀ t₀ s t : State} {rm : Nat}
    (wf₁ : VG.X86.Taint.Wf (combτAt scratchSecond rm) s₀) (wf₂ : VG.X86.Taint.Wf (combτAt scratchSecond rm) t₀)
    {dd : Nat} (hs : Scr s base size dd) (ht : Scr t base size dd)
    (hw₁ : s.wr = s₀.wr) (hw₂ : t.wr = t₀.wr) (hd₁ : s.gpr .edi = s₀.gpr .edi)
    (hd₂ : t.gpr .edi = t₀.gpr .edi) (he₁ : s.gpr .esp = s₀.gpr .esp) (he₂ : t.gpr .esp = t₀.gpr .esp)
    (hw : s₀.wr = t₀.wr) (he : s₀.gpr .esp = t₀.gpr .esp) (hi : s.gpr .esi = t.gpr .esi)
    (p₁ : (s.mem.readW (off base Cfg.combPtr) 32).setWidth 64 = T)
    (p₂ : (t.mem.readW (off base Cfg.combPtr) 32).setWidth 64 = T) :
    VG.X86.Taint.Agree (combτAt scratchSecond rm) s t := by
  have w₁ := combWf_keep wf₁ hw₁ hd₁ he₁
  have w₂ := combWf_keep wf₂ hw₂ hd₂ he₂
  refine combAgree w₁ w₂ (by rw [hw₁, hw₂, hw]) hi (widen32_inj (hs.edi.trans ht.edi.symm))
    (by rw [he₁, he₂, he]) ?_
  have b₁ := w₁.bases (.edi, combRegion scratchSecond, 0) (List.mem_singleton_self _)
  have b₂ := w₂.bases (.edi, combRegion scratchSecond, 0) (List.mem_singleton_self _)
  change addr (s.gpr .edi) 0 = (VG.X86.Taint.region s (combRegion scratchSecond)).base at b₁
  change addr (t.gpr .edi) 0 = (VG.X86.Taint.region t (combRegion scratchSecond)).base at b₂
  simp only [addr, BitVec.add_zero] at b₁ b₂
  have b₁' : (VG.X86.Taint.region s (combRegion scratchSecond)).base = base := b₁.symm.trans hs.edi
  have b₂' : (VG.X86.Taint.region t (combRegion scratchSecond)).base = base := b₂.symm.trans ht.edi
  simp only [VG.X86.Taint.byteAddr, b₁', b₂']
  exact widen32_inj (p₁.trans p₂.symm)

section Loops

open VG.Proof.Weierstrass.X86.TCombH

/-- A loop counted down from `n` by its `ZF`, whose body leaks the same at
every count, leaks the same. -/
theorem relCountLoop {body : Prog isa} {n : Nat} (I₁ I₂ : Nat → State → Prop)
    (hb : ∀ j, 1 ≤ j → j ≤ n → RelCT isa (fun s t => I₁ j s ∧ I₂ j t) body (fun _ _ => True))
    (h₁ : ∀ j s, 1 ≤ j → j ≤ n → I₁ j s →
      WP isa body s fun s' => I₁ (j - 1) s' ∧ s'.zf = some (decide (j - 1 = 0)))
    (h₂ : ∀ j s, 1 ≤ j → j ≤ n → I₂ j s →
      WP isa body s fun s' => I₂ (j - 1) s' ∧ s'.zf = some (decide (j - 1 = 0)))
    (hn : 1 ≤ n) :
    RelCT isa (fun s t => I₁ n s ∧ I₂ n t) (.loop body .ne) (fun s t => I₁ 0 s ∧ I₂ 0 t) := by
  refine (RelCT.loop (M := isa) (fun j s t => 1 ≤ j ∧ j ≤ n ∧ I₁ j s ∧ I₂ j t) (fun j => ?_) n).mono
    (fun _ _ h => ⟨hn, Nat.le_refl _, h.1, h.2⟩) (fun _ _ h => h)
  intro s t tr₁ tr₂ s' t' h e₁ e₂
  obtain ⟨j1, jn, i₁, i₂⟩ := h
  obtain ⟨eqtr, -, ⟨a₁, z₁⟩, ⟨a₂, z₂⟩⟩ := ((hb j j1 jn).wp
    (fun x y h => ⟨h₁ j x j1 jn h.1, h₂ j y j1 jn h.2⟩)) _ _ _ _ _ _ ⟨i₁, i₂⟩ e₁ e₂
  have ev₁ : isa.eval .ne s' = some !decide (j - 1 = 0) := by
    change s'.zf.map (!·) = _; rw [z₁]; rfl
  have ev₂ : isa.eval .ne t' = some !decide (j - 1 = 0) := by
    change t'.zf.map (!·) = _; rw [z₂]; rfl
  refine ⟨eqtr, by rw [ev₁, ev₂], fun hf => ?_, fun ht => ?_⟩
  · have hj : j - 1 = 0 := by rw [ev₁] at hf; simpa using hf
    rw [hj] at a₁ a₂
    exact ⟨a₁, a₂⟩
  · have hj : j - 1 ≠ 0 := by rw [ev₁] at ht; simpa using ht
    exact ⟨j - 1, by omega_using [j1, hj], by omega_using [hj], by omega_using [jn], a₁, a₂⟩

/-- Hamburg's comb leaks the same in two runs, given that its pieces do from
states that agree wherever both runs are before a comb (`HPre`). -/
theorem combH_rel {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {sz st nc B₁ B₂ : Nat}
    {T : Addr} {tbl : List (List (Nat × Nat))} {A : State → State → Prop}
    (hH : HLay K sz st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ t₀ : State} (hs₁ : Scr s₀ base sz (Mont.mulDepth K.F)) (hs₂ : Scr t₀ base sz (Mont.mulDepth K.F))
    (hM₁ : ModOkW K.M sz C.p s₀.mem base) (hM₂ : ModOkW K.M sz C.p t₀.mem base)
    (hF₁ : TCombFixed K C base sz s₀ B₁ T (VG.Impl.Weierstrass.tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hF₂ : TCombFixed K C base sz t₀ B₂ T (VG.Impl.Weierstrass.tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {f : CombForm} (hf : FormOk C f)
    (hb₁ : tmv C K.M.n base s₀ K.S.b3 = Fin.ofNat C.p (f.b3 C.b))
    (hb₂ : tmv C K.M.n base t₀ K.S.b3 = Fin.ofNat C.p (f.b3 C.b))
    (e₁ : s₀.gpr .esi = 0) (e₂ : t₀.gpr .esi = 0)
    (ag : ∀ {j s t}, HPre K base sz s₀ j s → HPre K base sz t₀ j t → A s t)
    (init : RelCT isa A (.block [.mov .esi (.imm (BitVec.ofNat 32 (TCombCfg.hctr nc (st - 1))))])
      (fun _ _ => True))
    (step : RelCT isa A (K.stepH st nc f) (fun _ _ => True))
    (tail : RelCT isa A (hTail K nc f) (fun _ _ => True))
    (hsp : SpOk (K.combH st nc f) (20 + Mont.mulDepth K.F)) :
    RelCT isa (fun s t => s = s₀ ∧ t = t₀) (K.combH st nc f) (fun _ _ => True) := by
  have hL := hH.lay
  have hspR : SpOk (K.roundH st nc f) (20 + Mont.mulDepth K.F) := ⟨NoSp.loop hsp.right.1, hsp.right.2⟩
  have hspR' := hspR
  rw [roundH_eq] at hspR'
  have hspS : SpOk (K.stepH st nc f) (20 + Mont.mulDepth K.F) := ⟨NoSp.loop hspR'.left.1, hspR'.left.2⟩
  have pre₀ : ∀ {s : State}, Scr s base sz (Mont.mulDepth K.F) → s.gpr .esi = 0 → HPre K base sz s 0 s := fun hs e =>
    ⟨hs, e, Keeps.refl _ _, Unch.refl _ _ _⟩
  -- The combs of round `i`, from `HLoop` at `nc` to `HLoop` at `0`.
  have inner : ∀ {i : Nat}, i < st → ∀ z₁ z₂ : Int, RelCT isa
      (fun s t => HLoop K C P base sz B₁ st nc T tbl s₀ i z₁ nc s ∧
        HLoop K C P base sz B₂ st nc T tbl t₀ i z₂ nc t)
      (.loop (K.stepH st nc f) .ne)
      (fun s t => HLoop K C P base sz B₁ st nc T tbl s₀ i z₁ 0 s ∧
        HLoop K C P base sz B₂ st nc T tbl t₀ i z₂ 0 t) := fun hi z₁ z₂ =>
    relCountLoop _ _ (fun _ _ _ => step.mono (fun _ _ h => ag h.1.pre h.2.pre) (fun _ _ h => h))
      (fun _ _ h1 h2 L => stepLoop_ok hH hC hV hpn hM₁ hF₁ hf hb₁ hspS hi h1 h2 L)
      (fun _ _ h1 h2 L => stepLoop_ok hH hC hV hpn hM₂ hF₂ hf hb₂ hspS hi h1 h2 L) hH.nc1
  -- A round, from `HRounds` at `k` to `HRounds` at `k - 1`.
  have round : ∀ k, 1 ≤ k → k ≤ st → RelCT isa
      (fun s t => HRounds K C P base sz B₁ st nc T tbl s₀ k s ∧ HRounds K C P base sz B₂ st nc T tbl t₀ k t)
      (K.roundH st nc f) (fun _ _ => True) := fun k h1 h2 => by
    rw [roundH_eq]
    refine RelCT.seq ((inner (i := k - 1) (by omega_using [h1, h2]) (2 * hHi B₁ K.w st nc k) (2 * hHi B₂ K.w st nc k)).mono (fun s t h => ?_) (fun _ _ h => h))
      (tail.mono (fun _ _ h => ag h.1.pre h.2.pre) (fun _ _ h => h))
    rw [HRounds, ite_eq_right (by omega_using [h1] : ¬ k = 0)] at h
    rw [HRounds, ite_eq_right (by omega_using [h1] : ¬ k = 0)] at h
    exact h
  have rounds := relCountLoop _ _ round
    (fun k _ h1 h2 I => roundH_ok hH hC hV hpn hM₁ hF₁ hf hb₁ hspR h1 h2 I)
    (fun k _ h1 h2 I => roundH_ok hH hC hV hpn hM₂ hF₂ hf hb₂ hspR h1 h2 I) hH.st1
  unfold TCombCfg.combH
  refine RelCT.seq ((init.mono (fun s t h => by rcases h with ⟨rfl, rfl⟩; exact ag (pre₀ hs₁ e₁) (pre₀ hs₂ e₂))
    (fun _ _ h => h)).wp (fun s t h => by
      rcases h with ⟨rfl, rfl⟩
      exact ⟨combHInit_ok (P := P) hH hs₁ hF₁, combHInit_ok (P := P) hH hs₂ hF₂⟩)) ?_
  exact rounds.mono (fun _ _ h => ⟨h.2.1, h.2.2⟩) (fun _ _ _ => trivial)

/-- Hamburg's comb with incomplete additions (`combB`) leaks the same in two
runs, given that its pieces do from states that agree wherever both runs are
before a comb (`HPre`). -/
theorem combB_rel {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {sz st nc B₁ B₂ : Nat}
    {T : Addr} {tbl : List (List (Nat × Nat))} {A : State → State → Prop}
    (hH : HLay K sz st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) (hS : HSafe C nc K.w st) (hnc2 : 2 ≤ nc) {s₀ t₀ : State}
    (hs₁ : Scr s₀ base sz (Mont.mulDepth K.F)) (hs₂ : Scr t₀ base sz (Mont.mulDepth K.F))
    (hM₁ : ModOkW K.M sz C.p s₀.mem base) (hM₂ : ModOkW K.M sz C.p t₀.mem base)
    (hF₁ : TCombFixed K C base sz s₀ B₁ T (VG.Impl.Weierstrass.tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hF₂ : TCombFixed K C base sz t₀ B₂ T (VG.Impl.Weierstrass.tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {f : CombForm}
    (hb₁ : tmv C K.M.n base s₀ K.S.b3 = Fin.ofNat C.p (f.b3 C.b))
    (hb₂ : tmv C K.M.n base t₀ K.S.b3 = Fin.ofNat C.p (f.b3 C.b))
    (e₁ : s₀.gpr .esi = 0) (e₂ : t₀.gpr .esi = 0)
    (ag : ∀ {j s t}, HPre K base sz s₀ j s → HPre K base sz t₀ j t → A s t)
    (init : RelCT isa A (.block [.mov .esi (.imm (BitVec.ofNat 32 (4194304 * st)))]) (fun _ _ => True))
    (head : RelCT isa A (K.headB st) (fun _ _ => True))
    (step : RelCT isa A (K.stepB st nc) (fun _ _ => True))
    (tail : RelCT isa A (TCombCfg.tailB nc) (fun _ _ => True))
    (sum : RelCT isa A (K.sumB f) (fun _ _ => True))
    (hsp : SpOk (K.combB st nc f) (20 + Mont.mulDepth K.F)) :
    RelCT isa (fun s t => s = s₀ ∧ t = t₀) (K.combB st nc f) (fun _ _ => True) := by
  have hspR : SpOk (K.roundB st nc) (20 + Mont.mulDepth K.F) := TCombB.spOk_ofLoop hsp.right.left
  have hspS : SpOk (K.stepB st nc) (20 + Mont.mulDepth K.F) := TCombB.spOk_ofLoop hspR.right.left
  have pre₀ : ∀ {s : State}, Scr s base sz (Mont.mulDepth K.F) → s.gpr .esi = 0 → HPre K base sz s 0 s := fun hs e =>
    ⟨hs, e, Keeps.refl _ _, Unch.refl _ _ _⟩
  -- The combs of round `i`.
  have inner : ∀ {i : Nat}, i < st → RelCT isa
      (fun s t => TCombB.BInv K C P base sz B₁ st nc T tbl s₀ i (nc - nc) s ∧
        TCombB.BInv K C P base sz B₂ st nc T tbl t₀ i (nc - nc) t)
      (.loop (K.stepB st nc) .ne)
      (fun s t => TCombB.BInv K C P base sz B₁ st nc T tbl s₀ i (nc - 0) s ∧
        TCombB.BInv K C P base sz B₂ st nc T tbl t₀ i (nc - 0) t) := fun hi =>
    relCountLoop (fun j s => TCombB.BInv K C P base sz B₁ st nc T tbl s₀ _ (nc - j) s)
      (fun j t => TCombB.BInv K C P base sz B₂ st nc T tbl t₀ _ (nc - j) t)
      (fun _ _ _ => step.mono (fun _ _ h => ag h.1.1 h.2.1) (fun _ _ h => h))
      (fun _ _ h1 h2 L => TCombB.stepJ_ok hH hC hV hpn hS hnc2 hM₁ hF₁ hspS hi h1 h2 L)
      (fun _ _ h1 h2 L => TCombB.stepJ_ok hH hC hV hpn hS hnc2 hM₂ hF₂ hspS hi h1 h2 L) hH.nc1
  -- A round.
  have round : ∀ k, 1 ≤ k → k ≤ st → RelCT isa
      (fun s t => TCombB.BRounds K C P base sz B₁ st nc T tbl s₀ k s ∧
        TCombB.BRounds K C P base sz B₂ st nc T tbl t₀ k t)
      (K.roundB st nc) (fun _ _ => True) := fun k h1 h2 => by
    unfold TCombCfg.roundB
    refine RelCT.seq ((head.mono (fun _ _ h => ag h.1.1 h.2.1) (fun _ _ h => h)).wp (fun _ _ h =>
      ⟨TCombB.headB_ok hH hC hV hS hnc2 hM₁ hF₁ hspR.left h1 h2 h.1,
        TCombB.headB_ok hH hC hV hS hnc2 hM₂ hF₂ hspR.left h1 h2 h.2⟩)) ?_
    refine RelCT.seq ((inner (i := k - 1) (by omega_using [h1, h2])).mono
      (fun _ _ h => by rw [Nat.sub_self]; exact ⟨h.2.1, h.2.2⟩) (fun _ _ h => h)) ?_
    exact tail.mono (fun _ _ h => ag h.1.1 h.2.1) (fun _ _ h => h)
  have rounds := relCountLoop _ _ round
    (fun k _ h1 h2 I => TCombB.roundB_ok hH hC hV hpn hS hnc2 hM₁ hF₁ hspR h1 h2 I)
    (fun k _ h1 h2 I => TCombB.roundB_ok hH hC hV hpn hS hnc2 hM₂ hF₂ hspR h1 h2 I) hH.st1
  unfold TCombCfg.combB
  refine RelCT.seq ((init.mono (fun s t h => by rcases h with ⟨rfl, rfl⟩; exact ag (pre₀ hs₁ e₁) (pre₀ hs₂ e₂))
    (fun _ _ h => h)).wp (fun s t h => by
      rcases h with ⟨rfl, rfl⟩
      exact ⟨TCombB.combBInit_ok (P := P) (nc := nc) hs₁ hF₁, TCombB.combBInit_ok (P := P) (nc := nc) hs₂ hF₂⟩)) ?_
  exact RelCT.seq (rounds.mono (fun _ _ h => ⟨h.2.1, h.2.2⟩) (fun _ _ h => h))
    (sum.mono (fun _ _ h => ag h.1.1 h.2.1) (fun _ _ _ => trivial))

/-- Hamburg's comb with the top combs undoubled (`combC`) leaks the same in two
runs, given that its pieces do from states that agree wherever both runs are
before a comb (`HPre`). -/
theorem combC_rel {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {sz st nc B₁ B₂ : Nat}
    {T : Addr} {tbl S : List (List (Nat × Nat))} {A : State → State → Prop}
    (hH : HLay K sz st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) (hS : HSafe C nc K.w st) (hnc2 : 2 ≤ nc) (hS4 : HambS C P nc K.w st S)
    {s₀ t₀ : State}
    (hs₁ : Scr s₀ base sz (Mont.mulDepth K.F)) (hs₂ : Scr t₀ base sz (Mont.mulDepth K.F))
    (hM₁ : ModOkW K.M sz C.p s₀.mem base) (hM₂ : ModOkW K.M sz C.p t₀.mem base)
    (hF₁ : TCombFixed K C base sz s₀ B₁ T (VG.Impl.Weierstrass.tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl ++ S)))
    (hF₂ : TCombFixed K C base sz t₀ B₂ T (VG.Impl.Weierstrass.tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl ++ S)))
    {f : CombForm}
    (hb₁ : tmv C K.M.n base s₀ K.S.b3 = Fin.ofNat C.p (f.b3 C.b))
    (hb₂ : tmv C K.M.n base t₀ K.S.b3 = Fin.ofNat C.p (f.b3 C.b))
    (e₁ : s₀.gpr .esi = 0) (e₂ : t₀.gpr .esi = 0)
    (ag : ∀ {j s t}, HPre K base sz s₀ j s → HPre K base sz t₀ j t → A s t)
    (init : RelCT isa A (.block [.mov .esi (.imm (BitVec.ofNat 32 (4194304 * st)))]) (fun _ _ => True))
    (head : RelCT isa A (K.headC st) (fun _ _ => True))
    (step : RelCT isa A (K.stepC st nc) (fun _ _ => True))
    (tail : RelCT isa A (TCombCfg.tailB nc) (fun _ _ => True))
    (sum : RelCT isa A (K.sumB f) (fun _ _ => True))
    (hsp : SpOk (K.combC st nc f) (20 + Mont.mulDepth K.F)) :
    RelCT isa (fun s t => s = s₀ ∧ t = t₀) (K.combC st nc f) (fun _ _ => True) := by
  have hspR : SpOk (K.roundC st nc) (20 + Mont.mulDepth K.F) := TCombB.spOk_ofLoop hsp.right.left
  have hspS : SpOk (K.stepC st nc) (20 + Mont.mulDepth K.F) := TCombB.spOk_ofLoop hspR.right.left
  have pre₀ : ∀ {s : State}, Scr s base sz (Mont.mulDepth K.F) → s.gpr .esi = 0 → HPre K base sz s 0 s := fun hs e =>
    ⟨hs, e, Keeps.refl _ _, Unch.refl _ _ _⟩
  -- The combs of round `i`.
  have inner : ∀ {i : Nat}, i < st → RelCT isa
      (fun s t => TCombC.CInv K C P base sz B₁ st nc T tbl S s₀ i (nc - nc) s ∧
        TCombC.CInv K C P base sz B₂ st nc T tbl S t₀ i (nc - nc) t)
      (.loop (K.stepC st nc) .ne)
      (fun s t => TCombC.CInv K C P base sz B₁ st nc T tbl S s₀ i (nc - 0) s ∧
        TCombC.CInv K C P base sz B₂ st nc T tbl S t₀ i (nc - 0) t) := fun hi =>
    relCountLoop (fun j s => TCombC.CInv K C P base sz B₁ st nc T tbl S s₀ _ (nc - j) s)
      (fun j t => TCombC.CInv K C P base sz B₂ st nc T tbl S t₀ _ (nc - j) t)
      (fun _ _ _ => step.mono (fun _ _ h => ag h.1.1 h.2.1) (fun _ _ h => h))
      (fun _ _ h1 h2 L => TCombC.stepJC_ok hH hC hV hpn hS hnc2 hM₁ hS4 hF₁ hspS hi h1 h2 L)
      (fun _ _ h1 h2 L => TCombC.stepJC_ok hH hC hV hpn hS hnc2 hM₂ hS4 hF₂ hspS hi h1 h2 L) hH.nc1
  -- A round.
  have round : ∀ k, 1 ≤ k → k ≤ st → RelCT isa
      (fun s t => TCombC.CRounds K C P base sz B₁ st nc T tbl S s₀ k s ∧
        TCombC.CRounds K C P base sz B₂ st nc T tbl S t₀ k t)
      (K.roundC st nc) (fun _ _ => True) := fun k h1 h2 => by
    unfold TCombCfg.roundC
    refine RelCT.seq ((head.mono (fun _ _ h => ag h.1.1 h.2.1) (fun _ _ h => h)).wp (fun _ _ h =>
      ⟨TCombC.headC_ok hH hC hV hS hnc2 hM₁ hF₁ hspR.left h1 h2 h.1,
        TCombC.headC_ok hH hC hV hS hnc2 hM₂ hF₂ hspR.left h1 h2 h.2⟩)) ?_
    refine RelCT.seq ((inner (i := k - 1) (by omega_using [h1, h2])).mono
      (fun _ _ h => by rw [Nat.sub_self]; exact ⟨h.2.1, h.2.2⟩) (fun _ _ h => h)) ?_
    exact tail.mono (fun _ _ h => ag h.1.1 h.2.1) (fun _ _ h => h)
  have rounds := relCountLoop _ _ round
    (fun k _ h1 h2 I => TCombC.roundC_ok hH hC hV hpn hS hnc2 hM₁ hS4 hF₁ hspR h1 h2 I)
    (fun k _ h1 h2 I => TCombC.roundC_ok hH hC hV hpn hS hnc2 hM₂ hS4 hF₂ hspR h1 h2 I) hH.st1
  unfold TCombCfg.combC
  refine RelCT.seq ((init.mono (fun s t h => by rcases h with ⟨rfl, rfl⟩; exact ag (pre₀ hs₁ e₁) (pre₀ hs₂ e₂))
    (fun _ _ h => h)).wp (fun s t h => by
      rcases h with ⟨rfl, rfl⟩
      exact ⟨TCombC.combCInit_ok (P := P) (nc := nc) hs₁ hF₁, TCombC.combCInit_ok (P := P) (nc := nc) hs₂ hF₂⟩)) ?_
  exact RelCT.seq (rounds.mono (fun _ _ h => ⟨h.2.1, h.2.2⟩) (fun _ _ h => h))
    (sum.mono (fun _ _ h => ag h.1.1 h.2.1) (fun _ _ _ => trivial))

end Loops

section

open VG.Proof.Weierstrass.X86.TCombH

/-- `HCombRel` from the taint checks of `combH`'s pieces, for a curve whose
`a` is not `-3`. -/
theorem HCombRel.ofH (h4 : c.hc4 = false) (hm : c.combForm = .m3 → False) (ct : CombHCT c d) :
    HCombRel c d := by
  intro hc hC hw b hHF base T B₁ B₂ s₀ t₀ X₁ X₂ N₁ N₂ G₁ G₂ Q₁ Q₂ i₁ i₂ ag
  rw [HFacts, h4] at hHF
  obtain ⟨⟨P, hP⟩, _⟩ := hHF
  have e : c.hcomb d = (c.hcombCfg d).combH 2 (c.hamNc d.w) c.combForm := by
    unfold Cfg.hcomb; rw [h4, ite_eq_right (by decide : ¬ (false = true))]; split
    · rename_i h; exact absurd h hm
    · rfl
  rw [e]
  have hV : TCombH.HVals (c.hcombCfg d) c.C P 2 (c.hamNc d.w) d.tbl :=
    { hamb := hP
      unit := unitMod_pow_two hc.p_odd _
      one_lt := mont_lt hc 1
      one := by
        show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
        rw [toM_cmont hc]; rfl
      fn := hc.fp }
  exact combH_rel (hcombHLay hc hw) hC hV hc.p_lt X₁ X₂ N₁ N₂ G₁ G₂ (formOk_ofA c.C) Q₁ Q₂ i₁ i₂ ag
    (ct.init b) (ct.step b) (ct.tail b) ct.sp

/-- `HCombRel` from the taint checks of `combB`'s pieces, for a curve whose
`a` is `-3`. -/
theorem HCombRel.ofB (h4 : c.hc4 = false) (hm : c.combForm = .m3) (ct : CombBCT c d) : HCombRel c d := by
  intro hc hC hw b hHF base T B₁ B₂ s₀ t₀ X₁ X₂ N₁ N₂ G₁ G₂ Q₁ Q₂ i₁ i₂ ag
  rw [HFacts, h4] at hHF
  obtain ⟨⟨P, hP⟩, hS⟩ := hHF
  have e : c.hcomb d = (c.hcombCfg d).combB 2 (c.hamNc d.w) c.combForm := by
    unfold Cfg.hcomb; rw [h4, ite_eq_right (by decide : ¬ (false = true))]; split
    · rfl
    · rename_i h; exact absurd hm h
  rw [e]
  obtain ⟨hS', hnc2⟩ := hS hm
  have hV : TCombH.HVals (c.hcombCfg d) c.C P 2 (c.hamNc d.w) d.tbl :=
    { hamb := hP
      unit := unitMod_pow_two hc.p_odd _
      one_lt := mont_lt hc 1
      one := by
        show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
        rw [toM_cmont hc]; rfl
      fn := hc.fp }
  exact combB_rel (hcombHLay hc hw) hC hV hc.p_lt hS' hnc2 X₁ X₂ N₁ N₂ G₁ G₂ Q₁ Q₂ i₁ i₂ ag
    (ct.init b) (ct.head b) (ct.step b) (ct.tail b) (ct.sum b) ct.sp


/-- `HCombRel` from the taint checks of `combC`'s pieces, for a curve whose
comb runs in four rounds (`hc4`). -/
theorem HCombRel.ofC (h4 : c.hc4 = true) (ct : CombCCT c d) : HCombRel c d := by
  intro hc hC hw b hHF base T B₁ B₂ s₀ t₀ X₁ X₂ N₁ N₂ G₁ G₂ Q₁ Q₂ i₁ i₂ ag
  rw [HFacts, h4] at hHF
  obtain ⟨P, tbl, S, et, hP, hS4, _, hS', hnc2, hev⟩ := hHF
  have e : c.hcomb d = (c.hcombCfg d).combC 4 (c.hamNc d.w / 2) c.combForm := by
    unfold Cfg.hcomb; rw [h4]; rfl
  rw [e]
  have hV : TCombH.HVals (c.hcombCfg d) c.C P 4 (c.hamNc d.w / 2) tbl :=
    { hamb := hP
      unit := unitMod_pow_two hc.p_odd _
      one_lt := mont_lt hc 1
      one := by
        show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
        rw [toM_cmont hc]; rfl
      fn := hc.fp }
  have hW : c.combWords d = VG.Impl.Weierstrass.tcombWords (c.hcombCfg d).M.n (2 ^ (64 * (c.hcombCfg d).M.n))
      c.C.p (tbl ++ S) := by rw [← et]; rfl
  rw [hW] at G₁ G₂
  exact combC_rel (hLay4 (hcombHLay hc hw) hev hnc2) hC hV hc.p_lt hS' hnc2 hS4 X₁ X₂ N₁ N₂ G₁ G₂ Q₁ Q₂ i₁ i₂ ag
    (ct.init b) (ct.head b) (ct.step b) (ct.tail b) (ct.sum b) ct.sp

end

/-- `[k]G` by Hamburg's comb is constant time for two arbitrary scalars when
its working space's and tables' addresses agree. -/
theorem gMulHam_rel (hc : CfgOk c) (hC : Law c.C) (hT : CombTbls c) (hcd : c.comb = some d)
    (hd : CombOk c d) (hh : d.ham = true) (ct : CombHamCT c d) : GMulRelB c d scratchSecond := by
  intro base g₁ g₂ s₀ t₀ k₁ k₂ hs₁ hs₂ F₁ F₂ hk₁ hk₂ hb₁ hb₂ hTM₁ hTM₂ hout hap₁ hap₂ hsp₁ hsp₂ hg wf₁
    wf₂ hw he
  obtain ⟨hw7, hHF⟩ := ((hT d hcd).2 hh).1 ct.short
  have h7 := hc.n10
  unfold Cfg.combBody
  rw [ite_eq_left hh]
  simp only [ct.short]
  have hout₂ : ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs base ((g₂ .eax).setWidth 64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) := by
    rw [← hg]; exact hout
  have hedi : ∀ {x y : State}, Scr x base size c.dep → Scr y base size c.dep →
      VG.X86.Taint.Agree (τr [.edi]) x y := fun hx hy =>
    agree_regs fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact widen32_inj (hx.edi.trans hy.edi.symm)
  have prep := ct.prep.mono (P' := fun s t => s = s₀ ∧ t = t₀)
    (fun s t h => by rcases h with ⟨rfl, rfl⟩; exact hedi hs₁ hs₂) (fun _ _ _ => trivial)
  have prep' := prep.wp (fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩
    exact ⟨combPrepare_ok hc hcd (c.combForm.b3 c.C.b) hs₁ F₁ hk₁ hb₁ hTM₁ hout hap₁ hsp₁,
      combPrepare_ok hc hcd (c.combForm.b3 c.C.b) hs₂ F₂ hk₂ hb₂ hTM₂ hout₂ hap₂ hsp₂⟩)
  refine prep'.seq ?_
  intro s t tr₁ tr₂ s' t' h e₁ e₂
  obtain ⟨_, ⟨K₁, S₁, M₁, T₁, -, b₁⟩, ⟨K₂, S₂, M₂, T₂, -, b₂⟩⟩ := h
  rw [← hg] at T₂
  have hsh : c.combShort = true → 8 * c.C.len + 2 * d.w ≤ 64 * c.n + 1 := fun h => (hd.shortOf hcd h).1
  have hr : c.combRed = true → c.n ≤ 8 := fun h => (hd.redOf hcd h).1
  have hp := ct.hprep.mono (P' := fun x y => x = s ∧ y = t)
    (fun x y h => by rcases h with ⟨rfl, rfl⟩; exact hedi S₁ S₂) (fun _ _ _ => trivial)
  have hp' := hp.wp (fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hPrep_ok hc hd.w hsh hr S₁ hk₁ T₁.bits, hPrep_ok hc hd.w hsh hr S₂ hk₂ T₂.bits⟩)
  refine (hp'.seq (Q := fun _ _ => True) ?_) _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂
  intro x y tr₁' tr₂' x' y' h f₁ f₂
  obtain ⟨_, ⟨B₁, L₁, U₁, i₁⟩, ⟨B₂, L₂, U₂, i₂⟩⟩ := h
  have hBl : ∀ {k : Nat}, (hKv c k + c.hC0 (c.hamN d.w)) % 2 ^ c.hamN d.w < 2 ^ c.hamN d.w :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  have hB : ∀ {u : State} {k : Nat}, (∀ t < c.hamN d.w, u.mem (off base (c.hamBits d.w + t)) =
      if (hKv c k + c.hC0 (c.hamN d.w)).testBit t then 1 else 0) →
      ∀ t < c.hamN d.w, u.mem (off base (c.hamBits d.w + t)) =
        if ((hKv c k + c.hC0 (c.hamN d.w)) % 2 ^ c.hamN d.w).testBit t then 1 else 0 := fun h t ht => by
    rw [h t ht, Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and]
  have H₁ := hFixed hc S₁ T₁ U₁ L₁ (hB B₁) hBl
  have H₂ := hFixed hc S₂ T₂ U₂ L₂ (hB B₂) hBl
  have X₁ := S₁.of_keeps L₁ (by decide)
  have X₂ := S₂.of_keeps L₂ (by decide)
  have hn₁ := S₁.nowrap
  have hn₂ := S₂.nowrap
  have MM : ∀ {u v : State}, Scr u base size c.dep → ModOkW c.MP' size c.C.p u.mem base →
      Unch base (hPrepW c) u.mem v.mem → ModOkW c.MP' size c.C.p v.mem base := fun hu M U =>
    M.unch U (apart_hPrepW hc (i := MP) (by decide))
      (by have := sl_le c h7 (i := MP) (by decide); have := hu.nowrap; omega_arith)
  have BB : ∀ {u v : State}, Scr u base size c.dep → sv c base u EM = c.mont (c.combForm.b3 c.C.b) →
      Unch base (hPrepW c) u.mem v.mem →
      tmv c.C c.n base v ((c.hcombCfg d).S.b3) = Fin.ofNat c.C.p (c.combForm.b3 c.C.b) := fun {_ v} hu e U => by
    show toM c.C.p (2 ^ (64 * c.n)) (wordsVal v.mem base (c.sl EM) c.n) = _
    rw [U.wordsVal (apart_hPrepW hc (i := EM) (by decide))
      (by have := sl_le c h7 (i := EM) (by decide); have := hu.nowrap; omega_arith)]
    show toM c.C.p (2 ^ (64 * c.n)) (sv c base _ EM) = _
    rw [e]; exact toM_cmont hc _
  have hL := hcombLay hc (d := d) hd.w
  have hH := hcombHLay hc ⟨hw7, hd.w.2⟩
  have G₁ : TCombFixed (c.hcombCfg d) c.C base size x _ _
      (VG.Impl.Weierstrass.tcombWords (c.hcombCfg d).M.n (2 ^ (64 * (c.hcombCfg d).M.n)) c.C.p d.tbl) := H₁
  have G₂ : TCombFixed (c.hcombCfg d) c.C base size y _ _
      (VG.Impl.Weierstrass.tcombWords (c.hcombCfg d).M.n (2 ^ (64 * (c.hcombCfg d).M.n)) c.C.p d.tbl) := H₂
  have N₁ := MM S₁ M₁ U₁
  have N₂ := MM S₂ M₂ U₂
  have hpn : c.C.p < 2 ^ (64 * (c.hcombCfg d).M.n) := hc.p_lt
  have Q₁ := BB S₁ b₁ U₁
  have Q₂ := BB S₂ b₂ U₂
  have ag : ∀ {j : Nat} {u v : State}, TCombH.HPre (c.hcombCfg d) base size x j u →
      TCombH.HPre (c.hcombCfg d) base size y j v → VG.X86.Taint.Agree (combτAt scratchSecond (20 + c.dep)) u v := by
    intro j u v I₁ I₂
    have p₁ := I₁.tsym hL G₁
    have p₂ := I₂.tsym hL G₂
    have w₁ : u.wr = s₀.wr := by rw [I₁.keep.2.2, L₁.2.2, K₁.2.2]
    have w₂ : v.wr = t₀.wr := by rw [I₂.keep.2.2, L₂.2.2, K₂.2.2]
    have nd : Reg.edi ∉ powClob := by decide
    have ne : Reg.esp ∉ powClob := by decide
    have nd' : Reg.edi ∉ [Reg.eax, .ebx, .ecx, .edx, .esi] := by decide
    have ne' : Reg.esp ∉ [Reg.eax, .ebx, .ecx, .edx, .esi] := by decide
    have nd'' : Reg.edi ∉ [Reg.eax] := by decide
    have ne'' : Reg.esp ∉ [Reg.eax] := by decide
    have d₁ : u.gpr .edi = s₀.gpr .edi := by rw [I₁.keep.1 _ nd, L₁.1 _ nd', K₁.1 _ nd'']
    have d₂ : v.gpr .edi = t₀.gpr .edi := by rw [I₂.keep.1 _ nd, L₂.1 _ nd', K₂.1 _ nd'']
    have q₁ : u.gpr .esp = s₀.gpr .esp := by rw [I₁.keep.1 _ ne, L₁.1 _ ne', K₁.1 _ ne'']
    have q₂ : v.gpr .esp = t₀.gpr .esp := by rw [I₂.keep.1 _ ne, L₂.1 _ ne', K₂.1 _ ne'']
    exact combFixed_agree wf₁ wf₂ I₁.scr I₂.scr w₁ w₂ d₁ d₂ q₁ q₂ hw he (I₁.esi.trans I₂.esi.symm) p₁ p₂
  exact (ct.comb hc hC ⟨hw7, hd.w.2⟩ scratchSecond hHF X₁ X₂ N₁ N₂ G₁ G₂ Q₁ Q₂ i₁ i₂ ag) _ _ _ _ _ _
    ⟨rfl, rfl⟩ f₁ f₂

end VG.Proof.Ecdsa.X86
