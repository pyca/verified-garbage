module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Tree
public import VerifiedGarbage.Proof.Fe48.X86_64.LinLoop
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Loop

/-!
# The P-384 comb step's code computes its statements

The program of slots made from the comb step's statements (`slotProg`, `Impl/Fe48/X86_64/P384Tree.lean`) is checked
step by step against them (`progOk`): each slot is labelled with the variable it holds, and each step's operands are
the slots of its statement's variables. Then the slots hold what `run` gives those variables (`prog_run`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Tree

open VG.Impl.Fe48.X86_64.P384Tree
open VG.Proof.Fe48.X86_64 (LTm PStep SumC pCode pVals evSF vals_mul vals_sqr)

/-! ## The program of slots -/

open VG.Impl.Fe48.X86_64 in
/-- A step of the generated program, as a step of `LinLoop`. -/
def toL (t : SlotProg.Tm) : LTm := ⟨t.i, t.j, t.c, t.s⟩

open VG.Impl.Fe48.X86_64 in
def toP : SlotProg.Step → PStep
  | .mul a b o => .mul a b o
  | .sqr a o => .sqr a o
  | .sum c => .sum ⟨c.ins, c.out, c.r, c.spec.map (·.map toL), c.is, c.ub⟩

open VG.Impl.Fe48.X86_64 in
theorem toP_code (al pS : Nat) (sq ml : List VG.X86_64.Instr) (s : SlotProg.Step) :
    (toP s).code al pS sq ml = s.code al pS sq ml := by
  cases s <;> rfl

open VG.Impl.Fe48.X86_64 in
theorem progCode_eq (al pS : Nat) (sq ml : List VG.X86_64.Instr) :
    ∀ l : List SlotProg.Step, pCode al pS sq ml (l.map toP) = SlotProg.progCode al pS sq ml l
  | [] => rfl
  | [s] => toP_code al pS sq ml s
  | s :: s' :: l => by
    have ih := progCode_eq al pS sq ml (s' :: l)
    simp only [List.map_cons] at ih ⊢
    rw [pCode, ih, toP_code]
    · rfl
    · exact List.cons_ne_nil _ _

/-! ## The check of the program against the statements -/

/-- A statement reads lanes below four of variables below `n`. -/
def stReads (n : Nat) : CSt → Bool
  | .lanes _ ls => ls.all fun l => l.all fun t => decide (t.1 < n) && decide (t.2.1 < 4)
  | .mul _ a b => decide (a < n) && decide (b < n)
  | .sqr _ a => decide (a < n)

/-- A lane's terms over the inputs of a sum are the statement's terms, over the variables that `L` labels its input
slots with. -/
def tmsOk (L : List (Option Nat)) (ins : List Nat) : List LTm → Sc → Bool
  | [], [] => true
  | a :: l, (v, j, c) :: l' => decide (a.i < ins.length) && L.getD (ins.getD a.i 0) none == some v && a.j == j &&
      a.c == c.natAbs && a.s == decide (c < 0) && tmsOk L ins l l'
  | _, _ => false

/-- A step computes statement `st`, the `n`th variable, from the variables that label its slots. -/
def stepOk (n : Nat) (L : List (Option Nat)) (st : CSt) (c : PStep) : Bool :=
  st.d == n && stReads n st && match st, c with
  | .mul _ a b, .mul sa sb o => L.getD sa none == some a && L.getD sb none == some b && decide (o < L.length)
  | .sqr _ a, .sqr sa o => L.getD sa none == some a && decide (o < L.length)
  | .lanes _ ls, .sum c => decide (c.out < L.length) && (List.range 4).all fun k => tmsOk L c.ins (c.spec.getD k []) (ls.getD k [])
  | _, _ => false

/-- The labels after the program. -/
def labAfter : List (Option Nat) → List CSt → List PStep → List (Option Nat)
  | L, st :: bs, c :: cs => labAfter (L.set c.out (some st.d)) bs cs
  | L, _, _ => L

/-- Each step computes its statement (earliest first), the first the `n`th variable. -/
def progOk : Nat → List (Option Nat) → List CSt → List PStep → Bool
  | _, _, [], [] => true
  | n, L, st :: bs, c :: cs => stepOk n L st c && progOk (n + 1) (L.set c.out (some st.d)) bs cs
  | _, _, _, _ => false

section
variable {m : Nat} [NeZero m]

/-- The slots labelled hold their variables' values after the statements `l`, variables before `n`. -/
def Inv (E₀ : Nat → Nat → Fin m) (n : Nat) (l : List CSt) (L : List (Option Nat)) (x : Nat → Nat → Fin m) : Prop :=
  ∀ q v, L.getD q none = some v → v < n ∧ ∀ k < 4, x q k = run E₀ l v k

theorem getD_set_opt {L : List (Option Nat)} {o : Nat} (ho : o < L.length) (y : Option Nat) (q : Nat) :
    (L.set o y).getD q none = if q = o then y else L.getD q none := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases e : q = o
  · subst e; rw [ite_eq_left rfl, ite_eq_left ho, ite_eq_left rfl]; rfl
  · rw [ite_eq_right (Ne.symm e), ite_eq_right e]

theorem evSF_tms (E : Nat → Nat → Fin m) (L : List (Option Nat)) (ins : List Nat) (x : Nat → Nat → Fin m)
    (hx : ∀ q v, L.getD q none = some v → ∀ k < 4, x q k = E v k) :
    ∀ (a : List LTm) (b : Sc), tmsOk L ins a b = true → (∀ t ∈ b, t.2.1 < 4) →
      evSF (fun i jj => x (ins.getD i 0) jj) a = scV E b
  | [], [], _, _ => rfl
  | t :: a, (v, j, c) :: b, h, hb => by
    simp only [tmsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨-, hv⟩, hj⟩, hc⟩, hs⟩, h⟩ := h
    have hj4 : j < 4 := hb (v, j, c) List.mem_cons_self
    simp only [evSF, scV, icf, evSF_tms E L ins x hx a b h fun t ht => hb t (List.mem_cons_of_mem _ ht), hs, hc,
      hj, hx _ _ hv j hj4]
    cases decide (c < 0) <;> simp only [Bool.cond_false, Bool.cond_true] <;> grind
  | [], _ :: _, h, _ => by simp [tmsOk] at h
  | _ :: _, [], h, _ => by simp [tmsOk] at h

theorem step_inv (E₀ : Nat → Nat → Fin m) {n : Nat} {l : List CSt} {L : List (Option Nat)} {x : Nat → Nat → Fin m}
    (hI : Inv E₀ n l L x) {st : CSt} {c : PStep} (h : stepOk n L st c = true) :
    Inv E₀ (n + 1) (st :: l) (L.set c.out (some st.d)) (c.vals x) := by
  simp only [stepOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hd, hr⟩, h⟩ := h
  have hrun : ∀ v < n, ∀ k, run E₀ (st :: l) v k = run E₀ l v k := fun v hv k => by
    simp only [run]; rw [ite_eq_right (by omega)]
  have hnew : ∀ k, run E₀ (st :: l) st.d k = stVal (run E₀ l) st k := fun k => by simp only [run, ↓reduceIte]
  have hout : c.out < L.length := by
    cases st <;> cases c <;> simp_all [PStep.out]
  intro q v hq
  rw [getD_set_opt hout] at hq
  by_cases e : q = c.out
  · rw [ite_eq_left e] at hq
    cases hq
    refine ⟨by omega, fun k hk => ?_⟩
    rw [hnew k]
    subst e
    cases st with
    | mul d a b =>
      cases c with
      | mul sa sb o =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨ha, hb⟩, -⟩ := h
        simp only [PStep.out] at *
        rw [vals_mul _ _ _ _ _ hk, ite_eq_left rfl, (hI _ _ ha).2 k hk, (hI _ _ hb).2 k hk]; rfl
      | _ => simp at h
    | sqr d a =>
      cases c with
      | sqr sa o =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨ha, -⟩ := h
        simp only [PStep.out] at *
        rw [vals_sqr _ _ _ _ hk, ite_eq_left rfl, (hI _ _ ha).2 k hk]; rfl
      | _ => simp at h
    | lanes d ls =>
      cases c with
      | sum c =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
        simp only [PStep.out, PStep.vals, SumC.vals, stVal]
        simp only [stReads, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
        refine evSF_tms _ L c.ins x (fun q v hq k hk => (hI q v hq).2 k hk) _ _ (h.2 k hk) fun t ht => ?_
        rw [List.getD_eq_getElem?_getD] at ht
        cases e' : ls[k]? with
        | none => rw [e'] at ht; exact absurd ht List.not_mem_nil
        | some l' => rw [e', Option.getD_some] at ht; exact (hr l' (List.mem_of_getElem? e') t ht).2
      | _ => simp at h
  · rw [ite_eq_right e] at hq
    obtain ⟨hv, hx⟩ := hI q v hq
    refine ⟨by omega, fun k hk => ?_⟩
    rw [hrun v hv k, ← hx k hk]
    cases c with
    | mul a b o => simp only [PStep.out] at e; rw [vals_mul _ _ _ _ _ hk, ite_eq_right e]
    | sqr a o => simp only [PStep.out] at e; rw [vals_sqr _ _ _ _ hk, ite_eq_right e]
    | sum c => simp only [PStep.vals, SumC.vals, PStep.out] at e ⊢; rw [ite_eq_right e]

/-- After a checked program, the slots labelled hold their variables' values. -/
theorem prog_run (E₀ : Nat → Nat → Fin m) :
    ∀ (bs : List CSt) (cs : List PStep) {n : Nat} {l : List CSt} {L : List (Option Nat)} {x : Nat → Nat → Fin m},
    progOk n L bs cs = true → Inv E₀ n l L x → Inv E₀ (n + bs.length) (bs.reverse ++ l) (labAfter L bs cs) (pVals x cs)
  | [], [], _, _, _, _, _, hI => by simpa [labAfter, VG.Proof.Fe48.X86_64.pVals] using hI
  | st :: bs, c :: cs, n, l, L, x, h, hI => by
    simp only [progOk, Bool.and_eq_true] at h
    have := prog_run E₀ bs cs h.2 (step_inv E₀ hI h.1)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons, labAfter,
      VG.Proof.Fe48.X86_64.pVals] at this ⊢
    rwa [show n + (bs.length + 1) = n + 1 + bs.length by omega]
  | [], _ :: _, _, _, _, _, h, _ => by simp [progOk] at h
  | _ :: _, [], _, _, _, _, h, _ => by simp [progOk] at h

end

/-- The labels before the program: input `v` in slot `v`, the other slots unlabelled. -/
def inLabs (nin S : Nat) : List (Option Nat) := (List.range S).map fun q => if q < nin then some q else none

/-- The comb step's program, as steps of `LinLoop`. -/
def stepsC : List PStep := slotProg.1.map toP

/-- What the kernel checks of the comb step's program. -/
def combChk : Bool :=
  progOk 32 (inLabs 32 slotProg.2.1) prog.1.reverse stepsC &&
    (labAfter (inLabs 32 slotProg.2.1) prog.1.reverse stepsC).getD slotProg.2.2 none == some prog.2

/-! ## The code of the comb step -/

open VG VG.X86_64 VG.Proof.Fe48.X86_64 VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384
open VG.Spec.P384 (p)

/-- The working space of the comb step: its 39 slots from place 135, after the products' own space. -/
def parC : VG.Proof.P256.X86_64.Ifma.Par := { P384.par with zs := [(3264, 32)], win := 13280 }

theorem fldC : FldOk parC p 8 [(3264, 32)] carI car2I sqrI mulI :=
  ⟨by decide, by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem slotsC : SlotsOk parC 8 135 39 [(3264, 32)] := ⟨by decide, by decide, by decide, by decide⟩

/-- The slots before the comb step: the 32 inputs, of bounds one. -/
def U0 : List (Option (List Nat)) := List.replicate 32 (some [1, 1, 1, 1]) ++ List.replicate 7 none

/-- The checks of the comb step's program, by the kernel. -/
theorem combOkC : (combChk = true ∧ slotProg.2 = (39, 35)) ∧ decide (POk parC 8 39 [(3264, 32)] U0 stepsC) = true := by
  decide +kernel

theorem prodsC : Prods parC p 8 8 [(3264, 32)] (carI ++ sqrI) (car2I ++ mulI) := fldC.prods

theorem progCode_stepsC : pCode 0 135 (carI ++ sqrI) (car2I ++ mulI) stepsC =
    SlotProg.progCode 0 135 (carI ++ sqrI) (car2I ++ mulI) slotProg.1 := progCode_eq _ _ _ _ _

/-- The comb step's code: what each slot holds after it. -/
theorem comb_code {s₀ t : State}
    (hcs : ∀ o < 39, ∀ i < parC.cst.length, Mem.Sep (s₀.gpr parC.cb + BitVec.ofNat 64 (8 * i)) 8
      (s₀.gpr .rdi + BitVec.ofNat 64 (poff parC.al (135 + 8 * o))) (32 * 8))
    (x : Nat → Nat → Fin p) (h : PInv parC 8 135 pClob s₀ t U0 x) :
    WP isa (SlotProg.progCode 0 135 (carI ++ sqrI) (car2I ++ mulI) slotProg.1) t fun t' =>
      PInv parC 8 135 pClob s₀ t' (pSlots U0 stepsC) (pVals x stepsC) := by
  rw [← progCode_stepsC]
  have key : ∀ l, decide (POk parC 8 39 [(3264, 32)] U0 l) = true →
      WP isa (pCode parC.al 135 (carI ++ sqrI) (car2I ++ mulI) l) t fun t' =>
        PInv parC 8 135 pClob s₀ t' (pSlots U0 l) (pVals x l) := fun l hd =>
    pprog_ok prodsC (by decide) rfl slotsC (fun _ => rfl) (by decide) hcs l (of_decide_eq_true hd) (by decide) h
  exact key stepsC combOkC.2

/-- After the comb step, its result slot holds the comb's sum, from the inputs in the first 32 slots. -/
theorem comb_val {m : Nat} [NeZero m] (E₀ : Nat → Nat → Fin m) (x : Nat → Nat → Fin m)
    (hx : ∀ v < 32, ∀ k < 4, x v k = E₀ v k) :
    ∀ k < 3, pVals x stepsC 35 k = (CV.fin E₀).getD k 0 := by
  obtain ⟨hchk, hsp⟩ := combOkC.1
  simp only [combChk, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨hp, hl⟩ := hchk
  have h0 : Inv E₀ 32 [] (inLabs 32 slotProg.2.1) x := by
    intro q v hq
    simp only [inLabs, List.getD_eq_getElem?_getD, List.getElem?_map] at hq
    by_cases hq' : q < slotProg.2.1
    · rw [List.getElem?_range hq', Option.map_some, Option.getD_some] at hq
      by_cases e : q < 32
      · rw [ite_eq_left e] at hq; cases hq; exact ⟨e, fun k hk => hx q e k hk⟩
      · rw [ite_eq_right e] at hq; cases hq
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hq')] at hq; cases hq
  have hI := prog_run E₀ _ _ hp h0
  have hl' : (labAfter (inLabs 32 slotProg.2.1) prog.1.reverse stepsC).getD 35 none = some prog.2 := by
    rw [show (35 : Nat) = slotProg.2.2 by rw [hsp]]; exact hl
  obtain ⟨-, hv⟩ := hI 35 prog.2 hl'
  have hw := (comb_wp E₀).2.2
  have hpr : prog = ((comb.run {}).2.body, (comb.run {}).1) := by unfold prog; rfl
  intro k hk
  rw [hv k (by omega), List.reverse_reverse, List.append_nil, hpr]
  generalize comb.run {} = c at hw ⊢
  exact hw k hk

end VG.Proof.Fe48.X86_64.P384Tree
