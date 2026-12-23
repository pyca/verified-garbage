module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384TreeCode
public import VerifiedGarbage.Proof.Fe48.X86_64.P384CombSel
import VerifiedGarbage.Proof.Framework.X86_64.Inline

/-!
# The P-384 comb step with its inputs selected as needed

The comb step's program of items (`slotItems`, `Impl/Fe48/X86_64/P384Tree.lean`) selects each input from the tables
just before its first reader (`IStep.sel`) and otherwise runs the steps of slots. Its labels are checked as those of
the program of steps are (`itemsOk`, `items_run`), and its code keeps the slots' invariant from step to step
(`iprog_ok`), with the memory outside the working space unchanged: the code runs with only the working space writable,
so the tables, the scalar's buffer and the constants are as they were when each selection reads them.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Tree

open VG VG.X86_64 VG.Proof.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384Tree
open VG.Proof.Weierstrass (Unch)
open VG.Proof.P256.X86_64.Ifma (Par Ctx)

/-! ## Items -/

/-- An item: input `v` selected into slot `s`, or a step of slots. -/
inductive IStep where
  | sel (v s : Nat)
  | st (c : PStep)

def toI : Item → IStep
  | .sel v s => .sel v s
  | .step st => .st (toP st)

def IStep.code (al pS : Nat) (sq ml : List Instr) : IStep → Prog isa
  | .sel v s => .block (VG.Impl.Fe48.X86_64.P384.CombSel.selItem al pS v s)
  | .st c => c.code al pS sq ml

def iCode (al pS : Nat) (sq ml : List Instr) : List IStep → Prog isa
  | [] => .block []
  | [c] => c.code al pS sq ml
  | c :: l => .seq (c.code al pS sq ml) (iCode al pS sq ml l)

theorem toI_code (al pS : Nat) (sq ml : List Instr) (c : Item) : (toI c).code al pS sq ml = c.code al pS sq ml := by
  cases c with
  | sel => rfl
  | step st => exact toP_code al pS sq ml st

theorem iCode_eq (al pS : Nat) (sq ml : List Instr) :
    ∀ l : List Item, iCode al pS sq ml (l.map toI) = itemsCode al pS sq ml l
  | [] => rfl
  | [c] => toI_code al pS sq ml c
  | c :: c' :: l => by
    have ih := iCode_eq al pS sq ml (c' :: l)
    simp only [List.map_cons] at ih ⊢
    rw [iCode, ih, toI_code]
    · rfl
    · exact List.cons_ne_nil _ _

def IStep.slots (U : List (Option (List Nat))) : IStep → List (Option (List Nat))
  | .sel _ s => U.set s (some [1, 1, 1, 1])
  | .st c => c.slots U

def IStep.vals {m : Nat} [NeZero m] (sv : Nat → Nat → Fin m) (x : Nat → Nat → Fin m) : IStep → (Nat → Nat → Fin m)
  | .sel v s => fun q k => if q = s then sv v k else x q k
  | .st c => c.vals x

def IStep.ok (P : Par) (yb S : Nat) (zs : List (Nat × Nat)) (U : List (Option (List Nat))) : IStep → Prop
  | .sel v s => v < 32 ∧ s < S
  | .st c => c.ok P yb S zs U

def iSlots : List (Option (List Nat)) → List IStep → List (Option (List Nat))
  | U, [] => U
  | U, c :: l => iSlots (c.slots U) l

def iVals {m : Nat} [NeZero m] (sv : Nat → Nat → Fin m) : (Nat → Nat → Fin m) → List IStep → (Nat → Nat → Fin m)
  | x, [] => x
  | x, c :: l => iVals sv (c.vals sv x) l

def IOk (P : Par) (yb S : Nat) (zs : List (Nat × Nat)) : List (Option (List Nat)) → List IStep → Prop
  | _, [] => True
  | U, c :: l => c.ok P yb S zs U ∧ IOk P yb S zs (c.slots U) l

noncomputable instance IStep.ok.dec (P : Par) (yb S : Nat) (zs : List (Nat × Nat)) (U : List (Option (List Nat))) (c : IStep) :
    Decidable (c.ok P yb S zs U) := by
  cases c <;> dsimp only [IStep.ok] <;> infer_instance

noncomputable instance IOk.dec (P : Par) (yb S : Nat) (zs : List (Nat × Nat)) :
    ∀ (U : List (Option (List Nat))) (l : List IStep), Decidable (IOk P yb S zs U l)
  | _, [] => isTrue trivial
  | U, c :: l => by unfold IOk; haveI := IOk.dec P yb S zs (c.slots U) l; infer_instance

theorem IStep.slots_len (U : List (Option (List Nat))) : ∀ c : IStep, (c.slots U).length = U.length
  | .sel .. => List.length_set
  | .st c => c.slots_len U

/-! ## The labels of the items -/

/-- Each item computes its statement or selects an input, the first statement the `n`th variable. -/
def itemsOk : Nat → List (Option Nat) → List CSt → List IStep → Bool
  | _, _, [], [] => true
  | n, L, bs, .sel v s :: cs => decide (v < 32) && decide (s < L.length) && itemsOk n (L.set s (some v)) bs cs
  | n, L, st :: bs, .st c :: cs => stepOk n L st c && itemsOk (n + 1) (L.set c.out (some st.d)) bs cs
  | _, _, _, _ => false

/-- The labels after the items. -/
def iLabAfter : List (Option Nat) → List CSt → List IStep → List (Option Nat)
  | L, bs, .sel v s :: cs => iLabAfter (L.set s (some v)) bs cs
  | L, st :: bs, .st c :: cs => iLabAfter (L.set c.out (some st.d)) bs cs
  | L, _, _ => L

section
variable {m : Nat} [NeZero m]

/-- The inputs keep their values through statements of later variables. -/
theorem run_in (E₀ : Nat → Nat → Fin m) {v : Nat} (hv : v < 32) :
    ∀ l : List CSt, (∀ st ∈ l, 32 ≤ st.d) → ∀ k, run E₀ l v k = E₀ v k
  | [], _, _ => rfl
  | st :: l, h, k => by
    simp only [run]
    rw [ite_eq_right (by have := h st List.mem_cons_self; omega)]
    exact run_in E₀ hv l (fun st' h' => h st' (List.mem_cons_of_mem _ h')) k

/-- `Inv`, with the statements' variables after the inputs. -/
def InvI (E₀ : Nat → Nat → Fin m) (n : Nat) (l : List CSt) (L : List (Option Nat)) (x : Nat → Nat → Fin m) : Prop :=
  Inv E₀ n l L x ∧ 32 ≤ n ∧ ∀ st ∈ l, 32 ≤ st.d ∧ st.d < n

theorem sel_inv (E₀ : Nat → Nat → Fin m) {n : Nat} {l : List CSt} {L : List (Option Nat)} {x : Nat → Nat → Fin m}
    (hI : InvI E₀ n l L x) {v s : Nat} (hv : v < 32) (hs : s < L.length) :
    InvI E₀ n l (L.set s (some v)) ((IStep.sel v s).vals E₀ x) := by
  obtain ⟨hI, hn, hl⟩ := hI
  refine ⟨fun q w hq => ?_, hn, hl⟩
  rw [getD_set_opt hs] at hq
  simp only [IStep.vals]
  by_cases e : q = s
  · rw [ite_eq_left e] at hq; cases hq
    refine ⟨by omega, fun k _ => ?_⟩
    rw [ite_eq_left e, run_in E₀ hv l (fun st h => (hl st h).1) k]
  · rw [ite_eq_right e] at hq
    obtain ⟨h1, h2⟩ := hI q w hq
    exact ⟨h1, fun k hk => by rw [ite_eq_right e]; exact h2 k hk⟩

theorem stepI_inv (E₀ : Nat → Nat → Fin m) {n : Nat} {l : List CSt} {L : List (Option Nat)} {x : Nat → Nat → Fin m}
    (hI : InvI E₀ n l L x) {st : CSt} {c : PStep} (h : stepOk n L st c = true) :
    InvI E₀ (n + 1) (st :: l) (L.set c.out (some st.d)) ((IStep.st c).vals E₀ x) := by
  obtain ⟨hI, hn, hl⟩ := hI
  have hd : st.d = n := by simp only [stepOk, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1
  refine ⟨step_inv E₀ hI h, by omega, fun st' h' => ?_⟩
  rcases List.mem_cons.1 h' with rfl | h'
  · omega
  · have := hl st' h'; omega

/-- After checked items, the slots labelled hold their variables' values. -/
theorem items_run (E₀ : Nat → Nat → Fin m) :
    ∀ (bs : List CSt) (cs : List IStep) {n : Nat} {l : List CSt} {L : List (Option Nat)} {x : Nat → Nat → Fin m},
    itemsOk n L bs cs = true → InvI E₀ n l L x →
      InvI E₀ (n + bs.length) (bs.reverse ++ l) (iLabAfter L bs cs) (iVals E₀ x cs)
  | [], [], _, _, _, _, _, hI => by simpa [iLabAfter, iVals] using hI
  | bs, .sel v s :: cs, n, l, L, x, h, hI => by
    simp only [itemsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have := items_run E₀ bs cs h.2 (sel_inv E₀ hI h.1.1 h.1.2)
    cases bs <;> simpa only [iLabAfter, iVals] using this
  | st :: bs, .st c :: cs, n, l, L, x, h, hI => by
    simp only [itemsOk, Bool.and_eq_true] at h
    have := items_run E₀ bs cs h.2 (stepI_inv E₀ hI h.1)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons, iLabAfter, iVals] at this ⊢
    rwa [show n + (bs.length + 1) = n + 1 + bs.length by omega]
  | [], .st _ :: _, _, _, _, _, h, _ => by simp [itemsOk] at h
  | _ :: _, [], _, _, _, _, h, _ => by simp [itemsOk] at h

end

/-! ## The code of the items -/

theorem seqC_noCalls (sq ml : List Instr) : ∀ l : List Blk, (seqC sq ml l).noCalls = true
  | [] => rfl
  | [_] => rfl
  | _ :: b :: l => by
    have := seqC_noCalls sq ml (b :: l)
    simp only [seqC, Code.noCalls, Bool.true_and] at this ⊢; exact this

theorem RS.code_noCalls (ps : List Reg) (n : Nat) (sq ml : List Instr) (r : RS) : (r.code ps n sq ml).noCalls = true := by
  cases r
  · rfl
  · exact seqC_noCalls sq ml _
  · rfl

theorem rsCode_noCalls (ps : List Reg) (n : Nat) (sq ml : List Instr) : ∀ l : List RS, (rsCode ps n sq ml l).noCalls = true
  | [] => rfl
  | [r] => RS.code_noCalls ps n sq ml r
  | r :: b :: l => by
    have := rsCode_noCalls ps n sq ml (b :: l)
    simp only [rsCode, Code.noCalls, Bool.and_eq_true] at this ⊢
    exact ⟨RS.code_noCalls ps n sq ml r, this⟩

theorem PStep.code_noCalls (al pS : Nat) (sq ml : List Instr) : ∀ c : PStep, (c.code al pS sq ml).noCalls = true
  | .mul .. => by simp only [PStep.code, Call.code, Code.noCalls, Bool.true_and]; exact rsCode_noCalls _ _ _ _ _
  | .sqr .. => by simp only [PStep.code, Call.code, Code.noCalls, Bool.true_and]; exact rsCode_noCalls _ _ _ _ _
  | .sum _ => rfl

/-- What holds between the items, from `s₀` on: the slots, and the memory outside the working space as at `s₀`. -/
def IInv {m : Nat} [NeZero m] (P : Par) (pS : Nat) (s₀ t : State) (U : List (Option (List Nat))) (x : Nat → Nat → Fin m) :
    Prop :=
  PInv P 8 pS pClob s₀ t U x ∧ Unch (s₀.gpr .rdi) [(0, P.win)] s₀.mem t.mem

/-- Code that makes no call, run with only `[D, D + w)` writable, changes nothing outside it. -/
theorem wp_unch {c : Prog isa} {t : State} {D : Addr} {w : Nat} (hn : c.noCalls = true) (hW : t.wr = [⟨D, w⟩])
    {Q : State → Prop} (h : WP isa c t Q) : WP isa c t fun t' => Q t' ∧ Unch D [(0, w)] t.mem t'.mem := by
  obtain ⟨tr, t', he, hq⟩ := h
  refine ⟨tr, t', he, hq, fun x hx => (Exec.regions he hn).2.2 x fun r hr => ?_⟩
  rw [hW, List.mem_singleton] at hr; subst hr
  have := hx (0, w) (List.mem_singleton_self _)
  simp only [VG.Proof.Mont.ofs] at this
  unfold Region.Contains; dsimp only; omega

section
variable {P : Par} {m : Nat} [NeZero m] {zs : List (Nat × Nat)} {pS S yb : Nat} {sq ml : List Instr}

theorem iprog_ok (hP : Prods P m 8 yb zs sq ml) (hal : P.al < 32) (hz : P.zs = zs) (hS : SlotsOk P 8 pS S zs)
    (hlim : ∀ b, P.lim b = 0) (hcb : P.cb ∉ pClob) {s₀ : State} (hW : s₀.wr = [⟨s₀.gpr .rdi, P.win⟩])
    (hcs : ∀ o < S, ∀ i < P.cst.length, Mem.Sep (s₀.gpr P.cb + BitVec.ofNat 64 (8 * i)) 8
      (s₀.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + 8 * o))) (32 * 8))
    {sv : Nat → Nat → Fin m}
    (hsel : ∀ v sl (U : List (Option (List Nat))) (x : Nat → Nat → Fin m) t, v < 32 → sl < S → U.length ≤ S →
      IInv P pS s₀ t U x → WP isa (.block (VG.Impl.Fe48.X86_64.P384.CombSel.selItem P.al pS v sl)) t fun t' =>
        IInv P pS s₀ t' (U.set sl (some [1, 1, 1, 1])) fun q k => if q = sl then sv v k else x q k) :
    ∀ (l : List IStep) {U : List (Option (List Nat))} {x : Nat → Nat → Fin m} {t : State},
    IOk P yb S zs U l → U.length ≤ S → IInv P pS s₀ t U x →
    WP isa (iCode P.al pS sq ml l) t fun t' => IInv P pS s₀ t' (iSlots U l) (iVals sv x l) := by
  have step : ∀ (c : IStep) {U : List (Option (List Nat))} {x : Nat → Nat → Fin m} {t : State},
      c.ok P yb S zs U → U.length ≤ S → IInv P pS s₀ t U x →
      WP isa (c.code P.al pS sq ml) t fun t' => IInv P pS s₀ t' (c.slots U) (c.vals sv x) := by
    intro c U x t hc hU h
    cases c with
    | sel v sl => exact hsel v sl U x t hc.1 hc.2 hU h
    | st c =>
      have hp : WP isa (c.code P.al pS sq ml) t fun t' => PInv P 8 pS pClob s₀ t' (c.slots U) (c.vals x) := by
        cases c with
        | mul => exact rtCall_ok hP hal hz hS hlim hcb hcs hc hU h.1
        | sqr => exact rtCall_ok hP hal hz hS hlim hcb hcs hc hU h.1
        | sum c => exact sumCall_ok hS hlim (fun r hr => hr) (by decide) hcb hcs hc hU h.1
      refine WP.mono (wp_unch (D := s₀.gpr .rdi) (w := P.win) (PStep.code_noCalls _ _ _ _ c) (by rw [h.1.wr, hW]) hp)
        fun t' ⟨h1, h2⟩ => ⟨h1, ?_⟩
      exact (h.2.trans h2).cover fun w hw => ⟨(0, P.win), List.mem_singleton_self _, by
        simp only [List.mem_append, List.mem_singleton] at hw; rcases hw with rfl | rfl <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
  intro l
  induction l with
  | nil => intro U x t _ _ h; exact WP.block_nil h
  | cons c l ih =>
    intro U x t hp hU h
    cases l with
    | nil => exact step c hp.1 hU h
    | cons c' l' =>
      exact WP.seq (WP.mono (step c hp.1 hU h) fun _ h' => ih hp.2 (by rw [IStep.slots_len]; exact hU) h')

end

/-! ## The comb step's items -/

open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384
open VG.Spec.P384 (p)

/-- The comb step's items, as `IStep`s. -/
def itemsC : List IStep := slotItems.1.map toI

/-- What the kernel checks of the items' labels. -/
def combChkI : Bool :=
  itemsOk 32 (List.replicate slotItems.2.1 none) prog.1.reverse itemsC &&
    (iLabAfter (List.replicate slotItems.2.1 none) prog.1.reverse itemsC).getD slotItems.2.2 none == some prog.2

/-- The working space of the comb step's items: its 23 slots from its start, then the products' stores. -/
def parI : Par := { P384.par with zs := [(5888, 32)], win := 5920 }

theorem fldI : FldOk parI p 8 [(5888, 32)] carI car2I sqrI mulI :=
  ⟨by decide, by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem slotsI : SlotsOk parI 8 32 23 [(5888, 32)] := ⟨by decide, by decide, by decide, by decide⟩

/-- The slots before the items: none holds anything. -/
def UI : List (Option (List Nat)) := List.replicate 23 none

/-- The checks of the comb step's items, by the kernel. -/
theorem combOkI : (combChkI = true ∧ slotItems.2 = (23, 11)) ∧ decide (IOk parI 8 23 [(5888, 32)] UI itemsC) = true := by
  decide +kernel

theorem prodsI : Prods parI p 8 8 [(5888, 32)] (carI ++ sqrI) (car2I ++ mulI) := fldI.prods

/-- After the items, their result slot holds the comb's sum of the inputs `E₀`, whatever the slots held before. -/
theorem comb_valI {m : Nat} [NeZero m] (E₀ : Nat → Nat → Fin m) (x : Nat → Nat → Fin m) :
    ∀ k < 3, iVals E₀ x itemsC 11 k = (CV.fin E₀).getD k 0 := by
  obtain ⟨hchk, hsp⟩ := combOkI.1
  simp only [combChkI, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨hp, hl⟩ := hchk
  have h0 : InvI E₀ 32 [] (List.replicate slotItems.2.1 none) x := by
    refine ⟨fun q v hq => ?_, Nat.le_refl _, fun _ h => absurd h List.not_mem_nil⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate] at hq
    split at hq <;> cases hq
  have hI := items_run E₀ _ _ hp h0
  have hl' : (iLabAfter (List.replicate slotItems.2.1 none) prog.1.reverse itemsC).getD 11 none = some prog.2 := by
    rw [show (11 : Nat) = slotItems.2.2 by rw [hsp]]; exact hl
  obtain ⟨-, hv⟩ := hI.1 11 prog.2 hl'
  have hw := (comb_wp E₀).2.2
  have hpr : prog = ((comb.run {}).2.body, (comb.run {}).1) := by unfold prog; rfl
  intro k hk
  rw [hv k (by omega), List.reverse_reverse, List.append_nil, hpr]
  generalize comb.run {} = c at hw ⊢
  exact hw k hk

end VG.Proof.Fe48.X86_64.P384Tree
