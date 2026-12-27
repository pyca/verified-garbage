module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384TreeCode
public import VerifiedGarbage.Proof.Fe48.X86_64.P384CombSel
public import VerifiedGarbage.Proof.Fe48.X86_64.Pair
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Fe48.X86_64.P384TreeLit

-- separate module: the kernel's checks of the comb step's 303 items, which take most of its build, apart from the proofs about their values

/-!
# The P-384 comb step with its inputs selected as needed

The comb step's program of items (`slotItems`, `Impl/Fe48/X86_64/P384Tree.lean`) selects each input from the tables
just before its first reader (`IStep.sel`), runs two products at once (`IStep.two`, `Pair.lean`), and otherwise runs
the steps of slots, its statements in an order of their own (`order`). Its labels are checked against the values of
the variables (`itemsOk`, `items_run`): each slot labelled holds its variable's value, whatever the order, as long as
each statement's value is that of its own variables (`run_full`). Its code keeps the slots' invariant from step to step
(`iprog_ok`), with the memory outside the working space unchanged: the code runs with only the working space writable,
so the tables, the scalar's buffer and the constants are as they were when each selection reads them.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Tree

open VG VG.X86_64 VG.Proof.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384Tree
open VG.Proof.Weierstrass (Unch)
open VG.Proof.P256.X86_64.Ifma (Par Ctx)

/-! ## Items -/

/-- An item: input `v` selected into slot `s`, a step of slots, or the products of slots `a` and `b` into `o` and of
`a'` and `b'` into `o'` at once. -/
inductive IStep where
  | sel (v s : Nat)
  | st (c : PStep)
  | two (a b o a' b' o' : Nat)

def toI : Item → IStep
  | .sel v s => .sel v s
  | .step st => .st (toP st)
  | .two x y => .two x.ops.1 x.ops.2.1 x.ops.2.2 y.ops.1 y.ops.2.1 y.ops.2.2

def IStep.code (al pS : Nat) (sq ml mz : List Instr) : IStep → Prog isa
  | .sel v s => VG.Impl.Fe48.X86_64.P384.CombSel.selProg (fun a h => .block (VG.Impl.Fe48.X86_64.P384.CombSel.selBody a h)) al pS v s
  | .st c => c.code al pS sq ml
  | .two a b o a' b' o' => VG.Impl.Fe48.X86_64.SlotProg.pairC al pS (.block (VG.Impl.Fe48.X86_64.SlotProg.pairBody mz)) a b o a' b' o'

def iCode (al pS : Nat) (sq ml mz : List Instr) : List IStep → Prog isa
  | [] => .block []
  | [c] => c.code al pS sq ml mz
  | c :: l => .seq (c.code al pS sq ml mz) (iCode al pS sq ml mz l)

theorem toI_code (al pS : Nat) (sq ml mz : List Instr) (c : Item) : (toI c).code al pS sq ml mz = c.code al pS sq ml mz := by
  cases c with
  | sel => rfl
  | step st => exact toP_code al pS sq ml st
  | two => rfl

theorem iCode_eq (al pS : Nat) (sq ml mz : List Instr) :
    ∀ l : List Item, iCode al pS sq ml mz (l.map toI) = itemsCode al pS sq ml mz l
  | [] => rfl
  | [c] => toI_code al pS sq ml mz c
  | c :: c' :: l => by
    have ih := iCode_eq al pS sq ml mz (c' :: l)
    simp only [List.map_cons] at ih ⊢
    rw [iCode, ih, toI_code]
    · rfl
    · exact List.cons_ne_nil _ _

/-- A product's bounds: those of the products' factors. -/
def pB : List Nat := [prodB, prodB, prodB, prodB]

def IStep.slots (U : List (Option (List Nat))) : IStep → List (Option (List Nat))
  | .sel _ s => U.set s (some [1, 1, 1, 1])
  | .st c => c.slots U
  | .two _ _ o _ _ o' => (U.set o' (some [1, 1, 1, 1])).set o (some [1, 1, 1, 1])

def IStep.vals {m : Nat} [NeZero m] (sv : Nat → Nat → Fin m) (x : Nat → Nat → Fin m) : IStep → (Nat → Nat → Fin m)
  | .sel v s => fun q k => if q = s then sv v k else x q k
  | .st c => c.vals x
  | .two a b o a' b' o' => fun q k => if q = o' then x a' k * x b' k else if q = o then x a k * x b k else x q k

def IStep.ok (P : Par) (yb S : Nat) (zs : List (Nat × Nat)) (U : List (Option (List Nat))) : IStep → Prop
  | .sel v s => v < 32 ∧ s < S
  | .st c => c.ok P yb S zs U
  | .two a b o a' b' o' => SlotLe U a pB ∧ SlotLe U b pB ∧ SlotLe U a' pB ∧ SlotLe U b' pB ∧ o < U.length ∧
      o' < U.length ∧ o ≠ o'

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
  | .two .. => by simp only [IStep.slots, List.length_set]

/-! ## The labels of the items -/

/-- A step computes statement `st` from the variables that label its slots. -/
def stepM (L : List (Option Nat)) (st : CSt) (c : PStep) : Bool :=
  match st, c with
  | .mul _ a b, .mul sa sb o => L.getD sa none == some a && L.getD sb none == some b && decide (o < L.length)
  | .sqr _ a, .sqr sa o => L.getD sa none == some a && decide (o < L.length)
  | .lanes _ ls, .sum c => decide (c.out < L.length) && (List.range 4).all (fun k => tmsOk L c.ins (c.spec.getD k []) (ls.getD k [])) &&
      ls.all fun l => l.all fun t => decide (t.2.1 < 4)
  | _, _ => false

/-- A product of slots `sa` and `sb` computes statement `st`. -/
def prodOk (L : List (Option Nat)) (st : CSt) (sa sb : Nat) : Bool :=
  match st with
  | .mul _ a b => L.getD sa none == some a && L.getD sb none == some b
  | .sqr _ a => sa == sb && L.getD sa none == some a
  | .lanes .. => false

/-- Each item computes its statements, in the order `bs`, or selects an input. -/
def itemsOk : List (Option Nat) → List CSt → List IStep → Bool
  | _, [], [] => true
  | L, bs, .sel v s :: cs => decide (v < 32) && decide (s < L.length) && itemsOk (L.set s (some v)) bs cs
  | L, st :: bs, .st c :: cs => stepM L st c && itemsOk (L.set c.out (some st.d)) bs cs
  | L, st :: st' :: bs, .two a b o a' b' o' :: cs => prodOk L st a b && prodOk L st' a' b' && decide (o < L.length) &&
      decide (o' < L.length) && o != o' && itemsOk ((L.set o' (some st'.d)).set o (some st.d)) bs cs
  | _, _, _ => false

/-- The labels after the items. -/
def iLabAfter : List (Option Nat) → List CSt → List IStep → List (Option Nat)
  | L, bs, .sel v s :: cs => iLabAfter (L.set s (some v)) bs cs
  | L, st :: bs, .st c :: cs => iLabAfter (L.set c.out (some st.d)) bs cs
  | L, st :: st' :: bs, .two _ _ o _ _ o' :: cs => iLabAfter ((L.set o' (some st'.d)).set o (some st.d)) bs cs
  | L, _, _ => L

section
variable {m : Nat} [NeZero m]

/-- The slots labelled hold their variables' values `E`. -/
def InvV (E : Nat → Nat → Fin m) (L : List (Option Nat)) (x : Nat → Nat → Fin m) : Prop :=
  ∀ q v, L.getD q none = some v → ∀ k < 4, x q k = E v k

/-- Statement `st`'s value is that of its variables. -/
def StOk (E : Nat → Nat → Fin m) (st : CSt) : Prop := ∀ k < 4, E st.d k = stVal E st k

theorem stepM_inv {E : Nat → Nat → Fin m} {L : List (Option Nat)} {x : Nat → Nat → Fin m} (hI : InvV E L x)
    {st : CSt} (hst : StOk E st) {c : PStep} (h : stepM L st c = true) :
    InvV E (L.set c.out (some st.d)) (c.vals x) := by
  have hout : c.out < L.length := by
    cases st <;> cases c <;> simp_all [stepM, PStep.out]
  intro q v hq k hk
  rw [getD_set_opt hout] at hq
  by_cases e : q = c.out
  · rw [ite_eq_left e] at hq
    cases hq
    rw [hst k hk]
    subst e
    cases st with
    | mul d a b =>
      cases c with
      | mul sa sb o =>
        simp only [stepM, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨ha, hb⟩, -⟩ := h
        simp only [PStep.out] at *
        rw [vals_mul _ _ _ _ _ hk, ite_eq_left rfl, hI _ _ ha k hk, hI _ _ hb k hk]; rfl
      | _ => simp [stepM] at h
    | sqr d a =>
      cases c with
      | sqr sa o =>
        simp only [stepM, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨ha, -⟩ := h
        simp only [PStep.out] at *
        rw [vals_sqr _ _ _ _ hk, ite_eq_left rfl, hI _ _ ha k hk]; rfl
      | _ => simp [stepM] at h
    | lanes d ls =>
      cases c with
      | sum c =>
        simp only [stepM, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
        simp only [PStep.out, PStep.vals, SumC.vals, stVal, ↓reduceIte]
        refine evSF_tms _ L c.ins x (fun q v hq k hk => hI q v hq k hk) _ _ (h.1.2 k hk) fun t ht => ?_
        rw [List.getD_eq_getElem?_getD] at ht
        cases e' : ls[k]? with
        | none => rw [e'] at ht; exact absurd ht List.not_mem_nil
        | some l' => rw [e', Option.getD_some] at ht; exact h.2 l' (List.mem_of_getElem? e') t ht
      | _ => simp [stepM] at h
  · rw [ite_eq_right e] at hq
    rw [← hI q v hq k hk]
    cases c with
    | mul a b o => simp only [PStep.out] at e; rw [vals_mul _ _ _ _ _ hk, ite_eq_right e]
    | sqr a o => simp only [PStep.out] at e; rw [vals_sqr _ _ _ _ hk, ite_eq_right e]
    | sum c => simp only [PStep.vals, SumC.vals, PStep.out] at e ⊢; rw [ite_eq_right e]

theorem prodOk_val {E : Nat → Nat → Fin m} {L : List (Option Nat)} {x : Nat → Nat → Fin m} (hI : InvV E L x)
    {st : CSt} (hst : StOk E st) {a b : Nat} (h : prodOk L st a b = true) : ∀ k < 4, x a k * x b k = E st.d k := by
  intro k hk
  rw [hst k hk]
  cases st with
  | mul d a' b' =>
    simp only [prodOk, Bool.and_eq_true, beq_iff_eq] at h
    rw [hI _ _ h.1 k hk, hI _ _ h.2 k hk]; rfl
  | sqr d a' =>
    simp only [prodOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [hI _ _ h k hk]; rfl
  | lanes => simp [prodOk] at h

theorem two_inv {E : Nat → Nat → Fin m} {L : List (Option Nat)} {x : Nat → Nat → Fin m} (hI : InvV E L x)
    {st st' : CSt} (hst : StOk E st) (hst' : StOk E st') {a b o a' b' o' : Nat} (h1 : prodOk L st a b = true)
    (h2 : prodOk L st' a' b' = true) (ho : o < L.length) (ho' : o' < L.length) (hoo : o ≠ o') :
    InvV E ((L.set o' (some st'.d)).set o (some st.d)) ((IStep.two a b o a' b' o').vals (fun _ _ => 0) x) := by
  intro q v hq k hk
  rw [getD_set_opt (by rw [List.length_set]; exact ho), getD_set_opt ho'] at hq
  simp only [IStep.vals]
  by_cases e : q = o
  · rw [ite_eq_left e] at hq
    cases hq
    subst e
    by_cases e' : q = o'
    · exact absurd e' hoo
    · rw [ite_eq_right e', ite_eq_left rfl]; exact prodOk_val hI hst h1 k hk
  · rw [ite_eq_right e] at hq
    by_cases e' : q = o'
    · rw [ite_eq_left e'] at hq
      cases hq
      rw [ite_eq_left e']; exact prodOk_val hI hst' h2 k hk
    · rw [ite_eq_right e'] at hq
      rw [ite_eq_right e', ite_eq_right e]; exact hI q v hq k hk

/-- After checked items, the slots labelled hold their variables' values. -/
theorem items_run {E : Nat → Nat → Fin m} {sv : Nat → Nat → Fin m} (hsv : ∀ v < 32, ∀ k < 4, sv v k = E v k) :
    ∀ (bs : List CSt) (cs : List IStep) {L : List (Option Nat)} {x : Nat → Nat → Fin m},
    itemsOk L bs cs = true → (∀ st ∈ bs, StOk E st) → InvV E L x → InvV E (iLabAfter L bs cs) (iVals sv x cs)
  | [], [], _, _, _, _, hI => by simpa [iLabAfter, iVals] using hI
  | bs, .sel v s :: cs, L, x, h, hb, hI => by
    simp only [itemsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have hI' : InvV E (L.set s (some v)) ((IStep.sel v s).vals sv x) := by
      intro q w hq k hk
      rw [getD_set_opt h.1.2] at hq
      simp only [IStep.vals]
      by_cases e : q = s
      · rw [ite_eq_left e] at hq; cases hq; rw [ite_eq_left e]; exact hsv _ h.1.1 k hk
      · rw [ite_eq_right e] at hq; rw [ite_eq_right e]; exact hI q w hq k hk
    have := items_run hsv bs cs h.2 hb hI'
    cases bs with
    | nil => simpa only [iLabAfter, iVals] using this
    | cons st bs =>
      cases bs <;> simpa only [iLabAfter, iVals] using this
  | st :: bs, .st c :: cs, L, x, h, hb, hI => by
    simp only [itemsOk, Bool.and_eq_true] at h
    have := items_run hsv bs cs h.2 (fun st h' => hb st (List.mem_cons_of_mem _ h'))
      (stepM_inv hI (hb st List.mem_cons_self) h.1)
    simpa only [iLabAfter, iVals, IStep.vals] using this
  | st :: st' :: bs, .two a b o a' b' o' :: cs, L, x, h, hb, hI => by
    simp only [itemsOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, ho⟩, ho'⟩, hoo⟩, h⟩ := h
    have := items_run hsv bs cs h (fun st h' => hb st (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')))
      (two_inv hI (hb st List.mem_cons_self) (hb st' (List.mem_cons_of_mem _ List.mem_cons_self)) h1 h2 ho ho' hoo)
    simpa only [iLabAfter, iVals, IStep.vals] using this
  | [], .st _ :: _, _, _, h, _, _ => by simp [itemsOk] at h
  | [], .two .. :: _, _, _, h, _, _ => by simp [itemsOk] at h
  | [_], .two .. :: _, _, _, h, _, _ => by simp [itemsOk] at h
  | _ :: _, [], _, _, h, _, _ => by simp [itemsOk] at h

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
variable {P : Par} {m : Nat} [NeZero m] {zs : List (Nat × Nat)} {pS S : Nat} {sq ml mz : List Instr}

theorem iprog_ok (hP : Prods P m 8 8 zs sq ml) (hmz : narR mz = some ml) (hal : P.al < 32) (hz : P.zs = zs)
    (hS : SlotsOk P 8 pS S zs) (hlim : ∀ b, P.lim b = 0) (hcb : P.cb ∉ pClob) {s₀ : State} (hW : s₀.wr = [⟨s₀.gpr .rdi, P.win⟩])
    (hcs : ∀ o < S, ∀ i < P.cst.length, Mem.Sep (s₀.gpr P.cb + BitVec.ofNat 64 (8 * i)) 8
      (s₀.gpr .rdi + BitVec.ofNat 64 (poff P.al (pS + 8 * o))) (32 * 8))
    {sv : Nat → Nat → Fin m}
    (hsel : ∀ v sl (U : List (Option (List Nat))) (x : Nat → Nat → Fin m) t, v < 32 → sl < S → U.length ≤ S →
      IInv P pS s₀ t U x → WP isa (.block (VG.Impl.Fe48.X86_64.P384.CombSel.selItem P.al pS v sl)) t fun t' =>
        IInv P pS s₀ t' (U.set sl (some [1, 1, 1, 1])) fun q k => if q = sl then sv v k else x q k) :
    ∀ (l : List IStep) {U : List (Option (List Nat))} {x : Nat → Nat → Fin m} {t : State},
    IOk P 8 S zs U l → U.length ≤ S → IInv P pS s₀ t U x →
    WP isa (iCode P.al pS sq ml mz l) t fun t' => IInv P pS s₀ t' (iSlots U l) (iVals sv x l) := by
  have unch : ∀ {c : Prog isa} {U : List (Option (List Nat))} {x : Nat → Nat → Fin m} {t : State} {Q : State → Prop},
      c.noCalls = true → IInv P pS s₀ t U x →
      WP isa c t Q → WP isa c t fun t' => Q t' ∧ Unch (s₀.gpr .rdi) [(0, P.win)] s₀.mem t'.mem := by
    intro c U x t Q hn h hp
    refine WP.mono (wp_unch (D := s₀.gpr .rdi) (w := P.win) hn (by rw [h.1.wr, hW]) hp) fun t' ⟨h1, h2⟩ => ⟨h1, ?_⟩
    exact (h.2.trans h2).cover fun w hw => ⟨(0, P.win), List.mem_singleton_self _, by
      simp only [List.mem_append, List.mem_singleton] at hw; rcases hw with rfl | rfl <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
  have step : ∀ (c : IStep) {U : List (Option (List Nat))} {x : Nat → Nat → Fin m} {t : State},
      c.ok P 8 S zs U → U.length ≤ S → IInv P pS s₀ t U x →
      WP isa (c.code P.al pS sq ml mz) t fun t' => IInv P pS s₀ t' (c.slots U) (c.vals sv x) := by
    intro c U x t hc hU h
    cases c with
    | sel v sl => exact WP.seq_iff.2 (WP.block_append_iff.1 (hsel v sl U x t hc.1 hc.2 hU h))
    | st c =>
      have hp : WP isa (c.code P.al pS sq ml) t fun t' => PInv P 8 pS pClob s₀ t' (c.slots U) (c.vals x) := by
        cases c with
        | mul => exact rtCall_ok hP hal hz hS hlim hcb hcs hc hU h.1
        | sqr => exact rtCall_ok hP hal hz hS hlim hcb hcs hc hU h.1
        | sum c => exact sumCall_ok hS hlim (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide) (by decide) hcb hcs hc hU h.1
      exact WP.mono (unch (PStep.code_noCalls _ _ _ _ c) h hp) fun t' ⟨h1, h2⟩ => ⟨h1, h2⟩
    | two a b o a' b' o' =>
      obtain ⟨ha, hb, ha', hb', ho, ho', hoo⟩ := hc
      obtain ⟨ua, ea, la⟩ := ha.ex
      obtain ⟨ub, eb, lb⟩ := hb.ex
      obtain ⟨ua', ea', la'⟩ := ha'.ex
      obtain ⟨ub', eb', lb'⟩ := hb'.ex
      have b41 : ∀ {u : List Nat}, (∀ k < 4, u.getD k 0 ≤ pB.getD k 0) → ∀ k < 4, u.getD k 0 ≤ ux 8 := fun hu k hk => by
        have := hu k hk
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> exact this
      exact WP.mono (unch rfl h (pair_ok hP hmz hS hlim (ps := pClob) (by decide) (by decide) hcb hcs ea eb ea' eb' (b41 la) (b41 lb)
        (b41 la') (b41 lb') ho ho' hoo hU h.1)) fun t' ⟨h1, h2⟩ => ⟨h1, h2⟩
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

/-- The statements in the order the items run them, taken from the program by their variables. -/
def orderP : List CSt := order.map fun st => prog.1.reverse.getD (st.d - 32) default

/-- The program's statements, latest first: each reads only variables before its own, which are after those of the
statements before it. -/
def wfL : List CSt → Bool
  | [] => true
  | st :: l => stReads st.d st && l.all (fun st' => decide (st'.d < st.d) && decide (32 ≤ st'.d)) && decide (32 ≤ st.d) && wfL l

/-- What the kernel checks of the items' labels. -/
def combChkI : Bool :=
  itemsOk (List.replicate slotItems.2.1 none) orderP itemsC &&
    (iLabAfter (List.replicate slotItems.2.1 none) orderP itemsC).getD slotItems.2.2 none == some prog.2 &&
    order.all (fun st => decide (st.d - 32 < prog.1.length)) && wfL prog.1

/-- The working space of the comb step's items: its 23 slots from its start, then the products' stores. -/
def parI : Par := { P384.par with zs := [(5888, 32)], win := 5920 }

theorem fldI : FldOk parI p 8 [(5888, 32)] carI car2I sqrI mulI :=
  ⟨by decide, by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem slotsI : SlotsOk parI 8 32 23 [(5888, 32)] := ⟨by decide, by decide, by decide, by decide⟩

/-- The slots before the items: none holds anything. -/
def UI : List (Option (List Nat)) := List.replicate 23 none

/-- The checks of the comb step's items, by the kernel. -/
theorem combOkI : (combChkI = true ∧ slotItems.2 = (23, 10)) ∧ decide (IOk parI 8 23 [(5888, 32)] UI itemsC) = true := by
  lit_decide

theorem prodsI : Prods parI p 8 8 [(5888, 32)] (carI ++ sqrI) (car2I ++ mulI) := fldI.prods

/-- Two products at once on `zmm` registers are one on `ymm` registers in each half. -/
theorem narI : narR (car2Z ++ mulZ) = some (car2I ++ mulI) := by
  kernel_rfl

section
variable {m : Nat} [NeZero m]

theorem stVal_congr {n : Nat} {st : CSt} (hr : stReads n st = true) {E E' : Nat → Nat → Fin m}
    (h : ∀ v < n, ∀ k, E v k = E' v k) (k : Nat) : stVal E st k = stVal E' st k := by
  cases st with
  | mul d a b =>
    simp only [stReads, Bool.and_eq_true, decide_eq_true_eq] at hr
    simp only [stVal, h a hr.1, h b hr.2]
  | sqr d a =>
    simp only [stReads, decide_eq_true_eq] at hr
    simp only [stVal, h a hr]
  | lanes d ls =>
    simp only [stReads, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    simp only [stVal]
    have key : ∀ l : Sc, (∀ t ∈ l, t.1 < n) → scV E l = scV E' l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons t l ih =>
        obtain ⟨v, j, c⟩ := t
        simp only [scV, ih fun t ht => hl t (List.mem_cons_of_mem _ ht), h v (hl _ List.mem_cons_self)]
    refine key _ fun t ht => ?_
    rw [List.getD_eq_getElem?_getD] at ht
    cases e : ls[k]? with
    | none => rw [e] at ht; exact absurd ht List.not_mem_nil
    | some l' => rw [e, Option.getD_some] at ht; exact (hr l' (List.mem_of_getElem? e) t ht).1

theorem wfL_mem : ∀ l : List CSt, wfL l = true → ∀ st ∈ l, stReads st.d st = true ∧ 32 ≤ st.d
  | [], _, _, h => absurd h List.not_mem_nil
  | st :: l, hw, st', h' => by
    simp only [wfL, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    rcases List.mem_cons.1 h' with rfl | h'
    · exact ⟨hw.1.1.1, hw.1.2⟩
    · exact wfL_mem l hw.2 st' h'

/-- The inputs keep their values through statements of later variables. -/
theorem run_in (E₀ : Nat → Nat → Fin m) {v : Nat} (hv : v < 32) :
    ∀ l : List CSt, (∀ st ∈ l, 32 ≤ st.d) → ∀ k, run E₀ l v k = E₀ v k
  | [], _, _ => rfl
  | st :: l, h, k => by
    simp only [run]
    rw [ite_eq_right (by have := h st List.mem_cons_self; omega)]
    exact run_in E₀ hv l (fun st' h' => h st' (List.mem_cons_of_mem _ h')) k

/-- In a program whose statements read only earlier variables, each statement's value is that of its variables. -/
theorem run_full (E₀ : Nat → Nat → Fin m) : ∀ l : List CSt, wfL l = true → ∀ st ∈ l, StOk (run E₀ l) st
  | [], _, _, h => absurd h List.not_mem_nil
  | st :: l, hw, st', h' => by
    intro k hk
    simp only [wfL, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨hr, hl⟩, -⟩, hw⟩ := hw
    have keep : ∀ v < st.d, ∀ k, run E₀ (st :: l) v k = run E₀ l v k := fun v hv k => by
      simp only [run]; rw [ite_eq_right (by omega)]
    rcases List.mem_cons.1 h' with rfl | h'
    · simp only [run, ite_true]
      exact stVal_congr hr (fun v hv k => (keep v hv k).symm) k
    · have hd := (hl st' h').1
      rw [keep _ hd, run_full E₀ l hw st' h' k hk]
      exact stVal_congr (n := st'.d) (wfL_mem l hw st' h').1 (fun v hv k => (keep v (by omega) k).symm) k

/-- After the items, their result slot holds the comb's sum of the inputs `E₀`, whatever the slots held before. -/
theorem comb_valI (E₀ : Nat → Nat → Fin m) (x : Nat → Nat → Fin m) :
    ∀ k < 3, iVals E₀ x itemsC 10 k = (CV.fin E₀).getD k 0 := by
  obtain ⟨hchk, hsp⟩ := combOkI.1
  simp only [combChkI, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hp, hl⟩, hin⟩, hw⟩ := hchk
  have h0 : InvV (run E₀ prog.1) (List.replicate slotItems.2.1 none) x := by
    intro q v hq
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate] at hq
    split at hq <;> cases hq
  have hst : ∀ st ∈ orderP, StOk (run E₀ prog.1) st := by
    intro st hst
    obtain ⟨st₀, h₀, rfl⟩ := List.mem_map.1 hst
    refine run_full E₀ _ hw _ ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hin st₀ h₀)]
    exact List.mem_reverse.1 (List.getElem_mem _)
  have hsv : ∀ v < 32, ∀ k < 4, E₀ v k = run E₀ prog.1 v k := fun v hv k _ =>
    (run_in E₀ hv prog.1 (fun st h => (wfL_mem _ hw st h).2) k).symm
  have hI := items_run hsv _ _ hp hst h0
  have hl' : (iLabAfter (List.replicate slotItems.2.1 none) orderP itemsC).getD 10 none = some prog.2 := by
    rw [show (10 : Nat) = slotItems.2.2 by rw [hsp]]; exact hl
  have hwp := (comb_wp E₀).2.2
  have hpr : prog = ((comb.run {}).2.body, (comb.run {}).1) := by unfold prog; rfl
  intro k hk
  rw [hI 10 prog.2 hl' k (by omega), hpr]
  generalize comb.run {} = c at hwp ⊢
  exact hwp k hk

end

end VG.Proof.Fe48.X86_64.P384Tree
