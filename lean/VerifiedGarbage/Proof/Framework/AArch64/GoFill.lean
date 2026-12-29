module

public import VerifiedGarbage.Proof.Framework.AArch64.GoFrames
public import VerifiedGarbage.Proof.Framework.AArch64.SideFill
public import VerifiedGarbage.Proof.Framework.AArch64.SideFillI
public import VerifiedGarbage.Proof.Framework.AArch64.RecordedFill
public import VerifiedGarbage.Proof.Framework.InlineMatch
public meta import VerifiedGarbage.Proof.Framework.InlineMatch
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Go's frames in code that is the same for every implementation it calls (AArch64)

`goVerified` needs code whose frames `toGo` knows (`goOk`). Of code with holes
for the functions of a variant (`Code.fill2`, `Code.fillCallsI`), the kernel
evaluates that once, of the closed code, and it holds with the holes filled by
any call that `goOk` accepts. Code whose functions save frame records
(`recordCalls`) is asked `recOk` instead, before it has them.
-/

@[expose] public section

namespace VG.AArch64

open VG.Impl.Frame.AArch64 VG.AArch64.Scrub

theorem goFnOk_of_goOk {n : String} {b : Prog isa} (h : goOk 0 (.call n b) = true) : goFnOk b = true := by
  rw [goOk_call] at h
  exact ((Bool.and_eq_true _ _).mp h).2

theorem goFnOk_two {b : Prog isa} (h₁ : dataOf b % 16 = 0) (h₂ : dataOf b ≤ 208) (h₃ : goOk (dataOf b) b = true) :
    goFnOk (framed (framed b)) = true := by
  simp only [framed, goFnOk, h₁, h₂, h₃, beq_self_eq_true, decide_true, Bool.and_true]

theorem goFnOk_one {b : Prog isa} (h₁ : dataOf b = 0) (h₂ : goOk 0 b = true) : goFnOk (framed b) = true := by
  unfold goFnOk framed
  split
  · rename_i e; cases e; cases h₂
  · rename_i e; cases e; rw [h₁, h₂]; rfl
  · rename_i e; cases e
  · rename_i hn _; exact absurd rfl (hn _)

/-! ## `goOk` as the kernel evaluates it -/

/-- `slotI` of an instruction that does not write PSTATE.DIT. -/
def slotNoDit : Instr → Bool
  | .msrDitImm _ => false
  | i => slotI i

/-- `slotNoDit`, with its cases closed (`inline_match%`). -/
def slotNoDitK : Instr → Bool := inline_match% slotNoDit slotI plainI

theorem slotNoDitK_fn : slotNoDitK = slotNoDit := funext fun i => by
  cases i <;> first | rfl | (rename_i op; cases op <;> rfl)

theorem slotI_of_noDit {i : Instr} (h : slotNoDitK i = true) : slotI i = true ∧ (!i.writesDit) = true := by
  rw [slotNoDitK_fn] at h
  unfold slotNoDit at h
  split at h
  · cases h
  rename_i hn
  have e : i.writesDit = i.usesFp := by
    unfold Instr.writesDit
    split
    · exact absurd rfl (hn _)
    · rfl
  refine ⟨h, ?_⟩
  rw [e]
  unfold slotI at h
  split at h
  iterate 3
    · rw [Bool.and_eq_true] at h
      first | exact h.1 | rfl
  · rw [plain_fp h]; rfl

/-- The frame of a function's frame record. -/
def isRecord : Instr → Instr → Bool
  | .pushPair .x29 .x30 16, .popPair .x29 .x30 16 => true
  | _, _ => false

/-- The block that points the frame pointer to a frame record. -/
def setsFp : Prog isa → Bool
  | .block [.addSp .x29 0] => true
  | _ => false

def isFrame : Prog isa → Bool
  | .frame .. => true
  | _ => false

/-- The bytes that `i` allocates, of those there are, and `j` frees. -/
def allocOk : Instr → Instr → Nat → Bool
  | .alloc n, .free m, k => n == m && n % 16 == 0 && decide (n ≤ k)
  | _, _, _ => false

def allocBytes : Instr → Nat
  | .alloc n => n
  | _ => 0

/-- A function that is a block in a frame of its own. -/
noncomputable def leafFn : Instr → Prog isa → Instr → Bool
  | .alloc m, .block is, .free m' => leafOk (.frame (.alloc m) (.block is) (.free m')) && decide (m ≤ 224) &&
    Code.allInstrs (fun i => !i.writesDit) (.block is : Prog isa)
  | _, _, _ => false

/-- `goOk k c`, and that `c` neither writes PSTATE.DIT nor makes a call by address, in one walk of `c`
that at each level looks only at the next: `goOk`'s cases for functions with frame
records look into four, which costs the kernel more than the instructions do. `st` is where `c`
is: in a function (0), a function's body (1), inside the frame of its
frame record (2), a frame after its frame record (3) or inside that (4). -/
noncomputable def goSide : Prog isa → (st k : Nat) → Bool
  | .block is, st, _ => st == 0 && Code.allInstrs slotNoDitK (.block is : Prog isa)
  | .seq a b, st, k => match st with
    | 0 => goSide a 0 k && goSide b 0 k && (dataOf a == 0 || dataOf b == 0)
    | 2 => setsFp a && (if isFrame b then goSide b 3 0 else dataOf b == 0 && goSide b 0 0)
    | 4 => setsFp a && (dataOf b % 16 == 0 && decide (dataOf b ≤ 208) && goSide b 0 (dataOf b))
    | _ => false
  | .ite c a b, st, k => st == 0 && plainC c && goSide a 0 k && goSide b 0 k
  | .loop b c, st, k => st == 0 && plainC c && goSide b 0 k && dataOf b == 0
  | .call _ b, st, k => st == 0 && k == 0 && (if isFrame b then goSide b 1 0 else dataOf b == 0 && !calls b && goSide b 0 0)
  | .frame i b j, st, k => match st with
    | 0 => allocOk i j k && goSide b 0 (k - allocBytes i)
    | 1 => if isRecord i j then goSide b 2 0 else leafFn i b j
    | 3 => isRecord i j && goSide b 4 0
    | _ => false
  | .icall .., _, _ => false

theorem of_isRecord {i j : Instr} (h : isRecord i j = true) : i = .pushPair .x29 .x30 16 ∧ j = .popPair .x29 .x30 16 := by
  unfold isRecord at h
  split at h
  · exact ⟨rfl, rfl⟩
  · cases h

theorem of_setsFp {a : Prog isa} (h : setsFp a = true) : a = .block [.addSp .x29 0] := by
  unfold setsFp at h
  split at h
  · rfl
  · cases h

/-- What `goSide` says of `c`, for each `st`. -/
def GoSide (c : Prog isa) (k : Nat) : Nat → Prop
  | 0 => goOk k c = true ∧ sideAll (fun i => !i.writesDit) c = true
  | 1 => goFnOk c = true ∧ sideAll (fun i => !i.writesDit) c = true
  | 2 => ∃ b, c = .seq (.block [.addSp .x29 0]) b ∧ goFnOk (framed b) = true ∧ sideAll (fun i => !i.writesDit) b = true
  | 3 => goFnOk (framed c) = true ∧ sideAll (fun i => !i.writesDit) c = true
  | 4 => ∃ b, c = .seq (.block [.addSp .x29 0]) b ∧ goFnOk (framed (framed b)) = true ∧ sideAll (fun i => !i.writesDit) b = true
  | _ => False

theorem goFnOk_unframed {b : Prog isa} (hf : isFrame b = false) (hd : dataOf b = 0) (hc : calls b = false) (h : goOk 0 b = true) :
    goFnOk b = true := by
  cases b with
  | frame => cases hf
  | _ => simp only [goFnOk, hd, hc, h, beq_self_eq_true, Bool.not_false, Bool.and_self]

theorem goSide_ok : ∀ (c : Prog isa) (st k : Nat), goSide c st k = true → GoSide c k st
  | .block is, st, k, h => by
    simp only [goSide, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [Code.allInstrs_eq, List.all_eq_true] at h
    refine ⟨?_, ?_⟩
    · rw [goOk, List.all_eq_true]; exact fun i hi => (slotI_of_noDit (h i hi)).1
    · rw [sideAll, Code.allInstrs_eq, List.all_eq_true]; exact fun i hi => (slotI_of_noDit (h i hi)).2
  | .seq a b, st, k, h => by
    unfold goSide at h
    split at h
    · simp only [Bool.and_eq_true] at h
      have ha := goSide_ok a 0 k h.1.1; have hb := goSide_ok b 0 k h.1.2
      exact ⟨by rw [goOk, ha.1, hb.1, h.2]; rfl, by rw [sideAll, ha.2, hb.2]; rfl⟩
    · rw [Bool.and_eq_true] at h
      refine ⟨b, by rw [of_setsFp h.1], ?_⟩
      have h := h.2
      split at h
      · exact goSide_ok b 3 0 h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        have hb := goSide_ok b 0 0 h.2
        exact ⟨goFnOk_one h.1 hb.1, hb.2⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have hb := goSide_ok b 0 (dataOf b) h.2.2
      exact ⟨b, by rw [of_setsFp h.1], goFnOk_two h.2.1.1 h.2.1.2 hb.1, hb.2⟩
    · cases h
  | .ite c a b, st, k, h => by
    simp only [goSide, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, hc⟩, ha⟩, hb⟩ := h
    have ha := goSide_ok a 0 k ha; have hb := goSide_ok b 0 k hb
    exact ⟨by rw [goOk, hc, ha.1, hb.1]; rfl, by rw [sideAll, ha.2, hb.2]; rfl⟩
  | .loop b c, st, k, h => by
    simp only [goSide, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, hc⟩, hb⟩, hd⟩ := h
    have hb := goSide_ok b 0 k hb
    exact ⟨by rw [goOk, hc, hb.1, hd]; rfl, by rw [sideAll, hb.2]⟩
  | .call n b, st, k, h => by
    simp only [goSide, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    split at h
    · have hb := goSide_ok b 1 0 h
      exact ⟨by rw [goOk_call, hb.1]; rfl, by rw [sideAll, hb.2]⟩
    · rename_i hf
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      have hb := goSide_ok b 0 0 h.2
      exact ⟨by rw [goOk_call, goFnOk_unframed (Bool.eq_false_iff.mpr hf) h.1.1 h.1.2 hb.1]; rfl, by rw [sideAll, hb.2]⟩
  | .frame i b j, st, k, h => by
    unfold goSide at h
    split at h
    · rw [Bool.and_eq_true] at h
      obtain ⟨hi, hb⟩ := h
      unfold allocOk at hi
      split at hi
      · have hb := goSide_ok b 0 _ hb
        exact ⟨by rw [goOk, hi]; exact hb.1, sideAll_frame rfl hb.2 rfl⟩
      · cases hi
    · split at h
      · rename_i hr
        obtain ⟨rfl, rfl⟩ := of_isRecord hr
        obtain ⟨b, rfl, hb, hs⟩ := goSide_ok b 2 0 h
        exact ⟨hb, by rw [← sideAll_framed] at hs; exact hs⟩
      · unfold leafFn at h
        split at h
        · rw [Bool.and_eq_true] at h
          exact ⟨by rw [goFnOk]; exact h.1, sideAll_frame rfl (by rw [sideAll]; exact h.2) rfl⟩
        · cases h
    · rw [Bool.and_eq_true] at h
      obtain ⟨rfl, rfl⟩ := of_isRecord h.1
      obtain ⟨b, rfl, hb, hs⟩ := goSide_ok b 4 0 h.2
      exact ⟨hb, by rw [← sideAll_framed] at hs; exact hs⟩
    · cases h
  | .icall .., _, _, h => by cases h

kernel_fn goSide

/-- What `goFnOk` asks, of each kind of function, for code `f` makes of the function's that
keeps its data and what it calls. -/
theorem goFnOk_map {f : Prog isa → Prog isa} (hf : ∀ i b j, f (.frame i b j) = .frame i (f b) j)
    (hs : ∀ a b, f (.seq a b) = .seq (f a) (f b)) (hb : ∀ is, f (.block is) = .block is)
    (hd : ∀ b, dataOf (f b) = dataOf b) (hc : ∀ b, calls b = false → f b = b) {b : Prog isa}
    (ih : ∀ b' k, sizeOf b' < sizeOf b → goOk k b' = true → goOk k (f b') = true) (h : goFnOk b = true) :
    goFnOk (f b) = true := by
  cases hcb : calls b
  · rw [hc b hcb]; exact h
  have g := goFnShape h
  generalize goFn b = x at g
  cases g with
  | two h₁ h₂ h₃ =>
    rename_i b
    have h₄ := ih b _ (by simp only [framed, Code.frame.sizeOf_spec, Code.seq.sizeOf_spec]; omega_arith) h₃
    have h₅ := hd b
    rw [show f (framed (framed b)) = framed (framed (f b)) by simp only [framed, hf, hs, hb]]
    exact goFnOk_two (by rw [h₅]; exact h₁) (by rw [h₅]; exact h₂) (by rw [h₅]; exact h₄)
  | one h₁ h₂ =>
    rename_i b
    have h₄ := ih b _ (by simp only [framed, Code.frame.sizeOf_spec, Code.seq.sizeOf_spec]; omega_arith) h₂
    rw [show f (framed b) = framed (f b) by simp only [framed, hf, hs, hb]]
    exact goFnOk_one ((hd b).trans h₁) h₄
  | leaf => cases hcb
  | plain _ h₂ => rw [h₂] at hcb; cases hcb

/-! ## `Code.fill2` -/

theorem dataOf_fill2 {a b : Prog isa} (ha : dataOf a = 0) (hb : dataOf b = 0) :
    ∀ e : Prog isa, dataOf (Code.fill2 a b e) = dataOf e
  | .block _ => rfl
  | .seq x y | .ite _ x y => by simp only [Code.fill2, dataOf, dataOf_fill2 ha hb x, dataOf_fill2 ha hb y]
  | .loop x _ => dataOf_fill2 ha hb x
  | .call _ _ => by unfold Code.fill2; split <;> first | exact ha | exact hb | rfl
  | .frame i x _ => by cases i <;> simp only [Code.fill2, dataOf, dataOf_fill2 ha hb x]
  | .icall .. => rfl

theorem fill2_of_calls {a b : Prog isa} : ∀ e : Prog isa, calls e = false → Code.fill2 a b e = e
  | .block _, _ => rfl
  | .seq x y, h | .ite _ x y, h => by
    simp only [calls, Bool.or_eq_false_iff] at h
    simp only [Code.fill2, fill2_of_calls x h.1, fill2_of_calls y h.2]
  | .loop x _, h | .frame _ x _, h => by simp only [Code.fill2, fill2_of_calls x h]
  | .call .., h | .icall .., h => by cases h

theorem goOk_fill2 {a b : Prog isa} (ha : goOk 0 a = true) (hb : goOk 0 b = true) (hda : dataOf a = 0)
    (hdb : dataOf b = 0) : ∀ (e : Prog isa) (k : Nat), goOk k e = true → goOk k (Code.fill2 a b e) = true
  | .block _, _, h => h
  | .seq x y, k, h => by
    simp only [goOk, Bool.and_eq_true] at h
    simp only [Code.fill2, goOk, dataOf_fill2 hda hdb, goOk_fill2 ha hb hda hdb x k h.1.1,
      goOk_fill2 ha hb hda hdb y k h.1.2, h.2, Bool.and_true]
  | .ite _ x y, k, h => by
    simp only [goOk, Bool.and_eq_true] at h
    simp only [Code.fill2, goOk, goOk_fill2 ha hb hda hdb x k h.1.2, goOk_fill2 ha hb hda hdb y k h.2, h.1.1,
      Bool.and_true]
  | .loop x _, k, h => by
    simp only [goOk, Bool.and_eq_true] at h
    simp only [Code.fill2, goOk, dataOf_fill2 hda hdb, goOk_fill2 ha hb hda hdb x k h.1.2, h.1.1, h.2, Bool.and_true]
  | .frame i x j, k, h => by
    unfold goOk at h
    split at h <;> rename_i e <;> cases e
    · simp only [Bool.and_eq_true] at h
      simp only [Code.fill2, goOk, goOk_fill2 ha hb hda hdb x _ h.2, h.1.1, h.1.2, Bool.and_true]
    · cases h
  | .call n x, k, h => by
    rw [goOk_call, Bool.and_eq_true] at h
    obtain rfl := beq_iff_eq.mp h.1
    unfold Code.fill2
    split
    · exact ha
    · exact hb
    · rw [goOk_call, goFnOk_map (f := Code.fill2 a b) (fun _ _ _ => by rw [Code.fill2]) (fun _ _ => by rw [Code.fill2])
        (fun _ => by rw [Code.fill2]) (dataOf_fill2 hda hdb) fill2_of_calls
        (fun b' k _ h => goOk_fill2 ha hb hda hdb b' k h) h.2]
      rfl
  | .icall .., _, h => h
termination_by e => sizeOf e
decreasing_by all_goals simp_wf; omega_arith

/-! ## `Code.fillCallsI` -/

theorem dataOf_fillCallsI (n : String) (b : Prog isa) : ∀ e : Prog isa, dataOf (Code.fillCallsI n b e) = dataOf e
  | .block _ => rfl
  | .seq x y | .ite _ x y => by simp only [Code.fillCallsI, dataOf, dataOf_fillCallsI n b x, dataOf_fillCallsI n b y]
  | .loop x _ => dataOf_fillCallsI n b x
  | .call _ _ => by unfold Code.fillCallsI; split <;> rfl
  | .frame i x _ => by cases i <;> simp only [Code.fillCallsI, dataOf, dataOf_fillCallsI n b x]
  | .icall .. => by unfold Code.fillCallsI; split <;> rfl

theorem fillCallsI_of_calls {n : String} {b : Prog isa} :
    ∀ e : Prog isa, calls e = false → Code.fillCallsI n b e = e
  | .block _, _ => rfl
  | .seq x y, h | .ite _ x y, h => by
    simp only [calls, Bool.or_eq_false_iff] at h
    simp only [Code.fillCallsI, fillCallsI_of_calls x h.1, fillCallsI_of_calls y h.2]
  | .loop x _, h | .frame _ x _, h => by simp only [Code.fillCallsI, fillCallsI_of_calls x h]
  | .call .., h | .icall .., h => by cases h

theorem goOk_fillCallsI {n : String} {b : Prog isa} (hb : goOk 0 (.call n b) = true) :
    ∀ (e : Prog isa) (k : Nat), goOk k e = true → goOk k (Code.fillCallsI n b e) = true
  | .block _, _, h => h
  | .seq x y, k, h => by
    simp only [goOk, Bool.and_eq_true] at h
    simp only [Code.fillCallsI, goOk, dataOf_fillCallsI, goOk_fillCallsI hb x k h.1.1,
      goOk_fillCallsI hb y k h.1.2, h.2, Bool.and_true]
  | .ite _ x y, k, h => by
    simp only [goOk, Bool.and_eq_true] at h
    simp only [Code.fillCallsI, goOk, goOk_fillCallsI hb x k h.1.2, goOk_fillCallsI hb y k h.2, h.1.1, Bool.and_true]
  | .loop x _, k, h => by
    simp only [goOk, Bool.and_eq_true] at h
    simp only [Code.fillCallsI, goOk, dataOf_fillCallsI, goOk_fillCallsI hb x k h.1.2, h.1.1, h.2, Bool.and_true]
  | .frame i x j, k, h => by
    unfold goOk at h
    split at h <;> rename_i e <;> cases e
    · simp only [Bool.and_eq_true] at h
      simp only [Code.fillCallsI, goOk, goOk_fillCallsI hb x _ h.2, h.1.1, h.1.2, Bool.and_true]
    · cases h
  | .call m x, k, h => by
    rw [goOk_call, Bool.and_eq_true] at h
    obtain rfl := beq_iff_eq.mp h.1
    unfold Code.fillCallsI
    split
    · exact hb
    · rw [goOk_call, goFnOk_map (f := Code.fillCallsI n b) (fun _ _ _ => by rw [Code.fillCallsI])
        (fun _ _ => by rw [Code.fillCallsI]) (fun _ => by rw [Code.fillCallsI]) (dataOf_fillCallsI n b)
        fillCallsI_of_calls (fun b' k _ h => goOk_fillCallsI hb b' k h) h.2]
      rfl
  | .icall i m x y, k, h => by
    rw [goOk_icall] at h
    simp only [Bool.and_eq_true] at h
    obtain rfl := beq_iff_eq.mp h.1.1.1
    have hy := goOk_fillCallsI hb y 0 h.2
    unfold Code.fillCallsI
    split
    · rw [goOk_icall, goFnOk_of_goOk hb, h.1.2, hy]; rfl
    · rw [goOk_icall, h.1.1.2, h.1.2, hy]; rfl
termination_by e => sizeOf e
decreasing_by all_goals simp_wf; omega_arith

/-! ## Code whose functions save frame records (`recordCalls`) -/

/-- Whether `toGo` knows the frames of `recordCalls d c (lf := true)`: what `plain` asks, of code that loads
nothing through the stack pointer, in which at most `d` functions without a record are nested in one another. -/
def recOk : Nat → Prog isa → Bool
  | _, .block is => is.all plainI
  | d, .seq a b => recOk d a && recOk d b
  | d, .ite c a b => plainC c && recOk d a && recOk d b
  | d, .loop b c => plainC c && recOk d b
  | d, .call _ (.frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16)) => recOk d b
  | _, .call _ (.frame (.alloc m) (.block is) (.free m')) =>
    leafOk (.frame (.alloc m) (.block is) (.free m')) && decide (m ≤ 224)
  | d, .call _ b => (!calls b || decide (0 < d)) && recOk (d - 1) b
  | d, .icall i _ (.frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16)) nx =>
    plainT i && recOk d b && recOk d nx
  | d, .icall i _ b nx => plainT i && ((!calls b || decide (0 < d)) && recOk (d - 1) b) && recOk d nx
  | _, .frame .. => false

theorem recOk_mono : ∀ {c : Prog isa} {d e : Nat}, d ≤ e → recOk d c = true → recOk e c = true := by
  intro c d e hd h
  fun_induction recOk d c generalizing e with
  | case1 => exact h
  | case2 _ _ _ ih₁ ih₂ =>
    rw [Bool.and_eq_true] at h
    rw [recOk, ih₁ hd h.1, ih₂ hd h.2]; rfl
  | case3 _ _ _ _ ih₁ ih₂ =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    rw [recOk, h.1.1, ih₁ hd h.1.2, ih₂ hd h.2]; rfl
  | case4 _ _ _ ih =>
    rw [Bool.and_eq_true] at h
    rw [recOk, h.1, ih hd h.2]; rfl
  | case5 _ _ _ ih => rw [recOk]; exact ih hd h
  | case6 => rw [recOk]; exact h
  | case7 d _ b _ _ ih =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rw [recOk, ih (Nat.sub_le_sub_right hd 1) h.2, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
    · exact h.1.imp id fun h => Nat.lt_of_lt_of_le h hd
    all_goals assumption
  | case8 _ _ _ _ _ ih₁ ih₂ =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    rw [recOk, h.1.1, ih₁ hd h.1.2, ih₂ hd h.2]; rfl
  | case9 d _ _ b _ _ ih₁ ih₂ =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rw [recOk, h.1.1, ih₁ (Nat.sub_le_sub_right hd 1) h.1.2.2, ih₂ hd h.2, Bool.and_true, Bool.true_and, Bool.and_true,
      Bool.or_eq_true, decide_eq_true_eq]
    · exact h.1.2.1.imp id fun h => Nat.lt_of_lt_of_le h hd
    all_goals assumption
  | case10 => cases h

/-- What `recOk` asks of a function called. -/
inductive RecFn (d : Nat) : Prog isa → Prop
  | framed {b : Prog isa} (h : recOk d b = true) : RecFn d (framed b)
  | leaf {m : Nat} {is : List Instr} (h₁ : leafOk (.frame (.alloc m) (.block is) (.free m)) = true) (h₂ : m ≤ 224) :
    RecFn d (.frame (.alloc m) (.block is) (.free m))
  | plain {b : Prog isa} (h₁ : calls b = false ∨ 0 < d) (h₂ : recOk (d - 1) b = true) : RecFn d b

theorem recFn_call {d : Nat} {n : String} {b : Prog isa} (h : recOk d (.call n b) = true) : RecFn d b := by
  unfold recOk at h
  split at h <;> rename_i e <;> cases e
  · exact .framed h
  · rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h₁, h₂⟩ := h
    have e := h₁
    rw [leafOk, Bool.and_eq_true, beq_iff_eq] at e
    obtain rfl := e.1
    exact .leaf h₁ h₂
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact .plain h.1 h.2

theorem recFn_icall {d : Nat} {i : Instr} {n : String} {b nx : Prog isa} (h : recOk d (.icall i n b nx) = true) :
    plainT i = true ∧ RecFn d b ∧ isLeaf b = false ∧ recOk d nx = true := by
  unfold recOk at h
  split at h <;> rename_i e <;> cases e
  · simp only [Bool.and_eq_true] at h
    exact ⟨h.1.1, .framed h.1.2, rfl, h.2⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    refine ⟨h.1.1, .plain h.1.2.1 h.1.2.2, ?_, h.2⟩
    have := h.1.2.2
    unfold isLeaf
    split
    · cases this
    · rfl

theorem plain_of_recOk {c : Prog isa} {d : Nat} (h : recOk d c = true) : plain c .rust true = true := by
  have hb {is : List Instr} (h : is.all plainI = true) : is.all (fun i => plainI i || argI i) = true := by
    rw [List.all_eq_true] at h ⊢
    exact fun i hi => by rw [h i hi]; rfl
  fun_induction recOk d c with
  | case1 => exact hb h
  | case2 _ _ _ ih₁ ih₂ =>
    rw [Bool.and_eq_true] at h
    rw [plain, ih₁ h.1, ih₂ h.2]; rfl
  | case3 _ _ _ _ ih₁ ih₂ =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    rw [plain, h.1.1, ih₁ h.1.2, ih₂ h.2]; rfl
  | case4 _ _ _ ih =>
    rw [Bool.and_eq_true] at h
    rw [plain, h.1, ih h.2]; rfl
  | case5 _ _ _ ih => rw [plain, ih h]; rfl
  | case6 =>
    rw [Bool.and_eq_true] at h
    rw [plain, h.1]; rfl
  | case7 _ _ _ _ _ ih =>
    rw [Bool.and_eq_true] at h
    exact plain_call_of (ih h.2)
  | case8 _ _ _ _ _ ih₁ ih₂ =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    rw [plain, h.1.1, ih₁ h.1.2, ih₂ h.2]; rfl
  | case9 _ _ _ _ _ _ ih₁ ih₂ =>
    simp only [Bool.and_eq_true] at h
    exact plain_icall_of (by rw [h.1.1, ih₁ h.1.2.2, ih₂ h.2]; rfl)
  | case10 => cases h

theorem isLeaf_of_recOk {c : Prog isa} {d : Nat} (h : recOk d c = true) : isLeaf c = false := by
  unfold isLeaf
  split
  · cases h
  · rfl

theorem dataOf_of_recOk : ∀ {c : Prog isa} {d : Nat}, recOk d c = true → dataOf c = 0
  | .block _, _, _ | .call .., _, _ | .icall .., _, _ => rfl
  | .seq a b, _, h => by
    rw [recOk, Bool.and_eq_true] at h
    rw [dataOf, dataOf_of_recOk h.1, dataOf_of_recOk h.2]; rfl
  | .ite _ a b, _, h => by
    rw [recOk, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [dataOf, dataOf_of_recOk h.1.2, dataOf_of_recOk h.2]; rfl
  | .loop b _, _, h => by
    rw [recOk, Bool.and_eq_true] at h
    exact (dataOf_of_recOk h.2 : dataOf b = 0)
  | .frame .., _, h => by cases h

theorem shifted_plain {is : List Instr} (h : is.all plainI = true) : ∀ j, shifted j is = is
  | 0 => rfl
  | j + 1 => by
    refine (List.map_congr_left fun i hi => ?_).trans (List.map_id is)
    have := List.all_eq_true.mp h i hi
    cases i <;> first | rfl | cases this

theorem all_slotI_of_plain {is : List Instr} (h : is.all plainI = true) : is.all slotI = true := by
  rw [List.all_eq_true] at h ⊢
  intro i hi
  have := h i hi
  cases i <;> first | exact this | cases this

theorem calls_recordWith {f : Nat → Prog isa → Prog isa} {j : Nat} :
    ∀ c, calls (recordWith f [] .rust true j c) = calls c
  | .block _ | .call .. | .icall .. => rfl
  | .seq a b | .ite _ a b => by simp only [recordWith, calls, calls_recordWith a, calls_recordWith b]
  | .loop b _ | .frame _ b _ => calls_recordWith b

theorem calls_recordNone {j : Nat} : ∀ c, calls (recordNone j c) = calls c
  | .block _ | .call .. | .icall .. => rfl
  | .seq a b | .ite _ a b => by simp only [recordNone, calls, calls_recordNone a, calls_recordNone b]
  | .loop b _ | .frame _ b _ => calls_recordNone b

theorem goFnOk_plain {b : Prog isa} (hl : isLeaf b = false) (h₁ : dataOf b = 0) (h₂ : calls b = false)
    (h₃ : goOk 0 b = true) : goFnOk b = true := by
  unfold goFnOk
  split
  · cases h₃
  · cases h₃
  · cases hl
  · rw [h₁, h₂, h₃]; rfl

/-- `toGo` knows the frames of `g c`, for `g` that gives some of the functions `c` calls a record. -/
private theorem goOk_rec {d j : Nat} {g : Prog isa → Prog isa} {fi : String → Prog isa → Prog isa}
    (hb : ∀ is, g (.block is) = .block (shifted j is)) (hs : ∀ a b, g (.seq a b) = .seq (g a) (g b))
    (hi : ∀ c a b, g (.ite c a b) = .ite c (g a) (g b)) (hl : ∀ b c, g (.loop b c) = .loop (g b) c)
    (hf : ∀ i b k, g (.frame i b k) = .frame i (g b) k)
    (hc : ∀ n b, g (.call n b) = .call n (if isLeaf b then b else fi n b))
    (hx : ∀ i n b nx, g (.icall i n b nx) = .icall i n (fi n b) (g nx)) (hcalls : ∀ c, calls (g c) = calls c)
    (h₁ : ∀ n b, calls b = false → fi n b = g b) (h₂ : ∀ n b, fi n (framed b) = g (framed b))
    (h₃ : ∀ n b, calls b = true → 0 < d → recOk (d - 1) b = true →
      ∃ b', fi n b = framed b' ∧ dataOf b' = 0 ∧ goOk 0 b' = true) :
    ∀ c, recOk d c = true → dataOf (g c) = 0 ∧ goOk 0 (g c) = true := by
  have fn (n : String) (b : Prog isa) (ih : ∀ b', sizeOf b' ≤ sizeOf b → recOk d b' = true → dataOf (g b') = 0 ∧ goOk 0 (g b') = true)
      (hL : isLeaf b = false) (h : RecFn d b) : goFnOk (fi n b) = true := by
    cases h with
    | framed h =>
      rename_i b
      obtain ⟨e₁, e₂⟩ := ih b (by simp only [framed, Code.frame.sizeOf_spec, Code.seq.sizeOf_spec]; omega_arith) h
      rw [h₂, framed, hf, hs, hb, show shifted j [.addSp .x29 0] = [.addSp .x29 0] by cases j <;> rfl]
      exact goFnOk_one e₁ e₂
    | leaf => cases hL
    | plain h h' =>
      cases hcb : calls b
      · obtain ⟨e₁, e₂⟩ := ih b (Nat.le_refl _) (recOk_mono (Nat.sub_le _ _) h')
        rw [h₁ n b hcb]
        exact goFnOk_plain (by cases b <;> first | cases h' | (first | rw [hb] | rw [hs] | rw [hi] | rw [hl] | rw [hc] | rw [hx]) <;> rfl) e₁ ((hcalls b).trans hcb) e₂
      · obtain ⟨b', e, e₁, e₂⟩ := h₃ n b hcb (h.resolve_left (by rw [hcb]; decide)) h'
        rw [e]
        exact goFnOk_one e₁ e₂
  intro c
  induction hn : sizeOf c using Nat.strongRecOn generalizing c with
  | ind n ih =>
  subst hn
  intro h
  cases c with
  | block is =>
    rw [hb, shifted_plain h]
    exact ⟨rfl, all_slotI_of_plain h⟩
  | seq a b =>
    rw [recOk, Bool.and_eq_true] at h
    have ha := ih _ (by simp only [Code.seq.sizeOf_spec]; omega_arith) a rfl h.1
    have hb := ih _ (by simp only [Code.seq.sizeOf_spec]; omega_arith) b rfl h.2
    rw [hs, dataOf, goOk, ha.1, ha.2, hb.1, hb.2]
    exact ⟨rfl, rfl⟩
  | ite c a b =>
    rw [recOk, Bool.and_eq_true, Bool.and_eq_true] at h
    have ha := ih _ (by simp only [Code.ite.sizeOf_spec]; omega_arith) a rfl h.1.2
    have hb := ih _ (by simp only [Code.ite.sizeOf_spec]; omega_arith) b rfl h.2
    rw [hi, dataOf, goOk, ha.1, ha.2, hb.1, hb.2, h.1.1]
    exact ⟨rfl, rfl⟩
  | loop b c =>
    rw [recOk, Bool.and_eq_true] at h
    have hb := ih _ (by simp only [Code.loop.sizeOf_spec]; omega_arith) b rfl h.2
    rw [hl, dataOf, goOk, hb.1, hb.2, h.1]
    exact ⟨rfl, rfl⟩
  | frame => cases h
  | call n b =>
    rw [hc]
    refine ⟨rfl, ?_⟩
    rw [goOk_call]
    have h := recFn_call h
    cases hL : isLeaf b
    · rw [ite_eq_right Bool.false_ne_true, fn n b (fun b' hb' => ih _ (by simp only [Code.call.sizeOf_spec]; omega_arith) b' rfl) hL h]
      rfl
    · rw [ite_eq_left rfl]
      cases h with
      | framed => cases hL
      | leaf h₁ h₂ => rw [goFnOk, h₁, decide_eq_true h₂]; rfl
      | plain _ h => rw [isLeaf_of_recOk h] at hL; cases hL
  | icall i n b x =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := recFn_icall h
    have hx' := ih _ (by simp only [Code.icall.sizeOf_spec]; omega_arith) x rfl h₄
    rw [hx]
    refine ⟨rfl, ?_⟩
    rw [goOk_icall, h₁, hx'.2, fn n b (fun b' hb' => ih _ (by simp only [Code.icall.sizeOf_spec]; omega_arith) b' rfl) h₃ h₂]
    rfl

theorem goOk_recordFrom : ∀ (d j : Nat), d + j ≤ 1022 → ∀ c, recOk d c = true →
    dataOf (recordFrom [] .rust true d j c) = 0 ∧ goOk 0 (recordFrom [] .rust true d j c) = true
  | 0, j, _ => by
    have e : ∀ j c, recordFrom [] .rust true 0 j c = recordNone j c := fun
      | 0, c => (recordNone_zero c).symm
      | _ + 1, _ => rfl
    intro c
    rw [e]
    exact goOk_rec (d := 0) (g := recordNone j) (fi := fun _ => recordNone j) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) calls_recordNone (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ h => absurd h (Nat.lt_irrefl _)) c
  | d + 1, j, hj => by
    have hj' : decide (j < 1022) = true := decide_eq_true (by omega_using [hj])
    refine goOk_rec (d := d + 1) (g := recordWith (recordFrom [] .rust true d) [] .rust true j)
      (fi := fun n b => if calls b && plain b .rust true && !([] : List String).contains n && decide (j < 1022) then
        framedAs .rust (recordFrom [] .rust true d (j + 1) b) else recordWith (recordFrom [] .rust true d) [] .rust true j b)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) calls_recordWith ?_ ?_ ?_
    · intro n b h
      rw [h]; rfl
    · intro n b
      rw [show plain (framed b) .rust true = false from rfl, Bool.and_false]; rfl
    · intro n b h _ h'
      rw [h, plain_of_recOk h', hj']
      exact ⟨_, rfl, goOk_recordFrom d (j + 1) (by omega_using [hj]) b h'⟩

/-- Code without frames calls no block with a frame of its own, which `lf` lets `plain` allow. -/
private theorem plain_lf {c : Prog isa} (h : c.noFrames = true) : plain c = plain c .rust true := by
  induction c with
  | block => rfl
  | seq a b iha ihb | ite _ a b iha ihb =>
    rw [Code.noFrames, Bool.and_eq_true] at h
    rw [plain, plain, iha h.1, ihb h.2]
  | loop b _ ih => rw [plain, plain, ih h]
  | frame => cases h
  | call n b ih =>
    cases b with
    | frame => cases h
    | _ => exact ih h
  | icall i n b nx ihb ihn =>
    rw [Code.noFrames, Bool.and_eq_true] at h
    cases b with
    | frame => cases h.1
    | _ =>
      exact (congrArg (fun x => plainT i && x && plain nx) (ihb h.1)).trans (congrArg (fun y => plainT i && _ && y) (ihn h.2))

private theorem recordWith_lf {f g : Nat → Prog isa → Prog isa} (hf : ∀ j c, c.noFrames = true → f j c = g j c) {j : Nat} {c : Prog isa}
    (h : c.noFrames = true) : recordWith f [] .rust false j c = recordWith g [] .rust true j c := by
  induction c with
  | block => rfl
  | seq a b iha ihb | ite _ a b iha ihb =>
    rw [Code.noFrames, Bool.and_eq_true] at h
    rw [recordWith, recordWith, iha h.1, ihb h.2]
  | loop b _ ih => rw [recordWith, recordWith, ih h]
  | frame => cases h
  | call n b ih => rw [recordWith, recordWith, ih h, hf (j + 1) b h, plain_lf (c := b) h]
  | icall i n b nx ihb ihn =>
    rw [Code.noFrames, Bool.and_eq_true] at h
    rw [recordWith, recordWith, ihb h.1, ihn h.2, hf (j + 1) b h.1, plain_lf h.1]

private theorem recordFrom_lf : ∀ (d j : Nat) (c : Prog isa), c.noFrames = true →
    recordFrom [] .rust false d j c = recordFrom [] .rust true d j c
  | 0, 0, _, _ | 0, _ + 1, _, _ => rfl
  | d + 1, _, _, h => recordWith_lf (recordFrom_lf d) h

/-- Whether `goEntry` knows the frames of `recordCalls d c`: asked of `c`, a literal the kernel reads, which may keep data in
a frame of its own, but not of the code with the records, which the kernel would make first. -/
def goCallsOk (d : Nat) : Prog isa → Bool
  | .frame (.alloc n) (.seq (.block is) c) (.free m) =>
    n == m && n % 16 == 0 && decide (n ≤ 208) && is.all slotI && c.noFrames && recOk d c
  | c => c.noFrames && recOk d c

theorem goable_recordCalls {d : Nat} {c : Prog isa} (hd : d ≤ 1022) (h : goCallsOk d c = true) :
    goable (recordCalls d c) = true := by
  have hr {c : Prog isa} (hf : c.noFrames = true) (h : recOk d c = true) := recordFrom_lf d 0 c hf ▸ goOk_recordFrom d 0 hd c h
  unfold goCallsOk at h
  split at h
  · next n is c m =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, h16⟩, hn⟩, hs⟩, hf⟩, hc⟩ := h
    obtain ⟨h₁, h₂⟩ := hr hf hc
    have e : recordCalls d (.frame (.alloc n) (.seq (.block is) c) (.free n)) =
        .frame (.alloc n) (.seq (.block is) (recordFrom [] .rust false d 0 c)) (.free n) := by cases d <;> rfl
    have hD : dataOf (.frame (.alloc n) (.seq (.block is) (recordFrom [] .rust false d 0 c)) (.free n) : Prog isa) = n := by
      rw [dataOf, dataOf, h₁]; rfl
    rw [goable, e, hD, goOk, goOk, goOk, h₁, Nat.sub_self, h₂, hs, h16, decide_eq_true hn, decide_eq_true (Nat.le_refl n), beq_self_eq_true n]
    rfl
  · rw [Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := hr h.1 h.2
    rw [goable, recordCalls, h₁, h₂]; rfl

theorem recOk_call_of {d : Nat} {n : String} {b : Prog isa} (h₁ : calls b = false ∨ 0 < d) (h₂ : recOk (d - 1) b = true) :
    recOk d (.call n b) = true := by
  unfold recOk
  split <;> rename_i e <;> cases e
  · cases h₂
  · cases h₂
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    exact ⟨h₁, h₂⟩

theorem recOk_icall_of {d : Nat} {i : Instr} {n : String} {b nx : Prog isa} (hi : plainT i = true) (hx : recOk d nx = true)
    (hl : isLeaf b = false) (h : recOk d (.call n b) = true) : recOk d (.icall i n b nx) = true := by
  cases recFn_call h with
  | framed h' => rw [framed, recOk, hi, h', hx]; rfl
  | leaf => cases hl
  | plain h₁ h₂ =>
    unfold recOk
    split <;> rename_i e <;> cases e
    · cases h₂
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      exact ⟨⟨hi, h₁, h₂⟩, hx⟩

theorem recOk_fillCallsI {n : String} {b : Prog isa} (hl : isLeaf b = false) (hb : recOk 0 (.call n b) = true) {d : Nat}
    {e : Prog isa} (h : recOk d e = true) : recOk d (Code.fillCallsI n b e) = true := by
  have fn {d : Nat} {m : String} {x : Prog isa} (ih : recOk (d - 1) x = true → recOk (d - 1) (Code.fillCallsI n b x) = true)
      (h : (!calls x || decide (0 < d)) = true ∧ recOk (d - 1) x = true) : recOk d (.call m (Code.fillCallsI n b x)) = true := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact recOk_call_of (h.1.imp (fun h => by rw [fillCallsI_of_calls x h, h]) id) (ih h.2)
  fun_induction recOk d e with
  | case1 => exact h
  | case2 _ _ _ ih₁ ih₂ =>
    rw [Bool.and_eq_true] at h
    rw [Code.fillCallsI, recOk, ih₁ h.1, ih₂ h.2]; rfl
  | case3 _ _ _ _ ih₁ ih₂ =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Code.fillCallsI, recOk, h.1.1, ih₁ h.1.2, ih₂ h.2]; rfl
  | case4 _ _ _ ih =>
    rw [Bool.and_eq_true] at h
    rw [Code.fillCallsI, recOk, h.1, ih h.2]; rfl
  | case5 _ _ _ ih =>
    unfold Code.fillCallsI
    split
    · exact recOk_mono (Nat.zero_le _) hb
    · show recOk _ (.call _ (framed (Code.fillCallsI n b _))) = true
      rw [framed, recOk]; exact ih h
  | case6 =>
    unfold Code.fillCallsI
    split
    · exact recOk_mono (Nat.zero_le _) hb
    · show recOk _ (.call _ (.frame (.alloc _) (.block _) (.free _))) = true
      rw [recOk]; exact h
  | case7 _ _ _ _ _ ih =>
    rw [Bool.and_eq_true] at h
    unfold Code.fillCallsI
    split
    · exact recOk_mono (Nat.zero_le _) hb
    · exact fn ih h
  | case8 _ _ _ _ _ _ ih₂ =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    unfold Code.fillCallsI
    split
    · exact recOk_icall_of h.1.1 (ih₂ h.2) hl (recOk_mono (Nat.zero_le _) hb)
    · rw [recOk, h.1.1, h.1.2, ih₂ h.2]; rfl
  | case9 _ _ _ _ _ _ _ ih₂ =>
    simp only [Bool.and_eq_true] at h
    unfold Code.fillCallsI
    split
    · exact recOk_icall_of h.1.1 (ih₂ h.2) hl (recOk_mono (Nat.zero_le _) hb)
    · exact recOk_icall_of h.1.1 (ih₂ h.2) (isLeaf_of_recOk h.1.2.2)
        (recOk_call_of (by simpa only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] using h.1.2.1) h.1.2.2)
  | case10 => cases h

end VG.AArch64
