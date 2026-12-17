module

public import VerifiedGarbage.Impl.X86_64Parts
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.Merge
import VerifiedGarbage.Proof.Framework.Semantics

/-! # Code in parts, on x86-64: called or in place

With its calls inlined, code whose parts are called (`callParts`,
`Impl/X86_64Parts.lean`) runs as the code with them in place, and leaks the
same (`SameRuns.callParts`): so it is correct (`WP.same`) and constant time
(`ConstantTime.of_same`) if that is. -/

@[expose] public section

namespace VG.X86_64

/-- Every run of `a` is one of `b`, which leaks the same. -/
def SameRuns (a b : Prog isa) : Prop := ∀ s t s', Exec isa a s t s' → Exec isa b s t s'

theorem SameRuns.refl (a : Prog isa) : SameRuns a a := fun _ _ _ h => h

theorem SameRuns.trans {a b c : Prog isa} (h : SameRuns a b) (h' : SameRuns b c) : SameRuns a c :=
  fun s t s' e => h' s t s' (h s t s' e)

theorem SameRuns.seq {a a' b b' : Prog isa} (ha : SameRuns a a') (hb : SameRuns b b') :
    SameRuns (.seq a b) (.seq a' b') := by
  intro s t s' h
  cases h with
  | seq h₁ h₂ => exact .seq (ha _ _ _ h₁) (hb _ _ _ h₂)

theorem SameRuns.ite {c : Cond} {a a' b b' : Prog isa} (ha : SameRuns a a') (hb : SameRuns b b') :
    SameRuns (.ite c a b) (.ite c a' b') := by
  intro s t s' h
  cases h with
  | iteT hc h => exact .iteT hc (ha _ _ _ h)
  | iteF hc h => exact .iteF hc (hb _ _ _ h)

theorem SameRuns.loop {c : Cond} {a a' : Prog isa} (ha : SameRuns a a') : SameRuns (.loop a c) (.loop a' c) := by
  intro s t s' h
  generalize hp : (Code.loop a c : Prog isa) = p at h
  induction h with
  | loopExit h hc => cases hp; exact .loopExit (ha _ _ _ h) hc
  | loopNext h hc _ _ ih => cases hp; exact .loopNext (ha _ _ _ h) hc (ih rfl)
  | _ => cases hp

/-- A block split in two. -/
theorem SameRuns.split (l l' : List Instr) : SameRuns (.block (l ++ l')) (.seq (.block l) (.block l')) :=
  fun _ _ _ h => Exec.block_append.mp h

/-- `a` then `b`, as one block if `a` is a block and `b` a call of one, then a block. -/
def joinSeq : Prog isa → Prog isa → Prog isa
  | .block x, .seq (.call _ (.block l)) (.block y) => .block (x ++ (l ++ y))
  | a, b => .seq a b

/-- `c` with the code of the calls of `callParts` in place, in one block with the
code around them. -/
def _root_.VG.Code.joinCalls : Prog isa → Prog isa
  | .block l => .block l
  | .seq a b => joinSeq a.joinCalls b.joinCalls
  | .ite c t e => .ite c t.joinCalls e.joinCalls
  | .loop b c => .loop b.joinCalls c
  | .call n b => .call n b.joinCalls
  | .frame i b j => .frame i b.joinCalls j
  | .icall i n b nx => .icall i n b nx

theorem SameRuns.frame {i j : Instr} {a a' : Prog isa} (h : SameRuns a a') : SameRuns (.frame i a j) (.frame i a' j) := by
  intro s t s' e
  cases e with | frame h₁ hb h₂ => exact .frame h₁ (h _ _ _ hb) h₂

theorem SameRuns.joinSeq (a b : Prog isa) : SameRuns (joinSeq a b).inlineAll (Code.seq a b).inlineAll := by
  unfold X86_64.joinSeq
  split
  · exact (SameRuns.split _ _).trans ((SameRuns.refl _).seq (SameRuns.split _ _))
  · exact SameRuns.refl _

/-- With its calls inlined, code runs as it does with them in place (`Code.joinCalls`). -/
theorem SameRuns.joinCalls : ∀ c : Prog isa, SameRuns c.joinCalls.inlineAll c.inlineAll
  | .block _ => SameRuns.refl _
  | .seq a b => (SameRuns.joinSeq _ _).trans ((SameRuns.joinCalls a).seq (SameRuns.joinCalls b))
  | .ite _ t e => (SameRuns.joinCalls t).ite (SameRuns.joinCalls e)
  | .loop b _ => (SameRuns.joinCalls b).loop
  | .call _ b => SameRuns.joinCalls b
  | .frame _ b _ => (SameRuns.joinCalls b).frame
  | .icall .. => SameRuns.refl _

theorem SameRuns.of_joinCalls {a c : Prog isa} (h : c.joinCalls.inlineAll = a) : SameRuns a c.inlineAll :=
  h ▸ SameRuns.joinCalls c

/-- `joinSeq`, but only for calls of `n`. -/
def joinSeqTo (n : String) : Prog isa → Prog isa → Prog isa
  | .block x, .seq (.call m (.block l)) (.block y) =>
    if m = n then .block (x ++ (l ++ y)) else .seq (.block x) (.seq (.call m (.block l)) (.block y))
  | a, b => .seq a b

/-- `Code.joinCalls`, but only for the calls of `n`: the code of every other
call, and what is around it, as it was. -/
def _root_.VG.Code.joinCallsTo (n : String) : Prog isa → Prog isa
  | .block l => .block l
  | .seq a b => joinSeqTo n (a.joinCallsTo n) (b.joinCallsTo n)
  | .ite c t e => .ite c (t.joinCallsTo n) (e.joinCallsTo n)
  | .loop b c => .loop (b.joinCallsTo n) c
  | .call m b => .call m (b.joinCallsTo n)
  | .frame i b j => .frame i (b.joinCallsTo n) j
  | .icall i m b nx => .icall i m b nx

theorem SameRuns.joinSeqTo (n : String) (a b : Prog isa) :
    SameRuns (joinSeqTo n a b).inlineAll (Code.seq a b).inlineAll := by
  unfold X86_64.joinSeqTo
  split
  · split
    · exact (SameRuns.split _ _).trans ((SameRuns.refl _).seq (SameRuns.split _ _))
    · exact SameRuns.refl _
  · exact SameRuns.refl _

/-- With its calls inlined, code runs as it does with the calls of `n` in place. -/
theorem SameRuns.joinCallsTo (n : String) : ∀ c : Prog isa, SameRuns (c.joinCallsTo n).inlineAll c.inlineAll
  | .block _ => SameRuns.refl _
  | .seq a b => (SameRuns.joinSeqTo n _ _).trans ((SameRuns.joinCallsTo n a).seq (SameRuns.joinCallsTo n b))
  | .ite _ t e => (SameRuns.joinCallsTo n t).ite (SameRuns.joinCallsTo n e)
  | .loop b _ => (SameRuns.joinCallsTo n b).loop
  | .call _ b => SameRuns.joinCallsTo n b
  | .frame _ b _ => (SameRuns.joinCallsTo n b).frame
  | .icall .. => SameRuns.refl _

theorem SameRuns.of_joinCallsTo {n : String} {a c : Prog isa} (h : (c.joinCallsTo n).inlineAll = a) :
    SameRuns a c.inlineAll :=
  h ▸ SameRuns.joinCallsTo n c

theorem SameRuns.callPartsFrom : ∀ (ps : List Part) (acc : List Instr),
    SameRuns (.block (acc ++ flatParts ps)) (callPartsFrom acc ps).inlineAll
  | [], acc => by rw [flatParts, List.flatMap_nil, List.append_nil]; exact SameRuns.refl _
  | .code l :: ps, acc => by
    have := SameRuns.callPartsFrom ps (acc ++ l)
    rwa [List.append_assoc] at this
  | .fn _ l :: ps, acc =>
    (SameRuns.split acc (l ++ flatParts ps)).trans ((SameRuns.refl _).seq ((SameRuns.split l (flatParts ps)).trans
      ((SameRuns.refl _).seq (SameRuns.callPartsFrom ps []))))

/-- Parts run as their code in place, with the calls inlined. -/
theorem SameRuns.callParts (ps : List Part) : SameRuns (.block (flatParts ps)) (callParts ps).inlineAll :=
  SameRuns.callPartsFrom ps []

theorem WP.same {a b : Prog isa} (h : SameRuns a b) {s : State} {Q : State → Prop} (w : WP isa a s Q) : WP isa b s Q :=
  let ⟨t, s', he, hq⟩ := w
  ⟨t, s', h s _ s' he, hq⟩

/-- Code that runs as constant-time code does is constant time, where the latter's runs end. -/
theorem _root_.VG.ConstantTime.of_same {a b : Prog isa} (h : SameRuns a b) {pre : State → Prop}
    {pub : State → State → Prop} (hrun : ∀ s, pre s → ∃ t s', Exec isa a s t s')
    (hct : ConstantTime isa pre pub a) : ConstantTime isa pre pub b := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂
  obtain ⟨u₁, x₁, f₁⟩ := hrun s₁ h₁
  obtain ⟨u₂, x₂, f₂⟩ := hrun s₂ h₂
  obtain ⟨rfl, -⟩ := Exec.det e₁ (h _ _ _ f₁)
  obtain ⟨rfl, -⟩ := Exec.det e₂ (h _ _ _ f₂)
  exact hct s₁ s₂ _ _ _ _ h₁ h₂ hp f₁ f₂

/-- `Verified.of_inlineAll_ct` for code that runs as other code does. -/
theorem Verified.of_same_ct {b c : Prog isa} (hr : SameRuns b c.inlineAll) {d : Nat}
    (hc : c.InlineOkN d = true) (hD : 8 * d < 2 ^ 64) {k₀ k : Contract isa}
    (hcor : ∀ s, k₀.pre s → ∃ t s', Exec isa b s t s' ∧ abiPreserved s s' ∧ k₀.post s s')
    (hct : ConstantTime isa k₀.pre k₀.pub c) (himp : k₀.Implies k)
    (hclear : ∀ s, k.pre s → Clear (holeN (s.gpr .rsp) d) s)
    (hpost : ∀ s b hv u, k.pre s → k₀.post s b → k₀.post s (b.patch (holeN (s.gpr .rsp) d) hv u)) :
    Verified target c k :=
  Verified.of_inlineAll_ct hc hD (fun s hs =>
    let ⟨t, s', he, ha, hp⟩ := hcor s hs
    ⟨t, s', hr s _ s' he, ha, hp⟩) hct himp hclear hpost

end VG.X86_64
