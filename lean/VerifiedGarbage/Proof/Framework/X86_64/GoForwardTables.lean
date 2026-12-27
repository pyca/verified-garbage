module

public import VerifiedGarbage.Proof.Framework.X86_64.GoScratch
public import VerifiedGarbage.Proof.Framework.X86_64.TableFill
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubUpFill
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.KeepFp
import VerifiedGarbage.Proof.Framework.X86_64.ReduceClobbers

/-!
# A forwarding call in Go's frame record, for a function that takes tables of functions (x86-64)

`goVerifiedScrubbedForwardTabsUp` is `goVerifiedScrubbedForwardG`
(`GoScratch.lean`) for a function whose contract is under `Abi.withTables`
and which calls its tables' functions indirectly, cleaned up at the level
`sse` as `verifiedScrubbedAllUp` does (`ScrubUpFn.lean`): its code, which
reads its stack arguments where `abi` has them, runs as an internal function
called by `forwardG`, which copies them from inside the record.

What `Abi.withTables` adds to a contract (`Abi.tabsOk`, `Abi.tabsPub`) reads
the tables' words in the memory on entry, and the addresses of the
functions: the record and the forwarding keep both, given that the words of
each table lie in its region of the contract (`TabsIn`), which the
forwarding's frame lies apart from.
-/

@[expose] public section

namespace VG

/-! ## What `Abi.withTables` adds -/

section
variable {M : ISA} (A : Abi M) (sig : Sig) (ts : List (String × List FnTable))

/-- What `A.withTables sig ts` adds to `A`'s conditions on entry: each table
parameter points to the words of one of its tables, and its functions are at
distinct addresses. -/
def Abi.tabsOk (s : M.State) : Prop :=
  (match A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
    | none => False
    | some vals => ∀ t ∈ ts, ∃ p, (Sig.wordIndex sig.params t.1).map (fun k => (vals s).getD k 0) = some p ∧
        ∃ T ∈ t.2, Abi.tableHeld A.ptrBits (A.mem s) p (T.words M s)) ∧
  (ts.flatMap fun t => t.2.flatMap (·.fns)).Pairwise fun f g => f ≠ g → M.fnAddr s f ≠ M.fnAddr s g

/-- What `A.withTables sig ts` adds to what is public: which of its tables
each table parameter points to. -/
def Abi.tabsPub (s₁ s₂ : M.State) : Prop :=
  match A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => False
  | some vals => ∀ t ∈ ts, ∀ p₁ p₂, (Sig.wordIndex sig.params t.1).map (fun k => (vals s₁).getD k 0) = some p₁ →
      (Sig.wordIndex sig.params t.1).map (fun k => (vals s₂).getD k 0) = some p₂ →
      ∀ T ∈ t.2, (Abi.tableHeld A.ptrBits (A.mem s₁) p₁ (T.words M s₁) ↔
        Abi.tableHeld A.ptrBits (A.mem s₂) p₂ (T.words M s₂))

end

section
variable {M : ISA} {A : Abi M} {sig : Sig} {t : String × List FnTable} {ts : List (String × List FnTable)}
  {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

theorem Abi.pre_withTables_iff {s : M.State} :
    (sig.contract (A.withTables sig (t :: ts)) pre post wa stack leak).pre s ↔
      (sig.contract A pre post wa stack leak).pre s ∧ A.tabsOk sig (t :: ts) s := by
  simp only [Sig.contract, Abi.withTables, Abi.tabsOk]
  split
  · exact ⟨False.elim, fun h => h.1.elim⟩
  · exact ⟨fun ⟨⟨w, x, y⟩, r⟩ => ⟨⟨w, r⟩, x, y⟩, fun ⟨⟨w, r⟩, x, y⟩ => ⟨⟨w, x, y⟩, r⟩⟩

theorem Abi.post_withTables_iff {s s' : M.State} :
    (sig.contract (A.withTables sig (t :: ts)) pre post wa stack leak).post s s' ↔
      (sig.contract A pre post wa stack leak).post s s' := Iff.rfl

theorem Abi.pub_withTables_iff {s₁ s₂ : M.State} :
    (sig.contract (A.withTables sig (t :: ts)) pre post wa stack leak).pub s₁ s₂ ↔
      (sig.contract A pre post wa stack leak).pub s₁ s₂ ∧
        (∀ f ∈ (t :: ts).flatMap (fun t => t.2.flatMap (·.fns)), M.fnAddr s₁ f = M.fnAddr s₂ f) ∧
        A.tabsPub sig (t :: ts) s₁ s₂ := by
  simp only [Sig.contract, Abi.withTables, Abi.tabsPub]
  split
  · exact ⟨False.elim, fun h => h.1.elim⟩
  · cases leak with
    | none => exact ⟨fun ⟨⟨a, f, b⟩, c, d⟩ => ⟨⟨a, c, d⟩, f, b⟩, fun ⟨⟨a, c, d⟩, f, b⟩ => ⟨⟨a, f, b⟩, c, d⟩⟩
    | some g => exact ⟨fun ⟨⟨⟨a, f, b⟩, l⟩, c, d⟩ => ⟨⟨⟨a, l⟩, c, d⟩, f, b⟩,
        fun ⟨⟨⟨a, l⟩, c, d⟩, f, b⟩ => ⟨⟨⟨a, f, b⟩, l⟩, c, d⟩⟩

end

namespace X86_64

open VG.Impl.Frame.X86_64 VG.Impl.Scrub.X86_64 VG.X86_64.Scrub VG.X86_64.GoFramed

/-! ## On x86-64 -/

/-- `Abi.tabsOk`, given the argument words `vals`. -/
def TabsV (sig : Sig) (ts : List (String × List FnTable)) (vals : List (BitVec 64)) (s : State) : Prop :=
  (∀ t ∈ ts, ∃ p, (Sig.wordIndex sig.params t.1).map (fun k => vals.getD k 0) = some p ∧
      ∃ T ∈ t.2, Abi.tableHeld 64 s.mem p (T.words isa s)) ∧
    (ts.flatMap fun t => t.2.flatMap (·.fns)).Pairwise fun f g => f ≠ g → s.syms f ≠ s.syms g

/-- `Abi.tabsPub`, given the argument words of the two states. -/
def TabsPubV (sig : Sig) (ts : List (String × List FnTable)) (v₁ v₂ : List (BitVec 64)) (s₁ s₂ : State) : Prop :=
  ∀ t ∈ ts, ∀ p₁ p₂, (Sig.wordIndex sig.params t.1).map (fun k => v₁.getD k 0) = some p₁ →
    (Sig.wordIndex sig.params t.1).map (fun k => v₂.getD k 0) = some p₂ →
    ∀ T ∈ t.2, (Abi.tableHeld 64 s₁.mem p₁ (T.words isa s₁) ↔ Abi.tableHeld 64 s₂.mem p₂ (T.words isa s₂))

section
variable {sig : Sig} {ts : List (String × List FnTable)}

theorem tabsOk_abi (hk : 6 ≤ (sig.words abi.ptrBits).length) (s : State) :
    abi.tabsOk sig ts s ↔ TabsV sig ts (allArgs sig s) s := by
  unfold Abi.tabsOk
  rw [args_some sig hk]
  exact Iff.rfl

theorem tabsOk_abiG {g : Nat} (hk : 6 ≤ (sig.words abi.ptrBits).length) (s : State) :
    (abiG g).tabsOk sig ts s ↔ TabsV sig ts (allArgsG g sig s) s := by
  unfold Abi.tabsOk
  rw [argsG_some' g sig hk]
  exact Iff.rfl

theorem tabsPub_abi (hk : 6 ≤ (sig.words abi.ptrBits).length) (s₁ s₂ : State) :
    abi.tabsPub sig ts s₁ s₂ ↔ TabsPubV sig ts (allArgs sig s₁) (allArgs sig s₂) s₁ s₂ := by
  unfold Abi.tabsPub
  rw [args_some sig hk]
  exact Iff.rfl

theorem tabsPub_abiG {g : Nat} (hk : 6 ≤ (sig.words abi.ptrBits).length) (s₁ s₂ : State) :
    (abiG g).tabsPub sig ts s₁ s₂ ↔ TabsPubV sig ts (allArgsG g sig s₁) (allArgsG g sig s₂) s₁ s₂ := by
  unfold Abi.tabsPub
  rw [argsG_some' g sig hk]
  exact Iff.rfl

end

theorem words_congr {s s' : State} (h : s.syms = s'.syms) (T : FnTable) : T.words isa s = T.words isa s' := by
  unfold FnTable.words
  exact congrArg (· ++ T.data) (List.map_congr_left fun f _ => congrFun h f)

theorem words_length (s : State) (T : FnTable) : (T.words isa s).length = T.fns.length + T.data.length := by
  simp only [FnTable.words, List.length_append, List.length_map]

/-- `TabsV` holds from another state with the same addresses of functions,
whose memory agrees on the tables' words. -/
theorem TabsV.congr {sig : Sig} {ts : List (String × List FnTable)} {vals : List (BitVec 64)} {s s' : State}
    (hy : s.syms = s'.syms)
    (hm : ∀ t ∈ ts, ∀ p, (Sig.wordIndex sig.params t.1).map (fun k => vals.getD k 0) = some p → ∀ T ∈ t.2,
      ∀ i < 8 * (T.fns.length + T.data.length), s.mem (p + BitVec.ofNat 64 i) = s'.mem (p + BitVec.ofNat 64 i))
    (h : TabsV sig ts vals s) : TabsV sig ts vals s' := by
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨p, hp, T, hT, hh⟩ := h₁ t ht
    refine ⟨p, hp, T, hT, ?_⟩
    rw [← words_congr hy]
    exact (tableHeld_congr (fun i hi => hm t ht p hp T hT i (by rw [← words_length s T]; exact hi))).mp hh
  · rw [← hy]; exact h₂
where
  tableHeld_congr {m₁ m₂ : Mem} {p : Addr} {ws : List (BitVec 64)}
      (hm : ∀ i < 8 * ws.length, m₁ (p + BitVec.ofNat 64 i) = m₂ (p + BitVec.ofNat 64 i)) :
      Abi.tableHeld 64 m₁ p ws ↔ Abi.tableHeld 64 m₂ p ws := by
    unfold Abi.tableHeld
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [Mem.readW_congr (m := m₁) (m' := m₂) fun j hj => ?_]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm _ (by omega_using [hi, hj])

/-- `TabsPubV` holds of two other states with the same addresses of
functions, whose memories agree on the tables' words. -/
theorem TabsPubV.congr {sig : Sig} {ts : List (String × List FnTable)} {v₁ v₂ : List (BitVec 64)}
    {s₁ s₂ s₁' s₂' : State} (hy₁ : s₁.syms = s₁'.syms) (hy₂ : s₂.syms = s₂'.syms)
    (hm₁ : ∀ t ∈ ts, ∀ p, (Sig.wordIndex sig.params t.1).map (fun k => v₁.getD k 0) = some p → ∀ T ∈ t.2,
      ∀ i < 8 * (T.fns.length + T.data.length), s₁.mem (p + BitVec.ofNat 64 i) = s₁'.mem (p + BitVec.ofNat 64 i))
    (hm₂ : ∀ t ∈ ts, ∀ p, (Sig.wordIndex sig.params t.1).map (fun k => v₂.getD k 0) = some p → ∀ T ∈ t.2,
      ∀ i < 8 * (T.fns.length + T.data.length), s₂.mem (p + BitVec.ofNat 64 i) = s₂'.mem (p + BitVec.ofNat 64 i))
    (h : TabsPubV sig ts v₁ v₂ s₁ s₂) : TabsPubV sig ts v₁ v₂ s₁' s₂' := by
  intro t ht p₁ p₂ h₁ h₂ T hT
  rw [← words_congr hy₁, ← words_congr hy₂,
    ← TabsV.congr.tableHeld_congr (fun i hi => hm₁ t ht p₁ h₁ T hT i (by rw [← words_length s₁ T]; exact hi)),
    ← TabsV.congr.tableHeld_congr (fun i hi => hm₂ t ht p₂ h₂ T hT i (by rw [← words_length s₂ T]; exact hi))]
  exact h t ht p₁ p₂ h₁ h₂ T hT

/-- Each table's words, as many as it has, lie in its region of the
contract (`Sig.lists`): a table of the interface's size, or fewer words. -/
def TabsIn (sig : Sig) (ts : List (String × List FnTable)) : Prop :=
  ∀ (vs : List (BitVec 64)) (m : Mem), vs.length = (sig.words 64).length → ∀ t ∈ ts, ∀ p,
    (Sig.wordIndex sig.params t.1).map (fun k => vs.getD k 0) = some p → ∀ T ∈ t.2,
    ∃ r ∈ Sig.lists 64 m sig.params vs, ∀ i < 8 * (T.fns.length + T.data.length), r.Contains (p + BitVec.ofNat 64 i) 1

namespace Scrub

theorem scrubAbiCore_abiG_tabs (g : Nat) (sig : Sig) (t : String × List FnTable) (ts : List (String × List FnTable)) :
    ScrubAbiCore ((abiG g).withTables sig (t :: ts)) :=
  ⟨rfl, rfl, fun _ => rfl, fun ws n s h => (scrubAbiCore_abiG g).wf ws n s h.1,
    fun _ _ h => (scrubAbiCore_abiG g).pub _ _ h.1, fun _ => rfl, fun _ => rfl, fun _ _ h => h,
    abiG_args_len g, abiG_argRo g⟩

end Scrub

/-! ## Go's record -/

section
variable {sig : Sig} {pre : Curry (sig.words 64) (Mem → Prop)}
  {post : sig.Post 64} {wa : Bool} {stack : Nat}
  {leak : Option (Curry (sig.words 64) (Mem → List Nat))} {t : String × List FnTable}
  {ts : List (String × List FnTable)}

/-- `goPair_args` under `Abi.withTables`: the record keeps the memory and the
addresses of functions. -/
theorem goPair_tabsG (hk : 6 ≤ (sig.words abi.ptrBits).length) :
    GoPair (sig.contract (abi.withTables sig (t :: ts)) pre post wa (stack + 16) leak)
      (sig.contract ((abiG 16).withTables sig (t :: ts)) pre post wa stack leak) stack where
  pre s hs := by
    obtain ⟨hs0, htb⟩ := Abi.pre_withTables_iff.mp hs
    obtain ⟨h₁, h₂, h₃⟩ := (goPair_args (pre := pre) (post := post) (wa := wa) (stack := stack)
      (leak := leak) hk).pre s hs0
    refine ⟨h₁, h₂, Abi.pre_withTables_iff.mpr ⟨h₃, ?_⟩⟩
    rw [tabsOk_abiG hk, allArgsG_goInner]
    rw [tabsOk_abi hk] at htb
    exact TabsV.congr (goInner_syms s).symm (fun _ _ _ _ _ _ _ _ => by rw [goInner_mem]) htb
  pub s₁ s₂ hp := by
    obtain ⟨hp0, hf, htp⟩ := Abi.pub_withTables_iff.mp hp
    obtain ⟨h₁, h₂⟩ := (goPair_args (pre := pre) (post := post) (wa := wa) (stack := stack)
      (leak := leak) hk).pub s₁ s₂ hp0
    refine ⟨h₁, Abi.pub_withTables_iff.mpr ⟨h₂, fun f hf' => ?_, ?_⟩⟩
    · show (goInner s₁).syms f = (goInner s₂).syms f
      rw [goInner_syms, goInner_syms]; exact hf f hf'
    · rw [tabsPub_abiG hk, allArgsG_goInner, allArgsG_goInner]
      rw [tabsPub_abi hk] at htp
      exact TabsPubV.congr (goInner_syms s₁).symm (goInner_syms s₂).symm
        (fun _ _ _ _ _ _ _ _ => by rw [goInner_mem]) (fun _ _ _ _ _ _ _ _ => by rw [goInner_mem]) htp
  post s u := (goPair_args (pre := pre) (post := post) (wa := wa) (stack := stack) (leak := leak) hk).post s u

end

/-! ## The forwarding call -/

section
variable {g : Nat} {sig : Sig} {pre : Curry (sig.words 64) (Mem → Prop)} {post : sig.Post 64}
  {wa : Bool} {stack bytes : Nat} {leak : Option (Curry (sig.words 64) (Mem → List Nat))}
  {ts : List (String × List FnTable)}

theorem narrowF_tabsG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * nStack sig ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096) (htab : TabsIn sig ts) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s)
    (h : (abiG g).tabsOk sig ts s) : abi.tabsOk sig ts (narrowFG g sig bytes s) := by
  rw [tabsOk_abi hk, (narrowF_factsG hk hb hb1 hg hs).2.2.2.1]
  rw [tabsOk_abiG hk] at h
  exact TabsV.congr (narrowF_symsG g sig bytes s).symm (fun t ht p hp T hT i hi => by
    obtain ⟨r, hr, hc⟩ := htab _ s.mem (allArgsG_length g sig s hk) t ht p hp T hT
    exact (narrowF_agreeListsG hk hb hb1 hg hs r hr _ (hc i hi)).symm) h

theorem narrowF_tabsPubG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * nStack sig ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096) (htab : TabsIn sig ts) {s₁ s₂ : State}
    (h₁ : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s₁)
    (h₂ : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s₂)
    (h : (abiG g).tabsPub sig ts s₁ s₂) :
    abi.tabsPub sig ts (narrowFG g sig bytes s₁) (narrowFG g sig bytes s₂) := by
  rw [tabsPub_abi hk, (narrowF_factsG hk hb hb1 hg h₁).2.2.2.1, (narrowF_factsG hk hb hb1 hg h₂).2.2.2.1]
  rw [tabsPub_abiG hk] at h
  refine TabsPubV.congr (narrowF_symsG g sig bytes s₁).symm (narrowF_symsG g sig bytes s₂).symm
    (fun t ht p hp T hT i hi => ?_) (fun t ht p hp T hT i hi => ?_) h
  · obtain ⟨r, hr, hc⟩ := htab _ s₁.mem (allArgsG_length g sig s₁ hk) t ht p hp T hT
    exact (narrowF_agreeListsG hk hb hb1 hg h₁ r hr _ (hc i hi)).symm
  · obtain ⟨r, hr, hc⟩ := htab _ s₂.mem (allArgsG_length g sig s₂ hk) t ht p hp T hT
    exact (narrowF_agreeListsG hk hb hb1 hg h₂ r hr _ (hc i hi)).symm

/-- `Verified.forwardG`, for a callee that takes tables of functions
(`Abi.withTables`): the forwarding keeps the tables' words (`htab`: they
lie in their regions, apart from its frame) and the addresses of
functions. -/
theorem Verified.forwardTabsG {name : String} {t : String × List FnTable} {body : Prog isa}
    (h : Verified target body (sig.contract (abi.withTables sig (t :: ts)) pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0) (hg : g < 4096)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hsp : body.all (fun i => !isa.writesSp i) = true) (hd : body.x86_64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂ →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (htab : TabsIn sig (t :: ts))
    (hsat : ∃ s, (sig.contract ((abiG g).withTables sig (t :: ts)) pre post wa (stack + bytes + 8) leak).pre s)
    (hleak : LeakLocalPre sig pre leak) :
    Verified target (Impl.ForwardCall.X86_64.forwardG bytes g (nStack sig) name body)
      (sig.contract ((abiG g).withTables sig (t :: ts)) pre post wa (stack + bytes + 8) leak) := by
  obtain ⟨hcor, hct, -⟩ := h
  have hsafe := SpSafe.of_all hsp
  have hb0 := hb.1
  have hb1 := hb.2.1
  have hrun : ∀ s, (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s →
      (abiG g).tabsOk sig (t :: ts) s → ∃ t s₃,
      Exec isa body (narrowFG g sig bytes s) t s₃ ∧
      (sig.contract abi pre post wa stack leak).post (narrowFG g sig bytes s) s₃ ∧
      Exec isa (Impl.ForwardCall.X86_64.forwardG bytes g (nStack sig) name body) s
        (fwdTraceG bytes g (nStack sig) (s.gpr .rsp) t) (fwdFinal bytes s s₃) ∧
      abiPreserved s (fwdFinal bytes s s₃) ∧
      Frame [⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem (fwdFinal bytes s s₃).mem ∧
      (fwdFinal bytes s s₃).gpr .rax = s₃.gpr .rax := by
    intro s hs htb
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (Abi.pre_withTables_iff.mpr
      ⟨narrowF_preG hk hm hb0 hb1 hg hpre hs, narrowF_tabsG hk hb0 hb1 hg htab hs htb⟩)
    obtain ⟨hex, ha', hm', hr⟩ := forward_runG hk hm hb hg hst hsafe hd hs he ha
    exact ⟨t, s₃, he, hq, hex, ha', by rw [hm']; exact lose_frame _ _ _ _, hr⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨hs, htb⟩ := Abi.pre_withTables_iff.mp hs
    obtain ⟨t, s₃, -, hq, hex, ha, hmem, hrax⟩ := hrun s hs htb
    refine ⟨_, _, hex, ha, ?_⟩
    refine Abi.post_withTables_iff.mpr ?_
    rw [post_argsG hk]
    replace hq := (post_args (pre := pre) (post := post) (leak := leak) hk).mp hq
    obtain ⟨-, -, -, hargs, -⟩ := narrowF_factsG hk hb0 hb1 hg hs
    rw [hargs] at hq
    rw [hrax]
    have hps := ((pre_argsG hk).mp hs).2.2.2.2.2.2
    have hpn := hpre _ _ _ (allArgsG_length g sig s hk)
      (fun b hb' a ha' => (narrowF_agreeG hk hb0 hb1 hg hs b hb' a ha').symm)
      (fun r hr a ha' => (narrowF_agreeListsG hk hb0 hb1 hg hs r hr a ha').symm) hps
    have h₄ := hpost _ _ _ _ _ (allArgsG_length g sig s hk) (narrowF_agreeG hk hb0 hb1 hg hs)
      (fun r hr x hx => narrowF_agreeListsG hk hb0 hb1 hg hs r ((narrowF_listsG hk hb0 hb1 hg hs) ▸ hr) x hx)
      hpn hps hq
    have hF : ∀ a ∈ bufRegionsG g sig s, a.1.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :=
      fun a ha => fwd_outG hk hs a ha (by omega_using []) (by omega_using [])
    refine hpostOut _ _ _ _ _ (allArgsG_length g sig s hk) ((pre_argsG hk).mp hs).2.2.2.2.2.2
      (fun b hb' a ha' => ?_) (fun r hr a ha' => ?_) h₄
    · exact (hmem a fun r' hr' => by
        simp only [List.mem_singleton] at hr'; subst hr'
        exact hF b (List.mem_append_left _ hb') a ha').symm
    · exact (hmem a fun r' hr' => by
        simp only [List.mem_singleton] at hr'; subst hr'
        exact hF (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) a ha').symm
  · obtain ⟨h₁, hb₁⟩ := Abi.pre_withTables_iff.mp h₁
    obtain ⟨h₂, hb₂⟩ := Abi.pre_withTables_iff.mp h₂
    obtain ⟨hp, hfn, htp⟩ := Abi.pub_withTables_iff.mp hp
    obtain ⟨u₁, r₁, f₁, -, x₁, -⟩ := hrun s₁ h₁ hb₁
    obtain ⟨u₂, r₂, f₂, -, x₂, -⟩ := hrun s₂ h₂ hb₂
    have hp8 : (sig.contract (abi.withTables sig (t :: ts)) pre post wa stack leak).pub
        (narrowFG g sig bytes s₁) (narrowFG g sig bytes s₂) := by
      refine Abi.pub_withTables_iff.mpr ⟨narrowF_pubGP hk hb0 hb1 hg h₁ h₂ hp hleak, fun f hf => ?_,
        narrowF_tabsPubG hk hb0 hb1 hg htab h₁ h₂ htp⟩
      show (narrowFG g sig bytes s₁).syms f = (narrowFG g sig bytes s₂).syms f
      rw [narrowF_symsG, narrowF_symsG]; exact hfn f hf
    have q₁ : (sig.contract (abi.withTables sig (t :: ts)) pre post wa stack leak).pre (narrowFG g sig bytes s₁) :=
      Abi.pre_withTables_iff.mpr ⟨narrowF_preG hk hm hb0 hb1 hg hpre h₁, narrowF_tabsG hk hb0 hb1 hg htab h₁ hb₁⟩
    have q₂ : (sig.contract (abi.withTables sig (t :: ts)) pre post wa stack leak).pre (narrowFG g sig bytes s₂) :=
      Abi.pre_withTables_iff.mpr ⟨narrowF_preG hk hm hb0 hb1 hg hpre h₂, narrowF_tabsG hk hb0 hb1 hg htab h₂ hb₂⟩
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, ((pubL_argsG hk).mp hp).1.1.1, hct _ _ _ _ _ _ q₁ q₂ hp8 f₁ f₂]

end

/-! ## The cleanup at the level `sse` -/

namespace Scrub

/-- `verifiedScrubbedAllUp` for any contract under a convention `ScrubAbiCore`
holds of (`abiG 16` with tables, inside Go's record): code below the level
`evex` whose upper halves agree after it if they did before (`hup`), and
whose indirect calls reach functions at public addresses (`hsy`). -/
theorem verifiedScrubbedAllUpA {A : Abi isa} (hA : ScrubAbiCore A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {lm : Nat} {c : Prog isa} {rb : Nat}
    (h : Verified target c (sig.contract A pre post wa stack leak))
    (hpost : PostOut (sig.contract A pre post wa stack leak) rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hl1 : c.allInstrs (fun i => decide (i.vecLevel ≤ 1) && !Taint.clobbers i .rbp) = true)
    (hup : UpperLock.up c true = true)
    (hsy : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ f ∈ UpperLock.inames c, s₁.syms f = s₂.syms f)
    (hb : sig.retBits A.ptrBits = rb) (hl : litSide stack rb = true) :
    VerifiedScrubbed target (scrubAll .sse rb stack c (lm := lm)) (sig.contract A pre post wa stack leak) rb := by
  subst hb
  obtain ⟨hl1, hfp⟩ := allInstrs_and_fp hl1
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  simp only [litSide, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
  obtain ⟨⟨⟨hst, hcs⟩, hcv⟩, hrb⟩ := hl
  have hcv' : ∀ b ∈ chunksA stack, 0 < b ∧ b < 4096 ∧ b % 8 = 0 :=
    fun b hb => of_decide_eq_true (List.all_eq_true.mp hcv b hb)
  have hl1' : ∀ i ∈ instrs c, i.vecLevel ≤ 1 := fun i hi => by
    simpa using List.all_eq_true.mp ((Code.allInstrs_eq _ c).symm.trans hl1) i hi
  have ht : TailOk (sig.retBits A.ptrBits) xregs (psOf (wipeKs (chunksA stack))) (gsAll (wipeKs (chunksA stack)))
      (wipeKs (chunksA stack)) :=
    { x0 := fun _ => mem_xregs _
      r11 := fun hk => by simp [psOf, hk]
      psOk := fun q hq => by unfold psOf at hq; split at hq <;> simp_all [scratchRegs]
      gsOk := fun q hq => by
        unfold gsAll at hq; split at hq
        · exact hq
        · exact List.mem_of_mem_erase hq
      gne := by unfold gsAll; split <;> simp [scratchRegs] }
  have hgk : ∀ q ∈ scratchRegs, q ∉ gsAll (wipeKs (chunksA stack)) → q ∉ psOf (wipeKs (chunksA stack)) →
      ∀ i ∈ instrs c, Taint.clobbers i q = false := fun q hq hg hp =>
    ((gsAll_cover _ q hq).elim (fun h => absurd h hg) (fun h => absurd h hp))
  have hres : ResOk c (sig.contract A pre post wa stack leak) stack (wipeKs (chunksA stack)) (chunksA stack) := by
    rw [wipeKs_eq]
    exact RScrub.resOk_allC _ _ (fun b hb => (of_decide_eq_true (List.all_eq_true.mp hl'.1.2 b hb)).2.2)
      hl'.1.1.2
  have key := Verified.scrubU (lm := lm) hA h (SpSafe.of_all hsp) hd hcs hst hcv' (fun _ => hl1')
    (upperOk_lock h.2.1 hsy hup) hrb hpost hres ht (.inl mem_xregs) (fun e => absurd e (by decide))
    (fun _ _ e => absurd e (by decide)) hgk (fun s₁ s₂ hp f hf => hsy _ _ (contract_pub hp) f hf)
  exact VerifiedScrubbed.kSeq key.1 key.2 (fun ty _ h => by cases ty <;> cases h) hpost
    (scrubWith_fp _ _ _ _ _ _ _ ht.psOk ht.gsOk hfp)

end Scrub

/-! ## The function -/

theorem foldl_stepI_true : ∀ is : List Instr, (∀ i ∈ is, i.vecLevel = 0) → is.foldl UpperLock.stepI true = true
  | [], _ => rfl
  | i :: is, h => by
    have h0 := h i List.mem_cons_self
    have : UpperLock.stepI true i = true := by
      unfold UpperLock.stepI; split <;> simp_all
    simp only [List.foldl_cons, this]
    exact foldl_stepI_true is fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem forwardG_up {bytes g m : Nat} {name : String} {body : Prog isa} :
    UpperLock.up (Impl.ForwardCall.X86_64.forwardG bytes g m name body) true = UpperLock.up body true := by
  simp only [Impl.ForwardCall.X86_64.forwardG, UpperLock.up]
  rw [foldl_stepI_true _ fun i hi => ?_]
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hi
  simp only [Impl.ForwardCall.X86_64.copyDown, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl <;> rfl

section
variable {sig : Sig} {pre : Curry (sig.words 64) (Mem → Prop)} {post : sig.Post 64}
  {wa : Bool} {stack bytes : Nat} {leak : Option (Curry (sig.words 64) (Mem → List Nat))}
  {t : String × List FnTable} {ts : List (String × List FnTable)}

/-- A function with stack arguments that takes tables of functions and calls
them indirectly, in Go's frame record: its code `c`, verified where `abi`
has its stack arguments, runs as an internal function `name` called by a
forwarding call (`forwardG`) inside the record, followed by the cleanup at
the level `sse` of `stack + bytes + 8` bytes, as `verifiedScrubbedAllUpFill`
(`hf`, `hN`, `ha`: the facts of the code with stubs for its tables'
functions). Its contract's pre- and postconditions read the memory on entry
only within its buffers and lists, and on return only within its buffers;
its tables' words lie in their regions (`htab`). -/
theorem goVerifiedScrubbedForwardTabsUp {lm : Nat} {c a : Prog isa} {m : Nat} {N : List String}
    {name : String} {rb : Nat}
    (h : Verified target c (sig.contract (abi.withTables sig (t :: ts)) pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true)
    (hf : TFill m N a c) (hN : ∀ f ∈ N, f ∈ tableFns (t :: ts))
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (htab : TabsIn sig (t :: ts))
    (hsat : ∃ s, (sig.contract (abi.withTables sig (t :: ts)) pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (hleak : Sig.LeakLocalL 64 sig leak := by trivial)
    (hrb : sig.retBits 64 = rb := by rfl)
    (ha : stubUp a stack = true := by lit_decide)
    (hl : litSide (stack + bytes + 8) rb = true := by decide)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll .sse rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (lm := lm)))
      (sig.contract (abi.withTables sig (t :: ts)) pre post wa (stack + bytes + 8 + 16) leak) rb := by
  subst hrb
  simp only [stubUp, lvAll_one, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨⟨hd, hl1⟩, hup⟩ := ha
  rw [upF_eq] at hup
  have hd' : c.x86_64Depth ≤ stack := Nat.le_trans hf.depth_le hd
  have hl1c := hf.all (fun c h => (TFill.upCallee_parts h).2.1) hl1
  have hupc := hf.up true hup
  have hin : ∀ f ∈ UpperLock.inames (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c),
      f ∈ tableFns (t :: ts) := fun f hf' => hN f (hf.inames f (forwardG_inames ▸ hf'))
  have hsatG : ∃ s, (sig.contract ((abiG 16).withTables sig (t :: ts)) pre post wa (stack + bytes + 8) leak).pre s :=
    let ⟨s, hs⟩ := hsat
    ⟨GoFramed.goInner s, ((goPair_tabsG (pre := pre) (post := post) (wa := wa) (stack := stack + bytes + 8)
      (leak := leak) hk).pre s hs).2.2⟩
  have hV := Verified.forwardTabsG (g := 16) (name := name) h hk hm hb (by decide) (by omega) hsp hd'
    hpre (fun vs m₁ m₂ m' r hl hb hr _ _ hq => hpost vs m₁ m₂ m' r hl hb hr hq)
      (fun vs m m₁ m₂ r hl hp hb _ => hpostOut vs m m₁ m₂ r hl hp hb) htab hsatG (LeakLocalPre.of_L hleak)
  have hpo := postOut_of_local_preC (Scrub.scrubAbiCore_abiG_tabs 16 sig t ts) (pre := pre) (post := post)
    (wa := wa) (stack := stack + bytes + 8) (leak := leak) hpostOut
  have hlF : (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c).allInstrs
      (fun i => decide (i.vecLevel ≤ 1) && !Taint.clobbers i .rbp) = true :=
    forwardG_allInstrs
      (fun j => by simp [Impl.ForwardCall.X86_64.copyDown, reduceVecLevel, reduceClobbers, reduceDstOf])
      (by simp [reduceVecLevel, reduceClobbers]) (by simp [reduceVecLevel, reduceClobbers]) hl1c
  have hS := Scrub.verifiedScrubbedAllUpA (lm := lm) (Scrub.scrubAbiCore_abiG_tabs 16 sig t ts) hV hpo
    (forward_spSafeG hsp) (forwardG_depth hd') hlF (by rw [forwardG_up]; exact hupc)
    (fun s₁ s₂ hp f hf' => Scrub.tables_pub_syms hp f (hin f hf')) rfl hl
  exact goFramed_scrubKsSP (goPair_tabsG hk) hS hpo (forward_spSafeG hsp) (forwardG_depth hd') (Nat.le_refl _)
    (fun s₁ s₂ hp f hf' => Scrub.tables_pub_syms (Scrub.contract_pub hp) f (hin f hf')) hsat h64

open Scrub in
/-- `goVerifiedScrubbedForwardTabsUp` at any level `v`, as `verifiedScrubbedOrUpFill`:
the code is generic over the implementations it calls (`fillCallsG σ`), each
an upper-lock callee at the level `sse` (`hσu`) and a callee meeting the
cleanup's side conditions at the levels above it (`hσc`). -/
theorem goVerifiedScrubbedForwardTabsOrUp {lm : Nat} {c a : Prog isa} {σ : String → Option (String × Prog isa)}
    {n : String → Nat} {m : Nat} {N : List String} {name : String} {rb : Nat} (v : VecLevel)
    (h : Verified target c (sig.contract (abi.withTables sig (t :: ts)) pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true)
    (hf : TFill m N (fillCallsG σ a) c) (hN : ∀ f ∈ N, f ∈ tableFns (t :: ts))
    (hσu : v = .sse → ∀ f g d, σ f = some (g, d) → upCallee (.call g d) (n f) = true)
    (hσc : v ≠ .sse → ∀ f g d, σ f = some (g, d) → calleeSide (.call g d) v.level (n f) = true)
    (hL : EntryLocal 64 sig pre post leak)
    (htab : TabsIn sig (t :: ts))
    (hsat : ∃ s, (sig.contract (abi.withTables sig (t :: ts)) pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (hrb : sig.retBits 64 = rb := by rfl)
    (ha : upStubT a n stack = true := by rw [upStubT]; lit_decide)
    (hl : litSide (stack + bytes + 8) rb = true := by decide)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (lm := lm)))
      (sig.contract (abi.withTables sig (t :: ts)) pre post wa (stack + bytes + 8 + 16) leak) rb := by
  subst hrb
  have hleak := hL.leakP
  have hpre := fun vs m₁ m₂ hl hb hr hp => hL.onPre vs m₁ m₂ hl ⟨hb, hr⟩ hp
  have hpost := fun vs m₁ m₂ m' r hl hb hr p₁ p₂ hq => hL.onPost vs m₁ m₂ m' r hl ⟨hb, hr⟩ p₁ p₂ hq
  have hpostOut := fun vs m m₁ m₂ r hl hp hb => hL.onExit vs m m₁ m₂ r hl hb hp
  simp only [upStubT, Bool.and_eq_true, ble_depthGK, decide_eq_true_eq] at ha
  obtain ⟨⟨hd, hl1⟩, hup⟩ := ha
  have hin : ∀ f ∈ UpperLock.inames (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c),
      f ∈ tableFns (t :: ts) := fun f hf' => hN f (hf.inames f (forwardG_inames ▸ hf'))
  have hsatG : ∃ s, (sig.contract ((abiG 16).withTables sig (t :: ts)) pre post wa (stack + bytes + 8) leak).pre s :=
    let ⟨s, hs⟩ := hsat
    ⟨GoFramed.goInner s, ((goPair_tabsG (pre := pre) (post := post) (wa := wa) (stack := stack + bytes + 8)
      (leak := leak) hk).pre s hs).2.2⟩
  have hpo := postOut_of_local_preC (Scrub.scrubAbiCore_abiG_tabs 16 sig t ts) (pre := pre) (post := post)
    (wa := wa) (stack := stack + bytes + 8) (leak := leak) hpostOut
  have hsy : ∀ s₁ s₂, ((abiG 16).withTables sig (t :: ts)).pub s₁ s₂ →
      ∀ f ∈ UpperLock.inames (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c), s₁.syms f = s₂.syms f :=
    fun s₁ s₂ hp f hf' => Scrub.tables_pub_syms hp f (hin f hf')
  have hsyO : ∀ s₁ s₂, (sig.contract (abi.withTables sig (t :: ts)) pre post wa (stack + bytes + 8 + 16) leak).pub s₁ s₂ →
      ∀ f ∈ UpperLock.inames (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c), s₁.syms f = s₂.syms f :=
    fun s₁ s₂ hp f hf' => Scrub.tables_pub_syms (Scrub.contract_pub hp) f (hin f hf')
  have side (hv : 1 ≤ v.level) (hσ : ∀ f g d, σ f = some (g, d) → calleeSide (.call g d) v.level (n f) = true) :
      VerifiedScrubbed target
        (goFramed (scrubAll v (sig.retBits 64) (stack + bytes + 8)
          (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (lm := lm)))
        (sig.contract (abi.withTables sig (t :: ts)) pre post wa (stack + bytes + 8 + 16) leak) (sig.retBits 64) := by
    have hg : FillG v.level n a (fillCallsG σ a) := fillG_of hσ a
    rw [lvAll_eq] at hl1
    have hI := hf.all (fun c h => by
      simp only [upCallee, Bool.and_eq_true, lvAll_eq] at h
      exact side_mono hv h.1.1.2) (hg.side (side_mono hv hl1))
    have hd' : c.x86_64Depth ≤ stack := Nat.le_trans hf.depth_le (Nat.le_trans hg.depth_le hd)
    have hIF := forwardG_allInstrs (bytes := bytes) (g := 16) (m := nStack sig) (name := name)
      (fun j => by simp [Impl.ForwardCall.X86_64.copyDown, Instr.vecLevelR, reduceVecLevel, loadsMxcsr,
        reduceClobbers, reduceDstOf])
      (by simp [Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers])
      (by simp [Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers]) hI
    obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) hIF
    have hV := Verified.forwardTabsG (g := 16) (name := name) h hk hm hb (by decide) (by omega) hsp hd'
      hpre hpost
      (fun vs m m₁ m₂ r hl hp hb _ => hpostOut vs m m₁ m₂ r hl hp hb) htab hsatG hleak
    have hS := verifiedScrubbedAllA (lm := lm) (Scrub.scrubAbiCore_abiG_tabs 16 sig t ts) v hV hpo
      (forward_spSafeG hsp) (forwardG_depth hd') hlv (mxSame_of_noLoad hmx)
      (fun s₁ s₂ hp f hf' => hsy s₁ s₂ (Scrub.contract_pub hp) f hf') hfp rfl hl
    exact goFramed_scrubKsSP (goPair_tabsG hk) hS hpo (forward_spSafeG hsp) (forwardG_depth hd') (Nat.le_refl _)
      hsyO hsat h64
  cases v with
  | sse =>
    have hσ := hσu rfl
    have hσ' : ∀ f g d, σ f = some (g, d) → (Code.call g d : Prog isa).x86_64Depth ≤ n f ∧
        d.allInstrs (fun i => decide (i.vecLevel ≤ 1) && !Taint.clobbers i .rbp) = true ∧
          UpperLock.up d true = true := by
      intro f g d h
      have := hσ f g d h
      simp only [upCallee, lvAll_one, upF_eq, Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨this.1.1.1, this.1.1.2, this.1.2⟩
    rw [lvAll_one] at hl1
    rw [upF_eq] at hup
    have hd' : c.x86_64Depth ≤ stack :=
      Nat.le_trans hf.depth_le (Nat.le_trans (fillCallsG_depth (fun f g d h => (hσ' f g d h).1) a) hd)
    have hl1c := hf.all (fun c h => (TFill.upCallee_parts h).2.1)
      (fillCallsG_allInstrs _ (fun f g d h => (hσ' f g d h).2.1) a hl1)
    have hupc := hf.up true (fillCallsG_up (fun f g d h => (hσ' f g d h).2.2) a true hup)
    have hV := Verified.forwardTabsG (g := 16) (name := name) h hk hm hb (by decide) (by omega) hsp hd'
      hpre hpost
      (fun vs m m₁ m₂ r hl hp hb _ => hpostOut vs m m₁ m₂ r hl hp hb) htab hsatG hleak
    have hlF : (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c).allInstrs
        (fun i => decide (i.vecLevel ≤ 1) && !Taint.clobbers i .rbp) = true :=
      forwardG_allInstrs
        (fun j => by simp [Impl.ForwardCall.X86_64.copyDown, reduceVecLevel, reduceClobbers, reduceDstOf])
        (by simp [reduceVecLevel, reduceClobbers]) (by simp [reduceVecLevel, reduceClobbers]) hl1c
    have hS := Scrub.verifiedScrubbedAllUpA (lm := lm) (Scrub.scrubAbiCore_abiG_tabs 16 sig t ts) hV hpo
      (forward_spSafeG hsp) (forwardG_depth hd') hlF (by rw [forwardG_up]; exact hupc) hsy rfl hl
    exact goFramed_scrubKsSP (goPair_tabsG hk) hS hpo (forward_spSafeG hsp) (forwardG_depth hd') (Nat.le_refl _)
      hsyO hsat h64
  | avx => exact side (Nat.le_refl _) (hσc (by decide))
  | evex => exact side (by decide) (hσc (by decide))

end

end X86_64

end VG
