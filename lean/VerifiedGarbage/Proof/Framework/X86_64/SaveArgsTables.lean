module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSavedArgs
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubUpFill
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem

/-!
# Functions with stack arguments and tables of functions in a frame that saves `rbp` (x86-64)

Under a calling convention with tables of functions (`Abi.withTables`), a
function's contract is the plain one with `tabP` required on entry and
`tabQ` public (`contract_withTables`). Both read only the symbols, the
arguments and the memory of the tables, which `Sig.lists` holds when each
table fits its parameter's interface (`tablesFit`): so the frame that saves
`rbp` and copies the stack arguments keeps them (`argsOnly_tables`), and
`Unscrubbed.savedArgsT` puts it around a cleanup of a function with tables.
-/

@[expose] public section

namespace VG.X86_64.Scrub

open VG.X86_64 VG.Impl.Scrub.X86_64

/-- The functions of the tables `ts`. -/
def tabFnsA (ts : List (String × List FnTable)) : List String := ts.flatMap fun t => t.2.flatMap (·.fns)

/-- The address the parameter `x` holds in `s`. -/
def tabArg (sig : Sig) (s : State) (x : String) : Option Addr :=
  (Sig.wordIndex sig.params x).map fun k => (allArgs sig s).getD k 0

/-- What `Abi.withTables` requires on entry beyond `abi`. -/
def tabP (sig : Sig) (ts : List (String × List FnTable)) (s : State) : Prop :=
  (∀ t ∈ ts, ∃ p, tabArg sig s t.1 = some p ∧
      ∃ T ∈ t.2, Abi.tableHeld abi.ptrBits (abi.mem s) p (T.words isa s)) ∧
    (tabFnsA ts).Pairwise fun f g => f ≠ g → isa.fnAddr s f ≠ isa.fnAddr s g

/-- What `Abi.withTables` makes public beyond `abi`. -/
def tabQ (sig : Sig) (ts : List (String × List FnTable)) (s₁ s₂ : State) : Prop :=
  (∀ f ∈ tabFnsA ts, isa.fnAddr s₁ f = isa.fnAddr s₂ f) ∧
    ∀ t ∈ ts, ∀ p₁ p₂, tabArg sig s₁ t.1 = some p₁ → tabArg sig s₂ t.1 = some p₂ →
      ∀ T ∈ t.2, (Abi.tableHeld abi.ptrBits (abi.mem s₁) p₁ (T.words isa s₁) ↔
        Abi.tableHeld abi.ptrBits (abi.mem s₂) p₂ (T.words isa s₂))

/-- The contract under `abi.withTables` is the plain one with `tabP` and
`tabQ`. -/
theorem contract_withTables {t : String × List FnTable} {ts : List (String × List FnTable)} {sig : Sig}
    {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool} {n : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hk : 6 ≤ (sig.words abi.ptrBits).length) :
    sig.contract (abi.withTables sig (t :: ts)) pre post wa n leak =
      (sig.contract abi pre post wa n leak).andPQ (tabP sig (t :: ts)) (tabQ sig (t :: ts)) := by
  have e : ∀ k₁ k₂ : Contract isa, k₁.pre = k₂.pre → k₁.post = k₂.post → k₁.pub = k₂.pub →
      k₁.retExt = k₂.retExt → k₁ = k₂ := by
    intro k₁ k₂ h₁ h₂ h₃ h₄; cases k₁; cases k₂; cases h₁; cases h₂; cases h₃; cases h₄; rfl
  refine e _ _ ?_ rfl ?_ rfl
  · funext s
    dsimp only [Sig.contract, Contract.andPQ, Abi.withTables]
    simp only [args_some sig hk]
    exact propext ⟨fun ⟨⟨w, x⟩, r⟩ => ⟨⟨w, r⟩, x⟩, fun ⟨⟨w, r⟩, x⟩ => ⟨⟨w, x⟩, r⟩⟩
  · funext s₁ s₂
    dsimp only [Sig.contract, Contract.andPQ, Abi.withTables]
    simp only [args_some sig hk]
    cases leak
    · exact propext ⟨fun ⟨⟨a, q⟩, c⟩ => ⟨⟨a, c⟩, q⟩, fun ⟨⟨a, c⟩, q⟩ => ⟨⟨a, q⟩, c⟩⟩
    · exact propext ⟨fun ⟨⟨⟨a, q⟩, l⟩, c⟩ => ⟨⟨⟨a, l⟩, c⟩, q⟩, fun ⟨⟨⟨a, l⟩, c⟩, q⟩ => ⟨⟨⟨a, q⟩, l⟩, c⟩⟩

theorem toNat_swT {sig : Sig} {t : String × List FnTable} {ts : List (String × List FnTable)}
    (x : BitVec 64) : (x.setWidth (abi.withTables sig (t :: ts)).ptrBits).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt x.isLt

/-! ## The tables are in the lists of the arguments -/

theorem tableRegion_mem_lists {pb : Nat} {m : Mem} {x : String} {I : TableIface} :
    ∀ (ps : List (String × Param)) (vs : List (BitVec 64)) (k : Nat),
      ps.lookup x = some (.table I) → Sig.wordIndex ps x = some k →
      (ps.flatMap fun p => p.2.words 64).length ≤ vs.length →
      Sig.tableRegion pb (vs.getD k 0) I.words ∈ Sig.lists pb m ps vs
  | [], _, _, h, _, _ => by simp at h
  | (y, p) :: ps, vs, k, hl, hk, hlen => by
    by_cases hy : y = x
    · subst hy
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
      subst hl
      simp only [Sig.wordIndex, ↓reduceIte, Option.some.injEq] at hk
      subst hk
      match vs, hlen with
      | v :: vs, _ => simp [Sig.lists]
    · have hxy : (x == y) = false := by simpa using Ne.symm hy
      simp only [List.lookup, hxy] at hl
      simp only [Sig.wordIndex, hy, ↓reduceIte, Option.map_eq_some_iff] at hk
      obtain ⟨k', hk', rfl⟩ := hk
      simp only [List.flatMap_cons, List.length_append] at hlen
      cases p with
      | int ty b =>
        have e : (Param.words 64 (.int ty b)).length = 1 := rfl
        rw [e] at hlen ⊢
        rcases vs with _ | ⟨_, vs⟩
        · simp at hlen <;> omega
        · simp only [List.length_cons] at hlen
          simp only [Sig.lists]
          exact tableRegion_mem_lists ps vs k' hl hk' (by omega)
      | array w e n =>
        have e : (Param.words 64 (.array w e n)).length = 1 := rfl
        rw [e] at hlen ⊢
        rcases vs with _ | ⟨_, vs⟩
        · simp at hlen <;> omega
        · simp only [List.length_cons] at hlen
          simp only [Sig.lists]
          exact tableRegion_mem_lists ps vs k' hl hk' (by omega)
      | slice w e l =>
        have e : (Param.words 64 (.slice w e l)).length = 2 := rfl
        rw [e] at hlen ⊢
        rcases vs with _ | ⟨_, _ | ⟨_, vs⟩⟩
        · simp at hlen <;> omega
        · simp at hlen <;> omega
        · simp only [List.length_cons] at hlen
          simp only [Sig.lists]
          exact tableRegion_mem_lists ps vs k' hl hk' (by omega)
      | slices e c =>
        have e : (Param.words 64 (.slices e c)).length = 2 := rfl
        rw [e] at hlen ⊢
        rcases vs with _ | ⟨_, _ | ⟨_, vs⟩⟩
        · simp at hlen <;> omega
        · simp at hlen <;> omega
        · simp only [List.length_cons] at hlen
          simp only [Sig.lists]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (tableRegion_mem_lists ps vs k' hl hk' (by omega)))
      | table J =>
        have e : (Param.words 64 (.table J)).length = 1 := rfl
        rw [e] at hlen ⊢
        rcases vs with _ | ⟨_, vs⟩
        · simp at hlen <;> omega
        · simp only [List.length_cons] at hlen
          simp only [Sig.lists]
          exact List.mem_cons_of_mem _ (tableRegion_mem_lists ps vs k' hl hk' (by omega))
      | inOutSlice e d l =>
        have e : (Param.words 64 (.inOutSlice e d l)).length = 3 := rfl
        rw [e] at hlen ⊢
        rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, vs⟩⟩⟩
        · simp at hlen <;> omega
        · simp at hlen <;> omega
        · simp at hlen <;> omega
        · simp only [List.length_cons] at hlen
          simp only [Sig.lists]
          exact tableRegion_mem_lists ps vs k' hl hk' (by omega)

/-- Each table of `ts` is a parameter of `sig` of an interface whose words
hold all of the table's. -/
def tablesFit (sig : Sig) (ts : List (String × List FnTable)) : Bool :=
  ts.all fun t => match sig.params.lookup t.1 with
    | some (.table I) => t.2.all fun T => decide (T.fns.length + T.data.length ≤ I.words)
    | _ => false

theorem tablesFit_of {sig : Sig} {ts : List (String × List FnTable)} (h : tablesFit sig ts = true)
    {t : String × List FnTable} (ht : t ∈ ts) :
    ∃ I, sig.params.lookup t.1 = some (.table I) ∧ ∀ T ∈ t.2, T.fns.length + T.data.length ≤ I.words := by
  have h' := List.all_eq_true.mp h t ht
  split at h'
  · next I hI => exact ⟨I, hI, fun T hT => of_decide_eq_true (List.all_eq_true.mp h' T hT)⟩
  · exact absurd h' Bool.false_ne_true

theorem contains_tab {p : Addr} {N i j : Nat} (hi : i < N) (hj : j < 8) :
    (Sig.tableRegion 64 p N).Contains (p + BitVec.ofNat 64 (64 / 8 * i) + BitVec.ofNat 64 j) 1 := by
  rw [Offset.add_add]
  simp only [Sig.tableRegion, Region.Contains]
  rw [BitVec.add_comm p, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  have := Nat.mod_le (64 / 8 * i + j) (2 ^ 64)
  omega

theorem tableHeld_congr {m m' : Mem} {p : Addr} {N : Nat} {ws : List (BitVec 64)} (hl : ws.length ≤ N)
    (h : ∀ a, (Sig.tableRegion 64 p N).Contains a 1 → m a = m' a) :
    Abi.tableHeld 64 m p ws ↔ Abi.tableHeld 64 m' p ws := by
  have e : ∀ i < ws.length, m.readW (p + BitVec.ofNat 64 (64 / 8 * i)) 64 =
      m'.readW (p + BitVec.ofNat 64 (64 / 8 * i)) 64 :=
    fun i hi => Mem.readW_congr fun j hj => h _ (contains_tab (by omega) (by omega))
  exact ⟨fun hh i hi => (e i hi).symm.trans (hh i hi), fun hh i hi => (e i hi).trans (hh i hi)⟩

theorem fnAddr_of_syms {s s' : State} (h : s'.syms = s.syms) : isa.fnAddr s' = isa.fnAddr s :=
  funext fun n => congrFun h n

theorem tabArg_same {sig : Sig} {s s' : State} (hs : ArgsSame sig s s') (x : String) :
    tabArg sig s' x = tabArg sig s x := by
  unfold tabArg; rw [hs.2.1]

theorem held_same {sig : Sig} {ts : List (String × List FnTable)} (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hfit : tablesFit sig ts = true) {s s' : State} (hs : ArgsSame sig s s') {t : String × List FnTable}
    (ht : t ∈ ts) {p : Addr} (hp : tabArg sig s t.1 = some p) {T : FnTable} (hT : T ∈ t.2) :
    Abi.tableHeld abi.ptrBits (abi.mem s') p (T.words isa s') ↔
      Abi.tableHeld abi.ptrBits (abi.mem s) p (T.words isa s) := by
  obtain ⟨I, hI, hfI⟩ := tablesFit_of hfit ht
  obtain ⟨k, hk', rfl⟩ := Option.map_eq_some_iff.mp hp
  have hr := tableRegion_mem_lists (pb := 64) (m := s.mem) sig.params (allArgs sig s) k hI hk'
    (by rw [allArgs_length sig s hk]; exact Nat.le_refl _)
  have hw : T.words isa s' = T.words isa s := by
    show T.fns.map (isa.fnAddr s') ++ T.data = T.fns.map (isa.fnAddr s) ++ T.data
    rw [fnAddr_of_syms hs.1]
  rw [hw]
  exact tableHeld_congr (by simp only [FnTable.words, List.length_append, List.length_map]; exact hfI T hT)
    fun a ha => hs.2.2 _ hr a ha

theorem argsOnly_tables {sig : Sig} {ts : List (String × List FnTable)}
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hfit : tablesFit sig ts = true) :
    ArgsOnly sig (tabP sig ts) (tabQ sig ts) := by
  refine ⟨fun s s' hs ⟨h₁, h₂⟩ => ⟨fun t ht => ?_, ?_⟩, fun s₁ s₂ s₁' s₂' h₁ h₂ ⟨q₁, q₂⟩ => ⟨?_, ?_⟩⟩
  · obtain ⟨p, hp, T, hT, hh⟩ := h₁ t ht
    exact ⟨p, (tabArg_same hs t.1).trans hp, T, hT, (held_same hk hfit hs ht hp hT).mpr hh⟩
  · rw [fnAddr_of_syms hs.1]; exact h₂
  · intro f hf; rw [fnAddr_of_syms h₁.1, fnAddr_of_syms h₂.1]; exact q₁ f hf
  · intro t ht p₁ p₂ hp₁ hp₂ T hT
    rw [tabArg_same h₁] at hp₁; rw [tabArg_same h₂] at hp₂
    exact (held_same hk hfit h₁ ht hp₁ hT).trans
      ((q₂ t ht p₁ p₂ hp₁ hp₂ T hT).trans (held_same hk hfit h₂ ht hp₂ hT).symm)

/-! ## The frame around a function with tables -/

/-- `SaveArgsFactsP` of a function with the tables `t :: ts`. -/
structure SaveArgsFactsT (api : Api) (t : String × List FnTable) (ts : List (String × List FnTable))
    (stack b : Nat) : Prop where
  uniform : ∃ (pre : Curry (api.sig.words abi.ptrBits) (Mem → Prop)) (post : api.sig.Post abi.ptrBits)
      (leak : Option (Curry (api.sig.words abi.ptrBits) (Mem → List Nat))),
      (∀ n, api.contract (abi.withTables api.sig (t :: ts)) n =
      api.sig.contract (abi.withTables api.sig (t :: ts)) pre post api.writeArgs n leak) ∧
    PreLocalA api.sig pre ∧ PostLocalP api.sig pre post ∧ Sig.LeakLocalLP abi.ptrBits api.sig pre leak
  args : 6 ≤ (api.sig.words abi.ptrBits).length ∧ 0 < nStack api.sig
  frame : 8 * nStack api.sig + 8 ≤ b ∧ b < 4096 ∧ b % 16 = 8
  fit : tablesFit api.sig (t :: ts) = true
  sat : ∃ s, (api.contract (abi.withTables api.sig (t :: ts)) (stack + b + 8)).pre s

/-- `Unscrubbed.savedArgsP` of a function with tables. -/
theorem Unscrubbed.savedArgsT {api : Api} (r : Unscrubbed api target) {c : Prog isa} {rb rb' b : Nat}
    {t : String × List FnTable} {ts : List (String × List FnTable)}
    (h : VerifiedScrubbed target c r.contract rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ r.stack)
    (hin : UpperLock.inames c = UpperLock.inames r.code) (hic : tablesCall r.code r.tables = true)
    (hpost : PostOut (api.contract (abi.withTables api.sig (t :: ts)) (r.stack + b + 8)) rb')
    (hcs : r.consts = []) (htb : r.tables = t :: ts)
    (hf : SaveArgsFactsT api t ts r.stack b) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs b (nStack api.sig) c)
      (api.contract (abi.withTables api.sig (t :: ts)) (r.stack + b + 8)) rb := by
  obtain ⟨⟨pre, post, leak, hu, hlp, hlq, hll⟩, ⟨hk, hm⟩, ⟨hb₁, hb₂, hb₃⟩, hfit, hsat⟩ := hf
  have hA : (abi.withConsts r.consts).withTables api.sig r.tables = abi.withTables api.sig (t :: ts) := by
    rw [hcs, htb]; rfl
  have e : r.contract = api.sig.contract (abi.withTables api.sig (t :: ts)) pre post api.writeArgs r.stack leak := by
    rw [r.ofApi, hA]; exact hu _
  rw [e, contract_withTables hk] at h
  have hsy := tablesCall_syms (r := r) hic (A := abi.withTables api.sig (t :: ts)) (pre := pre) (post := post) (wa := api.writeArgs)
    (stack := r.stack + b + 8) (leak := leak) hA.symm
  rw [← hin, contract_withTables hk] at hsy
  rw [hu, contract_withTables hk] at hpost hsat ⊢
  have hr := room_of_sat hm (let ⟨s, hs⟩ := hsat; ⟨s, hs.1⟩)
  exact VerifiedScrubbed.saveArgsPQ (argsOnly_tables hk hfit) h hk hm ⟨hb₁, hb₂, by omega⟩ hsp hd hlp hlq
    hpost hll (fun s₁ s₂ _ _ hp => hsy s₁ s₂ hp) hsat (by omega)

/-- `sat_anti` under a calling convention with tables. -/
theorem sat_antiT {t : String × List FnTable} {ts : List (String × List FnTable)} {sig : Sig}
    {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {k k' : Nat}
    (h6 : 6 ≤ (sig.words abi.ptrBits).length) (hk : k ≤ k')
    (h : ∃ s, (sig.contract (abi.withTables sig (t :: ts)) pre post wa k' leak).pre s) :
    ∃ s, (sig.contract (abi.withTables sig (t :: ts)) pre post wa k leak).pre s := by
  rw [contract_withTables h6] at h ⊢
  obtain ⟨s, hs, hp⟩ := h
  exact ⟨s, pre_anti hk hs, hp⟩

/-- The depth of the code `verifiedScrubbedOrUpFill` cleans up. -/
theorem upFill_depth {v : VecLevel} {a c : Prog isa}
    {σ : String → Option (String × Prog isa)} {n : String → Nat} {m : Nat} {N : List String} {stack : Nat}
    (hf : TFill m N (fillCallsG σ a) c)
    (hσu : v = .sse → ∀ f g d, σ f = some (g, d) → upCallee (.call g d) (n f) = true)
    (hσc : v ≠ .sse → ∀ f g d, σ f = some (g, d) → calleeSide (.call g d) v.level (n f) = true)
    (ha : upStubT a n stack = true) : c.x86_64Depth ≤ stack := by
  simp only [upStubT, Bool.and_eq_true, ble_depthGK, decide_eq_true_eq] at ha
  obtain ⟨⟨hd, -⟩, -⟩ := ha
  cases v with
  | sse =>
    have hσ : ∀ f g d, σ f = some (g, d) → (Code.call g d : Prog isa).x86_64Depth ≤ n f := by
      intro f g d h
      have := hσu rfl f g d h
      simp only [upCallee, lvAll_one, upF_eq, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1.1.1
    exact Nat.le_trans hf.depth_le (Nat.le_trans (fillCallsG_depth hσ a) hd)
  | avx => exact Nat.le_trans hf.depth_le (Nat.le_trans (fillG_of (hσc (by decide)) a).depth_le hd)
  | evex => exact Nat.le_trans hf.depth_le (Nat.le_trans (fillG_of (hσc (by decide)) a).depth_le hd)

/-- `verifiedScrubbedOrUpFill` in a frame that saves `rbp` and copies the
stack arguments, of a function with tables. -/
theorem verifiedScrubbedOrUpFillAT {lm : Nat} {api : Api} (r : Unscrubbed api target) (v : VecLevel) {a : Prog isa}
    {σ : String → Option (String × Prog isa)} {n : String → Nat} {m : Nat} {N : List String}
    {stack rb b mm : Nat} {t : String × List FnTable} {ts : List (String × List FnTable)}
    (hpost : PostOut r.contract (retBitsOf r))
    (hpost' : PostOut (api.contract (abi.withTables api.sig (t :: ts)) (r.stack + b + 8)) (retBitsOf r))
    (hf : TFill m N (fillCallsG σ a) r.code)
    (hN : ∀ f ∈ N, f ∈ tableFns r.tables)
    (hσu : v = .sse → ∀ f g d, σ f = some (g, d) → upCallee (.call g d) (n f) = true)
    (hσc : v ≠ .sse → ∀ f g d, σ f = some (g, d) → calleeSide (.call g d) v.level (n f) = true)
    (hsf : SaveArgsFactsT api t ts r.stack b)
    (hcs : r.consts = [] := by rfl) (htb : r.tables = t :: ts := by rfl)
    (hn : r.stack = stack := by rfl) (hb : retBitsOf r = rb := by rfl) (hm : nStack api.sig = mm := by rfl)
    (ha : upStubT a n stack = true := by rw [upStubT]; lit_decide)
    (hl : litSide stack rb = true := by decide)
    {kc : Contract isa}
    (hkc : api.contract (abi.withTables api.sig (t :: ts)) (r.stack + b + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs b mm (scrubAll v rb stack r.code lm)) kc rb := by
  have h := verifiedScrubbedOrUpFill (lm := lm) r v hpost hf hN hσu hσc hn hb ha hl
  have hic : tablesCall r.code r.tables = true := by
    unfold tablesCall
    exact List.all_eq_true.mpr fun f hf' => decide_eq_true (hN f (hf.inames f hf'))
  have hd := upFill_depth hf hσu hσc ha
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  subst hkc hm hn hb
  exact Unscrubbed.savedArgsT r h (scrubKs_spSafe r.spSafe) (scrubKs_depth_of hd hl'.1.1.2)
    (scrubKs_inames_eq ..) hic hpost' hcs htb hsf

/-- `verifiedScrubbedAllUpFill` in the frame that saves `rbp` and copies the
stack arguments, for a function with tables. -/
theorem verifiedScrubbedAllUpFillAT {lm : Nat} {api : Api} (r : Unscrubbed api target) {a : Prog isa} {m : Nat}
    {N : List String} {stack rb b mm : Nat} {t : String × List FnTable} {ts : List (String × List FnTable)}
    (hpost : PostOut r.contract (retBitsOf r))
    (hpost' : PostOut (api.contract (abi.withTables api.sig (t :: ts)) (r.stack + b + 8)) (retBitsOf r))
    (hf : TFill m N a r.code) (hN : ∀ f ∈ N, f ∈ tableFns r.tables)
    (hsf : SaveArgsFactsT api t ts r.stack b)
    (hcs : r.consts = [] := by rfl) (htb : r.tables = t :: ts := by rfl)
    (hn : r.stack = stack := by rfl) (hb : retBitsOf r = rb := by rfl) (hm : nStack api.sig = mm := by rfl)
    (ha : stubUp a stack = true := by lit_decide)
    (hl : litSide stack rb = true := by decide)
    {kc : Contract isa}
    (hkc : api.contract (abi.withTables api.sig (t :: ts)) (r.stack + b + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs b mm (scrubAll .sse rb stack r.code lm)) kc rb := by
  have h := verifiedScrubbedAllUpFill (lm := lm) r hpost hf hN hn hb ha hl
  have hic : tablesCall r.code r.tables = true := by
    unfold tablesCall
    exact List.all_eq_true.mpr fun f hf' => decide_eq_true (hN f (hf.inames f hf'))
  have ha' := ha
  simp only [stubUp, lvAll_one, Bool.and_eq_true, decide_eq_true_eq] at ha'
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  subst hkc hm hn hb
  exact Unscrubbed.savedArgsT r h (scrubKs_spSafe r.spSafe)
    (scrubKs_depth_of (Nat.le_trans hf.depth_le ha'.1.1) hl'.1.1.2) (scrubKs_inames_eq ..) hic hpost' hcs htb hsf

end VG.X86_64.Scrub
