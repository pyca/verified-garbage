module

public import VerifiedGarbage.Proof.Framework.RISCV64.Framed
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubSel
public meta import VerifiedGarbage.Proof.Framework.Registration
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm

/-!
# Top-level functions with their cleanup, in a frame with a frame record (64-bit RISC-V)

`framedScrubbedAll` and `framedScrubbedSel` are `verifiedScrubbedAll` and
`verifiedScrubbedSel` for the code in `Impl.Frame.RISCV64.framed`: with the
same arguments, and a state that meets the contract with the frame record's
16 more bytes of stack, they give the theorem a registration binds, of the
function with its frame record and of its contract with that stack.
-/

/-- Proves `∃ pre post leak, k = sig.contract A pre post wa n leak ∧
k' = sig.contract A pre post wa n' leak`, unfolding `k` and `k'` until they
are applications of `Sig.contract`, as `of_sig` does one. -/
syntax (name := framedSig) "framed_sig" : tactic

/-- Unfolds the contract `k` of a goal `∃ s, k.pre s` until it is an
application of `Sig.contract`, so that a lemma about `Sig.contract` applies by
first-order unification. -/
syntax (name := satUnfold) "sat_unfold" : tactic

/-- Proves `∃ s, k.pre s` for a contract of arguments all in registers, with
16 more bytes of stack than the code needs, by `sat_regsOf` or
`sat_constsOf`: `frame_sat [0, 0, 0, 16]` with the integer arguments of
`satRegsOf`, in the order of the registers, zeros after the last given.
Without them, it tries those that preconditions fix (none; or one of them a
key length, a number of rounds or a count), each a few hundredths of a second:
give those that are not zero. After them come, each optional, `tables` and a proof of
`tablesOk` of the contract's tables, which otherwise the kernel evaluates,
counting their words (seconds for a large table: `tablesOk_one`), and `using`
and the proof of the precondition. -/
syntax (name := frameSat) "frame_sat" ("[" num,* "]")? (&"tables" term:max)? ("using" term)? : tactic

/-- What `frame_sat` tries on the precondition of `satRegsOf`'s state. -/
syntax "sat_pre_tac" : tactic
macro_rules
  | `(tactic| sat_pre_tac) => `(tactic| first
      | trivial
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact Or.inr rfl
      | exact Nat.zero_lt_succ _
      | exact Nat.zero_le _
      | exact ⟨Nat.zero_lt_succ _, Nat.zero_le _⟩
      | (rw [Curry.apply_const]; trivial)
      | decide)

public meta section

namespace VG.RISCV64.FramedTactics

open Lean Meta Elab Tactic

/-- The left-hand sides of the two equations under the existential
quantifiers of `e`. -/
partial def lhss : Expr → Option (Expr × Expr)
  | .app (.app (.const ``Exists _) _) (.lam _ _ b _) => lhss b
  | e => do
    let (p, q) ← e.and?
    let (_, a, _) ← p.eq?
    let (_, b, _) ← q.eq?
    some (a, b)

elab_rules : tactic
  | `(tactic| framed_sig) => do
    let g ← getMainGoal
    let ty ← instantiateMVars (← g.getType)
    let some (a, b) := lhss ty | throwError "framed_sig: the goal is not `∃ pre post leak, _ = _ ∧ _ = _`: {ty}"
    if a.hasLooseBVars || b.hasLooseBVars then
      throwError "framed_sig: the contracts depend on `pre`, `post` or `leak`: {ty}"
    let a' ← VG.RegistrationTactics.toSigContract a
    let b' ← VG.RegistrationTactics.toSigContract b
    setGoals [← g.replaceTargetDefEq
      (ty.replace fun e => if e == a then some a' else if e == b then some b' else none)]
    evalTactic (← `(tactic| exact ⟨_, _, _, rfl, rfl⟩))

elab_rules : tactic
  | `(tactic| sat_unfold) => do
    let g ← getMainGoal
    let ty ← instantiateMVars (← g.getType)
    let some k := (ty.find? fun e => e.isAppOfArity ``Contract.pre 2).map (·.appArg!)
      | throwError "sat_unfold: the goal is not `∃ s, k.pre s`: {ty}"
    let k' ← VG.RegistrationTactics.toSigContract k
    setGoals [← g.replaceTargetDefEq (ty.replace fun e => if e == k then some k' else none)]

/-- The candidates for `satRegsOf`'s integers: none, or one of them set. -/
def satCands : List (List Nat) :=
  [] :: (List.range 8).flatMap fun p =>
    [16, 10, 18, 12, 1, 32, 14, 24, 64].map fun v => List.replicate p 0 ++ [v]

elab_rules : tactic
  | `(tactic| frame_sat $[[$ns,*]]? $[tables $ht]? $[using $hp]?) => do
    evalTactic (← `(tactic| sat_unfold))
    let hp ← match hp with
      | some hp => `(tactic| exact $hp)
      | none => `(tactic| sat_pre_tac)
    let run (ints : Term) : TacticM Unit := do
      if let some ht := ht then
        evalTactic (← `(tactic| exact $(mkIdent `VG.RISCV64.Scrub.sat_constsOfP) $ints (by $hp:tactic) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) $ht))
      else
        evalTactic (← `(tactic| first
          | exact $(mkIdent `VG.RISCV64.Scrub.sat_regsOfP) $ints (by $hp:tactic) (by decide) (by decide)
              (by decide +kernel)
          | exact $(mkIdent `VG.RISCV64.Scrub.sat_constsOfP) $ints (by $hp:tactic) (by decide) (by decide)
              (by decide +kernel) (by decide +kernel) (by decide +kernel)))
    if let some ns := ns then return ← run (← `(term| [$ns,*]))
    let mut errs : Array MessageData := #[]
    for c in satCands do
      let st ← saveState
      try
        Term.withoutErrToSorry
          (run (← `(term| [$((c.map fun n => Syntax.mkNumLit (toString n)).toArray),*])))
        if (← getUnsolvedGoals).isEmpty then return
        st.restore
      catch e =>
        if c == [] then errs := errs.push m!"{c}: {e.toMessageData}"
        st.restore
    throwError "frame_sat: no candidate satisfies the precondition {errs}"

end VG.RISCV64.FramedTactics

end

@[expose] public section

namespace VG.RISCV64.Scrub

open VG.Impl.Scrub.RISCV64

/-- The calling convention of a registration's contract. -/
abbrev rabi {api : Api} (r : Unscrubbed api target) : Abi isa :=
  (target.abi.withConsts r.consts).withTables api.sig r.tables

theorem frameAbiOf {api : Api} (r : Unscrubbed api target) (hk : (api.sig.words 64).length ≤ 8) :
    FrameAbi (rabi r) :=
  (FrameAbi.abi.withConsts _).withTables _ (by rwa [Abi.ptrBits_withConsts]) _

theorem words_rabi {api : Api} (r : Unscrubbed api target) (hk : (api.sig.words 64).length ≤ 8) :
    (api.sig.words (rabi r).ptrBits).length ≤ 8 := by
  rwa [Abi.ptrBits_withTables, Abi.ptrBits_withConsts]

theorem inames_runL (k n : Nat) : inames (runL k n : Prog isa) = [] := by
  unfold runL; split <;> rfl

theorem inames_runsL : ∀ rs : List (Nat × Nat), inames (runsL rs : Prog isa) = []
  | [] => rfl
  | (k, n) :: rs => by simp only [runsL, inames, inames_runL, inames_runsL rs, List.append_nil]

theorem inames_wipeSelL : ∀ fs : List (Nat × List (Nat × Nat)), inames (wipeSelL fs : Prog isa) = []
  | [] => rfl
  | (b, rs) :: bs => by
    simp only [wipeSelL, inames, inames_runsL, inames_wipeSelL bs, List.append_nil]

/-- The cleanup calls nothing indirectly. -/
theorem inames_scrubSel {rb : Nat} {fs : List (Nat × List (Nat × Nat))} {c : Prog isa} :
    inames (scrubSel rb fs c) = inames c := by
  simp only [scrubSel, scrubSelBodyL, scrubTailSelL, inames, inames_wipeSelL, List.append_nil]

/-- Code that calls indirectly only the functions of its tables. -/
theorem syms_of_tablesCall {api : Api} {r : Unscrubbed api target} {c : Prog isa}
    (htc : tablesCall c r.tables = true) :
    ∀ s₁ s₂, (rabi r).pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n :=
  fun _ _ hp n hn => tables_pub_syms hp n (of_decide_eq_true (List.all_eq_true.mp htc n hn))

/-- `verifiedScrubbedAll` of the function in its frame (`framed`), whose
contract `k'` is the registration's with 16 more bytes of stack: from the
same arguments, and a state that meets `k'`. -/
theorem framedScrubbedAll {api : Api} (r : Unscrubbed api target) {W rb : Nat} {k' : Contract isa}
    (hpost : PostOut r.contract rb) (hs : scrubSide r.code W rb r.tables = true)
    (hsat : ∃ s, k'.pre s)
    (hk' : ∃ pre post leak, r.contract = api.sig.contract (rabi r) pre post api.writeArgs W leak ∧
      k' = api.sig.contract (rabi r) pre post api.writeArgs (W + 16) leak := by framed_sig)
    (hW : r.stack = W := by rfl) (hb : retBitsOf r = rb := by rfl)
    (hk : (api.sig.words 64).length ≤ 8 := by decide) :
    VerifiedScrubbed target (Impl.Frame.RISCV64.framed (scrubAll rb W r.code)) k' rb := by
  obtain ⟨pre, post, leak, e, rfl⟩ := hk'
  have h := verifiedScrubbedAll r hpost hs hW hb
  obtain ⟨-, -, -, htc, -, -⟩ := of_scrubSide hs
  have hA := frameAbiOf r hk
  replace hk := words_rabi r hk
  rw [e] at h hpost
  exact framed_keptS hA h (by rw [inames_scrubAll]; exact syms_of_tablesCall htc) hk
    (hA.kept_of_scrubPost hk hpost) hsat

/-- `verifiedScrubbedSel` of the function in its frame (`framed`), whose
contract `k'` is the registration's with 16 more bytes of stack: from the
same arguments, and a state that meets `k'`. -/
theorem framedScrubbedSel {api : Api} (r : Unscrubbed api target)
    (fs : List (Nat × List (Nat × Nat))) (bp0 : List (Reg × Nat)) {code : Prog isa} {W rb : Nat}
    {k' : Contract isa}
    (hpost : PostOut r.contract rb) (hs : selSide fs W rb = true)
    (hbp : ∀ s, r.contract.pre s → ∀ e ∈ bp0, ∀ i < e.2, ∃ g ∈ s.rd ++ s.wr,
      g.Contains (s.gpr e.1 + BitVec.ofNat 64 i) 1)
    (hres : ∃ hc, (rtaint.check (RTaint.init W bp0) (scrubSelBody fs code) hc).any
      (RTaint.done 64) = true)
    (hsat : ∃ s, k'.pre s)
    (hfp : noFp code = true := by lit_decide)
    (htc : tablesCall code [] = true := by lit_decide)
    (hk' : ∃ pre post leak, r.contract = api.sig.contract (rabi r) pre post api.writeArgs W leak ∧
      k' = api.sig.contract (rabi r) pre post api.writeArgs (W + 16) leak := by framed_sig)
    (hc : r.code = code := by rfl) (hW : r.stack = W := by rfl)
    (hb : retBitsOf r = rb := by rfl) (hk : (api.sig.words 64).length ≤ 8 := by decide) :
    VerifiedScrubbed target (Impl.Frame.RISCV64.framed (scrubSel rb fs code)) k' rb := by
  obtain ⟨pre, post, leak, e, rfl⟩ := hk'
  have h := verifiedScrubbedSel r fs bp0 hpost hs hbp hres hfp hc hW hb
  have hA := frameAbiOf r hk
  replace hk := words_rabi r hk
  rw [e] at h hpost
  exact framed_keptS hA h (by rw [inames_scrubSel]; exact syms_of_tablesCall_nil htc) hk
    (hA.kept_of_scrubPost hk hpost) hsat

/-- `sat_regsOf`, its precondition first, which `frame_sat` checks first. -/
theorem sat_regsOfP (ints : List Nat) {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hp : Curry.apply (sig.words abi.ptrBits) pre (regArgs sig (satRegsOf sig ints)) (fun _ => 0))
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hs : stack ≤ 2 ^ 20)
    (hc : Sig.check abi sig wa (2 ^ 20) (satRegsOf sig ints) = true) :
    ∃ s, (sig.contract abi pre post wa stack leak).pre s :=
  sat_regsOf ints hk hs hc hp

/-- `tablesOk` of two tables, from their lengths: the kernel takes seconds to count the words of a large one. -/
theorem tablesOk_two {n n' : String} {w w' : List (BitVec 64)} (hn : n ≠ n') {l l' : Nat} (hw : w.length = l) (hw' : w'.length = l')
    (hl : decide (l < 2 ^ 26 ∧ l' < 2 ^ 26) = true) : tablesOk [(n, w), (n', w')] = true := by
  obtain ⟨h, h'⟩ := of_decide_eq_true hl
  simp only [tablesOk, List.map_cons, List.map_nil, List.all_cons, List.all_nil, List.length_cons, List.length_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨hn, hw ▸ h, hw' ▸ h'⟩, by decide⟩

/-- `tablesOk` of a table, from its length. -/
theorem tablesOk_one {n : String} {w : List (BitVec 64)} {l : Nat} (hw : w.length = l) (hl : decide (l < 2 ^ 26) = true) :
    tablesOk [(n, w)] = true := by
  simp only [tablesOk, List.map_cons, List.map_nil, List.all_cons, List.all_nil, List.length_cons, List.length_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true, true_and]
  exact ⟨hw ▸ of_decide_eq_true hl, by decide⟩

/-- `sat_constsOf`, its precondition first, which `frame_sat` checks first. -/
theorem sat_constsOfP (ints : List Nat) {sig : Sig} {c₀ : String × List (BitVec 64)}
    {cs : List (String × List (BitVec 64))} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hp : Curry.apply (sig.words abi.ptrBits) pre (regArgs sig (satRegsOf sig ints)) (tablesMem 0 (c₀ :: cs)))
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hs : stack ≤ 2 ^ 20)
    (hc : Sig.check abi sig wa (2 ^ 20) (satTablesOf sig ints (c₀ :: cs)) = true)
    (hb : (satRegsOf sig ints).wr.all (fun r => decide (r.base.toNat + r.len ≤ 2 ^ 50)) = true)
    (ht : tablesOk (c₀ :: cs) = true) :
    ∃ s, (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak).pre s :=
  sat_constsOf ints hk hs hc hb ht hp

end VG.RISCV64.Scrub
