module

public import VerifiedGarbage.Proof.Framework.PPC64LE.Framed
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.PPC64LE.Consts
public import VerifiedGarbage.Proof.Framework.ConstMem
public meta import VerifiedGarbage.Proof.Framework.Registration
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm

/-!
# Top-level functions with their cleanup, in a frame with a frame record (PowerPC)

`framedScrubbedAll` and `framedScrubbedWiped` are `verifiedScrubbedAll` and
`verifiedScrubbedWiped` for the code in `Impl.Frame.PPC64LE.framed`: with the
same arguments, and a state that meets the contract with 56 more bytes of
stack, they give the theorem a registration binds, of the function with its
frame record and of its contract with that stack. The record takes 32 bytes
below the stack pointer and the LR save doubleword in the caller's frame; the
other 24 keep that doubleword from wrapping around to addresses the inner
code's frames reach (`framed_run`).
-/

/-- Proves `∃ pre post leak, k = sig.contract A pre post wa n leak ∧
k' = sig.contract A pre post wa n' leak`, unfolding `k` and `k'` until they
are applications of `Sig.contract`, as `of_sig` does one (`framed_sig` on RISC-V). -/
syntax (name := ppcFramedSig) "ppc_framed_sig" : tactic

/-- Unfolds the contract `k` of a goal `∃ s, k.pre s` until it is an
application of `Sig.contract`, so that a lemma about `Sig.contract` applies by
first-order unification. -/
syntax (name := ppcSatUnfold) "ppc_sat_unfold" : tactic

/-- Proves `∃ s, k.pre s` for a contract of arguments all in registers, with
16 more bytes of stack than the code needs, by `sat_regsOf` or
`sat_constsOf`: `ppc_frame_sat [0, 0, 0, 16]` with the integer arguments of
`satRegsOf`, in the order of the registers, zeros after the last given.
Without them, it tries those that preconditions fix (none; or one of them a
key length, a number of rounds or a count), each a few hundredths of a second:
give those that are not zero. After them come, each optional, `tables` and a proof of
`tablesOk` of the contract's tables, which otherwise the kernel evaluates,
counting their words (seconds for a large table: `tablesOk_one`), and `using`
and the proof of the precondition. -/
syntax (name := ppcFrameSat) "ppc_frame_sat" ("[" num,* "]")? (&"tables" term:max)? ("using" term)? : tactic

/-- What `ppc_frame_sat` tries on the precondition of `satRegsOf`'s state. -/
syntax "ppc_sat_pre_tac" : tactic
macro_rules
  | `(tactic| ppc_sat_pre_tac) => `(tactic| first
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

namespace VG.PPC64LE.FramedTactics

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
  | `(tactic| ppc_framed_sig) => do
    let g ← getMainGoal
    let ty ← instantiateMVars (← g.getType)
    let some (a, b) := lhss ty | throwError "ppc_framed_sig: the goal is not `∃ pre post leak, _ = _ ∧ _ = _`: {ty}"
    if a.hasLooseBVars || b.hasLooseBVars then
      throwError "ppc_framed_sig: the contracts depend on `pre`, `post` or `leak`: {ty}"
    let a' ← VG.RegistrationTactics.toSigContract a
    let b' ← VG.RegistrationTactics.toSigContract b
    setGoals [← g.replaceTargetDefEq
      (ty.replace fun e => if e == a then some a' else if e == b then some b' else none)]
    evalTactic (← `(tactic| exact ⟨_, _, _, rfl, rfl⟩))

elab_rules : tactic
  | `(tactic| ppc_sat_unfold) => do
    let g ← getMainGoal
    let ty ← instantiateMVars (← g.getType)
    let some k := (ty.find? fun e => e.isAppOfArity ``Contract.pre 2).map (·.appArg!)
      | throwError "ppc_sat_unfold: the goal is not `∃ s, k.pre s`: {ty}"
    let k' ← VG.RegistrationTactics.toSigContract k
    setGoals [← g.replaceTargetDefEq (ty.replace fun e => if e == k then some k' else none)]

/-- The candidates for `satRegsOf`'s integers: none, or one of them set. -/
def satCands : List (List Nat) :=
  [] :: (List.range 8).flatMap fun p =>
    [16, 10, 18, 12, 1, 32, 14, 24, 64].map fun v => List.replicate p 0 ++ [v]

elab_rules : tactic
  | `(tactic| ppc_frame_sat $[[$ns,*]]? $[tables $ht]? $[using $hp]?) => do
    evalTactic (← `(tactic| ppc_sat_unfold))
    let hp ← match hp with
      | some hp => `(tactic| exact $hp)
      | none => `(tactic| ppc_sat_pre_tac)
    let run (ints : Term) : TacticM Unit := do
      if let some ht := ht then
        evalTactic (← `(tactic| exact $(mkIdent `VG.PPC64LE.Scrub.sat_constsOfP) $ints (by $hp:tactic) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) $ht))
      else
        evalTactic (← `(tactic| first
          | exact $(mkIdent `VG.PPC64LE.Scrub.sat_regsOfP) $ints (by $hp:tactic) (by decide) (by decide)
              (by decide +kernel)
          | exact $(mkIdent `VG.PPC64LE.Scrub.sat_constsOfP) $ints (by $hp:tactic) (by decide) (by decide)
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
    throwError "ppc_frame_sat: no candidate satisfies the precondition {errs}"

end VG.PPC64LE.FramedTactics

end

@[expose] public section

namespace VG.PPC64LE.Scrub

open VG.Impl.Scrub.PPC64LE

/-- The calling convention of a registration's contract. -/
abbrev rabi {api : Api} (r : Unscrubbed api target) : Abi isa :=
  (target.abi.withConsts r.consts).withTables api.sig r.tables

theorem frameAbiOf {api : Api} (r : Unscrubbed api target) (hk : (api.sig.words 64).length ≤ 8) :
    FrameAbi (rabi r) :=
  (FrameAbi.abi.withConsts _).withTables _ (by rwa [Abi.ptrBits_withConsts]) _

theorem words_rabi {api : Api} (r : Unscrubbed api target) (hk : (api.sig.words 64).length ≤ 8) :
    (api.sig.words (rabi r).ptrBits).length ≤ 8 := by
  rwa [Abi.ptrBits_withTables, Abi.ptrBits_withConsts]

theorem inames_wipe : ∀ cs : List Nat, inames (wipe cs : Prog isa) = []
  | [] => rfl
  | [_] => rfl
  | _ :: c' :: cs => by
    simp only [wipe, wipeFrame, inames, inames_wipe (c' :: cs), List.append_nil]

/-- The cleanup calls nothing indirectly. -/
theorem inames_scrubAll {rb d : Nat} {cl : Clear} {c : Prog isa} :
    inames (scrubAll rb d cl c) = inames c := by
  simp only [scrubAll, scrubTail, inames, inames_wipe, List.append_nil]

/-- Code that calls indirectly only the functions of its tables. -/
theorem syms_of_keepsB {api : Api} {r : Unscrubbed api target} {c : Prog isa} {cl : Clear} {rb d : Nat}
    (hk : keepsB c cl (tableFns r.tables) = true) {pre post wa stack leak} :
    ∀ s₁ s₂, (api.sig.contract (rabi r) pre post wa stack leak).pub s₁ s₂ →
      ∀ n ∈ inames (scrubAll rb d cl c), s₁.syms n = s₂.syms n := by
  intro _ _ hp n hn
  rw [inames_scrubAll] at hn
  exact tables_pub_syms (contract_pub hp) n (inames_of_keepsB hk n hn)

/-- The stack the code with its cleanup uses: what `scrubSide` states. -/
theorem depth_of_scrubSide {c : Prog isa} {d rb : Nat} {cl : Clear} {ts : List (String × List FnTable)}
    (hs : scrubSide c d rb cl ts = true) : (scrubAll rb d cl c).ppc64leDepth ≤ d := by
  simp only [scrubSide, Bool.and_eq_true, beq_iff_eq, depthK_eq, Nat.beq_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨hde, h16⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hs
  have := depth_scrubAll (rb := rb) (cl := cl) (c := c) h16
  omega_using [this, hde]

/-- The stack code that wipes its own frame uses, with its cleanup: the
frame's. -/
theorem depth_of_wipedSide {bytes words rb : Nat} {reg : Reg} {body : Prog isa} {cl : Clear}
    (hs : wipedSide (Impl.StackScratch.PPC64LE.withStackScratchWiped bytes reg words body) body bytes words rb cl = true) :
    (scrubAll rb 0 cl (Impl.StackScratch.PPC64LE.withStackScratchWiped bytes reg words body)).ppc64leDepth ≤ bytes := by
  simp only [wipedSide, Bool.and_eq_true, beq_iff_eq, depthK_eq, Nat.beq_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hd⟩, -⟩, -⟩, -⟩, -⟩ := hs
  have := depth_scrubAll (rb := rb) (cl := cl)
    (c := Impl.StackScratch.PPC64LE.withStackScratchWiped bytes reg words body) (d := 0) rfl
  have e : (Impl.StackScratch.PPC64LE.withStackScratchWiped bytes reg words body).ppc64leDepth = bytes := by
    simp only [Impl.StackScratch.PPC64LE.withStackScratchWiped, Impl.StackScratch.PPC64LE.withStackScratch,
      Code.ppc64leDepth, frameBytes, hd]
    omega_using []
  rw [e] at this
  omega_using [this]

/-- `verifiedScrubbedAll` of the function in its frame (`framed`), whose
contract `k'` is the registration's with 56 more bytes of stack: from the
same arguments, and a state that meets `k'`. -/
theorem framedScrubbedAll {api : Api} (r : Unscrubbed api target) (d : Nat) (cl : Clear) {W rb : Nat}
    {k' : Contract isa}
    (hpost : PostOut r.contract rb) (hs : scrubSide r.code d rb cl r.tables = true)
    (hsat : ∃ s, k'.pre s)
    (hk' : ∃ pre post leak, r.contract = api.sig.contract (rabi r) pre post api.writeArgs W leak ∧
      k' = api.sig.contract (rabi r) pre post api.writeArgs (W + 56) leak := by ppc_framed_sig)
    (hd : d ≤ r.stack := by first | decide | (dsimp only; decide))
    (hW : r.stack = W := by rfl) (hb : retBitsOf r = rb := by rfl)
    (hk : (api.sig.words 64).length ≤ 8 := by decide) :
    VerifiedScrubbed target (Impl.Frame.PPC64LE.framed (scrubAll rb d cl r.code)) k' rb := by
  obtain ⟨pre, post, leak, e, rfl⟩ := hk'
  have h := verifiedScrubbedAll r d cl hpost hs hd hb
  have hdep := depth_of_scrubSide hs
  have hkb : keepsB r.code cl (tableFns r.tables) = true := by
    simp only [scrubSide, Bool.and_eq_true] at hs; exact hs.1.2
  have hA := frameAbiOf r hk
  replace hk := words_rabi r hk
  rw [e] at h hpost
  have hdW : d ≤ W := hW ▸ hd
  exact framed_keptS hA h (syms_of_keepsB hkb) hk (by omega_using [hdep, hdW])
    (hA.kept_of_scrubPost hk hpost) hsat

/-- `verifiedScrubbedWiped` of the function in its frame (`framed`), whose
contract `k'` is the registration's with 56 more bytes of stack: from the
same arguments, and a state that meets `k'`. -/
theorem framedScrubbedWiped {api : Api} (r : Unscrubbed api target) (bytes : Nat) (reg : Reg)
    (words : Nat) (body : Prog isa) (cl : Clear) {W rb : Nat} {k' : Contract isa}
    (hc : r.code = Impl.StackScratch.PPC64LE.withStackScratchWiped bytes reg words body)
    (hpost : PostOut r.contract rb)
    (hs : wipedSide r.code body bytes words rb cl = true)
    (hsat : ∃ s, k'.pre s)
    (hk' : ∃ pre post leak, r.contract = api.sig.contract (rabi r) pre post api.writeArgs W leak ∧
      k' = api.sig.contract (rabi r) pre post api.writeArgs (W + 56) leak := by ppc_framed_sig)
    (hst : bytes ≤ r.stack := by first | decide | (dsimp only; decide))
    (hW : r.stack = W := by rfl) (hb : retBitsOf r = rb := by rfl)
    (hk : (api.sig.words 64).length ≤ 8 := by decide) :
    VerifiedScrubbed target (Impl.Frame.PPC64LE.framed (scrubAll rb 0 cl r.code)) k' rb := by
  obtain ⟨pre, post, leak, e, rfl⟩ := hk'
  have h := verifiedScrubbedWiped r bytes reg words body cl hc hpost hs hst hb
  have hkb : keepsB r.code cl [] = true := by
    simp only [wipedSide, Bool.and_eq_true] at hs; exact hs.1.2
  rw [hc] at hs
  have hdep := depth_of_wipedSide hs
  rw [← hc] at hdep
  have hA := frameAbiOf r hk
  replace hk := words_rabi r hk
  rw [e] at h hpost
  have hbW : bytes ≤ W := hW ▸ hst
  refine framed_keptS hA h (fun _ _ _ n hn => ?_) hk (by omega_using [hdep, hbW])
    (hA.kept_of_scrubPost hk hpost) hsat
  rw [inames_scrubAll] at hn
  exact absurd (inames_of_keepsB hkb n hn) (List.not_mem_nil)

/-- `satArg` with the values `ints` for the integers. -/
def satArgOf (sig : Sig) (ints : List Nat) (i : Nat) : BitVec 64 :=
  match (sig.words abi.ptrBits)[i]? with
  | some .addr => BitVec.ofNat 64 (2 ^ 40 * (i + 1))
  | _ => BitVec.ofNat 64 (ints.getD i 0)

/-- `satRegs` with the values `ints` for the integers (an entry for each
argument word, that of a pointer unused), and the slices that descriptors
list readable. -/
def satRegsOf (sig : Sig) (ints : List Nat) : State :=
  let g : Reg → BitVec 64 := fun r => match r with
    | .r3 => satArgOf sig ints 0 | .r4 => satArgOf sig ints 1 | .r5 => satArgOf sig ints 2
    | .r6 => satArgOf sig ints 3 | .r7 => satArgOf sig ints 4 | .r8 => satArgOf sig ints 5
    | .r9 => satArgOf sig ints 6 | .r10 => satArgOf sig ints 7 | _ => 0
  let vs := (argRegs.take (sig.words abi.ptrBits).length).map g
  let bufs := Sig.bufs sig.params vs
  { gpr := g, lr := 0, sp := BitVec.ofNat 64 (2 ^ 63), mem := fun _ => 0,
    rd := (bufs.filter (!·.2)).map (·.1) ++ Sig.lists abi.ptrBits (fun _ => 0) sig.params vs,
    wr := (bufs.filter (·.2)).map (·.1) }

/-- A contract whose arguments are all in registers is satisfiable with any
stack up to a megabyte if `satRegsOf` satisfies what `Sig.check` evaluates
and its further precondition. -/
theorem sat_regsOf (ints : List Nat) {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hs : stack ≤ 2 ^ 20)
    (hc : Sig.check abi sig wa (2 ^ 20) (satRegsOf sig ints) = true)
    (hp : Curry.apply (sig.words abi.ptrBits) pre (regArgs sig (satRegsOf sig ints)) (fun _ => 0)) :
    ∃ s, (sig.contract abi pre post wa stack leak).pre s := by
  refine FrameAbi.abi.stackMono hk hs ?_
  have hk' : (sig.words 64).length ≤ argRegs.length := hk
  refine ⟨satRegsOf sig ints, Sig.contract_pre_of_check hc ?_⟩
  simp only [Sig.wfPre, VG.PPC64LE.abi, List.length_map, hk', ite_true]
  refine ⟨?_, hp⟩
  show (2 ^ 20 : Nat) ≤ 2 ^ 63 % 2 ^ 64
  decide

/-- `sat_regsOf`, its precondition first, which `ppc_frame_sat` checks first. -/
theorem sat_regsOfP (ints : List Nat) {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hp : Curry.apply (sig.words abi.ptrBits) pre (regArgs sig (satRegsOf sig ints)) (fun _ => 0))
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hs : stack ≤ 2 ^ 20)
    (hc : Sig.check abi sig wa (2 ^ 20) (satRegsOf sig ints) = true) :
    ∃ s, (sig.contract abi pre post wa stack leak).pre s :=
  sat_regsOf ints hk hs hc hp

/-! ### With tables of constants -/

/-- The address of table `i` in `tablesMem`. -/
def tableAt (i : Nat) : Addr := BitVec.ofNat 64 (2 ^ 50 + 2 ^ 30 * i)

/-- A memory that holds the tables `cs`, from number `i`, each at its
`tableAt`, and zeros elsewhere. -/
def tablesMem : Nat → List (String × List (BitVec 64)) → Mem
  | _, [] => fun _ => 0
  | i, c :: cs => fun a => if (a - tableAt i).toNat < 8 * c.2.length then constMem (tableAt i) c.2 a
    else tablesMem (i + 1) cs a

/-- The addresses `tablesMem` has the tables at. -/
def tablesSym : Nat → List (String × List (BitVec 64)) → String → BitVec 64
  | _, [] => fun _ => 0
  | i, c :: cs => fun n => if n = c.1 then tableAt i else tablesSym (i + 1) cs n

/-- What `sat_constsOf` needs of the tables, which it evaluates. -/
def tablesOk (cs : List (String × List (BitVec 64))) : Bool :=
  decide (cs.map (·.1)).Nodup && cs.all (fun c => decide (c.2.length < 2 ^ 26)) && decide (cs.length < 2 ^ 10)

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

theorem tableAt_toNat {i : Nat} (h : i < 2 ^ 10) : (tableAt i).toNat = 2 ^ 50 + 2 ^ 30 * i := by
  rw [tableAt, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [h])

/-- A table's address: one of those from `i` on. -/
theorem tablesSym_eq : ∀ (i : Nat) (cs : List (String × List (BitVec 64))) (c), c ∈ cs →
    ∃ j, i ≤ j ∧ j < i + cs.length ∧ tablesSym i cs c.1 = tableAt j
  | i, d :: cs, c, hc => by
    by_cases h : c.1 = d.1
    · exact ⟨i, Nat.le_refl _, by simp, by simp [tablesSym, h]⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd rfl h
      · obtain ⟨j, h₁, h₂, h₃⟩ := tablesSym_eq (i + 1) cs c hc
        exact ⟨j, by omega_using [h₁], by rw [List.length_cons]; omega_using [h₂], by simp only [tablesSym, h, ite_false, h₃]⟩

theorem tablesMem_held : ∀ (i : Nat) (cs : List (String × List (BitVec 64))), i + cs.length < 2 ^ 10 →
    (∀ c ∈ cs, c.2.length < 2 ^ 26) → (cs.map (·.1)).Nodup →
    Abi.constsHeld (tablesMem i cs) (tablesSym i cs) cs
  | i, [], _, _, _ => fun _ h => by cases h
  | i, d :: cs, hi, hl, hn => by
    rw [List.length_cons] at hi
    have hd := hl d (List.mem_cons_self ..)
    have hai := tableAt_toNat (i := i) (by omega_using [hi])
    rw [List.map_cons, List.nodup_cons] at hn
    intro c hc k hk
    rcases List.mem_cons.mp hc with rfl | hc'
    · rw [show tablesSym i (c :: cs) c.1 = tableAt i by simp [tablesSym]]
      rw [← constMem_held (tableAt i) c.2 (by omega_using [hd]) k hk]
      refine congrArg (BitVec.setWidth 64) (Mem.read_congr fun j hj => ?_)
      simp only [tablesMem]
      refine ite_eq_left ?_
      bv_omega
    · have hne : c.1 ≠ d.1 := fun h => hn.1 (h ▸ List.mem_map_of_mem hc')
      have hs : tablesSym i (d :: cs) c.1 = tablesSym (i + 1) cs c.1 := by simp only [tablesSym, hne, ite_false]
      rw [hs, ← tablesMem_held (i + 1) cs (by omega_using [hi]) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hn.2 c hc' k hk]
      obtain ⟨j, h₁, h₂, h₃⟩ := tablesSym_eq (i + 1) cs c hc'
      have haj := tableAt_toNat (i := j) (by omega_using [h₂, hi])
      have hc₂ := hl c (List.mem_cons_of_mem _ hc')
      refine congrArg (BitVec.setWidth 64) (Mem.read_congr fun x hx => ?_)
      simp only [tablesMem]
      refine ite_eq_right ?_
      rw [h₃]
      have hge : 2 ^ 30 * (i + 1) ≤ 2 ^ 30 * j := Nat.mul_le_mul_left _ h₁
      generalize 2 ^ 30 * j = J at haj hge
      rw [Nat.mul_add] at hge
      generalize 2 ^ 30 * i = I at hai hge
      bv_omega

/-- `satRegsOf` with a memory that holds the tables `cs`, which it may not
read. -/
def satTablesOf (sig : Sig) (ints : List Nat) (cs : List (String × List (BitVec 64))) : State :=
  { satRegsOf sig ints with syms := tablesSym 0 cs, mem := tablesMem 0 cs }

/-- `sat_regsOf` of a contract with tables of constants. -/
theorem sat_constsOf (ints : List Nat) {sig : Sig} {c₀ : String × List (BitVec 64)}
    {cs : List (String × List (BitVec 64))} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hs : stack ≤ 2 ^ 20)
    (hc : Sig.check abi sig wa (2 ^ 20) (satTablesOf sig ints (c₀ :: cs)) = true)
    (hb : (satRegsOf sig ints).wr.all (fun r => decide (r.base.toNat + r.len ≤ 2 ^ 50)) = true)
    (ht : tablesOk (c₀ :: cs) = true)
    (hp : Curry.apply (sig.words abi.ptrBits) pre (regArgs sig (satRegsOf sig ints)) (tablesMem 0 (c₀ :: cs))) :
    ∃ s, (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak).pre s := by
  refine (FrameAbi.abi.withConsts (c₀ :: cs)).stackMono hk hs ?_
  have hk' : (sig.words 64).length ≤ argRegs.length := hk
  have hbase : (sig.contract abi pre post wa (2 ^ 20) leak).pre (satTablesOf sig ints (c₀ :: cs)) := by
    refine Sig.contract_pre_of_check hc ?_
    simp only [Sig.wfPre, VG.PPC64LE.abi, List.length_map, hk', ite_true]
    refine ⟨?_, hp⟩
    show (2 ^ 20 : Nat) ≤ 2 ^ 63 % 2 ^ 64
    decide
  simp only [tablesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht hb
  obtain ⟨⟨hn, hlen⟩, hcs⟩ := ht
  have hrL : (Abi.constRegions (tablesSym 0 (c₀ :: cs)) (c₀ :: cs)).length = (c₀ :: cs).length := by simp [Abi.constRegions]
  refine ⟨(satTablesOf sig ints (c₀ :: cs)).withRegions
    ((satRegsOf sig ints).rd ++ Abi.constRegions (tablesSym 0 (c₀ :: cs)) (c₀ :: cs)) (satRegsOf sig ints).wr,
    pre_consts.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have e : stripConsts (c₀ :: cs) ((satTablesOf sig ints (c₀ :: cs)).withRegions
        ((satRegsOf sig ints).rd ++ Abi.constRegions (tablesSym 0 (c₀ :: cs)) (c₀ :: cs)) (satRegsOf sig ints).wr) =
        satTablesOf sig ints (c₀ :: cs) := by
      simp only [stripConsts, State.withRegions, List.length_append, hrL, Nat.add_sub_cancel, List.take_left']
      rfl
    rw [e]; exact hbase
  · simp only [State.withRegions, List.length_append, hrL, Nat.add_sub_cancel, List.drop_left']
    rfl
  · exact tablesMem_held 0 _ (by omega_using [hcs]) hlen hn
  · intro t ht
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp ht
    obtain ⟨j, -, h₂, h₃⟩ := tablesSym_eq 0 _ c hc'
    have ha := tableAt_toNat (i := j) (by omega_using [h₂, hcs])
    have hl := hlen c hc'
    have hj : j < 2 ^ 10 := by omega_using [h₂, hcs]
    change (tablesSym 0 (c₀ :: cs) c.1).toNat + _ ≤ _ ∧ _
    simp only [satTablesOf, State.withRegions, h₃]
    refine ⟨by show _ ≤ 2 ^ 64; omega_using [ha, hl, hj], fun r hr x hx hx' => ?_, fun r hr x hx hx' => ?_⟩
    · have := hb r hr
      simp only [Region.Contains] at hx hx'
      bv_omega
    · have : r ∈ stackBelow (BitVec.ofNat 64 (2 ^ 63)) (2 ^ 20) ++
          [⟨BitVec.ofNat 64 (2 ^ 63) + 16, 8⟩] := hr
      rw [show stackBelow (BitVec.ofNat 64 (2 ^ 63)) (2 ^ 20) =
          [⟨BitVec.ofNat 64 (2 ^ 63) - BitVec.ofNat 64 (2 ^ 20), 2 ^ 20⟩] from rfl] at this
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl
      · simp only [Region.Contains] at hx hx'
        bv_omega
      · simp only [Region.Contains] at hx hx'
        bv_omega
  · intro t ht
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp ht
    obtain ⟨j, -, h₂, h₃⟩ := tablesSym_eq 0 _ c hc'
    change (tablesSym 0 (c₀ :: cs) c.1).toNat % 64 = 0
    rw [h₃, tableAt_toNat (by omega_using [h₂, hcs])]
    omega_using []

/-- `sat_constsOf`, its precondition first, which `ppc_frame_sat` checks first. -/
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

end VG.PPC64LE.Scrub
