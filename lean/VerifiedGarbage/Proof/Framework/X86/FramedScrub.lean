module

public import VerifiedGarbage.Impl.Frame.X86
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.TableRegion
public import VerifiedGarbage.Proof.Framework.X86.FramedArgs
public import VerifiedGarbage.Proof.Framework.X86.SatOf
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Proof.Framework.X86.ScrubSel
public meta import VerifiedGarbage.Proof.Framework.Registration
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Exported functions with their cleanup, in a frame that holds their frame record (x86, 32-bit)

`framedOf` (`framedWipedOf` where the contract lets the code write its arguments)
takes a function's theorem (`verifiedScrubbedAll` and its like) to one of the function
in a frame with a frame record and copies of its arguments
(`Impl.Frame.X86.framed`, `framedWiped`): from the contract's locality (`LocalContract`, by the algorithm's
`Local` lemma or `x86_entry_local`) and a state that meets the contract with the
larger stack (`x86_frame_sat`).
-/

/-- Unfolds the contract `k` of a goal `∃ s, k.pre s` until it is an application of
`Sig.contract`, so that a lemma about it applies by first-order unification. -/
syntax (name := x86SatUnfold) "x86_sat_unfold" : tactic

/-- Proves `∃ s, k.pre s` for a contract with no table of functions, by `sat_args` or
`sat_consts`: `x86_frame_sat [0, 0, 0, 16]` with the integer arguments of `satVals`,
by their places among the argument words, zeros after the last given. Without them,
it tries those that preconditions fix (none; or one of them a key length, a number of
rounds or a count). After them come, each optional, `tables` and a proof of `tablesOk`
of the contract's tables, which otherwise the kernel evaluates, counting their words
(seconds for a large table: `tablesOk_one`), and `using` and the proof of the
precondition. -/
syntax (name := x86FrameSat) "x86_frame_sat" ("[" num,* "]")? (&"tables" term:max)? ("using" term)? : tactic

/-- `entry_local` of a contract under `abi`, whose lengths are 32-bit words of the
argument values: it leaves the bounds of indices in the buffers, which `omega` proves. -/
macro "x86_entry_local" "[" ds:ident,* "]" : tactic =>
  `(tactic| entry_local [$ds,*] <;> (simp only [BitVec.toNat_setWidth] at *; omega))

/-- Proves `Scrub.FrameAbi A sig j fs`. -/
syntax "x86_frame_abi" : tactic
macro_rules
  | `(tactic| x86_frame_abi) => `(tactic| first
      | exact $(Lean.mkIdent `VG.X86.Scrub.FrameAbi.plain) _
      | exact $(Lean.mkIdent `VG.X86.Scrub.FrameAbi.consts) _ _
      | exact $(Lean.mkIdent `VG.X86.Scrub.FrameAbi.tables) ($(Lean.mkIdent `VG.X86.Scrub.FrameAbi.plain) _) _ (by decide)
      | exact $(Lean.mkIdent `VG.X86.Scrub.FrameAbi.tables) ($(Lean.mkIdent `VG.X86.Scrub.FrameAbi.consts) _ _) _ (by decide)
      | exact $(Lean.mkIdent `VG.X86.Scrub.FrameAbi.fns') ($(Lean.mkIdent `VG.X86.Scrub.FrameAbi.plain) _) _ _)

/-- Proves `Scrub.Frameable c fs W` of code with its cleanup, from the code's own by
`lit_decide` and `sp_safe`: import its `Lit` modules. -/
syntax "x86_frameable" : tactic
macro_rules
  | `(tactic| x86_frameable) => `(tactic| (
      try dsimp only
      first
        | refine $(Lean.mkIdent `VG.X86.Scrub.Frameable.scrubAll) (c := _) ?_ _
        | refine $(Lean.mkIdent `VG.X86.Scrub.Frameable.scrubSel) (c := _) ?_ (by decide) _ _
        | refine $(Lean.mkIdent `VG.X86.Scrub.Frameable.scrub) (c := _) ?_ _
        | skip
      exact $(Lean.mkIdent `VG.X86.Scrub.Frameable.of_side) (by lit_decide) (by sp_safe)))

/-- What `x86_frame_sat` tries on the precondition of `satOf`'s state. -/
syntax "x86_sat_pre_tac" : tactic
macro_rules
  | `(tactic| x86_sat_pre_tac) => `(tactic| first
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

namespace VG.X86.FramedTactics

open Lean Meta Elab Tactic

elab_rules : tactic
  | `(tactic| x86_sat_unfold) => do
    let g ← getMainGoal
    let ty ← instantiateMVars (← g.getType)
    let some k := (ty.find? fun e => e.isAppOfArity ``Contract.pre 2).map (·.appArg!)
      | throwError "x86_sat_unfold: the goal is not `∃ s, k.pre s`: {ty}"
    let k' ← VG.RegistrationTactics.toSigContract k.headBeta
    setGoals [← g.replaceTargetDefEq (ty.replace fun e => if e == k then some k' else none)]

/-- The candidates for `satVals`' integers: none, or one of them set. -/
def satCands : List (List Nat) :=
  [] :: (List.range 8).flatMap fun p =>
    [16, 10, 18, 12, 1, 32, 14, 24, 64].map fun v => List.replicate p 0 ++ [v]

elab_rules : tactic
  | `(tactic| x86_frame_sat $[[$ns,*]]? $[tables $ht]? $[using $hp]?) => do
    evalTactic (← `(tactic| x86_sat_unfold))
    let hp ← match hp with
      | some hp => `(tactic| exact $hp)
      | none => `(tactic| x86_sat_pre_tac)
    let ht ← match ht with
      | some ht => `(tactic| exact $ht)
      | none => `(tactic| decide +kernel)
    let run (ints : Term) : TacticM Unit := do
      evalTactic (← `(tactic| first
        | exact $(mkIdent `VG.X86.sat_args) $ints (by decide) (by $hp:tactic) (by decide +kernel)
        | exact $(mkIdent `VG.X86.sat_consts) $ints (by decide) (by $hp:tactic) (by decide +kernel)
            (by decide +kernel) (by $ht:tactic)))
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
    throwError "x86_frame_sat: no candidate satisfies the precondition {errs}"

end VG.X86.FramedTactics

end

@[expose] public section

namespace VG.X86.Scrub

open VG.Impl.Scrub.X86 VG.Impl.Frame.X86

/-! ## The cleanups in a frame -/

/-- What `framedOf` needs of code `c`, whose contract has `W` bytes of stack and lets
it call the functions `fs` by their addresses: it writes `esp` only in its frames and
calls, uses at most `W` bytes below it, and calls indirectly only `fs`. -/
structure Frameable (c : Prog isa) (fs : List String) (W : Nat) : Prop where
  sp : c.all (fun i => !isa.writesSp i) = true
  depth : stackUse c ≤ W
  calls : ∀ n ∈ inames c, n ∈ fs

/-- `Frameable` but for `esp`, which the kernel evaluates. -/
noncomputable def frameSide (c : Prog isa) (fs : List String) (W : Nat) : Bool :=
  Nat.ble (stackK c) W && CodeWalk.sideAll (fun _ => true) fs c

theorem Frameable.of_side {c : Prog isa} {fs : List String} {W : Nat} (h : frameSide c fs W = true)
    (hsp : c.all (fun i => !isa.writesSp i) = true) : Frameable c fs W := by
  simp only [frameSide, Bool.and_eq_true, Nat.ble_eq, stackK_eq, CodeWalk.sideAll_iff] at h
  exact ⟨hsp, h.1, by rw [← inames_walk]; exact h.2.2⟩

/-- `Frameable` of a registration's code, by what its cleanup needs. -/
theorem Frameable.of_scrub {c : Prog isa} {ts : List (String × List FnTable)} {W : Nat} (h : scrubFSide c ts W = true)
    (hsp : c.all (fun i => !isa.writesSp i) = true) : Frameable c (tableFns ts) W :=
  ⟨hsp, (of_scrubFSide h).1, fun n hn => by simpa using List.all_eq_true.mp (of_scrubFSide h).2.1 n hn⟩

theorem calls_seq {a b : Prog isa} {fs : List String} (h : ∀ n ∈ inames a, n ∈ fs)
    (hb : inames b = []) : ∀ n ∈ inames (.seq a b), n ∈ fs := by
  rw [inames, hb, List.append_nil]; exact h

theorem zeroFrameP_plain (b : Nat) : stackUse (zeroFrameP b) = 0 ∧ inames (zeroFrameP b) = [] := by
  unfold zeroFrameP; split <;> exact ⟨rfl, rfl⟩

theorem wipe_plain : ∀ cs : List Nat, stackUse (wipe cs) = cs.sum ∧ inames (wipe cs) = []
  | [] => ⟨rfl, rfl⟩
  | b :: bs => by
    obtain ⟨h1, h2⟩ := wipe_plain bs
    obtain ⟨z1, z2⟩ := zeroFrameP_plain b
    refine ⟨?_, by rw [wipe, inames, inames, z2, h2, List.append_nil]⟩
    rw [wipe, stackUse, stackUse, h1, z1, frameBytes, List.sum_cons]
    omega_using []

theorem chunksAux_sum : ∀ f n, (chunksAux f n).sum ≤ n
  | 0, _ => Nat.zero_le _
  | _ + 1, 0 => Nat.le_refl _
  | f + 1, n + 1 => by
    rw [chunksAux]
    split
    · rw [List.sum_singleton]
    · next h =>
      have := chunksAux_sum f (n + 1 - 4080)
      rw [List.sum_cons]
      omega_using [this, h]

theorem Frameable.scrubAll {c : Prog isa} {fs : List String} {W : Nat} (h : Frameable c fs W) (rb : Nat) :
    Frameable (scrubAll rb W c) fs W := by
  obtain ⟨w1, w2⟩ := wipe_plain (chunks W)
  have hs := chunksAux_sum (W / 4080 + 1) W
  refine ⟨scrubAll_spSafe h.sp, ?_, calls_seq h.calls (by show ([] ++ inames (wipe (chunks W))) ++ [] = []; rw [w2]; rfl)⟩
  show max (stackUse c) (max (max 0 (stackUse (wipe (chunks W)))) 0) ≤ W
  rw [w1, chunks]
  have := h.depth
  omega_using [this, hs]

theorem Frameable.scrub {c : Prog isa} {fs : List String} {W : Nat} (h : Frameable c fs W) (rb : Nat) :
    Frameable (scrub rb c) fs W :=
  ⟨scrub_spSafe h.sp, by rw [Impl.Scrub.X86.scrub, stackUse, stackUse, Nat.max_zero]; exact h.depth, calls_seq h.calls rfl⟩

theorem Frameable.scrubSel {c : Prog isa} {fs : List String} {W n : Nat} (h : Frameable c fs W)
    (hn : n ≤ W) (rb : Nat) (ws : List Nat) : Frameable (scrubSel rb n ws c) fs W := by
  have hw : stackUse (wipeSel n ws) ≤ n ∧ inames (wipeSel n ws) = [] := by
    cases ws with
    | nil => exact ⟨Nat.zero_le _, rfl⟩
    | cons k ws => exact ⟨by rw [wipeSel, stackUse, stackUse, Nat.zero_add]; exact Nat.le_refl _, rfl⟩
  refine ⟨scrubSel_spSafe h.sp, ?_, calls_seq h.calls (by rw [inames, hw.2]; rfl)⟩
  rw [Impl.Scrub.X86.scrubSel, stackUse, stackUse, stackUse]
  have := h.depth; have := hw.1
  omega_using [h.depth, hw.1, hn]

/-! ## The calling conventions -/

/-- What `framedOf` needs of a calling convention: that of moving the arguments, and that two
runs which agree on what is public find the functions `fs` at the same addresses. -/
structure FrameAbi (A : Abi isa) (sig : Sig) (j : Nat) (fs : List String) : Prop where
  move : MoveAbi A sig j
  fns : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ fs, isa.fnAddr s₁ n = isa.fnAddr s₂ n

theorem FrameAbi.plain (sig : Sig) : FrameAbi abi sig 0 [] := ⟨.plain sig, fun _ _ _ _ h => nomatch h⟩

theorem FrameAbi.consts (sig : Sig) (cs : List (String × List (BitVec 64))) :
    FrameAbi (abi.withConsts cs) sig cs.length [] := ⟨.consts sig cs, fun _ _ _ _ h => nomatch h⟩

theorem FrameAbi.tables {A : Abi isa} {sig : Sig} {j : Nat} {fs : List String} (h : FrameAbi A sig j fs)
    (ts : List (String × List FnTable)) (ht : tablesFit sig.params ts = true) :
    FrameAbi (A.withTables sig ts) sig j (tableFns ts) :=
  ⟨h.move.tables ts ht, fun _ _ hp n hn => tables_pub_fnAddr hp n hn⟩

theorem FrameAbi.fns' {A : Abi isa} {sig : Sig} {j : Nat} {fs : List String} (h : FrameAbi A sig j fs) (f : String)
    (gs : List String) : FrameAbi (A.withFns (f :: gs)) sig j (f :: gs) :=
  ⟨h.move.fns _, fun _ _ hp n hn => hp.2 n hn⟩

/-! ## The theorem a registration binds -/

/-- A contract that a state satisfies tells whether it lets the code write its arguments, if there are any. -/
theorem wa_unique {A : Abi isa} {sig : Sig} {j : Nat} (h : MoveAbi A sig j) (h0 : slots sig ≠ 0)
    {pre pre' : Curry (sig.words A.ptrBits) (Mem → Prop)} {post post' : sig.Post A.ptrBits} {wa wa' : Bool} {n n' : Nat}
    {leak leak' : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    (e : sig.contract A pre post wa n leak = sig.contract A pre' post' wa' n' leak')
    (hsat : ∃ s, (sig.contract A pre post wa n leak).pre s) : wa = wa' := by
  obtain ⟨s, hs⟩ := hsat
  have hs' := hs
  rw [e] at hs'
  have h₁ := (h.pre_iff.mp hs).2.2.1
  have h₂ := (h.pre_iff.mp hs').2.2.1
  rw [h₁] at h₂
  have h₂ := congrArg List.length h₂
  have hb : ∀ b, allRegionsL sig b s = bufRegions sig s ++ [(⟨argAddr s 0, 4 * slots sig⟩, b)] := fun b => by
    simp only [allRegionsL, h0, ite_false]
  simp only [hb, List.filter_append, List.map_append, List.length_append] at h₂
  cases wa <;> cases wa' <;> simp at h₂ ⊢

section
variable {A : Abi isa} {sig : Sig} {j m : Nat} {fs : List String} {K : Nat → Contract isa} {W N rb : Nat} {c : Prog isa}

theorem framedThenOf {wa : Bool} (hl : LocalContract A sig K) (hsat : ∃ s, (K N).pre s)
    (h : VerifiedScrubbed target c (K W) rb) (hA : FrameAbi A sig j fs) (hc : Frameable c fs W)
    (hK : ∃ pre post leak, K W = sig.contract A pre post wa W leak)
    (hm : m = slots sig) (hN : N = W + argDrop m) (h0 : m ≠ 0) (hM : argFrame m ≤ frameMax) (hp : argsPublic sig = true) :
    VerifiedScrubbed target (framedThen m (afterOf wa m) c) (K N) rb := by
  subst hm hN
  obtain ⟨pre, post, wa', leak, hk, hloc⟩ := hl
  obtain ⟨pre', post', leak', e⟩ := hK
  rw [hk] at h e
  obtain rfl := wa_unique hA.move h0 e h.verified.2.2
  rw [hk] at hsat ⊢
  exact h.framedX86 hA.move hloc (noSp_of_all hc.sp) hc.depth hM (fun s₁ s₂ hp n hn => hA.fns s₁ s₂ hp n (hc.calls n hn))
    hp hsat

/-- Code `c` that meets the contract `K W` without secret residue, in a frame with a frame record and
copies of its `m` argument slots: it meets `K N`, whose stack has `argDrop m` bytes more. The contract does not let
the code write its arguments. -/
theorem framedOf (hl : LocalContract A sig K) (hsat : ∃ s, (K N).pre s) (h : VerifiedScrubbed target c (K W) rb)
    (hA : FrameAbi A sig j fs := by x86_frame_abi) (hc : Frameable c fs W := by x86_frameable)
    (hK : ∃ pre post leak, K W = sig.contract A pre post false W leak := by exact ⟨_, _, _, rfl⟩)
    (hm : m = slots sig := by decide) (hN : N = W + argDrop m := by decide) (h0 : m ≠ 0 := by decide)
    (hM : argFrame m ≤ frameMax := by decide) (hp : argsPublic sig = true := by decide) :
    VerifiedScrubbed target (framed m c) (K N) rb :=
  framedThenOf hl hsat h hA hc hK hm hN h0 hM hp

/-- `framedOf` where the contract lets the code write its arguments: the copies are overwritten on return. -/
theorem framedWipedOf (hl : LocalContract A sig K) (hsat : ∃ s, (K N).pre s) (h : VerifiedScrubbed target c (K W) rb)
    (hA : FrameAbi A sig j fs := by x86_frame_abi) (hc : Frameable c fs W := by x86_frameable)
    (hK : ∃ pre post leak, K W = sig.contract A pre post true W leak := by exact ⟨_, _, _, rfl⟩)
    (hm : m = slots sig := by decide) (hN : N = W + argDrop m := by decide) (h0 : m ≠ 0 := by decide)
    (hM : argFrame m ≤ frameMax := by decide) (hp : argsPublic sig = true := by decide) :
    VerifiedScrubbed target (framedWiped m c) (K N) rb :=
  framedThenOf hl hsat h hA hc hK hm hN h0 hM hp

/-- `framedWipedOf` for a function that other verified code calls: that it meets its contract. -/
theorem verified_framedWiped (hl : LocalContract A sig K) (hsat : ∃ s, (K N).pre s) (h : Verified target c (K W))
    (hA : FrameAbi A sig j fs := by x86_frame_abi) (hc : Frameable c fs W := by x86_frameable)
    (hK : ∃ pre post leak, K W = sig.contract A pre post true W leak := by exact ⟨_, _, _, rfl⟩)
    (hm : m = slots sig := by decide) (hN : N = W + argDrop m := by decide) (h0 : m ≠ 0 := by decide)
    (hM : argFrame m ≤ frameMax := by decide) :
    Verified target (framedWiped m c) (K N) := by
  subst hm hN
  obtain ⟨pre, post, wa', leak, hk, hloc⟩ := hl
  obtain ⟨pre', post', leak', e⟩ := hK
  rw [hk] at h e
  obtain rfl := wa_unique hA.move h0 e h.2.2
  rw [hk] at hsat ⊢
  exact h.framedX86 hA.move hloc (noSp_of_all hc.sp) hc.depth hM hsat

theorem copyArgs_all (m : Nat) : (copyArgs m).all (fun i => !isa.writesSp i) = true := by
  simp only [copyArgs, Impl.StackScratch.X86.copyArg, List.all_flatMap]
  exact List.all_eq_true.mpr fun _ _ => rfl

theorem framed_spSafe {m : Nat} (h : c.all (fun i => !isa.writesSp i) = true) :
    (framed m c).all (fun i => !isa.writesSp i) = true := by
  simp only [framed, framedThen, Code.all, copyArgs_all, h]; rfl

theorem framedWiped_spSafe {m : Nat} (h : c.all (fun i => !isa.writesSp i) = true) :
    (framedWiped m c).all (fun i => !isa.writesSp i) = true := by
  have hw : (overwriteArgs m).all (fun i => !isa.writesSp i) = true := by
    simp only [overwriteArgs, List.all_map]; exact List.all_eq_true.mpr fun _ _ => rfl
  simp only [framedWiped, framedThen, Code.all, copyArgs_all, hw, h]; rfl

/-- `framedWiped_spSafe`, for `sp_safe`. -/
theorem spSafe_framedWiped {m : Nat} {c : Prog isa} (h : SpSafeCode c) : SpSafeCode (framedWiped m c) :=
  ⟨framedWiped_spSafe h.all⟩

end

end VG.X86.Scrub
