module

public import VerifiedGarbage.Impl.Frame.Arm
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.TableRegion
public import VerifiedGarbage.Proof.Framework.Arm.FramedArgs
public import VerifiedGarbage.Proof.Framework.Arm.SatOf
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.ScrubSel
public meta import VerifiedGarbage.Proof.Framework.Registration
public meta import VerifiedGarbage.Proof.Framework.SatCands
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Exported functions with their cleanup, in a frame that holds their frame record (32-bit ARM)

`framedOf` takes a function's theorem (`verifiedScrubbedAll` and its like) to one of the function
in a frame with a frame record and copies of its stack arguments (`Impl.Frame.Arm.framed`): from the contract's locality (`LocalContract`, by the algorithm's
`Local` lemma or `arm_entry_local`) and a state that meets the contract with the
larger stack (`arm_frame_sat`).
-/

/-- Unfolds the contract `k` of a goal `∃ s, k.pre s` until it is an application of
`Sig.contract`, so that a lemma about it applies by first-order unification. -/
syntax (name := armSatUnfold) "arm_sat_unfold" : tactic

/-- Proves `∃ s, k.pre s` for a contract with no table of functions, by `sat_args` or
`sat_consts`: `arm_frame_sat [0, 0, 0, 16]` with the integer arguments of `satVals`,
by their places among the argument words, zeros after the last given. Without them,
it tries those that preconditions fix (none; or one of them a key length, a number of
rounds or a count). After them come, each optional, `tables` and a proof of `tablesOk`
of the contract's tables, which otherwise the kernel evaluates, counting their words
(seconds for a large table: `tablesOk_one`), and `using` and the proof of the
precondition. -/
syntax (name := armFrameSat) "arm_frame_sat" ("[" num,* "]")? (&"tables" term:max)? ("using" term)? : tactic

/-- `entry_local` of a contract under `abi`, whose lengths are 32-bit words of the
argument values: it leaves the bounds of indices in the buffers, which `omega` proves. -/
macro "arm_entry_local" "[" ds:ident,* "]" : tactic =>
  `(tactic| entry_local [$ds,*] <;> (simp only [BitVec.toNat_setWidth] at *; omega))

/-- Proves `FrameAbi A sig j m fs`. -/
syntax "arm_frame_abi" : tactic
macro_rules
  | `(tactic| arm_frame_abi) => `(tactic| first
      | exact $(Lean.mkIdent `VG.Arm.Rec.FrameAbi.plain) _ (by decide)
      | exact $(Lean.mkIdent `VG.Arm.Rec.FrameAbi.consts) _ _ (by decide)
      | exact $(Lean.mkIdent `VG.Arm.Rec.FrameAbi.tables) ($(Lean.mkIdent `VG.Arm.Rec.FrameAbi.plain) _ (by decide)) _ (by decide)
      | exact $(Lean.mkIdent `VG.Arm.Rec.FrameAbi.tables) ($(Lean.mkIdent `VG.Arm.Rec.FrameAbi.consts) _ _ (by decide)) _ (by decide)
      | exact $(Lean.mkIdent `VG.Arm.Rec.FrameAbi.fns') ($(Lean.mkIdent `VG.Arm.Rec.FrameAbi.plain) _ (by decide)) _ _)

/-- Proves `Frameable c fs W` of code with its cleanup, from the code's own by
`lit_decide`: import its `Lit` modules. -/
syntax "arm_frameable" : tactic
macro_rules
  | `(tactic| arm_frameable) => `(tactic| (
      try dsimp only
      first
        | refine $(Lean.mkIdent `VG.Arm.Rec.Frameable.scrubAll) (c := _) ?_ _
        | refine $(Lean.mkIdent `VG.Arm.Rec.Frameable.scrubSel) (c := _) ?_ (by decide) _ _
        | refine $(Lean.mkIdent `VG.Arm.Rec.Frameable.scrub) (c := _) ?_ _
        | skip
      exact $(Lean.mkIdent `VG.Arm.Rec.Frameable.of_side) (by lit_decide)))

/-- What `arm_frame_sat` tries on the precondition of `satOf`'s state. -/
syntax "arm_sat_pre_tac" : tactic
macro_rules
  | `(tactic| arm_sat_pre_tac) => `(tactic| first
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

namespace VG.Arm.FramedTactics

open Lean Meta Elab Tactic

elab_rules : tactic
  | `(tactic| arm_sat_unfold) => do
    let g ← getMainGoal
    let ty ← instantiateMVars (← g.getType)
    let some k := (ty.find? fun e => e.isAppOfArity ``Contract.pre 2).map (·.appArg!)
      | throwError "arm_sat_unfold: the goal is not `∃ s, k.pre s`: {ty}"
    let k' ← VG.RegistrationTactics.toSigContract k.headBeta
    setGoals [← g.replaceTargetDefEq (ty.replace fun e => if e == k then some k' else none)]

elab_rules : tactic
  | `(tactic| arm_frame_sat $[[$ns,*]]? $[tables $ht]? $[using $hp]?) => do
    evalTactic (← `(tactic| arm_sat_unfold))
    let hp ← match hp with
      | some hp => `(tactic| exact $hp)
      | none => `(tactic| arm_sat_pre_tac)
    let ht ← match ht with
      | some ht => `(tactic| exact $ht)
      | none => `(tactic| decide +kernel)
    let run (ints : Term) : TacticM Unit := do
      evalTactic (← `(tactic| first
        | exact $(mkIdent `VG.Arm.Rec.sat_args) $ints (by decide) (by $hp:tactic) (by decide +kernel)
        | exact $(mkIdent `VG.Arm.Rec.sat_consts) $ints (by decide) (by $hp:tactic) (by decide +kernel)
            (by decide +kernel) (by $ht:tactic)))
    if let some ns := ns then return ← run (← `(term| [$ns,*]))
    let mut errs : Array MessageData := #[]
    for c in ← VG.SatCands.candidates (← instantiateMVars (← getMainTarget)) do
      let st ← saveState
      try
        Term.withoutErrToSorry
          (run (← `(term| [$((c.map fun n => Syntax.mkNumLit (toString n)).toArray),*])))
        if (← getUnsolvedGoals).isEmpty then return
        st.restore
      catch e =>
        if errs.isEmpty then errs := errs.push m!"{c}: {e.toMessageData}"
        st.restore
    throwError "arm_frame_sat: no candidate satisfies the precondition {errs}"

end VG.Arm.FramedTactics

end

@[expose] public section

namespace VG.Arm.Rec

open VG.Impl.Scrub.Arm VG.Impl.Frame.Arm
open VG.Arm.FrameStack (armStack)
open Scrub (tableFns tables_pub_syms scrubSideF of_scrubSideF)

/-! ## The cleanups in a frame -/

/-- What `framedOf` needs of code `c`, whose contract has `W` bytes of stack and lets
it call the functions `fs` by their addresses: it uses at most `W` bytes below the stack pointer, and
calls indirectly only `fs`. -/
structure Frameable (c : Prog isa) (fs : List String) (W : Nat) : Prop where
  depth : armStack c ≤ W
  calls : ∀ n ∈ inames c, n ∈ fs

/-- `Frameable`, which the kernel evaluates. -/
def frameSide (c : Prog isa) (fs : List String) (W : Nat) : Bool :=
  decide (armStack c ≤ W) && (inames c).all fun f => decide (f ∈ fs)

theorem Frameable.of_side {c : Prog isa} {fs : List String} {W : Nat} (h : frameSide c fs W = true) : Frameable c fs W := by
  simp only [frameSide, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, h.2⟩

/-- `Frameable` of a registration's code, by what its cleanup needs. -/
theorem Frameable.of_scrub {c : Prog isa} {ts : List (String × List FnTable)} {W : Nat} (h : scrubSideF c W ts = true) :
    Frameable c (tableFns ts) W :=
  ⟨(of_scrubSideF h).1, fun n hn => of_decide_eq_true (List.all_eq_true.mp (of_scrubSideF h).2.2.1 n hn)⟩

theorem calls_seq {a b : Prog isa} {fs : List String} (h : ∀ n ∈ inames a, n ∈ fs)
    (hb : inames b = []) : ∀ n ∈ inames (.seq a b), n ∈ fs := by
  rw [inames, hb, List.append_nil]; exact h

theorem wipeBelow_plain (n : Nat) : armStack (wipeBelow n) = n ∧ inames (wipeBelow n) = [] := by
  simp only [wipeBelow, wipeBody]
  split <;> exact ⟨Nat.zero_add n, rfl⟩

theorem Frameable.scrubAll {c : Prog isa} {fs : List String} {W : Nat} (h : Frameable c fs W) (rb : Nat) :
    Frameable (scrubAll rb W c) fs W := by
  obtain ⟨w1, w2⟩ := wipeBelow_plain W
  refine ⟨?_, calls_seq h.calls (by rw [inames, w2]; rfl)⟩
  show max (armStack c) (max (armStack (wipeBelow W)) 0) ≤ W
  rw [w1]
  have := h.depth
  omega_using [this]

theorem Frameable.scrub {c : Prog isa} {fs : List String} {W : Nat} (h : Frameable c fs W) (rb : Nat) :
    Frameable (scrub rb c) fs W :=
  ⟨by rw [Impl.Scrub.Arm.scrub, armStack, armStack, Nat.max_zero]; exact h.depth, calls_seq h.calls rfl⟩

theorem Frameable.scrubSel {c : Prog isa} {fs : List String} {W n : Nat} (h : Frameable c fs W)
    (hn : n ≤ W) (rb : Nat) (ws : List Nat) : Frameable (scrubSel rb n ws c) fs W := by
  have hw : armStack (wipeSel n ws) ≤ n ∧ inames (wipeSel n ws) = [] := by
    cases ws with
    | nil => exact ⟨Nat.zero_le _, rfl⟩
    | cons k ws => exact ⟨by rw [wipeSel, armStack, armStack, Nat.zero_add], rfl⟩
  refine ⟨?_, calls_seq h.calls (by rw [inames, hw.2]; rfl)⟩
  rw [Impl.Scrub.Arm.scrubSel, armStack, armStack, armStack]
  omega_using [h.depth, hw.1, hn]

/-! ## The calling conventions -/

/-- What `framedOf` needs of a calling convention: that of moving the arguments, and that two
runs which agree on what is public find the functions `fs` at the same addresses. -/
structure FrameAbi (A : Abi isa) (sig : Sig) (j m : Nat) (fs : List String) : Prop where
  move : MoveAbi A sig j m
  fns : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ fs, isa.fnAddr s₁ n = isa.fnAddr s₂ n

theorem FrameAbi.plain (sig : Sig) {m : Nat} (hm : slotsOk sig m = true) : FrameAbi abi sig 0 m [] :=
  ⟨.plain sig hm, fun _ _ _ _ h => nomatch h⟩

theorem FrameAbi.consts (sig : Sig) (cs : List (String × List (BitVec 64))) {m : Nat} (hm : slotsOk sig m = true) :
    FrameAbi (abi.withConsts cs) sig cs.length m [] := ⟨.consts sig cs hm, fun _ _ _ _ h => nomatch h⟩

theorem FrameAbi.tables {A : Abi isa} {sig : Sig} {j m : Nat} {fs : List String} (h : FrameAbi A sig j m fs)
    (ts : List (String × List FnTable)) (ht : tablesFit sig.params ts = true) :
    FrameAbi (A.withTables sig ts) sig j m (tableFns ts) :=
  ⟨h.move.tables ts ht, fun _ _ hp n hn => tables_pub_syms hp n hn⟩

theorem FrameAbi.fns' {A : Abi isa} {sig : Sig} {j m : Nat} {fs : List String} (h : FrameAbi A sig j m fs) (f : String)
    (gs : List String) : FrameAbi (A.withFns (f :: gs)) sig j m (f :: gs) :=
  ⟨h.move.fns _, fun _ _ hp n hn => hp.2 n hn⟩

/-! ## The theorem a registration binds -/

section
variable {A : Abi isa} {sig : Sig} {j m : Nat} {fs : List String} {K : Nat → Contract isa} {W N rb : Nat} {c : Prog isa}

/-- Code `c` that meets the contract `K W` without secret residue, in a frame with a frame record and
copies of its `m` stack argument slots: it meets `K N`, whose stack has `argDrop m` bytes more. -/
theorem framedOf (hl : LocalContract A sig K) (hsat : ∃ s, (K N).pre s) (h : VerifiedScrubbed target c (K W) rb)
    (hA : FrameAbi A sig j m fs := by arm_frame_abi) (hc : Frameable c fs W := by arm_frameable)
    (hN : N = W + argDrop m := by decide) (hM : argFrame m < 256 := by decide)
    (hp : slotsPublic sig m = true := by decide) :
    VerifiedScrubbed target (framed m c) (K N) rb := by
  subst hN
  obtain ⟨pre, post, wa, leak, hk, hloc⟩ := hl
  rw [hk] at h hsat ⊢
  exact h.framedArm hA.move hloc hc.depth hM (fun s₁ s₂ hp n hn => hA.fns s₁ s₂ hp n (hc.calls n hn)) hp hsat

/-- `Scrub.verifiedScrubbedAll` in a frame with a frame record: `r`'s code, whose frames use at most the `n` bytes
of stack its contract reserves (`scrubSideF`), with its cleanup (`scrubAll`) meets the contract `K` of `argDrop m`
bytes more. -/
theorem framedAll {api : Api} (r : Unscrubbed api target) {n : Nat} (hpost : Scrub.PostOut r.contract rb)
    (hs : scrubSideF r.code n r.tables = true)
    (hl : LocalContract A api.sig K) (hsat : ∃ s, (K N).pre s := by arm_frame_sat)
    (hA : A = (abi.withConsts r.consts).withTables api.sig r.tables := by rfl) (hK : r.contract = K n := by rfl) (hW : r.stack = n := by rfl)
    (hN : N = n + argDrop m := by decide) (hm : slotsOk api.sig m = true := by decide) (hM : argFrame m < 256 := by decide)
    (hp : slotsPublic api.sig m = true := by decide) (ht : tablesFit api.sig.params r.tables = true := by first | rfl | decide)
    (hb : api.sig.retBits target.abi.ptrBits = rb := by rfl) :
    VerifiedScrubbed target (framed m (scrubAll rb n r.code)) (K N) rb := by
  subst hA
  exact framedOf hl hsat (hK ▸ Scrub.verifiedScrubbedAll r hpost hs hW hb)
    (FrameAbi.tables (FrameAbi.consts _ _ hm) _ ht) (Frameable.scrubAll (Frameable.of_scrub hs) rb) hN hM hp

/-! ### Code that calls functions with frame records of their own -/

/-- `c`'s frames use at most `n` bytes, it makes no indirect call, and it writes `r11` only in the frame records of
functions it calls. `CodeOk`, but for the last. -/
structure RecordOk (c : Prog isa) (n : Nat) : Prop where
  depth : armStack c ≤ n
  direct : inames c = []
  fp : c.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false

theorem RecordOk.of {c : Prog isa} {n : Nat} (h : Scrub.CodeOk c n) : RecordOk c n :=
  ⟨h.1, inames_of_calleeOk h.2, fpSafe_of_fpOk (fpOk_of_calleeOk h.2)⟩

theorem RecordOk.seq {a b : Prog isa} {n : Nat} (ha : RecordOk a n) (hb : RecordOk b n) : RecordOk (.seq a b) n :=
  ⟨Nat.max_le.mpr ⟨ha.depth, hb.depth⟩, by rw [inames, ha.direct, hb.direct]; rfl, ha.fp, hb.fp⟩

theorem RecordOk.call {f : String} {c : Prog isa} {n : Nat} (h : RecordOk c n) : RecordOk (.call f c) n :=
  ⟨h.depth, h.direct, rfl, h.fp⟩

theorem RecordOk.alloc {c : Prog isa} {k n : Nat} {j : Instr} (h : RecordOk c n) (hj : j.leavesFpK = true := by rfl) :
    RecordOk (.frame (.alloc k) c j) (n + k) :=
  ⟨by have := h.depth; simp only [armStack]; omega, h.direct, rfl, (Instr.leavesFpK_saves hj).symm,
    fun _ => ⟨keepsFp_of rfl, keepsFp_of hj⟩, h.fp⟩

/-- A function in its own frame record. -/
theorem RecordOk.framed {c : Prog isa} {n m N : Nat} (h : RecordOk c n) (hd : armStack (framed m c) ≤ N)
    (hi : inames (framed m c) = inames c := by rfl) : RecordOk (framed m c) N :=
  ⟨hd, hi.trans h.direct, framed_fpSafe h.fp⟩

/-- `framedAll` of code that calls functions with frame records of their own. -/
theorem framedAll_of {api : Api} (r : Unscrubbed api target) {n : Nat} (hpost : Scrub.PostOut r.contract rb)
    (hs : RecordOk r.code n) (hn : Scrub.FrameOk n)
    (hl : LocalContract A api.sig K) (hsat : ∃ s, (K N).pre s := by arm_frame_sat)
    (hA : A = (abi.withConsts r.consts).withTables api.sig r.tables := by rfl) (hK : r.contract = K n := by rfl) (hW : r.stack = n := by rfl)
    (hN : N = n + argDrop m := by decide) (hm : slotsOk api.sig m = true := by decide) (hM : argFrame m < 256 := by decide)
    (hp : slotsPublic api.sig m = true := by decide) (ht : tablesFit api.sig.params r.tables = true := by first | rfl | decide)
    (hb : api.sig.retBits target.abi.ptrBits = rb := by rfl) :
    VerifiedScrubbed target (framed m (scrubAll rb n r.code)) (K N) rb := by
  subst hA
  exact framedOf hl hsat (hK ▸ Scrub.verifiedScrubbedAll_of r hpost hs.depth hn
      (by rw [Scrub.tablesCall, hs.direct]; rfl) hs.fp hW hb)
    (FrameAbi.tables (FrameAbi.consts _ _ hm) _ ht)
    (Frameable.scrubAll ⟨hs.depth, by rw [hs.direct]; exact fun _ h => nomatch h⟩ rb) hN hM hp

/-- `framedOf` for a function that other verified code calls: that it meets its contract. -/
theorem verified_framed (hl : LocalContract A sig K) (hsat : ∃ s, (K N).pre s) (h : Verified target c (K W))
    (hA : FrameAbi A sig j m fs := by arm_frame_abi) (hc : Frameable c fs W := by arm_frameable)
    (hN : N = W + argDrop m := by decide) (hM : argFrame m < 256 := by decide) :
    Verified target (framed m c) (K N) := by
  subst hN
  obtain ⟨pre, post, wa, leak, hk, hloc⟩ := hl
  rw [hk] at h hsat ⊢
  exact h.framedArm hA.move hloc hc.depth hM hsat

end

end VG.Arm.Rec
