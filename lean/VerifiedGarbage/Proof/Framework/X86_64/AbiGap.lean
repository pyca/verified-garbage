module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubFns
public import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch

/-!
# Stack arguments `g` bytes higher (x86-64)

`abiG g` is `abi` but for its stack arguments, which are `g` bytes higher:
the calling convention that code inside a frame record sees, whose record
(`g` bytes: Go's, `goFramed`, is 16) sits between its own stack and its
caller's stack arguments. `abiG 0` is `abi` (`abiG_zero`). The cleanup
(`Verified.scrubM`) takes it (`scrubAbiCore_abiG`), as it takes `abi`; the
lemmas of `StackArgScratch.lean` that read a contract with at least six
argument words have their counterparts here (`pre_argsG`, `post_argsG`,
`pubL_argsG`).
-/

@[expose] public section

namespace VG.X86_64

/-- The address of the `i`-th (from 0) stack argument, `g` bytes above where
`abi` has it. -/
def stackArgAddrG (g : Nat) (s : State) (i : Nat) : Addr := s.gpr .rsp + BitVec.ofNat 64 (8 * (i + 1) + g)

/-- The eightbyte of the `i`-th (from 0) stack argument, `g` bytes above where
`abi` has it. -/
def stackArgG (g : Nat) (s : State) (i : Nat) : BitVec 64 := s.mem.readW (stackArgAddrG g s i) 64

/-- `abi`, with the stack arguments `g` bytes higher. -/
def abiG (g : Nat) : Abi isa :=
  { abi with
    args ws := if ws.length ≤ argRegs.length then
      some fun s => (argRegs.take ws.length).map s.gpr
    else some fun s => argRegs.map s.gpr ++ (List.range (ws.length - argRegs.length)).map (stackArgG g s)
    argArea ws s := let n := ws.length - argRegs.length
      if n = 0 then [] else [(⟨stackArgAddrG g s 0, 8 * n⟩, false)]
    wf ws n s := if ws.length ≤ argRegs.length then
        match n with
        | 0 => True
        | n => n ≤ (s.gpr .rsp).toNat
      else
        (match n with
        | 0 => True
        | n => n ≤ (s.gpr .rsp).toNat) ∧
        (s.gpr .rsp).toNat + g + 8 * (ws.length - argRegs.length + 1) ≤ 2 ^ 64 }

theorem abiG_args_len (g : Nat) (ws : List Nat) (f : State → List (BitVec 64)) (h : (abiG g).args ws = some f)
    (s : State) : (f s).length = ws.length := by
  have h6 : argRegs.length = 6 := rfl
  simp only [abiG] at h
  split at h <;> cases h
  · rename_i hl; simp only [List.length_map, List.length_take]; omega_using [hl]
  · rename_i hl; simp only [List.length_append, List.length_map, List.length_range]; omega_using [hl]

theorem abiG_wf_stack {g : Nat} {ws : List Nat} {n : Nat} {s : State} (h : (abiG g).wf ws n s) :
    n = 0 ∨ n ≤ (s.gpr .rsp).toNat := by
  simp only [abiG] at h
  split at h
  · cases n with
    | zero => exact .inl rfl
    | succ n => exact .inr h
  · cases n with
    | zero => exact .inl rfl
    | succ n => exact .inr h.1

theorem abiG_argRo (g : Nat) (ws : List Nat) (s : State) : ∀ p ∈ (abiG g).argArea ws s, p.2 = false := by
  intro p hp
  simp only [abiG] at hp
  split at hp
  · cases hp
  · simp only [List.mem_singleton] at hp; subst hp; rfl

/-- `abi.withFns`'s pointer width, as a literal. A contract under `abi.withFns`
whose terms are rewritten with these (`simp only`, then `rw` for those in
instances) meets one under `(abiG g).withFns` without the elaborator or the
kernel comparing the two calling conventions, which unfolds the arithmetic
of their stack arguments' addresses. -/
theorem abi_withFns_ptrBits (x : String) (xs : List String) : (abi.withFns (x :: xs)).ptrBits = 64 := rfl

theorem abi_withFns_ptrBits' (x : String) (xs : List String) :
    @Abi.ptrBits X86_64.target.isa (abi.withFns (x :: xs)) = 64 := rfl

theorem abiG_withFns_ptrBits (g : Nat) (x : String) (xs : List String) :
    ((abiG g).withFns (x :: xs)).ptrBits = 64 := rfl

theorem abiG_withFns_ptrBits' (g : Nat) (x : String) (xs : List String) :
    @Abi.ptrBits X86_64.target.isa ((abiG g).withFns (x :: xs)) = 64 := rfl

namespace Scrub

theorem scrubAbiCore_abiG (g : Nat) : ScrubAbiCore (abiG g) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ _ _ h => ⟨abiG_wf_stack h, fun _ hr hn => absurd hr hn⟩, fun _ _ h => h.1,
    fun _ => rfl, fun _ => rfl, fun _ _ h => h, abiG_args_len g, abiG_argRo g⟩

theorem scrubAbiCore_abiG_fns (g : Nat) (x : String) (xs : List String) :
    ScrubAbiCore ((abiG g).withFns (x :: xs)) :=
  ⟨rfl, rfl, fun _ => rfl, (scrubAbiCore_abiG g).wf, fun _ _ h => h.1.1, fun _ => rfl, fun _ => rfl,
    fun _ _ h => h, abiG_args_len g, abiG_argRo g⟩

theorem scrubAbiCore_abiG_fnsL (g : Nat) (l : List String) : ScrubAbiCore ((abiG g).withFns l) := by
  cases l with
  | nil => exact scrubAbiCore_abiG g
  | cons x xs => exact scrubAbiCore_abiG_fns g x xs

end Scrub

/-! ## A contract with at least six argument words -/

/-- The arguments of a function with signature `sig`, of at least six words,
under `abiG g`. -/
def allArgsG (g : Nat) (sig : Sig) (s : State) : List (BitVec 64) :=
  argRegs.map s.gpr ++ (List.range ((sig.words abi.ptrBits).length - 6)).map (stackArgG g s)

/-- The argument area of `sig` under `abiG g`, read-only. -/
def argAreaG (g : Nat) (sig : Sig) (s : State) : List (Region × Bool) :=
  if (sig.words abi.ptrBits).length - 6 = 0 then []
  else [(⟨stackArgAddrG g s 0, 8 * ((sig.words abi.ptrBits).length - 6)⟩, false)]

/-- The buffers of `sig` and its lists of slices under `abiG g`, read only,
and whether each is writable. -/
def bufRegionsG (g : Nat) (sig : Sig) (s : State) : List (Region × Bool) :=
  Sig.bufs sig.params (allArgsG g sig s) ++
    (Sig.lists 64 s.mem sig.params (allArgsG g sig s)).map fun r => (r, false)

/-- The buffers, the lists of slices and the argument area of `sig` under
`abiG g`, and whether each is writable. -/
def allRegionsG (g : Nat) (sig : Sig) (s : State) : List (Region × Bool) :=
  bufRegionsG g sig s ++ argAreaG g sig s

theorem allArgsG_length (g : Nat) (sig : Sig) (s : State) (hk : 6 ≤ (sig.words abi.ptrBits).length) :
    (allArgsG g sig s).length = (sig.words abi.ptrBits).length := by
  simp only [allArgsG, List.length_append, List.length_map, List.length_range, argRegs,
    List.length_cons, List.length_nil]
  omega_using [hk]

theorem argsG_some (g : Nat) (sig : Sig) (hk : 6 ≤ (sig.words abi.ptrBits).length) :
    (abiG g).args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = some (allArgsG g sig) := by
  simp only [abiG, abi, List.length_map]
  split
  · have h6 : (sig.words 64).length = 6 := by
      have : (sig.words 64).length ≤ 6 := by assumption
      have : 6 ≤ (sig.words 64).length := hk
      omega_arith
    congr 1
    funext s
    simp only [allArgsG, show abi.ptrBits = 64 from rfl, h6, Nat.sub_self, List.range_zero,
      List.map_nil, List.append_nil]
    rfl
  · rfl

theorem argAreaG_eq (g : Nat) (sig : Sig) (wa : Bool) (s : State) :
    ((abiG g).argArea ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) s).map
        (fun (r, w) => (r, w && wa)) = argAreaG g sig s := by
  simp only [abiG, abi, argAreaG, List.length_map]
  split <;> simp_all [argRegs]

/-- `argsG_some`, as `Sig.contract (abiG g)` spells the words. -/
theorem argsG_some' (g : Nat) (sig : Sig) (hk : 6 ≤ (sig.words abi.ptrBits).length) :
    (abiG g).args ((sig.words (abiG g).ptrBits).map (·.bits (abiG g).ptrBits)) = some (allArgsG g sig) :=
  argsG_some g sig hk

theorem argAreaG_eq' (g : Nat) (sig : Sig) (wa : Bool) (s : State) :
    ((abiG g).argArea ((sig.words (abiG g).ptrBits).map (·.bits (abiG g).ptrBits)) s).map
        (fun (r, w) => (r, w && wa)) = argAreaG g sig s :=
  argAreaG_eq g sig wa s

theorem wf_argsG {g : Nat} {sig : Sig} {stack : Nat} {s : State} (hk : 6 ≤ (sig.words abi.ptrBits).length) :
    (abiG g).wf ((sig.words (abiG g).ptrBits).map (·.bits (abiG g).ptrBits)) stack s ↔
      ((stack = 0 ∨ stack ≤ (s.gpr .rsp).toNat) ∧
        ((sig.words abi.ptrBits).length = 6 ∨
          (s.gpr .rsp).toNat + g + 8 * ((sig.words abi.ptrBits).length - 6 + 1) ≤ 2 ^ 64)) := by
  have hk' : 6 ≤ (sig.words 64).length := hk
  simp only [abiG, abi, List.length_map]
  split
  · have h6 : (sig.words 64).length = 6 := by
      have : (sig.words 64).length ≤ argRegs.length := by assumption
      simp only [argRegs, List.length_cons, List.length_nil] at this; omega_using [hk', this]
    cases stack <;> simp [h6]
  · have h6 : (sig.words 64).length ≠ 6 := by
      have : ¬ (sig.words 64).length ≤ argRegs.length := by assumption
      simp only [argRegs, List.length_cons, List.length_nil] at this; omega_using [this]
    simp only [h6, false_or, argRegs, List.length_cons, List.length_nil]
    cases stack <;> simp

section
variable {g : Nat} {sig : Sig} {pre : Curry (sig.words 64) (Mem → Prop)}
  {post : sig.Post 64} {wa : Bool} {stack : Nat}
  {leak : Option (Curry (sig.words 64) (Mem → List Nat))}

/-- The precondition of a contract with at least six argument words, under `abiG g`. -/
theorem pre_argsG {s : State} (hk : 6 ≤ (sig.words abi.ptrBits).length) :
    (sig.contract (abiG g) pre post wa stack leak).pre s ↔
      ((stack = 0 ∨ stack ≤ (s.gpr .rsp).toNat) ∧
        ((sig.words abi.ptrBits).length = 6 ∨
          (s.gpr .rsp).toNat + g + 8 * ((sig.words abi.ptrBits).length - 6 + 1) ≤ 2 ^ 64)) ∧
      s.rd = ((allRegionsG g sig s).filter (!·.2)).map (·.1) ∧
      s.wr = ((allRegionsG g sig s).filter (·.2)).map (·.1) ∧
      (allRegionsG g sig s).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) ∧
      (∀ r ∈ (⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) stack : List Region),
        ∀ a ∈ allRegionsG g sig s, r.Disjoint a.1) ∧
      (∀ a ∈ bufRegionsG g sig s, a.1.base.toNat + a.1.len ≤ 2 ^ 64) ∧
      Curry.apply (sig.words abi.ptrBits) pre (allArgsG g sig s) s.mem := by
  simp only [Sig.contract]
  rw [argsG_some' g sig hk]
  simp only [argAreaG_eq']
  rw [wf_argsG hk]
  exact Iff.rfl

/-- The postcondition of a contract with at least six argument words, under `abiG g`. -/
theorem post_argsG {s s' : State} (hk : 6 ≤ (sig.words abi.ptrBits).length) :
    (sig.contract (abiG g) pre post wa stack leak).post s s' ↔
      Curry.apply (sig.words abi.ptrBits) post (allArgsG g sig s) s.mem s'.mem
        ((s'.gpr .rax).setWidth _) := by
  simp only [Sig.contract]
  rw [argsG_some' g sig hk]
  exact Iff.rfl

/-- The public data of a contract with at least six argument words under
`abiG g`, and what it may leak. -/
theorem pubL_argsG {s₁ s₂ : State} (hk : 6 ≤ (sig.words abi.ptrBits).length) :
    (sig.contract (abiG g) pre post wa stack leak).pub s₁ s₂ ↔
      ((s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.mxcsr = s₂.mxcsr) ∧
        leakAgree leak (allArgsG g sig s₁) s₁.mem (allArgsG g sig s₂) s₂.mem) ∧
      (∀ i, (sig.params.flatMap (·.2.pubs)).getD i false = true →
        ((allArgsG g sig s₁).getD i 0).setWidth (((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).getD i 64) =
          ((allArgsG g sig s₂).getD i 0).setWidth (((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).getD i 64)) ∧
      ∀ r ∈ Sig.descs 64 sig.params (allArgsG g sig s₁), ∀ i < r.len,
        s₁.mem (r.base + BitVec.ofNat 64 i) = s₂.mem (r.base + BitVec.ofNat 64 i) := by
  simp only [Sig.contract]
  rw [argsG_some' g sig hk]
  cases leak with
  | none => simp only [leakAgree, and_true]; exact Iff.rfl
  | some f => exact Iff.rfl

end

end VG.X86_64
