---
name: proof-performance
description: "Use before writing or editing a Lean proof (symbolic execution, constant-time checks, kernel-evaluated code, imports of Mathlib), or when a proof is slow or near maxHeartbeats: the patterns to avoid and why, with the lemmas and tactics to use instead."
---

# Keeping proofs fast

Lean's kernel re-checks every proof term, and it is a slow evaluator: a proof
that elaborates quickly can still be expensive. Every pattern below has cost
seconds to minutes in a real proof.

Every declaration must elaborate and pass the kernel within Lean's default
limits. Never raise `maxHeartbeats`, `maxRecDepth` or another resource limit:
make the proof faster. `ci/check_lean_speed.py` checks this and the rules that
need no build.

The names here are this project's, mostly from `Proof/Framework/`: find one
with `grep`, and its docstring says how to use it. To find out what is slow, see
the `lean-profiling` skill. For a slow proof, look first at which side the
profile blames: the kernel ("What the kernel evaluates") or elaboration
("Symbolic execution", "Tactics").

## Symbolic execution

* **Step blocks** with the ISA's `runBlock_cons`, `runStep_some` and
  `runBlock_nil`, never `simp [runBlock]`, which runs the rest of the block from
  an unknown state after every instruction.
* **Run each code shape once.** Generalize what differs (registers, offsets,
  with their bounds and separation as hypotheses) rather than case-split and run
  the block in every case.
* **Keep runs short.** States grow with every access. Prove one step for any
  index and compose the steps by induction with `WP.block_append_iff`.
* **Read through writes.** Never unfold `State.setReg` (`write`, `setFlags`,
  `setV`, …): the registers become a function that `simp` re-simplifies at every
  instruction. Use the lemmas of `Proof/Framework/<ISA>/RegUpd.lean`, as
  pre-rewrites (`↓lemma`, `↓reduceIte`) so that `simp` never visits the
  values a read passes. Expand the final state once, only if the postcondition
  needs it. Keep this in shared run tactics, so that every caller benefits.
* **Frame facts** (`s'.mem = s.mem`) through writes: the `RegUpd` lemmas given
  their arguments, or `simp only` with them; never `rfl` or a `.trans` chain with
  `_` arguments, which unify whole states.
* **Unfold a model's function on an instruction** (`exec`, …) with its `dsimproc`
  (`reduceExec`, `Proof/Framework/<ISA>/Reduce.lean`), not by naming it in
  `simp`, which generates the equation lemmas of its `match` again in every
  module that doesn't see one with them (`realize_eqns`). Add a missing
  `dsimproc` there.
* **Facts about every instruction** (`cases i <;> …`): `unfold_step` and `ends`
  (`Proof/Framework/EveryInstr.lean`). Prove one fact about all that an
  instruction keeps, and get the others from it.

## What the kernel evaluates

* **Constant time:** `VG.Taint.constantTime … (by taint_decide)`, never
  `decide +kernel` on a taint check: `taint_decide` precomputes loop invariants
  so that the kernel does not search for them.
* **Code the kernel evaluates:** code built by functions (unrolled rounds, a
  register allocator) is built again by the kernel in every check. Give it a
  literal once, in a `Lit.lean` next to its proofs (`materialize_code`,
  `materialize_table`, `materialize_value`), and check it with `lit_decide` or
  `taint_decide`, which read the literal; `decide +kernel` never does. Code that
  is checked only once rarely pays for one.
* **Code without its literal:** those tactics find a literal only if the module
  sees the module that materializes it, so import the `Lit` module wherever code
  is evaluated, registration files too. Nothing checks this: `ci/lit_imports.py`
  ranks the misses.
* **Code behind a structure with proofs** (a registration's `r.code`, a
  variant's functions): `rw_lit` cannot rewrite there. For long code, use
  `taint_decide_lit` or `lit_decide_lit`.
* **Shared callees:** when three or more checks would analyse the same callee,
  prove its taint once as a summary (`taint_summary`, `taint_decide_sum`), with
  the smallest taint its callers need. Within one `taint_decide`, identical code
  from the same taint is already analysed once, so splitting it is slower.
  Where the taints differ (a field product with its operands' offsets in
  registers), `taint_decide_shared` finds one that serves every site.
* **Families of checks:** the kernel forgets what it evaluated at the end of a
  declaration. When functions share code that is not a literal, or run the same
  code from the same taint (a cipher's modes), prove their checks together in
  one declaration and take each from it (`lit_decide_all`,
  `taint_decide_ct_all`). After a case split (over parameter sets, or a flag),
  that is `family_decide (cases b) => lit_decide`, not `cases b <;> lit_decide`.
* **Compose rather than re-evaluate.** A property of every instruction of code
  that calls verified functions follows from theirs (`NoSp.seq`, `NoSp.leaf`,
  `NoSp.spSafe`): never evaluate a wrapper with the code it calls.
* **Equations between code:** `kernel_rfl`, which stops at a subterm both sides
  share, never `decide +kernel`, which evaluates both to the end.
* **Tell `frame_sat`** the integer arguments and table lengths that the
  precondition fixes, which it otherwise searches for or counts.
* **Use `Nat` arithmetic**, which the kernel runs natively: a `RegSet` or a bit
  mask, not a list searched element by element.
* **Arithmetic only in closed terms.** With a free variable anywhere in the term
  (a state, an opaque memory), even in a branch never taken, the kernel adds and
  shifts in unary. Rewrite to a closed term with a lemma first, then evaluate.
  A profile full of `Nat.add` or `Nat.mul` is this.
* **No large concrete value in a goal** closed by `rfl`, `decide` or `change`, or
  split into cases: prove the step once with the value a variable. To abstract
  it in place use `obtain ⟨W, eW⟩ : ∃ W, words = W := ⟨_, rfl⟩`; `generalize`
  does not hide it, since the proof term substitutes it back.
* **Tables of constants:** the kernel counts a table's whole length when it
  compares two forms of it. Rewrite regions with `Abi.constRegions_cons`, never
  by unfolding `Abi.constRegions`; state a table's facts with the `ConstsOk`
  lemmas, whose words are a variable; write its size as a literal in anything
  the kernel unfolds; give a contract's
  satisfiability proof the table's length (`frame_sat tables …`); and prove its
  shape once, not on each target.
* **Matching on a value that is a computation** (a decryption's result): to
  compare two such matches the kernel runs the computation. Prove it of a
  variable, then put the value in.
* **Contracts with stack arguments:** give `sig_pre`, `sig_post` and `sig_pub`
  the definitions `List.range` and `List.range.loop`, so that they evaluate the
  contract in one step rather than stop halfway.
* **Stack depths:** rewrite nested `max`es with `Nat.max_le`, not `omega`, which
  splits on each.

### Writing a function the kernel evaluates

For an analysis, a checker or a predicate run at every instruction:

* **Matching on an instruction:** match once, with everything several matches
  would compute, since each `match` on `Instr` builds a term with every case.
  Close its cases with `inline_match%`, and take the state apart before it,
  outside. On x86 and x86-64, `spSafe` is by `Code.all_of_spTest`, not
  `Code.all_of_allInstrs`.
* **Declare it with `kernel_fn`** after its definition, named without its
  arguments, which gives the kernel a version by recursors, without the matchers,
  projections and `brecOn` that take two to nine times as long. Check its goals
  with `lit_decide`: `decide +kernel` does not use it. Keep the function itself as
  the proofs read it best, and prove any faster version equal to it.
* **An analysis the kernel finds again:** the kernel remembers the value of every
  term it has evaluated, by the term, and code repeats itself, so a step from a
  state it has met is one lookup. For that:
  * return an evaluated state, forcing what was computed before building it
    (`Taint.forceT`);
  * hand on unchanged fields as the terms they were: destructure the state,
    rather than project or update it (`{ τ with … }`), decide whether a field
    changes before building the state, and never rebuild an unchanged list;
  * but leave a changed numeral wider than 64 bits as a term: the kernel hashes
    only its low 64 bits, so many such states would collide;
  * ask a list it would walk at every step through a number that is a function of
    the list (`Taint.slotMask`), computed once for each list;
  * keep helpers written for proofs (`Int`, `Decidable` instances, library list
    functions) off the common path.
* **An environment is data, not a function.** With `fun q => if q = r then v else
  f q` for every write, every read follows the whole chain again. Use a list
  indexed by register, or a tree, evaluated at each step.

## Tactics

* **Finite facts:** one `decide` on the bounded statement (`∀ j < 16, ∀ k < 16,
  …`), not `interval_cases … <;> simp`. Close goals about literal lists and
  registers by `decide` too.
* **Repeated work in every case** (`cases x <;> simp_all`): prove the fact once
  for a general index, or do the common work before the split and split only the
  goals that need it.
* **`omega` in a large context** looks at every hypothesis: use `omega_arith`, or
  `omega_using [h₁, …]` with only the facts it needs (and their `bv_` forms). It
  is slow on what is not linear, on multi-word values unfolded into their words,
  and on disjunctions and divisibility facts the goal doesn't need: keep each
  value one atom, and state products as facts.
* **Addresses at offsets:** `VG.Offset`'s lemmas, whose hypotheses are about the
  offsets alone, not `bv_omega`. Witnesses' regions are disjoint by
  `Region.disjoint_of_sep (by decide)`.
* **Dischargers:** `simp (disch := omega)` runs it for every condition of every
  rewrite. Prove the facts first and give them to `simp only`, or use
  `(disch := decide)` or `omega_using`. Under a binder, any `disch` tactic also
  turns off `simp`'s cache: give it the simprocs that decide closed conditions
  instead.
* **Nested `if`s:** `↓ite_eq_left` and `↓ite_eq_right`, so that `simp` resolves an
  `if` before simplifying its branches; not `split_ifs`.
* **`decide := true` in `simp`** is cheap for small facts and very slow where
  they evaluate expensive definitions: measure before adding a use.
* **Unification that evaluates.** `rfl`, `trivial`, `congr 1`, `exact h` and
  `fun _ h => h` on goals about symbolic memory, states or hash values may unfold
  for seconds before they succeed or fail. A proof of a few lines that
  elaborates for seconds is usually this.
  * Close such goals with explicit lemmas (`congrArg (compress _) h`, `rw`).
  * Never `rfl` on `f t … = f s …` with `t` and `s` states or memories: the kernel
    compares the arguments before it unfolds `f`.
  * Where a hypothesis and the goal differ by a definition, state that equation
    once, proved by unfolding exactly what differs, and rewrite with it.
  * Name implicit arguments that only the expected type or a projection
    determines, and prefer `rw [h]` to `h ▸ e`.
  * Make a definition that is a `match` on an expensive computation
    `@[irreducible]`, or generalize what it matches on.
* **Failing alternatives:** in `first | A | B` and `repeat'`, a failing `exact` or
  `rfl` can take seconds. Put the one that works first, or make the others fail
  fast (`with_reducible`). Use `with_reducible assumption`, or name the
  hypothesis.
* **Every hypothesis at once:** `at *`, `linarith` and `contradiction` visit each
  of a hundred hypotheses in every goal. Name them, and simplify before splitting
  goals.
* **Large hypotheses:** split a precondition of many facts with `sig_split` and
  `rename_i`, not one `obtain`, and before the goal has grown.
* **`have` in a long proof** keeps its proof term in the context, which every
  nested `by` copies: use `obtain x : T := proof` for a fact with a proof of its
  own.
* **Definitions:** `rw [f]` on an `f` that is a conjunction of `decide`s evaluates
  them: use `delta f`. A recursive definition that uses a recursive result twice
  doubles at every level under `simp`: evaluate it with a `dsimproc`.
* **`simp` lemmas that search:** a permutation lemma (`a + x + b = a + b + x`), or
  a read through many updates by a lemma with an `if`: `rw` with the lemma
  instantiated.
* **Slow Mathlib tactics** run interpreted: keep `tauto`, `nlinarith` and similar
  out of hot proofs. For a ring identity among many hypotheses, use a private
  lemma with only the equations it needs.
* **Ranges and lengths:** `xs[i]'h` for an index that is not a literal; a
  computed list of known length is taken apart with `forall_length`.

## Elaboration

* Ascribe instruction-list literals next to `++`
  (`absorb 1 ++ ([.alu …] : List Instr)`), which elaborates its operands without
  an expected type.
* A module with numeral exponents (`2 ^ 64`) imports
  `Proof/Framework/PowLit.lean`.
* `open` only what a file uses: every name is looked up in every open namespace.
* A module of large literals sets `compiler.extract_closed false`.

## Imports

Every module that imports another, even indirectly, pays to load it.

* Never import `Mathlib.Tactic` or all of Mathlib: import the module of each
  lemma or tactic you use, and prefer core and Batteries.
* Keep `IntervalCases`, `NormNum`, `Ring` and heavy algebra out of modules that
  many others import, and never `public import` Mathlib in one. State what many
  modules read with core Lean, and convert in the few proofs that need Mathlib;
  core's `grind` proves many ring identities.
* Never import another target's module, even for a lemma that mentions no ISA:
  put it in a target-independent one.
* Tactic modules that import only core go in `NativeTactics` in the lakefile, to
  run compiled.
