---
name: adding-a-primitive
description: "Use before adding a new primitive or algorithm, a new target for one, a CPU-feature variant, or any file under lean/VerifiedGarbage/Artifacts/ or Proof/Variants/: the steps, what a registration states, and how generic callers and variants are registered."
---

# Adding a primitive

This takes at least two PRs (see "One kind of change per PR" in
`AGENTS.md`): step 1 alone, then steps 2–5 together. Any TCB additions the
primitive needs (e.g. new instructions in an ISA model) go in their own PR
before either.

Start from an existing algorithm of the same kind on the same target, and
follow its files. This page says what to decide and what not to do; the
docstrings of `TCB/Registration.lean`, `TCB/Artifact.lean` and
`ci/check_registrations.py` say exactly what each field and file holds.

1. **Spec:** `Spec/<Alg>.lean`, transcribed from the standard with no
   target-specific imports, and `Spec/<Alg>/Contract.lean`, with each
   function's Rust signature (`Sig`), its `Contract` on every target
   (`Sig.contract`) and its `Api`. The PR also adds
   `docs/algorithms/<alg>.toml`.
   * Only functions the Rust code calls get an `Api`. A function only other
     verified functions call has no `Api`, contract in `Spec/` or
     registration: the emitter emits it as an internal function, and its
     contract is in `Proof/`, untrusted. Name it as a Rust function starting
     with `vg_`.
   * Choose `pub` honestly: only lengths and pointers are public unless the
     algorithm says otherwise.
   * A postcondition that allows more than one value of an output allows a
     choice among them that depends on a secret. Where the caller reveals the
     output, or leaves it in memory, say that it is public (`Api.publicOut`).
   * A secret result of variable length goes first in its buffer, zeros after
     it, so that Rust returns it by truncating, never by moving it.
   * Document what the function does, and only those `# Safety` items that the
     emitter does not generate from the signature.
2. **Implementation:** `Impl/<Alg>/<Target>.lean`, including the function as
   emitted, with its cleanup (see "Returning without secret residue").
3. **Proof:** `Proof/<Alg>/…`. A proof may be written against a simpler
   per-target contract of its own and moved to the shared one with
   `Verified.of_implies`.
4. **Registration:** `Artifacts/<Alg>/<Target>.lean` (see below).
5. **Rust:** regenerate the crates, build the public API on the dispatchers
   (`<name>_auto`), test it against published vectors, and benchmark it next
   to OpenSSL's at the sizes the others use. If the API needs a step that no
   verified function does, go back to step 1.

## Registrations only bind

Registration files need no review because they hold nothing to review: each
artifact is a function's `Api` with `code := Impl.…` and
`verified := Proof.…`, and only the choices its implementation makes (its
`suffix`, extra features it is chosen with, what it writes of a scratch
buffer). There is one file per algorithm and target.

* Never restate what is derived: the contract and documentation (from the
  `Api`), the CPU features (from the code), the tables of constants and the
  stack (from the contract the proof is about). If a default cannot find one,
  make it known in the type of the proof, not in the registration.
* No theorems, tactics or side conditions in the file. A lemma whose side
  conditions a registration would decide takes them as `autoParam`s, or the
  algorithm's proofs state the instance as a theorem. What a generic caller's
  artifacts are built from goes in an `Instances` module of its proofs.
* Never make an `Api` outside `Spec/`. One that takes more than a function of
  `Spec/` applied to a constant gets a constant of its own there.
* Import the `Lit` modules of the code: the default proofs evaluate it.

## Variants and their callers

The implementations of a callee on a target are one list, best first, in
`Proof/Variants/<Iface>/<Target>.lean`. A function that calls it is proven once
for any of them, and its registration maps over that list, and so on for its
own callers. A caller of several interfaces maps over each, nested, and names
its instances with `qualifiedName`. Never list the implementations in the
caller.

To add a variant, build it with its proofs under `Proof/Variants/` and put it
in its interface's list where it ranks: that order is the dispatcher's, for
its callers' instances too. The emitter fails on one the dispatcher would never
choose. Each variant proves what its callers need of its own code (`spSafe`,
the cleanup's side condition) where it is defined, never in a proof over the
list, which would evaluate every variant again for every caller.

A Weierstrass curve's group law is not a variant: there is one per curve and
target, whose module alone imports the Mathlib algebra, privately.

## Go

The Go module has the implementations of the functions listed in its targets'
registration files (`Artifacts/Go/`), taken from the Rust targets', so a new
variant of one follows at the next run of the emitter. A function new to Go is
its `Api` in that list, with tests in `go/tests/` on the vectors the Rust tests
read. A variant that needs a CPU feature `go/internal/deps` has no variable
for needs one there. Go sets the timing modes (DIT, MCDT) itself: a function
that changes one is never in a Go list.

## Returning without secret residue

A registration takes only a `VerifiedScrubbed` proof: the function as emitted,
its body and then instructions that clear registers and stack, is a named
definition in `Impl/` with the registers and stack it clears as literals, and
one theorem in `Proof/` is about it. The forms of cleanup are in
`Impl/Scrub/<Target>.lean` and their theorems in
`Proof/Framework/<Target>/Scrub*.lean`, whose docstrings say what each needs;
`Impl/Sha3/`, `Proof/Sha3/` and `Artifacts/Sha3/` have an example for each
target. Choose among:

* **Whole-frame** (`scrubAll`): zero all the stack the function uses. It
  serves any code, at a store per word or chunk of that stack on every call,
  and is the one to start from.
* **Selective** (`scrubSel`), on targets with a residue analysis: zero only
  what the analysis finds may hold secrets. Run the analysis in an `#eval` and
  write the result as a literal. It pays where the code wipes its own working
  space (`withStackScratchWiped`) and little else is left; where most of the
  stack is secret, whole-frame is the shorter code.
* **The code wipes its own frame**, on some targets: the cleanup then clears
  only registers. It needs that nothing is called, pushed or left secret
  outside what the code wipes.

Then:

* The cleanup zeroes the stack the contract says the code uses. Prove the
  function against a contract with the frame it really uses, then move it to
  the shared one (`Verified.of_implies`), or it wipes too much on every call.
* A cleanup that writes the stack needs that the postcondition reads memory
  only within the buffers (`PostOut`).
* Where the analysis cannot follow the code, its trace says at which
  instruction (an index it cannot bound, a value reloaded after a store it
  cannot place): change the code so that it can, or use the whole-frame form.
* For code generic over a variant, prove the function's own instructions once,
  with a stub in the variant's place, and join that with the fact each variant
  proves of its own code (`fill_calls`, and the target's `*Fill` or `*Call`
  modules).
* Never add a form that builds a registration, or a second name for a form. A
  new target starts from the whole-frame form alone: `NoResidue` in its TCB, in
  its own PR, then the form and its theorem in the files named above.
