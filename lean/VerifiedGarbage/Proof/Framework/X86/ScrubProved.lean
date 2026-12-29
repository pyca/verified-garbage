module

public import VerifiedGarbage.Proof.Framework.X86.Scrub
public import VerifiedGarbage.Proof.Framework.Lit

/-!
# The cleanup as part of the code, and what it needs of the code (x86, 32-bit)

A function's code as emitted, its body and then its cleanup, is a named
definition in `Impl/` (`Impl.<Alg>.X86.Fn.<f>`), written with the cleanup's
literals: the result's bits it keeps and, for code with frames or calls, the
bytes of stack it zeroes:

    def Fn.update : Prog isa := Impl.Scrub.X86.scrubAll 0 704 (Instances.absorb rate)

`verifiedScrubbed` (code that calls nothing, `Impl.Scrub.X86.scrub`) and
`verifiedScrubbedAll` (code with frames, direct calls and calls through its
tables, `Impl.Scrub.X86.scrubAll`) state `VerifiedScrubbed` of that code: the
theorem about the code that a registration binds (`verified := …`).
Each takes what the cleanup needs of the code as one Boolean (`scrubSide`,
`scrubFSide`), so that the kernel evaluates the code once and the proof
module writes one proof, by default `lit_decide`, rather than one theorem
per fact; a fact that does not hold is an error at the theorem. The stack
and the result's bits are the literals of the code (`W`, `rb`), so that `hW`
and `hb` are `rfl`. A function generic over a variant gives `hs` from
`X86.Scrub.scrubFSide_of_fill` or `scrubFSide_of_fillB`
(`Proof/Framework/X86/ScrubCall.lean`), proved of every implementation where
it is stated, never by evaluating the variant's code.

Which form to use:

* `scrub rb c`, `verifiedScrubbed`: code that calls nothing and has no frame
  (`Code.noCalls`). The cleanup appends `tail`, which clears `eax`, `ecx`,
  `edx` (but the result's bits), the flags and `xmm0`–`xmm7`.
* `scrubAll rb W c`, `verifiedScrubbedAll`: code with frames or calls,
  direct or indirect through the registration's tables of functions
  (`tablesCall`), whose stack use (`stackUse`, callees included) fits in
  the `W` bytes its contract reserves, with `0 < W` and `W % 4 = 0`. The
  cleanup zeroes those `W` bytes below `esp`, then appends `tail`. `hpost`
  says that the postcondition reads the memory on return only within the
  buffers; build it from the contract's locality lemma with
  `postOut_of_local`.

Neither covers code with an MMX instruction or frame, nor `scrubAll` of code
that calls indirectly a function of none of its tables: the side condition
is then false, and the default proof fails.

The default proof is `lit_decide` of the side condition with the
registration's projections reduced: import the code's `Lit` module (and its
callees'), so that the kernel evaluates the literal. A function generic
over a list of variants (`Proof/Variants/<Iface>/X86.lean`), whose code is
not a closed term, gives the proof itself, as `hs`, proved of every
implementation of the list by one evaluation (`scrubFSide_of_fill`), with
its stack as `W`.
-/

@[expose] public section

namespace VG.X86.Scrub

open VG.Impl.Scrub.X86

/-- The result's bits of `r`'s function, which the tail keeps. -/
abbrev retBitsOf {api : Api} (r : Unscrubbed api target) : Nat :=
  api.sig.retBits ((abi.withConsts r.consts).withTables api.sig r.tables).ptrBits

/-- What `verifiedScrubbed` needs of code `c`: it calls nothing and has no frame,
none of its instructions is an MMX instruction, and none writes `ebp`. -/
noncomputable def scrubSide (c : Prog isa) : Bool :=
  c.noCalls && calleeOk c

theorem of_scrubSide {c : Prog isa} (h : scrubSide c = true) :
    c.noCalls = true ∧ c.allInstrs (fun i => !i.isMmx) = true ∧ fpOk c = true := by
  simp only [scrubSide, Bool.and_eq_true, calleeOk_iff] at h
  exact ⟨h.1, h.2.2⟩

theorem inames_walk (c : Prog isa) : CodeWalk.inames c = inames c := by
  induction c with
  | block => rfl
  | seq a b iha ihb | ite _ a b iha ihb => rw [CodeWalk.inames, inames, iha, ihb]
  | loop b _ ih | call _ b ih | frame _ b _ ih => exact ih
  | icall _ _ a b iha ihb => rw [CodeWalk.inames, inames, iha, ihb]

/-- `stackUse c`. Only the kernel evaluates it. -/
noncomputable def stackK (c : Prog isa) : Nat := CodeWalk.depth frameBytes 4 c

theorem stackK_eq (c : Prog isa) : stackK c = stackUse c := by
  unfold stackK
  induction c with
  | block => rfl
  | seq a b iha ihb => rw [CodeWalk.depth_seq, stackUse, iha, ihb]
  | ite _ a b iha ihb => rw [CodeWalk.depth_ite, stackUse, iha, ihb]
  | icall _ _ a b iha ihb => rw [CodeWalk.depth_icall, stackUse, iha, ihb]
  | loop b _ ih => exact ih
  | call _ b ih => rw [CodeWalk.depth_call, stackUse, ih]
  | frame i b _ ih => rw [CodeWalk.depth_frame, stackUse, ih]

/-- What `verifiedScrubbedAll` needs of code `c` with tables of functions `ts`,
scrubbed over `stack` bytes: its calls and frames use at most `stack` bytes
below `esp` (`stackUse`, which counts what the functions it calls
indirectly use), it calls indirectly only the functions of `ts`
(`tablesCall`, which code with no indirect call satisfies), it has no MMX
instruction, `stack` is a frame the wipe can zero (`FrameOk`: positive,
a multiple of 4), and it leaves the frame pointer to frame records (`fpOk`).
It is the one place these conditions are stated: covering more code changes
this definition and `of_scrubFSide`, and call sites keep their proof. -/
noncomputable def scrubFSide (c : Prog isa) (ts : List (String × List FnTable)) (stack : Nat) : Bool :=
  Nat.ble (stackK c) stack && sideOk (tableFns ts) c && decide (0 < stack) && stack % 4 == 0

theorem scrubFSide_iff {c : Prog isa} {ts : List (String × List FnTable)} {stack : Nat} :
    scrubFSide c ts stack = true ↔ stackUse c ≤ stack ∧ tablesCall c ts = true ∧
      c.allInstrs (fun i => !i.isMmx) = true ∧ FrameOk stack ∧ fpOk c = true := by
  simp only [scrubFSide, sideOk_eq, Bool.and_eq_true, Nat.ble_eq, stackK_eq, CodeWalk.sideAll_iff, Instr.isMmxK_fn,
    decide_eq_true_eq, beq_iff_eq, tablesCall, List.all_eq_true]
  rw [← inames_walk]
  exact ⟨fun h => ⟨h.1.1.1, h.1.1.2.2.2, h.1.1.2.2.1, ⟨h.1.2, h.2⟩, h.1.1.2.1⟩,
    fun h => ⟨⟨⟨h.1, h.2.2.2.2, h.2.2.1, h.2.1⟩, h.2.2.2.1.1⟩, h.2.2.2.1.2⟩⟩

theorem of_scrubFSide {c : Prog isa} {ts : List (String × List FnTable)} {stack : Nat}
    (h : scrubFSide c ts stack = true) :
    stackUse c ≤ stack ∧ tablesCall c ts = true ∧ c.allInstrs (fun i => !i.isMmx) = true ∧
      FrameOk stack ∧ fpOk c = true :=
  scrubFSide_iff.mp h

/-- `r`'s code, which calls nothing and has no frame, followed by `tail rb`
(`scrub`), meets `r`'s contract in constant time and returns without secret
residue: the theorem about the code that a registration binds. -/
theorem verifiedScrubbed {api : Api} (r : Unscrubbed api target) {rb : Nat}
    (hs : scrubSide r.code = true := by (try dsimp only); lit_decide)
    (hb : retBitsOf r = rb := by rfl) :
    VerifiedScrubbed target (scrub rb r.code) r.contract rb := by
  subst hb
  obtain ⟨hn, hm, hfp⟩ := of_scrubSide hs
  obtain ⟨pre, post, leak, e⟩ := r.ofSig
  have hv := r.verified
  unfold retBitsOf
  rw [e] at hv ⊢
  have h := Verified.scrub (ScrubAbi.of r.consts api.sig r.tables) hv hn hm rfl
  exact ⟨h.1, h.2, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_verified h.1 (scrub_fpSafe _ hfp)⟩

/-- `r`'s code, with frames and direct calls or calls through its tables,
followed by the zeroing of its `W` bytes of stack below `esp` and `tail rb`
(`scrubAll`), meets `r`'s contract in constant time and returns without secret
residue, given that its postcondition reads the memory on return only within
the buffers (`hpost`): the theorem about the code that a registration
binds. -/
theorem verifiedScrubbedAll {api : Api} (r : Unscrubbed api target) (hpost : PostOut r.contract (retBitsOf r))
    {W rb : Nat} (hs : scrubFSide r.code r.tables W = true := by (try dsimp only); lit_decide)
    (hW : r.stack = W := by rfl) (hb : retBitsOf r = rb := by rfl) :
    VerifiedScrubbed target (scrubAll rb W r.code) r.contract rb := by
  subst hb hW
  obtain ⟨hd, htc, hm, hn, hfp⟩ := of_scrubFSide hs
  obtain ⟨pre, post, leak, e⟩ := r.ofSig
  have hv := r.verified
  have hp := hpost
  unfold retBitsOf at hp ⊢
  rw [e] at hv hp ⊢
  have h := Verified.scrubAllT (ScrubAbi.of r.consts api.sig r.tables) hv (noSp_of_all r.spSafe) hd
    (tablesCall_fnAddr htc) hm hn rfl hp
  exact ⟨h.1, h.2, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_verified h.1 (scrubAll_fpSafe _ _ hfp)⟩

/-- The code as emitted, `c` and then its cleanup (`scrub`), writes `esp`
only in its frames and calls, as `c` does: `Registration.spSafe` of a
function's `Fn` from its body's, for code generic over a variant, which
`sp_safe` does not evaluate. -/
theorem scrub_spSafe {rb : Nat} {c : Prog isa} (h : c.all (fun i => !isa.writesSp i) = true) :
    (scrub rb c).all (fun i => !isa.writesSp i) = true := by
  simp only [scrub, Code.all, h, tail_all, Bool.true_and]

/-- The code as emitted, `c` and then its cleanup (`scrubAll`), writes `esp`
only in its frames and calls, as `c` does. -/
theorem scrubAll_spSafe {rb W : Nat} {c : Prog isa} (h : c.all (fun i => !isa.writesSp i) = true) :
    (scrubAll rb W c).all (fun i => !isa.writesSp i) = true := by
  simp only [scrubAll, wipeBelow, Code.all, h, zeroRegs_all, tail_all, Bool.true_and, Bool.and_true]
  exact wipe_all _

/-- `c` writes `esp` only in its frames and calls, from `NoSp c`. -/
theorem writesSp_of_noSp {c : Prog isa} (h : NoSp c) : c.all (fun i => !isa.writesSp i) = true := by
  refine Code.all_of_allInstrs ?_
  rw [Code.allInstrs_eq, List.all_eq_true]
  intro i hi
  have he : i.dst = Taint.dst i := by cases i <;> rfl
  show (!(i.dst == some Reg.esp)) = true
  rw [he, Bool.not_eq_true', beq_eq_false_iff_ne]
  exact Taint.dst_ne_of_clobbers (h i hi)

/-- The code as emitted, `c` and then its cleanup, for `sp_safe`. -/
theorem spSafe_scrubAll {rb W : Nat} {c : Prog isa} (h : NoSp c) : SpSafeCode (scrubAll rb W c) :=
  ⟨scrubAll_spSafe (writesSp_of_noSp h)⟩

/-- `postOut_of_local`, for a postcondition that reads the memory on return
only within the buffers where the precondition holds (one that reads an
output buffer by a length the precondition equates with the buffer's). -/
theorem postOut_of_local_pre {A : Abi isa} (hA : ScrubAbi A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    (hl : ∀ vs m m₁ m₂ r, vs.length = (sig.words A.ptrBits).length →
      Curry.apply (sig.words A.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words A.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words A.ptrBits) post vs m m₂ r) :
    PostOut (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits) := by
  intro s u u' hs hp hm hr
  simp only [Sig.contract] at hs hp ⊢
  revert hs hp
  cases hargs : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => intro hs; exact hs.elim
  | some vals =>
    intro hs hp
    simp only at hs hp ⊢
    obtain ⟨-, hrd, hwr, -, -, -, hpre⟩ := hs
    have hpre' : Curry.apply (sig.words A.ptrBits) pre (vals s) (A.mem s) := by
      cases hal : A.alignsBufs
      · rw [hal] at hpre; exact hpre
      · rw [hal] at hpre; exact hpre.1
    rw [hA.ret, hA.mem, hA.mem] at hp ⊢
    rw [hA.mem] at hpre'
    rw [hr]
    refine hl (vals s) _ _ _ _ (by rw [hA.argsLen _ _ hargs s, List.length_map]) hpre' (fun b hb a ha => ?_) hp
    have hin : b.1 ∈ s.rd ++ s.wr := by
      cases hw : b.2
      · apply List.mem_append_left; apply hA.rdSub; rw [hrd]
        exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb),
          by simp [hw]⟩, rfl⟩
      · apply List.mem_append_right; rw [← hA.wr, hwr]
        exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb),
          hw⟩, rfl⟩
    exact (hm a ⟨b.1, hin, ha⟩).symm

end VG.X86.Scrub
