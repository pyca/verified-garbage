module

public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86_64.Recorded

/-!
# A function with its cleanup, in a frame with a record, whose callees save records too (x86-64)

`framedRec_scrubKs`: `framed_scrubKs` with frame records added to the
functions it calls that call others (`recordCalls d`), so that a profiler
that follows `rbp` from any function it calls finds each caller. Each of the
`d` levels of records adds 8 bytes of stack to the contract.
-/

@[expose] public section

namespace VG.X86_64.Scrub

open VG.Impl.Scrub.X86_64 VG.Impl.Frame.X86_64

/-- The cleanup writes `rbp` nowhere the code does not. -/
theorem scrubKs_fp {lm : Nat} {v : VecLevel} {rb n : Nat} {ks : List Nat} {c : Prog isa}
    (h : noFp c = true) : noFp (scrubKs v rb n ks c (lm := lm)) = true :=
  kSeq_fp _ <| scrubWith_fp v rb _ _ _ _ _
    (fun q hq => by unfold psOf at hq; split at hq <;> simp_all [scratchRegs])
    (fun q hq => by
      unfold gsAll at hq; split at hq
      · exact hq
      · exact List.mem_of_mem_erase hq) h

/-- `noFp` of code with its implementations filled in (`Fill`), from what
`fill_facts` takes. -/
theorem fill_fp {ks k : Nat} {n : String → Nat} {a b : Prog isa} {stack : Nat} (hf : Fill k n a b)
    (ha : stubSide a ks n stack [] = true) (hk : ks ≤ k := by omega) : noFp b = true := by
  simp only [stubSide, lvAll_eq, Bool.and_eq_true] at ha
  have hI := (Code.allInstrs_eq _ b).symm.trans (hf.side (side_mono hk ha.1.2))
  exact noFp_of_instrs fun i hi => by
    have := List.all_eq_true.mp hI i hi
    simp only [Bool.and_eq_true] at this
    simpa using this.2

/-- `framed_scrubKs`, with a frame record in each function the code calls
that calls another and is `plain`, `d` levels deep (`recordCalls`): with
`8 * d` more bytes of stack. `K` is the contract at each size of stack, whose
precondition and postcondition read only the function's buffers. -/
theorem framedRec_scrubKs {A : Abi isa} {sig : Sig} {Kf : Nat → Contract isa} {stack : Nat}
    {lm : Nat} {v : VecLevel} {n : Nat} {ks : List Nat} {c C : Prog isa} (d : Nat) (skip : List String)
    (hl : LocalContract A sig Kf)
    (h : VerifiedScrubbed target C (Kf stack) (sig.retBits A.ptrBits))
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ n) (hn : n ≤ stack)
    (hi : (UpperLock.inames c).isEmpty = true) (hfp : noFp c = true)
    (hsat : ∃ s, (Kf (stack + 8 * d + 16)).pre s)
    (hC : C = scrubKs v (sig.retBits A.ptrBits) n ks c (lm := lm) := by rfl)
    (hA : RecAbi A := by exact RecAbi.abi)
    (hF : FrameAbi A := by
      first | exact FrameAbi.plain | exact FrameAbi.consts _ | exact FrameAbi.of _ _ (by decide) _)
    (hk : (sig.words A.ptrBits).length ≤ 6 := by decide) (h64 : stack + 8 * d + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (framed (recordCalls d C skip)) (Kf (stack + 8 * d + 16)) (sig.retBits A.ptrBits) := by
  subst hC
  obtain ⟨hdep, hin⟩ := scrubKs_depth (v := v) (rb := sig.retBits A.ptrBits) (ks := ks) (lm := lm) hd
  exact recordedFramed (stack := stack) (d := d) (skip := skip)
    hA hF hl h (SpSafe.of_all (scrubKs_spSafe hsp)) (scrubKs_fp hfp) (Nat.le_trans hdep hn)
    (fun _ _ _ f hf => absurd (List.isEmpty_iff.mp hi ▸ (hin ▸ hf)) List.not_mem_nil) hk hsat h64

/-- `SpSafe` as `Code.all`, as registrations state it. -/
theorem all_of_spSafe : ∀ {c : Prog isa}, SpSafe c → c.all (fun i => !isa.writesSp i) = true
  | .block is, h => List.all_eq_true.mpr fun i hi => by rw [h i hi]; rfl
  | .seq a b, h => by
    simp only [Code.all, Bool.and_eq_true]
    exact ⟨all_of_spSafe fun i hi => h i (List.mem_append_left _ hi),
      all_of_spSafe fun i hi => h i (List.mem_append_right _ hi)⟩
  | .ite _ t e, h => by
    simp only [Code.all, Bool.and_eq_true]
    exact ⟨all_of_spSafe fun i hi => h i (List.mem_append_left _ hi),
      all_of_spSafe fun i hi => h i (List.mem_append_right _ hi)⟩
  | .loop b _, h => by simp only [Code.all]; exact all_of_spSafe h
  | .call _ b, h => by simp only [Code.all]; exact all_of_spSafe h
  | .frame i b j, h => by
    have hb := all_of_spSafe (c := b) fun x hx => h x (by simp [instrs, hx])
    show ((!isa.writesSp i) && b.all (fun i => !isa.writesSp i) && !isa.writesSp j) = true
    rw [h i (by simp [instrs]), h j (by simp [instrs]), hb]; rfl
  | .icall i _ b n, h => by
    have hb := all_of_spSafe (c := b) fun x hx => h x (by simp [instrs, hx])
    have hn := all_of_spSafe (c := n) fun x hx => h x (by simp [instrs, hx])
    show ((!isa.writesSp i) && b.all (fun i => !isa.writesSp i) && n.all (fun i => !isa.writesSp i)) = true
    rw [h i (by simp [instrs]), hb, hn]; rfl

/-- `framed (recordCalls d C)` writes the stack pointer only as its frames'
pushes and pops do. -/
theorem framedRec_spSafe {c : Prog isa} {d : Nat} {skip : List String}
    (h : c.all (fun i => !isa.writesSp i) = true) :
    (framed (recordCalls d c skip)).all (fun i => !isa.writesSp i) = true :=
  framed_spSafe (all_of_spSafe ((recordCalls_recs skip d c).spSafe (SpSafe.of_all h)))

end VG.X86_64.Scrub
