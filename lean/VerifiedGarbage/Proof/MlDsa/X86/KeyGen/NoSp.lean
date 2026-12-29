module
public import VerifiedGarbage.Impl.MlDsa.X86.KeyGen.Call
public import VerifiedGarbage.Proof.Framework.X86.Call
public import VerifiedGarbage.Proof.Framework.X86.KeepFp
import VerifiedGarbage.Proof.Framework.Contract


/-!
# ML-DSA on x86 (32-bit): code that writes `esp` only by frames and calls

`NoSp` of code built from pieces, for any code of the primitives it calls:
sequences (`NoSp.seq`, `NoSp.seqR`), calls with their arguments
(`NoSp.callP`, `NoSp.callPR`) and a function's frame (`NoSp.leaf`). Code that
calls no primitive is checked by evaluation (`NoSp.of_all`). A function's
registration takes `Artifact.spSafe` from it (`NoSp.spSafe`). `noFp`, that
no instruction writes `ebp`, composes the same way (`Fp.seqR`, `Fp.callP`, …).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.KeyGen

open VG VG.X86
open VG.Impl.MlDsa.X86.KeyGen (Arg argRegs setArgs argRs callP callPR seqR)

theorem NoSp.seq {a b : Prog isa} (ha : NoSp a) (hb : NoSp b) : NoSp (.seq a b) := fun i hi => by
  simp only [VG.instrs, List.mem_append] at hi
  rcases hi with h | h
  exacts [ha i h, hb i h]

/-- `Artifact.spSafe` of code that never writes `esp`: what the proofs show of
the code by composition, its registration takes without evaluating the code. -/
theorem NoSp.spSafe {c : Prog isa} (h : NoSp c) : c.all (fun i => !isa.writesSp i) = true := by
  refine Code.all_of_allInstrs ?_
  rw [Code.allInstrs_eq, List.all_eq_true]
  intro i hi
  have hd : Taint.dst i ≠ some .esp := Taint.dst_ne_of_clobbers (h i hi)
  have he : i.dst = Taint.dst i := by cases i <;> rfl
  show (!(i.dst == some Reg.esp)) = true
  rw [he, Bool.not_eq_true', beq_eq_false_iff_ne]
  exact hd

/-- A function's frame around its body (`leaf`). -/
theorem NoSp.leaf {b : Prog isa} (hb : NoSp b) : NoSp (Impl.MlKem.X86.leaf b) := fun i hi => by
  simp only [Impl.MlKem.X86.leaf, Impl.MlKem.X86.restore, VG.instrs, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | hi | rfl | rfl | rfl) | rfl
  · rfl
  · exact hb i hi
  all_goals rfl

theorem NoSp.seqR {f : Nat → Prog isa} (h : ∀ k, NoSp (f k)) : ∀ a n, NoSp (seqR f a n)
  | _, 0 => fun i hi => by simp [Impl.MlDsa.X86.KeyGen.seqR, VG.instrs] at hi
  | a, n + 1 => NoSp.seq (h a) (NoSp.seqR h (a + 1) n)

theorem setArgs_nosp (sc : Nat) : ∀ (rs : List Reg) (as : List Arg), (∀ r ∈ rs, r ≠ .esp) →
    ∀ i ∈ setArgs sc rs as, Taint.clobbers i .esp = false
  | [], _, _, _, hi => by simp [setArgs] at hi
  | _ :: _, [], _, _, hi => by simp [setArgs] at hi
  | r :: rs, a :: as, hr, i, hi => by
    simp only [setArgs, List.mem_append] at hi
    rcases hi with hi | hi
    · have hr0 := hr r (List.mem_cons_self ..)
      cases a with
      | buf b =>
        simp only [Impl.MlDsa.X86.KeyGen.Arg.set, Impl.MlKem.X86.ptrTo] at hi
        split at hi <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;>
          rcases hi with rfl | rfl <;> simp [Taint.clobbers, Taint.dst, hr0]
      | imm v =>
        simp only [Impl.MlDsa.X86.KeyGen.Arg.set, List.mem_singleton] at hi
        subst hi; simp [Taint.clobbers, Taint.dst, hr0]
    · exact setArgs_nosp sc rs as (fun r' h => hr r' (List.mem_cons_of_mem _ h)) i hi

theorem NoSp.callP {sc : Nat} {nm : String} {c : Prog isa} {as : List Arg} (hc : NoSp c) :
    NoSp (callP sc nm c as) := by
  refine NoSp.seq (fun i hi => setArgs_nosp sc argRegs as (by decide) i hi) fun i hi => ?_
  simp only [Impl.MlKem.X86.callWith, VG.instrs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | hi) | rfl
  · rfl
  · exact hc i hi
  · rfl

theorem NoSp.callPR {sc : Nat} {nm : String} {c : Prog isa} {as : List Arg} (hc : NoSp c) :
    NoSp (callPR sc nm c as) := by
  refine NoSp.seq (fun i hi => setArgs_nosp sc argRegs as (by decide) i hi) fun i hi => ?_
  simp only [Impl.MlKem.X86.callRet, VG.instrs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | hi) | rfl
  · rfl
  · exact hc i hi
  · rfl

/-! ## `ebp` -/

theorem setArgs_fp (sc : Nat) : ∀ (rs : List Reg) (as : List Arg), (∀ r ∈ rs, r ≠ .ebp) →
    ∀ i ∈ setArgs sc rs as, Taint.clobbers i .ebp = false
  | [], _, _, _, hi => by simp [setArgs] at hi
  | _ :: _, [], _, _, hi => by simp [setArgs] at hi
  | r :: rs, a :: as, hr, i, hi => by
    simp only [setArgs, List.mem_append] at hi
    rcases hi with hi | hi
    · have hr0 := hr r (List.mem_cons_self ..)
      cases a with
      | buf b =>
        simp only [Impl.MlDsa.X86.KeyGen.Arg.set, Impl.MlKem.X86.ptrTo] at hi
        split at hi <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;>
          rcases hi with rfl | rfl <;> simp [Taint.clobbers, Taint.dst, hr0]
      | imm v =>
        simp only [Impl.MlDsa.X86.KeyGen.Arg.set, List.mem_singleton] at hi
        subst hi; simp [Taint.clobbers, Taint.dst, hr0]
    · exact setArgs_fp sc rs as (fun r' h => hr r' (List.mem_cons_of_mem _ h)) i hi

theorem setArgs_noFp (sc : Nat) (as : List Arg) : noFp (.block (setArgs sc argRegs as)) = true := by
  refine noFp_block (List.all_eq_true.mpr fun i hi => ?_)
  rw [setArgs_fp sc argRegs as (by decide) i hi]; rfl

/-- A call writes `ebp` only if its callee does. -/
theorem Fp.callWith {rs : List Reg} {n : String} {c : Prog isa} (h : noFp c = true) :
    noFp (Impl.MlKem.X86.callWith rs n c) = true :=
  noFp_frame rfl (noFp_call h) rfl

theorem Fp.callRet {rs : List Reg} {n : String} {c : Prog isa} (h : noFp c = true) :
    noFp (Impl.MlKem.X86.callRet rs n c) = true :=
  noFp_frame rfl (noFp_call h) rfl

theorem Fp.seqR {f : Nat → Prog isa} (h : ∀ k, noFp (f k) = true) : ∀ a n, noFp (seqR f a n) = true
  | _, 0 => rfl
  | a, n + 1 => noFp_seq (h a) (Fp.seqR h (a + 1) n)

theorem Fp.callP {sc : Nat} {nm : String} {c : Prog isa} {as : List Arg} (hc : noFp c = true) :
    noFp (callP sc nm c as) = true :=
  noFp_seq (setArgs_noFp sc as) (Fp.callWith hc)

theorem Fp.callPR {sc : Nat} {nm : String} {c : Prog isa} {as : List Arg} (hc : noFp c = true) :
    noFp (callPR sc nm c as) = true :=
  noFp_seq (setArgs_noFp sc as) (Fp.callRet hc)

end VG.Proof.MlDsa.X86.KeyGen
