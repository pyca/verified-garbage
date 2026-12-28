module

public import VerifiedGarbage.Impl.MlKem.X86.Basic
public import VerifiedGarbage.Proof.Framework.X86.CallWith
public import VerifiedGarbage.Proof.Framework.X86.KeepFp

/-!
# SLH-DSA on x86 (32-bit): code that writes `esp` only by frames and calls

`NoSp` of code built from pieces: sequences, branches, loops, a function's
frame (`leaf`) and calls in a frame of their arguments (`callWith`), each
from that of its parts, so that the code of a callee is never evaluated
again in its callers'. Straight-line code is checked by evaluation
(`NoSp.of_all`). `noFp`, that no instruction writes `ebp`, composes the same
way (`noFp_seq`, `Fp.leaf`, `Fp.callWith`, …).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86

open VG VG.X86

theorem NoSp.seq {a b : Prog isa} (ha : NoSp a) (hb : NoSp b) : NoSp (.seq a b) := fun i hi => by
  simp only [VG.instrs, List.mem_append] at hi
  rcases hi with h | h
  exacts [ha i h, hb i h]

theorem NoSp.ite {cnd : Cond} {a b : Prog isa} (ha : NoSp a) (hb : NoSp b) : NoSp (.ite cnd a b) :=
  fun i hi => by
    simp only [VG.instrs, List.mem_append] at hi
    rcases hi with h | h
    exacts [ha i h, hb i h]

theorem NoSp.loop {b : Prog isa} {cnd : Cond} (hb : NoSp b) : NoSp (.loop b cnd) := hb

/-- A function's frame around its body (`leaf`). -/
theorem NoSp.leaf {b : Prog isa} (hb : NoSp b) : NoSp (Impl.MlKem.X86.leaf b) := fun i hi => by
  simp only [Impl.MlKem.X86.leaf, Impl.MlKem.X86.restore, VG.instrs, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | hi | rfl | rfl | rfl) | rfl
  · rfl
  · exact hb i hi
  all_goals rfl

/-- A call in a frame of its arguments. -/
theorem NoSp.callWith {rs : List Reg} {nm : String} {c : Prog isa} (hc : NoSp c) :
    NoSp (Impl.MlKem.X86.callWith rs nm c) := fun i hi => by
  simp only [Impl.MlKem.X86.callWith, VG.instrs, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false] at hi
  rcases hi with (rfl | hi) | rfl
  · rfl
  · exact hc i hi
  · rfl

/-- A function's frame writes `ebp` only if its body does. -/
theorem Fp.leaf {b : Prog isa} (hb : noFp b = true) : noFp (Impl.MlKem.X86.leaf b) = true :=
  noFp_frame rfl (noFp_seq hb rfl) rfl

/-- A call writes `ebp` only if its callee does. -/
theorem Fp.callWith {rs : List Reg} {nm : String} {c : Prog isa} (hc : noFp c = true) :
    noFp (Impl.MlKem.X86.callWith rs nm c) = true :=
  noFp_frame rfl (noFp_call hc) rfl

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

end VG.Proof.SlhDsa.X86
