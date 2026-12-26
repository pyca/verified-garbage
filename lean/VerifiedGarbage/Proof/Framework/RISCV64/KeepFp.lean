module

public import VerifiedGarbage.Proof.Framework.RISCV64.Inline
public import VerifiedGarbage.Proof.Framework.RISCV64.Exec
public import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Semantics

/-!
# Code that leaves `s0` alone

`s0` is the caller's frame pointer throughout code of which no instruction
writes it (`noFp`), so the invariants of its proof need not say so:
`WP.of_fp` adds it to what the proof shows, and `preservedButFp.of_fp` turns
what the proof shows of the other registers the calling convention preserves
into all of them.
-/

@[expose] public section

namespace VG.RISCV64

/-- An instruction neither writes `s0` nor saves a frame record. -/
def fpFree (i : Instr) : Bool := dstOf i != some .s0 && !(i matches .pushRa .s0)

/-- No instruction of `c`, or of the functions it calls, writes `s0` or
saves a frame record. -/
def noFp (c : Prog isa) : Bool := c.all fpFree

kernel_fn noFp

/-- `Code.all p` holds of every instruction. -/
private theorem all_instrs {I C : Type} {p : I → Bool} {c : Code I C} (h : c.all p = true) :
    ∀ i ∈ instrs c, p i = true := by
  induction c with
  | block is => simpa [Code.all, instrs, List.all_eq_true] using h
  | seq a b iha ihb | ite _ a b iha ihb =>
    simp only [Code.all, Bool.and_eq_true] at h
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    exacts [iha h.1 i hi, ihb h.2 i hi]
  | loop b _ ih => exact ih h
  | call _ b ih => exact ih h
  | frame x b y ih =>
    simp only [Code.all, Bool.and_eq_true] at h
    intro i hi
    simp only [instrs, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hi
    rcases hi with rfl | hi | rfl
    exacts [h.1.1, ih h.1.2 i hi, h.2]
  | icall x _ b n ihb ihn =>
    simp only [Code.all, Bool.and_eq_true] at h
    intro i hi
    simp only [instrs, List.mem_cons, List.mem_append] at hi
    rcases hi with (rfl | hi) | hi
    exacts [h.1.1, ihb h.1.2 i hi, ihn h.2 i hi]

theorem noFp_instrs' {c : Prog isa} (hc : noFp c = true) :
    ∀ i ∈ instrs c, dstOf i ≠ some .s0 ∧ (i matches .pushRa .s0) = false :=
  fun i hi => by
    have := all_instrs hc i hi
    simp only [fpFree, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at this
    exact this

theorem noFp_instrs {c : Prog isa} (hc : noFp c = true) : ∀ i ∈ instrs c, dstOf i ≠ some .s0 :=
  fun i hi => (noFp_instrs' hc i hi).1

theorem Exec.fp {c : Prog isa} (hc : noFp c = true) {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    s'.gpr .s0 = s.gpr .s0 :=
  Exec.gpr (noFp_instrs hc) h (.inr (by decide))

/-- What code that never writes `s0` leaves may be shown from `s0` being as it was. -/
theorem WP.of_fp {c : Prog isa} (hc : noFp c = true) {s : State} {Q : State → Prop}
    (h : WP isa c s fun s' => s'.gpr .s0 = s.gpr .s0 → Q s') : WP isa c s Q :=
  let ⟨t, s', e, q⟩ := h
  ⟨t, s', e, q (Exec.fp hc e)⟩

/-- The registers the calling convention preserves but `s0` kept. -/
def preservedButFp (s s' : State) : Prop := ∀ r ∈ preserved, r ≠ .s0 → s'.gpr r = s.gpr r

theorem preservedButFp.of_fp {s s' : State} (h : preservedButFp s s') (hfp : s'.gpr .s0 = s.gpr .s0) :
    ∀ r ∈ preserved, s'.gpr r = s.gpr r := fun r hr => by
  by_cases e : r = .s0
  · rw [e, hfp]
  · exact h r hr e

/-- `abiPreserved` but for `s0`. -/
def abiButFp (s s' : State) : Prop := preservedButFp s s' ∧ s'.sp = s.sp ∧ s'.gpr .ra = s.gpr .ra

theorem abiButFp.of_fp {s s' : State} (h : abiButFp s s') (hfp : s'.gpr .s0 = s.gpr .s0) :
    abiPreserved s s' :=
  ⟨h.1.of_fp hfp, h.2⟩

/-- An instruction that does not write `s0` keeps the frame pointer, in a
block or as the push or pop of a frame. -/
theorem keepsFp_of {i : Instr} (hi : dstOf i ≠ some .s0) : isa.KeepsFp i where
  exec _ _ h := exec_gpr hi h
  push _ _ h := by obtain ⟨_, _, -, -, hg, -⟩ := push_eq h; exact hg _ hi
  pop _ _ _ h := (pop_eq h).2.2.2.1 _ hi (dst2Of_ne (by decide))

/-- Code of which no instruction writes `s0` keeps the frame pointer, the
caller's, at every instruction and on return. -/
theorem fpSafe_of_noFp {c : Prog isa} {k : Contract isa} (h : noFp c = true) : FpSafe isa c k where
  sets := Code.fpSafe_of_instrs fun i hi => by
    obtain ⟨h1, h3⟩ := noFp_instrs' h i hi
    refine ⟨keepsFp_of h1, ?_⟩
    cases i with
    | pushRa r => revert h3; split <;> simp_all
    | popRa r =>
      simp only [dstOf, ne_eq, Option.some.injEq] at h1
      show (match Instr.popRa r with | .pushRa .s0 | .popRa .s0 => true | _ => false) = false
      split <;> simp_all
    | _ => rfl
  kept _ _ _ _ e := Exec.fp h e

end VG.RISCV64
