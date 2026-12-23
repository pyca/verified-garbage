module

public import VerifiedGarbage.Proof.X448.X86_64.SqnMul
public import VerifiedGarbage.Proof.X448.Invert
import VerifiedGarbage.Proof.Ed448.Root

/-!
# X448 on x86-64: the inversion

`invertCall`, inlined (`Code.inline`, which `CallInline.lean` relates to the
calls), keeps the registers but `clob` and `rbx` and the memory outside
`[832, 1648)`, and slot 21 ends as `invert` of slot 2.
-/

@[expose] public section

namespace VG.Proof.X448.X86_64

open VG VG.X86_64 VG.Impl.X448.X86_64 VG.Proof.X448

/-- What an inversion keeps and computes. -/
def InvPost (base : Addr) (s s' : State) : Prop :=
  (∀ r, r ∉ clob → r ≠ .rbx → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
    Outside base 832 816 s.mem s'.mem ∧ E s'.mem base 21 = VG.Proof.X448.invert (E s.mem base 2)

theorem powEnv_inv (e : Env) : powEnv 2 (invChain 2) e 21 = VG.Proof.X448.invert (e 2) := by
  rw [← VG.Proof.Ed448.invert_rootPow]
  simp only [↓reduceIte, powEnv, invChain, rootChain, List.cons_append, List.nil_append,
    stepsEnv, opStep, Fun.update_apply]
  rfl

theorem invertCall_post {fld : Field} (hf : FieldOk fld) (hx : SqrKeepsX fld) (name : String) {keep : List Nat}
    (hk : ∀ d ∈ keep, d + 8 ≤ 832 ∨ (1648 ≤ d ∧ d + 8 ≤ 8192)) {s : State} {base : Addr} (hs : Scr s base) :
    WP isa (invertCall fld name keep).inline s (InvPost base s) :=
  WP.mono (powCall_ok hf hx name 2 (invChain 2) (invChain_stepOk 2) keep
    (fun d hd => by rcases hk d hd with h | h <;> omega) hs) fun _ ⟨k, e⟩ =>
    ⟨k.gpr, k.rd, k.wr, k.mem.mono (by decide) (by decide), by rw [e, powEnv_inv]⟩

end VG.Proof.X448.X86_64
