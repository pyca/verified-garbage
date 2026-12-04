module

public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Entry
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Sha3.X86_64.Round

/-!
# ML-DSA verification on x86-64: what the proofs need of the primitives

`PrimsOk P`: each primitive of `P` is correct and constant time under its
shared contract with at most 16 bytes of stack (`CalleeOk`, from its
`Verified` proof by `CalleeOk.of_verified`; 24 for `vg_mldsa_rej_ntt_poly4`),
never writes the stack pointer, calls at most three deep and never loads
MXCSR. The proofs of `vg_mldsa*_verify` hold for any such `P`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify

open VG.Proof.MlDsa.Arith.Representation
variable {mont : Bool}

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Spec.MlDsa

/-- Implementations of the primitives, correct and constant time. -/
structure PrimsOk (P : Prims) : Prop where
  ntt : CalleeOk P.ntt (nttContract X86_64.abi 16)
  invNtt : CalleeOk P.invNtt (inverseContract P.montgomery X86_64.abi 16)
  mul : CalleeOk P.mul (productContract P.montgomery X86_64.abi 16)
  dot : ∀ c, c = 4 ∨ c = 5 ∨ c = 7 → CalleeOk (P.dot c) (dotContract c P.montgomery X86_64.abi 16)
  sub : CalleeOk P.sub (subContract X86_64.abi 16)
  rejNtt : CalleeOk P.rejNtt (rejNTTContract X86_64.abi 16)
  ball : CalleeOk P.ball (sampleInBallContract X86_64.abi 16)
  useHint : CalleeOk P.useHint (useHintContract X86_64.abi 16)
  simpleBitPack : CalleeOk P.simpleBitPack (simpleBitPackContract X86_64.abi 16)
  bitUnpack : CalleeOk P.bitUnpack (bitUnpackContract X86_64.abi 16)
  unpackT1 : CalleeOk P.unpackT1 (unpackT1Contract X86_64.abi 16)
  hintUnpack : CalleeOk P.hintUnpack (hintBitUnpackContract X86_64.abi 16)
  normLt : CalleeOk P.normLt (normLtContract X86_64.abi 16)
  rej4 : CalleeOk P.rej4 (rejNTT4Contract X86_64.abi 24)

/-- What holds of `vg_mldsa_dot4`, `5` and `7` holds of `P.dot c` for any `c`. -/
theorem dot_any {P : Prims} {q : Prog isa → Prop} (h : ∀ c, c = 4 ∨ c = 5 ∨ c = 7 → q (P.dot c)) (c : Nat) :
    q (P.dot c) := by
  by_cases h₄ : c = 4
  · exact h c (.inl h₄)
  by_cases h₅ : c = 5
  · exact h c (.inr (.inl h₅))
  have e : P.dot c = P.dot7 := by unfold Prims.dot; rw [ite_eq_right h₄, ite_eq_right h₅]
  rw [e]; exact h 7 (.inr (.inr rfl))

end VG.Proof.MlDsa.X86_64.Verify
