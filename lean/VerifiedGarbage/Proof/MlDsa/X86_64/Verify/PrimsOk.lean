module

public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
public import VerifiedGarbage.Proof.MlDsa.W1Contract
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Entry
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Rej8
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Sha3.X86_64.Round
public import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad
public import VerifiedGarbage.Proof.MlKem.X86_64.KCall

/-!
# ML-DSA verification on x86-64: what the proofs need of the primitives

`PrimsOk P`: each primitive of `P` is correct and constant time under its
shared contract with at most 16 bytes of stack (`CalleeOk`, from its
`Verified` proof by `CalleeOk.of_verified`; 24 for `vg_mldsa_rej_ntt_poly8` and
`vg_mldsa_rej_ntt_poly7_absorb`, whose contract is `RejhOk`'s),
never writes the stack pointer, calls at most three deep and never loads
MXCSR, and its sponge functions are verified against their contracts
(`KeccakOk`): those over any implementation of Keccak-f[1600]
(`KeccakOk.of_permutation`), or calls of them through a selector. The proofs of `vg_mldsa*_verify` hold for any
such `P`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify

open VG.Proof.MlDsa.Arith.Representation
variable {mont : Bool}

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Spec.MlDsa

/-- The sponge functions of `P` are verified against their contracts, and never
load MXCSR or write `rsp` (`Proof.MlKem.X86_64.SpongeOk`). -/
abbrev KeccakOk (P : Prims) : Prop := Proof.MlKem.X86_64.SpongeOk P.absorb P.pad P.squeeze

/-- The sponge functions over an implementation of Keccak-f[1600]. -/
theorem KeccakOk.of_permutation {P : Prims} (Q : Proof.Sha3.X86_64.Permutation)
    (ha : P.absorb = Impl.Sha3.X86_64.Stream.absorbWith Q.callee) (hp : P.pad = Impl.Sha3.X86_64.Stream.padWith Q.callee)
    (hs : P.squeeze = Impl.Sha3.X86_64.Stream.squeezeWith Q.callee) : KeccakOk P := by
  rw [KeccakOk, ha, hp, hs]; exact Proof.MlKem.X86_64.SpongeOk.of_permutation Q

/-- `rejNTT8Contract`, and that the result is whether each seed has 256 coefficients in its
first 1008 bytes of output (`Rej8.rej8Res`): so a function of the seeds alone. -/
def rej8K : Contract isa :=
  { rejNTT8Contract X86_64.abi 24 with
    post := fun s s' => (rejNTT8Contract X86_64.abi 24).post s s' ∧
      (s'.gpr .rax).setWidth 32 = Rej8.rej8Res s.mem (s.gpr .rdi) }

/-- Implementations of the primitives, correct and constant time. -/
structure PrimsOk (P : Prims) : Prop where
  ntt : CalleeOk P.ntt (Arith.Representation.nttContract P.montgomery X86_64.abi 16)
  invNtt : CalleeOk P.invNtt (inverseContract P.montgomery X86_64.abi 16)
  dot : ∀ c, c = 5 ∨ c = 6 ∨ c = 8 → CalleeOk (P.dot c) (dotContract c P.montgomery X86_64.abi 16)
  sub : CalleeOk P.sub (subContract X86_64.abi 16)
  ball : CalleeOk P.ball (sampleInBallContract X86_64.abi 16)
  useHintPack : CalleeOk P.useHintPack (w1HintContract X86_64.abi 16)
  bitUnpack : CalleeOk P.bitUnpack (bitUnpackContract X86_64.abi 16)
  unpackT1 : CalleeOk P.unpackT1 (unpackT1Contract X86_64.abi 16)
  hintUnpack : CalleeOk P.hintUnpack (hintBitUnpackContract X86_64.abi 16)
  normLt : CalleeOk P.normLt (normLtContract X86_64.abi 16)
  rej8 : CalleeOk P.rej8 (rejNTT8Contract X86_64.abi 24)
  rej8Ret : RetPub (rejNTT8Contract X86_64.abi 24) P.rej8
  rej8Val : ∀ s, rej8K.pre s → ∃ t s', Exec isa P.rej8 s t s' ∧ abiPreserved s s' ∧ rej8K.post s s'
  rej7 : RejhOk .eight P.rej7
  keccak : KeccakOk P

/-- What holds of `vg_mldsa_dot5`, `6` and `8` holds of `P.dot c` for any `c`. -/
theorem dot_any {P : Prims} {q : Prog isa → Prop} (h : ∀ c, c = 5 ∨ c = 6 ∨ c = 8 → q (P.dot c)) (c : Nat) :
    q (P.dot c) := by
  by_cases h₅ : c = 5
  · exact h c (.inl h₅)
  by_cases h₆ : c = 6
  · exact h c (.inr (.inl h₆))
  have e : P.dot c = P.dot8 := by unfold Prims.dot; rw [ite_eq_right h₅, ite_eq_right h₆]
  rw [e]; exact h 8 (.inr (.inr rfl))

end VG.Proof.MlDsa.X86_64.Verify
