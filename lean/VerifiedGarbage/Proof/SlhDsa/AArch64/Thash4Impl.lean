module

public import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Thash4
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubSide
public import VerifiedGarbage.Proof.Framework.AArch64.Depth

/-!
# SLH-DSA on AArch64: an implementation of `thash4`

What the code above `thash4` needs of an implementation of it, of a family
of parameter sets, for outputs of `n` bytes: the suffix of the names of the functions emitted with it (its
hash implementation's: `""`, `"_sha3"` or `"_sha3_apple"`), whether it
uses FEAT_SHA3 (which also chooses the single-state Keccak of the sponge
functions, `Shake.keccakOf`), its code, which for SHAKE is `Thash4.thash4 n sha3 apple`, its
proof against `thash4Contract`, and what a call of it (`callVD`: its
permutation's frames, at most 32 bytes below the stack pointer) and the
cleanup of its callers (`verifiedScrubbedClearAll`,
`verifiedScrubbedOfFill`: no instruction writes PSTATE.DIT, nothing is
called indirectly, frames at most 32 bytes deep) need of its code. The functions above it
(`Impl/SlhDsa/AArch64/`) are proven once for any implementation; the
implementations are the elements of `Proof/Variants/SlhDsaThash4/AArch64.lean`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64

open VG VG.AArch64

/-- An implementation of `thash4` of the family `φ` for outputs of `n`
bytes. For SHAKE, its code is `Thash4.thash4 n sha3 apple` (`code_eq`), and
`sha3` also chooses the sponge functions' Keccak. -/
structure Thash4Impl (φ : Spec.SlhDsa.Family) (n : Nat) where
  sfx : String
  sha3 : Bool
  /-- Use the all-SHA3 two-state loop on Apple cores. -/
  apple : Bool := false
  code : Prog isa
  code_eq : φ = .shake → code = Impl.SlhDsa.AArch64.Thash4.thash4 n sha3 apple
  verified : Verified AArch64.target code (thash4Contract (Thash4Fam.of φ) n)
  /-- What the cleanup of a function that calls it needs of its code. -/
  side : Scrub.sideAll (fun i => !i.writesDit) code = true
  depth : code.aarch64Depth ≤ 2
  /-- `thash1`: lane 0 alone, for the hashes whose other lanes no one reads;
  for SHAKE, the first pair. -/
  t1 : Prog isa
  t1_eq : φ = .shake → t1 = Impl.SlhDsa.AArch64.Thash4.thash4 n sha3 apple true
  /-- SHAKE supplies both outputs of its first pair. -/
  pair_verified : φ = .shake → Verified AArch64.target t1 (thash4Contract (Thash4Fam.of φ) n 2)
  t1_verified : Verified AArch64.target t1 (thash1Contract (Thash4Fam.of φ) n)
  t1_side : Scrub.sideAll (fun i => !i.writesDit) t1 = true
  t1_depth : t1.aarch64Depth ≤ 2

end VG.Proof.SlhDsa.AArch64
