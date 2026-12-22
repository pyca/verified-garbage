module

public import VerifiedGarbage.Proof.Framework.AArch64.CallsFramed
public import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Thash4
public import VerifiedGarbage.Impl.Frame.AArch64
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
permutation's frames, at most 48 bytes below the stack pointer) and the
cleanup of its callers (`verifiedScrubbedClearAll`,
`verifiedScrubbedOfFill`: no instruction writes PSTATE.DIT, nothing is
called indirectly, frames at most 32 bytes deep) need of its code. The functions above it
(`Impl/SlhDsa/AArch64/`) are proven once for any implementation; the
implementations are the elements of `Proof/Variants/SlhDsaThash4/AArch64.lean`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64

open VG VG.AArch64

/-- Restrict the output guarantee to calls with a given public length.
This lets verification use two lanes for F, even on implementations
that compute only one output for the longer inputs. -/
def thashAt (F : Thash4Fam) (n count len : Nat) : Contract isa :=
  { thash4Contract F n count with
    post := fun s t =>
      s.gpr .x2 = BitVec.ofNat 64 len → (thash4Contract F n count).post s t }

theorem verifiedAt {F : Thash4Fam} {n count : Nat} {code : Prog isa}
    (h : Verified AArch64.target code (thash4Contract F n count)) (len : Nat) :
    Verified AArch64.target code (thashAt F n count len) :=
  ⟨fun s hs => (h.1 s hs).imp fun _ ⟨t, e, a, post⟩ => ⟨t, e, a, fun _ => post⟩, h.2⟩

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
  depth : code.aarch64Depth ≤ 3
  /-- What a frame record in it, and in the functions that call it, needs of its code. -/
  plain : Impl.Frame.AArch64.plain code .rust true = true
  /-- `thash1` returns the first pair for F and at least lane 0
  for the other hashes. -/
  t1 : Prog isa
  t1_eq : φ = .shake → t1 = Impl.SlhDsa.AArch64.Thash4.thash4 n sha3 apple true
  /-- The narrow call supplies both outputs of its first pair for F. -/
  pair_verified : Verified AArch64.target t1 (thashAt (Thash4Fam.of φ) n 2 (2 * n + 32))
  t1_verified : Verified AArch64.target t1 (thash1Contract (Thash4Fam.of φ) n)
  t1_side : Scrub.sideAll (fun i => !i.writesDit) t1 = true
  t1_depth : t1.aarch64Depth ≤ 3
  t1_plain : Impl.Frame.AArch64.plain t1 .rust true = true
  /-- With the frame records `recordCalls` adds, they call functions only in frames that hold one. -/
  codeF : CallsFramed.Recordable code true 0 := by calls_framed
  t1F : CallsFramed.Recordable t1 true 0 := by calls_framed

attribute [instance] Thash4Impl.codeF Thash4Impl.t1F

instance {φ : Spec.SlhDsa.Family} {n : Nat} (v : Thash4Impl φ n) : CallsFramed.Plain v.code .rust true := ⟨v.plain⟩

instance {φ : Spec.SlhDsa.Family} {n : Nat} (v : Thash4Impl φ n) : CallsFramed.Plain v.t1 .rust true := ⟨v.t1_plain⟩

end VG.Proof.SlhDsa.AArch64
