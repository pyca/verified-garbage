module

public import VerifiedGarbage.Impl.Dsa.AArch64.Generation.Hash
public import VerifiedGarbage.Impl.Dsa.AArch64.Generation.SeedAdd
public import VerifiedGarbage.Impl.Dsa.AArch64.Random
public import VerifiedGarbage.Impl.RsaOaep.AArch64

/-! Wrapped-seed hash contributions in descending contribution order. -/
@[expose] public section
namespace VG.Impl.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Impl.Bignum.AArch64 VG.Impl.RsaOaep.AArch64
open VG.Impl.Pbkdf2.Md.AArch64 (Hash)

/-- The seed, the wrapped seed's place and `offset + x19`. -/
def seedInputArgs : List Instr :=
  [.ldrSp .x1 8, .ldrSp .x2 24, .ldrSp .x0 16, .add .x .x0 .x0 .x19]

/-- The digest, and its place `(count - x19) * len` octets into the contributions. -/
def hashCopyArgs (len count : Nat) : List Instr :=
  [.ldrSp .x12 sScr, .addImm .x .x12 .x12 oDig, .ldrSp .x2 32, movi .x9 len,
   movi .x10 count, .sub .x .x10 .x10 .x19, .mul .x .x10 .x10 .x9, .add .x .x2 .x2 .x10]

def pSeedHash (H : Hash) (len : Nat) (via : Bool := false) (a : Nat := 0) : Prog isa :=
  .seq (.block seedInputArgs) (.seq (seedAddCall len) (hashAt H via a))

/-- The contribution `x19`. -/
def pHashOne (H : Hash) (len count : Nat) (via : Bool := false) (a : Nat := 0) : Prog isa :=
  .seq (pSeedHash H len via a) (.seq (.block (hashCopyArgs len count)) Random.copyRest)

/-- The next contribution, and `x9` zero after the last. -/
def pHashNext (count : Nat) : List Instr := [.addImm .x .x19 .x19 1, .subImm .x .x9 .x19 (count + 1)]

/-- The contributions 0 to `count`, counted by `x19`, which the entry saves and the hash keeps. -/
def pHashes (H : Hash) (len count : Nat) (via : Bool := false) (a : Nat := 0) : Prog isa :=
  .seq (.block [movi .x19 0])
    (.loop (.seq (pHashOne H len count via a) (.block (pHashNext count))) (.nonzero .x .x9))

end VG.Impl.Dsa.AArch64.Generation
