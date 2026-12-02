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

def seedInputArgs (j : Nat) : List Instr :=
  [.ldrSp .x1 8, .ldrSp .x2 24, .ldrSp .x0 16, .addImm .x .x0 .x0 j]

def hashCopyArgs (len count j : Nat) : List Instr :=
  [.ldrSp .x12 sScr, .addImm .x .x12 .x12 oDig,
   .ldrSp .x2 32, .addImm .x .x2 .x2 ((count - j) * len), movi .x9 len]

def pSeedHash (H : Hash) (len j : Nat) (via : Bool := false) (a : Nat := 0) : Prog isa :=
  .seq (.block (seedInputArgs j)) (.seq (seedAddCall len) (hashAt H via a))

def pHashOne (H : Hash) (len count j : Nat) (via : Bool := false) (a : Nat := 0) : Prog isa :=
  .seq (pSeedHash H len j via a) (.seq (.block (hashCopyArgs len count j)) Random.copyRest)

def pHashPrefix (H : Hash) (len count : Nat) : (k : Nat) → (via : Bool := false) → (a : Nat := 0) → Prog isa
  | 0, _, _ => .block []
  | k + 1, via, a => .seq (pHashPrefix H len count k via a) (pHashOne H len count k via a)

def pHashes (H : Hash) (len count : Nat) (via : Bool := false) (a : Nat := 0) : Prog isa :=
  pHashPrefix H len count (count + 1) via a

end VG.Impl.Dsa.AArch64.Generation
