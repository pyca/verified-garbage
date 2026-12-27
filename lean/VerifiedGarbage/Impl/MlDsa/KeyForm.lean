module

public import VerifiedGarbage.Spec.MlDsa.MatrixKey

/-! # The keys that ML-DSA's functions take and prepare -/

@[expose] public section

namespace VG.Impl.MlDsa

open VG.Spec.MlDsa (Params)

/-- How a function takes its key. -/
inductive KeyForm
  /-- As its encoding alone. -/
  | encoded
  /-- As a matrix key (`Spec.MlDsa.MatrixKey`): the encoding, then the flag that says whether
  the key's rows, with the matrix `Â`, follow. -/
  | matrix
  deriving DecidableEq

/-- The words of working space of signing with a key of a form: with a matrix key, no room for `Â`. -/
def signWords (p : Params) : KeyForm → Nat
  | .encoded => Spec.MlDsa.scratchWords p
  | .matrix => Spec.MlDsa.matrixScratchWords p

/-- The words of working space of verification with a key of a form: with a matrix key, no room for the entries of `Â`
that it would sample. -/
def verifyWords (p : Params) : KeyForm → Nat
  | .encoded => Spec.MlDsa.verifyScratchWords p
  | .matrix => Spec.MlDsa.matrixVerifyScratchWords

/-- Which key is prepared: a verifying (public) key or a signing (private) key. -/
inductive KeyKind
  | verifying
  | signing
  deriving DecidableEq

/-- The length of the encoded key. -/
abbrev KeyKind.len (p : Params) : KeyKind → Nat
  | .verifying => p.pkLen
  | .signing => p.skLen

end VG.Impl.MlDsa
