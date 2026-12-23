module

public import VerifiedGarbage.Impl.MlDsa.X86.Sign.Sign
public import VerifiedGarbage.Impl.MlDsa.X86.KeyGen.Call
public import VerifiedGarbage.Impl.MlDsa.X86.Verify.Entry
public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Spec.MlDsa.MatrixKey

/-!
# ML-DSA on x86 (32-bit): `vg_mldsa{44,65,87}_sign` and `vg_mldsa{44,65,87}_sign_prepared_matrix`

Both are leaves that call the signing code they share, `vg_mldsa*_sign_core`
(`Sign.sign`, named `n`, with the code `f`), with their own arguments
`sk, mu, rnd, sig, scratch`, after setting the word `KEYS` of `scratch`:

* `vg_mldsa*_sign` sets it to 0, so that the core decodes `t̂₀` from `sk` and
  samples `Â`;
* `vg_mldsa*_sign_prepared_matrix`, whose `sk` is a matrix key
  (`Spec.MlDsa.MatrixKey`), copies `t̂₀` and `Â` from the key's rows to their
  slots in `scratch` and sets it to 1, if the key's flag is not 0, and
  otherwise sets it to 0.

Every address and branch depends only on the pointers and the key's flag.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86.Sign

open VG.X86
open VG.Impl.MlKem.X86 (Buf copyW leaf at_)
open VG.Impl.MlDsa (KeyForm)
open VG.Impl.MlDsa.X86.Verify (ifFlag)
open VG.Spec.MlDsa (Params matrixKeyRows)

/-- The name of `vg_mldsa*_sign_core`, for the module `module`. -/
def coreName (module : String) : String := s!"vg_{module}_sign_core"

/-- The name the message functions call `vg_mldsa*_sign` by, for the module
`module`: the same code as verified, without the cleanup of the exported
function, which the message functions' own cleanup covers. -/
def entryName (module : String) : String := s!"vg_{module}_sign_entry"

/-- The name the message functions call `vg_mldsa*_sign_prepared_matrix` by, for the
module `module`, likewise. -/
def preparedEntryName (module : String) : String := s!"vg_{module}_sign_prepared_matrix_entry"

section
variable (p : Params)

/-- The size of `scratch` in bytes. -/
abbrev scrBytes : Nat := Spec.MlDsa.scratchWords p * 8

/-- The core's arguments: the function's own. -/
def coreArgs : List KeyGen.Arg :=
  [.buf (bSk 0 p.skLen), .buf bMu, .buf bRnd, .buf (bSig 0 p.sigLen), .buf (sc 0 (scrBytes p))]

/-- Row `r` of the matrix key: `t̂₀[r]`, then `Â[r, 0], …, Â[r, ℓ - 1]`. -/
abbrev rowT (r : Nat) : Buf := bSk (matrixKeyRows p.skLen + 1024 * ((p.ℓ + 1) * r)) 1024
abbrev rowA (r : Nat) : Buf := bSk (matrixKeyRows p.skLen + 1024 * ((p.ℓ + 1) * r + 1)) (1024 * p.ℓ)

/-- Row `r` of `Â`, in `scratch`. -/
abbrev aRow (r : Nat) : Buf := sc (oP (5 + 4 * p.k + 3 * p.ℓ + p.ℓ * r)) (1024 * p.ℓ)

/-- Row `r` of the matrix key to `t̂₀[r]` and `Â[r, 0], …`. -/
def loadOne (r : Nat) : Prog isa :=
  .seq (copyW SC (rowT p r) (t0P p r) 256) (copyW SC (rowA p r) (aRow p r) (256 * p.ℓ))

/-- `KEYS`, and `t̂₀` and `Â` if it is not 0, for a key of the form `k`. -/
def setKeys : KeyForm → Prog isa
  | .encoded => .block (st32 oKEYS 0)
  | .matrix => ifFlag p.skLen (.seq (KeyGen.seqR (loadOne p) 0 p.k) (.block (st32 oKEYS 1))) (.block (st32 oKEYS 0))

/-- The body, with a key of the form `k`: `esi ← scratch`, `setKeys`, and the call of the core. -/
def entryBody (k : KeyForm) (n : String) (f : Prog isa) : Prog isa :=
  .seq (.block [.mov .esi (.mem (at_ .esp (20 + 4 * SC)))])
    (.seq (setKeys p k) (KeyGen.callPR SC n f (coreArgs p)))

/-- `vg_mldsa{44,65,87}_sign`, calling the core `f`, named `n`. -/
def signEntry (n : String) (f : Prog isa) : Prog isa := leaf (entryBody p .encoded n f)

/-- `vg_mldsa{44,65,87}_sign_prepared_matrix`, calling the core `f`, named `n`. -/
def signPrepared (n : String) (f : Prog isa) : Prog isa := leaf (entryBody p .matrix n f)

end

end VG.Impl.MlDsa.X86.Sign
