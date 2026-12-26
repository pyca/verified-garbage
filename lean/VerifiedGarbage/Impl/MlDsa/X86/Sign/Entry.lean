module

public import VerifiedGarbage.Impl.MlDsa.X86.Sign.Sign
public import VerifiedGarbage.Impl.MlDsa.X86.KeyGen.Call
public import VerifiedGarbage.Impl.MlDsa.X86.PreparedKey
public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Spec.MlDsa.MatrixKey

/-!
# ML-DSA on x86 (32-bit): `vg_mldsa{44,65,87}_sign` and `vg_mldsa{44,65,87}_sign_prepared_matrix`

Both are leaves that call the signing code they share, `vg_mldsa*_sign_core`
(`Sign.sign`, named `n`, with the code `f`), which signs with a matrix key
(`Spec.MlDsa.MatrixKey`) in the first `kWords p` words of `scratch`:

* `vg_mldsa*_sign_prepared_matrix`, whose `sk` is a matrix key, calls it with
  its own arguments;
* `vg_mldsa*_sign` first prepares a matrix key of its `sk` in the rest of
  `scratch`, with the function `prep`, named `np`, and calls it with that key.

Every address and branch depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86.Sign

open VG.X86
open VG.Impl.MlKem.X86 (Buf leaf at_)
open VG.Impl.MlDsa (KeyForm)
open VG.Spec.MlDsa (Params matrixKeyBytes prepareScratchWords)

/-- The name of `vg_mldsa*_sign_core`, for the module `module`. -/
def coreName (module : String) : String := s!"vg_{module}_sign_core"

/-- The name `vg_mldsa*_sign` calls `vg_mldsa*_prepare_signing_key_matrix` by, for the
module `module`: the same code as verified, without the cleanup of the exported
function, which `vg_mldsa*_sign`'s own cleanup covers. -/
def prepareName (module : String) : String := s!"vg_{module}_prepare_signing_key_matrix_core"

/-- The name the message functions call `vg_mldsa*_sign` by, for the module
`module`, likewise. -/
def entryName (module : String) : String := s!"vg_{module}_sign_entry"

/-- The name the message functions call `vg_mldsa*_sign_prepared_matrix` by, for the
module `module`, likewise. -/
def preparedEntryName (module : String) : String := s!"vg_{module}_sign_prepared_matrix_entry"

section
variable (p : Params)

/-- The matrix key that `vg_mldsa*_sign` prepares, after the core's working space. -/
abbrev keyBuf : Buf := sc (8 * kWords p) (matrixKeyBytes p p.skLen)

/-- The matrix key the core signs with, for a key of the form `k`. -/
abbrev coreKey : KeyForm → Buf
  | .encoded => keyBuf p
  | .matrix => bSk 0 (matrixKeyBytes p p.skLen)

/-- The core's arguments: the matrix key, and the function's own. -/
def coreArgs (k : KeyForm) : List KeyGen.Arg :=
  [.buf (coreKey p k), .buf bMu, .buf bRnd, .buf (bSig 0 p.sigLen), .buf (sc 0 (8 * kWords p))]

/-- The arguments of the call that prepares the key. -/
def prepArgs : List KeyGen.Arg := [.buf (bSk 0 p.skLen), .buf (keyBuf p), .buf (sc 0 (8 * prepareScratchWords))]

/-- The matrix key of a key of the form `k`, made if it is not one. -/
def makeKey (np : String) (prep : Prog isa) : KeyForm → Prog isa
  | .encoded => KeyGen.callPR SC np prep (prepArgs p)
  | .matrix => .block []

/-- The body, with a key of the form `k`: `esi ← scratch`, the matrix key, and the call of the core. -/
def entryBody (k : KeyForm) (np : String) (prep : Prog isa) (n : String) (f : Prog isa) : Prog isa :=
  .seq (.block [.mov .esi (.mem (at_ .esp (20 + 4 * SC)))])
    (.seq (makeKey p np prep k) (KeyGen.callPR SC n f (coreArgs p k)))

/-- `vg_mldsa{44,65,87}_sign`, preparing the key with `prep`, named `np`, and calling the core
`f`, named `n`. -/
def signEntry (np : String) (prep : Prog isa) (n : String) (f : Prog isa) : Prog isa :=
  leaf (entryBody p .encoded np prep n f)

/-- `vg_mldsa{44,65,87}_sign_prepared_matrix`, calling the core `f`, named `n`. -/
def signPrepared (n : String) (f : Prog isa) : Prog isa := leaf (entryBody p .matrix "" (.block []) n f)

end

end VG.Impl.MlDsa.X86.Sign
