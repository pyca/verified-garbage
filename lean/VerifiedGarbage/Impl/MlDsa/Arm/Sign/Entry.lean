module

public import VerifiedGarbage.Impl.MlDsa.Arm.Sign.Sign
public import VerifiedGarbage.Impl.MlDsa.Arm.PreparedKey

/-!
# ML-DSA on 32-bit ARM: `vg_mldsa{44,65,87}_sign` and `vg_mldsa{44,65,87}_sign_prepared_matrix`

Both call the signing code they share, `vg_mldsa*_sign_core` (`Sign.core`),
which signs with a matrix key (`Spec.MlDsa.MatrixKey`) in the first `kWords p`
words of `scratch`:

* `vg_mldsa*_sign_prepared_matrix`, whose `sk` is a matrix key, with its own
  arguments (`coreCall`);
* `vg_mldsa*_sign` first prepares a matrix key of its `sk` in `scratch`, after
  the core's working space (`makeKey`).

Every address and branch depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlDsa.Arm.Sign

open VG.Arm
open VG.Spec.MlDsa (Params)

/-- The module of the parameter set `p`. -/
def modName (p : Params) : String :=
  if p.k = 4 then "mldsa44" else if p.k = 6 then "mldsa65" else "mldsa87"

/-- The name of the core. -/
def coreName (p : Params) : String := s!"vg_{modName p}_sign_core"

/-- The name `vg_mldsa*_sign` calls `vg_mldsa*_prepare_signing_key_matrix` by:
the same code as verified, without the cleanup of the exported function, which
`vg_mldsa*_sign`'s own cleanup covers. -/
def prepareName (p : Params) : String := s!"vg_{modName p}_prepare_signing_key_matrix_core"

/-- A call of the core with the arguments the function was given: in a frame
saving `r4` (and `lr`, which it keeps in `r4` across the call), `scratch`
pushed as the core's argument on the stack (and `lr`, so that the stack stays
aligned). -/
def coreCall (P : Prims) (p : Params) : Prog isa :=
  .frame (.push [.r4, .lr])
    (.seq (.block [.mov .r4 (.reg .lr), .ldrSp .r12 8])
      (.seq (.frame (.push [.r12, .lr]) (.call (coreName p) (core P p)) (.pop .r12 8)) (.block [.mov .lr (.reg .r4)])))
    (.pop .r4 8)

/-- Where in `scratch` the matrix key is made. -/
abbrev keyOff (p : Params) : Nat := 8 * kWords p

/-- Before the key is prepared: `mu`, `rnd`, `sig` and `lr` to the first words
of `scratch`, and the arguments, with the working space after those words. -/
def makePre (p : Params) : List Instr :=
  ([.ldrSp .r12 0, .str .r1 .r12 0, .str .r2 .r12 4, .str .r3 .r12 8, .str .lr .r12 12] : List Instr) ++
    (lea .r1 (.r12, keyOff p) ++ lea .r2 (.r12, 16))

/-- After it: the registers, and `r0` at the matrix key. -/
def makePost (p : Params) : List Instr :=
  ([.ldrSp .r12 0, .ldr .r1 .r12 0, .ldr .r2 .r12 4, .ldr .r3 .r12 8, .ldr .lr .r12 12] : List Instr) ++
    lea .r0 (.r12, keyOff p)

/-- `r0`, an encoded key, to a matrix key of it in `scratch`; the other
arguments and `lr` are kept. -/
def makeKey (P : Prims) (p : Params) : Prog isa :=
  .seq (.block (makePre p)) (.seq (.call (prepareName p) (PreparedKey.prepare P p .signing)) (.block (makePost p)))

/-- `vg_mldsa{44,65,87}_sign(sk = r0, mu = r1, rnd = r2, sig = r3, scratch = [sp]) -> r0`. -/
def sign (P : Prims) (p : Params) : Prog isa := .seq (makeKey P p) (coreCall P p)

/-- `vg_mldsa{44,65,87}_sign_prepared_matrix(sk = r0, mu = r1, rnd = r2, sig = r3, scratch = [sp]) -> r0`. -/
def signPrepared (P : Prims) (p : Params) : Prog isa := coreCall P p

end VG.Impl.MlDsa.Arm.Sign
