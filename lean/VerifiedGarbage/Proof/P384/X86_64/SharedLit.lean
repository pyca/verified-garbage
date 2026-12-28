module

public import VerifiedGarbage.Impl.P384.X86_64.Shared
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Impl.P384.X86_64.Shared
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# P-384's shared pieces of code as literals, on x86-64

`Code.shareP384` compares every instruction with the pieces, which the kernel
would else evaluate again each time.
-/

@[expose] public section

namespace VG

open Impl.P384.X86_64.Shared

materialize_value resultWords
materialize_value tableFirst
materialize_value carrySave
materialize_value tableStore
materialize_value curveConsts
materialize_value invConstsP
materialize_value invConstsN
materialize_value checkX
materialize_value checkY
materialize_value checkCurve
materialize_value checkScalar
materialize_value addScalar
materialize_value reduceP
materialize_value reduceN
materialize_value outFixY

end VG
