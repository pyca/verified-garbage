module

import VerifiedGarbage.Proof.P521.Point
public import VerifiedGarbage.Proof.Weierstrass.CombCheckFast
public import VerifiedGarbage.Impl.P521.GTable9
public import VerifiedGarbage.Spec.P521

/-!
# P-384: the table of the verifier's generator digits is right

`p521G9` has the shape of a comb of one window of nine bits; `combChecksW`
checks its entries `[m]G`, `m = 1 … 256`, and its start `[256]G` against the
specification's group law, which the kernel evaluates once (`gtabChecks9_p521`),
giving the facts the verifier's generator row needs (`gtabOk9`).
-/

@[expose] public section

namespace VG.Proof.P521

open Spec.Weierstrass Weierstrass

theorem gtabChecks9_p521 : combChecksW Spec.P521.curve.p Spec.P521.curve.a
    (Spec.P521.curve.gx, Spec.P521.curve.gy) (2 ^ (9 - 1)) 1 Impl.P521.p521G9 [Impl.P521.p521G9Start]
    Impl.P521.p521G9Start = true :=
  -- By walking the table (`combChecksF`) rather than indexing it.
  combChecksW_of_fast (by decide +kernel)

theorem gtabOk9 (hL : Law Spec.P521.curve) :
    CombOkW Spec.P521.curve 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start :=
  combOkW_of_check hL onCurve_G (by decide) gtabChecks9_p521

end VG.Proof.P521
