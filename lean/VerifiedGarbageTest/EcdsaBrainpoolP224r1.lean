module

import Lean.Elab.Command
meta import Lean.Elab.Command
import VerifiedGarbageTest.Ec.SelfCheck
meta import VerifiedGarbageTest.Ec.SelfCheck
import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
meta import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
import VerifiedGarbage.Spec.Hmac
meta import VerifiedGarbage.Spec.Hmac

/-!
# ECDSA brainpoolP224r1 specification tests

No standard publishes brainpoolP224r1 ECDSA vectors: RFC 7027 (and RFCs
6932, 6954 and 8734) have none for 224-bit curves, and RFC 6979's are for
other curves. So the checks of `Ec/SelfCheck.lean`: the group law
(`[n]G = O`, `[n + 1]G = G`, `[n - 1]G = -G`, small multiples), keys and
nonces outside `[1, n - 1]`, and the signatures of `Curves.brainpoolp224r1`
with HMAC-SHA-224, which verify, and no longer once the hash, the signature
or the key changes. The curve's keys and ECDH are checked against OpenSSL's
vectors (`EcdhBrainpoolP224r1.lean`).
-/

open Lean Elab Command in
run_cmd do
  let C := VG.Spec.BrainpoolP224r1.curve
  match VG.Test.Ec.SelfCheck.checkSign C VG.Spec.Ecdsa.Rfc6979.Curves.brainpoolp224r1
      VG.Spec.Hmac.sha224 28
      (VG.Test.Ec.SelfCheck.key C "brainpoolP224r1 ECDSA")
      (VG.Test.Ec.SelfCheck.key C "brainpoolP224r1 ECDSA other") with
  | .ok () => pure ()
  | .error e => throwError "brainpoolP224r1 ECDSA: {e}"
