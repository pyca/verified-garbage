module

public import VerifiedGarbage.Impl.X25519.X86_64.InvCall
public import VerifiedGarbage.Proof.X25519.X86_64.Lit
public import VerifiedGarbage.Proof.X25519.X86_64.Adx.Lit
public import VerifiedGarbage.Proof.X25519.X86_64.Ifma.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Impl.X25519.X86_64.InvCall
meta import VerifiedGarbage.Proof.X25519.X86_64.Lit
meta import VerifiedGarbage.Proof.X25519.X86_64.Adx.Lit
meta import VerifiedGarbage.Proof.X25519.X86_64.Ifma.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# X25519 on x86-64, its inversion's divsteps called: the code as literals

The code as emitted (`Impl/X25519/X86_64/InvCall.lean`), for the checks that
evaluate it, as `Proof/X25519/X86_64/Lit.lean` has the code its proofs run.
-/

@[expose] public section

namespace VG

materialize_code Impl.X25519.X86_64.invertFnC
materialize_code Impl.X25519.X86_64.x25519C
materialize_code Impl.X25519.X86_64.x25519AdxC
materialize_code Impl.X25519.X86_64.x25519IfmaC

end VG
