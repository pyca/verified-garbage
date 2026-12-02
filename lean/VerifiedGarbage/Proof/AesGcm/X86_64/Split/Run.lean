module

public import VerifiedGarbage.Proof.AesGcm.X86_64.Split.Body
public import VerifiedGarbage.Proof.AesGcm.X86_64.Split.PreG
public import VerifiedGarbage.Proof.AesGcm.X86_64.Seal
public import VerifiedGarbage.Proof.AesGcm.X86_64.OneShot
public import VerifiedGarbage.Proof.AesGcm.X86_64.Split.Contract
public import VerifiedGarbage.Impl.AesGcm.X86_64.SealSplit
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.AesGcm.X86_64.StreamFinish
import VerifiedGarbage.Proof.Cmac.Spec

/-!
# AES-GCM on x86-64: the pieces of a text whose prefix is elsewhere, together

Untrusted: everything here is checked by Lean. Nothing of its own: `J₀` and
the additional data (`oneMid_ok`), the call on the whole blocks at `src`
(`callIn`) and the end (`body_ok`), for the modules that use them all.
-/

@[expose] public section

set_option linter.unusedSimpArgs false
