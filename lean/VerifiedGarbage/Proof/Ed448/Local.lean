module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.Ed448.Contract

/-!
# Ed448: the contracts read the memory on entry only within the buffers
-/

-- separate module: the same for every architecture, of which only AArch64 needs it yet.

@[expose] public section

namespace VG.Proof.Ed448

open Spec.Ed448

theorem publicKey_local {M : ISA} (A : Abi M) : LocalContract A publicKeySig fun n => publicKeyContract A n := by
  entry_local [publicKeySig]

theorem signCached_local {M : ISA} (A : Abi M) : LocalContract A signCachedSig fun n => signCachedContract A n := by
  entry_local [signCachedSig]

theorem verify_local {M : ISA} (A : Abi M) : LocalContract A verifySig fun n => verifyContract A n := by
  entry_local [verifySig]

end VG.Proof.Ed448
