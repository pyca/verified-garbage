module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.Ed25519.Contract
public import VerifiedGarbage.Spec.Ed25519.ExpandedSign
public import VerifiedGarbage.Spec.Ed25519.KeyPair

/-!
# Ed25519: the contracts read the memory on entry only within the buffers
-/

@[expose] public section

namespace VG.Proof.Ed25519

open Spec.Ed25519

theorem keyPair_local {M : ISA} (A : Abi M) : LocalContract A keyPairSig fun n => keyPairContract A n := by
  entry_local [keyPairSig]

theorem signExpanded_local {M : ISA} (A : Abi M) : LocalContract A signExpandedSig fun n => signExpandedContract A n := by
  entry_local [signExpandedSig]

theorem verify_local {M : ISA} (A : Abi M) : LocalContract A verifySig fun n => verifyContract A n := by
  entry_local [verifySig]

end VG.Proof.Ed25519
