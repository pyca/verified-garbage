module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.SlhDsa.Contract
meta import VerifiedGarbage.Proof.Framework.EntryLocal

-- separate module: the same facts serve every architecture

/-!
# SLH-DSA: the contracts read the memory on entry only within the buffers
-/

@[expose] public section

namespace VG.Proof.SlhDsa

open VG.Spec.SlhDsa

theorem keyGen_local (p : Params) {M : ISA} (A : Abi M) : LocalContract A (keyGenSig p) fun n => keyGenContract p A n := by
  entry_local [keyGenSig]

theorem sign_local (p : Params) {M : ISA} (A : Abi M) : LocalContract A (signSig p) fun n => signContract p A n := by
  entry_local [signSig]

theorem verify_local (p : Params) {M : ISA} (A : Abi M) : LocalContract A (verifySig p) fun n => verifyContract p A n := by
  entry_local [verifySig]

theorem signDet_local (p : Params) {M : ISA} (A : Abi M) : LocalContract A (signDeterministicSig p) fun n => signDeterministicContract p A n := by
  entry_local [signDeterministicSig]

end VG.Proof.SlhDsa
