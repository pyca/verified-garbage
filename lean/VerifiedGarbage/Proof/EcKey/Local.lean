module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.EcKey.Compressed.Contract
public import VerifiedGarbage.Spec.Ecdh.Generic
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Table

/-!
# Elliptic curves: the contracts read the memory on entry only within the buffers

Key, ECDH and ECDSA functions of every curve.
-/

@[expose] public section

namespace VG.Proof.EcKey

open Spec.EcKey (Instance)

open Spec.EcKey.Instance in
theorem publicKey_local (I : Instance) {M : ISA} (A : Abi M) (words : Nat := Spec.EcKey.scratchWords) :
    LocalContract A (publicKeySig I words) fun n => publicKeyContract I A n words := by
  entry_local [publicKeySig]

open Spec.EcKey.Instance in
theorem compress_local (I : Instance) {M : ISA} (A : Abi M) (words : Nat := Spec.EcKey.scratchWords) :
    LocalContract A (compressPublicKeySig I words) fun n => compressPublicKeyContract I A n words := by
  entry_local [compressPublicKeySig]

open Spec.EcKey.Instance in
theorem decompress_local (I : Instance) {M : ISA} (A : Abi M) (words : Nat := Spec.EcKey.scratchWords) :
    LocalContract A (decompressPublicKeySig I words) fun n => decompressPublicKeyContract I A n words := by
  entry_local [decompressPublicKeySig]

theorem exchange_local (I : Instance) (w : Nat) {M : ISA} (A : Abi M) :
    LocalContract A (Spec.Ecdh.Instance.exchangeSig I w) fun n => Spec.Ecdh.Instance.exchangeContract I A n w := by
  entry_local [Spec.Ecdh.Instance.exchangeSig]

theorem verifyHash_local (I : Spec.Ecdsa.Instance) (w : Nat) {M : ISA} (A : Abi M) :
    LocalContract A (I.verifyHashSig w) fun n => I.verifyHashContract A n w := by
  entry_local [Spec.Ecdsa.Instance.verifyHashSig]

theorem sign_local (I : Spec.Ecdsa.Rfc6979.TableInstance) {M : ISA} (A : Abi M) :
    LocalContract A I.signSig fun n => I.signContract A n := by
  entry_local [Spec.Ecdsa.Rfc6979.TableInstance.signSig]
  · rename_i hp _ hH
    have h := (hp _ hH).1
    omega
  · rename_i hp _ hH _
    have h := (hp _ hH).1
    omega

end VG.Proof.EcKey
