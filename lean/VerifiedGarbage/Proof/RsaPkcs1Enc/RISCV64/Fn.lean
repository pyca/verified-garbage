module

public import VerifiedGarbage.Proof.RsaPkcs1Enc.RandomPublic
public import VerifiedGarbage.Impl.RsaPkcs1Enc.RISCV64.Fn
public import VerifiedGarbage.Proof.RsaPkcs1Enc.RISCV64.DecPrecomputed
public import VerifiedGarbage.Proof.RsaPkcs1Enc.RISCV64.RndVerified
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Rsa.RISCV64.Scrub
import VerifiedGarbage.Proof.Framework.RISCV64.FramedArgs
import VerifiedGarbage.Proof.RsaPkcs1Enc.Local

/-!
# RSAES-PKCS1-v1_5 on RISC-V, as emitted

`vg_rsa_pkcs1_encrypt_random` with its cleanup
(`Impl.RsaPkcs1Enc.RISCV64.Fn`): it meets its contract in constant time and
returns without secret residue (`VerifiedScrubbed`, by
`RISCV64.Scrub.verifiedScrubbedAll`), which is what its registration binds
(decryption's is in `Front.lean`). What the cleanup needs of its code
(`Scrub.scrubSide`) is evaluated here, by the kernel. It runs in a frame that
holds its frame record and copies of its arguments on the stack
(`framedArgsScrubbedAll`).
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Enc.RISCV64.Fn

open VG.RISCV64 VG.RISCV64.Scrub

theorem encryptRandom_asked :
    VerifiedScrubbed target Impl.RsaPkcs1Enc.RISCV64.Fn.encryptRandom
      (Proof.RsaPkcs1Enc.encryptRandomAskedContract abi 4384) 32 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (Proof.RsaPkcs1Enc.encryptRandomAsked_local abi)
    (verifiedScrubbedAll (api := Proof.RsaPkcs1Enc.encryptRandomAskedApi) (W := 4304)
      { code := Impl.RsaPkcs1Enc.RISCV64.Random.code, verified := Rnd.code_verified }
      (Proof.Rsa.RISCV64.Scrub.pkcs1EncryptRandomOut _) hs)
    hs ⟨_, pre_stack_grow Rnd.sat_pre (by decide) (by decide)⟩) (by lit_decide)

theorem encryptRandom :
    VerifiedScrubbed target
      Impl.RsaPkcs1Enc.RISCV64.Fn.encryptRandom
      (Spec.RsaPkcs1Enc.encryptRandomContract abi 4384) 32 :=
  encryptRandom_imp (encryptRandom_asked) id

theorem encryptRandom_public :
    Spec.RsaPkcs1Enc.encryptRandomOut.Of abi
      Impl.RsaPkcs1Enc.RISCV64.Fn.encryptRandom
      (Spec.RsaPkcs1Enc.encryptRandomContract abi 4384) :=
  Proof.RsaPkcs1Enc.encryptRandom_public (encryptRandom_asked)

end VG.Proof.RsaPkcs1Enc.RISCV64.Fn
