module

public import VerifiedGarbage.Impl.RsaPkcs1Sig.RISCV64.Fn
public import VerifiedGarbage.Proof.RsaPkcs1Sig.RISCV64.VerifyVerified
public import VerifiedGarbage.Proof.RsaPkcs1Sig.RISCV64.RecoverVerified
public import VerifiedGarbage.Proof.RsaPkcs1Sig.RISCV64.SignPrecomputed
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Rsa.RISCV64.Scrub
import VerifiedGarbage.Proof.Framework.RISCV64.FramedScrub
import VerifiedGarbage.Proof.Framework.RISCV64.FramedArgs
import VerifiedGarbage.Proof.RsaPkcs1Sig.Local

/-!
# RSASSA-PKCS1-v1_5 on RISC-V, as emitted

`vg_rsa_pkcs1_verify_precomputed`, `vg_rsa_pkcs1_recover_precomputed` and
`vg_rsa_pkcs1_sign_precomputed` with their cleanup
(`Impl.RsaPkcs1Sig.RISCV64.Fn`): each meets its contract in constant time and
returns without secret residue (`VerifiedScrubbed`, by
`RISCV64.Scrub.verifiedScrubbedAll`), which is what its registration binds. What
the cleanup needs of each function's code (`Scrub.scrubSide`) is evaluated
here, by the kernel.
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Sig.RISCV64.Fn

open VG.RISCV64 VG.RISCV64.Scrub

theorem verifyPrecomputed :
    VerifiedScrubbed target Impl.RsaPkcs1Sig.RISCV64.Fn.verifyPrecomputed
      (Spec.RsaPkcs1Sig.verifyPrecomputedContract abi 2192) 32 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (Proof.RsaPkcs1Sig.verifyPrecomputed_local abi)
    (verifiedScrubbedAll (api := Spec.RsaPkcs1Sig.verifyPrecomputedApi) (W := 2128)
      { code := Impl.RsaPkcs1Sig.RISCV64.Precomputed.code, verified := Ver.code_verified }
      (Proof.Rsa.RISCV64.Scrub.pkcs1VerifyOut _) hs)
    hs ⟨_, pre_stack_grow Ver.sat_pre (by decide) (by decide)⟩) (by lit_decide)

theorem recoverPrecomputed :
    VerifiedScrubbed target Impl.RsaPkcs1Sig.RISCV64.Fn.recoverPrecomputed
      (Spec.RsaPkcs1Sig.recoverPrecomputedContract abi 2192) 32 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (Proof.RsaPkcs1Sig.recoverPrecomputed_local abi)
    (verifiedScrubbedAll (api := Spec.RsaPkcs1Sig.recoverPrecomputedApi) (W := 2128)
      { code := Impl.RsaPkcs1Sig.RISCV64.RecoverPrecomputed.code, verified := Rec.code_verified }
      (Proof.Rsa.RISCV64.Scrub.pkcs1RecoverOut _) hs)
    hs ⟨_, pre_stack_grow Rec.sat_pre (by decide) (by decide)⟩) (by lit_decide)

theorem signPrecomputed :
    VerifiedScrubbed target Impl.RsaPkcs1Sig.RISCV64.Fn.signPrecomputed
      (Spec.RsaPkcs1Sig.signPrecomputedContract abi 4576) 32 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (Proof.RsaPkcs1Sig.signPrecomputed_local abi)
    (verifiedScrubbedAll (api := Spec.RsaPkcs1Sig.signPrecomputedApi) (W := 4432)
      { code := Impl.RsaPkcs1Sig.RISCV64.Sign.codeP, verified := Sign.codeP_verified }
      (Proof.Rsa.RISCV64.Scrub.pkcs1SignOut _) hs)
    hs ⟨_, pre_stack_grow Sign.satisfiablePre_pre (by decide) (by decide)⟩) (by lit_decide)

end VG.Proof.RsaPkcs1Sig.RISCV64.Fn
