module

public import VerifiedGarbage.Impl.Ed25519.RISCV64.Fn
public import VerifiedGarbage.Proof.Ed25519.RISCV64.KeyPair
public import VerifiedGarbage.Proof.Ed25519.RISCV64.Whole.ExpandedVerified
public import VerifiedGarbage.Proof.Ed25519.RISCV64.Whole.VerifyMsgVerified
public import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Spec.Ed25519.Contract
public import VerifiedGarbage.Spec.Ed25519.ExpandedSign
public import VerifiedGarbage.Spec.Ed25519.KeyPair
import VerifiedGarbage.Proof.Ed25519.WholeLocal

/-!
# Ed25519 on RISC-V, without secret residue

The postconditions of `vg_ed25519_key_pair` and `vg_ed25519_sign_expanded`
read the memory on return only within their outputs, and that of
`vg_ed25519_verify` not at all (`RISCV64.Scrub.PostOut`), whatever tables of
constants their code takes, as x86-64's `Proof/Ed25519/X86_64/Scrub.lean`
proves them: each implementation, followed by
`Impl.Scrub.RISCV64.scrubTail` (`Impl.Ed25519.RISCV64.Fn`,
`Proof/Ed25519/RISCV64/Fn.lean`), returns with the
caller-saved registers cleared and the stack its frames used zeroed.
-/

@[expose] public section

namespace VG.Proof.Ed25519.RISCV64.Scrub

open VG.RISCV64 VG.RISCV64.Scrub
open VG.Proof.Ed25519.WholeLocal (bytesAt_congr)

variable (cs : List (String × List (BitVec 64))) (stack : Nat)

theorem keyPairOut :
    PostOut (Spec.Ed25519.keyPairContract (RISCV64.abi.withConsts cs) stack)
      (Spec.Ed25519.keyPairSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [o, ex, sd, sc], _ =>
      simp only [Spec.Ed25519.keyPairSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Ed25519.bytesAt m₂ ex 64 = _ ∧ Spec.Ed25519.bytesAt m₂ o 32 = _
      rw [bytesAt_congr hb.2.1, bytesAt_congr hb.1]
      exact h

theorem signExpandedOut :
    PostOut (Spec.Ed25519.signExpandedContract (RISCV64.abi.withConsts cs) stack)
      (Spec.Ed25519.signExpandedSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [o, ex, pk, msg, len, sc], _ =>
      simp only [Spec.Ed25519.signExpandedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      show ∀ seed : List Byte, _ → _ → Spec.Ed25519.bytesAt m₂ o 64 = _
      rw [bytesAt_congr hb.1]
      exact h

theorem verifyOut :
    PostOut (Spec.Ed25519.verifyContract (RISCV64.abi.withConsts cs) stack)
      (Spec.Ed25519.verifySig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _, _], _ => exact h

end VG.Proof.Ed25519.RISCV64.Scrub

end

/-!
# Ed25519 on RISC-V, as emitted

`vg_ed25519_key_pair`, `vg_ed25519_sign_expanded` and `vg_ed25519_verify`
with their cleanup (`Impl.Ed25519.RISCV64.Fn`): each meets its contract in
constant time and returns without secret residue (`VerifiedScrubbed`, by
`RISCV64.Scrub.verifiedScrubbedAll`), which is what its registration binds. What
the cleanup needs of each function's code (`Scrub.scrubSide`) is evaluated
here, by the kernel.
-/

@[expose] public section

namespace VG.Proof.Ed25519.RISCV64.Fn

open VG.RISCV64 VG.RISCV64.Scrub VG.Proof.Ed25519.RISCV64.Scrub
open VG.Impl.Ed25519.RISCV64 (combConsts bConsts)

theorem keyPair :
    VerifiedScrubbed target (Impl.Ed25519.RISCV64.Fn.keyPair KeyPair.dgCode)
      (Spec.Ed25519.keyPairContract (abi.withConsts combConsts) 480) 0 := by
  have hside : scrubSide (Impl.Ed25519.RISCV64.KeyPair.keyPair (Spec.Sha512.digest512Api.name ++ "_core")
      KeyPair.dgCode "vg_ed25519_public_key_expanded" Impl.Ed25519.RISCV64.Whole.publicKeyExpandedCode) 480 0 [] =
      true := by
    lit_decide
  exact verifiedScrubbedAll (api := Spec.Ed25519.keyPairApi) (W := 480)
    { code := Impl.Ed25519.RISCV64.KeyPair.keyPair (Spec.Sha512.digest512Api.name ++ "_core")
        KeyPair.dgCode "vg_ed25519_public_key_expanded" Impl.Ed25519.RISCV64.Whole.publicKeyExpandedCode
      verified := KeyPair.verified }
    (keyPairOut combConsts _) hside

theorem signExpanded :
    VerifiedScrubbed target Impl.Ed25519.RISCV64.Fn.signExpanded
      (Spec.Ed25519.signExpandedContract (abi.withConsts combConsts) 496) 0 := by
  have hside : scrubSide Impl.Ed25519.RISCV64.Whole.signExpandedCode 496 0 [] = true := by
    lit_decide
  exact verifiedScrubbedAll (api := Spec.Ed25519.signExpandedApi) (W := 496)
    { code := Impl.Ed25519.RISCV64.Whole.signExpandedCode, verified := Whole.signExpanded_framed }
    (signExpandedOut combConsts _) hside

theorem verify :
    VerifiedScrubbed target Impl.Ed25519.RISCV64.Fn.verify
      (Spec.Ed25519.verifyContract (abi.withConsts bConsts) 480) 32 := by
  have hsp : Impl.Ed25519.RISCV64.Whole.verifyCode.all (fun i => !isa.writesSp i) = true := by
    sp_safe
  have hside : scrubSide Impl.Ed25519.RISCV64.Whole.verifyCode 480 32 [] = true := by
    lit_decide
  exact verifiedScrubbedAll (api := Spec.Ed25519.verifyApi) (W := 480)
    { code := Impl.Ed25519.RISCV64.Whole.verifyCode, verified := Whole.verify_framed, spSafe := hsp }
    (verifyOut bConsts _) hside

end VG.Proof.Ed25519.RISCV64.Fn
