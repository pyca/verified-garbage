module

public import VerifiedGarbage.Spec.Argon2.Contract
public import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Impl.Argon2.RISCV64.Fn
public import VerifiedGarbage.Proof.Framework.EntryLocal
import VerifiedGarbage.Proof.Argon2.RISCV64.Compress
import VerifiedGarbage.Proof.Argon2.RISCV64.HPrime.CT
import VerifiedGarbage.Proof.Argon2.RISCV64.Derive.Verified
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.ForallLength
import VerifiedGarbage.Proof.Framework.RISCV64.FramedScrub
import VerifiedGarbage.Proof.Framework.RISCV64.FramedArgs

/-!
# Argon2 on RISC-V, without secret residue

The postcondition of `vg_argon2` reads the memory on return only within
`out` (`RISCV64.Scrub.PostOut`, as AArch64's `Proof/Argon2/AArch64/Scrub.lean`
proves it): the function as emitted (`Impl.Argon2.RISCV64.Fn.derive`), the
implementation followed by `Impl.Scrub.RISCV64.scrubTail`, returns with the
caller-saved registers cleared and the stack its frames used zeroed, and
meets its contract in constant time (`derive_scrubbed`, by
`RISCV64.Scrub.verifiedScrubbedAllFp`), which is what its registration binds. It runs in a frame that holds its
frame record and copies of its arguments on the stack (`framedArgs`), inside the cleanup, which zeroes them too.
-/

@[expose] public section

namespace VG.Proof.Argon2.RISCV64.Scrub

open VG.RISCV64 VG.RISCV64.Scrub

theorem deriveOut (stack : Nat) :
    PostOut (Spec.Argon2.deriveContract abi stack) (Spec.Argon2.deriveSig.retBits abi.ptrBits) :=
  postOut_of_local ScrubAbi.plain (sig := Spec.Argon2.deriveSig) fun vs m m₁ m₂ r hl => by
      revert vs; refine forall_length (n := 18) ?_
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ out outLen hb h
      simp only [Spec.Argon2.deriveSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      have ho := hb.2.2.2.2.2.2
      change _ = _ at h
      change Spec.Blake2.bytesAt m₂ out _ = _
      rw [← h]
      simp only [Spec.Blake2.bytesAt]
      refine List.map_congr_left fun i hi => ?_
      have := List.mem_range.mp hi
      simp only [ArgWord.ofRaw, show abi.ptrBits = 64 from rfl, BitVec.toNat_setWidth] at this
      have := Nat.mod_le outLen.toNat (2 ^ 64)
      exact (ho _ (Offset.contains_base _ (by simp only [Elem.size] at *; omega_arith) (by omega_arith))).symm

theorem derive_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Argon2.deriveSig fun n => Spec.Argon2.deriveContract A n := by
  entry_local [Spec.Argon2.deriveSig]

/-- `vg_argon2` as emitted (`Impl.Argon2.RISCV64.Fn.derive`), in its frame inside its cleanup, meets its contract in
constant time and returns without secret residue. -/
theorem derive_scrubbed :
    VerifiedScrubbed target Impl.Argon2.RISCV64.Fn.derive (Spec.Argon2.deriveContract RISCV64.abi 416) 0 :=
  verifiedScrubbedAllFp (api := Spec.Argon2.deriveApi) (W := 416)
    { code := _, verified := Verified.framedArgsLRISCV64 (ts := []) (derive_local _)
        Proof.Argon2.RISCV64.Derive.deriveShared_verified Proof.Argon2.RISCV64.Derive.sat416 }
    (deriveOut _) (by dsimp only; lit_decide)
    (fpSafe_scrubAll_framedArgs (ts := []) (derive_local _) Proof.Argon2.RISCV64.Derive.deriveShared_verified
      (by lit_decide) Proof.Argon2.RISCV64.Derive.sat416)

end VG.Proof.Argon2.RISCV64.Scrub
