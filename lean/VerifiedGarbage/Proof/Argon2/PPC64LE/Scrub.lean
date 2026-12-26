module

public import VerifiedGarbage.Impl.Argon2.PPC64LE.Fn
public import VerifiedGarbage.Spec.Argon2.Contract
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Argon2.PPC64LE.Derive.Verified
public import VerifiedGarbage.Proof.Framework.EntryLocal
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedArgsWiped
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Argon2.PPC64LE.CompressLit
import VerifiedGarbage.Proof.Framework.ForallLength

/-!
# Argon2 on PPC64LE, without secret residue

`vg_argon2`, followed by `Impl.Scrub.PPC64LE.scrubTail`
(`PPC64LE.Scrub.verifiedScrubbedAll`), which clears the volatile registers and the 384
bytes of stack its frames use. Its postcondition reads the memory on return
only within `out` (`PPC64LE.Scrub.PostOut`), by RISC-V's proof
(`Proof/Argon2/RISCV64/Scrub.lean`). `verifiedScrubbedAll`'s side condition
(`scrubSide`) is proved at the theorem, by the kernel's evaluation of
it when this module is built.
-/

@[expose] public section

namespace VG.Proof.Argon2.PPC64LE.Scrub

open VG.PPC64LE VG.PPC64LE.Scrub

/-! ## Postconditions -/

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

open Proof.Argon2.PPC64LE.Derive in
/-- A state meeting the contract with the stack of the function in its frame (`framedArgsWiped 10`). -/
theorem sat616 : ∃ s, (Spec.Argon2.deriveContract PPC64LE.abi 616).pre s := by
  sig_implies_sat [Spec.Argon2.deriveContract, Spec.Argon2.deriveSig, deriveFlat, derivePPC, arg, arg32, prm, pwB,
    saltB, secB, adB, pwR, saltR, secR, adR, pwP, pwL, saltP, saltL, secP, secL, adP, adL, kindV, itersN, mcostN,
    lanesN, outL, outP, below, PPC64LE.abi, PPC64LE.argRegs, List.getD, List.range, List.range.loop]
    [satState, satMem, satStack, PPC64LE.stackArg, PPC64LE.stackArgAddr, Mem.readW, Mem.read,
      Spec.Argon2.params, Spec.Argon2.valid, Spec.Argon2.Params.blocks, Spec.Argon2.Params.segmentLen]
    using satState

/-! ## The registration -/

/-- `vg_argon2` as emitted (`Impl.Argon2.PPC64LE.Fn.derive`), in its frame (`framedArgsWiped`), meets its
contract in constant time and returns without secret residue. -/
theorem derive_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Argon2.PPC64LE.Fn.derive
      (Spec.Argon2.deriveContract PPC64LE.abi 616) 0 :=
  (fun hs => framedArgsWipedScrubbedAll (ts := []) (derive_local _)
    (verifiedScrubbedAll (api := Spec.Argon2.deriveApi) {
        code := Impl.Argon2.PPC64LE.Derive.derive
        verified := Proof.Argon2.PPC64LE.Derive.deriveShared_verified }
      384 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
      (deriveOut _) hs)
    hs sat616)
    (by dsimp only; lit_decide)

end VG.Proof.Argon2.PPC64LE.Scrub
