module

public import VerifiedGarbage.Impl.Sha1.AArch64.Stream
public import VerifiedGarbage.Impl.StackScratch.AArch64
public import VerifiedGarbage.Proof.MdStream.AArch64.Finalize
public import VerifiedGarbage.Proof.MdStream.AArch64.Update
public import VerifiedGarbage.Proof.Sha1.AArch64.Compress
public import VerifiedGarbage.Proof.Sha1.Contract
public import VerifiedGarbage.Proof.Sha1.Md
public import VerifiedGarbage.Spec.Sha1.Contract
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.AArch64.StackScratch
import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MdStream.AArch64.Words
import VerifiedGarbage.Proof.Sha1.AArch64.Lit
import VerifiedGarbage.Proof.Sha1.AArch64.Stream.Init
import VerifiedGarbage.Proof.Sha1.Scratch
meta import VerifiedGarbage.Impl.Sha1.AArch64.Stream
meta import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MdStream.AArch64.Finalize
meta import VerifiedGarbage.Proof.MdStream.AArch64.Update
meta import VerifiedGarbage.Proof.MdStream.AArch64.Words
meta import VerifiedGarbage.Proof.Sha1.AArch64.Compress
meta import VerifiedGarbage.Proof.Sha1.AArch64.Lit
meta import VerifiedGarbage.Proof.Sha1.Md

/-!
# Streaming SHA-1 on AArch64: `update` and `finalize`

`update` and `finalize` are the generic streaming code
(`Impl/MdStream/AArch64.lean`), so they are verified by the generic proofs
(`Proof/MdStream/AArch64/`) for SHA-1's instance (`Proof/Sha1/Md.lean`), given
what SHA-1's own pieces do: its length field and digest (`shape`), that its
compression function is verified, and that the taint analysis
accepts its code.
-/

@[expose] public section

namespace VG.Proof.Sha1.AArch64.Stream

open VG VG.AArch64 VG.Proof.MdStream VG.Proof.MdStream.AArch64

abbrev params := Impl.Sha1.AArch64.Stream.params

theorem dims : Dims params := ⟨by decide, by decide, by decide, by decide⟩

theorem shape : Shape (P := params) md where
  lenKeepsV := by decide +kernel
  outKeepsV := by decide +kernel
  len _ hout := len64_ok (d := params.N + params.B - params.L) (be := true) (by decide) hout
  out _ hin hout hd := by
    refine (out32_ok (n := 5) true (by decide) hin hout hd).mono fun s' ⟨g, rd, wr, sp, m⟩ =>
      ⟨g, rd, wr, sp, ?_⟩
    rw [m, digest_eq]

namespace Update

/-- A state satisfying `update`'s precondition. -/
abbrev sat : State := MdStream.AArch64.Update.sat params

end Update

namespace Finalize

/-- A state satisfying `finalize`'s precondition. -/
abbrev sat : State := MdStream.AArch64.Finalize.sat params

end Finalize

end VG.Proof.Sha1.AArch64.Stream

end

/-!
# Sha1 on AArch64: the shared contracts

The proofs are written against per-target contracts
(`Proof/Sha1/AArch64/Compress.lean`); these theorems move them to the shared
contracts of `Spec/Sha1/Contract.lean`, which the artifacts are emitted with.

`update_of` and `finalize_of` keep the working space in a frame of their
own: they are `updateScratch_of` and `finalizeScratch_of` (the shared
contracts with the working space as an argument, which HMAC's and PBKDF2's
code calls) run in a frame that allocates it (`Verified.stackScratch`).
-/

@[expose] public section

namespace VG.Proof.Sha1.AArch64.Shared

theorem init :
    Verified AArch64.target Impl.Sha1.AArch64.Stream.init (Spec.Sha1.initContract AArch64.abi) :=
  Proof.Sha1.AArch64.Stream.init_verified.of_implies (by
    contract_implies [Spec.Sha1.initContract, Spec.Sha1.initSig, Proof.Sha1.initAArch64,
      AArch64.abi, AArch64.argRegs]
      [Proof.Sha1.AArch64.Stream.initSat] using Proof.Sha1.AArch64.Stream.initSat)

theorem updateScratch_of {code : Prog AArch64.isa}
    (hv : Verified AArch64.target code Proof.Sha1.updateAArch64) :
    Verified AArch64.target code (Proof.Sha1.updateScratchContract AArch64.abi 16) :=
  hv.of_implies (by
    sig_implies [Proof.Sha1.updateScratchContract, Proof.Sha1.updateScratchSig, Proof.Sha1.updateAArch64,
      AArch64.abi, AArch64.argRegs]
      [Proof.Sha1.AArch64.Stream.Update.sat,
        MdStream.AArch64.Update.sat, Impl.Sha1.AArch64.Stream.params] using Proof.Sha1.AArch64.Stream.Update.sat)

theorem finalizeScratch_of {code : Prog AArch64.isa}
    (hv : Verified AArch64.target code Proof.Sha1.finalizeAArch64) :
    Verified AArch64.target code (Proof.Sha1.finalizeScratchContract AArch64.abi 16) :=
  hv.of_implies (by
    sig_implies [Proof.Sha1.finalizeScratchContract, Proof.Sha1.finalizeScratchSig,
      Proof.Sha1.finalizeAArch64, AArch64.abi, AArch64.argRegs]
      [Proof.Sha1.AArch64.Stream.Finalize.sat,
        MdStream.AArch64.Finalize.sat, Impl.Sha1.AArch64.Stream.params] using Proof.Sha1.AArch64.Stream.Finalize.sat)

/-- `update`: `updateScratch_of` with its working space in a frame of its own. -/
theorem update_of {code : Prog AArch64.isa}
    (hv : Verified AArch64.target code Proof.Sha1.updateAArch64) :
    Verified AArch64.target (Impl.StackScratch.AArch64.withStackScratch 160 .x4 code)
      (Spec.Sha1.updateContract AArch64.abi (16 + 160)) :=
  AArch64.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 20) (stack := 16) (bytes := 160)
    (updateScratch_of hv) (by decide) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Sha1.updatePostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

/-- `finalize`: `finalizeScratch_of` with its working space in a frame of its own. -/
theorem finalize_of {code : Prog AArch64.isa}
    (hv : Verified AArch64.target code Proof.Sha1.finalizeAArch64) :
    Verified AArch64.target (Impl.StackScratch.AArch64.withStackScratch 160 .x3 code)
      (Spec.Sha1.finalizeContract AArch64.abi (16 + 160)) :=
  AArch64.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 20) (stack := 16) (bytes := 160)
    (finalizeScratch_of hv) (by decide) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Sha1.finalizePostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.Sha1.AArch64.Stream.init_scrubbed :
    VerifiedScrubbed _root_.VG.AArch64.target Impl.Sha1.AArch64.Stream.init
      (Spec.Sha1.initContract AArch64.abi) 0 :=
  ⟨Proof.Sha1.AArch64.Shared.init,
    Proof.Sha1.AArch64.Stream.init_noResidue _ _, (fun ty _ h => by cases ty <;> cases h),
    VG.AArch64.fpSafe_of_allInstrs (by lit_decide)⟩

end VG.Proof.Sha1.AArch64.Shared
