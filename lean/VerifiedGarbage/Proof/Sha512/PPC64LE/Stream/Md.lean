module

public import VerifiedGarbage.Proof.MdStream.PPC64LE.Finalize
public import VerifiedGarbage.Proof.Sha512.Md
public import VerifiedGarbage.Proof.Sha512.PPC64LE.Contract
public import VerifiedGarbage.Impl.Sha512.PPC64LE.Stream
import VerifiedGarbage.Proof.Sha512.PPC64LE.Md
import VerifiedGarbage.Proof.Sha512.PPC64LE.Compress
import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.MdStream.PPC64LE.Finalize
meta import VerifiedGarbage.Proof.Sha512.Md
meta import VerifiedGarbage.Proof.Sha512.PPC64LE.Contract
meta import VerifiedGarbage.Impl.Sha512.PPC64LE.Stream
meta import VerifiedGarbage.Proof.Sha512.PPC64LE.Md
meta import VerifiedGarbage.Proof.Sha512.PPC64LE.Compress
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
meta import VerifiedGarbage.Proof.Framework.Contract

/-!
# Streaming SHA-512 on PPC64LE: `update` and `finalize`

`update` and the `finalize` of each digest are the generic streaming code
(`Impl/MdStream/PPC64LE.lean`), so they are verified by the generic proofs
(`Proof/MdStream/PPC64LE/`) for the SHA-512 family's instance
(`Proof/Sha512/Md.lean`), given what its own pieces do: its length field and
digests (`Proof.Sha512.PPC64LE.Md.shape` and the others), that its
compression function is verified (`callee`), and that the taint analysis
accepts its code.
-/

@[expose] public section

namespace VG.Proof.Sha512.PPC64LE.Stream

open VG VG.PPC64LE VG.Proof.MdStream VG.Proof.MdStream.PPC64LE
open VG.Impl.Sha512.PPC64LE (mdParams)
open VG.Proof.Sha512.PPC64LE.Md (dims)

namespace Update

theorem update_verified :
    Verified PPC64LE.target Impl.Sha512.PPC64LE.Stream.update Proof.Sha512.updatePPC64LE :=
  have h := MdStream.PPC64LE.Update.verified (name := "vg_sha512_compress") dims Proof.Sha512.PPC64LE.Md.callee
    (VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7])
      (fun _ _ _ _ hp => MdStream.PPC64LE.Update.agree₀ hp) (by taint_decide))
    (by decide +kernel) (by decide +kernel)
  Verified.of_implies h ⟨fun _ h => h, fun _ _ _ h => h, fun _ _ _ _ h => h, h.2.2⟩

/-- A state satisfying `update`'s precondition. -/
abbrev sat : State := MdStream.PPC64LE.Update.sat mdParams

end Update

namespace Finalize

theorem finalize64_verified :
    Verified PPC64LE.target Impl.Sha512.PPC64LE.Stream.finalize (Proof.Sha512.finalizeDPPC64LE 64) :=
  have h := MdStream.PPC64LE.Finalize.verifiedD (name := "vg_sha512_compress")
    ⟨by decide, by decide, by decide, by decide⟩ Proof.Sha512.PPC64LE.Md.shape
    Proof.Sha512.PPC64LE.Md.callee
    (VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6])
      (fun _ _ _ _ hp => MdStream.PPC64LE.Finalize.agree₀D hp) (by taint_decide))
    (by decide +kernel) (by decide +kernel)
  Verified.of_implies h ⟨fun _ h => h, fun _ _ _ h => h, fun _ _ _ _ h => h, h.2.2⟩

/-- `finalize`: SHA-512's, all 64 bytes of the final hash value. -/
theorem finalize_verified :
    Verified PPC64LE.target Impl.Sha512.PPC64LE.Stream.finalize Proof.Sha512.finalizePPC64LE :=
  Verified.of_implies finalize64_verified
    ⟨fun _ h => h, fun _ _ _ h iv m hr hl hc => (h iv m hr hl hc).trans
      (List.take_of_length_le (Nat.le_of_eq (md.digest_length _))), fun _ _ _ _ h => h,
      finalize64_verified.2.2⟩

theorem finalize384_verified :
    Verified PPC64LE.target Impl.Sha512.PPC64LE.Stream.finalize384 (Proof.Sha512.finalizeDPPC64LE 48) :=
  have h := MdStream.PPC64LE.Finalize.verifiedD (name := "vg_sha512_compress")
    ⟨by decide, by decide, by decide, by decide⟩ Proof.Sha512.PPC64LE.Md.shape384
    Proof.Sha512.PPC64LE.Md.callee384
    (VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6])
      (fun _ _ _ _ hp => MdStream.PPC64LE.Finalize.agree₀D hp) (by taint_decide))
    (by decide +kernel) (by decide +kernel)
  Verified.of_implies h ⟨fun _ h => h, fun _ _ _ h => h, fun _ _ _ _ h => h, h.2.2⟩

theorem finalize512_256_verified :
    Verified PPC64LE.target Impl.Sha512.PPC64LE.Stream.finalize512_256 (Proof.Sha512.finalizeDPPC64LE 32) :=
  have h := MdStream.PPC64LE.Finalize.verifiedD (name := "vg_sha512_compress")
    ⟨by decide, by decide, by decide, by decide⟩ Proof.Sha512.PPC64LE.Md.shape512_256
    Proof.Sha512.PPC64LE.Md.callee512_256
    (VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6])
      (fun _ _ _ _ hp => MdStream.PPC64LE.Finalize.agree₀D hp) (by taint_decide))
    (by decide +kernel) (by decide +kernel)
  Verified.of_implies h ⟨fun _ h => h, fun _ _ _ h => h, fun _ _ _ _ h => h, h.2.2⟩

theorem finalize512_224_verified :
    Verified PPC64LE.target Impl.Sha512.PPC64LE.Stream.finalize512_224 (Proof.Sha512.finalizeDPPC64LE 28) :=
  have h := MdStream.PPC64LE.Finalize.verifiedD (name := "vg_sha512_compress")
    ⟨by decide, by decide, by decide, by decide⟩ Proof.Sha512.PPC64LE.Md.shape512_224
    Proof.Sha512.PPC64LE.Md.callee512_224
    (VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6])
      (fun _ _ _ _ hp => MdStream.PPC64LE.Finalize.agree₀D hp) (by taint_decide))
    (by decide +kernel) (by decide +kernel)
  Verified.of_implies h ⟨fun _ h => h, fun _ _ _ h => h, fun _ _ _ _ h => h, h.2.2⟩

/-- A state satisfying `finalize`'s precondition. -/
abbrev sat : State := MdStream.PPC64LE.Finalize.satD mdParams 64

end Finalize

end VG.Proof.Sha512.PPC64LE.Stream
