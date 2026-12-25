module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.JointTable
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP256r1.AArch64
public import VerifiedGarbage.Impl.Ecdsa.AArch64.VerifyHash
public import VerifiedGarbage.Spec.Ecdsa.BrainpoolP256r1
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub

/-!
# Joint radix-four brainpoolP256r1 verification on AArch64

The shared joint verification with its table built through pointers
(`Impl/Ecdsa/Verify/AArch64/JointTable.lean`) at brainpoolP256r1's configuration:
one chain of 256 doublings and at most 128 additions of the table's entries,
through `vg_brainpoolp256r1_verify_add`, instead of two complete 256-bit
double-and-add ladders.
-/

@[expose] public section
namespace VG.Impl.Ecdsa.Verify.AArch64.BrainpoolP256r1.Joint
open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.AArch64

abbrev cfg := brainpoolp256r1
abbrev resultPt : Pt := JointTable.resultPt cfg
abbrev entry : Pt := JointTable.entry cfg
abbrev addPoints : Prog isa := JointTable.addPoints cfg
abbrev double : Prog isa := JointTable.double cfg
abbrev digit : List Instr := JointTable.digit cfg
abbrev digitTail : Prog isa := JointTable.digitTail cfg
abbrev stepFront : Prog isa := JointTable.stepFront cfg
abbrev step : Prog isa := JointTable.step cfg
abbrev setup : Prog isa := JointTable.setup cfg
abbrev points : Prog isa := JointTable.points cfg

def verify : Prog isa := JointTable.verify cfg

namespace Fn

/-- The code of `verifyHash`, cleanup included, before its frame. -/
def verifyHash.body : Prog isa :=
  Scrub.AArch64.scrubAllC 80 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17],
     [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v24, .v25, .v26, .v27, .v28, .v29, .v30,
      .v31],
     []⟩
    (Impl.Ecdsa.AArch64.VerifyHash.verifyHash Spec.Ecdsa.BrainpoolP256r1.inst.curve.len false verify)

/-- `vg_ecdsa_brainpoolp256r1_verify` as emitted: `VerifyHash.verifyHash` around `verify`, then
its cleanup, which clears the registers it writes that the calling convention
does not preserve, but the 32 bits of its result, and zeroes its 80 bytes of
stack (`Impl.Scrub.AArch64.scrubAll`), so that it returns without secret
residue. -/
def verifyHash : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 1 verifyHash.body)

end Fn

end VG.Impl.Ecdsa.Verify.AArch64.BrainpoolP256r1.Joint
