module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64
public import VerifiedGarbage.Impl.Ecdsa.P224.AArch64
public import VerifiedGarbage.Impl.Ecdsa.AArch64.VerifyHash
public import VerifiedGarbage.Spec.Ecdsa.P224
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub

/-! # ECDSA verification over P-224 on AArch64: four-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.AArch64

open VG.AArch64

/-- `vg_ecdsa_p224_verify`. -/
def verifyP224 : Prog isa :=
  Cfg.verifyWithWindow Impl.Ecdsa.AArch64.p224 Impl.Ecdsa.AArch64.gMulVP224 Impl.Ecdsa.AArch64.windowCallP224

namespace Fn

/-- The code of `verifyHashP224`, cleanup included, before its frame. -/
def verifyHashP224.body : Prog isa :=
  Scrub.AArch64.scrubAllC 80 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15,
      .x16, .x17],
     [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23,
      .v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31],
     []⟩
    (Impl.Ecdsa.AArch64.VerifyHash.verifyHash Spec.Ecdsa.P224.inst.curve.len false verifyP224)

/-- `vg_ecdsa_p224_verify` as emitted: `VerifyHash.verifyHash` around `verifyP224`, then
its cleanup, which clears the registers it writes that the calling convention
does not preserve, but the 32 bits of its result, and zeroes its 80 bytes of
stack (`Impl.Scrub.AArch64.scrubAll`), so that it returns without secret
residue. -/
def verifyHashP224 : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 2 verifyHashP224.body)

end Fn

end VG.Impl.Ecdsa.Verify.AArch64
