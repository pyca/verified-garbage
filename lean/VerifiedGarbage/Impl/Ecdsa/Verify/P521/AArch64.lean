module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Frame.AArch64.Go
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.P521Limbs
public import VerifiedGarbage.Impl.Fe58.AArch64.P521Neon
public import VerifiedGarbage.Impl.Ecdsa.AArch64.VerifyHash
public import VerifiedGarbage.Spec.Ecdsa.P521
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub
public import VerifiedGarbage.Impl.Frame.AArch64

/-! # ECDSA verification over P-521 on AArch64: nine-word field elements and scalars

`[u]G + [v]Q` is computed in 58-bit limbs (`P521Limbs.lean`). -/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.AArch64

open VG.AArch64

/-- `vg_ecdsa_p521_verify`. -/
def verifyP521 : Prog isa := P521Limbs.verify

/-- `vg_ecdsa_p521_verify_neon`: its doublings and mixed additions two products at a time in AdvSIMD. -/
def verifyP521Neon : Prog isa := P521Limbs.verify Fe58.AArch64.Neon.dblN Fe58.AArch64.Neon.maddN

namespace Fn

/-- The code of `verifyHashP521`, cleanup included, before its frame. -/
def verifyHashP521.body : Prog isa :=
  Scrub.AArch64.scrubAllC 80 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17],
     [.v16, .v17, .v18, .v19, .v20, .v21, .v22, .v24, .v25, .v26, .v28, .v29, .v30, .v31],
     []⟩
    (Impl.Ecdsa.AArch64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true verifyP521)

/-- `vg_ecdsa_p521_verify` as emitted: `VerifyHash.verifyHash` around `verifyP521`, then
its cleanup, which clears the registers it writes that the calling convention
does not preserve, but the 32 bits of its result, and zeroes its 80 bytes of
stack (`Impl.Scrub.AArch64.scrubAll`), so that it returns without secret
residue. -/
def verifyHashP521 : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 3 verifyHashP521.body)

/-- The code of `verifyHashP521Neon`, cleanup included, before its frame. -/
def verifyHashP521Neon.body : Prog isa :=
  Scrub.AArch64.scrubAllC 80 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17],
     [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v28,
      .v29, .v30, .v31],
     [.v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15]⟩
    (Impl.Ecdsa.AArch64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true verifyP521Neon)

/-- `vg_ecdsa_p521_verify_neon` as emitted: as `verifyHashP521`, and the high halves of `v8`–`v15`, which its doublings
save, use and restore, cleared. -/
def verifyHashP521Neon : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 3 verifyHashP521Neon.body)

/-- `verifyHashP521` as Go's: with Go's frames, its own and those of the functions it calls that call others,
and the registers it writes cleared. -/
def verifyHashP521.go : Prog isa :=
  Frame.AArch64.goCalls 32 3
    (Impl.Ecdsa.AArch64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true verifyP521)

end Fn

end VG.Impl.Ecdsa.Verify.AArch64
