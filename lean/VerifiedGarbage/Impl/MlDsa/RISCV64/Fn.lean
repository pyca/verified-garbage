module

public import VerifiedGarbage.Impl.MlDsa.RISCV64.KeyGen.Inst
public import VerifiedGarbage.Impl.MlDsa.RISCV64.PkTr
public import VerifiedGarbage.Impl.MlDsa.RISCV64.PreparedKey.Prepare
public import VerifiedGarbage.Impl.MlDsa.RISCV64.Sign.Inst
public import VerifiedGarbage.Impl.MlDsa.RISCV64.Verify.Inst
public import VerifiedGarbage.Impl.MlDsa.RISCV64.Message
public import VerifiedGarbage.Impl.Scrub.RISCV64
public import VerifiedGarbage.Impl.CallRa.RISCV64
public import VerifiedGarbage.Impl.Frame.RISCV64
public import VerifiedGarbage.Impl.CallWipe.RISCV64
public import VerifiedGarbage.Impl.Zeroize.RISCV64

/-!
# ML-DSA on RISC-V, as emitted

Each function is its code, then its cleanup (`Impl.Scrub.RISCV64.scrubAll`):
the caller-saved registers cleared but the bits of its result (none for
`pk_tr` and the preparation of keys, 32 for the others), and the stack its
frames use (1168 to 1200 bytes), so that it returns without secret residue.
Signing and verifying a message call the signing or verification of a
message representative as the internal `vg_mldsa*_sign_core`, … (an `_core`
suffix to each name), whose code is that of the exported functions without
the clearing, so that the stack is cleared once. Signing a message is itself
the internal `vg_mldsa*_sign_message_core` (`..._prepared_matrix_core`), which the
hedged function calls, as the deterministic one does (`Deterministic.lean`):
its code is emitted once. Each signing function calls its code (`wiped`), then
zeroes the whole of `scratch` with `vg_zeroize`.
-/

@[expose] public section

namespace VG.Impl.MlDsa.RISCV64.Fn

open VG.Impl.Frame.RISCV64 (framed)

open VG.RISCV64
open VG.Impl.Scrub.RISCV64 (scrubAll)
open VG.Impl.CallRa.RISCV64 (callRa)

/-- A call of the signing code `body`, as the internal function `name`, then of `vg_zeroize` on the `n` bytes of
`scratch`, whose address is in `r`. -/
def wiped (r : Reg) (n : Nat) (name : String) (body : Prog isa) : Prog isa :=
  Impl.CallWipe.RISCV64.callWipe r n name body "vg_zeroize" Impl.Zeroize.RISCV64.zeroize

/-- `vg_mldsa44_keygen`. -/
def keyGen44 : Prog isa := framed (scrubAll 32 1168 KeyGen.keyGen44)

/-- `vg_mldsa65_keygen`. -/
def keyGen65 : Prog isa := framed (scrubAll 32 1168 KeyGen.keyGen65)

/-- `vg_mldsa87_keygen`. -/
def keyGen87 : Prog isa := framed (scrubAll 32 1168 KeyGen.keyGen87)

/-- `vg_mldsa44_pk_tr`. -/
def pkTr44 : Prog isa := framed (scrubAll 0 1168 (PkTr.pkTr Spec.MlDsa.mlDsa44))

/-- `vg_mldsa65_pk_tr`. -/
def pkTr65 : Prog isa := framed (scrubAll 0 1168 (PkTr.pkTr Spec.MlDsa.mlDsa65))

/-- `vg_mldsa87_pk_tr`. -/
def pkTr87 : Prog isa := framed (scrubAll 0 1168 (PkTr.pkTr Spec.MlDsa.mlDsa87))

/-- `vg_mldsa44_prepare_verifying_key_matrix`. -/
def preparePublic44 : Prog isa :=
  framed (scrubAll 0 1168 (PreparedKey.prepare Verify.prims Spec.MlDsa.mlDsa44 .verifying))

/-- `vg_mldsa44_prepare_signing_key_matrix`. -/
def prepareSecret44 : Prog isa :=
  framed (scrubAll 0 1184 (callRa "vg_mldsa44_prepare_signing_key_matrix_core"
    (PreparedKey.prepare Verify.prims Spec.MlDsa.mlDsa44 .signing)))

/-- `vg_mldsa65_prepare_verifying_key_matrix`. -/
def preparePublic65 : Prog isa :=
  framed (scrubAll 0 1168 (PreparedKey.prepare Verify.prims Spec.MlDsa.mlDsa65 .verifying))

/-- `vg_mldsa65_prepare_signing_key_matrix`. -/
def prepareSecret65 : Prog isa :=
  framed (scrubAll 0 1184 (callRa "vg_mldsa65_prepare_signing_key_matrix_core"
    (PreparedKey.prepare Verify.prims Spec.MlDsa.mlDsa65 .signing)))

/-- `vg_mldsa87_prepare_verifying_key_matrix`. -/
def preparePublic87 : Prog isa :=
  framed (scrubAll 0 1168 (PreparedKey.prepare Verify.prims Spec.MlDsa.mlDsa87 .verifying))

/-- `vg_mldsa87_prepare_signing_key_matrix`. -/
def prepareSecret87 : Prog isa :=
  framed (scrubAll 0 1184 (callRa "vg_mldsa87_prepare_signing_key_matrix_core"
    (PreparedKey.prepare Verify.prims Spec.MlDsa.mlDsa87 .signing)))

/-- `vg_mldsa44_sign`. -/
def sign44 : Prog isa :=
  framed (scrubAll 32 1200 (wiped .a4 (8 * Spec.MlDsa.scratchWords Spec.MlDsa.mlDsa44)
    (Spec.MlDsa.sign44Api.name ++ "_core") Sign.sign44))

/-- `vg_mldsa44_sign_prepared_matrix`. -/
def signPrepared44 : Prog isa :=
  framed (scrubAll 32 1200 (wiped .a4 (8 * Spec.MlDsa.matrixScratchWords Spec.MlDsa.mlDsa44)
    "vg_mldsa44_sign_prepared_matrix_core" (Sign.sign44E .matrix)))

/-- `vg_mldsa44_verify`. -/
def verify44 : Prog isa := framed (scrubAll 32 1184 Verify.verify44)

/-- `vg_mldsa44_verify_prepared_matrix`. -/
def verifyPrepared44 : Prog isa := framed (scrubAll 32 1184 (Verify.verify44E .matrix))

/-- `vg_mldsa44_sign_message`. -/
def signMessage44 : Prog isa :=
  framed (scrubAll 32 1200 (wiped .a7 (8 * Spec.MlDsa.messageScratchWords Spec.MlDsa.mlDsa44)
    "vg_mldsa44_sign_message_core"
    (Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core") Sign.sign44 Spec.MlDsa.mlDsa44)))

/-- `vg_mldsa44_sign_message_prepared_matrix`. -/
def preparedSignMessage44 : Prog isa :=
  framed (scrubAll 32 1200 (wiped .a7 (8 * Spec.MlDsa.matrixMessageScratchWords Spec.MlDsa.mlDsa44)
    "vg_mldsa44_sign_message_prepared_matrix_core"
    (Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core") (Sign.sign44E .matrix) Spec.MlDsa.mlDsa44 .matrix)))

/-- `vg_mldsa44_verify_message_cached`. -/
def verifyMessageCached44 : Prog isa :=
  framed (scrubAll 32 1184 (Message.verifyMessageCached (Spec.MlDsa.verify44Api.name ++ "_core")
    Verify.verify44 Spec.MlDsa.mlDsa44))

/-- `vg_mldsa44_verify_message_prepared_matrix`. -/
def preparedVerifyMessage44 : Prog isa :=
  framed (scrubAll 32 1184 (Message.verifyMessageCached (s!"vg_{"mldsa44"}_verify_prepared_matrix" ++ "_core")
    (Verify.verify44E .matrix) Spec.MlDsa.mlDsa44 .matrix))

/-- `vg_mldsa65_sign`. -/
def sign65 : Prog isa :=
  framed (scrubAll 32 1200 (wiped .a4 (8 * Spec.MlDsa.scratchWords Spec.MlDsa.mlDsa65)
    (Spec.MlDsa.sign65Api.name ++ "_core") Sign.sign65))

/-- `vg_mldsa65_sign_prepared_matrix`. -/
def signPrepared65 : Prog isa :=
  framed (scrubAll 32 1200 (wiped .a4 (8 * Spec.MlDsa.matrixScratchWords Spec.MlDsa.mlDsa65)
    "vg_mldsa65_sign_prepared_matrix_core" (Sign.sign65E .matrix)))

/-- `vg_mldsa65_verify`. -/
def verify65 : Prog isa := framed (scrubAll 32 1184 Verify.verify65)

/-- `vg_mldsa65_verify_prepared_matrix`. -/
def verifyPrepared65 : Prog isa := framed (scrubAll 32 1184 (Verify.verify65E .matrix))

/-- `vg_mldsa65_sign_message`. -/
def signMessage65 : Prog isa :=
  framed (scrubAll 32 1200 (wiped .a7 (8 * Spec.MlDsa.messageScratchWords Spec.MlDsa.mlDsa65)
    "vg_mldsa65_sign_message_core"
    (Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core") Sign.sign65 Spec.MlDsa.mlDsa65)))

/-- `vg_mldsa65_sign_message_prepared_matrix`. -/
def preparedSignMessage65 : Prog isa :=
  framed (scrubAll 32 1200 (wiped .a7 (8 * Spec.MlDsa.matrixMessageScratchWords Spec.MlDsa.mlDsa65)
    "vg_mldsa65_sign_message_prepared_matrix_core"
    (Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core") (Sign.sign65E .matrix) Spec.MlDsa.mlDsa65 .matrix)))

/-- `vg_mldsa65_verify_message_cached`. -/
def verifyMessageCached65 : Prog isa :=
  framed (scrubAll 32 1184 (Message.verifyMessageCached (Spec.MlDsa.verify65Api.name ++ "_core")
    Verify.verify65 Spec.MlDsa.mlDsa65))

/-- `vg_mldsa65_verify_message_prepared_matrix`. -/
def preparedVerifyMessage65 : Prog isa :=
  framed (scrubAll 32 1184 (Message.verifyMessageCached (s!"vg_{"mldsa65"}_verify_prepared_matrix" ++ "_core")
    (Verify.verify65E .matrix) Spec.MlDsa.mlDsa65 .matrix))

/-- `vg_mldsa87_sign`. -/
def sign87 : Prog isa :=
  framed (scrubAll 32 1200 (wiped .a4 (8 * Spec.MlDsa.scratchWords Spec.MlDsa.mlDsa87)
    (Spec.MlDsa.sign87Api.name ++ "_core") Sign.sign87))

/-- `vg_mldsa87_sign_prepared_matrix`. -/
def signPrepared87 : Prog isa :=
  framed (scrubAll 32 1200 (wiped .a4 (8 * Spec.MlDsa.matrixScratchWords Spec.MlDsa.mlDsa87)
    "vg_mldsa87_sign_prepared_matrix_core" (Sign.sign87E .matrix)))

/-- `vg_mldsa87_verify`. -/
def verify87 : Prog isa := framed (scrubAll 32 1184 Verify.verify87)

/-- `vg_mldsa87_verify_prepared_matrix`. -/
def verifyPrepared87 : Prog isa := framed (scrubAll 32 1184 (Verify.verify87E .matrix))

/-- `vg_mldsa87_sign_message`. -/
def signMessage87 : Prog isa :=
  framed (scrubAll 32 1200 (wiped .a7 (8 * Spec.MlDsa.messageScratchWords Spec.MlDsa.mlDsa87)
    "vg_mldsa87_sign_message_core"
    (Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core") Sign.sign87 Spec.MlDsa.mlDsa87)))

/-- `vg_mldsa87_sign_message_prepared_matrix`. -/
def preparedSignMessage87 : Prog isa :=
  framed (scrubAll 32 1200 (wiped .a7 (8 * Spec.MlDsa.matrixMessageScratchWords Spec.MlDsa.mlDsa87)
    "vg_mldsa87_sign_message_prepared_matrix_core"
    (Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core") (Sign.sign87E .matrix) Spec.MlDsa.mlDsa87 .matrix)))

/-- `vg_mldsa87_verify_message_cached`. -/
def verifyMessageCached87 : Prog isa :=
  framed (scrubAll 32 1184 (Message.verifyMessageCached (Spec.MlDsa.verify87Api.name ++ "_core")
    Verify.verify87 Spec.MlDsa.mlDsa87))

/-- `vg_mldsa87_verify_message_prepared_matrix`. -/
def preparedVerifyMessage87 : Prog isa :=
  framed (scrubAll 32 1184 (Message.verifyMessageCached (s!"vg_{"mldsa87"}_verify_prepared_matrix" ++ "_core")
    (Verify.verify87E .matrix) Spec.MlDsa.mlDsa87 .matrix))

end VG.Impl.MlDsa.RISCV64.Fn
