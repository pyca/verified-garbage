module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.KeyGen.Inst
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Message
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.PkTr
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.PreparedKey.Prepare
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sign.Inst
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Verify.Inst
public import VerifiedGarbage.Impl.Scrub.PPC64LE
public import VerifiedGarbage.Impl.CallLr.PPC64LE
public import VerifiedGarbage.Impl.CallWipe.PPC64LE
public import VerifiedGarbage.Impl.Zeroize.PPC64LE
public import VerifiedGarbage.Spec.MlDsa
public import VerifiedGarbage.Spec.MlDsa.Contract

/-!
# MlDsa on PPC64LE: the functions as emitted

Each function followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAll`): the
result's bits, the bytes of stack its frames use, which the cleanup zeroes
(none for a function that wipes its own frame before it releases it), and the
volatile registers it writes, which the cleanup clears, so that it returns
without secret residue (`Proof/MlDsa/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.MlDsa.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAll)
open VG.Impl.CallLr.PPC64LE (callLr)

/-- A call of the signing code `body`, as the internal function `name`, then of
`vg_zeroize` on the `n` bytes of `scratch`, whose address is in `r`. -/
def wiped (r : Reg) (n : Nat) (name : String) (body : Prog isa) : Prog isa :=
  Impl.CallWipe.PPC64LE.callWipe r n name body "vg_zeroize" Impl.Zeroize.PPC64LE.zeroize

/-- `Spec.MlDsa.keyGen44Api`'s function, as emitted. -/
def keyGen44 : Prog isa :=
  framed (scrubAll 32 48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (Impl.MlDsa.PPC64LE.KeyGen.keyGen44))

/-- `Spec.MlDsa.pkTr44Api`'s function, as emitted. -/
def pkTr44 : Prog isa :=
  framed (scrubAll 0 48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa44))

/-- `vg_mldsa44_prepare_verifying_key_matrix`, as emitted. -/
def preparePublic44 : Prog isa :=
  framed (scrubAll 0 48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims Spec.MlDsa.mlDsa44 .verifying))

/-- `vg_mldsa44_prepare_signing_key_matrix`, as emitted. -/
def prepareSecret44 : Prog isa :=
  framed (scrubAll 0 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (callLr "vg_mldsa44_prepare_signing_key_matrix_core"
      (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims Spec.MlDsa.mlDsa44 .signing)))

/-- `Spec.MlDsa.sign44Api`'s function, as emitted. -/
def sign44 : Prog isa :=
  framed (scrubAll 32 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (wiped .r7 (8 * Spec.MlDsa.scratchWords Spec.MlDsa.mlDsa44) (Spec.MlDsa.sign44Api.name ++ "_core")
      Impl.MlDsa.PPC64LE.Sign.sign44))

/-- `vg_mldsa44_sign_prepared_matrix`, as emitted. -/
def signPrepared44 : Prog isa :=
  framed (scrubAll 32 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (wiped .r7 (8 * Spec.MlDsa.matrixScratchWords Spec.MlDsa.mlDsa44) "vg_mldsa44_sign_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Sign.sign44E .matrix)))

/-- `Spec.MlDsa.signMessage44Api`'s function, as emitted. -/
def signMessage44 : Prog isa :=
  framed (scrubAll 32 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (wiped .r10 (8 * Spec.MlDsa.messageScratchWords Spec.MlDsa.mlDsa44) "vg_mldsa44_sign_message_core"
      (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign44 Spec.MlDsa.mlDsa44)))

/-- `Spec.MlDsa.verify44Api`'s function, as emitted. -/
def verify44 : Prog isa :=
  framed (scrubAll 32 192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (Impl.MlDsa.PPC64LE.Verify.verify44))

/-- `vg_mldsa44_verify_prepared_matrix`, as emitted. -/
def verifyPrepared44 : Prog isa :=
  framed (scrubAll 32 192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (Impl.MlDsa.PPC64LE.Verify.verify44E .matrix))

/-- `(Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44")`'s function, as emitted. -/
def verifyMessageCached44 : Prog isa :=
  framed (scrubAll 32 192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify44Api.name ++ "_core") Impl.MlDsa.PPC64LE.Verify.verify44 Spec.MlDsa.mlDsa44))

/-- `Spec.MlDsa.keyGen65Api`'s function, as emitted. -/
def keyGen65 : Prog isa :=
  framed (scrubAll 32 48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (Impl.MlDsa.PPC64LE.KeyGen.keyGen65))

/-- `Spec.MlDsa.pkTr65Api`'s function, as emitted. -/
def pkTr65 : Prog isa :=
  framed (scrubAll 0 48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa65))

/-- `vg_mldsa65_prepare_verifying_key_matrix`, as emitted. -/
def preparePublic65 : Prog isa :=
  framed (scrubAll 0 48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims Spec.MlDsa.mlDsa65 .verifying))

/-- `vg_mldsa65_prepare_signing_key_matrix`, as emitted. -/
def prepareSecret65 : Prog isa :=
  framed (scrubAll 0 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (callLr "vg_mldsa65_prepare_signing_key_matrix_core"
      (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims Spec.MlDsa.mlDsa65 .signing)))

/-- `Spec.MlDsa.sign65Api`'s function, as emitted. -/
def sign65 : Prog isa :=
  framed (scrubAll 32 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (wiped .r7 (8 * Spec.MlDsa.scratchWords Spec.MlDsa.mlDsa65) (Spec.MlDsa.sign65Api.name ++ "_core")
      Impl.MlDsa.PPC64LE.Sign.sign65))

/-- `vg_mldsa65_sign_prepared_matrix`, as emitted. -/
def signPrepared65 : Prog isa :=
  framed (scrubAll 32 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (wiped .r7 (8 * Spec.MlDsa.matrixScratchWords Spec.MlDsa.mlDsa65) "vg_mldsa65_sign_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Sign.sign65E .matrix)))

/-- `Spec.MlDsa.signMessage65Api`'s function, as emitted. -/
def signMessage65 : Prog isa :=
  framed (scrubAll 32 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (wiped .r10 (8 * Spec.MlDsa.messageScratchWords Spec.MlDsa.mlDsa65) "vg_mldsa65_sign_message_core"
      (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign65 Spec.MlDsa.mlDsa65)))

/-- `Spec.MlDsa.verify65Api`'s function, as emitted. -/
def verify65 : Prog isa :=
  framed (scrubAll 32 192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (Impl.MlDsa.PPC64LE.Verify.verify65))

/-- `vg_mldsa65_verify_prepared_matrix`, as emitted. -/
def verifyPrepared65 : Prog isa :=
  framed (scrubAll 32 192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (Impl.MlDsa.PPC64LE.Verify.verify65E .matrix))

/-- `(Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65")`'s function, as emitted. -/
def verifyMessageCached65 : Prog isa :=
  framed (scrubAll 32 192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify65Api.name ++ "_core") Impl.MlDsa.PPC64LE.Verify.verify65 Spec.MlDsa.mlDsa65))

/-- `Spec.MlDsa.keyGen87Api`'s function, as emitted. -/
def keyGen87 : Prog isa :=
  framed (scrubAll 32 48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (Impl.MlDsa.PPC64LE.KeyGen.keyGen87))

/-- `Spec.MlDsa.pkTr87Api`'s function, as emitted. -/
def pkTr87 : Prog isa :=
  framed (scrubAll 0 48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa87))

/-- `vg_mldsa87_prepare_verifying_key_matrix`, as emitted. -/
def preparePublic87 : Prog isa :=
  framed (scrubAll 0 48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims Spec.MlDsa.mlDsa87 .verifying))

/-- `vg_mldsa87_prepare_signing_key_matrix`, as emitted. -/
def prepareSecret87 : Prog isa :=
  framed (scrubAll 0 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (callLr "vg_mldsa87_prepare_signing_key_matrix_core"
      (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims Spec.MlDsa.mlDsa87 .signing)))

/-- `Spec.MlDsa.sign87Api`'s function, as emitted. -/
def sign87 : Prog isa :=
  framed (scrubAll 32 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (wiped .r7 (8 * Spec.MlDsa.scratchWords Spec.MlDsa.mlDsa87) (Spec.MlDsa.sign87Api.name ++ "_core")
      Impl.MlDsa.PPC64LE.Sign.sign87))

/-- `vg_mldsa87_sign_prepared_matrix`, as emitted. -/
def signPrepared87 : Prog isa :=
  framed (scrubAll 32 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (wiped .r7 (8 * Spec.MlDsa.matrixScratchWords Spec.MlDsa.mlDsa87) "vg_mldsa87_sign_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Sign.sign87E .matrix)))

/-- `Spec.MlDsa.signMessage87Api`'s function, as emitted. -/
def signMessage87 : Prog isa :=
  framed (scrubAll 32 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (wiped .r10 (8 * Spec.MlDsa.messageScratchWords Spec.MlDsa.mlDsa87) "vg_mldsa87_sign_message_core"
      (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign87 Spec.MlDsa.mlDsa87)))

/-- `Spec.MlDsa.verify87Api`'s function, as emitted. -/
def verify87 : Prog isa :=
  framed (scrubAll 32 192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (Impl.MlDsa.PPC64LE.Verify.verify87))

/-- `vg_mldsa87_verify_prepared_matrix`, as emitted. -/
def verifyPrepared87 : Prog isa :=
  framed (scrubAll 32 192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (Impl.MlDsa.PPC64LE.Verify.verify87E .matrix))

/-- `(Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87")`'s function, as emitted. -/
def verifyMessageCached87 : Prog isa :=
  framed (scrubAll 32 192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify87Api.name ++ "_core") Impl.MlDsa.PPC64LE.Verify.verify87 Spec.MlDsa.mlDsa87))

/-- `vg_mldsa44_sign_message_prepared_matrix`, as emitted. -/
def preparedSignMessage44 : Prog isa :=
  framed (scrubAll 32 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (wiped .r10 (8 * Spec.MlDsa.matrixMessageScratchWords Spec.MlDsa.mlDsa44)
      "vg_mldsa44_sign_message_prepared_matrix_core"
      (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core")
        (Impl.MlDsa.PPC64LE.Sign.sign44E .matrix) Spec.MlDsa.mlDsa44 .matrix)))

/-- `vg_mldsa44_verify_message_prepared_matrix`, as emitted. -/
def preparedVerifyMessage44 : Prog isa :=
  framed (scrubAll 32 192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (s!"vg_{"mldsa44"}_verify_prepared_matrix" ++ "_core")
        (Impl.MlDsa.PPC64LE.Verify.verify44E .matrix) Spec.MlDsa.mlDsa44 .matrix))

/-- `vg_mldsa65_sign_message_prepared_matrix`, as emitted. -/
def preparedSignMessage65 : Prog isa :=
  framed (scrubAll 32 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (wiped .r10 (8 * Spec.MlDsa.matrixMessageScratchWords Spec.MlDsa.mlDsa65)
      "vg_mldsa65_sign_message_prepared_matrix_core"
      (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core")
        (Impl.MlDsa.PPC64LE.Sign.sign65E .matrix) Spec.MlDsa.mlDsa65 .matrix)))

/-- `vg_mldsa65_verify_message_prepared_matrix`, as emitted. -/
def preparedVerifyMessage65 : Prog isa :=
  framed (scrubAll 32 192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (s!"vg_{"mldsa65"}_verify_prepared_matrix" ++ "_core")
        (Impl.MlDsa.PPC64LE.Verify.verify65E .matrix) Spec.MlDsa.mlDsa65 .matrix))

/-- `vg_mldsa87_sign_message_prepared_matrix`, as emitted. -/
def preparedSignMessage87 : Prog isa :=
  framed (scrubAll 32 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (wiped .r10 (8 * Spec.MlDsa.matrixMessageScratchWords Spec.MlDsa.mlDsa87)
      "vg_mldsa87_sign_message_prepared_matrix_core"
      (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core")
        (Impl.MlDsa.PPC64LE.Sign.sign87E .matrix) Spec.MlDsa.mlDsa87 .matrix)))

/-- `vg_mldsa87_verify_message_prepared_matrix`, as emitted. -/
def preparedVerifyMessage87 : Prog isa :=
  framed (scrubAll 32 192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (s!"vg_{"mldsa87"}_verify_prepared_matrix" ++ "_core")
        (Impl.MlDsa.PPC64LE.Verify.verify87E .matrix) Spec.MlDsa.mlDsa87 .matrix))

end VG.Impl.MlDsa.PPC64LE.Fn
