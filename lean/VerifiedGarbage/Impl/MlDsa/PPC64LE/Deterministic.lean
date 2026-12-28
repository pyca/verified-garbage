module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Fn

/-!
# ML-DSA on PPC64LE: deterministic message signing

`sign_message_deterministic(sk = r3, msg = r4, msg_len = r5, ctx = r6,
ctx_len = r7, sig = r8, scratch = r9) -> r3` (and
`sign_message_prepared_deterministic_matrix`, the same with a matrix key): FIPS
204's deterministic variant of `ML-DSA.Sign` (Algorithm 2, line 5,
`rnd ← {0}³²`). After `setup`, which moves `scratch` to `r10` and `sig` to
`r9`, where `sign_message` takes them, and puts in `r8`, its `rnd`, the
address of a table of 32 zero bytes (`VG_MLDSA_ZERO_RND`), keeping `LR`,
which `adrSym` changes, in `r0`, it calls the internal function the hedged
`sign_message` calls (`Fn.signMessage44`, …), `vg_mldsa*_sign_message_core`,
through `Fn.wiped`, which then zeroes `scratch`, so that it uses the same
stack (288 bytes) and the code is emitted once.
-/

@[expose] public section

namespace VG.Impl.MlDsa.PPC64LE.Deterministic

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAll)

/-- `scratch` to `r10`, `sig` to `r9`, and the address of the 32 zero bytes
to `r8`. -/
def setup : List Instr :=
  [.addi .r10 .r9 0, .addi .r9 .r8 0, .mflr .r0, .adrSym .r8 "VG_MLDSA_ZERO_RND", .mtlr .r0]

/-- `vg_mldsa44_sign_message_deterministic`. -/
def signMessage44 : Prog isa :=
  framed (scrubAll 32 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (.seq (.block setup) (Fn.wiped .r10 (8 * Spec.MlDsa.messageScratchWords Spec.MlDsa.mlDsa44) "vg_mldsa44_sign_message_core"
      (Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core") Sign.sign44 Spec.MlDsa.mlDsa44))))

/-- `vg_mldsa44_sign_message_prepared_deterministic_matrix`. -/
def preparedSignMessage44 : Prog isa :=
  framed (scrubAll 32 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (.seq (.block setup) (Fn.wiped .r10 (8 * Spec.MlDsa.matrixMessageScratchWords Spec.MlDsa.mlDsa44)
      "vg_mldsa44_sign_message_prepared_matrix_core"
      (Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core") (Sign.sign44E .matrix) Spec.MlDsa.mlDsa44 .matrix))))

/-- `vg_mldsa65_sign_message_deterministic`. -/
def signMessage65 : Prog isa :=
  framed (scrubAll 32 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (.seq (.block setup) (Fn.wiped .r10 (8 * Spec.MlDsa.messageScratchWords Spec.MlDsa.mlDsa65) "vg_mldsa65_sign_message_core"
      (Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core") Sign.sign65 Spec.MlDsa.mlDsa65))))

/-- `vg_mldsa65_sign_message_prepared_deterministic_matrix`. -/
def preparedSignMessage65 : Prog isa :=
  framed (scrubAll 32 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (.seq (.block setup) (Fn.wiped .r10 (8 * Spec.MlDsa.matrixMessageScratchWords Spec.MlDsa.mlDsa65)
      "vg_mldsa65_sign_message_prepared_matrix_core"
      (Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core") (Sign.sign65E .matrix) Spec.MlDsa.mlDsa65 .matrix))))

/-- `vg_mldsa87_sign_message_deterministic`. -/
def signMessage87 : Prog isa :=
  framed (scrubAll 32 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (.seq (.block setup) (Fn.wiped .r10 (8 * Spec.MlDsa.messageScratchWords Spec.MlDsa.mlDsa87) "vg_mldsa87_sign_message_core"
      (Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core") Sign.sign87 Spec.MlDsa.mlDsa87))))

/-- `vg_mldsa87_sign_message_prepared_deterministic_matrix`. -/
def preparedSignMessage87 : Prog isa :=
  framed (scrubAll 32 96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (.seq (.block setup) (Fn.wiped .r10 (8 * Spec.MlDsa.matrixMessageScratchWords Spec.MlDsa.mlDsa87)
      "vg_mldsa87_sign_message_prepared_matrix_core"
      (Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core") (Sign.sign87E .matrix) Spec.MlDsa.mlDsa87 .matrix))))

end VG.Impl.MlDsa.PPC64LE.Deterministic
