module

public import VerifiedGarbage.Impl.MlDsa.RISCV64.Fn
public import VerifiedGarbage.Impl.CallRa.RISCV64
public import VerifiedGarbage.Impl.Frame.RISCV64

/-!
# ML-DSA on RISC-V: deterministic message signing

`sign_message_deterministic(sk = a0, msg = a1, msg_len = a2, ctx = a3,
ctx_len = a4, sig = a5, scratch = a6) -> a0` (and
`sign_message_prepared_deterministic_matrix`, the same with a matrix key): FIPS
204's deterministic variant of `ML-DSA.Sign` (Algorithm 2, line 5,
`rnd ← {0}³²`). After `setup`, which moves `scratch` to `a7` and `sig` to
`a6`, where `sign_message` takes them, and puts in `a5`, its `rnd`, the
address of a table of 32 zero bytes (`VG_MLDSA_ZERO_RND`), it calls the
internal function the hedged `sign_message` calls (`Fn.signMessage44`, …),
`vg_mldsa*_sign_message_core`, then zeroes `scratch`, as it does (`Fn.wiped`),
so that it uses the same stack (1200 bytes) and the code is emitted once.
-/

@[expose] public section

namespace VG.Impl.MlDsa.RISCV64.Deterministic

open VG.Impl.Frame.RISCV64 (framed)

open VG.RISCV64
open VG.Impl.Scrub.RISCV64 (scrubAll)

/-- `scratch` to `a7`, `sig` to `a6`, and the address of the 32 zero bytes to
`a5`. -/
def setup : List Instr := [.addi .a7 .a6 0, .addi .a6 .a5 0, .lla .a5 "VG_MLDSA_ZERO_RND"]

/-- `vg_mldsa44_sign_message_deterministic`. -/
def signMessage44 : Prog isa :=
  framed (scrubAll 32 1200 (.seq (.block setup) (Fn.wiped .a7 (8 * Spec.MlDsa.messageScratchWords Spec.MlDsa.mlDsa44)
    "vg_mldsa44_sign_message_core"
    (Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core") Sign.sign44 Spec.MlDsa.mlDsa44))))

/-- `vg_mldsa44_sign_message_prepared_deterministic_matrix`. -/
def preparedSignMessage44 : Prog isa :=
  framed (scrubAll 32 1200 (.seq (.block setup) (Fn.wiped .a7 (8 * Spec.MlDsa.matrixMessageScratchWords Spec.MlDsa.mlDsa44)
    "vg_mldsa44_sign_message_prepared_matrix_core"
    (Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core") (Sign.sign44E .matrix) Spec.MlDsa.mlDsa44 .matrix))))

/-- `vg_mldsa65_sign_message_deterministic`. -/
def signMessage65 : Prog isa :=
  framed (scrubAll 32 1200 (.seq (.block setup) (Fn.wiped .a7 (8 * Spec.MlDsa.messageScratchWords Spec.MlDsa.mlDsa65)
    "vg_mldsa65_sign_message_core"
    (Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core") Sign.sign65 Spec.MlDsa.mlDsa65))))

/-- `vg_mldsa65_sign_message_prepared_deterministic_matrix`. -/
def preparedSignMessage65 : Prog isa :=
  framed (scrubAll 32 1200 (.seq (.block setup) (Fn.wiped .a7 (8 * Spec.MlDsa.matrixMessageScratchWords Spec.MlDsa.mlDsa65)
    "vg_mldsa65_sign_message_prepared_matrix_core"
    (Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core") (Sign.sign65E .matrix) Spec.MlDsa.mlDsa65 .matrix))))

/-- `vg_mldsa87_sign_message_deterministic`. -/
def signMessage87 : Prog isa :=
  framed (scrubAll 32 1200 (.seq (.block setup) (Fn.wiped .a7 (8 * Spec.MlDsa.messageScratchWords Spec.MlDsa.mlDsa87)
    "vg_mldsa87_sign_message_core"
    (Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core") Sign.sign87 Spec.MlDsa.mlDsa87))))

/-- `vg_mldsa87_sign_message_prepared_deterministic_matrix`. -/
def preparedSignMessage87 : Prog isa :=
  framed (scrubAll 32 1200 (.seq (.block setup) (Fn.wiped .a7 (8 * Spec.MlDsa.matrixMessageScratchWords Spec.MlDsa.mlDsa87)
    "vg_mldsa87_sign_message_prepared_matrix_core"
    (Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core") (Sign.sign87E .matrix) Spec.MlDsa.mlDsa87 .matrix))))

end VG.Impl.MlDsa.RISCV64.Deterministic
