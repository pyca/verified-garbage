module

public import VerifiedGarbage.Impl.MlDsa.RISCV64.Fn

/-!
# ML-DSA on RISC-V: deterministic message signing

`sign_message_deterministic(sk = a0, msg = a1, msg_len = a2, ctx = a3,
ctx_len = a4, sig = a5, scratch = a6) -> a0` (and
`sign_message_prepared_deterministic`, the same with a prepared key): FIPS
204's deterministic variant of `ML-DSA.Sign` (Algorithm 2, line 5,
`rnd ← {0}³²`). Its code is `sign_message`'s (`Fn.signMessage44`, …), after
`setup`, which moves `scratch` to `a7` and `sig` to `a6`, where
`sign_message` takes them, and puts in `a5`, its `rnd`, the address of a
table of 32 zero bytes (`VG_MLDSA_ZERO_RND`).
-/

@[expose] public section

namespace VG.Impl.MlDsa.RISCV64.Deterministic

open VG.RISCV64
open VG.Impl.Scrub.RISCV64 (scrubAll)

/-- `scratch` to `a7`, `sig` to `a6`, and the address of the 32 zero bytes to
`a5`. -/
def setup : List Instr := [.addi .a7 .a6 0, .addi .a6 .a5 0, .lla .a5 "VG_MLDSA_ZERO_RND"]

/-- `vg_mldsa44_sign_message_deterministic`. -/
def signMessage44 : Prog isa :=
  scrubAll 32 1184 (.seq (.block setup)
    (Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core") Sign.sign44 Spec.MlDsa.mlDsa44))

/-- `vg_mldsa44_sign_message_prepared_deterministic`. -/
def preparedSignMessage44 : Prog isa :=
  scrubAll 32 1184 (.seq (.block setup)
    (Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared" ++ "_core") (Sign.sign44E true) Spec.MlDsa.mlDsa44))

/-- `vg_mldsa65_sign_message_deterministic`. -/
def signMessage65 : Prog isa :=
  scrubAll 32 1184 (.seq (.block setup)
    (Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core") Sign.sign65 Spec.MlDsa.mlDsa65))

/-- `vg_mldsa65_sign_message_prepared_deterministic`. -/
def preparedSignMessage65 : Prog isa :=
  scrubAll 32 1184 (.seq (.block setup)
    (Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared" ++ "_core") (Sign.sign65E true) Spec.MlDsa.mlDsa65))

/-- `vg_mldsa87_sign_message_deterministic`. -/
def signMessage87 : Prog isa :=
  scrubAll 32 1184 (.seq (.block setup)
    (Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core") Sign.sign87 Spec.MlDsa.mlDsa87))

/-- `vg_mldsa87_sign_message_prepared_deterministic`. -/
def preparedSignMessage87 : Prog isa :=
  scrubAll 32 1184 (.seq (.block setup)
    (Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared" ++ "_core") (Sign.sign87E true) Spec.MlDsa.mlDsa87))

end VG.Impl.MlDsa.RISCV64.Deterministic
