module

public import VerifiedGarbage.Impl.Rsa.Arm.KeyCheck
public import VerifiedGarbage.Impl.Bignum.Arm.UmaalArithmetic
public import VerifiedGarbage.Impl.Subst
public import VerifiedGarbage.Impl.Rsa.Arm.RecoverDet

/-! # `vg_rsa_check_key` on ARMv7

`vg_rsa_check_key(n, n_len, e, e_len, d, d_len, p, p_len, q, q_len, dp,
dp_len, dq, dq_len, qinv, qinv_len, scratch, scratch_len)`: the first four
arguments in `r0`–`r3`, the others on the stack, the working space at
`sp + 48`. The checks are `bodyS`: by words
(`keyBodyW`) for a balanced key, whose `p_len` and `q_len` are at `sp + 12` and
`sp + 20`, else `keyBody`: those of `vg_rsa_check_crt_key`, then those of `d`.
-/

@[expose] public section

namespace VG.Impl.Rsa.Arm.CheckKey
open VG VG.Arm VG.Impl.Rsa.Arm.KeyCheck

/-- The numbers on the stack: `d`, `p`, `q`, `dP`, `dQ` and `qInv`. -/
def args : List (Nat × Nat) := [(0, aD), (8, aP), (16, aQ), (24, aDP), (32, aDQ), (40, aQI)]

/-- The name of `keyBody`, the checks of a key that is not balanced, which no `umaal` changes: both
variants call it. -/
def unbalancedName : String := "vg_rsa_check_key_unbalanced"

/-- The checks: by words for a balanced key (`KeyDiv.shape4`, with `p_len`, `q_len`, `dp_len` and
`dq_len` at the stack offsets 12, 20, 28 and 36), else `keyBody`, called (`RecoverDet.viaR5`). -/
def bodyS : Prog isa :=
  .seq (.block (KeyDiv.shape4 12 20 28 36)) (.ite .eq keyBodyW (RecoverDet.viaR5 unbalancedName keyBody))

/-- `vg_rsa_check_key`. -/
def code : Prog isa := fn 48 args bodyS

/-- The name of `divTail` with its rows by `umaal`. -/
def divNameU : String := "vg_rsa_check_key_div_umaal"

/-- `vg_rsa_check_key_umaal`: `code` with its rows by `umaal`, and so the steps of its
divisions, which it calls by a name of their own (`divNameU`). -/
def codeU : Prog isa :=
  Code.subst (.call divName (VG.Impl.Bignum.Arm.umaalArithmetic divTail))
    (.call divNameU (VG.Impl.Bignum.Arm.umaalArithmetic divTail)) (VG.Impl.Bignum.Arm.umaalArithmetic code)

end VG.Impl.Rsa.Arm.CheckKey
