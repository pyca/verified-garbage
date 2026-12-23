module

public import VerifiedGarbage.Impl.MlDsa.RISCV64.KeyGen.Frag
public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Spec.MlDsa

/-!
# ML-DSA on RISC-V: the entries of the kernels with rows

Signing and verification of `μ` are one kernel each per parameter set
(`vg_mldsa*_sign_with_rows`, `vg_mldsa*_verify_with_rows`, `Sign/Sign.lean`,
`Verify/Verify.lean`), which take the rows of a matrix key after their
arguments, a pointer in `cp` and their length in `cl`. The entries
(`vg_mldsa*_sign`, `vg_mldsa*_verify` and, for a matrix key,
`vg_mldsa*_sign_prepared_matrix`, `vg_mldsa*_verify_prepared_matrix`) call them
with their own arguments, and with no rows (`cp ← a0`, `cl ← 0`), or, for a
matrix key in `a0` whose encoding has `len` bytes, with its rows, and their
length times its flag. The flag is 0 or 1, so its first byte is its value,
and that is what is loaded, since the key need not be aligned. The call
overwrites our return address, so a frame of 16 bytes keeps it.
-/

@[expose] public section

namespace VG.Impl.MlDsa.RISCV64.PreparedKey

open VG.RISCV64
open VG.Impl.MlDsa (KeyForm)
open VG.Impl.MlDsa.RISCV64.KeyGen (Arg)
open VG.Impl.Sha3.RISCV64.Stream (mov)
open VG.Spec.MlDsa (matrixKeyRows)

/-- The bytes of a matrix key's rows: `k` rows of `ℓ + 1` polynomials. -/
abbrev rowBytes (p : Spec.MlDsa.Params) : Nat := 1024 * (p.k * (p.ℓ + 1))

/-- The rows' pointer into `cp` and their length into `cl`, for a key whose
encoding has `len` bytes. -/
def rowArgs (p : Spec.MlDsa.Params) (cp cl : Reg) (len : Nat) : KeyForm → List Instr
  | .encoded => [mov cp .a0, .li cl 0]
  | .matrix => Arg.instrs cp (.ptr (.a0, len)) ++ ([.load .b cl cp 0, .addi cp cp (matrixKeyRows len - len : Nat)] ++
      (Arith.loadImm .t0 (rowBytes p) ++ ([.mul cl cl .t0] : List Instr)))

/-- The call of the kernel `kernel`, named `name`, with the rows. -/
def entry (p : Spec.MlDsa.Params) (name : String) (kernel : Prog isa) (cp cl : Reg) (len : Nat) (kf : KeyForm) :
    Prog isa :=
  .frame (.push .ra) (.seq (.block (rowArgs p cp cl len kf)) (.call name kernel)) (.pop .ra)

/-- `vg_mldsa*_sign` and `vg_mldsa*_sign_prepared_matrix`:
`sign(sk = a0, mu = a1, rnd = a2, sig = a3, scratch = a4)` calls the kernel
with the rows in `a5` and `a6`. -/
def signEntry (p : Spec.MlDsa.Params) (name : String) (kernel : Prog isa) (kf : KeyForm) : Prog isa :=
  entry p name kernel .a5 .a6 p.skLen kf

/-- `vg_mldsa*_verify` and `vg_mldsa*_verify_prepared_matrix`:
`verify(pk = a0, mu = a1, sig = a2, scratch = a3)` calls the kernel with the
rows in `a4` and `a5`. -/
def verifyEntry (p : Spec.MlDsa.Params) (name : String) (kernel : Prog isa) (kf : KeyForm) : Prog isa :=
  entry p name kernel .a4 .a5 p.pkLen kf

end VG.Impl.MlDsa.RISCV64.PreparedKey
