module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Arith
public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Impl.Sha3.PPC64LE.Stream
public import VerifiedGarbage.Spec.MlDsa

/-!
# ML-DSA on PPC64LE: the entries of the kernels with rows

Signing and verification of `μ` are one kernel each per parameter set
(`vg_mldsa*_sign_with_rows`, `vg_mldsa*_verify_with_rows`, `Sign/Sign.lean`,
`Verify/Verify.lean`), which take the rows of a matrix key after their
arguments, a pointer in `cp` and their length in `cl`. The entries
(`vg_mldsa*_sign`, `vg_mldsa*_verify` and, for a matrix key,
`vg_mldsa*_sign_prepared_matrix`, `vg_mldsa*_verify_prepared_matrix`) call them
with their own arguments, and with no rows (`cp ← r3`, `cl ← 0`), or, for a
matrix key in `r3` whose encoding has `len` bytes, with its rows, and their
length times its flag. The call overwrites the link register, so an entry
saves it (in `r0`) in a frame.
-/

@[expose] public section

namespace VG.Impl.MlDsa.PPC64LE.PreparedKey

open VG.PPC64LE
open VG.Impl.MlDsa (KeyForm)
open VG.Impl.MlDsa.PPC64LE.Arith (loadImm)
open VG.Impl.Sha3.PPC64LE.Stream (mov)
open VG.Spec.MlDsa (matrixKeyRows)

/-- The bytes of a matrix key's rows: `k` rows of `ℓ + 1` polynomials. -/
abbrev rowBytes (p : Spec.MlDsa.Params) : Nat := 1024 * (p.k * (p.ℓ + 1))

/-- The rows' pointer into `cp` and their length into `cl`, for a key whose
encoding has `len` bytes. -/
def rowArgs (p : Spec.MlDsa.Params) (cp cl : Reg) (len : Nat) : KeyForm → List Instr
  | .encoded => [mov cp .r3, .li cl 0]
  | .matrix => ([.load .d cl .r3 len, .addi cp .r3 (matrixKeyRows len)] : List Instr) ++
      (loadImm .r10 (rowBytes p) ++ ([.mul cl cl .r10] : List Instr))

/-- The call of the kernel `kernel`, named `name`, with the rows. -/
def entry (p : Spec.MlDsa.Params) (name : String) (kernel : Prog isa) (cp cl : Reg) (len : Nat) (kf : KeyForm) :
    Prog isa :=
  .seq (.block [.mflr .r0]) (.seq (.frame (.push .r0)
    (.seq (.block (rowArgs p cp cl len kf)) (.call name kernel)) (.pop .r0)) (.block [.mtlr .r0]))

/-- `vg_mldsa*_sign` and `vg_mldsa*_sign_prepared_matrix`:
`sign(sk = r3, mu = r4, rnd = r5, sig = r6, scratch = r7)` calls the kernel
with the rows in `r8` and `r9`. -/
def signEntry (p : Spec.MlDsa.Params) (name : String) (kernel : Prog isa) (kf : KeyForm) : Prog isa :=
  entry p name kernel .r8 .r9 p.skLen kf

/-- `vg_mldsa*_verify` and `vg_mldsa*_verify_prepared_matrix`:
`verify(pk = r3, mu = r4, sig = r5, scratch = r6)` calls the kernel with the
rows in `r7` and `r8`. -/
def verifyEntry (p : Spec.MlDsa.Params) (name : String) (kernel : Prog isa) (kf : KeyForm) : Prog isa :=
  entry p name kernel .r7 .r8 p.pkLen kf

end VG.Impl.MlDsa.PPC64LE.PreparedKey
