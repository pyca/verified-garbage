module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Arith
public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Impl.Sha3.PPC64LE.Stream
public import VerifiedGarbage.Spec.MlDsa

/-!
# ML-DSA on PPC64LE: the entries of verification's kernel

Verification of `μ` is one kernel per parameter set
(`vg_mldsa*_verify_with_rows`, `Verify/Verify.lean`), which takes the rows of
a matrix key after its arguments, a pointer in `cp` and their length in `cl`.
The entries (`vg_mldsa*_verify` and, for a matrix key,
`vg_mldsa*_verify_prepared_matrix`) call it
with their own arguments, and with no rows (`cp ← r3`, `cl ← 0`), or, for a
matrix key in `r3` whose encoding has `len` bytes, with its rows, and their
length times its flag. A matrix key without rows verifies no signature (its
matrix can't be sampled), so its entry then returns 0 without the call: the
kernel needs working space for the matrix only for a key of the other form.
The call overwrites the link register, so an entry saves it (in `r0`) in a
frame.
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

/-- `vg_mldsa*_verify` and `vg_mldsa*_verify_prepared_matrix`:
`verify(pk = r3, mu = r4, sig = r5, scratch = r6)` calls the kernel with the
rows in `r7` and `r8`, or returns 0 for a matrix key without rows. -/
def verifyEntry (p : Spec.MlDsa.Params) (name : String) (kernel : Prog isa) : KeyForm → Prog isa
  | .encoded => entry p name kernel .r7 .r8 p.pkLen .encoded
  | .matrix => .seq (.block [.load .d .r8 .r3 p.pkLen])
      (.ite (.nonzero .d .r8) (entry p name kernel .r7 .r8 p.pkLen .matrix) (.block [.li .r3 0]))

end VG.Impl.MlDsa.PPC64LE.PreparedKey
