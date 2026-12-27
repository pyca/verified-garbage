module

public import VerifiedGarbage.Impl.MlDsa.RISCV64.KeyGen.Frag
public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Spec.MlDsa

/-!
# ML-DSA on RISC-V: the entries of verification's kernel

Verification of `μ` is one kernel per parameter set
(`vg_mldsa*_verify_with_rows`, `Verify/Verify.lean`), which takes the rows of
a matrix key after its arguments, a pointer in `cp` and their length in `cl`.
The entries (`vg_mldsa*_verify` and, for a matrix key,
`vg_mldsa*_verify_prepared_matrix`) call it
with their own arguments, and with no rows (`cp ← a0`, `cl ← 0`), or, for a
matrix key in `a0` whose encoding has `len` bytes, with its rows, and their
length times its flag. The flag is 0 or 1, so its first byte is its value,
and that is what is loaded, since the key need not be aligned. A matrix key
without rows verifies no signature (its matrix can't be sampled), so its entry
then returns 0 without the call: the kernel needs working space for the matrix
only for a key of the other form. The call overwrites our return address, so a
frame of 16 bytes keeps it.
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

/-- The flag of a matrix key whose encoding has `len` bytes, into `a5`. -/
def flagLoad (len : Nat) : List Instr := Arg.instrs .a4 (.ptr (.a0, len)) ++ [.load .b .a5 .a4 0]

/-- `vg_mldsa*_verify` and `vg_mldsa*_verify_prepared_matrix`:
`verify(pk = a0, mu = a1, sig = a2, scratch = a3)` calls the kernel with the
rows in `a4` and `a5`, or returns 0 for a matrix key without rows. -/
def verifyEntry (p : Spec.MlDsa.Params) (name : String) (kernel : Prog isa) : KeyForm → Prog isa
  | .encoded => entry p name kernel .a4 .a5 p.pkLen .encoded
  | .matrix => .seq (.block (flagLoad p.pkLen))
      (.ite (.nonzero .a5) (entry p name kernel .a4 .a5 p.pkLen .matrix) (.block [.li .a0 0]))

end VG.Impl.MlDsa.RISCV64.PreparedKey
