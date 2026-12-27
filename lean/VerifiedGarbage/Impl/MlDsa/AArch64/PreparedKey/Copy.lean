module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Call
public import VerifiedGarbage.Impl.MlDsa.KeyForm

/-! # Matrix keys: fixed-size copies, and where their parts are

The loop uses only caller-saved registers. All supported encoded key lengths
and polynomial lengths are multiples of 16, so no padding is read or written.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Call
open VG.Spec.MlDsa (Params matrixKeyRows)

def copyBody : List Instr :=
  [.ldrq .v0 .x1 0, .strq .v0 .x0 0,
    .addImm .x .x0 .x0 16, .addImm .x .x1 .x1 16, .subImm .x .x2 .x2 1]

def copy (dst src : Ptr) (bytes : Nat) : Prog isa :=
  if bytes = 0 then .block [] else
    .seq (.block (lea .x0 dst.1 dst.2 ++ lea .x1 src.1 src.2 ++ movV .x2 (bytes / 16)))
      (.loop (.block copyBody) (.nonzero .x .x2))

/-- The size of a matrix key's rows, in bytes. -/
abbrev rowBytes (p : Params) : Nat := 1024 * (p.k * (p.ℓ + 1))

/-- `rows` and `size` for the key at `x0`, whose encoding has `len` bytes: where the rows of a matrix
key are, and their size, `rowBytes p`, if its flag, 0 or 1, says that they are there; if not, or for
an encoded key, 0. -/
def keyArgs (rows size : Reg) (p : Params) (len : Nat) : KeyForm → List Instr
  | .encoded => ([.addImm .x rows .x0 0] : List Instr) ++ movV size 0
  | .matrix => movV rows (rowBytes p) ++ ([.ldr .x size .x0 len, .mul .x size size rows] : List Instr) ++
      lea rows .x0 (matrixKeyRows len)

/-- A call of `code`, unless the key is a matrix key without rows (`size` is 0), which can't sign or verify: 0 then. -/
def callRows (size : Reg) (name : String) (code : Prog isa) : KeyForm → Prog isa
  | .encoded => .call name code
  | .matrix => .ite (.nonzero .x size) (.call name code) (.block [.movz .x .x0 0 0])

/-- Polynomial `i` of row `r` of a matrix key, whose rows are at `x21`: the key's
polynomial `r` in NTT form, then `Â[r, 0], …, Â[r, ℓ - 1]`. -/
abbrev rowP (p : Params) (r i : Nat) : Ptr := (.x21, 1024 * ((p.ℓ + 1) * r + i))

end VG.Impl.MlDsa.AArch64.PreparedKey
