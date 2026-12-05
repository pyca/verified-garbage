module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.EtaParse

/-!
# ML-DSA on AArch64: packing the secrets

`code η (buf = x0, out = x1)`: `BitPack` of three polynomials of `s₁ ‖ s₂`, from
the half-bytes that `EtaParse` left in `buf`, to the `3 · 96` (`η = 2`) or
`3 · 128` bytes (`η = 4`) at `out`.

The field of a coefficient `c` is `η − c`, which is the half-byte itself, modulo 5
if `η = 2`. Its exclusive or with `η` is looked up, which is 0 where there was no
accepted half-byte, as the coefficient is. The fields of 32 coefficients are joined
by twos; for `η = 2`, by fours and eights too, and then 12 bytes are written as 16.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized.EtaPack

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Optimized.EtaParse

/-- The field of the half-byte `x`. -/
def field (η x : Nat) : Nat := if x < bound η then if η = 2 then x % 5 else x else η

/-- `η` in each field of the joined ones. -/
def etas (η i : Nat) : Nat := if η = 2 then 0x492492 / 256 ^ (i % 4) % 256 else 0x44

def consts (η : Nat) : List (VReg × (Nat → Nat)) :=
  [(.v16, fun i => field η i ^^^ η), (.v17, etas η)] ++ if η = 2 then [(.v18, fun i => i + i / 3)] else []

def name (η : Nat) : String := if η = 2 then "VG_MLDSA_ETA2_PACK" else "VG_MLDSA_ETA4_PACK"

def words (η : Nat) : List (BitVec 64) := (consts η).flatMap fun t => [word t.2 0, word t.2 8]

def load (η : Nat) : List Instr :=
  (List.range (consts η).length).map fun i => .ldrqTbl ((consts η).getD i (.v0, fun _ => 0)).1 .x2 (16 * i) (name η) (words η)

/-- Joins the fields of `b` bits in `v0`'s halfwords, and those twice as long in its words. -/
def join : List Instr :=
  [.vop (.shift .ushr .h8 .v1 .v0 8), .vop (.shift .sli .h8 .v0 .v1 6), .vop (.shift .ushr .s4 .v1 .v0 16),
    .vop (.shift .sli .s4 .v0 .v1 12)]

/-- The bytes of the 32 half-bytes at `x0`, to `v0`. -/
def pack (η : Nat) : List Instr :=
  [.ldpq .v0 .v1 .x0 0, .vop (.tbl .v0 .v16 .v0), .vop (.tbl .v1 .v16 .v1), .vop (.perm .uzp2 .b16 .v2 .v0 .v1),
    .vop (.perm .uzp1 .b16 .v0 .v0 .v1)] ++
  if η = 2 then
    ([.vop (.shift .sli .b16 .v0 .v2 3)] : List Instr) ++ join ++ ([.vop (.logic .eor .v0 .v0 .v17), .vop (.tbl .v0 .v0 .v18)] : List Instr)
  else [.vop (.shift .sli .b16 .v0 .v2 4), .vop (.logic .eor .v0 .v0 .v17)]

def body (η : Nat) : List Instr :=
  pack η ++ ([.strq .v0 .x1 0, .addImm .x .x0 .x0 32, .addImm .x .x1 .x1 (if η = 2 then 12 else 16), .subImm .x .x3 .x3 1] : List Instr)

def code (η : Nat) : Prog isa :=
  .seq (.block (([.adrSym .x2 (name η)] : List Instr) ++ load η ++ ([.movz .x .x3 24 0] : List Instr)))
    (.loop (.block (body η)) (.nonzero .x .x3))

end VG.Impl.MlDsa.AArch64.Optimized.EtaPack
