module

public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# ML-DSA on AArch64: the secrets' coefficients from three SHAKE256 streams

`code (in = x0, out = x1, buf = x2, count = x3, sel = x4) -> x0`: three
polynomials of `RejBoundedPoly` from `16 · count` bytes each, which are at `in`,
`in + 680` and `in + 1360`, to `out`, `out + 1024` and `out + 2048`; `η` is 2 if
`sel` is 0, and 4 if not. It returns whether all three streams gave 256
coefficients.

For each stream, first the half-bytes that are accepted go to its 256 bytes of
`buf`, in order (`compact`, 16 bytes at a time), until there are 256; `EtaPack`
packs them from there. Four half-bytes at a time,
the bits of the accepted ones index tables in `v27`–`v30`: how many there are,
and where the first three are (the fourth can only be the last). Then each
half-byte is replaced by its coefficient's three bytes, with tables in
`v19`–`v21` (`expand`). What is not an accepted half-byte has the coefficient 0,
so that every polynomial is small, whatever the streams gave.

Only which half-bytes are accepted decides addresses and branches.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized.EtaParse

open VG VG.AArch64

/-! ## The tables -/

/-- The bits of `m < 16`, in order. -/
def bits (m : Nat) : List Nat := (List.range 4).filter fun i => m / 2 ^ i % 2 == 1

/-- How many half-bytes are accepted. -/
def bound (η : Nat) : Nat := if η = 2 then 15 else 9

/-- The coefficient of the half-byte `x`, modulo `q`; 0 if it is rejected. -/
def coeff (η x : Nat) : Nat :=
  if x < bound η then
    let v := if η = 2 then x % 5 else x
    if v ≤ η then η - v else 8380417 + η - v
  else 0

/-- The vectors of `η`. -/
def etaTables (η : Nat) : List (VReg × (Nat → Nat)) :=
  [(.v17, fun _ => bound η), (.v19, fun i => coeff η i % 256), (.v20, fun i => coeff η i / 256 % 256),
    (.v21, fun i => coeff η i / 65536)]

/-- The vectors for either `η`. -/
def tables : List (VReg × (Nat → Nat)) :=
  [(.v16, fun _ => 15), (.v18, fun i => 2 ^ (i % 4)), (.v23, fun _ => 1), (.v25, fun i => 16 * (i % 4)),
    (.v26, fun i => i / 4 * 4 + i % 4 / 3 * 3), (.v27, fun i => (bits i).length),
    (.v28, fun i => (bits i).getD 0 0), (.v29, fun i => (bits i).getD 1 0), (.v30, fun i => (bits i).getD 2 0)]

def all : List (VReg × (Nat → Nat)) := tables ++ etaTables 2 ++ etaTables 4

/-- Eight bytes of `f`, from byte `i`. -/
def word (f : Nat → Nat) (i : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (((List.range 8).map fun j => f (i + j) * 2 ^ (8 * j)).sum)

def name : String := "VG_MLDSA_SECRET_TABLES"

def words : List (BitVec 64) := all.flatMap fun t => [word t.2 0, word t.2 8]

/-- Loads `n` of the vectors, from the `k`th on. -/
def load (k n : Nat) : List Instr :=
  (List.range n).map fun i => .ldrqTbl (all.getD (k + i) (.v0, fun _ => 0)).1 .x5 (16 * (k + i)) name words

/-! ## The accepted half-bytes -/

/-- For the 16 half-bytes of `v`, the accepted ones of each four, in order, to `x13` and `x14`, and their
numbers to `x15` and `x16`. -/
def pick (v : VReg) : List Instr :=
  [.vop (.cmp .hi .b16 .v5 .v17 v), .vop (.logic .and .v5 .v5 .v18), .vop (.mul .v5 .v5 .v23),
    .vop (.shift .ushr .s4 .v5 .v5 24), .vop (.tbl .v6 .v27 .v5), .vop (.mul .v5 .v5 .v23),
    .vop (.logic .orr .v5 .v5 .v25), .vop (.tblN false 3 .v5 .v28 .v5), .vop (.logic .orr .v5 .v5 .v26),
    .vop (.tbl .v5 v .v5)] ++
  ([.umov .x .x13 .v5 0, .umov .x .x14 .v5 1, .umov .x .x15 .v6 0, .umov .x .x16 .v6 1] : List Instr)

/-- The two words of `d` to `x6`, which goes on by the numbers in the two words of `c`. -/
def put (d c : Reg) : List Instr :=
  [.str .w d .x6 0, .lsr .x d d 32, .logic .and .x .x17 c .x11, .lsr .x c c 32, .add .x .x6 .x6 .x17,
    .str .w d .x6 0, .add .x .x6 .x6 c]

def puts : List Instr := put .x13 .x15 ++ put .x14 .x16

/-- The half-bytes of the 16 bytes at `x5`. -/
def split : List Instr :=
  [.ldrq .v0 .x5 0, .addImm .x .x5 .x5 16, .vop (.logic .and .v1 .v0 .v16), .vop (.shift .ushr .b16 .v2 .v0 4),
    .vop (.perm .zip1 .b16 .v3 .v1 .v2), .vop (.perm .zip2 .b16 .v4 .v1 .v2)]

/-- Goes on while there are bytes left (`x7`) and fewer than 256 accepted half-bytes. -/
def more : List Instr :=
  [.subImm .x .x7 .x7 1, .subs .x .x13 .x6 .x8, .cselc .x .x13 .x9 .x7 .hs]

def compact : Prog isa :=
  .seq (.block split) (.seq (.block (pick .v3)) (.seq (.block puts)
    (.seq (.block (pick .v4)) (.seq (.block puts) (.block more)))))

/-! ## The coefficients -/

/-- Sixteen coefficients. -/
def expand : List Instr :=
  [.ldrq .v0 .x6 0, .addImm .x .x6 .x6 16, .vop (.tbl .v1 .v19 .v0), .vop (.tbl .v2 .v20 .v0), .vop (.tbl .v3 .v21 .v0),
    .vop (.perm .zip1 .b16 .v4 .v1 .v2), .vop (.perm .zip2 .b16 .v5 .v1 .v2),
    .vop (.perm .zip1 .b16 .v6 .v3 .v22), .vop (.perm .zip2 .b16 .v7 .v3 .v22),
    .vop (.perm .zip1 .h8 .v0 .v4 .v6), .vop (.perm .zip2 .h8 .v1 .v4 .v6),
    .vop (.perm .zip1 .h8 .v2 .v5 .v7), .vop (.perm .zip2 .h8 .v3 .v5 .v7),
    .stpq .v0 .v1 .x1 0, .stpq .v2 .v3 .x1 32, .addImm .x .x1 .x1 64, .subImm .x .x7 .x7 1]

/-! ## The function -/

def start : List Instr :=
  [.addImm .x .x5 .x0 0, .addImm .x .x6 .x2 0, .addImm .x .x7 .x3 0]

/-- Whether the stream is full, and the next. -/
def full : List Instr :=
  [.subs .x .x13 .x6 .x8, .cselc .x .x13 .x12 .x9 .hs, .addImm .x .x12 .x13 0, .addImm .x .x6 .x2 0, .movz .x .x7 16 0]

def next : List Instr :=
  [.addImm .x .x0 .x0 680, .addImm .x .x2 .x2 256, .addImm .x .x8 .x8 256, .subImm .x .x10 .x10 1]

def stream : Prog isa :=
  .seq (.block start) (.seq (.loop compact (.nonzero .x .x13)) (.seq (.block full)
    (.seq (.loop (.block expand) (.nonzero .x .x7)) (.block next))))

def init : Prog isa :=
  .seq (.block (([.adrSym .x5 name, .vop (.movi0 .v22)] : List Instr) ++ load 0 9 ++
      ([.movz .x .x11 7 0, .movz .x .x9 0 0, .movz .x .x10 3 0, .movz .x .x12 1 0, .addImm .x .x8 .x2 256] : List Instr)))
    (.ite (.zero .x .x4) (.block (load 9 4)) (.block (load 13 4)))

def code : Prog isa :=
  .seq init (.seq (.loop stream (.nonzero .x .x10)) (.block [.addImm .x .x0 .x12 0]))

end VG.Impl.MlDsa.AArch64.Optimized.EtaParse
