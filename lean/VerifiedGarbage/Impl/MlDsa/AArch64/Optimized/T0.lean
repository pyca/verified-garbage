module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Small
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentUnpack

/-!
# ML-DSA on AArch64: the hints, with `c t₀` as a sum of windows

`hintT0` (`vg_mldsa_hint_t0(p = x0, w = x1, e = x2, τ = x3, γ₂ = x4, low = x5, high = x6)`) makes the hints of one
polynomial of the response. `p` is 3 bytes before a packed polynomial of `t₀`, 13-bit fields `y = 4096 - t₀`; `w` holds
the offsets of the `τ` windows of the challenge (`Small.windows`); `low` and `high` are the parts of `w - c s₂`.

* The 1536 bytes at `e` get the halfwords `y`, `8192 - y`, `y`, 256 of each (`table`): the coefficients of `±Xⁱ t₀` are
  the 256 halfwords from the offset of its window, each off by 4096.
* 32 coefficients at a time (`pass`), the windows are added in halfwords, at most seven of them, whose sum is at most
  `7 · 8192`. Two words then take each pair of halfwords (`flush`): one adds the pair as it is, the other its upper half,
  so that the sum of the lower ones is the first less the second shifted up (`split`).
* `check` adds a sum to `low`, replaces it there by the hint, and counts the hints. The sums stay off by `4096 τ`, which
  the constants they are compared with are, too (`consts`).

It returns the number of hints, and `2³²` more if all coefficients of `c t₀` are in `(-γ₂, γ₂)`.

The offsets depend on the challenge, which is not secret; every other address, and every branch, depends only on the
pointers and on `τ`.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized.T0

open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.ResidentMask

/-! ## The table -/

/-- The bytes, from 3 before a group of eight fields, that hold its fields `4 g` to `4 g + 3`: a word for each. -/
def idx (g : Nat) : List Nat :=
  (List.range 16).map fun k =>
    let o := 13 * (4 * g + k / 4) / 8 + k % 4
    if k % 4 < 3 ∧ o < 13 then o + 3 else 255

/-- The tables that gather the fields, the factors that move them to the top of their words, and 8192. -/
def tableConsts : List Instr :=
  Unpack.byteIndices .v24 (idx 0) ++ (Unpack.byteIndices .v25 (idx 1) ++ (Unpack.vector .v26 (Unpack.fac 13 0) ++
    (Unpack.vector .v27 (Unpack.fac 13 1) ++ ([.movz .x .x9 8192 0, .vop (.dup .h8 .v28 .x9), .movz .x .x10 32 0] : List Instr))))

/-- Eight coefficients of the table. -/
def tableBody : List Instr :=
  [.ldrq .v0 .x0 0, .vop (.tbl .v1 .v0 .v24), .vop (.tbl .v2 .v0 .v25), .vop (.mul .v1 .v1 .v26), .vop (.mul .v2 .v2 .v27),
    .vop (.shift .ushr .s4 .v1 .v1 19), .vop (.shift .ushr .s4 .v2 .v2 19), .vop (.perm .uzp1 .h8 .v1 .v1 .v2),
    .vop (.sub .h8 .v2 .v28 .v1), .strq .v1 .x2 0, .strq .v2 .x2 512, .strq .v1 .x2 1024,
    .addImm .x .x0 .x0 13, .addImm .x .x2 .x2 16, .subImm .x .x10 .x10 1]

def table : Prog isa := .seq (.block tableConsts) (.loop (.block tableBody) (.nonzero .x .x10))

/-! ## The sums -/

/-- The sums `k` of a group of windows. -/
def rV (k : Nat) : VReg := [VReg.v0, .v1, .v2, .v3].getD k .v0
/-- The windows `k`. -/
def rL (k : Nat) : VReg := [VReg.v4, .v5, .v6, .v7].getD k .v4
/-- The sums `k` of all windows, two halfwords in a word. -/
def rA (k : Nat) : VReg := [VReg.v16, .v17, .v18, .v19].getD k .v16
/-- The sums `k` of the upper of two halfwords. -/
def rO (k : Nat) : VReg := [VReg.v20, .v21, .v22, .v23].getD k .v20
/-- Coefficients `4 j` to `4 j + 3` of the sums in the end. -/
def rD (j : Nat) : VReg := if j % 2 = 0 then rA (j / 2) else rO (j / 2)

/-- `x4` windows in a group, `4096 τ + γ₂`, `4096 τ - γ₂`, `γ₂ - 1 - 4096 τ`, `2 γ₂ - 1`, zeros, no hints and no
coefficient out of range, and 8 passes over the table. -/
def consts : List Instr :=
  [.subImm .x .x2 .x2 512, .lsl .x .x9 .x3 12, .add .x .x7 .x9 .x4, .vop (.dup .s4 .v24 .x7), .sub .x .x7 .x9 .x4,
    .vop (.dup .s4 .v26 .x7), .sub .x .x7 .x4 .x9, .subImm .x .x7 .x7 1, .vop (.dup .s4 .v27 .x7), .add .x .x7 .x4 .x4,
    .subImm .x .x7 .x7 1, .vop (.dup .s4 .v28 .x7), .vop (.movi0 .v25), .vop (.movi0 .v29), .vop (.movi0 .v30),
    .movz .x .x4 7 0, .movz .x .x10 8 0]

/-- No sums, and all the windows left. -/
def start : List Instr :=
  (List.range 4).flatMap (fun k => [.vop (.movi0 (rA k)), .vop (.movi0 (rO k))]) ++ ([.addImm .x .x8 .x3 0] : List Instr)

/-- The address of the next window. -/
def winA : List Instr := [.ldr .w .x9 .x1 0, .addImm .x .x1 .x1 4, .add .x .x9 .x9 .x9, .add .x .x9 .x9 .x2]

/-- The next window added. -/
def win : List Instr :=
  winA ++ ([.ldpq .v4 .v5 .x9 0, .ldpq .v6 .v7 .x9 32] ++
    ((List.range 4).map (fun k => .vop (.add .h8 (rV k) (rV k) (rL k))) ++ ([.subImm .x .x7 .x7 1] : List Instr)))

/-- The sums `k` of a group added to those of all windows. -/
def flush (k : Nat) : List Instr :=
  [.vop (.add .s4 (rA k) (rA k) (rV k)), .vop (.shift .usra .s4 (rO k) (rV k) 16)]

/-- At most `x4` windows of the `x8` left. -/
def group : Prog isa :=
  .seq (.block Small.count) (.seq (.loop (.block win) (.nonzero .x .x7)) (.block ((List.range 4).flatMap flush)))

/-- The words of the sums `k`, in order. -/
def split (k : Nat) : List Instr :=
  [.vop (.shift .shl .s4 .v0 (rO k) 16), .vop (.sub .s4 .v0 (rA k) .v0), .vop (.perm .zip1 .s4 (rA k) .v0 (rO k)),
    .vop (.perm .zip2 .s4 (rO k) .v0 (rO k))]

/-! ## The hints -/

/-- Coefficients `4 j` to `4 j + 3` of the pass. -/
def check (j : Nat) : List Instr :=
  [.vop (.add .s4 .v0 (rD j) .v27), .vop (.cmp .hs .s4 .v0 .v0 .v28), .vop (.logic .orr .v30 .v30 .v0),
    .ldrq .v1 .x5 (16 * j), .ldrq .v2 .x6 (16 * j), .vop (.add .s4 .v3 (rD j) .v1),
    .vop (.sub .s4 .v4 .v24 .v3), .vop (.sub .s4 .v5 .v3 .v26), .vop (.logic .orr .v4 .v4 .v5),
    .vop (.shift .sshr .s4 .v4 .v4 31), .vop (.cmeq .s4 .v5 .v3 .v26), .vop (.cmeq .s4 .v2 .v2 .v25),
    .vop (.logic .bic .v5 .v5 .v2), .vop (.logic .orr .v4 .v4 .v5), .vop (.shift .ushr .s4 .v4 .v4 31),
    .strq .v4 .x5 (16 * j), .vop (.add .s4 .v29 .v29 .v4)]

/-- Back to the first window, and on to the next 32 coefficients. -/
def next : List Instr :=
  [.addImm .x .x5 .x5 128, .addImm .x .x6 .x6 128, .lsl .x .x9 .x3 2, .sub .x .x1 .x1 .x9, .addImm .x .x2 .x2 64,
    .subImm .x .x10 .x10 1]

/-- 32 coefficients. -/
def pass : Prog isa :=
  .seq (.block start) (.seq (.loop group (.nonzero .x .x8))
    (.block ((List.range 4).flatMap split ++ ((List.range 8).flatMap check ++ next))))

/-- The flags and the counts to `x0`. -/
def finish : List Instr :=
  [.umov .w .x0 .v30 0, .umov .w .x9 .v30 1, .logic .orr .w .x0 .x0 .x9,
    .umov .w .x9 .v30 2, .logic .orr .w .x0 .x0 .x9, .umov .w .x9 .v30 3,
    .logic .orr .w .x0 .x0 .x9, .addImm .w .x0 .x0 1, .lsl .x .x0 .x0 32,
    .umov .w .x9 .v29 0, .umov .w .x10 .v29 1, .add .w .x9 .x9 .x10,
    .umov .w .x10 .v29 2, .add .w .x9 .x9 .x10, .umov .w .x10 .v29 3,
    .add .w .x9 .x9 .x10, .logic .orr .x .x0 .x0 .x9]

/-- `vg_mldsa_hint_t0` -/
def hintT0 : Prog isa :=
  .seq table (.seq (.block consts) (.seq (.loop pass (.nonzero .x .x10)) (.block finish)))

end VG.Impl.MlDsa.AArch64.Optimized.T0
