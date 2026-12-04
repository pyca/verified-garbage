module

public import VerifiedGarbage.Impl.Mont.AArch64

/-!
# ML-DSA on AArch64: multiplying by the challenge without the NTT

The challenge `c` has `τ` nonzero coefficients, all `±1`, so `c · s` is a sum
of `τ` polynomials `±Xⁱ · s`. For `s` with coefficients in `[-b, b]`, the table
of `s` is the 1024 bytes `b - s, b + s, b - s, b + s` (256 of each), in which
the coefficients of `±Xⁱ · s`, each plus `b`, are the 256 bytes from `256 - i`
(`+`) or `512 - i` (`-`): a *window*.

* `smallTable η` (`vg_mldsa_small_table{2,4}(v = x0, e = x1)`) writes the table
  of the polynomial packed at `v`, with `b = 5` for `η = 2` and `b = 11` for
  `η = 4`: any bytes at `v` unpack to coefficients in `[-b, b]`. It takes eight
  coefficients at a time, spread to the bytes of a register.
* `windows` (`vg_mldsa_windows(c = x0, w = x1)`) writes the offsets of the
  windows of the challenge `c`, as `u32`s.
* `sumWindows` (`vg_mldsa_sum_windows(f = x0, w = x1, e = x2, tau = x3, group =
  x4, bias = x5)`) writes the sum of the `tau` windows at the offsets at `w`, less
  `bias = b · tau`, as the signed 32-bit coefficients of `f`: 64 at a time. Four
  registers add the bytes of the windows as halfwords, at most `group` windows at
  a time, so that no byte reaches 256; then the halfwords, and the odd bytes
  alone, are added to the sums (`flush`), from which the even bytes' sums follow
  at the end (`fin`).

The offsets depend on the challenge, which is not secret; every other address,
and every branch, depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized.Small

open VG.AArch64
open VG.Impl.Mont.AArch64 (const64)

/-! ## The sum of windows -/

/-- The register `k` of the halfwords of the windows, of their sums, and of the sums of the odd bytes. -/
def rA (k : Nat) : VReg := [VReg.v0, .v1, .v2, .v3].getD k .v0
@[inherit_doc rA] def rT (k : Nat) : VReg := [VReg.v16, .v17, .v18, .v19].getD k .v16
@[inherit_doc rA] def rO (k : Nat) : VReg := [VReg.v20, .v21, .v22, .v23].getD k .v20

/-- The register a load `k` of a window goes to. -/
def rL (k : Nat) : VReg := [VReg.v4, .v5, .v6, .v7].getD k .v4

/-- `d ← d + n`, of halfwords. -/
def addH (d n : VReg) : Instr := .vop (.add .h8 d d n)

/-- `x6`: the address of the next window. -/
def winA : List Instr := [.ldr .w .x6 .x1 0, .addImm .x .x1 .x1 4, .add .x .x6 .x6 .x2]

/-- A window added to the halfwords. -/
def win : List Instr :=
  winA ++ (([.ldpq .v4 .v5 .x6 0, .ldpq .v6 .v7 .x6 32] : List Instr) ++
    ((List.range 4).map (fun k => addH (rA k) (rL k)) ++ ([.subImm .x .x7 .x7 1] : List Instr)))

/-- The halfwords of `rA k` added to the sums `k`. -/
def flush (k : Nat) : List Instr :=
  [addH (rT k) (rA k), .vop (.shift .ushr .h8 (rA k) (rA k) 8), addH (rO k) (rA k)]

/-- `x7 = min x4 x8` windows next, of the `x8` left. -/
def count : List Instr :=
  [.vop (.movi0 .v0), .vop (.movi0 .v1), .vop (.movi0 .v2), .vop (.movi0 .v3), .subs .x .x9 .x8 .x4, .csel .x .x7 .x4 .x8, .sub .x .x8 .x8 .x7]

/-- At most `x4` windows of the `x8` left. -/
def group : Prog isa :=
  .seq (.block count) (.seq (.loop (.block win) (.nonzero .x .x7)) (.block ((List.range 4).flatMap flush)))

/-- The sums `k` to `f`. -/
def fin (k : Nat) : List Instr :=
  [.vop (.shift .shl .h8 .v0 (rO k) 8), .vop (.sub .h8 .v0 (rT k) .v0),
    .vop (.perm .zip1 .h8 .v1 .v0 (rO k)), .vop (.perm .zip2 .h8 .v2 .v0 (rO k)),
    .vop (.perm .zip1 .h8 .v3 .v1 .v25), .vop (.perm .zip2 .h8 .v4 .v1 .v25),
    .vop (.perm .zip1 .h8 .v5 .v2 .v25), .vop (.perm .zip2 .h8 .v6 .v2 .v25),
    .vop (.sub .s4 .v3 .v3 .v24), .vop (.sub .s4 .v4 .v4 .v24), .vop (.sub .s4 .v5 .v5 .v24), .vop (.sub .s4 .v6 .v6 .v24),
    .stpq .v3 .v4 .x0 (64 * k), .stpq .v5 .v6 .x0 (64 * k + 32)]

/-- The sums to zero, and all the windows left. -/
def zero : List Instr :=
  ((List.range 4).flatMap fun k => [.vop (.movi0 (rT k)), .vop (.movi0 (rO k))]) ++ ([.addImm .x .x8 .x3 0] : List Instr)

/-- Back to the first window, and on to the next 64 coefficients. -/
def next : List Instr :=
  [.lsl .x .x6 .x3 2, .sub .x .x1 .x1 .x6, .addImm .x .x2 .x2 64, .addImm .x .x0 .x0 256, .subImm .x .x10 .x10 1]

/-- 64 coefficients. -/
def pass : Prog isa :=
  .seq (.block zero) (.seq (.loop group (.nonzero .x .x8)) (.block ((List.range 4).flatMap fin ++ next)))

/-- `vg_mldsa_sum_windows` -/
def sumWindows : Prog isa :=
  .seq (.block [.vop (.dup .s4 .v24 .x5), .vop (.movi0 .v25), .movz .x .x10 4 0]) (.loop pass (.nonzero .x .x10))

/-! ## The windows of a challenge -/

/-- The offset `x2 - i + 256 (c[i] = q - 1)` of the window of `c[i]` to `[x1]`, which is kept if `c[i] ≠ 0`. -/
def offBody : List Instr :=
  [.ldr .w .x6 .x0 0, .addImm .x .x0 .x0 4, .lsr .x .x7 .x6 14, .logic .and .x .x7 .x7 .x4, .add .x .x7 .x7 .x2, .str .w .x7 .x1 0,
    .add .x .x6 .x6 .x3, .lsr .x .x6 .x6 30, .logic .and .x .x6 .x6 .x5, .add .x .x1 .x1 .x6, .subImm .x .x2 .x2 1]

/-- `vg_mldsa_windows` -/
def windows : Prog isa :=
  .seq (.block [.movz .x .x2 256 0, .movz .x .x3 0xffff 0, .movk .x .x3 0xffff 1, .movz .x .x4 256 0, .movz .x .x5 4 0])
    (.loop (.block offBody) (.nonzero .x .x2))

/-! ## The table of a secret polynomial -/

/-- `x7 ← (x7 | x7 << n) & m`. -/
def spr (n : Nat) (m : Reg) : List Instr := [.lsl .x .x8 .x7 n, .logic .orr .x .x7 .x7 .x8, .logic .and .x .x7 .x7 m]

/-- The next eight coefficients' bits to `x7`. -/
def bits (η : Nat) : List Instr :=
  bif η == 2 then [.ldrb .x7 .x0 0, .ldrb .x8 .x0 1, .ldrb .x9 .x0 2, .lsl .x .x8 .x8 8, .lsl .x .x9 .x9 16,
    .logic .orr .x .x7 .x7 .x8, .logic .orr .x .x7 .x7 .x9, .addImm .x .x0 .x0 3]
  else [.ldr .w .x7 .x0 0, .addImm .x .x0 .x0 4]

/-- The bytes of eight coefficients of the table: `b + s` (`x5` and the bits), and `b - s` (`x4` less the bits). -/
def tabBody (η : Nat) : List Instr :=
  bits η ++ (bif η == 2 then spr 20 .x2 ++ spr 10 .x3 ++ spr 5 .x4 else spr 16 .x2 ++ spr 8 .x3 ++ spr 4 .x4) ++
    ([.sub .x .x8 .x4 .x7, .add .x .x7 .x7 .x5, .str .x .x7 .x1 0, .str .x .x8 .x1 256,
      .str .x .x7 .x1 512, .str .x .x8 .x1 768, .addImm .x .x1 .x1 8, .subImm .x .x6 .x6 1] : List Instr)

/-- The masks and the bytes added. -/
def cts (η : Nat) : List Instr :=
  bif η == 2 then const64 .x2 0x00000fff00000fff ++ const64 .x3 0x003f003f003f003f ++ const64 .x4 0x0707070707070707 ++ const64 .x5 0x0303030303030303
  else const64 .x2 0x0000ffff0000ffff ++ const64 .x3 0x00ff00ff00ff00ff ++ const64 .x4 0x0f0f0f0f0f0f0f0f ++ const64 .x5 0x0707070707070707

/-- `vg_mldsa_small_table{2,4}` -/
def smallTable (η : Nat) : Prog isa :=
  .seq (.block (cts η ++ ([.movz .x .x6 32 0] : List Instr))) (.loop (.block (tabBody η)) (.nonzero .x .x6))

end VG.Impl.MlDsa.AArch64.Optimized.Small
