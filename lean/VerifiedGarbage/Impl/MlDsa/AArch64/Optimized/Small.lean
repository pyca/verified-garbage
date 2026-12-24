module

public import VerifiedGarbage.Impl.Mont.AArch64

/-!
# ML-DSA on AArch64: multiplying by the challenge without the NTT

The challenge `c` has `τ` nonzero coefficients, all `±1`, so `c · s` is a sum
of `τ` polynomials `±Xⁱ · s`. A packed coefficient of `s` is `v = η - s`, at most
`M = 7` for `η = 2` and `15` for `η = 4`. The table of two polynomials is the
768 bytes `v, M - v, v` (256 of each), a polynomial in each half of a byte, in
which the coefficients of `±Xⁱ · s` are the 256 bytes from `256 - i` (`+`) or
`512 - i` (`-`): a *window*. Each is off by `η` or `M - η`, as its byte is `v` or
`M - v`, which the coefficients of `c` decide. For `η = 2` a window of zeros
follows, at 768.

* `smallTable η` (`vg_mldsa_small_table{2,4}(v = x0, v' = x1, e = x2)`) writes the
  table of the polynomials packed at `v` and `v'`. It takes eight coefficients at
  a time, spread to the bytes of a register.
* `windows` (`vg_mldsa_windows(c = x0, w = x1, b = x2, base = x3, d = x4)`) writes
  the offsets of the windows of the challenge `c` and then 768, as `u32`s, and to
  `b` 256 halfwords, what a sum of windows starts from: `base`, less `d` for each
  window whose coefficient is an `M - v`. It finds the nonzero coefficients from
  a mask of 64 at a time.
* `sumWindows η` (`vg_mldsa_sum_windows{2,4}(f = x0, w = x1, e = x2, steps = x3,
  group = x4, b = x5)`) adds the windows at the offsets at `w`, two a step for
  `η = 2` and one for `η = 4`, to the halfwords at `b` and writes the sums, less
  4096, as the signed 32-bit coefficients of the two polynomials at `f`: 32 of each
  at a time. It adds the bytes of at most `group` steps, and apart from them their
  upper halves, so that these sums stay below 256 (`win`). The sums of the lower
  halves are what is left, modulo 256 (`flush`).

The offsets depend on the challenge, which is not secret; every other address,
and every branch, depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized.Small

open VG.AArch64
open VG.Impl.Mont.AArch64 (const64)

/-! ## The sum of windows -/

/-- The bytes `k` of the windows, summed modulo 256, and the sums of their upper halves. -/
def rG (k : Nat) : VReg := [VReg.v0, .v1].getD k .v0
@[inherit_doc rG] def rH (k : Nat) : VReg := [VReg.v2, .v3].getD k .v2

/-- The register a load `k` of a window goes to. -/
def rL (k : Nat) : VReg := [VReg.v4, .v5].getD k .v4

/-- The sums `k`, of eight coefficients, of polynomial `i`. -/
def rT (i k : Nat) : VReg := [VReg.v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23].getD (4 * i + k) .v16

/-- `d`: the address of the next window. -/
def winA (d : Reg) : List Instr := [.ldr .w d .x1 0, .addImm .x .x1 .x1 4, .add .x d d .x2]

/-- The next window to `v4` and `v5`; for `η = 2`, whose halves of bytes are at most 7, the sum of the next two. -/
def fetch (η : Nat) : List Instr :=
  winA .x6 ++ bif η == 2 then winA .x9 ++ [.ldpq .v4 .v5 .x6 0, .ldpq .v6 .v7 .x9 0, .vop (.add .b16 .v4 .v4 .v6), .vop (.add .b16 .v5 .v5 .v7)]
    else [.ldpq .v4 .v5 .x6 0]

/-- These added to the bytes. -/
def win (η : Nat) : List Instr :=
  fetch η ++ ((List.range 2).flatMap (fun k => [.vop (.add .b16 (rG k) (rG k) (rL k)), .vop (.shift .usra .b16 (rH k) (rL k) 4)]) ++
    ([.subImm .x .x7 .x7 1] : List Instr))

/-- The bytes `k` added to the sums. -/
def flush (k : Nat) : List Instr :=
  [.vop (.shift .shl .b16 .v4 (rH k) 4), .vop (.sub .b16 (rG k) (rG k) .v4),
    .vop (.uaddw false (rT 0 (2 * k)) (rT 0 (2 * k)) (rG k)), .vop (.uaddw true (rT 0 (2 * k + 1)) (rT 0 (2 * k + 1)) (rG k)),
    .vop (.uaddw false (rT 1 (2 * k)) (rT 1 (2 * k)) (rH k)), .vop (.uaddw true (rT 1 (2 * k + 1)) (rT 1 (2 * k + 1)) (rH k))]

/-- `x7 = min x4 x8` windows next, of the `x8` left. -/
def count : List Instr :=
  [.vop (.movi0 .v0), .vop (.movi0 .v1), .vop (.movi0 .v2), .vop (.movi0 .v3), .subs .x .x9 .x8 .x4, .csel .x .x7 .x4 .x8, .sub .x .x8 .x8 .x7]

/-- At most `x4` windows of the `x8` left. -/
def group (η : Nat) : Prog isa :=
  .seq (.block count) (.seq (.loop (.block (win η)) (.nonzero .x .x7)) (.block ((List.range 2).flatMap flush)))

/-- The sums `k` of polynomial `i` to `p`. -/
def fin (p : Reg) (i k : Nat) : List Instr :=
  [.vop (.perm .zip1 .h8 .v4 (rT i k) .v25), .vop (.perm .zip2 .h8 .v5 (rT i k) .v25),
    .vop (.sub .s4 .v4 .v4 .v24), .vop (.sub .s4 .v5 .v5 .v24), .stpq .v4 .v5 p (32 * k)]

/-- The sums from the halfwords at `x5`, and all the windows left. -/
def start : List Instr :=
  [.ldpq .v16 .v17 .x5 0, .ldpq .v18 .v19 .x5 32] ++ (List.range 4).map (fun k => .vop (.mov (rT 1 k) (rT 0 k))) ++
    ([.addImm .x .x8 .x3 0] : List Instr)

/-- Back to the first window, and on to the next 32 coefficients. -/
def next (η : Nat) : List Instr :=
  [.lsl .x .x6 .x3 (bif η == 2 then 3 else 2), .sub .x .x1 .x1 .x6, .addImm .x .x2 .x2 32, .addImm .x .x5 .x5 64, .addImm .x .x0 .x0 128, .addImm .x .x11 .x11 128,
    .subImm .x .x10 .x10 1]

/-- 32 coefficients. -/
def pass (η : Nat) : Prog isa :=
  .seq (.block start) (.seq (.loop (group η) (.nonzero .x .x8))
    (.block ((List.range 4).flatMap (fin .x0 0) ++ ((List.range 4).flatMap (fin .x11 1) ++ next η))))

/-- `vg_mldsa_sum_windows{2,4}` -/
def sumWindows (η : Nat) : Prog isa :=
  .seq (.block [.movz .w .x9 4096 0, .vop (.dup .s4 .v24 .x9), .vop (.movi0 .v25), .addImm .x .x11 .x0 1024, .movz .x .x10 8 0])
    (.loop (pass η) (.nonzero .x .x10))

/-! ## The windows of a challenge, and what their sums start from -/

/-- The register of mask `k`: a byte for each of 16 coefficients. -/
def rK (k : Nat) : VReg := [VReg.v16, .v17, .v18, .v19].getD k .v16

/-- `v0` and the zeros in `v7` before it, `n` bytes further on, added to `v0`. -/
def prefixes (n : Nat) : List Instr := [.vop (.ext .v1 .v7 .v0 (16 - n)), .vop (.add .b16 .v0 .v0 .v1)]

/-- 16 coefficients, `0`, `1` or `q - 1`: 255 to the bytes of mask `k` of those that are not 0, the number of the
`q - 1`s taken off `v2`, and the sums of the coefficients up to each, from the last in `v4`, to `x5`. -/
def masks (k : Nat) : List Instr :=
  [.ldpq .v0 .v1 .x0 (64 * k), .ldpq .v3 .v5 .x0 (64 * k + 32), .vop (.perm .uzp1 .h8 .v0 .v0 .v1), .vop (.perm .uzp1 .h8 .v3 .v3 .v5),
    .vop (.perm .uzp1 .b16 .v1 .v0 .v3), .vop (.perm .uzp2 .b16 .v3 .v0 .v3), .vop (.shift .sshr .b16 .v3 .v3 7),
    .vop (.sub .b16 (rK k) .v3 .v1), .vop (.add .b16 .v2 .v2 .v3), .vop (.add .b16 .v0 .v1 .v3)] ++
    (prefixes 1 ++ (prefixes 2 ++ (prefixes 4 ++ (prefixes 8 ++
      ([.vop (.add .b16 .v4 .v4 .v0), .strq .v4 .x5 (16 * k), .vop (.dupE .b16 .v4 .v4 15)] : List Instr)))))

/-- The bits of pairs of bytes of `a` and `b` together, to `a`. -/
def pairs (a b : VReg) : List Instr := [.vop (.perm .uzp1 .b16 .v0 a b), .vop (.perm .uzp2 .b16 .v1 a b), .vop (.add .b16 a .v0 .v1)]

/-- A bit of `x6` for each of 64 coefficients that is not 0. -/
def gather : List Instr :=
  (List.range 4).map (fun k => .vop (.logic .and (rK k) (rK k) .v6)) ++
    (pairs .v16 .v17 ++ (pairs .v18 .v19 ++ (pairs .v16 .v18 ++ (pairs .v16 .v16 ++ ([.umov .x .x6 .v16 0] : List Instr)))))

/-- The offset `x8 - t + 256 (c[t] = q - 1)` of the window of the lowest bit `t` of `x6`, which is cleared. -/
def offBody : List Instr :=
  [.rbit .x .x7 .x6, .clz .x .x7 .x7, .subImm .x .x9 .x6 1, .logic .and .x .x6 .x6 .x9, .ldrR .w .x9 .x0 .x7 true, .sub .x .x7 .x8 .x7,
    .lsr .x .x9 .x9 14, .logic .and .x .x9 .x9 .x10, .add .x .x7 .x7 .x9, .str .w .x7 .x1 0, .addImm .x .x1 .x1 4]

/-- 64 coefficients. -/
def offs : Prog isa :=
  .seq (.block ((List.range 4).flatMap masks ++ gather))
    (.seq (.ite (.zero .x .x6) (.block []) (.loop (.block offBody) (.nonzero .x .x6)))
      (.block [.addImm .x .x0 .x0 256, .addImm .x .x5 .x5 64, .subImm .x .x8 .x8 64]))

/-- The next 16 halfwords from the bytes at `x5`. -/
def wide : List Instr :=
  [.ldrq .v0 .x5 0, .vop (.sub .b16 .v0 .v0 .v2), .vop (.perm .zip1 .b16 .v1 .v0 .v7), .vop (.perm .zip2 .b16 .v0 .v0 .v7),
    .vop (.mov .v4 .v3), .vop (.mulH .mls .v4 .v1 .v5), .vop (.mov .v6 .v3), .vop (.mulH .mls .v6 .v0 .v5), .stpq .v4 .v6 .x2 0,
    .addImm .x .x2 .x2 32, .addImm .x .x5 .x5 16, .subImm .x .x8 .x8 1]

/-- `vg_mldsa_windows` -/
def windows : Prog isa :=
  .seq (.block (const64 .x6 0x8040201008040201 ++ ([.vop (.dup .d2 .v6 .x6), .vop (.movi0 .v7), .vop (.movi0 .v2), .vop (.movi0 .v4),
      .addImm .x .x5 .x2 256, .movz .x .x8 256 0, .movz .x .x10 256 0] : List Instr)))
    (.seq (.loop offs (.nonzero .x .x8))
      (.seq (.block [.movz .x .x6 768 0, .str .w .x6 .x1 0, .vop (.addv .b16 .v2 .v2), .vop (.dupE .b16 .v2 .v2 0), .vop (.dup .h8 .v3 .x3),
          .vop (.dup .h8 .v5 .x4), .addImm .x .x5 .x2 256, .movz .x .x8 16 0])
        (.loop (.block wide) (.nonzero .x .x8))))

/-! ## The table of two secret polynomials -/

/-- `d ← (d | d << n) & m`. -/
def spr (d : Reg) (n : Nat) (m : Reg) : List Instr := [.lsl .x .x9 d n, .logic .orr .x d d .x9, .logic .and .x d d m]

/-- The next eight coefficients' bits at `p` to `d`. -/
def bits (η : Nat) (p d : Reg) : List Instr :=
  bif η == 2 then [.ldrb d p 0, .ldrb .x9 p 1, .ldrb .x10 p 2, .lsl .x .x9 .x9 8, .lsl .x .x10 .x10 16,
    .logic .orr .x d d .x9, .logic .orr .x d d .x10, .addImm .x p p 3]
  else [.ldr .w d p 0, .addImm .x p p 4]

/-- The next eight coefficients at `p`, to the bytes of `d`. -/
def spread (η : Nat) (p d : Reg) : List Instr :=
  bits η p d ++ (bif η == 2 then spr d 20 .x3 ++ spr d 10 .x4 ++ spr d 5 .x5 else spr d 16 .x3 ++ spr d 8 .x4 ++ spr d 4 .x5)

/-- The bytes of eight coefficients of the table: `v` (the bits), and `M - v` (`x6` less the bits). -/
def tabBody (η : Nat) : List Instr :=
  spread η .x0 .x7 ++ spread η .x1 .x8 ++
    ([.lsl .x .x8 .x8 4, .logic .orr .x .x7 .x7 .x8, .sub .x .x8 .x6 .x7, .str .x .x7 .x2 0, .str .x .x8 .x2 256,
      .str .x .x7 .x2 512] ++ ((bif η == 2 then [.strz .x2 768] else []) ++ ([.addImm .x .x2 .x2 8, .subImm .x .x11 .x11 1] : List Instr)))

/-- The masks, and `M` in every half of a byte. -/
def cts (η : Nat) : List Instr :=
  bif η == 2 then const64 .x3 0x00000fff00000fff ++ const64 .x4 0x003f003f003f003f ++ const64 .x5 0x0707070707070707 ++ const64 .x6 0x7777777777777777
  else const64 .x3 0x0000ffff0000ffff ++ const64 .x4 0x00ff00ff00ff00ff ++ const64 .x5 0x0f0f0f0f0f0f0f0f ++ const64 .x6 0xffffffffffffffff

/-- `vg_mldsa_small_table{2,4}` -/
def smallTable (η : Nat) : Prog isa :=
  .seq (.block (cts η ++ ([.movz .x .x11 32 0] : List Instr))) (.loop (.block (tabBody η)) (.nonzero .x .x11))

end VG.Impl.MlDsa.AArch64.Optimized.Small
