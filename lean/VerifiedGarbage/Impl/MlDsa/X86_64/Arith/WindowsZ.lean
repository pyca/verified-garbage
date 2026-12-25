module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Small

/-!
# ML-DSA on x86-64: multiplying by the challenge with AVX-512

`vg_mldsa_add_windows_avx512` and `vg_mldsa_windows_avx512` do what
`Small.addWindows` and `Small.windows` do, but with tables (`Small.smallTableH`)
that hold two coefficients in a byte, at the positions `p` (the lower half) and
`p + 128` (the upper), so that two registers of 64 bytes hold a window.

Half a byte cannot hold `b - s` for each `s` that unpacks: the table holds
`b - s - k`, for `k` of 3 (`η = 2`) or 7 (`η = 4`), so that what it holds is
less than 8 or 16. `windows` counts, for each coefficient, the windows that hold
`-s` there, which are public, and writes what `addWindows` adds to make up for
it: `k` for each, less the bias.

`addWindows` adds the windows, two at once for `η = 2`, whose sums fit in half a
byte, to two or three sums in turn, each of the bytes modulo 256 (`S`), whose
lower halves are right, and of the bytes shifted right by 4 bits (`H`). At the
end each takes from the other what does not belong to it (`split`), which leaves
the sums of the 64 coefficients of a register in its bytes. The doublewords of a
register are then put in the order (`vpermt2d`) in which byte shuffles
(`vpshufb`) make doublewords of 16 consecutive coefficients (`out`). Added to
the polynomial, they are reduced to `[0, q)` with two unsigned minimums.

The shuffles' selectors, the masks and `q` are rows of a table (`tab`).
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Arith.WindowsZ

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_)

/-! ## The table -/

/-- A row of 64 bytes: the 16 bytes `lo`, `hi` (as quadwords) in each lane. -/
def row (lo hi : BitVec 64) : List (BitVec 64) := [lo, hi, lo, hi, lo, hi, lo, hi]

/-- The rows: the selectors of the bytes of each doubleword of a lane to
doublewords (`0` to `3`), `q` in every doubleword (`4`); what `S` (`5`) and `H` (`6`) start from;
the masks of the upper halves of all bytes (`7`) and of all but the highest of
each quadword (`8`); and the order of the doublewords (`9`). -/
def tab : List (BitVec 64) :=
  row 0x8080800180808000 0x8080800380808002 ++ row 0x8080800580808004 0x8080800780808006 ++
    row 0x8080800980808008 0x8080800b8080800a ++ row 0x8080800d8080800c 0x8080800f8080800e ++
    row 0x007fe001007fe001 0x007fe001007fe001 ++
    row 0x1010101010101010 0x1010101010101010 ++ row 0x0010101010101010 0x0010101010101010 ++
    row 0xf0f0f0f0f0f0f0f0 0xf0f0f0f0f0f0f0f0 ++ row 0x00f0f0f0f0f0f0f0 0x00f0f0f0f0f0f0f0 ++
    [0x0000000400000000, 0x0000000c00000008, 0x0000000500000001, 0x0000000d00000009,
      0x0000000600000002, 0x0000000e0000000a, 0x0000000700000003, 0x0000000f0000000b]

/-- The name of the table. -/
def tbl : String := "VG_MLDSA_ADD_WINDOWS_AVX512"

/-- Row `k` of the table, from `rax`, to `d`. -/
def trow (d : XReg) (k : Nat) : Instr := .vmovdqu32Tbl d (at_ .rax (64 * k)) tbl tab

/-- The row of the table `r11` bytes from `rax`, to `d`. -/
def tsel (d : XReg) : Instr := .vmovdqu32Tbl d { base := .rax, index := some .r11 } tbl tab

/-! ## Instructions -/

/-- `op d, a, b`. -/
def zb (op : ZBinOp) (d a b : XReg) : Instr := .zop (.zbin op d a b)

/-- `op d, a, n`. -/
def zs (op : ZShiftOp) (d a : XReg) (n : BitVec 8) : Instr := .zop (.vshift op d a n)

/-- `[b + r11 + o]` -/
def ix (b : Reg) (o : Nat) : MemOp := { base := b, index := some .r11, disp := o }

/-! ## The sums of bytes -/

/-- The register of the sum `a`, of three, of the coefficients from `64 r`: of
`S` for `r` of 0 and 1, and of `H` for 2 and 3. -/
def rS (a r : Nat) : XReg :=
  [XReg.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11].getD (4 * a + r) .xmm0

/-- `xmm12`, 64 bytes, added to the sum `a`. -/
def addTo (a k : Nat) : List Instr :=
  [zb .vpaddb (rS a k) (rS a k) .xmm12, zs .vpsrlq .xmm12 .xmm12 4, zb .vpaddb (rS a (k + 2)) (rS a (k + 2)) .xmm12]

/-- The registers of the addresses of windows. -/
def wR (i : Nat) : Reg := [Reg.rax, .r11, .rcx, .r9].getD i .rax

/-- The addresses of the first `n` windows from `rsi`. -/
def ptrs (n : Nat) : List Instr :=
  (List.range n).flatMap fun i => [.mov32 (wR i) (.mem (at_ .rsi (4 * i))), .alu .add (wR i) (.reg .rdx)]

/-- The window at `wR i` added to the sum `a`. -/
def one (a i : Nat) : List Instr :=
  (List.range 2).flatMap fun k => .vmovdqu32Load .xmm12 (at_ (wR i) (64 * k)) :: addTo a k

/-- The windows at `wR i` and `wR (i + 1)` added to the sum `a`. -/
def pair (a i : Nat) : List Instr :=
  (List.range 2).flatMap fun k => [.vmovdqu32Load .xmm12 (at_ (wR i) (64 * k)), .vmovdqu32Load .xmm13 (at_ (wR (i + 1)) (64 * k)),
    zb .vpaddb .xmm12 .xmm12 .xmm13] ++ addTo a k

/-- `n` windows taken from the `r10` left, and whether as many are left. -/
def next (n : Nat) : List Instr :=
  [.alu .add .rsi (.imm (BitVec.ofNat 32 (4 * n))), .alu .sub .r10 (.imm (BitVec.ofNat 32 n)), .alu .cmp .r10 (.imm (BitVec.ofNat 32 n))]

/-- The number of windows added in a step, and of those that may be left at the end. -/
def step (η : Nat) : Nat := bif η == 2 then 4 else 3
@[inherit_doc step] def left (η : Nat) : Nat := bif η == 2 then 3 else 1

/-- The windows of a step, for `η = 2` in pairs. -/
def adds (η : Nat) : List Instr := bif η == 2 then pair 0 0 ++ pair 1 2 else one 0 0 ++ (one 1 1 ++ one 2 2)

/-- Those left. -/
def addsLeft (η : Nat) : List Instr := bif η == 2 then pair 0 0 ++ one 1 2 else one 0 0

/-- The windows, `step η` at a time and then the `left η` left, if there are any. -/
def windowsSum (η : Nat) : Prog isa :=
  .seq (.loop (.seq (.block (ptrs (step η))) (.block (adds η ++ next (step η)))) .ae)
    (.seq (.block [.alu .test .r10 (.reg .r10)])
      (.ite .e (.block []) (.seq (.block (ptrs (left η))) (.block (addsLeft η)))))

/-! ## The sums' halves -/

/-- The upper halves' part of the 64 bytes `k` of the sum `a` taken from `S`, and
the lower halves' from `H`. -/
def split (a k : Nat) : List Instr :=
  [zs .vpsrlq .xmm12 (rS a k) 4, zb .vpandnq .xmm12 .xmm12 .xmm14, zb .vpaddb (rS a (k + 2)) (rS a (k + 2)) .xmm12,
    zs .vpsllq .xmm12 (rS a (k + 2)) 4, zb .vpandnq .xmm12 .xmm12 .xmm13, zb .vpaddb (rS a k) (rS a k) .xmm12]

/-- The doublewords of a register in order. -/
def order (a r : Nat) : Instr := .zop (.vpermt2d (rS a r) .xmm14 (rS a r))

/-- The sums' halves, in order. -/
def mid (n : Nat) : List Instr :=
  [.leaSym .rax tbl, trow .xmm13 7, trow .xmm14 8] ++ ((List.range n).flatMap (fun a => split a 0 ++ split a 1) ++
    ([trow .xmm14 9] ++ ((List.range n).flatMap (fun a => (List.range 4).map (order a)) ++
      ([trow .xmm15 4, .mov32 .r11 (.imm 0)] : List Instr))))

/-! ## The sums added to `f` -/

/-- Sixteen coefficients from `64 r + r11 / 4` on. -/
def out (n r : Nat) : List Instr :=
  zb .vpshufb .xmm12 (rS 0 r) .xmm14 ::
    ((List.range (n - 1)).flatMap (fun a => [zb .vpshufb .xmm13 (rS (a + 1) r) .xmm14, zb .vpaddd .xmm12 .xmm12 .xmm13]) ++
      ([.vmovdqu32Load .xmm13 (ix .r8 (256 * r)), zb .vpaddd .xmm12 .xmm12 .xmm13,
        .vmovdqu32Load .xmm13 (ix .rdi (256 * r)), zb .vpaddd .xmm12 .xmm12 .xmm13,
        zb .vpaddd .xmm13 .xmm12 .xmm15, zb .vpminud .xmm12 .xmm12 .xmm13, zb .vpsubd .xmm13 .xmm12 .xmm15,
        zb .vpminud .xmm12 .xmm12 .xmm13, .vmovdqu32Store (ix .rdi (256 * r)) .xmm12] : List Instr))

/-- Sixteen coefficients of each 64. -/
def outs (n : Nat) : List Instr :=
  tsel .xmm14 :: ((List.range 4).flatMap (out n) ++ ([.alu .add .r11 (.imm 64), .alu .cmp .r11 (.imm 256)] : List Instr))

/-- The count of windows, and `r8` the address of what makes up for the table: 1376 bytes after `w` for an odd
`group`, and otherwise 1024 bytes on. -/
def args : List Instr :=
  [.mov .r10 (.reg .rcx), .alu .and .r8 (.imm 1), .shift .shl .r8 10, .mov .rax (.reg .rsi), .alu .add .rax (.imm 2400),
    .alu .sub .rax (.reg .r8), .mov .r8 (.reg .rax)]

/-- The sums start. -/
def init (n : Nat) : List Instr :=
  .leaSym .rax tbl :: (List.range n).flatMap (fun a => [trow (rS a 0) 5, trow (rS a 1) 5, trow (rS a 2) 6, trow (rS a 3) 6])

/-- With `n` sums. -/
def body (η n : Nat) : Prog isa :=
  .seq (.block (args ++ init n)) (.seq (windowsSum η) (.seq (.block (mid n)) (.loop (.block (outs n)) .ne)))

/-- `vg_mldsa_add_windows_avx512(f = rdi, w = rsi, e = rdx, tau = rcx, group = r8)`: `group` is more than 16 for
`η = 2`, and odd where `e` is the table's address, not 256 bytes after it. What `windows` writes to `b` is
1376 bytes after `w`. -/
def addWindows : Prog isa :=
  .seq (.block [.alu .cmp .r8 (.imm 16)])
    (.seq (.ite .b (body 4 3) (body 2 2)) (.block [.vop .vzeroupper]))

/-! ## The windows of a challenge, and the counts -/

/-- The selectors of `vpshufb` for `cntBody`: the byte 1 for 127, and -1 for 1 (`xmm4`);
the last byte everywhere (`xmm5`). -/
def cntTab : List (BitVec 64) :=
  [0x000000000000ff00, 0x0100000000000000, 0x000000000000ff00, 0x0100000000000000,
    0x0f0f0f0f0f0f0f0f, 0x0f0f0f0f0f0f0f0f, 0x0f0f0f0f0f0f0f0f, 0x0f0f0f0f0f0f0f0f]

/-- Its name. -/
def cntTbl : String := "VG_MLDSA_WINDOWS_AVX512"

/-- `op d, a, b` on 128 bits. -/
def vb (op : VBinOp) (d a b : XReg) : Instr := .vop (.vbin op .l128 d a b)

/-- `xmm0` plus itself moved up by `n` bytes. -/
def pre (n : Nat) : List Instr := [.vop (.vshift .pslldq .l128 .xmm1 .xmm0 (BitVec.ofNat 8 n)), vb .vpaddb .xmm0 .xmm0 .xmm1]

/-- For each of 16 coefficients, how many of those up to it are -1, less how many are 1,
to `[r11]`: `vpackssdw` and `vpacksswb` make 127 of `q - 1`. `xmm6` holds the last of these. -/
def cntBody : List Instr :=
  ([.vmovdquLoad .l128 .xmm0 (at_ .rdi 0), .vmovdquLoad .l128 .xmm1 (at_ .rdi 16), .vmovdquLoad .l128 .xmm2 (at_ .rdi 32),
      .vmovdquLoad .l128 .xmm3 (at_ .rdi 48), vb .vpackssdw .xmm0 .xmm0 .xmm1, vb .vpackssdw .xmm2 .xmm2 .xmm3,
      vb .vpacksswb .xmm0 .xmm0 .xmm2, vb .vpshufb .xmm0 .xmm4 .xmm0] : List Instr) ++
    (pre 1 ++ (pre 2 ++ (pre 4 ++ (pre 8 ++
      ([vb .vpaddb .xmm0 .xmm0 .xmm6, vb .vpshufb .xmm6 .xmm0 .xmm5, .vmovdquStore .l128 (at_ .r11 0) .xmm0,
        .alu .add .rdi (.imm 64), .alu .add .r11 (.imm 16), .alu .sub .r10 (.imm 1)] : List Instr)))))

/-- `d ← s` in every doubleword. -/
def zall (d : XReg) (s : Reg) : List Instr := [.vop (.vmovq d s), .zop (.vpbroadcastq d d), .zop (.vpshufd d d 0)]

/-- The table, `cntBody`'s sum of 0, and its pointers. -/
def cntInit : List Instr :=
  [.leaSym .rax cntTbl, .vmovdquTbl .xmm4 (at_ .rax 0) cntTbl cntTab, .vmovdquTbl .xmm5 (at_ .rax 32) cntTbl cntTab,
    vb .vpxor .xmm6 .xmm6 .xmm6, .mov .r11 (.reg .rdx), .alu .add .r11 (.imm 1792), .mov32 .r10 (.imm 16)]

/-- The byte `xmm6` is how many coefficients are -1, less how many are 1: with `tau` (`rcx`), it gives how many are 1,
which `xmm6` then has in each byte. `xmm4` is `k` in each doubleword, `xmm5` the bias, and `xmm7` `k tau - 2 bias`. -/
def cntMid : List Instr :=
  [.vmovqR .rax .xmm6, .mov .r10 (.reg .rcx), .alu .sub .r10 (.reg .rax), .alu .and .r10 (.imm 255), .shift .shr .r10 1,
    .mov32 .rax (.imm 0x01010101), .imul .r10 .rax] ++ (zall .xmm6 .r10 ++ (zall .xmm4 .r8 ++ (zall .xmm5 .r9 ++
      (([.imul .rcx .r8, .alu .sub .rcx (.reg .r9), .alu .sub .rcx (.reg .r9)] : List Instr) ++ (zall .xmm7 .rcx ++
        ([.leaSym .rax tbl, trow .xmm8 9, trow .xmm9 0, trow .xmm10 1, trow .xmm11 2, trow .xmm12 3,
          .alu .sub .r11 (.imm 256), .mov32 .r10 (.imm 4)] : List Instr))))))

/-- What sixteen coefficients, those that `sel` selects of `xmm0`, add for the table, and for it 256 bytes on. -/
def cntPut (sel : XReg) (o : Nat) : List Instr :=
  [zb .vpshufb .xmm1 .xmm0 sel, zb .vpmulld .xmm1 .xmm1 .xmm4, zb .vpsubd .xmm1 .xmm1 .xmm5, .vmovdqu32Store (at_ .rdx o) .xmm1,
    zb .vpsubd .xmm1 .xmm7 .xmm1, .vmovdqu32Store (at_ .rdx (o + 1024)) .xmm1]

/-- Those of 64 coefficients. -/
def cntPuts : List Instr :=
  ([.vmovdqu32Load .xmm0 (at_ .r11 0), zb .vpaddb .xmm0 .xmm0 .xmm6, .zop (.vpermt2d .xmm0 .xmm8 .xmm0)] : List Instr) ++
    (cntPut .xmm9 0 ++ (cntPut .xmm10 64 ++ (cntPut .xmm11 128 ++ (cntPut .xmm12 192 ++
      ([.alu .add .r11 (.imm 64), .alu .add .rdx (.imm 256), .alu .sub .r10 (.imm 1)] : List Instr)))))

/-- `vg_mldsa_windows_avx512(c = rdi, w = rsi, b = rdx, tau = rcx, k = r8, bias = r9)`: the offsets of the windows to
`w`, as `Small.windows` writes them, and to `b`, for each coefficient, `k` times the number of windows that hold `-s`
there, less `bias`, and then `k` times that of those that hold `s`, less `bias`. -/
def windows : Prog isa :=
  .seq (.block cntInit) (.seq (.loop (.block cntBody) .ne) (.seq (.block cntMid) (.seq (.loop (.block cntPuts) .ne)
    (.seq (.block [.alu .sub .rdi (.imm 1024), .vop .vzeroupper]) Small.windows))))

end VG.Impl.MlDsa.X86_64.Arith.WindowsZ
