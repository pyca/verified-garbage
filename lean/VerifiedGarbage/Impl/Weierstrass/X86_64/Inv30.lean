module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv52

/-!
# P-384 on x86-64 with AVX2: inversion by packed divsteps

The inversion of `vg_inv6` (`Impl/Weierstrass/X86_64/Inv.lean`), with its
arguments where that function reads them, by the method of crypto-notes
(note 2, chapter 7): half-delta divsteps on packed words, passes of 26 + 25
steps, and the long numbers updated in the four 64-bit lanes of AVX2
registers, as thirteen limbs of 30 bits (crypto-notes' form "lanes",
`bench/ablations/methods/invert.h`).

* The steps: `A = 64 f` and `B = 128 g + 2^60` for the low bits of `f` and
  `g`, the counter `c` of the half-delta step. A step selects `A` or zero by
  bit 7 of `B` (`test`, `cmovz`): every instruction on secrets is on Intel's
  list of instructions with data operand independent timing.
* Between the two groups of a pass, the low words of the second group come
  from the first group's state and `γ = (g_h - g_0 f_0⁻¹ f_h) mod 2^25`; the
  first group's matrix from its rows by division modulo `2^32`.
* At the end of a pass the next pass's low words are `A L + 64 v₂ J mod 2^32`
  (and `B` likewise), for constants `L = 1 + 2^25 K`, `J = g_h' - g₀' K`,
  `K = f₀'⁻¹ f_h'` that the second group makes from the high parts of `f` and
  `g` after the first group: four products after the last step.
* The pass's matrix `M` (scale `2^51`), scaled to `2^60` and split as
  `lo + 2^30 hi`, updates the lanes `[f, g, d, e]`: limb `p - 2` of the result
  is the low 30 bits of `(sum_{p-1} >> 30) + next_{p-1} + x_p lo + x_p' lo' +
  t₀ m_p + t₁ m_{p-1}`, products by `vpmuldq`, sums held `2^62` larger so that
  the shift is logical; `t = t₀ + 2^30 t₁` makes `d`, `e` divisible by `2^60`.
  The update of a pass's matrix runs among the next pass's steps.
* The first pass begins at its second group, as if its first group had run
  no steps: the loop's body is the second group, the boundary and, but in its
  last turn, the first group and the hand-over: `18 · 25 + 17 · 26 = 892`
  steps, at least the 885 that 384 bits need.
* At the end `d`, negated if `f = -1`, plus `32 m`, is reduced by `2^19`
  into `[0, m)` as `vg_inv6_ifma` does (`Inv52.finish`): with
  `st = 2^19 R² mod m` (`seed`), the result is `R/x`.

The working space's words are those of `vg_inv6_ifma` (`Inv52.Cfg`): the
modulus at `mo`, the input at `x`, `2^19 R² mod m` at `st`, `-1/m mod 2^64` at
`minv`, and the result at `out`. The scratch is the working area, `FRAME`
bytes at `fb` in the working space: `rdi` points at it from the start to the
end (`Inv52.fr`, `Inv52.wsm`), so the code uses no stack, and nothing writes
`rbp`.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86_64.Inv30

open VG.X86_64

open Inv52 (Cfg fr wsm Rot stepCode group newton sext W8 w K60 CNT G0 FH GH FI GAM64 GAM128 G0B FIB U1 Q1
  V1 R1 AOLD BOLD)

variable (C : Cfg)

/-! ## Operands -/

/-- `ymm n`. -/
def vr (n : Nat) : XReg :=
  match n with
  | 0 => .xmm0 | 1 => .xmm1 | 2 => .xmm2 | 3 => .xmm3 | 4 => .xmm4 | 5 => .xmm5 | 6 => .xmm6 | 7 => .xmm7
  | 8 => .xmm8 | 9 => .xmm9 | 10 => .xmm10 | 11 => .xmm11 | 12 => .xmm12 | 13 => .xmm13 | 14 => .xmm14
  | _ => .xmm15

/-! ## The frame -/

/-- `vg_inv6_ifma`'s slots for the steps' scalar work (`K60` to `BOLD`, `Inv52`), then the boundary's
constants: `L`, `64 J`, `128 J` and `2^33 - 1`. -/
def LL : Nat := 136
def J64 : Nat := 144
def J128 : Nat := 152
def MASK33 : Nat := 160
/-- The first group's matrix's columns: `[u₁, v₁]`, `[q₁, r₁]` and the same exchanged. -/
def CA : Nat := 176
def CB : Nat := 192
def CAS : Nat := 208
def CBS : Nat := 224
/-- `2^62`, `2^62 - 2^32`, `2^30 - 1`, and in lanes 2 and 3 only `2^30 - 1` and `-1/m mod 2^30`. -/
def BIASV : Nat := 256
def NEXTB : Nat := 288
def MASKV : Nat := 320
def MASKDE : Nat := 352
def INVDE : Nat := 384
/-- The thirteen limbs of the lanes `[f, g, d, e]`. -/
def XV : Nat := 416
/-- The modulus's limbs, each in four quadwords. -/
def MV : Nat := 832
/-- The callee-saved `rbx`, `r12`, `r13` and `r15`. -/
def SAV : Nat := 1248
def FRAME : Nat := 1280

/-- The Montgomery radix of six words. -/
def R384 : Nat := 2 ^ 384

/-- The seed its caller stores at `st`: `2^19 R² mod m`. -/
def seed (m : Nat) : Nat := 2 ^ 19 * R384 ^ 2 % m

/-- The count of passes left, down by one, in `rax` (free between passes), which leaves `ZF` set
at zero: the count stays public, as a constant-time check sees it. -/
def cntDec : List Instr := [.mov .rax (.mem (fr CNT)), .alu .sub .rax (.imm 1), .store (fr CNT) .rax]

/-- `[rdi + XV + 32 j + 8 l]`: limb `j` of lane `l`. -/
def xl (j l : Nat) : MemOp := fr (XV + 32 * j + 8 * l)

/-! ## Vector registers -/

def LO0 : XReg := .xmm0
def LO1 : XReg := .xmm1
def HI0 : XReg := .xmm2
def HI1 : XReg := .xmm3
def T0 : XReg := .xmm4
def T1 : XReg := .xmm5
def SUM : XReg := .xmm6
def NXT : XReg := .xmm7
def XX : XReg := .xmm8
def YY : XReg := .xmm9
def PP : XReg := .xmm14
def QQ : XReg := .xmm11
def MASK : XReg := .xmm12
def RR : XReg := .xmm13

def vbin (op : VBinOp) (d a b : XReg) : Instr := .vop (.vbin op .l256 d a b)
def vbinM (op : VBinOp) (d a : XReg) (m : MemOp) : Instr := .vbinLoad op .l256 d a m
def vbin128 (op : VBinOp) (d a b : XReg) : Instr := .vop (.vbin op .l128 d a b)
def vbin128M (op : VBinOp) (d a : XReg) (m : MemOp) : Instr := .vbinLoad op .l128 d a m
def vshift (op : XShiftOp) (d a : XReg) (n : BitVec 8) : Instr := .vop (.vshift op .l256 d a n)
def vload (d : XReg) (m : MemOp) : Instr := .vmovdquLoad .l256 d m
def vstore (m : MemOp) (s : XReg) : Instr := .vmovdquStore .l256 m s

/-! ## The update of the lanes by the pass's matrix -/

/-- Piece `p` of `0 … 13`: `SUM` is limb `p`'s column, `NXT` the high
products of limb `p` for the next column; limb `p - 2` of the result goes to
the frame (and from piece 13 also limb 12, the top, signed). -/
def piece (p : Nat) : List Instr :=
  (if p < 13 then
    [vload XX (fr (XV + 32 * p)), .vop (.vpshufd .l256 YY XX 0x4e),
      vbin .vpmuldq PP XX LO0, vbin .vpmuldq QQ YY LO1, vbin .vpaddq PP PP QQ] ++
    (if p ≠ 0 then [vbinM .vpmuldq RR T0 (fr (MV + 32 * p)), vbin .vpaddq PP PP RR] else [])
  else [vbin .vpxor PP PP PP]) ++
  (if 1 < p then [vbinM .vpmuldq RR T1 (fr (MV + 32 * (p - 1))), vbin .vpaddq PP PP RR] else []) ++
  (if p ≠ 0 then [vbin .vpaddq PP PP NXT] else []) ++
  (if p < 13 then
    [vbin .vpmuldq NXT XX HI0, vbin .vpmuldq QQ YY HI1, vbin .vpaddq NXT NXT QQ, vbinM .vpaddq NXT NXT (fr NEXTB)]
  else []) ++
  (if p = 0 then [vbinM .vpaddq SUM PP (fr BIASV)] else [vshift .psrlq SUM SUM 30, vbin .vpaddq SUM SUM PP]) ++
  (if p < 2 then
    let t := if p = 0 then T0 else T1
    [vbinM .vpmuludq t SUM (fr INVDE), vbinM .vpand t t (fr MASKDE), vbinM .vpmuldq RR t (fr MV), vbin .vpaddq SUM SUM RR]
  else [vbin .vpand QQ SUM MASK, vstore (fr (XV + 32 * (p - 2))) QQ]) ++
  (if p = 13 then [vshift .psrlq QQ SUM 30, vstore (fr (XV + 32 * 12)) QQ] else [])

/-! ## The steps

A step, its rotation of the registers and their start are `vg_inv6_ifma`'s
(`Inv52.stepCode`, `Inv52.Rot`); the side work runs in `r12`–`r15`. -/

/-- The first group's side work, with `f_0` in `r12`: `f_0⁻¹`. -/
def side1a : List (List Instr) := newton .r12 .r13 .r14 ++ [[.store (fr FI) .r13]]

/-- Then, after the update has written limbs 0–2: `f_h`, `g_h` (bits 26–89 of `f`, `g`: of limbs 0–2,
each below `2^30`), and `γ` as `vg_inv6_ifma` computes it (`f_0⁻¹` in `r13`, `f_0` kept in `r12`). -/
def side1b : List (List Instr) :=
  ([(0, FH), (1, GH)].map fun (l, d) =>
    [.mov .r14 (.mem (xl 0 l)), .shift .shr .r14 26, .mov .r15 (.mem (xl 1 l)), .shift .shl .r15 4,
      .alu .or .r14 (.reg .r15), .mov .r15 (.mem (xl 2 l)), .shift .shl .r15 34, .alu .or .r14 (.reg .r15),
      .store (fr d) .r14]) ++
  [[.mov .r14 (.mem (fr G0)), .imul .r14 .r13, .mov .r15 (.mem (fr FH)), .imul .r14 .r15],
   [.mov .r15 (.mem (fr GH)), .alu .sub .r15 (.reg .r14), .alu32 .and .r15 (.imm 0x1ffffff)],
   [.shift .shl .r15 6, .store (fr GAM64) .r15, .alu .add .r15 (.reg .r15), .store (fr GAM128) .r15]]

/-- The hand-over: `v1`, `r1` by rounding shifts, then the second group's `A`, `B`. -/
def handover (r : Rot) : List Instr × Rot :=
  match r.F with
  | nb :: rest =>
    let B := r.B
    ([.movImm64 .r12 0x100000000, .lea .r13 { base := .r9, index := some .r12 }, .shift .sar .r13 33,
      .lea .r14 { base := B, index := some .r12, scale := 2 }, .shift .sar .r14 34,
      .store (fr AOLD) .r9, .store (fr BOLD) B,
      .mov .r15 (.mem (fr GAM64)), .imul .r15 .r13, .alu .add .r15 (.reg .r9), .alu32 .and .r15 (.imm 0x7fffffc0),
      .mov .r12 (.mem (fr GAM128)), .imul .r12 .r14, .alu .add .r12 (.reg B), .alu32 .and .r12 (.imm 0xffffff80),
      .mov .r9 (.reg .r15), .mov nb (.reg .r12), .alu .or nb (.mem (fr K60)), .shift .shr .r15 6,
      .shift .shr .r12 7, .store (fr G0B) .r12], ⟨nb, r.c, rest ++ [B]⟩)
  | [] => ([], r)

/-- The second group's side work, with `v1`, `r1` in `r13`, `r14` and `f_0`
of the second group in `r15`: `u1`, `q1`, the columns as vectors, `f_0⁻¹`,
then `K`, `L`, `J` for the boundary. -/
def side2 : List (List Instr) :=
  [[.store (fr V1) .r13], [.store (fr R1) .r14],
   [.mov .r12 (.mem (fr G0)), .imul .r13 .r12, .mov .r12 (.mem (fr AOLD)), .alu .and .r12 (.imm (-64)),
     .shift .shl .r12 20, .alu .sub .r12 (.reg .r13)],
   [.mov .r13 (.mem (fr FI)), .imul .r12 .r13] ++ sext .r12 ++ [.store (fr U1) .r12],
   [.mov .r12 (.mem (fr G0)), .imul .r14 .r12, .mov .r12 (.mem (fr BOLD)), .alu .and .r12 (.imm (-128)),
     .shift .shl .r12 19, .alu .sub .r12 (.reg .r14)],
   [.mov .r13 (.mem (fr FI)), .imul .r12 .r13] ++ sext .r12 ++ [.store (fr Q1) .r12]] ++
  ([(U1, V1, CA, CAS), (Q1, R1, CB, CBS)].map fun (a, b, d, ds) =>
    [.vmovqLoad XX (fr a), .vmovqLoad YY (fr b), vbin128 .vpunpcklqdq XX XX YY,
      .vmovdquStore .l128 (fr d) XX, .vop (.vpshufd .l128 XX XX 0x4e), .vmovdquStore .l128 (fr ds) XX]) ++
  newton .r15 .r13 .r14 ++ [[.store (fr FIB) .r13]] ++
  [[.mov .r12 (.mem (fr AOLD)), .shift .sar .r12 6, .mov .r14 (.mem (fr V1)), .shift .shl .r14 27,
     .alu .sub .r12 (.reg .r14)],
   [.mov .r14 (.mem (fr U1)), .mov .r15 (.mem (fr FH)), .imul .r14 .r15, .alu .add .r12 (.reg .r14),
     .mov .r14 (.mem (fr V1)), .mov .r15 (.mem (fr GH)), .imul .r14 .r15, .alu .add .r12 (.reg .r14),
     .shift .sar .r12 25],
   [.imul .r12 .r13, .mov .r14 (.reg .r12), .shift .shl .r14 25, .inc .r14, .store (fr LL) .r14,
     .mov .r14 (.mem (fr G0B)), .imul .r14 .r12],
   [.mov .r15 (.mem (fr BOLD)), .shift .sar .r15 7, .mov .r13 (.mem (fr R1)), .shift .shl .r13 27,
     .alu .sub .r15 (.reg .r13)],
   [.mov .r12 (.mem (fr Q1)), .mov .r13 (.mem (fr FH)), .imul .r12 .r13, .alu .add .r15 (.reg .r12),
     .mov .r12 (.mem (fr R1)), .mov .r13 (.mem (fr GH)), .imul .r12 .r13, .alu .add .r15 (.reg .r12),
     .shift .sar .r15 25],
   [.alu .sub .r15 (.reg .r14), .shift .shl .r15 6, .store (fr J64) .r15, .alu .add .r15 (.reg .r15),
     .store (fr J128) .r15]]

/-- The end of a pass in the scalar registers: `v2`, `r2`; the next pass's `A`, `B`, `f_0`, `g_0`;
then `u2`, `q2`. -/
def boundaryScalar (r : Rot) : List Instr :=
  let B := r.B
  let c := r.c
  [.movImm64 .r12 0x200000000, .lea .r13 { base := .r9, index := some .r12 }, .shift .sar .r13 34,
    .lea .r14 { base := B, index := some .r12, scale := 2 }, .shift .sar .r14 35,
    .mov .r15 (.reg .r9), .mov .rax (.reg B)] ++
  (if c = Rot.init.c then [] else [.mov Rot.init.c (.reg c)]) ++
  [.mov .rcx (.mem (fr LL)), .alu .and .r9 (.imm (-64)), .imul .r9 .rcx, .mov .rdx (.mem (fr J64)),
    .imul .rdx .r13, .alu .add .r9 (.reg .rdx), .mov32 .r9 (.reg .r9),
    .mov .rbx (.reg .rax), .alu .and .rbx (.imm (-128)), .imul .rbx .rcx, .mov .rdx (.mem (fr J128)),
    .imul .rdx .r14, .alu .add .rbx (.reg .rdx), .alu .and .rbx (.mem (fr MASK33)), .alu .or .rbx (.mem (fr K60)),
    .mov .r12 (.reg .r9), .shift .shr .r12 6, .mov .rdx (.reg .rbx), .shift .shr .rdx 7,
    .alu32 .and .rdx (.imm 0x3ffffff), .store (fr G0) .rdx,
    .mov .rcx (.mem (fr G0B)), .mov .rsi (.reg .rcx), .imul .rcx .r13, .alu .and .r15 (.imm (-64)),
    .shift .shl .r15 19, .alu .sub .r15 (.reg .rcx), .mov .rdx (.mem (fr FIB)), .imul .r15 .rdx] ++ sext .r15 ++
  [.imul .rsi .r14, .alu .and .rax (.imm (-128)), .shift .shl .rax 18, .alu .sub .rax (.reg .rsi),
    .imul .rax .rdx] ++ sext .rax

/-- The update's matrix `M = M₂ M₁` from `u₂, q₂` in `r15`, `rax` and `v₂, r₂` in `r13`, `r14`:
`(M₁₁, M₂₂)` and `(M₁₂, M₂₁)` in both halves, split into the lanes' low and high words. -/
def matCode : List Instr :=
  [.vop (.vmovq XX .r15), .vop (.vmovq RR .rax), vbin128 .vpunpcklqdq XX XX RR,
    .vop (.vmovq YY .r13), .vop (.vmovq RR .r14), vbin128 .vpunpcklqdq YY YY RR,
    vbin128M .vpmuldq PP XX (fr CA), vbin128M .vpmuldq QQ YY (fr CB), vbin128 .vpaddq PP PP QQ,
    vbin128M .vpmuldq RR XX (fr CAS), vbin128M .vpmuldq QQ YY (fr CBS), vbin128 .vpaddq RR RR QQ,
    .vop (.vinserti128 PP PP PP 1), .vop (.vinserti128 RR RR RR 1)] ++
  ([(PP, LO0, HI0), (RR, LO1, HI1)].flatMap fun (s, lo, hi) =>
    [vshift .psllq lo s 9, vbin .vpand lo lo MASK, vshift .psrlq hi s 21])

/-- The end of a pass: `v2`, `r2`; the next pass's `A`, `B`, `f_0`, `g_0`;
then `u2`, `q2` and the update's matrix `M = M₂ M₁` in vector lanes,
`(M₁₁, M₂₂) = (u₂, q₂) (u₁, v₁) + (v₂, r₂) (q₁, r₁)` and `(M₁₂, M₂₁) = (u₂, q₂)
(v₁, u₁) + (v₂, r₂) (r₁, q₁)`, scaled to `2^60` and split. -/
def boundary (r : Rot) : List Instr := boundaryScalar r ++ matCode

/-! ## A pass's schedule -/

/-- After which step of the first group pieces 0–5 go. -/
def P1 : List Nat := [1, 4, 7, 10, 13, 16]
/-- The step of the first group after which `f_h`, `g_h` and `γ` begin. -/
def LOWAT : Nat := 17
/-- The step of the pass (0–50, the first group's 0–25) after which piece `6 + i` goes. -/
def restAt (i : Nat) : Nat := LOWAT + 1 + (51 - LOWAT - 1) * i / 8
/-- The first piece in the second group. -/
def KF : Nat := 8

/-- What follows step `k` of the first group. -/
def side1 (k : Nat) : List Instr :=
  (if k ∈ P1 then piece (P1.idxOf k) else []) ++
  side1a.getD k [] ++
  (side1b.getD (k - LOWAT) [] |> fun l => if LOWAT ≤ k then l else []) ++
  ((List.range 8).flatMap fun i => if restAt i = k then piece (6 + i) else [])

/-- What follows step `k` of the second group. -/
def side2At (k : Nat) : List Instr :=
  ((List.range 8).flatMap fun i => if restAt i = 26 + k then piece (6 + i) else []) ++ side2.getD k []

/-- The first group's side items, one after each step (`Inv52.group` puts them so). -/
def side1L : List (List Instr) := (List.range 26).map side1

/-- The second group's. -/
def side2L : List (List Instr) := (List.range 25).map side2At

/-- The first group and the hand-over, from the rotation's start. -/
def firstHalf : List Instr × Rot :=
  let (g1, r1) := group 26 26 Rot.init side1L
  let (h, r2) := handover r1
  (g1 ++ h, r2)

/-- The second group and the boundary, from where the hand-over leaves the rotation. -/
def secondHalf : List Instr :=
  let (g2, r3) := group 25 25 firstHalf.2 side2L
  g2 ++ boundary r3

/-! ## The start -/

/-- A broadcast of `r` into `[rdi + d]` (lanes 2 and 3 only when `de`), through `ymm0`, `ymm1`. -/
def bcast (r : Reg) (d : Nat) (de : Bool) : List Instr :=
  [.vop (.vmovq .xmm0 r), .vop (.vpbroadcastq .l256 .xmm0 .xmm0)] ++
  (if de then [vbin128 .vpxor .xmm1 .xmm1 .xmm1, .vop (.vinserti128 .xmm0 .xmm1 .xmm0 1)] else []) ++
  [vstore (fr d) .xmm0]

/-- The words `i` of `m`, `x`, `0`, `st` in the lanes of `ymm(2 + i)`. -/
def wordLanes (i : Nat) : List Instr :=
  [.vmovqLoad .xmm0 (wsm C (C.mo + 8 * i)), .vmovqLoad .xmm8 (wsm C (C.x + 8 * i)), vbin128 .vpunpcklqdq .xmm0 .xmm0 .xmm8,
    .vmovqLoad .xmm1 (wsm C (C.st + 8 * i)), vbin128 .vpxor .xmm8 .xmm8 .xmm8, vbin128 .vpunpcklqdq .xmm1 .xmm8 .xmm1,
    .vop (.vinserti128 (vr (2 + i)) .xmm0 .xmm1 1)]

/-- Limb `j` of the lanes from the words, to the frame, and of the modulus to every lane. -/
def limbLanes (j : Nat) : List Instr :=
  let at_ := 30 * j
  let i := at_ / 64
  let sh := at_ % 64
  (if sh = 0 then [vbin .vpand .xmm0 (vr (2 + i)) MASK]
  else [vshift .psrlq .xmm0 (vr (2 + i)) (BitVec.ofNat 8 sh)] ++
    (if i + 1 < 6 ∧ 34 < sh then
      [vshift .psllq .xmm1 (vr (3 + i)) (BitVec.ofNat 8 (64 - sh)), vbin .vpor .xmm0 .xmm0 .xmm1] else []) ++
    [vbin .vpand .xmm0 .xmm0 MASK]) ++
  [vstore (fr (XV + 32 * j)) .xmm0, .vop (.vpermq .xmm1 .xmm0 0), vstore (fr (MV + 32 * j)) .xmm1]

/-- The frame's constants and lanes, and the state where the second group of
the first pass begins, as if its first group had run no steps. -/
def start : List Instr :=
  [.alu .add .rdi (.imm (BitVec.ofNat 32 C.fb)), .store (fr SAV) .rbx, .store (fr (SAV + 8)) .r12,
    .store (fr (SAV + 16)) .r13, .store (fr (SAV + 24)) .r15, .storeImm (fr CNT) (BitVec.ofNat 32 C.passes),
    .movImm64 .rax 0x1ffffffff, .store (fr MASK33) .rax, .movImm64 .rax 0x1000000000000000, .store (fr K60) .rax,
    .movImm64 .rax 0x4000000000000000] ++ bcast .rax BIASV false ++
  [.movImm64 .rax 0x3fffffff00000000] ++ bcast .rax NEXTB false ++
  [.mov32 .rdx (.imm 0x3fffffff)] ++ bcast .rdx MASKV false ++ bcast .rdx MASKDE true ++
  [.mov .rax (.mem (wsm C C.minv)), .alu .and .rax (.reg .rdx)] ++ bcast .rax INVDE true ++
  [vload MASK (fr MASKV)] ++
  (List.range 6).flatMap (wordLanes C) ++ (List.range 13).flatMap limbLanes ++
  -- the identity, scaled to 2^60
  [vbin .vpxor LO0 LO0 LO0, vbin .vpxor LO1 LO1 LO1, vbin .vpxor HI1 HI1 HI1,
    .mov32 .rax (.imm 0x40000000), .vop (.vmovq HI0 .rax), .vop (.vpbroadcastq .l256 HI0 HI0)] ++
  -- the second group's start
  [.mov .rax (.mem (wsm C C.mo)), .mov .rdx (.mem (wsm C C.x)), .mov .r12 (.reg .rax), .alu32 .and .r12 (.imm 0x3ffffff)] ++
  (newton .r12 .r13 .r14).flatten ++
  [.store (fr FI) .r13, .mov .r14 (.reg .r12), .shift .shl .r14 6, .store (fr AOLD) .r14,
    .mov .r14 (.reg .rdx), .alu32 .and .r14 (.imm 0x3ffffff), .store (fr G0) .r14, .shift .shl .r14 7,
    .alu .or .r14 (.mem (fr K60)), .store (fr BOLD) .r14,
    .mov .r14 (.mem (wsm C (C.mo + 8))), .shld .r14 .rax 38, .store (fr FH) .r14,
    .mov .r14 (.mem (wsm C (C.x + 8))), .shld .r14 .rdx 38, .store (fr GH) .r14,
    .mov .r15 (.reg .rax), .alu32 .and .r15 (.imm 0x1ffffff), .mov .r9 (.reg .r15), .shift .shl .r9 6,
    .mov .r14 (.reg .rdx), .alu32 .and .r14 (.imm 0x1ffffff), .store (fr G0B) .r14, .shift .shl .r14 7,
    .alu .or .r14 (.mem (fr K60)), .mov firstHalf.2.B (.reg .r14),
    .alu32 .xor firstHalf.2.c (.reg firstHalf.2.c), .alu32 .xor .r13 (.reg .r13), .mov32 .r14 (.imm 0x4000000),
    .alu32 .xor .r10 (.reg .r10)] ++
  -- the update's state as if pieces 0 … KF - 1 had run under the identity
  [vbin .vpxor T0 T0 T0, vbin .vpxor T1 T1 T1,
    vload PP (fr (XV + 32 * (KF - 2))), vshift .psllq PP PP 30, vbinM .vpaddq PP PP (fr (XV + 32 * (KF - 3))),
    vbinM .vpaddq SUM PP (fr BIASV),
    vload PP (fr (XV + 32 * (KF - 1))), vshift .psllq PP PP 30, vbinM .vpaddq NXT PP (fr NEXTB)]

/-! ## The end -/

/-- `d`'s limb `j` (lane 2), added into word `i` if it reaches it. -/
def limbToWord (j i : Nat) : List Instr :=
  let sh : Int := 30 * j - 64 * i
  let top := j = 12
  if 64 ≤ sh ∨ (if top then sh ≤ -64 else sh ≤ -30) then []
  else [.mov .rax (.mem (xl j 2))] ++ (if top then sext .rax else []) ++
    (if 0 < sh then [.shift .shl .rax sh.toNat]
     else if sh < 0 then [.shift (if top then .sar else .shr) .rax (-sh).toNat] else []) ++
    [.alu .add (w i) (.reg .rax)]

/-- The final update, `d`'s limbs to seven words (the top signed), and from
there `vg_inv6_ifma`'s end (`Inv52.finish`): `d` negated if `f = -1`, plus
`32 m`, reduced by `2^19`, less `m` if not below it, to `out`. -/
def finish : List Instr :=
  (List.range 14).flatMap piece ++
  (List.range 7).map (fun i => .alu32 .xor (w i) (.reg (w i))) ++
  ((List.range 13).flatMap fun j => (List.range 7).flatMap (limbToWord j)) ++
  -- negated if f = -1 (bit 1 of f's limb 0)
  [.mov .rcx (.mem (fr XV)), .shift32 .shr .rcx 1, .alu32 .and .rcx (.imm 1), .mov .rdx (.reg .rcx), .neg .rdx] ++
  (List.range 7).map (fun i => .alu .xor (w i) (.reg .rdx)) ++
  [.alu .add .r8 (.reg .rcx)] ++ (List.range 6).map (fun i => .alu .adc (w (i + 1)) (.imm 0)) ++
  -- + 32 m: its words 0 to 5, each register the next one's source, then word 6 (`m₅ >> 59`) into the top
  [.mov .r15 (.mem (wsm C (C.mo + 40))), .mov .rsi (.mem (wsm C (C.mo + 32))), .shld .r15 .rsi 5,
    .mov .rdx (.mem (wsm C (C.mo + 24))), .shld .rsi .rdx 5, .mov .rcx (.mem (wsm C (C.mo + 16))), .shld .rdx .rcx 5,
    .mov .rbx (.mem (wsm C (C.mo + 8))), .shld .rcx .rbx 5, .mov .rax (.mem (wsm C C.mo)), .shld .rbx .rax 5,
    .shift .shl .rax 5,
    .alu .add .r8 (.reg .rax), .alu .adc .r9 (.reg .rbx), .alu .adc .r10 (.reg .rcx), .alu .adc .r11 (.reg .rdx),
    .alu .adc .r12 (.reg .rsi), .alu .adc .r13 (.reg .r15), .alu .adc .r14 (.imm 0),
    .mov .r15 (.mem (wsm C (C.mo + 40))), .shift .shr .r15 59, .alu .add .r14 (.reg .r15)] ++
  -- reduction by 2^19: `+ q m`, `q = -m⁻¹ w₀ mod 2^19`, then the eight words shifted
  [.mov .rdx (.mem (wsm C C.minv)), .imul .rdx .r8, .alu32 .and .rdx (.imm 0x7ffff), .alu32 .xor .r15 (.reg .r15)] ++
  ((List.range 6).flatMap fun i =>
    [.mulx .rcx .rax (.mem (wsm C (C.mo + 8 * i))), .adcx (w i) (.reg .rax), .adox (w (i + 1)) (.reg .rcx)]) ++
  [.mov32 .rax (.imm 0), .adcx .r14 (.reg .rax), .adox .r15 (.reg .rax), .adcx .r15 (.reg .rax)] ++
  (List.range 7).map (fun k => .shld (w (7 - k)) (w (6 - k)) 45) ++
  -- the conditional subtraction
  ((List.range 6).map fun i => .mov ([Reg.rax, .rbx, .rcx, .rdx, .rsi, .r8].getD i .rax) (.reg (w (i + 1)))) ++
  ((List.range 6).map fun i =>
    .alu (if i = 0 then .sub else .sbb) ([Reg.rax, .rbx, .rcx, .rdx, .rsi, .r8].getD i .rax)
      (.mem (wsm C (C.mo + 8 * i)))) ++
  [.alu .sbb .r15 (.imm 0)] ++
  ((List.range 6).flatMap fun i =>
    let r := [Reg.rax, .rbx, .rcx, .rdx, .rsi, .r8].getD i .rax
    [.cmov .b r (.reg (w (i + 1))), .store (wsm C (C.out + 8 * i)) r]) ++
  [.mov .rbx (.mem (fr SAV)), .mov .r12 (.mem (fr (SAV + 8))),
    .mov .r13 (.mem (fr (SAV + 16))), .mov .r15 (.mem (fr (SAV + 24))),
    .alu .sub .rdi (.imm (BitVec.ofNat 32 C.fb)), .vop .vzeroupper]

/-- The inversion: the loop's body is the second group, the boundary, and
but in the last turn the first group and the hand-over. -/
def code : Prog isa :=
  .seq (.block (start C))
    (.seq (.loop (.seq (.block (secondHalf ++ cntDec))
        (.ite .e (.block []) (.block (firstHalf.1 ++ [.cmpMemImm (fr CNT) 0])))) .ne)
      (.block (finish C)))

end VG.Impl.Weierstrass.X86_64.Inv30
