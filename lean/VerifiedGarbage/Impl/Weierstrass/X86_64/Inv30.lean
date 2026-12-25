module

public import VerifiedGarbage.TCB.X86_64.Isa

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
* At the end `d`, negated if `f = -1`, plus `32 m`, is reduced by `2^75`
  (`2^64`, then `2^11`) into `[0, m)`.

The working space's words are those of `vg_inv6`: the modulus at `mo`, the
input at `x`, the constant the result is multiplied by at `st`, `-1/m mod
2^64` at `minv`, and the result at `out`. The scratch is a frame on the
stack.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86_64.Inv30

open VG.X86_64

/-- Where `vg_inv6`'s arguments are. -/
structure Cfg where
  mo : Nat := 880
  x : Nat := 928
  out : Nat := 1456
  st : Nat := 1504
  minv : Nat := 4048

variable (C : Cfg)

/-! ## Operands -/

/-- `[rsp + o]`. -/
def fr (o : Nat) : MemOp := { base := .rsp, disp := (o : Int) }
/-- `[rdi + o]`. -/
def wsm (o : Nat) : MemOp := { base := .rdi, disp := (o : Int) }

/-- `ymm n`. -/
def vr (n : Nat) : XReg :=
  match n with
  | 0 => .xmm0 | 1 => .xmm1 | 2 => .xmm2 | 3 => .xmm3 | 4 => .xmm4 | 5 => .xmm5 | 6 => .xmm6 | 7 => .xmm7
  | 8 => .xmm8 | 9 => .xmm9 | 10 => .xmm10 | 11 => .xmm11 | 12 => .xmm12 | 13 => .xmm13 | 14 => .xmm14
  | _ => .xmm15

/-! ## The frame -/

def WS : Nat := 0
def CNT : Nat := 8
def G0 : Nat := 16
def FH : Nat := 24
def GH : Nat := 32
def FI : Nat := 40
def GAM64 : Nat := 48
def GAM128 : Nat := 56
def G0B : Nat := 64
def FIB : Nat := 72
def U1 : Nat := 80
def Q1 : Nat := 88
def V1 : Nat := 96
def R1 : Nat := 104
def AOLD : Nat := 112
def BOLD : Nat := 120
def LL : Nat := 128
def J64 : Nat := 136
def J128 : Nat := 144
def MASK33 : Nat := 152
def C60 : Nat := 160
def RBP : Nat := 168
/-- The callee-saved `rbx`, `r12`, `r13` and `r15`. -/
def SAV : Nat := 1232
/-- The first group's matrix's columns: `[u₁, v₁]`, `[q₁, r₁]` and the same exchanged. -/
def CA : Nat := 176
def CB : Nat := 192
def CAS : Nat := 208
def CBS : Nat := 224
/-- `2^62`, `2^62 - 2^32`, `2^30 - 1`, and in lanes 2 and 3 only `2^30 - 1` and `-1/m mod 2^30`. -/
def BIASV : Nat := 240
def NEXTB : Nat := 272
def MASKV : Nat := 304
def MASKDE : Nat := 336
def INVDE : Nat := 368
/-- The thirteen limbs of the lanes `[f, g, d, e]`. -/
def XV : Nat := 400
/-- The modulus's limbs, each in four quadwords. -/
def MV : Nat := 816
def FRAME : Nat := 1264

/-- `[rsp + XV + 32 j + 8 l]`: limb `j` of lane `l`. -/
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

A step from `A` in `r9`, `B`, the counter `c`, and five free registers
`T, H, z, i, m`; `r10 = 0`. After it `B` is `H`, `c` is `i`, and the free
registers are the old `B`, `c`, `T`, `z`, `m`. -/

structure Rot where
  B : Reg
  c : Reg
  F : List Reg

def Rot.init : Rot := ⟨.rbx, .rbp, [.rcx, .r11, .rsi, .r8, .rdi]⟩

def stepCode (B c T H z i m : Reg) : List Instr :=
  [.mov T (.reg .r9), .alu .test B (.imm 128), .cmov .e T (.reg .r10), .mov H (.reg B), .shift .sar H 1,
    .mov z (.reg c), .shift .sar z 63, .lea i { base := c, disp := 1 }, .mov m (.reg c), .neg m,
    .alu .cmp z (.reg T), .cmov .b .r9 (.reg H), .cmov .b i (.reg m), .alu .xor T (.reg z),
    .alu .sub H (.reg T)]

def Rot.step (r : Rot) : List Instr × Rot :=
  match r.F with
  | [T, H, z, i, m] => (stepCode r.B r.c T H z i m, ⟨H, i, [r.B, r.c, T, z, m]⟩)
  | _ => ([], r)

/-- `n` steps, after step `k` the work `side k`. -/
def group (side : Nat → List Instr) : Nat → Nat → Rot → List Instr × Rot
  | 0, _, r => ([], r)
  | k + 1, s, r =>
    let (st, r') := r.step
    let (rest, r'') := group side k (s + 1) r'
    (st ++ side s ++ rest, r'')

/-- `x := 1/f mod 2^32` (with `t`), for odd `f`: `3 f ⊕ 2` and three Newton steps. -/
def newton (f x t : Reg) : List (List Instr) :=
  [[.lea x { base := f, index := some f, scale := 2 }, .alu .xor x (.imm 2)]] ++
  (List.replicate 3 [.mov t (.reg f), .imul t x, .neg t, .alu .add t (.imm 2), .imul x t])

/-- `r = sext32(r)`. -/
def sext (r : Reg) : List Instr := [.shift .shl r 32, .shift .sar r 32]

/-- The first group's side work, with `f_0` in `r12`: `f_0⁻¹`. -/
def side1a : List (List Instr) := newton .r12 .r13 .r14 ++ [[.store (fr FI) .r13]]

/-- Then, after the update has written limbs 0–3: `f_h`, `g_h` (bits 26–89 of
`f`, `g`), and `γ`. -/
def side1b : List (List Instr) :=
  ([(0, FH), (1, GH)].flatMap fun (l, d) =>
    [[.mov .r14 (.mem (xl 1 l)), .shift .shl .r14 30, .alu .or .r14 (.mem (xl 0 l)), .mov .rax (.mem (xl 2 l)),
       .mov .rdx (.reg .rax), .shift .shl .rdx 60, .alu .or .r14 (.reg .rdx)],
     [.shift .shr .rax 4, .mov .rdx (.mem (xl 3 l)), .shift .shl .rdx 26, .alu .or .rax (.reg .rdx),
       .shld .rax .r14 38, .store (fr d) .rax]]) ++
  [[.mov .r14 (.mem (fr G0)), .imul .r14 .r13, .mov .r12 (.mem (fr FH)), .imul .r14 .r12],
   [.mov .r12 (.mem (fr GH)), .alu .sub .r12 (.reg .r14), .alu32 .and .r12 (.imm 0x1ffffff)],
   [.shift .shl .r12 6, .store (fr GAM64) .r12, .alu .add .r12 (.reg .r12), .store (fr GAM128) .r12]]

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
      .mov .r9 (.reg .r15), .mov nb (.reg .r12), .alu .or nb (.mem (fr C60)), .shift .shr .r15 6,
      .shift .shr .r12 7, .store (fr G0B) .r12], ⟨nb, r.c, rest ++ [B]⟩)
  | [] => ([], r)

/-- The second group's side work, with `v1`, `r1` in `r13`, `r14` and `f_0`
of the second group in `r15`: `u1`, `q1`, the columns as vectors, `f_0⁻¹`,
then `K`, `L`, `J` for the boundary. -/
def side2 : List (List Instr) :=
  [[.store (fr V1) .r13], [.store (fr R1) .r14],
   [.mov .rax (.mem (fr G0)), .imul .r13 .rax, .mov .r12 (.mem (fr AOLD)), .alu .and .r12 (.imm (-64)),
     .shift .shl .r12 20, .alu .sub .r12 (.reg .r13)],
   [.mov .rax (.mem (fr FI)), .imul .r12 .rax] ++ sext .r12 ++ [.store (fr U1) .r12],
   [.mov .rax (.mem (fr G0)), .imul .r14 .rax, .mov .r12 (.mem (fr BOLD)), .alu .and .r12 (.imm (-128)),
     .shift .shl .r12 19, .alu .sub .r12 (.reg .r14)],
   [.mov .rax (.mem (fr FI)), .imul .r12 .rax] ++ sext .r12 ++ [.store (fr Q1) .r12]] ++
  ([(U1, V1, CA, CAS), (Q1, R1, CB, CBS)].map fun (a, b, d, ds) =>
    [.vmovqLoad XX (fr a), .vmovqLoad YY (fr b), vbin128 .vpunpcklqdq XX XX YY,
      .vmovdquStore .l128 (fr d) XX, .vop (.vpshufd .l128 XX XX 0x4e), .vmovdquStore .l128 (fr ds) XX]) ++
  newton .r15 .r13 .r14 ++ [[.store (fr FIB) .r13]] ++
  [[.mov .r12 (.mem (fr AOLD)), .shift .sar .r12 6, .mov .r14 (.mem (fr V1)), .shift .shl .r14 27,
     .alu .sub .r12 (.reg .r14)],
   [.mov .r14 (.mem (fr U1)), .mov .rax (.mem (fr FH)), .imul .r14 .rax, .alu .add .r12 (.reg .r14),
     .mov .r14 (.mem (fr V1)), .mov .rax (.mem (fr GH)), .imul .r14 .rax, .alu .add .r12 (.reg .r14),
     .shift .sar .r12 25],
   [.imul .r12 .r13, .mov .r14 (.reg .r12), .shift .shl .r14 25, .inc .r14, .store (fr LL) .r14,
     .mov .r14 (.mem (fr G0B)), .imul .r14 .r12],
   [.mov .r15 (.mem (fr BOLD)), .shift .sar .r15 7, .mov .rax (.mem (fr R1)), .shift .shl .rax 27,
     .alu .sub .r15 (.reg .rax)],
   [.mov .rax (.mem (fr Q1)), .mov .rdx (.mem (fr FH)), .imul .rax .rdx, .alu .add .r15 (.reg .rax),
     .mov .rax (.mem (fr R1)), .mov .rdx (.mem (fr GH)), .imul .rax .rdx, .alu .add .r15 (.reg .rax),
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
  (if c = .rbp then [] else [.mov .rbp (.reg c)]) ++
  [.mov .rcx (.mem (fr LL)), .alu .and .r9 (.imm (-64)), .imul .r9 .rcx, .mov .rdx (.mem (fr J64)),
    .imul .rdx .r13, .alu .add .r9 (.reg .rdx), .mov32 .r9 (.reg .r9),
    .mov .rbx (.reg .rax), .alu .and .rbx (.imm (-128)), .imul .rbx .rcx, .mov .rdx (.mem (fr J128)),
    .imul .rdx .r14, .alu .add .rbx (.reg .rdx), .alu .and .rbx (.mem (fr MASK33)), .alu .or .rbx (.mem (fr C60)),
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

/-- The first group and the hand-over, from the rotation's start. -/
def firstHalf : List Instr × Rot :=
  let (g1, r1) := group side1 26 0 Rot.init
  let (h, r2) := handover r1
  (g1 ++ h, r2)

/-- The second group and the boundary, from where the hand-over leaves the rotation. -/
def secondHalf : List Instr :=
  let (g2, r3) := group side2At 25 0 firstHalf.2
  g2 ++ boundary r3

/-! ## The start -/

/-- A broadcast of `r` into `[rsp + d]` (lanes 2 and 3 only when `de`), through `ymm0`, `ymm1`. -/
def bcast (r : Reg) (d : Nat) (de : Bool) : List Instr :=
  [.vop (.vmovq .xmm0 r), .vop (.vpbroadcastq .l256 .xmm0 .xmm0)] ++
  (if de then [vbin128 .vpxor .xmm1 .xmm1 .xmm1, .vop (.vinserti128 .xmm0 .xmm1 .xmm0 1)] else []) ++
  [vstore (fr d) .xmm0]

/-- The words `i` of `m`, `x`, `0`, `st` in the lanes of `ymm(2 + i)`. -/
def wordLanes (i : Nat) : List Instr :=
  [.vmovqLoad .xmm0 (wsm (C.mo + 8 * i)), .vmovqLoad .xmm8 (wsm (C.x + 8 * i)), vbin128 .vpunpcklqdq .xmm0 .xmm0 .xmm8,
    .vmovqLoad .xmm1 (wsm (C.st + 8 * i)), vbin128 .vpxor .xmm8 .xmm8 .xmm8, vbin128 .vpunpcklqdq .xmm1 .xmm8 .xmm1,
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
  [.store (fr WS) .rdi, .store (fr RBP) .rbp, .store (fr SAV) .rbx, .store (fr (SAV + 8)) .r12,
    .store (fr (SAV + 16)) .r13, .store (fr (SAV + 24)) .r15, .storeImm (fr CNT) 18,
    .movImm64 .rax 0x1ffffffff, .store (fr MASK33) .rax, .movImm64 .rax 0x1000000000000000, .store (fr C60) .rax,
    .movImm64 .rax 0x4000000000000000] ++ bcast .rax BIASV false ++
  [.movImm64 .rax 0x3fffffff00000000] ++ bcast .rax NEXTB false ++
  [.mov32 .rdx (.imm 0x3fffffff)] ++ bcast .rdx MASKV false ++ bcast .rdx MASKDE true ++
  [.mov .rax (.mem (wsm C.minv)), .alu .and .rax (.reg .rdx)] ++ bcast .rax INVDE true ++
  [vload MASK (fr MASKV)] ++
  (List.range 6).flatMap (wordLanes C) ++ (List.range 13).flatMap limbLanes ++
  -- the identity, scaled to 2^60
  [vbin .vpxor LO0 LO0 LO0, vbin .vpxor LO1 LO1 LO1, vbin .vpxor HI1 HI1 HI1,
    .mov32 .rax (.imm 0x40000000), .vop (.vmovq HI0 .rax), .vop (.vpbroadcastq .l256 HI0 HI0)] ++
  -- the second group's start
  [.mov .rax (.mem (wsm C.mo)), .mov .rdx (.mem (wsm C.x)), .mov .r12 (.reg .rax), .alu32 .and .r12 (.imm 0x3ffffff)] ++
  (newton .r12 .r13 .r14).flatten ++
  [.store (fr FI) .r13, .mov .r14 (.reg .r12), .shift .shl .r14 6, .store (fr AOLD) .r14,
    .mov .r14 (.reg .rdx), .alu32 .and .r14 (.imm 0x3ffffff), .store (fr G0) .r14, .shift .shl .r14 7,
    .alu .or .r14 (.mem (fr C60)), .store (fr BOLD) .r14,
    .mov .r14 (.mem (wsm (C.mo + 8))), .shld .r14 .rax 38, .store (fr FH) .r14,
    .mov .r14 (.mem (wsm (C.x + 8))), .shld .r14 .rdx 38, .store (fr GH) .r14,
    .mov .r15 (.reg .rax), .alu32 .and .r15 (.imm 0x1ffffff), .mov .r9 (.reg .r15), .shift .shl .r9 6,
    .mov .r14 (.reg .rdx), .alu32 .and .r14 (.imm 0x1ffffff), .store (fr G0B) .r14, .shift .shl .r14 7,
    .alu .or .r14 (.mem (fr C60)), .mov firstHalf.2.B (.reg .r14),
    .alu32 .xor firstHalf.2.c (.reg firstHalf.2.c), .alu32 .xor .r13 (.reg .r13), .mov32 .r14 (.imm 0x4000000),
    .alu32 .xor .r10 (.reg .r10)] ++
  -- the update's state as if pieces 0 … KF - 1 had run under the identity
  [vbin .vpxor T0 T0 T0, vbin .vpxor T1 T1 T1,
    vload PP (fr (XV + 32 * (KF - 2))), vshift .psllq PP PP 30, vbinM .vpaddq PP PP (fr (XV + 32 * (KF - 3))),
    vbinM .vpaddq SUM PP (fr BIASV),
    vload PP (fr (XV + 32 * (KF - 1))), vshift .psllq PP PP 30, vbinM .vpaddq NXT PP (fr NEXTB)]

/-! ## The end -/

def W8 : List Reg := [.r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
def w (i : Nat) : Reg := W8.getD i .r8

/-- `d`'s limb `j` (lane 2), added into word `i` if it reaches it. -/
def limbToWord (j i : Nat) : List Instr :=
  let sh : Int := 30 * j - 64 * i
  let top := j = 12
  if 64 ≤ sh ∨ (if top then sh ≤ -64 else sh ≤ -30) then []
  else [.mov .rax (.mem (xl j 2))] ++ (if top then sext .rax else []) ++
    (if 0 < sh then [.shift .shl .rax sh.toNat]
     else if sh < 0 then [.shift (if top then .sar else .shr) .rax (-sh).toNat] else []) ++
    [.alu .add (w i) (.reg .rax)]

/-- `[ws + 8 lo …] += q m` for `q = [w lo] (-1/m) mod 2^bits` (all 64 if `bits = 0`), into words `lo … lo + 7`. -/
def redc (lo bits : Nat) : List Instr :=
  [.mov .rsi (.mem (wsm C.minv)), .imul .rsi (w lo)] ++
  (if bits = 0 then [] else [.shift .shl .rsi (64 - bits), .shift .shr .rsi (64 - bits)]) ++
  [.alu32 .xor .rbx (.reg .rbx)] ++
  ((List.range 6).flatMap fun i =>
    [.mov .rax (.mem (wsm (C.mo + 8 * i))), .mul .rsi, .alu .add .rax (.reg .rbx), .alu .adc .rdx (.imm 0),
      .alu .add (w (lo + i)) (.reg .rax), .alu .adc .rdx (.imm 0), .mov .rbx (.reg .rdx)]) ++
  [.alu .add (w (lo + 6)) (.reg .rbx)] ++ (if lo + 7 < 8 then [.alu .adc (w (lo + 7)) (.imm 0)] else [])

def finish : List Instr :=
  (List.range 14).flatMap piece ++
  (List.range 7).map (fun i => .alu32 .xor (w i) (.reg (w i))) ++
  ((List.range 13).flatMap fun j => (List.range 7).flatMap (limbToWord j)) ++
  [.mov .rdi (.mem (fr WS))] ++
  -- negated if f = -1 (bit 1 of f's limb 0)
  [.mov .rcx (.mem (fr XV)), .shift32 .shr .rcx 1, .alu32 .and .rcx (.imm 1), .mov .rdx (.reg .rcx), .neg .rdx] ++
  (List.range 7).map (fun i => .alu .xor (w i) (.reg .rdx)) ++
  [.alu .add .r8 (.reg .rcx)] ++ (List.range 6).map (fun i => .alu .adc (w (i + 1)) (.imm 0)) ++
  -- + 32 m
  [.mov .rax (.mem (wsm C.mo)), .shift .shl .rax 5] ++
  ((List.range 5).flatMap fun i =>
    let r := [Reg.rbx, .rcx, .rdx, .rsi, .rbp].getD i .rbx
    [.mov r (.mem (wsm (C.mo + 8 * (i + 1)))), .mov .r15 (.mem (wsm (C.mo + 8 * i))), .shld r .r15 5]) ++
  [.mov .r15 (.mem (wsm (C.mo + 40))), .shift .shr .r15 59, .alu .add .r8 (.reg .rax)] ++
  ((List.range 6).map fun i =>
    .alu .adc (w (i + 1)) (.reg ([Reg.rbx, .rcx, .rdx, .rsi, .rbp, .r15].getD i .rbx))) ++
  -- reductions by 2^64 and 2^11
  [.alu32 .xor .r15 (.reg .r15)] ++ redc C 0 0 ++ redc C 1 11 ++
  ((List.range 6).flatMap fun i =>
    [.mov .rax (.reg (w (i + 2))), .shld .rax (w (i + 1)) 53, .mov (w (i + 1)) (.reg .rax)]) ++
  [.shift .shr .r15 11] ++
  -- the conditional subtraction
  ((List.range 6).flatMap fun i =>
    let r := [Reg.rax, .rbx, .rcx, .rdx, .rsi, .rbp].getD i .rax
    [.mov r (.reg (w (i + 1))), .alu (if i = 0 then .sub else .sbb) r (.mem (wsm (C.mo + 8 * i)))]) ++
  [.alu .sbb .r15 (.imm 0)] ++
  ((List.range 6).flatMap fun i =>
    let r := [Reg.rax, .rbx, .rcx, .rdx, .rsi, .rbp].getD i .rax
    [.cmov .b r (.reg (w (i + 1))), .store (wsm (C.out + 8 * i)) r]) ++
  [.mov .rbp (.mem (fr RBP)), .mov .rbx (.mem (fr SAV)), .mov .r12 (.mem (fr (SAV + 8))),
    .mov .r13 (.mem (fr (SAV + 16))), .mov .r15 (.mem (fr (SAV + 24)))]

/-- The inversion: the loop's body is the second group, the boundary, and
but in the last turn the first group and the hand-over. -/
def code : Prog isa :=
  .frame (.subRsp FRAME)
    (.seq (.block (start C))
      (.seq (.loop (.seq (.block (secondHalf ++ [.decMem (fr CNT)]))
          (.ite .e (.block []) (.block (firstHalf.1 ++ [.cmpMemImm (fr CNT) 0])))) .ne)
        (.block (finish C))))
    (.addRsp FRAME)

end VG.Impl.Weierstrass.X86_64.Inv30
