module

public import VerifiedGarbage.TCB.X86_64.Isa
public import VerifiedGarbage.Impl.Mont.X86_64

/-!
# P-384 on x86-64 with AVX512_IFMA: inversion by packed divsteps

The inversion of `vg_inv6` (`Impl/Weierstrass/X86_64/Inv.lean`), with its
arguments where that function reads them, by the method of crypto-notes
(note 2, chapter 7, `code/small/gen/invert52.go`): half-delta divsteps on
packed words, eighteen passes of 26 + 25 steps, and the long numbers updated
in four 64-bit lanes of 52-bit limbs by AVX512_IFMA.

* The steps: `A = 64 f` and `B = 128 g + 2^60` for the low bits of `f` and
  `g`, the counter `c` of the half-delta step. A step selects `A` or zero by
  bit 7 of `B` (`test`, `cmovz`), and every instruction on secrets is on
  Intel's list of instructions with data operand independent timing
  (`TCB/X86_64/Isa.lean`): no `bzhi` or `sarx`.
* Between the two groups of a pass, the low words of the second group come
  from the first group's state and `γ = (g_h - g_0 f_0⁻¹ f_h) mod 2^25`, and
  the first group's matrix from its rows by division modulo `2^32`.
* The pass's matrix `N`, entries in `[-2^52, 2^52)`, updates the lanes
  `[f, g, d, e]` of eight 52-bit limbs (the top one biased by `2^51`): each
  lane is `(n_diag x + n_across x') / 2^52`, the lanes `d`, `e` first made
  divisible by adding `t m` for `t = -x / m mod 2^52`. The next pass's low
  words of `f` and `g` come from the low three limbs by scalar products, so
  that the update runs beside the steps.
* The lanes `d`, `e` track `f`, `g` with `d x ≡ st f (mod m)` throughout, so
  that at the end `f = ±1` and `d = ±st/x`. `d`, negated if `f = -1`, plus
  `32 m`, is reduced by `2^19` (six words) or `2^64` (`fpw`) into `[0, m)`: with
  `st = fpw R² mod m`, the result is `R/x`, the Montgomery form of `1/x` for `x`
  in Montgomery form. For six words the end runs in registers (`finish6`); for
  more, in the working space (`finishM`), by `Mont.X86_64`'s chains of words.
* At the end `k1` and `k2` are cleared and `vzeroupper` runs.

The working space's words are those of `vg_inv6_ifma`: the modulus at `mo`,
the input at `x`, the constant `2^19 R² mod m` at `st`, `-1/m mod 2^64` at
`minv`, and the result at `out`. The scratch is the working area,
`FRAME` bytes at `fb` in the working space: `rdi` points at it from the
start to the end, so the code uses no stack but for its calls (`codeC`).
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86_64.Inv52

open VG.X86_64

/-- Where `vg_inv6`'s arguments are. -/
structure Cfg where
  mo : Nat := 880
  x : Nat := 928
  out : Nat := 1456
  st : Nat := 1504
  minv : Nat := 4048
  passes : Nat := 18
  /-- Words of the modulus, and 52-bit limbs of the lanes. -/
  n : Nat := 6
  L : Nat := 8
  /-- The first group's side work: limb `i` of the update after step `gap i + 1`. -/
  gap : Nat := 3
  /-- The working area (`FRAME` bytes) in the working space. -/
  fb : Nat := 2792

variable (C : Cfg)

/-! ## Operands -/

/-- Slot `o` of the working area: `[rdi + o]`, with `rdi` at the working area. -/
def fr (o : Nat) : MemOp := { base := .rdi, disp := (o : Int) }
/-- Word `o` of the working space, from `rdi` at the working area: `[rdi + o - fb]`. -/
def wsm (o : Nat) : MemOp := { base := .rdi, disp := (o : Int) - (C.fb : Int) }

/-- Vector register `n` (`ymm0`–`ymm31`), but `ymm30` for 10: callers keep `xmm10`. -/
def vr (n : Nat) : VReg :=
  match n with
  | 0 => .lo .xmm0 | 1 => .lo .xmm1 | 2 => .lo .xmm2 | 3 => .lo .xmm3
  | 4 => .lo .xmm4 | 5 => .lo .xmm5 | 6 => .lo .xmm6 | 7 => .lo .xmm7
  | 8 => .lo .xmm8 | 9 => .lo .xmm9 | 10 => .hi .xmm30 | 11 => .lo .xmm11
  | 12 => .lo .xmm12 | 13 => .lo .xmm13 | 14 => .lo .xmm14 | 15 => .lo .xmm15
  | 16 => .hi .xmm16 | 17 => .hi .xmm17 | 18 => .hi .xmm18 | 19 => .hi .xmm19
  | 20 => .hi .xmm20 | 21 => .hi .xmm21 | 22 => .hi .xmm22 | 23 => .hi .xmm23
  | 24 => .hi .xmm24 | 25 => .hi .xmm25 | 26 => .hi .xmm26 | 27 => .hi .xmm27
  | 28 => .hi .xmm28 | 29 => .hi .xmm29 | 30 => .hi .xmm30 | _ => .hi .xmm31

/-! ## The working area -/

/-- `2^60`, the bias of `B`. -/
def K60 : Nat := 0
def CNT : Nat := 8
def CSAVE : Nat := 16
def G0 : Nat := 24
def FH : Nat := 32
def GH : Nat := 40
def FI : Nat := 48
def GAM64 : Nat := 56
def GAM128 : Nat := 64
def G0B : Nat := 72
def FIB : Nat := 80
def U1 : Nat := 88
def Q1 : Nat := 96
def V1 : Nat := 104
def R1 : Nat := 112
def AOLD : Nat := 120
def BOLD : Nat := 128
def BIASC : Nat := 136
/-- The pass's matrix by lanes: `[n11, n22, n11, n22]` and `[n12, n21, n12, n21]`. -/
def ND : Nat := 160
def NC : Nat := 192
/-- Limbs 0–2 of the lanes after an update. -/
def X0 : Nat := 224
def X1 : Nat := 256
def X2 : Nat := 288
/-- The modulus's limbs, each in four quadwords. -/
def MV : Nat := 320
/-- The lanes at the start and the end. -/
def STG : Nat := MV + 32 * 11
/-- The callee-saved `rbx`, `r12`, `r13` and `r15`. -/
def SAV : Nat := STG + 32 * 11
def FRAME : Nat := SAV + 32

/-- The Montgomery radix of six words. -/
def RR : Nat := 2 ^ (64 * C.n)

/-- The power of two the end divides by: `2^19` for six words, `2^64` for more. -/
def fpw : Nat := if C.n = 6 then 2 ^ 19 else 2 ^ 64

/-- The seed its caller stores at `st`: `fpw R² mod m`. -/
def seed (m : Nat) : Nat := fpw C * RR C ^ 2 % m

/-! ## Vector registers -/

def X : List Nat := [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12]
def xr (j : Nat) : VReg := vr (X.getD j 0)
def DIAG : VReg := vr 17
def ACR : VReg := vr 18
def UNB : VReg := vr 19
def TT : VReg := vr 20
def CAR : VReg := vr 21
def SUM : VReg := vr 22
def VO : VReg := vr 23
def VON : VReg := vr 24
def ZERO : VReg := vr 25
def MASKV : VReg := vr 26
def BIASV : VReg := vr 27
def MINVV : VReg := vr 28
/-- All ones in lanes 2 and 3 (`d`, `e`), zero in lanes 0 and 1. -/
def DEV : VReg := vr 29

/-! ## The update of the lanes by the pass's matrix -/

def ebin (op : EBinOp) (d a b : VReg) : Instr := .eop (.bin op d a b)
def madd (hi : Bool) (d a b : VReg) : Instr := .eop (.vpmadd52 hi d a b)

/-- The start: the matrix's lanes, their sum's half less the bias (`UNB`),
their magnitudes' low bits, limb 0's low products, and `t` for `d`, `e`. -/
def updStart : List Instr :=
  [.evLoad DIAG (fr ND), .evLoad ACR (fr NC),
    ebin .vpaddq UNB DIAG ACR, .eop (.vpsraq UNB UNB 1), ebin .vpsubq UNB UNB BIASV,
    ebin .vpandq DIAG DIAG MASKV, ebin .vpandq ACR ACR MASKV,
    .eop (.vpermq VO (xr 0) 0xb1),
    ebin .vpxorq SUM SUM SUM, madd false SUM DIAG (xr 0), madd false SUM ACR VO,
    ebin .vpandq CAR SUM MASKV, ebin .vpxorq TT TT TT, madd false TT CAR MINVV,
    ebin .vpandq TT TT DEV, .evMadd52Load false SUM TT (fr MV), .eop (.shift .vpsrlq CAR SUM 52)]

/-- Limb `j`: its high products, the next limb's low ones, the carry, and the
limb into `NX[j]` (limbs 0–2 also to the frame, when `dump`). -/
def updLimb (dump : Bool) (j : Nat) : List Instr :=
  let o := if j % 2 = 0 then VO else VON
  let on := if j % 2 = 0 then VON else VO
  [ebin .vpxorq SUM SUM SUM, .kAddSub true SUM .k1 ZERO (xr j), .kAddSub true SUM .k2 SUM o,
    madd true SUM DIAG (xr j), madd true SUM ACR o, .evMadd52Load true SUM TT (fr (MV + 32 * j))] ++
  if j + 1 < C.L then
    [.eop (.vpermq on (xr (j + 1)) 0xb1), madd false SUM DIAG (xr (j + 1)), madd false SUM ACR on,
      .evMadd52Load false SUM TT (fr (MV + 32 * (j + 1))), ebin .vpaddq SUM SUM CAR,
      .eop (.vpsraq CAR SUM 52), ebin .vpandq (xr j) SUM MASKV] ++
    (if dump && j < 3 then [.evStore (fr (X0 + 32 * j)) (xr j)] else [])
  else [ebin .vpsubq SUM SUM UNB, ebin .vpaddq (xr j) SUM CAR]

/-! ## The steps

A step from `A` in `r9`, `B`, the counter `c`, and five free registers
`T, H, z, i, m`; `r10 = 0`. After it `B` is `H`, `c` is `i`, and the free
registers are the old `B`, `c`, `T`, `z`, `m`. -/

structure Rot where
  B : Reg
  c : Reg
  F : List Reg

def Rot.init : Rot := ⟨.rbx, .r11, [.rax, .rcx, .rdx, .rsi, .r8]⟩

def stepCode (B c T H z i m : Reg) : List Instr :=
  [.mov T (.reg .r9), .alu .test B (.imm 128), .cmov .e T (.reg .r10), .mov H (.reg B), .shift .sar H 1,
    .mov z (.reg c), .shift .sar z 63, .lea i { base := c, disp := 1 }, .mov m (.reg c), .neg m,
    .alu .cmp z (.reg T), .cmov .b .r9 (.reg H), .cmov .b i (.reg m), .alu .xor T (.reg z),
    .alu .sub H (.reg T)]

def Rot.step (r : Rot) : List Instr × Rot :=
  match r.F with
  | [T, H, z, i, m] => (stepCode r.B r.c T H z i m, ⟨H, i, [r.B, r.c, T, z, m]⟩)
  | _ => ([], r)

/-- `n` steps with the side work spread among them: after step `s`, the first
`⌊len / (n - s)⌋` (at least one) of the remaining items. -/
def group : Nat → Nat → Rot → List (List Instr) → List Instr × Rot
  | 0, _, r, side => (side.flatten, r)
  | k + 1, n, r, side =>
    let (st, r') := r.step
    let q := side.length / (k + 1)
    let q := if side = [] then 0 else max q 1
    let (rest, r'') := group k n r' (side.drop q)
    (st ++ (side.take q).flatten ++ rest, r'')

/-- `x := -1/f mod 2^32` (with `t`), for odd `f`: `3 f ⊕ 2` and three Newton steps. -/
def newton (f x t : Reg) : List (List Instr) :=
  [[.lea x { base := f, index := some f, scale := 2 }, .alu .xor x (.imm 2)]] ++
  (List.replicate 3 [.mov t (.reg f), .imul t x, .neg t, .alu .add t (.imm 2), .imul x t])

/-- The first group's side work: the update, `f_0⁻¹` and `γ`. -/
def side1 : List (List Instr) :=
  let v := (updStart ++ updLimb C true 0) :: (List.range (C.L - 1)).map (fun j => updLimb C true (j + 1))
  let sc := newton .r12 .r13 .r14 ++
    [[.store (fr FI) .r13],
     [.mov .r14 (.mem (fr G0)), .imul .r14 .r13, .mov .r15 (.mem (fr FH)), .imul .r14 .r15],
     [.mov .r15 (.mem (fr GH)), .alu .sub .r15 (.reg .r14), .alu32 .and .r15 (.imm 0x1ffffff)],
     [.shift .shl .r15 6, .store (fr GAM64) .r15, .alu .add .r15 (.reg .r15), .store (fr GAM128) .r15]]
  (List.range 26).map fun k =>
    (if k % C.gap = 1 ∧ k / C.gap < C.L then v.getD (k / C.gap) [] else []) ++ sc.getD k []

/-- The hand-over: `v1`, `r1` by rounding shifts, then the second group's `A`, `B`. -/
def handover (r : Rot) : List Instr × Rot :=
  match r.F with
  | nb :: rest =>
    let B := r.B
    ([.movImm64 .r12 0x100000000, .lea .r13 { base := .r9, index := some .r12 }, .shift .sar .r13 33,
      .lea .r14 { base := B, index := some .r12, scale := 2 }, .shift .sar .r14 34,
      .store (fr AOLD) .r9, .store (fr BOLD) B,
      .mov .r15 (.reg .r13), .mov .r12 (.mem (fr GAM64)), .imul .r15 .r12, .alu .add .r15 (.reg .r9),
      .alu32 .and .r15 (.imm 0x7fffffc0),
      .mov .r12 (.reg .r14), .mov nb (.mem (fr GAM128)), .imul .r12 nb, .alu .add .r12 (.reg B),
      .alu32 .and .r12 (.imm 0xffffff80),
      .mov .r9 (.reg .r15), .mov nb (.reg .r12), .alu .or nb (.mem (fr K60)), .shift .shr .r15 6, .shift .shr .r12 7,
      .store (fr G0B) .r12], ⟨nb, r.c, rest ++ [B]⟩)
  | [] => ([], r)

/-- `r = sext32(r)`. -/
def sext (r : Reg) : List Instr := [.shift .shl r 32, .shift .sar r 32]

/-- The second group's side work: `v1, r1, u1, q1`, `f_0⁻¹` of the second
group, and the lanes moved back. -/
def side2 : List (List Instr) :=
  let sc :=
    [[.lea .r12 { base := .r13, index := some .r13 }, .neg .r12, .store (fr V1) .r12],
     [.lea .r12 { base := .r14, index := some .r14 }, .neg .r12, .store (fr R1) .r12],
     [.mov .r12 (.mem (fr G0)), .imul .r13 .r12, .mov .r12 (.mem (fr AOLD)), .alu .and .r12 (.imm (-64)),
      .shift .shl .r12 20, .alu .sub .r12 (.reg .r13)],
     [.mov .r13 (.mem (fr FI)), .imul .r12 .r13] ++ sext .r12 ++
      [.alu .add .r12 (.reg .r12), .neg .r12, .store (fr U1) .r12],
     [.mov .r12 (.mem (fr G0)), .imul .r14 .r12, .mov .r12 (.mem (fr BOLD)), .alu .and .r12 (.imm (-128)),
      .shift .shl .r12 19, .alu .sub .r12 (.reg .r14)],
     [.mov .r13 (.mem (fr FI)), .imul .r12 .r13] ++ sext .r12 ++
      [.alu .add .r12 (.reg .r12), .neg .r12, .store (fr Q1) .r12]] ++
    newton .r15 .r13 .r14 ++ [[.store (fr FIB) .r13]]
  sc ++ List.replicate (25 - sc.length) []

/-- `dst = u [P] + v [Q]`, through `tmp` and `t`. -/
def lin2 (dst u v t tmp : Reg) (P Q : Nat) : List Instr :=
  [.mov dst (.reg u), .mov tmp (.mem (fr P)), .imul dst tmp, .mov t (.reg v), .mov tmp (.mem (fr Q)),
    .imul t tmp, .alu .add dst (.reg t)]

/-- `dst = (p F + q G) >> 52 mod 2^64` for the lanes' limbs 0–2 at `X0`
(`F` in lane 0, `G` in lane 1): the signed 128-bit sum of limb 0's products
by `mul` with the sign corrected, its bits from 52, and limbs 1 and 2's
products. -/
def lowWord (p q dst t : Reg) : List Instr :=
  [.mov .rax (.mem (fr X0)), .mul p, .mov .r9 (.reg .rax), .mov .r13 (.reg .rdx),
    .mov t (.reg p), .shift .sar t 63, .alu .and t (.mem (fr X0)), .alu .sub .r13 (.reg t),
    .mov .rax (.mem (fr (X0 + 8))), .mul q, .alu .add .r9 (.reg .rax), .alu .adc .r13 (.reg .rdx),
    .mov t (.reg q), .shift .sar t 63, .alu .and t (.mem (fr (X0 + 8))), .alu .sub .r13 (.reg t),
    .shld .r13 .r9 12,
    .mov t (.mem (fr X1)), .imul t p, .alu .add .r13 (.reg t), .mov t (.mem (fr (X1 + 8))), .imul t q,
    .alu .add .r13 (.reg t),
    .mov t (.mem (fr X2)), .imul t p, .mov .r14 (.mem (fr (X2 + 8))), .imul .r14 q, .alu .add t (.reg .r14),
    .shift .shl t 52, .alu .add .r13 (.reg t), .mov dst (.reg .r13)]

/-- `k = s(a) · 5 + s(b) · 10` for the signs `s` of `a` and `b`, into `k`, through `rax`, `rdx`. -/
def signMask (k : KReg) (a b : Reg) : List Instr :=
  [.mov .rax (.reg a), .shift .shr .rax 63, .lea .rax { base := .rax, index := some .rax, scale := 4 },
    .mov .rdx (.reg b), .shift .shr .rdx 63, .lea .rdx { base := .rdx, index := some .rdx, scale := 4 },
    .alu .add .rdx (.reg .rdx), .alu .add .rax (.reg .rdx), .kmovwK k .rax]

/-- The words `A`, `B`, `f_0`, `g_0`, `f_h`, `g_h` from `f`'s low word `fl`
(destroyed) and `g`'s `gl`: `r9 = A`, `r12 = f_0`, `rbx = B`. -/
def lowSplit (fl gl : Reg) : List Instr :=
  [.mov .r9 (.reg fl), .shift .shl .r9 38, .shift .shr .r9 32, .mov .r12 (.reg fl),
    .alu32 .and .r12 (.imm 0x3ffffff), .shift .shr fl 26, .store (fr FH) fl,
    .mov32 .rax (.reg gl), .alu32 .and .rax (.imm 0x3ffffff), .store (fr G0) .rax,
    .mov .rax (.reg gl), .shift .shr .rax 26, .store (fr GH) .rax] ++
  (if gl = .rbx then [] else [.mov .rbx (.reg gl)]) ++
  [.shift .shl .rbx 38, .shift .shr .rbx 31, .alu .or .rbx (.mem (fr K60))]

/-- The end of a pass: `v2, r2, u2, q2`, the pass's matrix, the signs' masks,
the next low words, and the registers of the steps back in place. -/
def boundary (r : Rot) : List Instr :=
  let B := r.B
  let free := [Reg.rcx, .rsi, .r11, .r8, .rbx, .rax, .rdx].filter fun x => x ≠ B ∧ x ≠ .rax ∧ x ≠ .rdx
  let a1 := Reg.r12
  let a2 := Reg.r15
  let a3 := free.getD 0 .rcx
  let a4 := free.getD 1 .rsi
  let t := free.getD 2 .r8
  let tmp := Reg.r10
  [.store (fr CSAVE) r.c, .movImm64 .r12 0x200000000, .lea .r13 { base := .r9, index := some .r12 },
    .shift .sar .r13 34, .lea .r14 { base := B, index := some .r12, scale := 2 }, .shift .sar .r14 35,
    .mov .r15 (.reg .r13), .mov tmp (.mem (fr G0B)), .imul .r15 tmp, .alu .and .r9 (.imm (-64)),
    .shift .shl .r9 19, .alu .sub .r9 (.reg .r15), .mov tmp (.mem (fr FIB)), .imul .r9 tmp] ++ sext .r9 ++
  [.mov .r15 (.reg .r14), .mov tmp (.mem (fr G0B)), .imul .r15 tmp, .alu .and B (.imm (-128)),
    .shift .shl B 18, .alu .sub B (.reg .r15), .mov tmp (.mem (fr FIB)), .imul B tmp] ++ sext B ++
  lin2 a1 .r9 .r13 t tmp U1 Q1 ++ lin2 a2 .r9 .r13 t tmp V1 R1 ++ lin2 a3 B .r14 t tmp U1 Q1 ++
  lin2 a4 B .r14 t tmp V1 R1 ++
  [.store (fr ND) a1, .store (fr (ND + 8)) a4, .store (fr (ND + 16)) a1, .store (fr (ND + 24)) a4,
    .store (fr NC) a2, .store (fr (NC + 8)) a3, .store (fr (NC + 16)) a2, .store (fr (NC + 24)) a3] ++
  signMask .k1 a1 a4 ++ signMask .k2 a2 a3 ++
  lowWord a1 a2 .r10 t ++ lowWord a3 a4 .rbx t ++ lowSplit .r10 .rbx ++
  [.mov .r11 (.mem (fr CSAVE)), .alu32 .xor .r10 (.reg .r10)]

/-- A pass. -/
def pass : List Instr :=
  let (g1, r1) := group 26 26 Rot.init (side1 C)
  let (h, r2) := handover r1
  let (g2, r3) := group 25 25 r2 side2
  g1 ++ h ++ g2 ++ boundary r3

/-- A pass's first group, which updates the lanes beside its steps: it is the lanes' shape's (`Cfg.L`, `Cfg.gap`). -/
def passHead : List Instr := (group 26 26 Rot.init (side1 C)).1

/-- The rest of a pass, the same for every shape: the registers the first group ends with do not depend on it. -/
def passTail : List Instr :=
  let (h, r2) := handover (group 26 26 Rot.init (side1 {})).2
  let (g2, r3) := group 25 25 r2 side2
  h ++ g2 ++ boundary r3

/-! ## The start -/

/-- Limb `j` (52 bits) of the words at `src i` (`n` words; the top limb not
masked when `top`), into `[dst j]`, through `rax`, `rdx` (`r15` the mask). -/
def limb (src : Nat → MemOp) (n : Nat) (top : Bool) (dst : MemOp) (j : Nat) : List Instr :=
  let at_ := 52 * j
  let i := at_ / 64
  let s := at_ % 64
  let (body, r) : List Instr × Reg :=
    if s ≠ 0 ∧ i + 1 < n then
      ([.mov .rax (.mem (src i)), .mov .rdx (.mem (src (i + 1))), .shld .rdx .rax (64 - s)], .rdx)
    else if s ≠ 0 then ([.mov .rax (.mem (src i)), .shift .shr .rax s], .rax)
    else ([.mov .rax (.mem (src i))], .rax)
  body ++ (if top then [] else [.alu .and r (.reg .r15)]) ++ [.store dst r]

/-- A broadcast of `v` (in `rax`) into `d`. -/
def bcast (d : VReg) (v : BitVec 64) : List Instr :=
  [.movImm64 .rax v, .eop (.vmovq d .rax), .eop (.vpbroadcastq d d)]

def start : List Instr :=
  [.alu .add .rdi (.imm (BitVec.ofNat 32 C.fb)), .store (fr (SAV)) .rbx, .store (fr (SAV + 8)) .r12, .store (fr (SAV + 16)) .r13,
    .store (fr (SAV + 24)) .r15, .movImm64 .r15 0xfffffffffffff,
    .movImm64 .rax 0x8000000000000, .store (fr BIASC) .rax,
    .movImm64 .rax 0x1000000000000000, .store (fr K60) .rax] ++
  bcast MASKV 0xfffffffffffff ++ bcast BIASV 0x8000000000000 ++
  [.mov .rax (.mem (wsm C C.minv)), .alu .and .rax (.reg .r15), .eop (.vmovq MINVV .rax),
    .eop (.vpbroadcastq MINVV MINVV), ebin .vpxorq ZERO ZERO ZERO,
    .storeImm (fr (STG)) 0, .storeImm (fr (STG + 8)) 0, .storeImm (fr (STG + 16)) (-1),
    .storeImm (fr (STG + 24)) (-1), .evLoad DEV (fr (STG))] ++
  -- the modulus's limbs, each four times
  (List.range C.L).flatMap (fun j =>
    limb (fun i => wsm C (C.mo + 8 * i)) C.n false (fr (MV + 32 * j)) j ++
    [.mov .rax (.mem (fr (MV + 32 * j))), .store (fr (MV + 32 * j + 8)) .rax,
      .store (fr (MV + 32 * j + 16)) .rax, .store (fr (MV + 32 * j + 24)) .rax]) ++
  -- lanes f = m, g = x, d = 0, e = st (the first matrix, -2^52, negates them)
  ([(0, C.mo), (1, C.x), (3, C.st)].flatMap fun (l, b) =>
    (List.range C.L).flatMap fun j => limb (fun i => wsm C (b + 8 * i)) C.n false (fr (STG + 32 * j + 8 * l)) j) ++
  (List.range C.L).map (fun j => .storeImm (fr (STG + 32 * j + 16)) 0) ++
  (List.range C.L).map (fun j => .evLoad (xr j) (fr (STG + 32 * j))) ++
  [ebin .vpaddq (xr (C.L - 1)) (xr (C.L - 1)) BIASV, .movImm64 .rax (-0x10000000000000)] ++
  ([0, 8, 16, 24].flatMap fun o => [.store (fr (ND + o)) .rax, .storeImm (fr (NC + o)) 0]) ++
  [.mov32 .rax (.imm 15), .kmovwK .k1 .rax, .mov32 .rax (.imm 0), .kmovwK .k2 .rax] ++
  -- the first low words
  [.mov .r9 (.mem (wsm C C.mo)), .neg .r9, .mov .r12 (.reg .r9), .alu32 .and .r12 (.imm 0x3ffffff),
    .mov .rax (.reg .r9), .shift .shr .rax 26, .store (fr FH) .rax, .shift .shl .r9 38, .shift .shr .r9 32,
    .mov .rbx (.mem (wsm C C.x)), .neg .rbx, .mov32 .rax (.reg .rbx), .alu32 .and .rax (.imm 0x3ffffff),
    .store (fr G0) .rax, .mov .rax (.reg .rbx), .shift .shr .rax 26, .store (fr GH) .rax,
    .shift .shl .rbx 38, .shift .shr .rbx 31, .alu .or .rbx (.mem (fr K60)),
    .alu32 .xor .r11 (.reg .r11), .alu32 .xor .r10 (.reg .r10)]

/-! ## The end -/

def dl (j : Nat) : MemOp := fr (STG + 32 * j + 16)
def W8 : List Reg := [.r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
def w (i : Nat) : Reg := W8.getD i .r8

/-- The end for six words: the words in registers. -/
def finish6 : List Instr :=
  updStart ++ (List.range 8).flatMap (updLimb C true) ++
  (List.range 8).map (fun j => .evStore (fr (STG + 32 * j)) (xr j)) ++
  -- d's limbs to seven words (the top signed)
  ([.mov .r8 (.mem (dl 1)), .mov .r9 (.reg .r8), .shift .shl .r8 52, .alu .or .r8 (.mem (dl 0)),
    .shift .shr .r9 12, .mov .rax (.mem (dl 2)), .mov .r10 (.reg .rax), .shift .shl .rax 40, .alu .or .r9 (.reg .rax),
    .shift .shr .r10 24, .mov .rax (.mem (dl 3)), .mov .r11 (.reg .rax), .shift .shl .rax 28, .alu .or .r10 (.reg .rax),
    .shift .shr .r11 36, .mov .rax (.mem (dl 4)), .mov .r12 (.reg .rax), .shift .shl .rax 16, .alu .or .r11 (.reg .rax),
    .shift .shr .r12 48, .mov .rax (.mem (dl 5)), .shift .shl .rax 4, .alu .or .r12 (.reg .rax),
    .mov .rax (.mem (dl 6)), .mov .r13 (.reg .rax), .shift .shl .rax 56, .alu .or .r12 (.reg .rax),
    .shift .shr .r13 8, .mov .r14 (.mem (dl 7)), .alu .sub .r14 (.mem (fr BIASC)), .mov .rax (.reg .r14),
    .shift .shl .rax 44, .alu .or .r13 (.reg .rax), .shift .sar .r14 20] : List Instr) ++
  -- negated if f = -1 (bit 1 of f's limb 0)
  ([.mov .rcx (.mem (fr (STG))), .shift32 .shr .rcx 1, .alu32 .and .rcx (.imm 1), .mov .rdx (.reg .rcx), .neg .rdx] : List Instr) ++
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
  [.mov .rbx (.mem (fr (SAV))), .mov .r12 (.mem (fr (SAV + 8))),
    .mov .r13 (.mem (fr (SAV + 16))), .mov .r15 (.mem (fr (SAV + 24))),
    .alu .sub .rdi (.imm (BitVec.ofNat 32 C.fb)), .mov32 .rax (.imm 0), .kmovwK .k1 .rax, .kmovwK .k2 .rax,
    .vop .vzeroupper]

/-! ### The end for more than six words

After the last update, `rdi` is set back to the working space's base, and the
rest addresses it by `Mont.X86_64.sc`: `W` and `T`, `n + 1` words each, in the
working area at `MV`. -/

/-- Byte `o` of the working area, from the working space's base. -/
def fo (o : Nat) : Nat := C.fb + o
/-- Word `i` of `W`, and of `T`. -/
def oW (i : Nat) : Nat := fo C (MV + 8 * i)
def oT (i : Nat) : Nat := fo C (MV + 8 * (C.n + 1) + 8 * i)
/-- `d`'s limb `j` in the staging area. -/
def sdl (j : Nat) : MemOp := Mont.X86_64.sc (fo C (STG + 32 * j + 16))

/-- The limbs of `L` that have bits in word `i` (the top one, signed, in every word above it too). -/
def dterms (L i : Nat) : List Nat :=
  (List.range L).filter fun j => 52 * j < 64 * i + 64 ∧ (j + 1 = L ∨ 64 * i < 52 * j + 52)

/-- Limb `j`'s bits in word `i`, into `r`. -/
def dterm (i j : Nat) (r : Reg) : List Instr :=
  [.mov r (.mem (sdl C j))] ++
    (if 52 * j ≤ 64 * i then
      (if 64 * i - 52 * j = 0 then [] else if j + 1 = C.L then [.shift .sar r (min (64 * i - 52 * j) 63)]
       else [.shift .shr r (64 * i - 52 * j)])
     else [.shift .shl r (52 * j - 64 * i)])

/-- Word `i` of `d` from its limbs (the top one, unbiased, signed), into `rax`, through `rdx`. -/
def dword (i : Nat) : List Instr :=
  match dterms C.L i with
  | [] => [.mov32 .rax (.imm 0)]
  | t :: ts => dterm C i t .rax ++ ts.flatMap fun j => dterm C i j .rdx ++ [.alu .or .rax (.reg .rdx)]

/-- `rdi` back at the working space, and `d`'s top limb unbiased. -/
def fmA : List Instr :=
  [.alu .sub .rdi (.imm (BitVec.ofNat 32 C.fb)),
    .mov .rax (.mem (sdl C (C.L - 1))), .alu .sub .rax (.mem (Mont.X86_64.sc (fo C BIASC))),
    .store (sdl C (C.L - 1)) .rax]

/-- `d`'s limbs to the `n + 1` words of `W`. -/
def fmW : List Instr :=
  (List.range (C.n + 1)).flatMap fun i => dword C i ++ [.store (Mont.X86_64.sc (oW C i)) .rax]

/-- `W` negated if `f = -1` (bit 1 of `f`'s limb 0): `T = 0 - W`, and `T` selected under the mask
`rax`, zero for `f = -1`. -/
def fmN : List Instr :=
  Mont.X86_64.zeroWords (C.n + 1) (oT C 0) ++ Mont.X86_64.chainW .sub .sbb (C.n + 1) (oT C 0) (oT C 0) (oW C 0) ++
  [.mov .rax (.mem (Mont.X86_64.sc (fo C STG))), .shift .shr .rax 1, .alu32 .and .rax (.imm 1),
    .alu .sub .rax (.imm 1)] ++
  Mont.X86_64.selectsW (C.n + 1) (oT C 0) (oW C 0)

/-- `W += 32 m`: `T = 32 m`, then added. -/
def fm32 : List Instr :=
  Mont.X86_64.zeroWords C.n (oT C 0) ++ [.mov32 .rcx (.imm 32)] ++ Mont.X86_64.memRow C.n (oT C 0) C.mo ++
  [.store (Mont.X86_64.sc (oT C C.n)) .rsi] ++ Mont.X86_64.chainW .add .adc (C.n + 1) (oW C 0) (oW C 0) (oT C 0)

/-- `W += q m` for `q = -m⁻¹ W mod 2^64`, after which its low word is zero. -/
def fmR : List Instr :=
  [.mov .r8 (.mem (Mont.X86_64.sc (oW C 0))), .mov .rcx (.mem (Mont.X86_64.sc C.minv)), .imul .rcx .r8] ++
  Mont.X86_64.memRow C.n (oW C 0) C.mo ++
  [.mov .r8 (.mem (Mont.X86_64.sc (oW C C.n))), .alu .add .r8 (.reg .rsi), .store (Mont.X86_64.sc (oW C C.n)) .r8]

/-- The modulus, with `W / 2^64` (`W`'s words from 1) as the number `csubW` reduces. -/
def fmMod : VG.Impl.Mont.Mod := { n := C.n, mo := C.mo, tmp := oW C 1, minv := 0 }

/-- `W / 2^64 mod m` to `out`, then the registers restored. -/
def fmE : List Instr :=
  [.alu32 .xor .r9 (.reg .r9)] ++ Mont.X86_64.csubW (fmMod C) C.out ++
  [.mov .rbx (.mem (Mont.X86_64.sc (fo C SAV))), .mov .r12 (.mem (Mont.X86_64.sc (fo C (SAV + 8)))),
    .mov .r13 (.mem (Mont.X86_64.sc (fo C (SAV + 16)))), .mov .r15 (.mem (Mont.X86_64.sc (fo C (SAV + 24)))),
    .mov32 .rax (.imm 0), .kmovwK .k1 .rax, .kmovwK .k2 .rax, .vop .vzeroupper]

/-- The end for more than six words: the words in the working area. -/
def finishM : List Instr :=
  updStart ++ (List.range C.L).flatMap (updLimb C true) ++
  (List.range C.L).map (fun j => .evStore (fr (STG + 32 * j)) (xr j)) ++
  fmA C ++ fmW C ++ fmN C ++ fm32 C ++ fmR C ++ fmE C

/-- The end. -/
def finish : List Instr := if C.n = 6 then finish6 C else finishM C

/-- The count of passes left, in the opmask register `k3`, which nothing else uses, rather than in
the working area: so that it stays public where the constant-time check does not know the working
area's address (after code that moves `rdi` by a register). `kmovw` moves it in and out, which the
check follows, and which, unlike a legacy SSE `movq` among AVX code, costs no state transition. -/
def CNTK : KReg := .k3

/-- The count of passes, set. -/
def cntInit : List Instr := [.mov32 .rax (.imm (BitVec.ofNat 32 C.passes)), .kmovwK .k3 .rax]

/-- The count, less one, through `rax`. -/
def cntDec : List Instr := [.kmovwR .rax .k3, .alu .sub .rax (.imm 1), .kmovwK .k3 .rax]

/-- The inversion. -/
def code : Prog isa :=
  .seq (.block (start C ++ cntInit C)) (.seq (.loop (.block (pass C ++ cntDec)) .ne) (.block (finish C)))

/-- The inversion as its code is emitted: the rest of a pass (`passTail`) a function of its own, which the inversions
of six and of nine words share. -/
def codeC : Prog isa :=
  .seq (.block (start C ++ cntInit C))
    (.seq (.loop (.seq (.block (passHead C)) (.seq (.call "vg_inv_ifma_pass" (.block passTail)) (.block cntDec))) .ne)
      (.block (finish C)))

end VG.Impl.Weierstrass.X86_64.Inv52
