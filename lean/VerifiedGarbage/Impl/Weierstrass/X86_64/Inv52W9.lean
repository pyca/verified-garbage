module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv52

/-!
# P-521 on x86-64 with AVX512_IFMA: inversion by packed divsteps

`Inv52`'s inversion for nine words: the same passes of 26 + 25 half-delta
steps on packed words (the steps, the hand-over and the pass's end are
`Inv52`'s), twenty-four of them (`1224 ≥ 1201` divsteps, `divsteps_1201`),
with the lanes `[f, g, d, e]` in eleven 52-bit limbs (the top one biased by
`2^51`).

* The lanes are updated in place: limb `j` of the result needs limbs `j` and
  `j + 1` of the lanes, so it replaces limb `j` once limb `j + 1`'s low
  products are taken. `P-521`'s callers keep values in `xmm0`–`xmm5` and
  `xmm10`, which leaves 25 vector registers: the eleven limbs
  (`xmm6`–`xmm9`, `xmm11`–`xmm14`, `ymm16`, `ymm30`, `ymm31`), `Inv52`'s
  thirteen named ones (`ymm17`–`ymm29`), and `xmm15` unused.
* The pass count is in `k3`, as `Inv52`'s.
* The end: `d`'s limbs to nine words (the top one signed: `|d| < 32 m < 2^526`),
  negated if `f = -1`, plus `32 m`, reduced by `2^19` and once by `m` into
  `[0, m)`, in the working area's words rather than in registers, as nine
  words and their temporaries do not fit in them.

The working space's words are those of `vg_inv9_ifma`: the modulus at `mo`,
the input at `x`, the constant `2^19 R² mod m` (`R = 2^576`) at `st`,
`-1/m mod 2^64` at `minv`, and the result at `out`. The working area is
`FRAME` bytes at `fb`; `rdi` points at it from the start to the end.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86_64.Inv52W9

open VG.X86_64
open VG.Impl.Weierstrass.X86_64.Inv52 (Cfg fr wsm ebin madd DIAG ACR UNB TT CAR SUM VO VON ZERO MASKV BIASV
  MINVV DEV Rot group newton handover sext boundary limb bcast K60 CSAVE G0 FH GH FI GAM64 GAM128 BIASC ND NC
  X0 FIB U1 Q1 V1 R1)

/-- `vg_inv9`'s arguments, and the working area past the tables of bits. -/
def p521 : Cfg := { mo := 1288, x := 1360, out := 2152, st := 2224, minv := 4024, passes := 24, fb := 4640 }

variable (C : Cfg)

/-! ## The working area: `Inv52`'s up to `MV`, then eleven limbs' worth -/

/-- The modulus's limbs, each in four quadwords. -/
def MV : Nat := 320
/-- The lanes at the start and the end. -/
def STG : Nat := 672
/-- The callee-saved `rbx`, `r12`, `r13` and `r15`. -/
def SAV : Nat := 1024
/-- The words at the end (`d`, then `32 m`, `q m` and `d - m`). -/
def WD : Nat := 320
def WM : Nat := 400
def FRAME : Nat := 1056

/-- The Montgomery radix of nine words. -/
def R576 : Nat := 2 ^ 576

/-- The seed its caller stores at `st`: `2^19 R² mod m`. -/
def seed (m : Nat) : Nat := 2 ^ 19 * R576 ^ 2 % m

/-! ## Vector registers -/

def X : List VReg :=
  [.lo .xmm6, .lo .xmm7, .lo .xmm8, .lo .xmm9, .lo .xmm11, .lo .xmm12, .lo .xmm13, .lo .xmm14, .hi .xmm16,
    .hi .xmm30, .hi .xmm31]
def xr (j : Nat) : VReg := X.getD j (.lo .xmm6)

/-! ## The update of the lanes by the pass's matrix, in place -/

def updStart : List Instr :=
  [.evLoad DIAG (fr ND), .evLoad ACR (fr NC),
    ebin .vpaddq UNB DIAG ACR, .eop (.vpsraq UNB UNB 1), ebin .vpsubq UNB UNB BIASV,
    ebin .vpandq DIAG DIAG MASKV, ebin .vpandq ACR ACR MASKV,
    .eop (.vpermq VO (xr 0) 0xb1),
    ebin .vpxorq SUM SUM SUM, madd false SUM DIAG (xr 0), madd false SUM ACR VO,
    ebin .vpandq CAR SUM MASKV, ebin .vpxorq TT TT TT, madd false TT CAR MINVV,
    ebin .vpandq TT TT DEV, .evMadd52Load false SUM TT (fr MV), .eop (.shift .vpsrlq CAR SUM 52)]

/-- Limb `j`: its high products, the next limb's low ones, the carry, and the
limb into `X[j]` (limbs 0–2 also to the frame). -/
def updLimb (j : Nat) : List Instr :=
  let o := if j % 2 = 0 then VO else VON
  let on := if j % 2 = 0 then VON else VO
  [ebin .vpxorq SUM SUM SUM, .kAddSub true SUM .k1 ZERO (xr j), .kAddSub true SUM .k2 SUM o,
    madd true SUM DIAG (xr j), madd true SUM ACR o, .evMadd52Load true SUM TT (fr (MV + 32 * j))] ++
  if j < 10 then
    [.eop (.vpermq on (xr (j + 1)) 0xb1), madd false SUM DIAG (xr (j + 1)), madd false SUM ACR on,
      .evMadd52Load false SUM TT (fr (MV + 32 * (j + 1))), ebin .vpaddq SUM SUM CAR,
      .eop (.vpsraq CAR SUM 52), ebin .vpandq (xr j) SUM MASKV] ++
    (if j < 3 then [.evStore (fr (X0 + 32 * j)) (xr j)] else [])
  else [ebin .vpsubq SUM SUM UNB, ebin .vpaddq (xr 10) SUM CAR]

/-! ## A pass -/

/-- The first group's side work: the update (at every other step), `f_0⁻¹` and `γ`. -/
def side1 : List (List Instr) :=
  let v := (updStart ++ updLimb 0) :: (List.range 10).map (fun j => updLimb (j + 1))
  let sc := newton .r12 .r13 .r14 ++
    [[.store (fr FI) .r13],
     [.mov .r14 (.mem (fr G0)), .imul .r14 .r13, .mov .r15 (.mem (fr FH)), .imul .r14 .r15],
     [.mov .r15 (.mem (fr GH)), .alu .sub .r15 (.reg .r14), .alu32 .and .r15 (.imm 0x1ffffff)],
     [.shift .shl .r15 6, .store (fr GAM64) .r15, .alu .add .r15 (.reg .r15), .store (fr GAM128) .r15]]
  (List.range 26).map fun k =>
    (if k % 2 = 1 ∧ k / 2 < 11 then v.getD (k / 2) [] else []) ++ sc.getD k []

/-- The second group's side work: `v1, r1, u1, q1` and `f_0⁻¹` of the second group. -/
def side2 : List (List Instr) :=
  let sc :=
    [[.lea .r12 { base := .r13, index := some .r13 }, .neg .r12, .store (fr V1) .r12],
     [.lea .r12 { base := .r14, index := some .r14 }, .neg .r12, .store (fr R1) .r12],
     [.mov .r12 (.mem (fr G0)), .imul .r13 .r12, .mov .r12 (.mem (fr Inv52.AOLD)), .alu .and .r12 (.imm (-64)),
      .shift .shl .r12 20, .alu .sub .r12 (.reg .r13)],
     [.mov .r13 (.mem (fr FI)), .imul .r12 .r13] ++ sext .r12 ++
      [.alu .add .r12 (.reg .r12), .neg .r12, .store (fr U1) .r12],
     [.mov .r12 (.mem (fr G0)), .imul .r14 .r12, .mov .r12 (.mem (fr Inv52.BOLD)), .alu .and .r12 (.imm (-128)),
      .shift .shl .r12 19, .alu .sub .r12 (.reg .r14)],
     [.mov .r13 (.mem (fr FI)), .imul .r12 .r13] ++ sext .r12 ++
      [.alu .add .r12 (.reg .r12), .neg .r12, .store (fr Q1) .r12]] ++
    newton .r15 .r13 .r14 ++ [[.store (fr FIB) .r13]]
  sc ++ List.replicate (25 - sc.length) []

def pass : List Instr :=
  let (g1, r1) := group 26 26 Rot.init side1
  let (h, r2) := handover r1
  let (g2, r3) := group 25 25 r2 side2
  g1 ++ h ++ g2 ++ boundary r3

/-! ## The start -/

def start : List Instr :=
  [.alu .add .rdi (.imm (BitVec.ofNat 32 C.fb)), .store (fr SAV) .rbx, .store (fr (SAV + 8)) .r12,
    .store (fr (SAV + 16)) .r13, .store (fr (SAV + 24)) .r15, .movImm64 .r15 0xfffffffffffff,
    .movImm64 .rax 0x8000000000000, .store (fr BIASC) .rax,
    .movImm64 .rax 0x1000000000000000, .store (fr K60) .rax] ++
  bcast MASKV 0xfffffffffffff ++ bcast BIASV 0x8000000000000 ++
  [.mov .rax (.mem (wsm C C.minv)), .alu .and .rax (.reg .r15), .eop (.vmovq MINVV .rax),
    .eop (.vpbroadcastq MINVV MINVV), ebin .vpxorq ZERO ZERO ZERO,
    .storeImm (fr STG) 0, .storeImm (fr (STG + 8)) 0, .storeImm (fr (STG + 16)) (-1),
    .storeImm (fr (STG + 24)) (-1), .evLoad DEV (fr STG)] ++
  -- the modulus's limbs, each four times
  (List.range 11).flatMap (fun j =>
    limb (fun i => wsm C (C.mo + 8 * i)) 9 false (fr (MV + 32 * j)) j ++
    [.mov .rax (.mem (fr (MV + 32 * j))), .store (fr (MV + 32 * j + 8)) .rax,
      .store (fr (MV + 32 * j + 16)) .rax, .store (fr (MV + 32 * j + 24)) .rax]) ++
  -- lanes f = m, g = x, d = 0, e = st (the first matrix, -2^52, negates them)
  ([(0, C.mo), (1, C.x), (3, C.st)].flatMap fun (l, b) =>
    (List.range 11).flatMap fun j => limb (fun i => wsm C (b + 8 * i)) 9 false (fr (STG + 32 * j + 8 * l)) j) ++
  (List.range 11).map (fun j => .storeImm (fr (STG + 32 * j + 16)) 0) ++
  (List.range 11).map (fun j => .evLoad (xr j) (fr (STG + 32 * j))) ++
  [ebin .vpaddq (xr 10) (xr 10) BIASV, .movImm64 .rax (-0x10000000000000)] ++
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

/-- Limb `j` of `d` (lane 2) at the end. -/
def dl (j : Nat) : MemOp := fr (STG + 32 * j + 16)
/-- Word `i` of the end's numbers. -/
def wd (i : Nat) : MemOp := fr (WD + 8 * i)
def wm (i : Nat) : MemOp := fr (WM + 8 * i)
/-- The nine words' registers. -/
def W9 : List Reg := [.r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15, .rbx]
def w (i : Nat) : Reg := W9.getD i .r8

/-- Word `i` (`i < 9`) of `d` from its limbs, into `w i`, through `rax`: the
limbs `52 i / 64`… that its 64 bits cover; the top limb, already unbiased
in `rcx`, signed. -/
def dWord (i : Nat) : List Instr :=
  let a := 64 * i / 52
  let s := 64 * i % 52
  let src (k : Nat) : Src := if k = 10 then .reg .rcx else .mem (dl k)
  [.mov (w i) (src a)] ++ (if s = 0 then [] else [.shift (if a = 10 then .sar else .shr) (w i) s]) ++
  [.mov .rax (src (a + 1)), .shift .shl .rax (52 - s), .alu .or (w i) (.reg .rax)] ++
  (if 104 - s < 64 ∧ a + 2 ≤ 10 then [.mov .rax (src (a + 2)), .shift .shl .rax (104 - s), .alu .or (w i) (.reg .rax)]
    else [])

def finish : List Instr :=
  updStart ++ (List.range 11).flatMap updLimb ++
  (List.range 11).map (fun j => .evStore (fr (STG + 32 * j)) (xr j)) ++
  -- d's limbs to nine words (the top signed)
  [.mov .rcx (.mem (dl 10)), .alu .sub .rcx (.mem (fr BIASC))] ++ (List.range 9).flatMap dWord ++
  -- negated if f = -1 (bit 1 of f's limb 0)
  [.mov .rcx (.mem (fr STG)), .shift32 .shr .rcx 1, .alu32 .and .rcx (.imm 1), .mov .rdx (.reg .rcx), .neg .rdx] ++
  (List.range 9).map (fun i => .alu .xor (w i) (.reg .rdx)) ++
  [.alu .add .r8 (.reg .rcx)] ++ (List.range 8).map (fun i => .alu .adc (w (i + 1)) (.imm 0)) ++
  -- + 32 m: its words into the working area, then added
  [.mov .rax (.mem (wsm C C.mo)), .shift .shl .rax 5, .store (wm 0) .rax] ++
  ((List.range 8).flatMap fun i =>
    [.mov .rax (.mem (wsm C (C.mo + 8 * (i + 1)))), .mov .rdx (.mem (wsm C (C.mo + 8 * i))), .shld .rax .rdx 5,
      .store (wm (i + 1)) .rax]) ++
  [.alu .add .r8 (.mem (wm 0))] ++ (List.range 8).map (fun i => .alu .adc (w (i + 1)) (.mem (wm (i + 1)))) ++
  -- reduction by 2^19: `+ q m`, `q = -m⁻¹ w₀ mod 2^19`, then the nine words shifted
  [.mov .rdx (.mem (wsm C C.minv)), .imul .rdx .r8, .alu32 .and .rdx (.imm 0x7ffff), .alu32 .xor .rsi (.reg .rsi)] ++
  ((List.range 9).flatMap fun i =>
    [.mulx .rcx .rax (.mem (wsm C (C.mo + 8 * i))), .adcx (w i) (.reg .rax),
      .adox (if i = 8 then .rsi else w (i + 1)) (.reg .rcx)]) ++
  [.mov32 .rax (.imm 0), .adcx .rsi (.reg .rax)] ++
  [.shld .rsi .rbx 45] ++ (List.range 8).map (fun k => .shld (w (8 - k)) (w (7 - k)) 45) ++
  -- the conditional subtraction: `r - m` into the working area, then `r` where it borrows
  ((List.range 9).flatMap fun i =>
    [.mov .rax (.reg (if i = 8 then .rsi else w (i + 1))),
      .alu (if i = 0 then .sub else .sbb) .rax (.mem (wsm C (C.mo + 8 * i))), .store (wd i) .rax]) ++
  ((List.range 9).flatMap fun i =>
    [.mov .rax (.mem (wd i)), .cmov .b .rax (.reg (if i = 8 then .rsi else w (i + 1))),
      .store (wsm C (C.out + 8 * i)) .rax]) ++
  [.mov .rbx (.mem (fr SAV)), .mov .r12 (.mem (fr (SAV + 8))),
    .mov .r13 (.mem (fr (SAV + 16))), .mov .r15 (.mem (fr (SAV + 24))),
    .alu .sub .rdi (.imm (BitVec.ofNat 32 C.fb)), .mov32 .rax (.imm 0), .kmovwK .k1 .rax, .kmovwK .k2 .rax,
    .vop .vzeroupper]

/-- The inversion. -/
def code : Prog isa :=
  .seq (.block (start C ++ Inv52.cntInit C)) (.seq (.loop (.block (pass ++ Inv52.cntDec)) .ne) (.block (finish C)))

end VG.Impl.Weierstrass.X86_64.Inv52W9
