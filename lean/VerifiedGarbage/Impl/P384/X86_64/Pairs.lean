module

public import VerifiedGarbage.Impl.Mont.X86_64

/-!
# P-384's products modulo `p` two at a time, on x86-64

`vg_p384_mul2` and `vg_p384_sqr2`: two Montgomery products (or squares) modulo
P-384's `p` in one call, for the baseline signed comb, whose mixed addition
and doubling group their products in pairs. Each product is by columns
(product scanning, Comba): column `c` sums the products `a_i b_j` with
`i + j = c` in three registers that rotate (`cAcc`), and stores its low word
into a temporary area of twelve words. Product 1's twelve words are made
first (`colsP1`); then product 2's columns are made while product 1's low
half is reduced by six rounds of P-384's reduction (`round7`), in seven
registers that rotate (`win7`), its high half added and the result reduced
below `p` (`addHigh`, `csubO`); then product 2's low half is reduced, and so
on. The squares compute each product of two different words once and add
it twice.

The operands are offsets in the working space (at `rdi`), the caller's in
registers: for `vg_p384_mul2` `[o₁] = [a₁] [b₁] R⁻¹` and `[o₂] = [a₂]
[b₂] R⁻¹ mod p` (`R = 2³⁸⁴`) with `a₁` in `r10`, `b₁` in `r11`, `o₁` in
`r12`, `a₂` in `r14`, `b₂` in `r15` and `o₂` in `r13`; for `vg_p384_sqr2`
`[o₁] = [a₁]²R⁻¹`, `[o₂] = [a₂]²R⁻¹` with `a₁` in `r10`, `o₁` in `r12`, `a₂`
in `r14` and `o₂` in `r13`. `[o₁]` is written before `[a₂]` and `[b₂]` are
read. Each product is read through `[rdi + r + 8 i]`, the offset in `r`.
P-384's `p` is read from the working space (`modOff`); the temporary areas
are `P1L`, `P1H`, `P2L` and `P2H`. `o₁`, `o₂` and the caller's `rbx` and `rsi`
are kept in `xmm0` to `xmm3` (`keepIn`, `keepOut`), so that the functions keep
in memory nothing that their caller's constant-time analysis must trust.

The comb's selection of an entry by columns runs in units (`selUnit`): unit `k`
keeps qword `q` of the comb's entries `2k` and `2k + 1` (the column `q` of the
comb's table, 16 bytes at `[rdx + 256 q]`) in `xmm_q` under the mask of the
entry's index (`pcmpeqd` of the counter at `CTR` with `xmm15`), then advances
the counter (by `xmm14`) and the column pointer in `rdx`.
-/

@[expose] public section

namespace VG.Impl.P384.X86_64.Pairs

open VG.X86_64 VG.Impl.Mont.X86_64

/-! ## The working space -/

/-- Where P-384's `p` is: slot 0. -/
def modOff : Nat := 64
/-- Product 1's low and high halves (slots 17 and 18), product 2's (slot 19 and
the products' temporary slot). -/
def P1L : Nat := 880
def P1H : Nat := 928
def P2L : Nat := 976
def P2H : Nat := 4048
/-- Slot 40, the selection's scratch, from `O1W`, and its counter at `CTR`. -/
def O1W : Nat := 1984
def CTR : Nat := 2008

/-- `[rdi + r + d]`. -/
def ix (r : Reg) (d : Nat) : MemOp := { base := .rdi, index := some r, disp := d }

/-! ## Products by columns -/

/-- The accumulator's registers in column `c`: they rotate, the low word of
one column becoming the top word of the next once stored. -/
def cAcc (c k : Nat) : Reg := [Reg.rcx, .r8, .r9].getD ((c + k) % 3) .rcx

/-- `rdx:rax` added to the accumulator of column `c`. -/
def accAdd (c : Nat) : List Instr :=
  [.alu .add (cAcc c 0) (.reg .rax), .alu .adc (cAcc c 1) (.reg .rdx), .alu .adc (cAcc c 2) (.imm 0)]

/-- `[ra + 8 i] · [rb + 8 j]` added to the accumulator of column `c`, twice
if `two`. -/
def term (ra rb : Reg) (c : Nat) (t : Nat × Nat × Bool) : List Instr :=
  [.mov .rax (.mem (ix ra (8 * t.1))), .mov .rdx (.mem (ix rb (8 * t.2.1))), .mul .rdx] ++ accAdd c ++
    if t.2.2 then accAdd c else []

/-- The terms of column `c` of a product: `(i, c - i)`, each once. -/
def mulTerms (c : Nat) : List (Nat × Nat × Bool) :=
  ((List.range 6).filter fun i => i ≤ c ∧ c - i < 6).map fun i => (i, c - i, false)

/-- The terms of column `c` of a square: `(i, c - i)` for `i < c - i`, twice, and
`(c / 2, c / 2)` once for even `c`. -/
def sqrTerms (c : Nat) : List (Nat × Nat × Bool) :=
  ((List.range 6).filter fun i => 2 * i < c ∧ c - i < 6).map (fun i => (i, c - i, true)) ++
    if c % 2 = 0 ∧ c / 2 < 6 then [(c / 2, c / 2, false)] else []

/-- Column `c`: its terms, then its low word stored at `[dst c]` and cleared. -/
def col (ra rb : Reg) (ts : Nat → List (Nat × Nat × Bool)) (dst : Nat → Nat) (c : Nat) : List Instr :=
  (ts c).flatMap (term ra rb c) ++ [.store (sc (dst c)) (cAcc c 0), .alu32 .xor (cAcc c 0) (.reg (cAcc c 0))]

/-- Where product 1's column `c` goes: `P1L + 8 c` (`P1H` follows `P1L`). -/
def p1At (c : Nat) : Nat := P1L + 8 * c

/-- Where product 2's column `c` goes: the low half at `P2L`, the high half
at `P2H`. -/
def p2At (c : Nat) : Nat := if c < 6 then P2L + 8 * c else P2H + 8 * (c - 6)

/-- The accumulator cleared. -/
def clearAcc : List Instr :=
  [.alu32 .xor .rcx (.reg .rcx), .alu32 .xor .r8 (.reg .r8), .alu32 .xor .r9 (.reg .r9)]

/-! ## P-384's reduction -/

/-- The registers of the reductions' window: round `i`'s word `j` is
`win7 (i + j)`. -/
def win7 (k : Nat) : Reg := [Reg.rbx, .rbp, .rsi, .r10, .r11, .r12, .r13].getD (k % 7) .rbx

/-- A round of P-384's reduction on the six words `d₀ … d₅` (`T < 2³⁸⁴`):
`u = d₀ (2³² + 1) mod 2⁶⁴` into `d₆`, `⌊u c / 2⁶⁴⌋` for `c = 2³⁸⁴ - p` into
`d₀`, `rdx`, `rax`, subtracted from `d₁ … d₅, u`: `d₁ … d₆` become
`(T + u p) / 2⁶⁴`. -/
def round7 (d0 d1 d2 d3 d4 d5 d6 : Reg) : List Instr :=
  [.mov d6 (.reg d0), .shift .shl d6 32, .alu .add d6 (.reg d0),
    .movImm64 .rax sparseC0, .mul d6, .mov d0 (.reg .rdx),
    .mov32 .rax (.imm sparseC1), .mul d6,
    .alu .add d0 (.reg .rax), .alu .adc .rdx (.reg d6), .mov32 .rax (.imm 0), .alu32 .adc .rax (.reg .rax),
    .alu .sub d1 (.reg d0), .alu .sbb d2 (.reg .rdx), .alu .sbb d3 (.reg .rax), .alu .sbb d4 (.imm 0),
    .alu .sbb d5 (.imm 0), .alu .sbb d6 (.imm 0)]

/-- Round `i` on the window. -/
def roundW (i : Nat) : List Instr :=
  round7 (win7 i) (win7 (i + 1)) (win7 (i + 2)) (win7 (i + 3)) (win7 (i + 4)) (win7 (i + 5)) (win7 (i + 6))

/-- The window of round 0, and after six rounds. -/
def lowRegs : List Reg := [.rbx, .rbp, .rsi, .r10, .r11, .r12]
def hiRegs : List Reg := [.r13, .rbx, .rbp, .rsi, .r10, .r11]

/-- The low half at `t` into the window of round 0. -/
def loadLow (t : Nat) : List Instr := loads lowRegs t

/-- The high half at `t` added to the window after six rounds, its carry into
`r12` (free then). -/
def addHigh (t : Nat) : List Instr :=
  [.alu32 .xor .r12 (.reg .r12)] ++ chain .add .adc hiRegs t ++ [.alu .adc .r12 (.imm 0)]

/-- `[rax + d] = ts`, through the offset in `rax`. -/
def storesX : List Reg → Nat → List Instr
  | [], _ => []
  | t :: ts, d => .store (ix .rax d) t :: storesX ts (d + 8)

/-- `ts = [rax + d]` where CF is set. -/
def cmovsX : List Reg → Nat → List Instr
  | [], _ => []
  | t :: ts, d => .cmov .b t (.mem (ix .rax d)) :: cmovsX ts (d + 8)

/-- The sum after `addHigh` (below `2p`) reduced modulo `p` into `[o]`, the offset `o`
kept in `x`: stored there, `p` subtracted, and, if that borrowed, the sum taken
back from there. -/
def csubO (x : XReg) : List Instr :=
  [.movqR .rax x] ++ storesX hiRegs 0 ++ chain .sub .sbb hiRegs modOff ++
    [.alu .sbb .r12 (.imm 0)] ++ cmovsX hiRegs 0 ++ storesX hiRegs 0

/-! ## A unit of the selection -/

/-- `xmm_q`, the accumulator of column `q < 12`. -/
def selX (q : Nat) : XReg :=
  [XReg.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11].getD q .xmm0

/-- One unit: the mask of the counter (`xmm13`), the counter advanced, and
for each column `q` the 16 bytes at `[rdx + 256 q]` masked and or-ed into
`xmm_q`; then `rdx += 16`. Through `xmm12` and `xmm13`. -/
def selUnit : List Instr :=
  [.movdquLoad .xmm12 (sc CTR), .xop (.bin .movdqa .xmm13 .xmm12),
    .xop (.bin .pcmpeqd .xmm13 .xmm15), .xop (.bin .paddd .xmm12 .xmm14), .movdquStore (sc CTR) .xmm12] ++
  (List.range 12).flatMap (fun q =>
    [.movdquLoad .xmm12 { base := .rdx, disp := 256 * q }, .xop (.bin .pand .xmm12 .xmm13),
      .xop (.bin .por (selX q) .xmm12)]) ++
  [.alu .add .rdx (.imm 16)]

/-! ## The functions -/

/-- What the functions keep in vector registers, which they write no other way: `o₁` (`r12`) in
`xmm0`, `o₂` (`r13`) in `xmm1`, and the caller's `rbx` and `rsi` in `xmm2` and `xmm3`. -/
def keepIn : List Instr :=
  [.xop (.movq .xmm0 .r12), .xop (.movq .xmm1 .r13), .xop (.movq .xmm2 .rbx), .xop (.movq .xmm3 .rsi)]

/-- The caller's `rbx` and `rsi` back. -/
def keepOut : List Instr := [.movqR .rbx .xmm2, .movqR .rsi .xmm3]

/-- Phase 1: `o₁`, `o₂`, `rbx` and `rsi` kept (`keepIn`), then product 1's columns into `P1L`,
`P1H`. -/
def phase1 (ra rb : Reg) (ts : Nat → List (Nat × Nat × Bool)) : List Instr :=
  keepIn ++ clearAcc ++ (List.range 12).flatMap fun c => col ra rb ts p1At c

/-- What runs with product 2's column `c`: product 1's rounds, its high half
added and its result reduced into `[o₁]`. -/
def p1Piece (c : Nat) : List Instr :=
  if c < 6 then roundW c else if c = 6 then addHigh P1H else if c = 7 then csubO .xmm0 else []

/-- Phase 2: product 1's low half into the window, then product 2's columns
(into `P2L`, `P2H`) with product 1's reduction. -/
def phase2 (ra rb : Reg) (ts : Nat → List (Nat × Nat × Bool)) : List Instr :=
  loadLow P1L ++ clearAcc ++ (List.range 12).flatMap fun c => col ra rb ts p2At c ++ p1Piece c

/-- Phase 3: product 2's reduction into `[o₂]`, then `rbx` and `rsi` back. -/
def phase3 : List Instr :=
  loadLow P2L ++ (List.range 6).flatMap roundW ++ addHigh P2H ++ csubO .xmm1 ++ keepOut

/-- `vg_p384_mul2`'s body. -/
def mul2Body : Prog isa :=
  .seq (.block (phase1 .r10 .r11 mulTerms)) <|
  .seq (.block (phase2 .r14 .r15 mulTerms)) <|
  .block phase3

/-- `vg_p384_sqr2`'s body. -/
def sqr2Body : Prog isa :=
  .seq (.block (phase1 .r10 .r10 sqrTerms)) <|
  .seq (.block (phase2 .r14 .r14 sqrTerms)) <|
  .block phase3

end VG.Impl.P384.X86_64.Pairs
