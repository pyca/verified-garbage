module

public import VerifiedGarbage.Impl.Mont.X86_64
public import VerifiedGarbage.Impl.Weierstrass.Layout.Mont

/-!
# Shared Montgomery products on x86-64

`vg_p521_mul_mod_p(ws, o, a, b)` and `vg_p521_mul_mod_p_adx`
(`Proof/Weierstrass/MontContract.lean`; System V: `ws` in `rdi`, the offsets `o`,
`a` and `b` in `esi`, `edx` and `ecx`): the inline products of
`Impl/Mont/X86_64.lean` with their operands read through registers.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86_64.Mont

open VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64

/-- The temporary area of the function's products: the last nine words
below byte 4096. -/
def fnTmp : Nat := 4096 - 72

/-- The callee-saved registers the function writes, which it keeps in
`xmm0`–`xmm4`, in that order. -/
def saved : List Reg := [.rbx, .r12, .r13, .r14, .r15]

/-- P-521's `p` as the function takes it. -/
def fnMod (adx : Bool) : Mod where
  n := 9
  mo := 0
  tmp := fnTmp
  minv := BitVec.ofNat 64 1
  red := .friendly p521Ws
  adx := adx

/-- The offsets zero-extended. -/
def zext : List Instr := [.mov32 .rsi (.reg .rsi), .mov32 .rdx (.reg .rdx), .mov32 .rcx (.reg .rcx)]

/-- The callee-saved registers into `xmm0`–`xmm4`. -/
def saves : List Instr :=
  [.xop (.movq .xmm0 .rbx), .xop (.movq .xmm1 .r12), .xop (.movq .xmm2 .r13),
    .xop (.movq .xmm3 .r14), .xop (.movq .xmm4 .r15)]

/-- The callee-saved registers back from `xmm0`–`xmm4`. -/
def restores : List Instr :=
  [.movqR .rbx .xmm0, .movqR .r12 .xmm1, .movqR .r13 .xmm2, .movqR .r14 .xmm3, .movqR .r15 .xmm4]

/-- The registers saved, `o` kept in `xmm5` too (the products of `p` use
`rsi`), `rbx = ws + a`, `rcx = ws + b`, and ZF set iff `a = b`. -/
def setup : List Instr :=
  saves ++ [.xop (.movq .xmm5 .rsi), .mov .rbx (.reg .rdx), .alu .add .rbx (.reg .rdi), .alu .add .rcx (.reg .rdi),
    .alu .cmp .rbx (.reg .rcx)]

/-- Words `i … i + k - 1` of `[a]` (through `rbx`) into the temporary area,
through `rax`. -/
def copyW : Nat → Nat → List Instr
  | 0, _ => []
  | k + 1, i => [.mov .rax (.mem (rcR .rbx 0 (8 * i))), .store (sc (fnTmp + 8 * i)) .rax] ++ copyW k (i + 1)

/-- The product by rows: `[a]` copied into the temporary area, where row `i`
reads `a_i` before it stores its low word over it, `rbx = ws + b`, the rows
into the temporary area and `xWin 9`, then the reduction. -/
def mulX : List Instr :=
  copyW 9 0 ++ [.mov .rbx (.reg .rcx)] ++ (List.range 9).flatMap (xRowV (fnMod true) .rdi .rbx 0 fnTmp 0) ++
    xRed (fnMod true) 0

/-- The square and its reduction, `[a]` through `rbx`. -/
def sqrCore : List Instr :=
  (List.range 8).flatMap (sRowV (fnMod true) .rbx 0 0) ++ sDiag (fnMod true) .rbx 0 0 ++
    xRed (fnMod true) 0

/-- The square. -/
def sqrX : List Instr := sqrCore

/-- From `o` in `xmm5`, through `rax`: `rdi = ws + o`, the result reduced and
stored there, `rdi = ws`, the registers restored from `xmm0`–`xmm4`. -/
def exit : List Instr :=
  [.movqR .rax .xmm5, .alu .add .rdi (.reg .rax)] ++ xCanon 0 0 ++ [.movqR .rax .xmm5, .alu .sub .rdi (.reg .rax)] ++
    restores

/-- `vg_p521_mul_mod_p_adx`. -/
def mulFnX : Prog isa :=
  .seq (.block zext) (.seq (.block setup) (.seq (.ite .e (.block sqrX) (.block mulX)) (.block exit)))

/-! ## Without BMI2 and ADX: the product by columns

The columns of `mulP` and `sqrP` (`Impl/Mont/X86_64.lean`), their operands
read through `rbx = ws + a` and `r8 = ws + b`; the result plus one then into
`xWin 9`, for `exit`. -/

/-- `[a + 8 i]`, through `rbx`. -/
def opA (i : Nat) : MemOp := rcR .rbx 0 (8 * i)

/-- `[b + 8 j]`, through `r8`. -/
def opB (j : Nat) : MemOp := rcR .r8 0 (8 * j)

/-- `mx · sy` added to the accumulator of column `c`, `sy` into `rcx` and
`[mx]` into `rax` (`pTerm` with its operands given). -/
def termR (c : Nat) (mx : MemOp) (sy : Src) : List Instr :=
  [.mov .rcx sy, .mov .rax (.mem mx), .mul .rcx, .alu .add (pAcc c 0) (.reg .rax),
    .alu .adc (pAcc c 1) (.reg .rdx), .alu .adc (pAcc c 2) (.imm 0)]

/-- `termR`, the product added twice if `two` (`sTerm`). -/
def termR2 (c : Nat) (mx : MemOp) (sy : Src) (two : Bool) : List Instr :=
  termR c mx sy ++ if two then [.alu .add (pAcc c 0) (.reg .rax), .alu .adc (pAcc c 1) (.reg .rdx),
    .alu .adc (pAcc c 2) (.imm 0)] else []

/-- The reduction's term of column `c`: `512 u_{c-8}`, for `8 ≤ c ≤ 16`. -/
def redTerms (c : Nat) : List (MemOp × Src × Bool) :=
  if 8 ≤ c ∧ c ≤ 16 then [(sc (fnTmp + 8 * (c - 8)), .imm 512, false)] else []

/-- The terms of column `c` of the product (`pTerms`). -/
def mulTerms (c : Nat) : List (MemOp × Src × Bool) :=
  ((List.range 9).filter fun i => i ≤ c ∧ c - i < 9).map (fun i => (opA i, .mem (opB (c - i)), false)) ++
    redTerms c

/-- The terms of column `c` of the square (`sTerms`). -/
def sqrTerms (c : Nat) : List (MemOp × Src × Bool) :=
  ((List.range 9).filter fun i => 2 * i < c ∧ c - i < 9).map (fun i => (opA i, .mem (opA (c - i)), true)) ++
    (if c % 2 = 0 ∧ c / 2 < 9 then [(opA (c / 2), .mem (opA (c / 2)), false)] else []) ++ redTerms c

/-- Column `c`: its terms, then its low word stored at `[fnTmp + 8 (c mod 9)]`
and cleared. -/
def colR (ts : Nat → List (MemOp × Src × Bool)) (c : Nat) : List Instr :=
  (ts c).flatMap (fun t => termR2 c t.1 t.2.1 t.2.2) ++
    [.store (sc (fnTmp + 8 * (c % 9))) (pAcc c 0), .alu32 .xor (pAcc c 0) (.reg (pAcc c 0))]

/-- The accumulator cleared, then the eighteen columns. -/
def colsR (ts : Nat → List (MemOp × Src × Bool)) : List Instr :=
  [.alu32 .xor .r9 (.reg .r9), .alu32 .xor .r10 (.reg .r10), .alu32 .xor .r11 (.reg .r11)] ++ (List.range 18).flatMap (colR ts)

/-- The result `S`, in the temporary area, plus one into `xWin 9`: what
`xCanon` takes. -/
def plusOne : List Instr :=
  loads (xWin 9) fnTmp ++ [.alu .add (xAcc 9) (.imm 1)] ++
    (List.range 8).map (fun k => .alu .adc (xAcc (10 + k)) (.imm 0))

/-- The columns, from `rbx = ws + a` and `r8 = ws + b`. -/
def colsO (ts : Nat → List (MemOp × Src × Bool)) : List Instr := [.mov .r8 (.reg .rcx)] ++ colsR ts

/-- `vg_p521_mul_mod_p`. -/
def mulFn : Prog isa :=
  .seq (.block zext) (.seq (.block setup)
    (.seq (.seq (.ite .e (.block (colsO sqrTerms)) (.block (colsO mulTerms))) (.block plusOne)) (.block exit)))

/-- A call of `f`, whose code is `body`: the offsets into `esi`, `edx` and
`ecx`. The call changes `rsi`, as the inline products do. -/
def mulCall (f : String) (body : Prog isa) (o a b : Nat) : Prog isa :=
  .seq (.block [.mov32 .rsi (.imm (BitVec.ofNat 32 o)), .mov32 .rdx (.imm (BitVec.ofNat 32 a)),
      .mov32 .rcx (.imm (BitVec.ofNat 32 b))])
    (.call f body)

/-! ## P-384's `p`: the inline product, relocated

`vg_p384_mul_mod_p(ws, o, a, b)` and `vg_p384_mul_mod_p_adx` run the inline
products of `Impl/Mont/X86_64.lean` for P-384's `p` (`mulRounds`, `sqrSA`),
which use every register but `rbx`, `rbp`, `rdi` and `rsp`, so that one
operand at most is read through a register: the inline code, made at the
offsets `mA` and `mO` (markers, which no operand may be at), with each
operand at a marker moved to `rbx` (`relocTo`). The square copies `[a]` to
`[o]` (through six registers, so that the two may overlap) and squares `[o]`
in place through `rbx = ws + o`; the product copies `[b]` into its temporary
area, which `mulRounds` does not use, reads `[a]` through `rbx = ws + a`,
then stores the result through `rbx = ws + o` (`o` kept in `xmm5` by
`setup`). The temporary area stays at `rdi = ws`. The final reduction is
`csubR`, which builds `p` in registers, as the function has no modulus in
memory. -/

/-- The temporary area of the function's products: the last six words below
byte 4096. -/
def fnTmp6 : Nat := 4096 - 48

/-- P-384's `p` as the function takes it. -/
def fnMod6 (adx : Bool) : Mod where
  n := 6
  mo := 0
  tmp := fnTmp6
  minv := BitVec.ofNat 64 0x100000001
  adx := adx
  sparse := true

/-- The low words and the top word of the product's accumulator. -/
def low6 : List Reg := (List.range 6).map (win 6 6)
def top6 : Reg := win 6 6 6

/-- The square: `rsi = ws + o`, `[a]` (through `rbx`) copied to `[o]`
(through `rsi`) by way of `sqWin6`, `rbx = rsi`, `sqrSA` of `[o]` into `[o]`
through `rbx`, `csubR`, and the result stored through `rbx`. -/
def sqr6 (adx : Bool) : List Instr :=
  [.alu .add .rsi (.reg .rdi)] ++ reloc [(mA, .rbx), (mO, .rsi)] (loads sqWin6 mA ++ stores sqWin6 mO) ++
    [.mov .rbx (.reg .rsi)] ++ reloc [(mO, .rbx)] (sqrSA (fnMod6 adx) mO mO) ++
    csubR sqWin6 .r8 ++ reloc [(mO, .rbx)] (stores sqWin6 mO)

/-- `[b]` (through `rcx`) into the temporary area `fnTmp6`, by way of `low6`. -/
def copyB6 : List Instr := reloc [(mB, .rcx)] (loads low6 mB) ++ stores low6 fnTmp6

/-- `rbx = ws + o`, from `xmm5`. -/
def ptrO : List Instr := [.movqR .rbx .xmm5, .alu .add .rbx (.reg .rdi)]

/-- The product: `[b]` copied into the temporary area, `mulRounds` with `[a]`
through `rbx` and `[b]` there, `csubR`, then `rbx = ws + o` and the result
stored through it. -/
def mul6 (adx : Bool) : List Instr :=
  copyB6 ++ reloc [(mA, .rbx)] (mulRounds (fnMod6 adx) mA fnTmp6) ++
    csubR low6 top6 ++ ptrO ++ reloc [(mO, .rbx)] (stores low6 mO)

/-- `vg_p384_mul_mod_p` (`adx` false) and `vg_p384_mul_mod_p_adx`. -/
def mulFn6 (adx : Bool) : Prog isa :=
  .seq (.block zext) (.seq (.block setup) (.seq (.ite .e (.block (sqr6 adx)) (.block (mul6 adx))) (.block restores)))

/-! ## P-521's `n`: the product by columns, relocated

`vg_p521_mul_mod_n(ws, o, a, b)` runs the inline product by columns of
`Impl/Mont/X86_64.lean` (`mulF`), which reads the modulus from the working
space: the function stores P-521's `n` in its own working space (`fnMoN`,
below the temporary area `fnTmp`), the eighty bytes from `fnMoN - 8` kept in
`xmm6`–`xmm9` and `xmm15` meanwhile and restored after, and reads its operands through
`rbx = ws + a`, `r12 = ws + b` and `rsi = ws + o` (`relocTo`). It changes
`[o]` and its temporary area only, as the inline product does. -/

/-- Where the function of P-521's `n` stores it: the nine words below its
temporary area. -/
def fnMoN : Nat := fnTmp - 72

/-- P-521's `n`. -/
def n521 : Nat :=
  6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449

/-- P-521's `n` as the function takes it. -/
def fnModN : Mod where
  n := 9
  mo := fnMoN
  tmp := fnTmp
  minv := BitVec.ofNat 64 2103001588584519111
  fnN := true

/-- `n`'s words into `[fnMoN]`, through `rax` (`setConst`). -/
def storeN : List Instr :=
  (List.range 9).flatMap fun j =>
    constLoad n521 j ++ ([.store (sc (fnMoN + 8 * j)) .rax] : List Instr)

/-- Where the function keeps word `j` of the bytes it stores `n` over. -/
def keepX (j : Nat) : XReg :=
  [XReg.xmm6, .xmm7, .xmm8, .xmm9, .xmm15, .xmm11, .xmm12, .xmm13, .xmm14].getD j .xmm6

/-- The words at `fnMoN` into `xmm6`–`xmm9` and `xmm11`–`xmm15`, through `rax`: `movq` keeps
what the constant-time analysis knows public there public (the bits of
`p - 2` that the inversions' callers keep there). -/
def saveN : List Instr :=
  (List.range 9).flatMap fun j => [.mov .rax (.mem (sc (fnMoN + 8 * j))), .xop (.movq (keepX j) .rax)]

/-- And back. -/
def restoreN : List Instr :=
  (List.range 9).flatMap fun j => [.movqR .rax (keepX j), .store (sc (fnMoN + 8 * j)) .rax]

/-- `r12 = ws + b`, `rsi = ws + o`, the bytes kept and `n` stored, `mulF`
with its operands through `rbx`, `r12` and `rsi`, which it leaves alone, and
the bytes restored. -/
def mulN : List Instr :=
  [.mov .r12 (.reg .rcx), .alu .add .rsi (.reg .rdi)] ++ saveN ++ storeN ++
    reloc [(mA, .rbx), (mB, .r12), (mO, .rsi)] (mulF fnModN mO mA mB) ++ restoreN

/-- `vg_p521_mul_mod_n`. -/
def mulFnN : Prog isa :=
  .seq (.block zext) (.seq (.block setup) (.seq (.block mulN) (.block restores)))

/-! ## P-384's `n`: the inline product, relocated

`vg_p384_mul_mod_n(ws, o, a, b)` runs the inline product of
`Impl/Mont/X86_64.lean` for a six-word modulus of general form (`mulG`:
`mulRounds`, then `csub`), which reads the modulus from the working space
and uses every register but `rbx`, `rbp`, `rdi` and `rsp`: the function
stores P-384's `n` in its own working space (`fnMoN6`, below the temporary
area `fnTmp6`), the forty-eight bytes there kept in `xmm7`–`xmm9` and `xmm11`–`xmm13`
meanwhile and restored after, copies `[b]` into the temporary area and reads
`[a]` through `rbx = ws + a`, then stores the result through
`rbx = ws + o` (`o` kept in `xmm5` by `setup`), as `mul6` does. It changes
`[o]` and its temporary area only, as the inline product does. -/

/-- Where the function of P-384's `n` stores it: the six words below its
temporary area. -/
def fnMoN6 : Nat := fnTmp6 - 48

/-- P-384's `n`. -/
def n384 : Nat :=
  39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643

/-- P-384's `n` as the function takes it, with or without BMI2 and ADX. -/
def fnModN6 (adx : Bool) : Mod where
  n := 6
  mo := fnMoN6
  tmp := fnTmp6
  minv := BitVec.ofNat 64 7986114184663260229
  adx := adx
  fnN := true

/-- `n`'s words into `[fnMoN6]`, through `rax` (`setConst`). -/
def storeN6 : List Instr :=
  (List.range 6).flatMap fun j =>
    constLoad n384 j ++ ([.store (sc (fnMoN6 + 8 * j)) .rax] : List Instr)

/-- Where the function keeps word `j` of the bytes it stores `n` over. -/
def keepX6 (j : Nat) : XReg :=
  [XReg.xmm7, .xmm8, .xmm9, .xmm13, .xmm11, .xmm12].getD j .xmm7

/-- The words at `fnMoN6` into `xmm7`–`xmm9` and `xmm11`–`xmm13`, through `rax`: `xmm10`
is left to the curve functions that call it. -/
def saveN6 : List Instr :=
  (List.range 6).flatMap fun j => [.mov .rax (.mem (sc (fnMoN6 + 8 * j))), .xop (.movq (keepX6 j) .rax)]

/-- And back. -/
def restoreN6 : List Instr :=
  (List.range 6).flatMap fun j => [.movqR .rax (keepX6 j), .store (sc (fnMoN6 + 8 * j)) .rax]

/-- The bytes kept and `n` stored, `[b]` copied into the temporary area,
`mulRounds` with `[a]` through `rbx` and `[b]` there, `csub`, then
`rbx = ws + o`, the result stored through it, and the bytes restored. -/
def mulN6 (adx : Bool) : List Instr :=
  saveN6 ++ storeN6 ++ copyB6 ++ reloc [(mA, .rbx)] (mulRounds (fnModN6 adx) mA fnTmp6) ++
    csub (fnModN6 adx) low6 top6 ++ ptrO ++ reloc [(mO, .rbx)] (stores low6 mO) ++ restoreN6

/-- `vg_p384_mul_mod_n` (`adx` false) and `vg_p384_mul_mod_n_adx`. -/
def mulFnN6 (adx : Bool) : Prog isa :=
  .seq (.block zext) (.seq (.block setup) (.seq (.block (mulN6 adx)) (.block restores)))

/-! ## P-384's sums and differences modulo `p`, relocated

`vg_p384_add` and `vg_p384_sub` (`addR` and `sub384`, `Impl/Mont/X86_64.lean`) take
the offsets that `mulCall` passes, zero-extended. The masked modulus overwrites `rcx`
and `rdx` only after the last read of `[a]` and `[b]` through them; `[o]` is
written last, so the slots may overlap. They write no memory but `[o]`. -/

/-- P-384's `p` as the sums take it, in the working space at the offset where every P-384
configuration has it. -/
def sumMod6 : Mod where
  n := 6
  mo := 64
  tmp := fnTmp6
  minv := BitVec.ofNat 64 0x100000001
  sparse := true

/-- `rdx = ws + a`, `rcx = ws + b`. -/
def sumPtrs : List Instr := [.alu .add .rdx (.reg .rdi), .alu .add .rcx (.reg .rdi)]

/-- `[a] + [b]` in registers, `[a]` through `rdx` and `[b]` through `rcx`. -/
def addIn6 : List Instr := reloc [(mA, .rdx), (mB, .rcx)]
  (loads (low 6) mA ++ ([.alu32 .xor (top 6) (.reg (top 6))] : List Instr) ++ chain .add .adc (low 6) mB)

/-- `[a] - [b]` in registers, likewise. -/
def subIn6 : List Instr := reloc [(mA, .rdx), (mB, .rcx)] (loads (low 6) mA ++ chain .sub .sbb (low 6) mB)

/-- The reduction of the sum. -/
def addRed6 : List Instr := ([.alu .adc (top 6) (.imm 0)] : List Instr) ++ csub sumMod6 (low 6) (top 6)

/-- The reduction of the difference. -/
def subRed6 : List Instr := ([.alu .sbb .rax (.reg .rax)] : List Instr) ++ p384MaskR .r14 ++ p384AddR .r14 (low 6)

/-- The result stored at `ws + rsi`: indexed, as the residue analysis bounds where a store
by an index reaches. -/
def sumOut6 : List Instr := relocIdx [(mO, .rsi)] (stores (low 6) mO)

/-- `vg_p384_add`. -/
def addFn6 : Prog isa := .block (sumPtrs ++ (addIn6 ++ (addRed6 ++ sumOut6)))

/-- `vg_p384_sub`. -/
def subFn6 : Prog isa := .block (sumPtrs ++ (subIn6 ++ (subRed6 ++ sumOut6)))

/-- The function the products modulo `M` call, and its code: P-521's `p`, with
the temporary area the functions' (`fnTmp`), or P-384's (`fnTmp6`) unless its
products are written out (`Mod.inl`), with or without BMI2 and ADX; P-521's
`n` (`Mod.fnN`), with the temporary area `fnTmp`; P-384's `n` (`Mod.fnN`),
with the temporary area `fnTmp6`, with or without BMI2 and ADX; none
otherwise. -/
def callOf (M : Mod) : Option (String × Prog isa) :=
  if M.n = 9 ∧ M.red = .friendly p521Ws ∧ M.tmp = fnTmp then
    some (if M.adx then ("vg_p521_mul_mod_p" ++ "_adx", mulFnX)
      else ("vg_p521_mul_mod_p", mulFn))
  else if M.n = 6 ∧ M.sparse ∧ M.tmp = fnTmp6 ∧ M.inl = false then
    some (if M.adx then ("vg_p384_mul_mod_p" ++ "_adx", mulFn6 true)
      else ("vg_p384_mul_mod_p", mulFn6 false))
  else if M.n = 9 ∧ M.fnN ∧ M.tmp = fnTmp then
    some ("vg_p521_mul_mod_n", mulFnN)
  else if M.n = 6 ∧ M.fnN ∧ M.tmp = fnTmp6 then
    some (if M.adx then ("vg_p384_mul_mod_n" ++ "_adx", mulFnN6 true)
      else ("vg_p384_mul_mod_n", mulFnN6 false))
  else none

/-- The function that the sums modulo `M` (the differences, if `sub`) call, and its
code: P-384's `p` where its products are calls (`callOf`); none otherwise. -/
def sumOf (M : Mod) (sub : Bool) : Option (String × Prog isa) :=
  if M.n = 6 ∧ M.sparse ∧ M.tmp = fnTmp6 ∧ M.inl = false ∧ M.mo = sumMod6.mo then
    some (if sub then ("vg_p384_sub", subFn6) else ("vg_p384_add", addFn6))
  else none

/-- Whether a product's offsets suit the functions of `n` words: for
nine, apart from their own working space (which ends at byte 4096),
and within an immediate's reach; for six, apart from their temporary area
and the modulus `n` that `vg_p384_mul_mod_n` stores below it (`fnMoN6`), and
within an immediate's reach. -/
def lowArgs (n o a b : Nat) : Bool :=
  if n = 9 then (o + 72 ≤ 3520 || 4096 ≤ o && o < 2 ^ 31) && (a + 72 ≤ 3520 || 4096 ≤ a && a < 2 ^ 31) &&
    (b + 72 ≤ 3520 || 4096 ≤ b && b < 2 ^ 31)
  else (o + 96 ≤ fnTmp6 || 4096 ≤ o && o < 2 ^ 31) && (a + 96 ≤ fnTmp6 || 4096 ≤ a && a < 2 ^ 31) &&
    (b + 96 ≤ fnTmp6 || 4096 ≤ b && b < 2 ^ 31)

end VG.Impl.Weierstrass.X86_64.Mont
