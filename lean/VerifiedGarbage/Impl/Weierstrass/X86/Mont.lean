module

public import VerifiedGarbage.Impl.Mont.X86
public import VerifiedGarbage.Impl.X25519.X86
public import VerifiedGarbage.Impl.Weierstrass.Layout.Mont

/-!
# Montgomery arithmetic modulo a curve's `p` or `n`, as functions, on x86 (32-bit)

`vg_<curve>_{mul,add,sub}_mod_<p|n>(ws, o, a, b)` (`Proof/Weierstrass/MontContract.lean`;
cdecl: the arguments at `[esp + 4]` to `[esp + 16]`) for a modulus `m` of `k`
64-bit words (`N = 2k` 32-bit words), on the working space `ws`. The
functions use the `64 k` bytes below byte 4096 of `ws` for themselves
(`own k`): the accumulator (`2N + 1` words), the temporary area (`N` words,
`tmpAt`) and the saved registers (`saveAt`). The
modulus is in the code (immediates), so it is not stored.

* `mulFn`: Montgomery's product: `ebx`, `esi`,
  `edi` and `ebp` are saved in the own working space and `esi` points to
  `[b]`. In the product by rows `edi` holds `ws`, and each row reads the
  pointer to `[a]` from the temporary area's first word (`aStore`); in the
  product by columns `ebx` holds `ws` and `edi` points to `[a]`. `ebp` holds
  no value of the product. Modulo P-521's `p`, it is coarsely integrated
  operand scanning, as
  `Impl/Mont/X86.lean`'s `mul`, but with its rows unrolled: row `i` adds
  `a_i [b]` (`rowG`) and `q m` (`redRowI`: for P-521's `p = 2⁵²¹ - 1`, whose
  `q` is the low word, that word cleared and `2⁹ q` added at word 16,
  `p521Red`; else a row of the modulus's words as immediates) to the
  accumulator's words from `i`, whose low word becomes zero. Modulo any
  other, it is by columns (`colsMul`), and a square, at equal public operand
  pointers, has its own (`colsSquare`); modulo P-256's `p`, the columns of the
  reduction are of `p + 1`'s three words that are not zero (`pRed`). The
  accumulator's words from `N` are then below `2m`, reduced by a conditional
  subtraction (`csubOut`) into `[o]`, through `ecx`. The product by rows copies
  `ws` to `ebx` first. `esi` and `edi` are restored before the result is
  stored, `ebx` after. For P-521's
  `p`, equal public operand pointers select `p521Square` (153 word products,
  then the reduction as two rows by `2⁹`).
* `addFn`, `subFn`: `[a] ± [b]` into the accumulator through pointers in
  `ecx` and `edx` (`chainP`), then a conditional subtraction (the sum) or
  addition of `m` under the mask of the borrow (the difference) into
  `[o]`. Only `eax`, `ecx`, `edx` and `ebx`, which holds `ws`, are
  written, and `ebx` is saved in the own working space.

The conditional subtraction selects the number or its difference with `m`
(`diffsI`, `maskTop`, `selectsP`), but modulo P-256's `p`, whose words are 0, 1
and -1, subtracts `m` under the mask (`maskedOut`), its word 1 as the mask's
low bit, which `maskBit` keeps in the temporary area.

The functions restore `esi` and `edi` from where they saved them before any
store at an address that depends on an offset (`o`): every other store is at
`ws` plus a constant, which leaves the saved words as they were. So a constant-time analysis of a caller, which analyses
the callee's code at each call, still knows the caller's `esi` and `edi`
(its loop counter and its working space) to be public after a call (the
callee's stores at computed addresses make it forget what it knew of memory).

Every address is `ws`, `ws` plus an offset or `esp`, plus a constant: only the
pointer and the offsets may affect timing.

`callOp` is a call of such a function from code whose working space is at
`edi`, with constant offsets: the arguments pushed (in a frame that `pop eax`
releases), last to first.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86.Mont

open VG.X86 VG.Impl.Mont VG.Impl.Mont.X86

/-- `-m⁻¹ mod 2⁶⁴`, for odd `m`, by Newton's iteration. -/
def minv (m : Nat) : Nat :=
  let inv := (List.range 6).foldl (fun x _ => x * ((2 + 2 ^ 64 - m * x % 2 ^ 64) % 2 ^ 64) % 2 ^ 64) 1
  (2 ^ 64 - inv) % 2 ^ 64

/-- The start of the own working space: the accumulator, `2N + 1` words. -/
def own (k : Nat) : Nat := Impl.Weierstrass.Mont.ownAt k

/-- The temporary area, `N` words. -/
def tmpAt (k : Nat) : Nat := own k + (16 * k + 4)

/-- The saved `ebx`, `esi`, `edi` and `ebp`. -/
def saveAt (k : Nat) : Nat := tmpAt k + 8 * k

/-- The modulus `m` of `k` words, as `Impl/Mont/X86.lean`'s operations have
it (its words are not in memory: `mo` is unused). -/
def mod (k m : Nat) : Mod :=
  { n := k, mo := 0, tmp := tmpAt k, minv := BitVec.ofNat 64 (minv m) }

/-- 32-bit word `j` of `m`. -/
def mw (m j : Nat) : BitVec 32 := BitVec.ofNat 32 (m >>> (32 * j))

/-- `[b + d]`, the working space at `b` (`ebp` but in `add` and `sub`). -/
def bp (d : Nat) (b : Reg := .ebp) : MemOp := at_ b d

/-! ## The product -/

/-- A step of a row: `[b + acc + 4j] += ecx · y + ebx` for the word `y` at
`ys`, its carry word to `ebx` (it never overflows). -/
def stepG (ys : Src) (acc j : Nat) (b : Reg := .ebp) : List Instr :=
  [.mov .eax ys, .mul .ecx, .alu .add .eax (.reg .ebx), .alu .adc .edx (.imm 0),
    .alu .add .eax (.mem (bp (acc + 4 * j) b)), .alu .adc .edx (.imm 0),
    .store (bp (acc + 4 * j) b) .eax, .mov .ebx (.reg .edx)]

/-- The first step of a row, with no carry in. -/
def step0G (ys : Src) (acc : Nat) (b : Reg := .ebp) : List Instr :=
  [.mov .eax ys, .mul .ecx, .alu .add .eax (.mem (bp acc b)), .alu .adc .edx (.imm 0),
    .store (bp acc b) .eax, .mov .ebx (.reg .edx)]

/-- Steps `1 … r` of a row whose words `y_j` are at `ys j`. -/
def stepsG (ys : Nat → Src) (acc : Nat) (b : Reg := .ebp) : Nat → List Instr
  | 0 => []
  | r + 1 => stepsG ys acc b r ++ stepG (ys (r + 1)) acc (r + 1) b

/-- The carry word `ebx` added to word `N` of the window, whose word `N + 1`
becomes the carry out (its old value unread). -/
def carryUp1 (acc N : Nat) (b : Reg := .ebp) : List Instr :=
  [.mov .eax (.mem (bp (acc + 4 * N) b)), .alu .add .eax (.reg .ebx), .store (bp (acc + 4 * N) b) .eax,
    .mov .eax (.imm 0), .alu .adc .eax (.imm 0), .store (bp (acc + 4 * N + 4) b) .eax]

/-- The window at `[b + acc]` `+= ecx · Y`, `N` words of `Y` at `ys`, with
its carry into words `N` and `N + 1` (`carry`: `carryUp`, or `carryUp1` if
word `N + 1` is not yet written). -/
def rowG (ys : Nat → Src) (acc N : Nat) (carry : List Instr) (b : Reg := .ebp) : List Instr :=
  step0G (ys 0) acc b ++ stepsG ys acc b (N - 1) ++ carry

/-- Row 0's steps: `[b + acc + 4j] = ecx · [esi + 4j] + ebx` (the window
not yet written), its carry word to `ebx`. -/
def stepZ (acc j : Nat) (b : Reg := .ebp) : List Instr :=
  [.mov .eax (.mem (at_ .esi (4 * j))), .mul .ecx, .alu .add .eax (.reg .ebx), .alu .adc .edx (.imm 0),
    .store (bp (acc + 4 * j) b) .eax, .mov .ebx (.reg .edx)]

/-- Steps `1 … r` of row 0. -/
def stepsZ (acc : Nat) (b : Reg := .ebp) : Nat → List Instr
  | 0 => []
  | r + 1 => stepsZ acc b r ++ stepZ acc (r + 1) b

/-- Row 0's product: the window at `[b + acc]` `= ecx · [esi]`, `N + 2`
words (the top one zero). -/
def rowZ (acc N : Nat) (b : Reg := .ebp) : List Instr :=
  ([.mov .eax (.mem (at_ .esi 0)), .mul .ecx, .store (bp acc b) .eax, .mov .ebx (.reg .edx)] : List Instr) ++
    stepsZ acc b (N - 1) ++
    ([.store (bp (acc + 4 * N) b) .ebx, .mov .eax (.imm 0), .store (bp (acc + 4 * N + 4) b) .eax] : List Instr)

/-- `[esi + 4j]`. -/
def bWord (j : Nat) : Src := .mem (at_ .esi (4 * j))

/-- `m_j`. -/
def mWord (m j : Nat) : Src := .imm (mw m j)

/-- Add or subtract `ecx` (`first`) or zero, with the carry or borrow, at word
`j` of the window at `[b + acc]`. -/
def sparseStep (acc j : Nat) (op : AluOp) (first : Bool) (b : Reg := .ebp) : List Instr :=
  [.mov .eax (.mem (bp (acc + 4 * j) b)),
   .alu op .eax (if first then .reg .ecx else .imm 0),
   .store (bp (acc + 4 * j) b) .eax]

/-- P-521's field modulus. -/
def p521Prime : Nat := 2 ^ 521 - 1

/-- P-521's field, on its eighteen 32-bit words. -/
def p521RedEnabled (M : Mod) (m : Nat) : Bool := M.n == 9 && m == p521Prime

/-- `edx:ecx = 2^9 ecx`, through `eax`. -/
def shift9 : List Instr := [.mov .eax (.reg .ecx), .mov .edx (.imm 512), .mul .edx, .mov .ecx (.reg .eax)]

/-- `T + q p` for `p = 2^521 - 1` and `q` (in `ecx`) the low word of the
window `T` at `[b + acc]`, of twenty words: the low word cleared (minus
`q`), and `q 2^9` added at word 16 (`2^521 = 2^9 2^512`), its low word and
then its high word (`shift9`), the carry through words 18 and 19. -/
def p521Red (acc : Nat) (b : Reg := .ebp) : List Instr :=
  ([.mov .eax (.imm 0), .store (bp acc b) .eax] : List Instr) ++ shift9 ++
    sparseStep acc 16 .add true b ++ ([.mov .ecx (.reg .edx)] : List Instr) ++
    sparseStep acc 17 .adc true b ++ sparseStep acc 18 .adc false b ++ sparseStep acc 19 .adc false b

/-- The window `+= q m`, `q` in `ecx`: P-521's shift, else a row of the
modulus's words. -/
def redRowI (M : Mod) (m acc : Nat) (b : Reg := .ebp) : List Instr :=
  if p521RedEnabled M m then p521Red acc b
  else rowG (mWord m) acc (words M) (carryUp acc (words M) b) b

/-- The pointer to `[a]`, `ws + a` from the argument `a` (`[esp + 12]`), in
`eax` and in the first word of the temporary area, which the rows leave
alone. -/
def aStore (k : Nat) : List Instr :=
  [.mov .eax (.mem (at_ .esp 12)), .alu .add .eax (.reg .edi), .store (at_ .edi (tmpAt k)) .eax]

/-- `ecx = a_i`, through the pointer `aStore` keeps (`ws` in `edi`). -/
def loadA (k i : Nat) : List Instr :=
  [.mov .ecx (.mem (at_ .edi (tmpAt k))), .mov .ecx (.mem (at_ .ecx (4 * i)))]

/-- Row `i`: `ecx = a_i` (`loadA`), the window at `own + 4i` `+= a_i [b]`
(row 0 writes it), then `+= q m` for `q = t₀ m' mod 2³²`; `ws` in `edi`. -/
def rowF (k m i : Nat) : List Instr :=
  loadA k i ++
    (if i = 0 then rowZ (own k) (2 * k) .edi
      else rowG bWord (own k + 4 * i) (2 * k) (carryUp1 (own k + 4 * i) (2 * k) .edi) .edi) ++
    redDigit (mod k m) (own k + 4 * i) .edi ++ redRowI (mod k m) m (own k + 4 * i) .edi

/-- The rows `0 … r - 1`. -/
def rowsF (k m : Nat) : Nat → List Instr
  | 0 => []
  | r + 1 => rowsF k m r ++ rowF k m r

/-! ## The conditional subtraction, and the result -/

/-- `[ebp + tmp] = [ebp + src] - m`, `N` words, with its borrow, through `eax`. -/
def diffsI (m src tmp N : Nat) (b : Reg := .ebp) : List Instr :=
  (List.range N).flatMap fun j =>
    [.mov .eax (.mem (bp (src + 4 * j) b)), .alu (if j = 0 then .sub else .sbb) .eax (.imm (mw m j)),
      .store (bp (tmp + 4 * j) b) .eax]

/-- The mask `eax`: all ones if the number at `[ebp + src]` (`N` words and the
top word) is at least `m` (the top word does not borrow). -/
def maskTop (src N : Nat) (b : Reg := .ebp) : List Instr :=
  [.mov .eax (.mem (bp (src + 4 * N) b)), .alu .sbb .eax (.imm 0), .alu .sbb .eax (.reg .eax),
    .alu .xor .eax (.imm (-1))]

/-- `ecx = ws + o`. -/
def outPtr (b : Reg := .ebp) : List Instr := [.mov .ecx (.mem (at_ .esp 8)), .alu .add .ecx (.reg b)]

/-- `[ecx] = [ebp + tmp]` where the mask `eax` is all ones, else `[ebp + src]`,
`N` words, through `edx`. -/
def selectsP (src tmp N : Nat) (b : Reg := .ebp) : List Instr :=
  (List.range N).flatMap fun j =>
    [.mov .edx (.mem (bp (src + 4 * j) b)), .alu .xor .edx (.mem (bp (tmp + 4 * j) b)), .alu .and .edx (.reg .eax),
      .alu .xor .edx (.mem (bp (src + 4 * j) b)), .store (at_ .ecx (4 * j)) .edx]

/-- The comparison of `[ebp + src]` with `m`, `N` words: `diffsI` without its
stores. -/
def cmpI (m src N : Nat) (b : Reg := .ebp) : List Instr :=
  (List.range N).flatMap fun j =>
    [.mov .eax (.mem (bp (src + 4 * j) b)), .alu (if j = 0 then .sub else .sbb) .eax (.imm (mw m j))]

/-- Where `maskBit` keeps the low bit of the mask: the first word of the
temporary area, which the conditional subtraction modulo P-256's `p` does not
use otherwise. -/
def bitAt (k : Nat) : Nat := tmpAt k

/-- Word `j` of `m` (0, -1 or 1) under the mask `eax`, where `[ebp + bitAt k]`
is its low bit. -/
def maskSrc (k m j : Nat) (b : Reg := .ebp) : Src :=
  if mw m j = 0 then .imm 0 else if mw m j = -1 then .reg .eax else .mem (bp (bitAt k) b)

/-- `[ebp + bitAt k]`, the low bit of the mask `eax`, through `edx`. -/
def maskBit (k : Nat) (b : Reg := .ebp) : List Instr :=
  [.mov .edx (.reg .eax), .alu .and .edx (.imm 1), .store (bp (bitAt k) b) .edx]

/-- `[ecx] = [ebp + src]` plus or minus `m` under the mask `eax` (`maskBit`
before), `N` words, through `edx`. -/
def maskedOut (op op' : AluOp) (k m src N : Nat) (b : Reg := .ebp) : List Instr :=
  (List.range N).flatMap fun j =>
    [.mov .edx (.mem (bp (src + 4 * j) b)), .alu (if j = 0 then op else op') .edx (maskSrc k m j b),
      .store (at_ .ecx (4 * j)) .edx]

/-- P-256's field, whose modulus has words 0, 1 and -1 only. -/
def p256Field (k m : Nat) : Bool := k == 4 && m == p256Prime

/-- The mask of the conditional subtraction of `m`, in `eax`, and
`ecx = ws + o`. -/
def csubHead (k m src : Nat) (b : Reg := .ebp) : List Instr :=
  (if p256Field k m then cmpI m src (2 * k) b else diffsI m src (tmpAt k) (2 * k) b) ++ maskTop src (2 * k) b ++
    outPtr b

/-- `[ecx]`, the number at `[ebp + src]` without `m` if the mask is all ones:
the difference `diffsI` left, selected, or, modulo P-256's `p`, its
subtraction under the mask. -/
def csubSel (k m src : Nat) (b : Reg := .ebp) : List Instr :=
  if p256Field k m then maskBit k b ++ maskedOut .sub .sbb k m src (2 * k) b else selectsP src (tmpAt k) (2 * k) b

/-- The number below `2m` at `[ebp + src]` reduced modulo `m` into `[ecx]`
(`ecx = ws + o`, formed after the mask), with `rest` (restoring registers
that the stores through `ecx` must not lose) before the stores. -/
def csubOut (k m src : Nat) (rest : List Instr) (b : Reg := .ebp) : List Instr :=
  csubHead k m src b ++ rest ++ csubSel k m src b

/-! ## The functions -/

/-- `vg_<curve>_mul_mod_<p|n>`'s entry: `ebx`, `esi`, `edi` and `ebp` saved,
`b = ws` (`ebp`, or `ebx` for the product by columns), `esi = ws + b`,
`edi = ws + a`. -/
def mulEntry (k : Nat) (b : Reg := .ebp) : List Instr :=
  [.mov .eax (.mem (at_ .esp 4)), .store (at_ .eax (saveAt k)) .ebx, .store (at_ .eax (saveAt k + 4)) .esi,
    .store (at_ .eax (saveAt k + 8)) .edi, .store (at_ .eax (saveAt k + 12)) .ebp,
    .mov b (.reg .eax),
    .mov .esi (.mem (at_ .esp 16)), .alu .add .esi (.reg b),
    .mov .edi (.mem (at_ .esp 12)), .alu .add .edi (.reg b)]

/-- The product by rows's entry: `ebx`, `esi`, `edi` and `ebp` saved,
`edi = ws`, `esi = ws + b`. -/
def mulEntryR (k : Nat) : List Instr :=
  [.mov .eax (.mem (at_ .esp 4)), .store (at_ .eax (saveAt k)) .ebx, .store (at_ .eax (saveAt k + 4)) .esi,
    .store (at_ .eax (saveAt k + 8)) .edi, .store (at_ .eax (saveAt k + 12)) .ebp,
    .mov .edi (.reg .eax),
    .mov .esi (.mem (at_ .esp 16)), .alu .add .esi (.reg .edi)]

/-- `esi` and `edi` restored. -/
def mulRestoreSI (k : Nat) (b : Reg := .ebp) : List Instr :=
  [.mov .esi (.mem (bp (saveAt k + 4) b)), .mov .edi (.mem (bp (saveAt k + 8) b))]

/-- `ebp` and `ebx` restored, with `ws` in `ebx` (`ebx` last). -/
def restoreBX (k : Nat) : List Instr :=
  [.mov .ebp (.mem (bp (saveAt k + 12) .ebx)), .mov .ebx (.mem (bp (saveAt k) .ebx))]

/-- Words `0 … j - 1` of the operand at `[r]` copied to `[b + d]`, before
Comba uses the general-purpose registers for its accumulator. -/
def copyWords (r : Reg) (d : Nat) (b : Reg := .ebp) : Nat → List Instr
  | 0 => []
  | j + 1 => copyWords r d b j ++ [.mov .eax (.mem (at_ r (4 * j))), .store (bp (d + 4 * j) b) .eax]

/-! ## P-521's square

`[a]²` for `[a]` below `p = 2⁵²¹ - 1`, whose top word is zero, in the
accumulator's 37 words, by the rows' own steps: the products of different
words (`sqRows`: row `i` adds `a_i (a_0 … a_{i-1})` at word `i`), doubled
(`dblWords`), and the squares `a_i²` at words `2i` and `2i + 1`
(`diagSteps`), 153 products; then `(P + L p) / 2⁵⁷⁶` as two rows by `2⁹`
(`p521Fold`, as `2⁵²¹ = 2⁹ 2⁵¹²`): the low sixteen words `L₀` added at word
16, which clears them, then the next two at word 32. -/

/-- Words `0 … n - 1` of the number at `[edi + acc]` cleared. -/
def zeroWords (acc n : Nat) : List Instr :=
  .mov .eax (.imm 0) :: (List.range n).map fun j => .store (bp (acc + 4 * j) .edi) .eax

/-- `[edi + d + 4j]`. -/
def accWord (d j : Nat) : Src := .mem (bp (d + 4 * j) .edi)

/-- Row `i` of the products of different words: `ecx = a_i` (through
`esi`), and the window at word `i` `+= a_i (a_0 … a_{i-1})`. -/
def sqRow (acc i : Nat) : List Instr :=
  ([.mov .ecx (.mem (at_ .esi (4 * i)))] : List Instr) ++
    rowG bWord (acc + 4 * i) i (carryUp (acc + 4 * i) i .edi) .edi

/-- The rows `1 … r`. -/
def sqRows (acc : Nat) : Nat → List Instr
  | 0 => []
  | r + 1 => sqRows acc r ++ sqRow acc (r + 1)

/-- Words `0 … n - 1` doubled in place: a row's steps by `ecx = 1` of the
words themselves, the carry word in `ebx`. -/
def dblSteps (acc : Nat) : Nat → List Instr
  | 0 => []
  | n + 1 => dblSteps acc n ++ stepG (accWord acc n) acc n .edi

/-- The `n` words at `[edi + acc]` doubled. -/
def dblWords (acc n : Nat) : List Instr :=
  ([.mov .ecx (.imm 1), .mov .ebx (.imm 0)] : List Instr) ++ dblSteps acc n

/-- `a_i²` added at words `2i` and `2i + 1`, with the carry word `ebx`. -/
def diagStep (acc i : Nat) : List Instr :=
  ([.mov .ecx (.mem (at_ .esi (4 * i)))] : List Instr) ++ stepG (bWord i) acc (2 * i) .edi ++
    stepG (.imm 0) acc (2 * i + 1) .edi

/-- The squares of words `0 … n - 1`. -/
def diagSteps (acc : Nat) : Nat → List Instr
  | 0 => []
  | n + 1 => diagSteps acc n ++ diagStep acc n

/-- `(P + L p) / 2⁵⁷⁶` for the product `P` at `[edi + acc]`, in words `18 … 35`:
words `16 … 33` `+= 2⁹` (words `0 … 15`), then words `32 … 35` `+= 2⁹`
(words `16`, `17`). -/
def p521Fold (acc : Nat) : List Instr :=
  ([.mov .ecx (.imm 512)] : List Instr) ++
    rowG (accWord acc) (acc + 64) 16 (carryUp (acc + 64) 16 .edi) .edi ++
    rowG (accWord (acc + 64)) (acc + 128) 2 (carryUp (acc + 128) 2 .edi) .edi

/-- P-521's square before the common final conditional subtraction. -/
def p521Square : List Instr :=
  zeroWords (own 9) 37 ++ sqRows (own 9) 16 ++ dblWords (own 9) 34 ++
    ([.mov .ebx (.imm 0)] : List Instr) ++ diagSteps (own 9) 17 ++ p521Fold (own 9)

/-! ## Any other modulus's product, by columns

The product of `N` words `[a] [b]` and its Montgomery reduction together, a
column at a time, in the accumulator `ebx:ecx:esi` (Comba's method): `edi`
holds `ws`, and the operands are copied below it first (a square, at equal
pointers, copies one, and adds the products of different words once,
doubled). Column `c < N` adds the products `a_i b_{c-i}` and
`q_i m_{c-i}`, and then `q_c m_0` for its digit `q_c`, which clears the
column's low word. The columns from `N` are the result's words, which
overwrite the digits as they are no longer needed. Products by a zero word
of `m` are left out. Modulo P-256's `p = -1` modulo `2⁹⁶`, a column's low word
is its digit (`pCol`). -/

/-- Column `c` of `[A] [B]`, `N` words each. -/
def mulTerms (A B N c : Nat) : List Impl.X25519.X86.Term :=
  (List.range (c + 1)).filterMap fun i =>
    if i < N ∧ c - i < N then some (.mulM (A + 4 * i) (B + 4 * (c - i))) else none

/-- Column `c` of `[A]²`, `N` words. -/
def sqTerms (A N c : Nat) : List Impl.X25519.X86.Term :=
  (List.range (c + 1)).filterMap fun i =>
    if c - i < N ∧ 2 * i ≤ c then
      some (if 2 * i = c then .mulM (A + 4 * i) (A + 4 * i) else .mulM2 (A + 4 * i) (A + 4 * (c - i)))
    else none

/-- Column `c` of `[Q] m`, `N` words each, without `q_c m_0`. -/
def redTerms (Q m N c : Nat) : List Impl.X25519.X86.Term :=
  (List.range c).filterMap fun i =>
    if i < N ∧ c - i < N ∧ mw m (c - i) ≠ 0 then some (.mulI (Q + 4 * i) (mw m (c - i))) else none

/-- The digit `q = ebx m' mod 2³²`, stored at `[edi + o]`, and the
accumulator `+= q m_0`, whose low word becomes zero, shifted down a word. -/
def colDigit (k m o : Nat) : List Instr :=
  .mov .eax (.reg .ebx) ::
    ((if minv32 (mod k m) = 1 then [] else [.mov .edx (.imm (minv32 (mod k m))), .mul .edx]) ++
      .store (Impl.X25519.X86.sc o) .eax :: (Impl.X25519.X86.accMul (.imm (mw m 0)) .esi ++
        [.mov .ebx (.reg .ecx), .mov .ecx (.reg .esi), .mov .esi (.imm 0)]))

/-- Columns `0 … n - 1` (below `N`), for the product's terms `ts`. -/
def lowCols (k m Q : Nat) (ts : Nat → List Impl.X25519.X86.Term) : Nat → List Instr
  | 0 => []
  | n + 1 => lowCols k m Q ts n ++ ((ts n ++ redTerms Q m (2 * k) n).flatMap (Impl.X25519.X86.Term.code · .esi) ++
      colDigit k m (Q + 4 * n))

/-- The columns from `N`: the result's `N` words at `[edi + Q]`, and the
carry in the accumulator. -/
def highCols (k m Q : Nat) (ts : Nat → List Impl.X25519.X86.Term) : List Instr :=
  Impl.X25519.X86.cols Q (2 * k) (fun j => ts (2 * k + j) ++ redTerms Q m (2 * k) (2 * k + j)) .esi

/-- The offsets of the digits whose words column `c` adds. -/
def pAdds (Q c : Nat) : List Nat :=
  (if 3 ≤ c ∧ c < 11 then [Q + 4 * (c - 3)] else []) ++ (if 6 ≤ c ∧ c < 14 then [Q + 4 * (c - 6)] else [])

/-- Column `c` of `[Q] (p + 1)`, `p + 1 = 2²²⁴ (2³² - 1) + 2¹⁹² + 2⁹⁶`, added to
the accumulator: `(2³² - 1) q` for a digit `q`, to which up to two digits are
added before it is accumulated (`(2³² - 1)² + 2 (2³² - 1) < 2⁶⁴`), or the
digits alone. -/
def pRed (Q c : Nat) : List Instr :=
  if 7 ≤ c ∧ c < 15 then
    ([.mov .eax (.imm 0), .mov .edx (.mem (Impl.X25519.X86.sc (Q + 4 * (c - 7)))), .alu .sub .eax (.reg .edx),
      .alu .sbb .edx (.imm 0)] : List Instr) ++
      (((pAdds Q c).flatMap fun d =>
        ([.alu .add .eax (.mem (Impl.X25519.X86.sc d)), .alu .adc .edx (.imm 0)] : List Instr)) ++
      ([.alu .add .ebx (.reg .eax), .alu .adc .ecx (.reg .edx), .alu .adc .esi (.imm 0)] : List Instr))
  else (pAdds Q c).flatMap fun d => Impl.X25519.X86.accAdd (.mem (Impl.X25519.X86.sc d)) .esi

/-- Column `c` of the product by columns modulo P-256's `p`, its low word
stored at `[edi + o]`: below 8, that is the digit, which clears the column's
low word as `p = -1` modulo `2³²`. -/
def pCol (Q : Nat) (ts : Nat → List Impl.X25519.X86.Term) (o c : Nat) : List Instr :=
  (ts c).flatMap (Impl.X25519.X86.Term.code · .esi) ++ (pRed Q c ++ Impl.X25519.X86.colEnd o .esi)

/-- Columns `0 … n - 1` (below 8). -/
def pLow (Q : Nat) (ts : Nat → List Impl.X25519.X86.Term) : Nat → List Instr
  | 0 => []
  | n + 1 => pLow Q ts n ++ pCol Q ts (Q + 4 * n) n

/-- Columns `8 … 8 + n - 1`. -/
def pHigh (Q : Nat) (ts : Nat → List Impl.X25519.X86.Term) : Nat → List Instr
  | 0 => []
  | n + 1 => pHigh Q ts n ++ pCol Q ts (Q + 4 * n) (8 + n)

/-- The columns, the result's `2k` words at `[edi + Q]` and the carry in the
accumulator. -/
def allCols (k m Q : Nat) (ts : Nat → List Impl.X25519.X86.Term) : List Instr :=
  if p256Field k m then pLow Q ts 8 ++ pHigh Q ts 8 else lowCols k m Q ts (2 * k) ++ highCols k m Q ts

/-- The columns of the copied operands, and the result's top word. `ebx` is
`ws` before and after. -/
def montCols (k m : Nat) (ts : Nat → List Impl.X25519.X86.Term) : List Instr :=
  .mov .edi (.reg .ebx) :: (Impl.X25519.X86.zeroAcc .esi ++
    (allCols k m (own k + 4 * (2 * k)) ts ++
      [.store (Impl.X25519.X86.sc (own k + 16 * k)) .ebx, .mov .ebx (.reg .edi)]))

/-- The product by columns. -/
def colsMul (k m : Nat) : List Instr :=
  copyWords .edi (own k) .ebx (2 * k) ++ (copyWords .esi (tmpAt k) .ebx (2 * k) ++
    montCols k m (mulTerms (own k) (tmpAt k) (2 * k)))

/-- The square by columns. -/
def colsSquare (k m : Nat) : List Instr :=
  copyWords .edi (own k) .ebx (2 * k) ++ montCols k m (sqTerms (own k) (2 * k))

/-- The product by rows, after `mulEntry`: public operand-pointer equality
selects P-521's square. -/
def mulBody (k m : Nat) : Prog isa :=
  if k = 9 ∧ m = p521Prime then
    .seq (.block (aStore k ++ [.alu .cmp .eax (.reg .esi)]))
      (.ite .e (.block p521Square) (.block (rowsF k m (2 * k))))
  else .block (aStore k ++ rowsF k m (2 * k))

/-- The product by columns, after `mulEntry k .ebx`: public operand-pointer
equality selects the square. -/
def mulColsBody (k m : Nat) : Prog isa :=
  .seq (.block [.alu .cmp .edi (.reg .esi)])
    (.ite .e (.block (colsSquare k m)) (.block (colsMul k m)))

/-- Whether the product is by columns: modulo any modulus but P-521's `p`,
whose rows reduce by its special form. The columns leave `ebp` alone. -/
def byCols (k m : Nat) : Bool := k ≤ 9 && !(k == 9 && m == p521Prime)

/-- `vg_<curve>_mul_mod_<p|n>`, with the modulus's words as immediates. The
product by columns keeps `ws` in `ebx` (and its accumulator's top word in
`esi`); the product by rows, in `edi`, until the conditional subtraction,
which has it in `ebx`. -/
def mulFnI (k m : Nat) : Prog isa :=
  if byCols k m then
    .seq (.block (mulEntry k .ebx)) <| .seq (mulColsBody k m) <|
      .block (csubOut k m (own k + 4 * (2 * k)) (mulRestoreSI k .ebx) .ebx ++ restoreBX k)
  else
    .seq (.block (mulEntryR k)) <| .seq (mulBody k m) <|
      .block (.mov .ebx (.reg .edi) :: (csubOut k m (own k + 4 * (2 * k)) (mulRestoreSI k .ebx) .ebx ++ restoreBX k))

/-! ## One product for two moduli

A curve whose `p` and `n` have their zero words at the same places
(brainpool's, `sharedCurve`) has one product, `vg_<curve>_mul_mod`
(`mulCoreFn`), which reads the modulus's words and `-m⁻¹ mod 2³²` from the
own working space (`modAt`) rather than from immediates: its code depends on
`m` only through which of its words are zero. `vg_<curve>_mul_mod_<p|n>`
(`mulFnW`) stores them there (`modStores`) and calls it, which finds its
arguments a word further up the stack, above the return address of that
call: the call uses 4 more bytes of stack (`stackUse`). -/

/-- The modulus's `2k` words, then `-m⁻¹ mod 2³²`, after the saved registers. -/
def modAt (k : Nat) : Nat := saveAt k + 16

/-- Column `c` of `[Q] m`, without `q_c m_0`: `redTerms`, with the words of
`m` read at `[edi + modAt k + 4j]`. -/
def redTermsW (k m Q N c : Nat) : List Impl.X25519.X86.Term :=
  (List.range c).filterMap fun i =>
    if i < N ∧ c - i < N ∧ mw m (c - i) ≠ 0 then some (.mulM (Q + 4 * i) (modAt k + 4 * (c - i))) else none

/-- `colDigit`, with `-m⁻¹` and `m_0` read from the working space. -/
def colDigitW (k o : Nat) : List Instr :=
  .mov .eax (.reg .ebx) ::
    ([.mov .edx (.mem (Impl.X25519.X86.sc (modAt k + 8 * k))), .mul .edx] ++
      .store (Impl.X25519.X86.sc o) .eax :: (Impl.X25519.X86.accMul (.mem (Impl.X25519.X86.sc (modAt k))) .esi ++
        [.mov .ebx (.reg .ecx), .mov .ecx (.reg .esi), .mov .esi (.imm 0)]))

/-- Columns `0 … n - 1`, the modulus in the working space. -/
def lowColsW (k m Q : Nat) (ts : Nat → List Impl.X25519.X86.Term) : Nat → List Instr
  | 0 => []
  | n + 1 => lowColsW k m Q ts n ++ ((ts n ++ redTermsW k m Q (2 * k) n).flatMap (Impl.X25519.X86.Term.code · .esi) ++
      colDigitW k (Q + 4 * n))

/-- The columns from `N`, the modulus in the working space. -/
def highColsW (k m Q : Nat) (ts : Nat → List Impl.X25519.X86.Term) : List Instr :=
  Impl.X25519.X86.cols Q (2 * k) (fun j => ts (2 * k + j) ++ redTermsW k m Q (2 * k) (2 * k + j)) .esi

/-- `montCols`, the modulus in the working space. -/
def montColsW (k m : Nat) (ts : Nat → List Impl.X25519.X86.Term) : List Instr :=
  .mov .edi (.reg .ebx) :: (Impl.X25519.X86.zeroAcc .esi ++
    ((lowColsW k m (own k + 4 * (2 * k)) ts (2 * k) ++ highColsW k m (own k + 4 * (2 * k)) ts) ++
      [.store (Impl.X25519.X86.sc (own k + 16 * k)) .ebx, .mov .ebx (.reg .edi)]))

/-- `[ebx + tmp] = [ebx + src] - m`, `N` words, the nonzero words of `m` read
at `[ebx + modAt k + 4j]`. -/
def diffsW (k m src tmp N : Nat) : List Instr :=
  (List.range N).flatMap fun j =>
    [.mov .eax (.mem (bp (src + 4 * j) .ebx)),
      .alu (if j = 0 then .sub else .sbb) .eax (if mw m j = 0 then .imm 0 else .mem (bp (modAt k + 4 * j) .ebx)),
      .store (bp (tmp + 4 * j) .ebx) .eax]

/-- `ecx = ws + o`, `o` a word further up the stack. -/
def outPtrW : List Instr := [.mov .ecx (.mem (at_ .esp 12)), .alu .add .ecx (.reg .ebx)]

/-- `mulEntry k .ebx`, the arguments a word further up the stack. -/
def mulEntryW (k : Nat) : List Instr :=
  [.mov .eax (.mem (at_ .esp 8)), .store (at_ .eax (saveAt k)) .ebx, .store (at_ .eax (saveAt k + 4)) .esi,
    .store (at_ .eax (saveAt k + 8)) .edi, .store (at_ .eax (saveAt k + 12)) .ebp,
    .mov .ebx (.reg .eax),
    .mov .esi (.mem (at_ .esp 20)), .alu .add .esi (.reg .ebx),
    .mov .edi (.mem (at_ .esp 16)), .alu .add .edi (.reg .ebx)]

/-- `vg_<curve>_mul_mod`: the product modulo the modulus in the working
space, by columns (a square at equal public operand pointers). -/
def mulCoreFn (k m : Nat) : Prog isa :=
  .seq (.block (mulEntryW k)) <| .seq (.seq (.block [.alu .cmp .edi (.reg .esi)])
      (.ite .e (.block (copyWords .edi (own k) .ebx (2 * k) ++ montColsW k m (sqTerms (own k) (2 * k))))
        (.block (copyWords .edi (own k) .ebx (2 * k) ++ (copyWords .esi (tmpAt k) .ebx (2 * k) ++
          montColsW k m (mulTerms (own k) (tmpAt k) (2 * k))))))) <|
    .block (diffsW k m (own k + 4 * (2 * k)) (tmpAt k) (2 * k) ++ maskTop (own k + 4 * (2 * k)) (2 * k) .ebx ++
      outPtrW ++ mulRestoreSI k .ebx ++ selectsP (own k + 4 * (2 * k)) (tmpAt k) (2 * k) .ebx ++ restoreBX k)

/-- The nonzero words of `m` and `-m⁻¹ mod 2³²` stored at `modAt k`, through
`ecx`, `eax = ws`. -/
def modStores (k m : Nat) : List Instr :=
  .mov .eax (.mem (at_ .esp 4)) ::
    (((List.range (2 * k)).filter fun j => mw m j ≠ 0).flatMap fun j =>
      [.mov .ecx (.imm (mw m j)), .store (at_ .eax (modAt k + 4 * j)) .ecx]) ++
    [.mov .ecx (.imm (minv32 (mod k m))), .store (at_ .eax (modAt k + 8 * k)) .ecx]

/-- `vg_<curve>_mul_mod_<p|n>` for a curve that shares its product. -/
def mulFnW (c : String) (k m : Nat) : Prog isa :=
  .seq (.block (modStores k m)) (.call s!"vg_{c}_mul_mod" (mulCoreFn k m))

/-- The moduli of the curves whose `p` and `n` share one product:
brainpool's (their words are all nonzero, but brainpoolP224r1's top word, of
both), but brainpoolP320r1's, which keeps a product for each: its
verification was measured slower with one on an Intel Xeon 6975P-C. -/
def sharedModuli : List Impl.Weierstrass.Mont.Modulus :=
  [Impl.Weierstrass.Mont.brainpoolp224r1p, Impl.Weierstrass.Mont.brainpoolp224r1n,
    Impl.Weierstrass.Mont.brainpoolp256r1p, Impl.Weierstrass.Mont.brainpoolp256r1n,
    Impl.Weierstrass.Mont.brainpoolp384r1p, Impl.Weierstrass.Mont.brainpoolp384r1n,
    Impl.Weierstrass.Mont.brainpoolp512r1p, Impl.Weierstrass.Mont.brainpoolp512r1n]

/-- The curve whose `p` and `n` share one product, if `m` of `k` words is
one of `sharedModuli`. -/
def sharedCurve (k m : Nat) : Option String :=
  (sharedModuli.find? fun S => S.k == k && S.m == m).map (·.curve)

/-- `vg_<curve>_mul_mod_<p|n>`. -/
def mulFn (k m : Nat) : Prog isa :=
  match sharedCurve k m with
  | some c => mulFnW c k m
  | none => mulFnI k m

/-- The entry of `add` and `sub`: `b` saved, `b = ws`, `ecx = ws + a`,
`edx = ws + b`. -/
def asEntry (k : Nat) (b : Reg) : List Instr :=
  [.mov .eax (.mem (at_ .esp 4)), .store (at_ .eax (saveAt k + 12)) b, .mov b (.reg .eax),
    .mov .ecx (.mem (at_ .esp 12)), .alu .add .ecx (.reg b),
    .mov .edx (.mem (at_ .esp 16)), .alu .add .edx (.reg b)]

/-- `[ebp + acc] = [ecx] op [edx]`, `N` words, with `op` on the first word and
`op'` on the others, through `eax`. -/
def chainP (op op' : AluOp) (acc N : Nat) (b : Reg := .ebp) : List Instr :=
  (List.range N).flatMap fun j =>
    [.mov .eax (.mem (at_ .ecx (4 * j))), .alu (if j = 0 then op else op') .eax (.mem (at_ .edx (4 * j))),
      .store (bp (acc + 4 * j) b) .eax]

/-- `ebx`, which held `ws` in `add` and `sub`, restored. -/
def restoreP (k : Nat) : List Instr := [.mov .ebx (.mem (bp (saveAt k + 12) .ebx))]

/-- `vg_<curve>_add_mod_<p|n>`: the sum and its carry word, then the
conditional subtraction. -/
def addFn (k m : Nat) : Prog isa :=
  .block (asEntry k .ebx ++ chainP .add .adc (own k) (2 * k) .ebx ++
    [.mov .eax (.imm 0), .alu .adc .eax (.imm 0), .store (bp (own k + 4 * (2 * k)) .ebx) .eax] ++
    csubOut k m (own k) [] .ebx ++ restoreP k)

/-- `[ebp + tmp] = m` masked with `eax`, `N` words, through `edx`. -/
def maskedI (m tmp N : Nat) (b : Reg := .ebp) : List Instr :=
  (List.range N).flatMap fun j =>
    [.mov .edx (.imm (mw m j)), .alu .and .edx (.reg .eax), .store (bp (tmp + 4 * j) b) .edx]

/-- `[ecx] = [ebp + src] + [ebp + tmp]`, `N` words, through `edx`. -/
def addOut (src tmp N : Nat) (b : Reg := .ebp) : List Instr :=
  (List.range N).flatMap fun j =>
    [.mov .edx (.mem (bp (src + 4 * j) b)), .alu (if j = 0 then .add else .adc) .edx (.mem (bp (tmp + 4 * j) b)),
      .store (at_ .ecx (4 * j)) .edx]

/-- The difference at `[ebp + own]` plus `m` under the mask `eax`, into `[o]`. -/
def caddOut (k m : Nat) (b : Reg := .ebp) : List Instr :=
  if p256Field k m then outPtr b ++ maskBit k b ++ maskedOut .add .adc k m (own k) (2 * k) b
  else maskedI m (tmpAt k) (2 * k) b ++ outPtr b ++ addOut (own k) (tmpAt k) (2 * k) b

/-- `vg_<curve>_sub_mod_<p|n>`: the difference, and `m` added under the mask
of its borrow, into `[o]`. -/
def subFn (k m : Nat) : Prog isa :=
  .block (asEntry k .ebx ++ chainP .sub .sbb (own k) (2 * k) .ebx ++
    [.alu .sbb .eax (.reg .eax)] ++ caddOut k m .ebx ++ restoreP k)

/-! ## Calls of the functions -/

/-- `[o] = f([a], [b])` by a call of the function `f`, whose code is `body`,
on the working space at `edi`: its arguments `(edi, o, a, b)` pushed last to
first, in a frame that `pop eax` releases. -/
def callOp (f : String) (body : Prog isa) (o a b : Nat) : Prog isa :=
  .seq (.block [.mov .eax (.imm (BitVec.ofNat 32 b)), .mov .ecx (.imm (BitVec.ofNat 32 a)),
      .mov .edx (.imm (BitVec.ofNat 32 o))])
    (.frame (.push [.eax, .ecx, .edx, .edi]) (.call f body) (.pop .eax 4))

/-- `[o] = [a] [b] R⁻¹ mod m` by a call of `vg_<curve>_mul_mod_<p|n>`. -/
def mulCall (S : Impl.Weierstrass.Mont.Modulus) (o a b : Nat) : Prog isa :=
  callOp (S.fn "mul") (mulFn S.k S.m) o a b

/-- `[o] = [a] + [b] mod m` by a call of `vg_<curve>_add_mod_<p|n>`. -/
def addCall (S : Impl.Weierstrass.Mont.Modulus) (o a b : Nat) : Prog isa :=
  callOp (S.fn "add") (addFn S.k S.m) o a b

/-- `[o] = [a] - [b] mod m` by a call of `vg_<curve>_sub_mod_<p|n>`. -/
def subCall (S : Impl.Weierstrass.Mont.Modulus) (o a b : Nat) : Prog isa :=
  callOp (S.fn "sub") (subFn S.k S.m) o a b

end VG.Impl.Weierstrass.X86.Mont
