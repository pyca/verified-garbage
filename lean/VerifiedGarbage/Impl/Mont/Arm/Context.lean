module

public import VerifiedGarbage.Impl.Mont.Arm.Dynamic

/-!
# A runtime Montgomery workspace and exponentiation on 32-bit ARM

The working space (base `r12`) holds a header of 256 bytes, `m'` at `[0]`
(the rest is its user's), then slots of `8n + 8`
bytes: the modulus, the subtraction temporary, the accumulator (four slots,
for its `2D + 2` digits), one, `R²`, the base, the result, a product (the
exponentiation's chosen power), the exponent, the sixteen powers of the
exponentiation's table, and the second base and exponent of a product of two
powers. The exponentiation's product by a call goes through the result's and
the product's slots. All offsets depend only on the public width.

The counts of the doublings, of the setup's squarings and of the exponent's
squarings (or, for a product of two powers, its windows) and the table's next
entry are in `lr`, which the arithmetic leaves alone. `r11`, the frame
pointer, is never written.
-/

@[expose] public section

namespace VG.Impl.Mont.Arm.Dynamic

open VG VG.Arm VG.Impl.Mont VG.Impl.Mont.Arm

variable (umaal : Bool)

/-- The slots' stride: a number and its top word. -/
def stride (n : Nat) : Nat := 8 * n + 8

def slot (n i : Nat) : Nat := 256 + i * stride n

def modS (n : Nat) : Nat := slot n 0
def tmpS (n : Nat) : Nat := slot n 1
def accS (n : Nat) : Nat := slot n 2
def oneS (n : Nat) : Nat := slot n 6
def rrS (n : Nat) : Nat := slot n 7
def baseS (n : Nat) : Nat := slot n 8
def resS (n : Nat) : Nat := slot n 9
def prodS (n : Nat) : Nat := slot n 10
def expS (n : Nat) : Nat := slot n 11

/-- Entry `j` of the exponentiation's table: the base to the power `j`. -/
def tabS (n j : Nat) : Nat := slot n (12 + j)

/-- The second base and exponent of a product of two powers. -/
def base2S (n : Nat) : Nat := slot n 28
def exp2S (n : Nat) : Nat := slot n 29

def contextBytes (n : Nat) : Nat := slot n 30

/-- `m'`, in the header. -/
def invO : Nat := 0

def contextMod (n : Nat) : Mod := { n, mo := modS n, tmp := tmpS n, minv := 0 }

/-! ## Constants -/

/-- `x := x (2 - m x)`, with `m` in `r5` and `x` in `r7`. -/
def newton : List Instr :=
  [.mul .r4 .r5 .r7, .movw .r2 2, .dp .sub .r4 .r2 (.reg .r4), .mul .r7 .r7 .r4]

/-- `[inv] = -m⁻¹ mod 2¹⁶` for the odd modulus at `[mo]`: from `x = m`, right
modulo 8, three Newton steps give 24 bits. -/
def setupInverse (mo : Nat) : List Instr :=
  ptr .r1 mo ++ [.ldr .r5 .r1 0, mask16, .dp .and .r5 .r5 (.reg .r6), .mov .r7 (.reg .r5)] ++
    newton ++ newton ++ newton ++
  [.mov .r4 (.imm 0), .dp .sub .r4 .r4 (.reg .r7), .dp .and .r4 .r4 (.reg .r6), .str .r4 .r12 invO]

/-- `[out] = 1`, `n` 64-bit words. -/
def one (n out : Nat) : Prog isa :=
  .seq (zeros (2 * n) out) (.block (ptr .r10 out ++ [.mov .r4 (.imm 1), .str .r4 .r10 0]))

/-- `[out] = 2^(32 w + 31)`, `n` 64-bit words: the top bit of their word `w`. -/
def wordTop (n out w : Nat) : Prog isa :=
  .seq (zeros (2 * n) out)
    (.block (ptr .r10 out ++ [.mov .r4 (.imm 1), .mov .r4 (.shifted .r4 .lsl 31), .str .r4 .r10 (4 * w)]))

/-- `[out]`, below `m > 1`, doubled modulo `m` as many times as `lr` counts,
which is not zero. -/
def doublings (M : Mod) (acc out : Nat) : Prog isa :=
  .loop (.seq (addD M acc out out out) (.block [.subs .lr .lr (.imm 1)])) .ne

/-- The Montgomery squarings that take `2ⁿ R` to `R²`: each squares the
power of two beside `R`, and `n · 2⁶ = 64 n`. -/
def squarings : Nat := 6

/-- `Z` is whether the top bit of word `w` of the modulus is clear. -/
def topTest (n w : Nat) : List Instr :=
  [.ldr .r4 .r12 (modS n + 4 * w), .mov .r4 (.shifted .r4 .lsr 31), .cmp .r4 (.imm 0)]

/-- `2^(32 w + 31)` at `[rrS n]`, which is below a modulus that has that bit
set, and in `lr` the doublings that take it to `2^(65 n) = 2ⁿ R`. -/
def fromTop (n w : Nat) : Prog isa :=
  .seq (wordTop n (rrS n) w) (.block [.movw .lr (BitVec.ofNat 16 (65 * n - (32 * w + 31)))])

/-- One at `[rrS n]`, which is below any modulus, and in `lr` the `65 n`
doublings that take it to `2ⁿ R`. -/
def fromOne (n : Nat) : Prog isa :=
  .seq (one n (rrS n)) (.block [.movw .lr (BitVec.ofNat 16 (65 * n))])

/-- The words of the modulus whose top bits the setup tests, counted down
from the top word, which is 1: a modulus of all its `64 n` bits has that one
set, as DSA's p has, and with `n = 4` the three are the top bits of q's 256,
224 and 160 bits (with `n = 3`, the second is that of its 160). -/
def tops : List Nat := [1, 2, 4]

/-- Where the doublings start, and their count in `lr`: the top bit of the
first of the modulus's words `2 n - k`, for `k` in `ks`, that has it set,
or one if none has. -/
def start (n : Nat) : List Nat → Prog isa
  | [] => fromOne n
  | k :: ks => .seq (.block (topTest n (2 * n - k))) (.ite .ne (fromTop n (2 * n - k)) (start n ks))

/-- The doublings that `lr` counts, to `2ⁿ R`, then `squarings` Montgomery
squarings, counted in `lr`, to `R²`. -/
def raise (n : Nat) : Prog isa :=
  .seq (doublings (contextMod n) (accS n) (rrS n)) <|
  .seq (.block [.mov .lr (.imm (BitVec.ofNat 32 squarings))])
    (.loop (.seq (mul umaal (contextMod n) invO (accS n) (rrS n) (rrS n) (rrS n))
      (.block [.subs .lr .lr (.imm 1)])) .ne)

/-- `R² mod m` at `[rrS n]`, `R = 2^(64 n)`: `2^(65 n) = 2ⁿ R` by doublings,
then the squarings. The doublings start from a power of two below the
modulus: the highest of the bits `tops` names that the modulus has set, a
few doublings from `2ⁿ R`, or one, `65 n` of them from it. Those bits of the
modulus choose, and with them the time this takes: it must be public. -/
def rSquared (n : Nat) : Prog isa := .seq (start n tops) (raise umaal n)

/-- The inverse, one and `R² mod m`, for the modulus at `[modS n]`. -/
def contextSetup (n : Nat) : Prog isa :=
  .seq (.block (setupInverse (modS n))) <| .seq (one n (oneS n)) (rSquared umaal n)

/-! ## Exponentiation

By windows of four bits, from the exponent's top: a table of the base's
sixteen powers, then for each window four squarings and a multiplication by
the window's power, which a scan of the whole table chooses under masks. -/

/-- `r3` all ones if `r2 = r0`, else zero, for `r2` and `r0` below `2³¹`; and `r4 = 0`. -/
def maskEq : List Instr :=
  [.dp .eor .r3 .r2 (.reg .r0), .dp .sub .r3 .r3 (.imm 1), .mov .r3 (.shifted .r3 .lsr 31),
    .mov .r4 (.imm 0), .dp .sub .r3 .r4 (.reg .r3)]

/-- `[prodS]` becomes the table's entry `r0`, which `r10` points at, if `r2 = r0`; `r10` and `r0`
move to the next entry, and `Z` is whether this was the last. -/
def pick (n : Nat) : Prog isa :=
  .seq (.block (maskEq ++ (ptr .r8 (prodS n) ++ ptr .r9 (prodS n + 8 * n)))) <|
  .seq (ptrLoop .r8 [.ldr .r5 .r10 0, .ldr .r7 .r8 0, .dp .eor .r5 .r5 (.reg .r7), .dp .and .r5 .r5 (.reg .r3),
      .dp .eor .r7 .r7 (.reg .r5), .str .r7 .r8 0, bump .r10 4, bump .r8 4])
    (.block [bump .r10 8, bump .r0 1, .cmp .r0 (.imm 16)])

/-- `[prodS]` becomes the table's entry `r2`, below 16: every entry is read. -/
def scan (n : Nat) : Prog isa :=
  .seq (.block (ptr .r10 (tabS n 0) ++ [.mov .r0 (.imm 0)])) (.loop (pick n) .ne)

/-- The exponent's four bits from bit `lr`, a multiple of four, into `r2`. -/
def digit (n : Nat) : Prog isa :=
  .seq (.block (ptr .r1 (expS n) ++ [.mov .r4 (.shifted .lr .lsr 3), .dp .add .r1 .r1 (.reg .r4), .ldrb .r2 .r1 0,
    .dp .and .r4 .lr (.imm 4), .cmp .r4 (.imm 0)])) <|
  .seq (.ite .ne (.block [.mov .r2 (.shifted .r2 .lsr 4)]) (.block [])) (.block [.dp .and .r2 .r2 (.imm 15)])

/-- The `k` words at `[src]` to `[lr]`, which moves past them. -/
def copyOut (k src : Nat) : Prog isa :=
  .seq (.block (ptr .r10 src ++ ptr .r9 (src + 4 * k)))
    (ptrLoop .r10 [.ldr .r5 .r10 0, .str .r5 .lr 0, bump .r10 4, bump .lr 4])

/-- `[o] = [a]`, two slots' numbers. -/
def copyS (n o a : Nat) : Prog isa := .seq (.block (ptr .lr o)) (copyOut (2 * n) a)

/-- `vg_dsa_mul_{n}`: `[resS] = [resS] [prodS] R⁻¹ mod m`, with the working
space's base in `r0`, on entry and on return (a call may change `r12`). -/
def mulFn (n : Nat) : Prog isa :=
  .seq (.block [.mov .r12 (.reg .r0)]) <|
  .seq (mul umaal (contextMod n) invO (accS n) (resS n) (resS n) (prodS n)) (.block [.mov .r0 (.reg .r12)])

def mulFnName (n : Nat) : String := s!"vg_dsa_mul_{n}" ++ suffix umaal

/-- A call of `vg_dsa_mul_{n}`. -/
def montCall (n : Nat) : Prog isa :=
  .seq (.block [.mov .r0 (.reg .r12)]) <| .seq (.call (mulFnName umaal n) (mulFn umaal n))
    (.block [.mov .r12 (.reg .r0)])

/-- `[o] = [a] [b] R⁻¹ mod m`, by a call of `vg_dsa_mul_{n}`: `[a]` and `[b]`
are copied into the result's and the product's slots, which must be neither,
and the product out of the first. -/
def mulC (n o a b : Nat) : Prog isa :=
  .seq (copyS n (resS n) a) <| .seq (copyS n (prodS n) b) <| .seq (montCall umaal n) (copyS n o (resS n))

/-- `[resS] = [resS] R⁻¹ mod m`, out of Montgomery form, by a call of `vg_dsa_mul_{n}`. -/
def lastC (n : Nat) : Prog isa :=
  .seq (copyS n (prodS n) (oneS n)) (montCall umaal n)

/-- `[resS] = R mod m`, the first entry of a table. -/
def oneC (n : Nat) : Prog isa := copyS n (resS n) (tabS n 0)

/-- An entry of the table at `lr`, the power in `[prodS]`, and the next power;
`Z` is whether it was the last of the sixteen. -/
def tableStep (n : Nat) : Prog isa :=
  .seq (copyOut (2 * n) (prodS n)) <|
  .seq (mul umaal (contextMod n) invO (accS n) (prodS n) (prodS n) (baseS n))
    (.block (bump .lr 8 :: (ptr .r10 (tabS n 16) ++ [.cmp .lr (.reg .r10)])))

/-- The table: the sixteen powers of the base, which is encoded. -/
def table (n : Nat) : Prog isa :=
  .seq (mulC umaal n (baseS n) (baseS n) (rrS n)) <|
  .seq (mulC umaal n (prodS n) (rrS n) (oneS n)) <|
  .seq (.block (ptr .lr (tabS n 0))) (.loop (tableStep umaal n) .ne)

/-- The result squared, and `lr` counted down, until `lr` is a multiple of
four: four times, from a multiple of four. -/
def squareFour (n : Nat) : Prog isa :=
  .loop (.seq (mul umaal (contextMod n) invO (accS n) (resS n) (resS n) (resS n))
    (.block [.dp .sub .lr .lr (.imm 1), .dp .and .r4 .lr (.imm 3), .cmp .r4 (.imm 0)])) .ne

/-- A window: the result to the sixteenth power, times the window's power;
`Z` is whether `lr`, the squarings left, is zero. -/
def windowStep (n : Nat) : Prog isa :=
  .seq (squareFour umaal n) <| .seq (digit n) <| .seq (scan n) <|
  .seq (mul umaal (contextMod n) invO (accS n) (resS n) (resS n) (prodS n))
    (.block [.cmp .lr (.imm 0)])

/-- Where `vg_dsa_windows_{n}` keeps its return address: in the header. -/
def LINK : Nat := 44

/-- `vg_dsa_windows_{n}`: `[resS] = [baseS]^[expS] mod m`, for an exponent of `r1 > 0` bits, a
multiple of 32, from the table (`table`) and `R mod m` in `[resS]`. The working space's base is in
`r0`, on entry and on return. -/
def windowsFn (n : Nat) : Prog isa :=
  .seq (.block [.mov .r12 (.reg .r0), .str .lr .r12 LINK, .mov .lr (.reg .r1)]) <|
  .seq (.loop (windowStep umaal n) .ne) <| .seq (lastC umaal n) (.block [.ldr .lr .r12 LINK])

def windowsName (n : Nat) : String := s!"vg_dsa_windows_{n}" ++ suffix umaal

/-- A call of `vg_dsa_windows_{n}`, for an exponent of `e` words. -/
def windowsCall (n e : Nat) : Prog isa :=
  .seq (.block [.mov .r0 (.reg .r12), .movw .r1 (BitVec.ofNat 16 (32 * e))]) <|
  .seq (.call (windowsName umaal n) (windowsFn umaal n)) (.block [.mov .r12 (.reg .r0)])

/-! ## A product of two powers

`[baseS]^[expS] · [base2S]^[exp2S]` in one pass over both exponents, two bits
of each at a time: the table's entry `4 i + j` is the second base to the
power `i` times the first to the power `j`, and each window is two squarings
and a multiplication by the entry the two exponents' top two bits choose. -/

/-- The `k` words from word `j` at `[r1]` shifted up two bits: the bits that
come in, and then those that go out, in `r2`. -/
def shiftUp2 : Nat → Nat → List Instr
  | 0, _ => []
  | k + 1, j =>
    [.ldr .r4 .r1 (4 * j), .dp .orr .r5 .r2 (.shifted .r4 .lsl 2), .mov .r2 (.shifted .r4 .lsr 30),
      .str .r5 .r1 (4 * j)] ++ shiftUp2 k (j + 1)

/-- The top two bits of the exponent at `[E]` into `r2`, and the exponent shifted up by them. -/
def windowTwo (E expWords : Nat) : List Instr := ptr .r1 E ++ (.mov .r2 (.imm 0) :: shiftUp2 expWords 0)

/-- `r2 = 4 i + j`, for the top two bits `i` of the second exponent and `j` of
the first, which are shifted out. -/
def window2 (n expWords : Nat) : Prog isa :=
  .seq (.block (windowTwo (exp2S n) expWords)) <|
  .seq (.block [.mov .r6 (.shifted .r2 .lsl 2)]) <|
  .seq (.block (windowTwo (expS n) expWords)) (.block [.dp .orr .r2 .r2 (.reg .r6)])

/-- The table's entries that are products of two others: `(k, a, b)` for
entry `k`, the product of entries `a` and `b`. -/
def tableOps : List (Nat × Nat × Nat) :=
  [(2, 1, 1), (3, 2, 1), (5, 4, 1), (6, 4, 2), (7, 4, 3), (8, 4, 4), (9, 8, 1), (10, 8, 2), (11, 8, 3),
    (12, 8, 4), (13, 12, 1), (14, 12, 2), (15, 12, 3)]

def tableFill (n : Nat) : List (Nat × Nat × Nat) → Prog isa
  | [] => .block []
  | (k, a, b) :: r =>
    .seq (mulC umaal n (tabS n k) (tabS n a) (tabS n b)) (tableFill n r)

/-- The table of a product of two powers: one, the two bases, encoded, and
their products, each by a call (`mulC`): the table is built once per
exponentiation. -/
def table2 (n : Nat) : Prog isa :=
  .seq (mulC umaal n (tabS n 0) (rrS n) (oneS n)) <|
  .seq (mulC umaal n (tabS n 1) (baseS n) (rrS n)) <|
  .seq (mulC umaal n (tabS n 4) (base2S n) (rrS n)) (tableFill umaal n tableOps)

/-- A window of both exponents: the result to its fourth power, times the
table's entry for their top two bits. -/
def windowStep2 (n expWords : Nat) : Prog isa :=
  .seq (mul umaal (contextMod n) invO (accS n) (resS n) (resS n) (resS n)) <|
  .seq (mul umaal (contextMod n) invO (accS n) (resS n) (resS n) (resS n)) <|
  .seq (window2 n expWords) <|
  .seq (scan n) <|
  .seq (mul umaal (contextMod n) invO (accS n) (resS n) (resS n) (prodS n))
    (.block [.subs .lr .lr (.imm 1)])

/-- The windows of a product of two powers, `[resS] = [baseS]^[expS] · [base2S]^[exp2S] mod m` from
the table (`table2`) and `R mod m` in `resS`, as many as `lr` says, and its last product; the
exponents, `expWords` words each, are consumed. -/
def windows2 (n expWords : Nat) : Prog isa :=
  .seq (.loop (windowStep2 umaal n expWords) .ne) (lastC umaal n)

/-- `[resS] = [baseS]^[expS] · [base2S]^[exp2S] mod m`, the exponents
`expWords` words each, with a public number of iterations; the exponents are
consumed. -/
def exponentiate2 (n expWords : Nat) : Prog isa :=
  .seq (table2 umaal n) <| .seq (oneC n) <|
  .seq (.block [.movw .lr (BitVec.ofNat 16 (16 * expWords))]) (windows2 umaal n expWords)

/-- Both exponents, `expWords` words each, shifted up `k` windows (two bits each), the bits shifted
out dropped: an exponent below `2^(32 expWords - 2k)` is then at the top of its words. -/
def preShift2 (n expWords k : Nat) : Prog isa :=
  if k = 0 then .block []
  else .seq (.block [.movw .lr (BitVec.ofNat 16 k)])
    (.loop (.seq (window2 n expWords) (.block [.subs .lr .lr (.imm 1)])) .ne)

end VG.Impl.Mont.Arm.Dynamic
