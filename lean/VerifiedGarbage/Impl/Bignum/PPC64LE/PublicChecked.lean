module

public import VerifiedGarbage.Impl.Bignum.PPC64LE.Precompute

/-!
# The RSA public-key operation on PPC64LE

`vg_rsa_public_precomputed_checked(out = r3, out_len = r4, pre = r5,
pre_len = r6, e = r7, e_len = r8, input = r9, input_len = r10, scratch,
scratch_len)`, `scratch` and `scratch_len` on the stack: with `pre` holding
`n` and `R² mod n` of a modulus of `k = out_len` bytes and `w = ⌈k / 8⌉`
words, writes `input^e mod n` (`k` bytes, most significant first) to `out`
and returns 1, or writes zeros and returns 0 if `e` is not odd and from 3 to
`2^33 - 1` or the input is not below `n`.

Nothing branches on a value read from memory but `e`, which is public: the
code is the same for every input of the same lengths. `e` is read into
`r24`, saturated at `2^33`, and its leading zeros skipped (`skip`); with
`a = x R mod n`, each later bit is a Montgomery square of `a` and, if it is
set, a Montgomery multiplication by `x R mod n`, but the last, whose
multiplication is by `x` itself (or 1), which also converts out of
Montgomery form: for `e = 65537`, sixteen squares and one multiplication.
The Montgomery multiplications are calls of `MontMul.lean`'s `kernel`, in its
working space (`n` in array 0, `R² mod n` in array 1, its accumulator and
temporary in arrays 2 and 3, the input and then the result in array 4, `a`
in array 5, `x R mod n` in array 6, 1 in array 7). The result is written with a mask of whether `e` and the input are valid.

`pre` may hold anything, so before the multiplications `n` is made odd and
at least 2 and `R² mod n` below it (`sanitize`), which changes nothing in the
values of a valid modulus.

Registers kept throughout: `r23` the working space, `r24` the exponent's
bits, `r25` the bits left, `r26` the validity mask, `r27` `out`, `r28` `k`,
`r29` an array's size in bytes, `r10` array 0's base, `r11` `2 w`, `r12`
`-n⁻¹ mod 2³²`. The nonvolatile registers are saved in the header's words
16–31.
-/

@[expose] public section

namespace VG.Impl.Bignum.PPC64LE.PublicChecked

open VG.PPC64LE VG.Impl.Bignum VG.Impl.Bignum.PPC64LE

/-- The nonvolatile registers saved, `r23` (the working space) last. -/
def saved (i : Nat) : Reg :=
  [.r14, .r15, .r16, .r17, .r18, .r19, .r20, .r21, .r22, .r24, .r25, .r26, .r27, .r28, .r29, .r23].getD i
    .r14

/-- The working space's address, the first argument on the stack, into `r11`. -/
def loadS : List Instr := [.addSp .r11 96, .load .d .r11 .r11 0]

/-- The registers saved in the working space at `r11`, and its address into
`r23`. -/
def saveRegs : List Instr :=
  (List.range 16).flatMap (fun i => [.store .d (saved i) .r11 (128 + 8 * i)]) ++ [.addi .r23 .r11 0]

/-- The working space from the stack, the registers saved there. -/
def save : List Instr := loadS ++ saveRegs

/-- The registers back, through `r23`, which is restored last. -/
def restore : List Instr :=
  (List.range 15).flatMap (fun i => [.load .d (saved i) .r23 (128 + 8 * i)]) ++
    [.load .d .r23 .r23 (128 + 8 * 15)]

/-- `out` and `k` kept, `w`, the arrays' size, array 0's base and `2 w`. -/
def setup : List Instr :=
  [.addi .r27 .r3 0, .addi .r28 .r4 0, .addi .r11 .r4 7, .lsr .d .r11 .r11 3, .lsl .r29 .r11 3,
    .addi .r29 .r29 16, .addi .r10 .r23 hdrBytes, .lsl .r11 .r11 1]

/-- `e`'s `e_len` bytes (`r7`, `r8`) into `r24`, as a number saturated at
`2^33`: after each byte, `r24 := 2^33` if it is at least that. -/
def readE : Prog isa :=
  .seq (.block [.li .r24 0])
    (Precompute.countLoop .r8 [.lbz .r0 .r7 0, .lsl .r24 .r24 8, .logic .or .r24 .r24 .r0,
      .lsr .d .r3 .r24 33, .li .r4 0, .sub .r3 .r4 .r3, .lsr .d .r3 .r3 63, .sub .r3 .r4 .r3,
      .li .r4 1, .lsl .r4 .r4 33, .logic .xor .r0 .r24 .r4, .logic .and .r0 .r0 .r3,
      .logic .xor .r24 .r24 .r0, .addi .r7 .r7 1])

/-- `r26 :=` all ones if `r24` is odd, at least 3 and below `2^33`, else 0;
then `r24`'s bit 32 to the top. -/
def checkE : List Instr :=
  [.li .r4 1, .logic .and .r0 .r24 .r4, .subi .r3 .r24 3, .lsr .d .r3 .r3 63, .logic .xor .r3 .r3 .r4,
    .logic .and .r0 .r0 .r3, .lsl .r3 .r4 33, .sub .r3 .r24 .r3, .lsr .d .r3 .r3 63,
    .logic .and .r0 .r0 .r3, .li .r3 0, .sub .r26 .r3 .r0, .lsl .r24 .r24 31]

/-- `rd := r10 + j r29`, by additions. -/
def baseAdd (rd : Reg) (j : Nat) : List Instr :=
  .addi rd .r10 0 :: List.replicate j (.add rd rd .r29)

/-- `rd :=` the base of array `j`: array 0's plus `j` arrays, by a
multiplication where that is shorter (it needs `rd ≠ r10`). -/
def base (rd : Reg) (j : Nat) : List Instr :=
  if rd ≠ .r10 ∧ 3 ≤ j ∧ j < 2 ^ 15 then [.li rd j, .mul rd rd .r29, .add rd .r10 rd] else baseAdd rd j

/-- `n` (`w` words at `pre`, `r5`) into array 0 and `R² mod n` (the next `w`)
into array 1. -/
def copyPre : Prog isa :=
  .seq (.block [.addi .r14 .r10 0, .addi .r15 .r5 0]) (.seq Precompute.copyWords
    (.seq (.block [.add .r14 .r10 .r29]) Precompute.copyWords))

/-- The input's `k` bytes (`r9`) into array 4, and the array's word `w` := 0. -/
def loadX : Prog isa :=
  .seq (.block (base .r10 4 ++ [.addi .r12 .r9 0, .addi .r6 .r28 0])) (.seq Precompute.loadN
    (.block [.add .r14 .r10 .r29, .subi .r14 .r14 16, .li .r0 0, .store .d .r0 .r14 0,
      .addi .r10 .r23 hdrBytes]))

/-- `n` (array 0) made odd (`n₀ |= 1`) and its top word not zero (`|= 1` if
it is), and word `w` of array 1 zeroed: whatever `pre` held, the Montgomery
multiplications can take it. A valid modulus is unchanged. -/
def fixN : List Instr :=
  [.load .d .r0 .r10 0, .li .r3 1, .logic .or .r0 .r0 .r3, .store .d .r0 .r10 0,
    .lsl .r14 .r11 2, .add .r14 .r14 .r10, .subi .r14 .r14 8, .load .d .r0 .r14 0,
    .lsr .d .r3 .r0 1, .li .r4 1, .logic .and .r4 .r0 .r4, .logic .or .r3 .r3 .r4, .subi .r3 .r3 1,
    .lsr .d .r3 .r3 63, .logic .or .r0 .r0 .r3, .store .d .r0 .r14 0,
    .add .r14 .r10 .r29, .lsl .r3 .r11 2, .add .r3 .r14 .r3, .li .r0 0, .store .d .r0 .r3 0]

/-- Array 1's `w` words `&= r20`. -/
def maskRR : Prog isa :=
  .seq (.block (base .r14 1 ++ [.lsr .d .r17 .r11 1]))
    (Precompute.countLoop .r17 [.load .d .r0 .r14 0, .logic .and .r0 .r0 .r20, .store .d .r0 .r14 0,
      .addi .r14 .r14 8])

/-- `fixN`, then array 1 zeroed unless `R² mod n` is below `n` (the mask of
`subMod`, into array 3). -/
def sanitize : Prog isa :=
  .seq (.block (fixN ++ base .r8 1 ++ base .r9 3)) (.seq subMod maskRR)

/-- `r12 := -n⁻¹ mod 2³²`, from `n`'s low word, by Newton's iteration
`x := x (2 - n x)` from `x = n`. -/
def minv : List Instr :=
  [.load .d .r0 .r10 0, .load .d .r12 .r10 0] ++
    (List.range 4).flatMap (fun _ => [.mul .r3 .r0 .r12, .li .r4 2, .sub .r3 .r4 .r3, .mul .r12 .r12 .r3]) ++
    [.li .r3 0, .sub .r12 .r3 .r12, .lsl .r12 .r12 32, .lsr .d .r12 .r12 32]

/-- `r26 &=` all ones if the input (array 4) is below `n`: the mask of
`subMod`, into array 3. -/
def checkX : Prog isa :=
  .seq (.block (base .r8 4 ++ base .r9 3)) (.seq subMod (.block [.logic .and .r26 .r26 .r20]))

/-- `[o] := [a] [b] R⁻¹ mod n`: a call of `MontMul.kernel`, which finds the
arrays from their numbers, `r10` and `r29`, the return address kept in `r14` and `-n⁻¹ mod 2³²` passed in `r3`. -/
def montOp (o a b : Nat) : Prog isa :=
  .seq (.block [.mflr .r14, .addi .r3 .r12 0, .li .r5 o, .li .r6 a, .li .r7 b, .addi .r4 .r11 0])
    (.seq (.call kernelName kernel) (.block [.mtlr .r14]))

/-- Six Montgomery squares of `x` in array 1, each a call of the kernel
(`montOp 1 1 1`), counted in `r24`: from `x = 2^w R mod n` to
`2^(64 w) R mod n = R² mod n`, as `Precompute.r2SquaresLoop` makes them
inline. -/
def r2SqCall : Prog isa :=
  .seq (.block [.li .r24 6]) (.loop (.seq (montOp 1 1 1) (.block [.subi .r24 .r24 1])) (.nonzero .d .r24))

/-- `Precompute.r2HiDbl` (`x := 2^w R mod n` in array 1), then `r2SqCall`:
`x := R² mod n`, for `n` of `w` words with its top word not
zero, `-n⁻¹ mod 2³²` in `r12` and the bases of arrays 1–3 in `r5`, `r8` and
`r9`. -/
def r2HiCall : Prog isa := .seq Precompute.r2HiDbl r2SqCall

/-- `Precompute.r2PrimeWith r2SqCall`: `x := R² mod n` for any odd `n`, its
six squares by calls of the kernel. -/
def r2PrimeCall : Prog isa := Precompute.r2PrimeWith r2SqCall

/-- 1 in array 7. A call leaves unknowns in `r11` and `r12`, so this function
computes `w`, and `r11 = 2 w` again, from the arrays' size `r29 = 8 (w + 2)`,
and takes `r12` in `r17`. -/
def oneFn : Prog isa :=
  .seq (.block [.li .r12 7, .mul .r12 .r12 .r29, .add .r12 .r10 .r12, .lsr .d .r11 .r29 3, .subi .r11 .r11 2,
      .li .r0 0])
    (.seq (Precompute.countLoop .r11 [.store .d .r0 .r12 0, .addi .r12 .r12 8])
      (.block [.li .r12 7, .mul .r12 .r12 .r29, .add .r12 .r10 .r12, .li .r0 1, .store .w .r0 .r12 0,
        .lsr .d .r11 .r29 2, .subi .r11 .r11 4, .addi .r12 .r17 0]))

/-- 1 in array 7: a call of `oneFn`, the return address waiting in `r14`. -/
def one : Prog isa :=
  .seq (.block [.mflr .r14, .addi .r17 .r12 0]) (.seq (.call "vg_bignum_one" oneFn) (.block [.mtlr .r14]))

/-- A step of a scan of a secret exponent (`ModExp.lean`): `a²` into array
4, `a² x` into array 1 (whose `R² mod n` is no longer needed), then `a :=`
the one or the other by a mask of the top bit of `r24`, which is shifted
left. -/
def step : Prog isa :=
  .seq (montOp 4 5 5) (.seq (montOp 1 4 6)
    (.seq (.block ([.lsr .d .r0 .r24 63, .li .r3 0, .sub .r20 .r3 .r0, .lsl .r24 .r24 1] ++
        base .r8 1 ++ base .r9 4 ++ base .r5 5)) selectAcc))

/-- `e`'s leading zeros skipped: `r25 := 33`, then, until a set bit has
been shifted out of the top of `r24` or `r25` is 0, `r24` shifted left and
`r25` counted down. Then `r25` is the number of bits after `e`'s first set
bit, at the top of `r24`. -/
def skip : Prog isa :=
  .seq (.block [.li .r25 33])
    (.loop (.block [.lsr .d .r3 .r24 63, .lsl .r24 .r24 1, .subi .r25 .r25 1, .subi .r3 .r3 1,
      .logic .and .r3 .r3 .r25]) (.nonzero .d .r3))

/-- `a := x R mod n`: array 6 into array 5, by `selectAcc` with a mask of
all ones. -/
def initA : Prog isa :=
  .seq (.block ([.li .r0 1, .li .r3 0, .sub .r20 .r3 .r0] ++ base .r8 6 ++ base .r9 6 ++ base .r5 5))
    selectAcc

/-- A bit of `e` after the first but the last: `a := a²`, then `a := a x` if
the top bit of `r24` is set, which is shifted left. -/
def bitStep : Prog isa :=
  .seq (montOp 5 5 5) (.seq (.block [.lsr .d .r3 .r24 63, .lsl .r24 .r24 1])
    (.ite (.nonzero .d .r3) (montOp 5 5 6) (.block [])))

/-- The last bit of `e`: `a := a²`, then out of Montgomery form into array 4
by a multiplication by the input (array 4) if the top bit of `r24` is set,
else by 1. -/
def lastBit : Prog isa :=
  .seq (montOp 5 5 5) (.seq (.block [.lsr .d .r3 .r24 63])
    (.ite (.nonzero .d .r3) (montOp 4 4 5) (montOp 4 7 5)))

/-- The bits after the first, `r25` of them at the top of `r24`. -/
def bits : Prog isa :=
  .ite (.nonzero .d .r25)
    (.seq (.block [.subi .r25 .r25 1])
      (.seq (.ite (.nonzero .d .r25) (.loop (.seq bitStep (.block [.subi .r25 .r25 1])) (.nonzero .d .r25))
        (.block [])) lastBit))
    (montOp 4 7 5)

/-- `x^e mod n` into array 4: 1 in array 7, `x R mod n` into array 6, `e`'s
leading zeros skipped, `a := x R mod n`, then a square per later bit and a
multiplication by `x R mod n` per later set bit but the last, which instead
multiplies by `x` and so converts out of Montgomery form. `e` is public:
the branches depend on it alone. -/
def power : Prog isa :=
  .seq one (.seq (montOp 6 4 1) (.seq skip (.seq initA bits)))

/-- The result's `k` bytes, most significant first, masked by `r26`, to
`out`; `r3 := 1` if valid, else 0. -/
def output : Prog isa :=
  .seq (.block (base .r15 4 ++ [.add .r15 .r15 .r28, .subi .r15 .r15 1, .addi .r16 .r27 0,
      .addi .r17 .r28 0]))
    (.seq (Precompute.countLoop .r17 [.lbz .r0 .r15 0, .logic .and .r0 .r0 .r26, .stb .r0 .r16 0,
        .addi .r16 .r16 1, .subi .r15 .r15 1])
      (.block [.li .r3 1, .logic .and .r3 .r3 .r26]))

/-- From `e` to the checks: everything before the power. -/
def prep : Prog isa :=
  .seq readE (.seq (.block checkE) (.seq copyPre (.seq loadX (.seq sanitize (.seq (.block minv) checkX)))))

/-- `vg_rsa_public_precomputed_checked`. -/
def publicChecked : Prog isa :=
  .seq (.block (save ++ setup)) (.seq prep (.seq power (.seq output (.block restore))))

end VG.Impl.Bignum.PPC64LE.PublicChecked
