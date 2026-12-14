module

public import VerifiedGarbage.Impl.Ecdh.RISCV64

/-!
# SEC 1 point compression and decompression on RISC-V

`vg_ec_<curve>_compress_public_key(out = a0, public = a1, scratch = a2)`
and `vg_ec_<curve>_decompress_public_key(out = a0, public = a1, scratch =
a2)`, from the pieces of ECDH (`Impl/Ecdh/RISCV64.lean`): its saves (`s0` and
`s3` the working space, `s2` `out`), its constants, its loads and stores of
numbers, its masks into the flag, and its call of the curve's check of a
point.

`compressFn`: the point (`x`, `y`) read into the check's slots, the flag set
to the mask of the first byte being `04`, the check called (the flag `&=`
the mask of the point being valid), then `02 + (y mod 2)` and `x` (or zeros,
by the flag) to `out`, and the flag's low bit returned.

`decompressFn`, for a prime `p ≡ 3 (mod 4)`: `x` read and the low bit of the
first byte kept (`PAR`), the flag set to the mask of that byte being `02` or
`03` and of `x < p`; then, in Montgomery's form, `rhs = x³ + a x + b`, its
candidate root `y = rhs^((p+1)/4)` (`pow`), `y² - rhs` (whose zero mask goes
into the flag) and `y` out of Montgomery's form; `y` or `p - y`, whichever
has the first byte's parity (by a mask: `sel`), and the mask of the chosen
one having it into the flag (`y = 0` has only one parity); and `04`, `x` and
`y` (or zeros) to `out` (`pointOut`, as the public key's code).

Where `call` (every curve but P-256, whose code keeps them in place), the
numbers are read from bytes and written to bytes by calls of functions that
every curve whose numbers have as many bytes shares (`loadCall`,
`storeCall`): `vg_ec_load_be<len>` (`loadBody`) reads the `len`-byte
big-endian number at `a4` into the words at `a3` (and zeroes the words above
it, for P-192's four words of 24 bytes: `vg_ec_load_be24_4w`), and
`vg_ec_store_be<len>` (`storeBody`) writes the number at `a3`, under the mask
`a7`, to the `len` bytes at `a4`.

The input is public, but the code does not branch on it either: every
address is a pointer plus a constant, and the only branches are the field
functions' and the power's counter.
-/

@[expose] public section

namespace VG.Impl.EcKey.Compressed.RISCV64

open VG.RISCV64 VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdsa.RISCV64
open VG.Impl.Ecdh.RISCV64 VG.Impl.Ecdh.RISCV64.Cfg

/-- Decompression's slots: the first byte's low bit, the root's exponent
`(p+1)/4`, `rhs`, a product, `y²`, `y² - rhs`, `y`, `p - y` and the chosen
root. -/
def PAR := 10
def EXPS := 11
def RHS := T0
def TT := T1
def YSQ := T2
def DIF := T3
def Y1 := 19
def Y2 := 20
def YF := 21

/-! ## Numbers to and from bytes, by calls -/

/-- `[a3] = ` the `8 k`-byte big-endian number at `a4 + off`, in `k` words,
a doubleword at a time through `t0` and `t1`, from its most significant. -/
def loadNumR : Nat → Nat → List Instr
  | 0, _ => []
  | k + 1, off => Impl.Words.RISCV64.loadBE64 .t0 .t1 .a4 off ++ [.store .d .t0 .a3 (8 * k)] ++ loadNumR k (off + 8)

/-- `[a3] = ` the `len`-byte big-endian number at `a4 + off`, in
`⌈len / 8⌉` words: the `len % 8` bytes of its top word, if any, a byte at a
time (`loadBytesBE`), then its whole words (`loadNumR`). -/
def loadLenR (len off : Nat) : List Instr :=
  (if len % 8 = 0 then [] else
    [.li .t0 0] ++ loadBytesBE (len % 8) .a4 off ++ [.store .d .t0 .a3 (8 * (len / 8))]) ++
  loadNumR (len / 8) (off + len % 8)

/-- The `k` words at `a3 + o` zero, through `t0`. -/
def zeroWordsR : Nat → Nat → List Instr
  | 0, _ => []
  | k + 1, o => [.li .t0 0, .store .d .t0 .a3 o] ++ zeroWordsR k (o + 8)

/-- `[a3] = ` the `len`-byte big-endian number at `a4`, in `n` words: the
words above its `⌈len / 8⌉` zero, then the number (`loadLenR`). -/
def loadBody (len n : Nat) : List Instr :=
  zeroWordsR (n - (len + 7) / 8) (8 * ((len + 7) / 8)) ++ loadLenR len 0

/-- The decimal digit `d`, as a string. -/
def digitStr : Nat → String
  | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4" | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8"
  | _ => "9"

/-- `n < 1000` in decimal, as a string of literals, which the kernel joins
(`toString` it does not reduce). -/
def decStr (n : Nat) : String :=
  if n < 10 then digitStr n
  else if n < 100 then digitStr (n / 10) ++ digitStr (n % 10)
  else digitStr (n / 100 % 10) ++ digitStr (n / 10 % 10) ++ digitStr (n % 10)

/-- The function of `loadBody len n`. -/
def loadName (len n : Nat) : String :=
  if n = (len + 7) / 8 then "vg_ec_load_be" ++ decStr len
  else "vg_ec_load_be" ++ decStr len ++ "_" ++ decStr n ++ "w"

/-- `[o] = ` the `len`-byte big-endian number at `p + off`, in `n` words, by
a call of `loadName len n` (`a4 = p + off`, `a3 = s0 + o`). -/
def loadCall (len n o : Nat) (p : Reg) (off : Nat) : Prog isa :=
  .seq (.block (.addi .a4 p off :: addAt .a3 wb o)) (.call (loadName len n) (.block (loadBody len n)))

/-- The `k`-word number at `a3` under the mask `a7`, to `a4 + off`
big-endian, through `t0` and `t1`, from its most significant word. -/
def storeNumR : Nat → Nat → List Instr
  | 0, _ => []
  | k + 1, off =>
    [.load .d .t0 .a3 (8 * k), .logic .and .t0 .t0 .a7] ++ Impl.Words.RISCV64.storeBE 8 .t0 .t1 .a4 off ++
      storeNumR k (off + 8)

/-- The `⌈len / 8⌉`-word number at `a3` under the mask `a7`, to `a4 + off`
in `len` bytes big-endian: the `len % 8` low bytes of its top word, if any,
then its whole words (`storeNumR`). -/
def storeLenR (len off : Nat) : List Instr :=
  (if len % 8 = 0 then [] else
    [.load .d .t0 .a3 (8 * (len / 8)), .logic .and .t0 .t0 .a7] ++
      Impl.Words.RISCV64.storeBE (len % 8) .t0 .t1 .a4 off) ++
  storeNumR (len / 8) (off + len % 8)

/-- The `⌈len / 8⌉`-word number at `a3` under the mask `a7`, to the `len`
bytes at `a4`, big-endian. -/
def storeBody (len : Nat) : List Instr := storeLenR len 0

/-- The function of `storeBody len`. -/
def storeName (len : Nat) : String := "vg_ec_store_be" ++ decStr len

/-- The number at `a` under the mask `a7`, to `q + off` in `len` bytes
big-endian, by a call of `storeName len` (`a4 = q + off`, `a3 = s0 + a`). -/
def storeCall (len a : Nat) (q : Reg) (off : Nat) : Prog isa :=
  .seq (.block (.addi .a4 q off :: addAt .a3 wb a)) (.call (storeName len) (.block (storeBody len)))

namespace Cfg

variable (c : Cfg)

/-- `[o] = ` the curve's number at `p + off`: where `call`, by `loadCall`;
else in place. -/
def ldP (call : Bool) (o : Nat) (p : Reg) (off : Nat) : Prog isa :=
  bif call then loadCall c.C.len c.n o p off else .block (loadLen c.C.len o p off)

/-- The curve's number at `a` under the mask `a7`, to `q + off`: where
`call`, by `storeCall`; else in place. -/
def stP (call : Bool) (a : Nat) (q : Reg) (off : Nat) : Prog isa :=
  bif call then storeCall c.C.len a q off else .block (storeLen c.C.len a q off)

/-- `04 ‖ x ‖ y` (or zeros, by the mask `a7`) to `out` (in `s2`), from the
slots `xo` and `yo`, the numbers by `stP c call`, the flag's low bit returned
and the registers restored. -/
def pointOutP (call : Bool) (xo yo : Nat) : Prog isa :=
  .seq (.block [.li .t0 4, .logic .and .t0 .t0 .a7, .store .b .t0 .s2 0]) <|
  .seq (stP c call (c.sl xo) .s2 1) <|
  .seq (stP c call (c.sl yo) .s2 (1 + c.C.len)) <|
  .block (retCode c)

/-- The mask `a7` of the byte at `[q]` being `02` or `03`, through `t0` and
`t1`: all ones iff `(byte ^ 2) >> 1 = 0`, the top bit of that minus one. -/
def tagMask (q : Reg) : List Instr :=
  [.load .b .t0 q 0, .logicImm .xor .t0 .t0 2, .shift .srl .d .t0 .t0 1, .addi .t0 .t0 (-1),
    .shift .srl .d .t0 .t0 63, .li .t1 0, .sub .a7 .t1 .t0]

/-- The low bit of the byte at `[q]` to `PAR`'s word, through `t0`. -/
def parCode (q : Reg) : List Instr :=
  [.load .b .t0 q 0, .logicImm .and .t0 .t0 1, .store .d .t0 wb (c.sl PAR)]

/-- The mask `a7` of the low bits of `[a]` and `PAR` differing, through `t0`
and `t1`. -/
def parMask (a : Nat) : List Instr :=
  [.load .d .t0 wb (c.sl a), .load .d .t1 wb (c.sl PAR), .logic .xor .t0 .t0 .t1, .logicImm .and .t0 .t0 1,
    .li .t1 0, .sub .a7 .t1 .t0]

/-- The mask `a7` of the low bits of `[a]` and `PAR` being equal, through `t0`
and `t1`. -/
def sameMask (a : Nat) : List Instr :=
  [.load .d .t0 wb (c.sl a), .load .d .t1 wb (c.sl PAR), .logic .xor .t0 .t0 .t1, .logicImm .and .t0 .t0 1,
    .addi .a7 .t0 (-1)]

/-- `vg_ec_<curve>_compress_public_key(out = a0, public = a1, scratch = a2)`,
the numbers by `ldP c call` and `stP c call`, the constants by
`constsP c call`. -/
def compressFn (checkName : String) (checkCode : Prog isa) (call : Bool := true) : Prog isa :=
  .seq (.block (saveCode .a2)) <|
  .seq (.seq (ldP c call (c.sl CX) .a1 1) (.seq (ldP c call (c.sl CY) .a1 (1 + c.C.len))
    (.seq (.block (leadMask .a1 ++ sdAt .a7 wb (c.sl FLAG))) (constsP c call)))) <|
  .seq (wsCall checkName checkCode) <|
  .seq (.block (ldAt .a7 wb (c.sl FLAG) ++ ldAt .t0 wb (c.sl CY) ++ [.logicImm .and .t0 .t0 1, .addi .t0 .t0 2,
      .logic .and .t0 .t0 .a7, .store .b .t0 .s2 0])) <|
  .seq (stP c call (c.sl CX) .s2 1) <|
  .block (retCode c)

/-- The power `rhs^((p+1)/4)`, into `ACC`. -/
def sqrtP : PowCfg := ⟨c.MP', c.sl ACC, c.sl PT, c.sl RHS, c.sl ONEP, c.sl EXPS, 64 * c.n⟩

/-- `x R` and `rhs = x³ + a x + b` in Montgomery's form. -/
def rhsOps : List FOp :=
  [.mul (c.sl CXM) (c.sl CX) (c.sl R2P), .mul (c.sl RHS) (c.sl CXM) (c.sl CXM),
    .mul (c.sl RHS) (c.sl RHS) (c.sl CXM), .mul (c.sl TT) (c.sl AP) (c.sl CXM),
    .add (c.sl RHS) (c.sl RHS) (c.sl TT), .add (c.sl RHS) (c.sl RHS) (c.sl BP)]

/-- `y²`, `y² - rhs`, `y` out of Montgomery's form, and `p - y`. -/
def rootOps : List FOp :=
  [.mul (c.sl YSQ) (c.sl ACC) (c.sl ACC), .sub (c.sl DIF) (c.sl YSQ) (c.sl RHS),
    .mul (c.sl Y1) (c.sl ACC) (c.sl ONE), .sub (c.sl Y2) (c.sl ZERO) (c.sl Y1)]

/-- Decompression's setup: the saves, `x` (by `ldP c call`), the first
byte's low bit and its tag's mask into the flag, the constants by
`constsP c call`, the root's exponent and the mask of `x < p`. -/
def dsetup (call : Bool) : Prog isa :=
  .seq (.block (saveCode .a2)) <|
  .seq (ldP c call (c.sl CX) .a1 1) <|
  .seq (.block (parCode c .a1 ++ tagMask .a1 ++ sdAt .a7 wb (c.sl FLAG))) <|
  .seq (constsP c call) (.block (setConst c.n (c.sl EXPS) ((c.C.p + 1) / 4) ++
    ltMask c.n (c.sl CX) (c.sl MP) ++ andFlag c))

/-- Decompression's end: the checks into the flag, the root of the first
byte's parity, and the point (`pointOutP c call`). -/
def dfin (call : Bool) : Prog isa :=
  .seq (.block (zeroMask c.n (c.sl DIF) ++ andFlag c ++ parMask c Y1 ++ sel c.n (c.sl YF) (c.sl Y1) (c.sl Y2) ++
    sameMask c YF ++ andFlag c ++ ldAt .a7 wb (c.sl FLAG))) (pointOutP c call CX YF)

/-- `vg_ec_<curve>_decompress_public_key(out = a0, public = a1, scratch = a2)`,
the numbers and the constants by calls where `call`. -/
def decompressFn (call : Bool := true) : Prog isa :=
  .seq (dsetup c call) <|
  .seq (fprog c.FP (rhsOps c)) <|
  .seq (pow (sqrtP c) c.FP) <|
  .seq (fprog c.FP (rootOps c)) <|
  dfin c call

end Cfg

end VG.Impl.EcKey.Compressed.RISCV64
