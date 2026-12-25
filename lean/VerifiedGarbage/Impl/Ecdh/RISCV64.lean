module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64
public import VerifiedGarbage.Impl.Words.RISCV64.Word64
public import VerifiedGarbage.Impl.Rsa.RISCV64.InvBatch

/-!
# The check of a public point on RISC-V

`vg_<curve>_check_point(ws)` (`Proof/Weierstrass/CheckPointContract.lean`), for a
curve of `n` 64-bit words, on the layout of `Impl/Ecdsa/RISCV64.lean`:

1. `s0` and `ra` saved in slot 2 (the function's own working space), and
   the working space's base to `s0`;
2. the masks of `x < p` and `y < p` into the flag (`ltMask`: `x - p` word
   by word with borrows, whose last borrow is set if and only if `x < p`);
3. `x R mod p` and `y R mod p`, by multiplications by `R² mod p`, and
   `y² - (x³ + a x + b)` in Montgomery's form (`curveOps`), whose mask of
   being zero (`zeroMask`) goes into the flag;
4. the point the scalar multiplication takes: the public point's
   coordinates in Montgomery's form if the flag is set, else `G`'s, by the
   flag as a mask;
5. `ra` and `s0` restored.

Every address is `s0` plus a constant, and the only branches are in the
field functions, on their pointers: the function is constant time.

`vg_ecdh_<curve>(out, d, peer, scratch)` and
`vg_ec_<curve>_public_key(out, d, scratch)` share their pieces (`ecdhFn`,
`publicKeyFn`):

1. `s0`–`s3` and `ra` saved in the working space's first 40 bytes, its
   base to `s0` and `s3` and `out` to `s2` (after each call, `s0` is set
   from `s3` again: the callees restore `s0` from memory, which the taint
   analysis takes for a secret, and write neither `s2` nor `s3`);
2. `d` read big-endian into `K`'s slot (`loadLen`: a doubleword at a time,
   a byte at a time, as the arguments' alignment is not known, after the
   bytes of a top word of fewer than eight), the
   constants stored (`setConst`, from immediates);
3. for ECDH, the peer's `x` and `y` read into the check's slots, the flag set
   to the mask of the peer's first byte being `04`, and the check of the
   point called (its point, or `G`, to `R`'s first two slots); for the public
   key, the flag set and `G` copied there;
4. the masks of `d < n` and `d ≠ 0` anded into the flag, then `R = [d]P` by a
   call of `vg_<curve>_mul`, `Z^(p-2)` by a call of `vg_<curve>_inv_mod_p`
   (`chainCall`, which keeps `ra` among `mul`'s saves), `x = X Z^(p-2)`
   (and `y`) out of Montgomery's form, and the mask of `Z ≠ 0` into the flag;
5. `x` (and `y`) stored big-endian to `out` under the flag's mask
   (`storeLen`), the flag's low bit returned, the registers restored.

Everything is computed whatever the flag: only the pointers may affect
timing.
-/

@[expose] public section

namespace VG.Impl.Ecdh.RISCV64

open VG.RISCV64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdsa.RISCV64

/-! Slots of the check (`Proof/Weierstrass/CheckPointContract.lean`). -/
def CX := 33
def CXM := 34
def CYM := 35
def CY := 36
def W0 := 37
def CPX := 38
def R2P := 39
def BP := 40
def W1 := 41
def W2 := 42
def CPY := 43
def FLAG := 44

/-- The first of the nine slots of a power's table (`chainPow`), past those
of `vg_p256_mul`'s saves (`mulSave`, slot 45). -/
def TB := 46

/-- Word `j` of `[a] - [m]` with the borrow in `t5` (into and out of it),
through `t3`, `t4`, `t6` and `a4`. -/
def ltWord (a m : Nat) : List Instr :=
  ldAt .t3 wb a ++ ldAt .t4 wb m ++
    [.sltu .t6 .t3 .t4, .sub .t3 .t3 .t4, .sltu .a4 .t3 .t5, .sub .t3 .t3 .t5, .add .t5 .t6 .a4]

/-- The words of `[a] - [m]`, `k` of them, the borrow in `t5`. -/
def ltWords : Nat → Nat → Nat → List Instr
  | 0, _, _ => []
  | k + 1, a, m => ltWord a m ++ ltWords k (a + 8) (m + 8)

/-- The mask `a7` of `[a] < [m]` (all ones if it is), `n` words: the borrow out
of `[a] - [m]`, negated. -/
def ltMask (n a m : Nat) : List Instr :=
  [.li .t5 0] ++ ltWords n a m ++ [.li .t6 0, .sub .a7 .t6 .t5]

/-- The words of `[a]` or'ed into `t3`, through `t4`. -/
def orWords : Nat → Nat → List Instr
  | 0, _ => []
  | k + 1, a => ldAt .t4 wb a ++ [.logic .or .t3 .t3 .t4] ++ orWords k (a + 8)

/-- The mask `a7` of `[a] = 0` (all ones if it is), `n` words: the words
or'ed, the top bit of `x | -x` (set iff `x ≠ 0`), less one. -/
def zeroMask (n a : Nat) : List Instr :=
  [.li .t3 0] ++ orWords n a ++
    [.li .t4 0, .sub .t4 .t4 .t3, .logic .or .t4 .t4 .t3, .shift .srl .d .t4 .t4 63, .addi .a7 .t4 (-1)]

namespace Cfg

variable (c : Cfg)

/-- The flag `&=` the mask `a7`, through `t0`. -/
def andFlag : List Instr :=
  ldAt .t0 wb (c.sl FLAG) ++ [.logic .and .t0 .t0 .a7] ++ sdAt .t0 wb (c.sl FLAG)

/-- `y² - (x³ + a x + b)`, from `x R` and `y R`, to `W1`. -/
def curveOps : List FOp :=
  [.mul (c.sl W0) (c.sl CYM) (c.sl CYM), .mul (c.sl W1) (c.sl CXM) (c.sl CXM),
    .mul (c.sl W2) (c.sl W1) (c.sl CXM), .mul (c.sl W1) (c.sl AP) (c.sl CXM),
    .add (c.sl CPX) (c.sl W2) (c.sl W1), .add (c.sl W2) (c.sl CPX) (c.sl BP),
    .sub (c.sl W1) (c.sl W0) (c.sl W2)]

/-- Where `vg_<curve>_check_point` keeps `s0` and `ra`: slot 2. -/
def checkSave : Nat := c.sl TMP

/-- `vg_<curve>_check_point(ws = a0)`. -/
def checkFn : Prog isa :=
  .seq (.block [.store .d .s0 .a0 (checkSave c), .store .d .ra .a0 (checkSave c + 8), .addi .s0 .a0 0]) <|
  .seq (.block (ltMask c.n (c.sl CX) (c.sl MP) ++ andFlag c ++ ltMask c.n (c.sl CY) (c.sl MP) ++ andFlag c)) <|
  .seq (mulCall c.FP (c.sl CXM) (c.sl CX) (c.sl R2P)) <|
  .seq (mulCall c.FP (c.sl CYM) (c.sl CY) (c.sl R2P)) <|
  .seq (fprog c.FP (curveOps c)) <|
  .block (zeroMask c.n (c.sl W1) ++ andFlag c ++ ldAt .a7 wb (c.sl FLAG) ++
    sel c.n (c.sl CPX) (c.sl GX) (c.sl CXM) ++ sel c.n (c.sl CPY) (c.sl GY) (c.sl CYM) ++
    [.load .d .ra .s0 (checkSave c + 8), .load .d .s0 .s0 (checkSave c)])

end Cfg

/-! ## Numbers as bytes, and constants -/

/-- `[o] = ` the `n`-word big-endian number at `p + off` (`8 n` bytes), a
doubleword at a time through `t0` and `t1`, from its most significant. -/
def loadNum : Nat → Nat → Reg → Nat → List Instr
  | 0, _, _, _ => []
  | k + 1, o, p, off =>
    Impl.Words.RISCV64.loadBE64 .t0 .t1 p off ++ sdAt .t0 wb (o + 8 * k) ++ loadNum k o p (off + 8)

/-- The `n`-word number at `a` under the mask `a7`, to `q + off` big-endian,
through `t0` and `t1`, from its most significant word. -/
def storeNum : Nat → Nat → Reg → Nat → List Instr
  | 0, _, _, _ => []
  | k + 1, a, q, off =>
    ldAt .t0 wb (a + 8 * k) ++ [.logic .and .t0 .t0 .a7] ++ Impl.Words.RISCV64.storeBE 8 .t0 .t1 q off ++
      storeNum k a q (off + 8)

/-- `t0 := 256^k t0 +` the `k`-byte big-endian number at `p + off`, a byte
at a time through `t1`. -/
def loadBytesBE : Nat → Reg → Nat → List Instr
  | 0, _, _ => []
  | k + 1, p, off =>
    [.shift .sll .d .t0 .t0 8, .load .b .t1 p off, .logic .or .t0 .t0 .t1] ++ loadBytesBE k p (off + 1)

/-- `[o] = ` the `len`-byte big-endian number at `p + off`, in `⌈len / 8⌉`
words: the `len % 8` bytes of its top word, if any, a byte at a time
(`loadBytesBE`), then its whole words (`loadNum`). -/
def loadLen (len o : Nat) (p : Reg) (off : Nat) : List Instr :=
  (if len % 8 = 0 then [] else
    [.li .t0 0] ++ loadBytesBE (len % 8) p off ++ sdAt .t0 wb (o + 8 * (len / 8))) ++
  loadNum (len / 8) o p (off + len % 8)

/-- The `⌈len / 8⌉`-word number at `a` under the mask `a7`, to `q + off` in
`len` bytes big-endian: the `len % 8` low bytes of its top word, if any,
then its whole words (`storeNum`). -/
def storeLen (len a : Nat) (q : Reg) (off : Nat) : List Instr :=
  (if len % 8 = 0 then [] else
    ldAt .t0 wb (a + 8 * (len / 8)) ++ [.logic .and .t0 .t0 .a7] ++
      Impl.Words.RISCV64.storeBE (len % 8) .t0 .t1 q off) ++
  storeNum (len / 8) a q (off + len % 8)

/-- `[o] = x mod 2^(64 n)`, `n` words, from immediates through `t0` and `t1`. -/
def setConst : Nat → Nat → Nat → List Instr
  | 0, _, _ => []
  | k + 1, o, x =>
    Impl.Words.RISCV64.li64 .t0 .t1 (BitVec.ofNat 64 x) ++ sdAt .t0 wb o ++ setConst k (o + 8) (x >>> 64)

/-! ## Inversion by divsteps

`[acc] = [base]^(m - 2)` modulo a prime `m` of `n` words, the inverse in
Montgomery's form of `[base]` (zero for zero), as `chainCall`'s power computes
it, but by the batched divsteps of RSA's key operations
(`Impl/Rsa/RISCV64/InvBatch.lean`, `vg_rsa_inverse_divsteps`, by
`callDivsteps`), in the working space past slot 45 (`sv`, where the power keeps
`ra`):

* the key operations' working space at `B = base + sv - 208`, so that
  `callDivsteps` keeps `ra` at `B + 208 = sv` and their arrays of `n + 2`
  words begin at `sv + 48`, the chain's table (`dvArr`). Their header below
  the arrays is the caller's slots, which they neither read nor write;
* `x mod m` into array 0, by a multiplication of `x` (`n` words from `base`,
  below `2^(64 n)`) by `R mod m`, which it stores in array 13, as
  `chainCall`'s table has it, so that it reads nothing of its caller's but `x`;
  `s7`–`s11`, which the key operations change or use, kept in array 14; `m`
  into array 8; `s8 = 2 n` digits of 32 bits, `s9 = n` words, `s10` the
  arrays' stride, `s11 = B`;
* the divsteps leave `a < m` in array 6 with `a 2^(5 (3 n + 2)) x ≡ gcd(m, x)`;
  `acc = a C / R` by one multiplication, for `C = 2^(5 (3 n + 2)) R³ mod m`
  (array 10), or `0` if `x = 0`, so that `acc ≡ R² / x`. `s0` is set again
  from `s11` after the divsteps, which keep it in memory meanwhile. -/

/-- Where `B` is, from the working space's base. -/
def dvB (sv : Nat) : Nat := sv - 208

/-- Where array `j` of the key operations is, from the working space's base,
for numbers of `n` words. -/
def dvArr (n sv j : Nat) : Nat := dvB sv + 256 + 8 * (n + 2) * j

/-- The registers the key operations change or use, kept in array 14. -/
def dvKept : List Reg := [.s7, .s8, .s9, .s10, .s11]

/-- The end's constant: `2^(5 (3 n + 2)) R³ mod m`. -/
def dvC (n m : Nat) : Nat := 2 ^ (5 * (3 * n + 2)) * (2 ^ (64 * n)) ^ 3 % m

/-- `R mod m`, for numbers of `n` words. -/
def dvR (n m : Nat) : Nat := 2 ^ (64 * n) % m

/-- `dvKept` to array 14. -/
def dvSave (n sv : Nat) : List Instr :=
  (List.range 5).flatMap fun i => sdAt (dvKept.getD i .s7) wb (dvArr n sv 14 + 8 * i)

/-- And back. -/
def dvRestore (n sv : Nat) : List Instr :=
  (List.range 5).flatMap fun i => ldAt (dvKept.getD i .s7) wb (dvArr n sv 14 + 8 * i)

/-- Before the divsteps, `x mod m` in array 0: `ra` back, the registers
kept, `m`, `C` (or `0` for `x mod m = 0`, by the mask of `zeroMask` and `0`
in array 12), and the key operations' registers. -/
def dvSetup (n m sv : Nat) : List Instr :=
  ldAt .ra wb sv ++ dvSave n sv ++ setConst n (dvArr n sv 8) m ++
    setConst n (dvArr n sv 10) (dvC n m) ++ setConst n (dvArr n sv 12) 0 ++ zeroMask n (dvArr n sv 0) ++
    sel n (dvArr n sv 10) (dvArr n sv 10) (dvArr n sv 12) ++
    [.addi .s11 wb (dvB sv), .li .s9 n, .li .s10 (8 * (n + 2)), .li .s8 (2 * n)]

/-- After them: `s0` from `s11`, and the registers back. -/
def dvEnd (n sv : Nat) : List Instr := .addi wb .s11 (-(dvB sv : Int)) :: dvRestore n sv

/-- The inversion's code: `x mod m` (by `R mod m`, in array 13), the divsteps,
and `[acc] = a C / R`; `ra` kept at `sv` around the multiplications
(`callDivsteps` keeps it there around its call). -/
def divInvFn (P : ChainCfg) (F : Field) (m sv : Nat) : Prog isa :=
  .seq (.block (sdAt .ra wb sv ++ setConst P.M.n (dvArr P.M.n sv 13) (dvR P.M.n m))) <|
  .seq (mulCall F (dvArr P.M.n sv 0) P.base (dvArr P.M.n sv 13)) <|
  .seq (.block (dvSetup P.M.n m sv)) <|
  .seq (Impl.Rsa.RISCV64.InvBatch.callDivsteps 208) <|
  .seq (.block (dvEnd P.M.n sv ++ sdAt .ra wb sv)) <|
  .seq (mulCall F P.acc (dvArr P.M.n sv 6) (dvArr P.M.n sv 10)) (.block (ldAt .ra wb sv))

/-- A call of `name`, whose code is `divInvFn`. -/
def divInvCall (name : String) (P : ChainCfg) (F : Field) (m sv : Nat) : Prog isa :=
  .call name (divInvFn P F m sv)

/-! ## Inversion by divsteps, of wider numbers

For numbers of more than six words (P-521's nine), the key operations'
arrays of `n + 2` words reach past where `s0` reaches (offsets below 4095)
if they begin at the chain's table, as `divInvFn`'s do. `divInvWideFn` puts
them from the word after `ra`'s (`dwArr`, `B = sv + 8 - 256`, so that
`callDivsteps` keeps `ra` at `B + 248 = sv`), and uses only the arrays that
end below 4095 itself: `R mod m` and then `C` in array 1, `0` in array 2,
`x mod m` in array 0, `m` in array 8 and the result in array 6. The
registers the key operations change or use, `s7`–`s11`, it keeps in `a0`–`a3`
and `a6`, which the key operations keep; and it sets `C` (or `0`, for
`x mod m = 0`) after them, from array 0, which they keep. -/

/-- The key operations' base `B`, from the working space's base. -/
def dwB (sv : Nat) : Nat := sv + 8 - 256

/-- Where array `j` of the key operations is, for numbers of `n` words. -/
def dwArr (n sv j : Nat) : Nat := sv + 8 + 8 * (n + 2) * j

/-- `rd = rs + v`, for `v < 4095`: in two steps from 2048 on. -/
def addImm (rd rs : Reg) (v : Nat) : List Instr :=
  if v < 2048 then [.addi rd rs v] else [.addi rd rs 2047, .addi rd rd ((v - 2047 : Nat) : Int)]

/-- `rd = rs - v`, for `v ≤ 4096`: in two steps past 2048. -/
def subImm (rd rs : Reg) (v : Nat) : List Instr :=
  if v ≤ 2048 then [.addi rd rs (-(v : Int))] else
    [.addi rd rs (-((2048 : Nat) : Int)), .addi rd rd (-((v - 2048 : Nat) : Int))]

/-- `s7`–`s11` to `a0`–`a3` and `a6`. -/
def dwSave : List Instr :=
  [.addi .a0 .s7 0, .addi .a1 .s8 0, .addi .a2 .s9 0, .addi .a3 .s10 0, .addi .a6 .s11 0]

/-- And back. -/
def dwRestore : List Instr :=
  [.addi .s7 .a0 0, .addi .s8 .a1 0, .addi .s9 .a2 0, .addi .s10 .a3 0, .addi .s11 .a6 0]

/-- Before the divsteps, `x mod m` in array 0: `ra` back, the registers kept, `m`, and the key
operations' registers. -/
def dwSetup (n m sv : Nat) : List Instr :=
  ldAt .ra wb sv ++ dwSave ++ setConst n (dwArr n sv 8) m ++ addImm .s11 wb (dwB sv) ++
    [.li .s9 n, .li .s10 (8 * (n + 2)), .li .s8 (2 * n)]

/-- After them: `s0` from `s11`, the registers back, and `C` (or `0` for `x mod m = 0`, by the mask
of `zeroMask` and `0` in array 2) in array 1. -/
def dwEnd (n m sv : Nat) : List Instr :=
  subImm wb .s11 (dwB sv) ++ dwRestore ++ setConst n (dwArr n sv 1) (dvC n m) ++
    setConst n (dwArr n sv 2) 0 ++ zeroMask n (dwArr n sv 0) ++ sel n (dwArr n sv 1) (dwArr n sv 1) (dwArr n sv 2)

/-- The inversion's code for wider numbers: `x mod m` (by `R mod m`, in array 1), the divsteps, and
`[acc] = a C / R`; `ra` kept at `sv` around the multiplications. -/
def divInvWideFn (P : ChainCfg) (F : Field) (m sv : Nat) : Prog isa :=
  .seq (.block (sdAt .ra wb sv ++ setConst P.M.n (dwArr P.M.n sv 1) (dvR P.M.n m))) <|
  .seq (mulCall F (dwArr P.M.n sv 0) P.base (dwArr P.M.n sv 1)) <|
  .seq (.block (dwSetup P.M.n m sv)) <|
  .seq (Impl.Rsa.RISCV64.InvBatch.callDivsteps 248) <|
  .seq (.block (dwEnd P.M.n m sv ++ sdAt .ra wb sv)) <|
  .seq (mulCall F P.acc (dwArr P.M.n sv 6) (dwArr P.M.n sv 1)) (.block (ldAt .ra wb sv))

/-- The inversion by divsteps for numbers of `P`'s words: `divInvFn` for up to six, else
`divInvWideFn`, as a call of `name`. -/
def divInvSel (name : String) (P : ChainCfg) (F : Field) (m sv : Nat) : Prog isa :=
  if P.M.n ≤ 6 then divInvCall name P F m sv else .call name (divInvWideFn P F m sv)

/-- The mask `a7` of the byte at `[q]` being `04`, through `t0`: all ones iff
`byte ^ 4 = 0`, the top bit of `(byte ^ 4) - 1`, negated. -/
def leadMask (q : Reg) : List Instr :=
  [.load .b .t0 q 0, .logicImm .xor .t0 .t0 4, .addi .t0 .t0 (-1), .shift .srl .d .t0 .t0 63, .li .t1 0,
    .sub .a7 .t1 .t0]

/-- Slots ECDH and the public key add: `n`, `p - 2`, the result's
coordinates. -/
def MN := 1
def EXPP := 12
def XM := 17
def XO := 18
def YM := 19
def YO := 20

namespace Cfg

variable (c : Cfg)

/-- `x R mod p`. -/
def mont (x : Nat) : Nat := x * 2 ^ (64 * c.n) % c.C.p

/-- The constants: slots and values. -/
def consts : List (Nat × Nat) :=
  [(MP, c.C.p), (MN, c.C.n), (ZERO, 0), (ONE, 1), (ONEP, mont c 1), (AP, mont c c.C.a),
    (B3P, mont c (3 * c.C.b)), (GX, mont c c.C.gx), (GY, mont c c.C.gy), (EXPP, c.C.p - 2),
    (R2P, 2 ^ (64 * c.n) * 2 ^ (64 * c.n) % c.C.p), (BP, mont c c.C.b)]

def constCode : List Instr := (consts c).flatMap fun (i, x) => setConst c.n (c.sl i) x

/-- The function of `constCode`, `vg_<curve>_consts`, on the working space in
`s0`. -/
def constsName : String := s!"vg_{c.FP.S.curve}_consts"

/-- The constants: where `call`, by a call of their function (`constsName`),
which ECDH, the public key and decompression share; else in place. -/
def constsP (call : Bool) : Prog isa :=
  bif call then .call (constsName c) (.block (constCode c)) else .block (constCode c)

/-- The saves, at `[a]`, and `out` (`a0`) to `s2`, the working space to `s0`
and `s3`. -/
def saveCode (a : Reg) : List Instr :=
  [.store .d .s0 a 0, .store .d .s1 a 8, .store .d .s2 a 16, .store .d .ra a 24, .store .d .s3 a 32,
    .addi .s0 a 0, .addi .s3 a 0, .addi .s2 .a0 0]

/-- The registers restored. -/
def restoreCode : List Instr :=
  [.load .d .ra .s0 24, .load .d .s2 .s0 16, .load .d .s1 .s0 8, .load .d .s3 .s0 32, .load .d .s0 .s0 0]

/-- The number at slot `i` in `[1, n-1]`: the flag `&=` the masks of `x < n` and `x ≠ 0`. -/
def rangeOf (i : Nat) : List Instr :=
  ltMask c.n (c.sl i) (c.sl MN) ++ andFlag c ++ zeroMask c.n (c.sl i) ++ [.logicImm .xor .a7 .a7 (-1)] ++
    andFlag c

/-- `d` in `[1, n-1]`. -/
def rangeCode : List Instr := rangeOf c K

/-- The power `Z^(p-2)`, into `ACC`, by the chain of `p - 2` (its table
from slot `TB`). -/
def chainP : ChainCfg := ChainCfg.ofExp c.MP' (c.sl ACC) (c.sl RZ) (c.sl TB) (c.C.p - 2)

/-- A call of `f`, whose code is `body`, on the working space, then `s0`
from `s3`: the callees restore `s0` from memory, which the taint analysis
takes for a secret, and write no `s3`. -/
def wsCall (f : String) (body : Prog isa) : Prog isa :=
  .seq (.seq (.block [.addi .a0 wb 0]) (.call f body)) (.block [.addi wb .s3 0])

/-- `[o] = [a] Z^(p-2)` out of Montgomery's form, through `t`. -/
def affineCoord (t o a : Nat) : Prog isa :=
  .seq (mulCall c.FP (c.sl t) (c.sl a) (c.sl ACC)) (mulCall c.FP (c.sl o) (c.sl t) (c.sl ONE))

/-- Where `vg_<curve>_inv_mod_p` (`chainCall`) keeps `ra`: the first of
`vg_<curve>_mul`'s saves, which nothing reads while the power runs. -/
def invSave : Nat := c.mulSave

/-- `Z^(p-2)`, by a call of `vg_<curve>_inv_mod_p`: by divsteps (`divInvCall`)
if the curve says so (`divInv`), else the chain of `p - 2`. -/
def invP : Prog isa :=
  if c.divInv then divInvSel (c.FP.S.fn "inv") (chainP c) c.FP c.C.p (invSave c)
  else chainCall (c.FP.S.fn "inv") (chainP c) (c.sl ONEP) c.FP (invSave c) c.invLoops

/-- What follows the point's setup: the range of `d`, `R = [d]P` (`mul`, its
code `mulCode`), `Z^(p-2)` (`invP`), and `x`. -/
def tail (mulName : String) (mulCode : Prog isa) : Prog isa :=
  .seq (.block (rangeCode c)) <|
  .seq (wsCall mulName mulCode) <|
  .seq (invP c) (affineCoord c XM XO RX)

/-- The flag `&=` the mask of `Z ≠ 0`, and the flag to `a7`. -/
def zCode : List Instr :=
  zeroMask c.n (c.sl RZ) ++ [.logicImm .xor .a7 .a7 (-1)] ++ andFlag c ++ ldAt .a7 wb (c.sl FLAG)

/-- The flag's low bit to `a0`, and the registers restored. -/
def retCode : List Instr := ldAt .a0 wb (c.sl FLAG) ++ [.logicImm .and .a0 .a0 1] ++ restoreCode

/-- `04 ‖ x ‖ y` (or zeros, by the mask `a7`) to `out` (in `s2`), from the
slots `xo` and `yo`, the flag's low bit returned and the registers
restored. -/
def pointOut (xo yo : Nat) : List Instr :=
  [.li .t0 4, .logic .and .t0 .t0 .a7, .store .b .t0 .s2 0] ++ storeLen c.C.len (c.sl xo) .s2 1 ++
    storeLen c.C.len (c.sl yo) .s2 (1 + c.C.len) ++ retCode c

/-- `vg_ecdh_<curve>(out = a0, d = a1, peer = a2, scratch = a3)`, the
constants by `constsP c call`. -/
def ecdhFn (checkName mulName : String) (checkCode mulCode : Prog isa) (call : Bool := true) : Prog isa :=
  .seq (.block (saveCode .a3 ++ loadLen c.C.len (c.sl K) .a1 0 ++ loadLen c.C.len (c.sl CX) .a2 1 ++
    loadLen c.C.len (c.sl CY) .a2 (1 + c.C.len) ++ leadMask .a2 ++ sdAt .a7 wb (c.sl FLAG))) <|
  .seq (constsP c call) <|
  .seq (wsCall checkName checkCode) <|
  .seq (.block (copy c.n (c.sl RX) (c.sl CPX) ++ copy c.n (c.sl RY) (c.sl CPY))) <|
  .seq (tail c mulName mulCode) <|
  .block (zCode c ++ storeLen c.C.len (c.sl XO) .s2 0 ++ retCode c)

/-- `vg_ec_<curve>_public_key(out = a0, d = a1, scratch = a2)`, the
constants by `constsP c call`. -/
def publicKeyFn (mulName : String) (mulCode : Prog isa) (call : Bool := true) : Prog isa :=
  .seq (.seq (.block (saveCode .a2 ++ loadLen c.C.len (c.sl K) .a1 0 ++
    [.li .t0 0, .addi .t0 .t0 (-1)] ++ sdAt .t0 wb (c.sl FLAG)))
    (.seq (constsP c call) (.block (copy c.n (c.sl RX) (c.sl GX) ++ copy c.n (c.sl RY) (c.sl GY))))) <|
  .seq (tail c mulName mulCode) <|
  .seq (affineCoord c YM YO RY) <|
  .block (zCode c ++ pointOut c XO YO)

end Cfg

end VG.Impl.Ecdh.RISCV64
