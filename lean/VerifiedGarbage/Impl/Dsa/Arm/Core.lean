module

public import VerifiedGarbage.Impl.Dsa.Arm.Layout
public import VerifiedGarbage.Impl.Dsa.Arm.Arith
public import VerifiedGarbage.Impl.Dsa.Arm.Bytes

/-! # DSA arithmetic composition on 32-bit ARM

These internal programs run after public domain checks. All secret operands
are processed regardless of the accumulated validity mask. Intermediate
values use big-endian buffers outside the reused Montgomery context.
-/

@[expose] public section

/-! The validation's functions' wrapper (`Validate.lean`), here so that the operations below share
their loads and stores by it too. -/
namespace VG.Impl.Dsa.Arm.Validate
open VG VG.Arm VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic VG.Impl.Dsa.Layout

/-- `body` as the function `nm`, entered with the working space's base in `r0` (a call changes `r12`),
which `body` keeps in `r12` and returns with, with the return address in `lr`: code that every caller of
the same operands shares, which writes neither. -/
def viaR0 (nm : String) (body : Prog isa) : Prog isa :=
  .seq (.block [.mov .r0 (.reg .r12)]) (.call nm (.seq (.block [.mov .r12 (.reg .r0)]) body))

/-- A pointer's part of a function's name. -/
def ptrTag : Pointer → String
  | .input f => toString f.offset
  | .local o => "l" ++ toString o
  | .signatureS => "s"

end VG.Impl.Dsa.Arm.Validate

namespace VG.Impl.Dsa.Arm.Core
open VG VG.Arm VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic
open VG.Impl.Dsa.Layout

variable (umaal : Bool)

def sequence (ps : List (Prog isa)) : Prog isa := ps.foldr .seq (.block [])

/-- `r11` = the operand's address. -/
def pointer : Pointer → List Instr
  | .input f => [.ldr .r11 .r12 (Layout.field f)]
  | .local offset => ptr .r11 offset
  | .signatureS => [.ldr .r11 .r12 (Layout.field .signature), .ldr .r4 .r12 (Layout.field .qLen),
      .dp .add .r11 .r11 (.reg .r4)]

def load (n len dst : Nat) (p : Pointer) : Prog isa :=
  .seq (.block (pointer p)) (loadComponent len n dst)

/-- `load`, as a function that every operation of the same operands calls. -/
def loadV (n len dst : Nat) (p : Pointer) : Prog isa :=
  Validate.viaR0 ("vg_dsa_load_" ++ toString n ++ "_" ++ toString len ++ "_" ++ toString dst ++ "_" ++
    Validate.ptrTag p) (load n len dst p)

/-- Nonmultiplicative operations need the modulus and inverse, but no R². -/
def setup (len : Nat) (modulus : Field) : Prog isa :=
  .seq (load ((len + 7) / 8) len (modS ((len + 7) / 8)) (.input modulus)) (Context.light ((len + 7) / 8))

/-- Internal results are not masked until the final signature output. -/
def store (len output : Nat) : Prog isa :=
  .seq (.block (pointer (.local output) ++ allOnes ++ [.mov .r3 (.reg .r4)]))
    (storeComponent len (resS ((len + 7) / 8)))

/-- `store`, as a function that every operation of the same result calls. -/
def storeV (len output : Nat) : Prog isa :=
  Validate.viaR0 ("vg_dsa_store_" ++ toString len ++ "_" ++ toString output) (store len output)

/-- `loadV` where `shared`, else `load` inline. -/
def loadC (shared : Bool) (n len dst : Nat) (p : Pointer) : Prog isa :=
  if shared then loadV n len dst p else load n len dst p

/-- `storeV` where `shared`, else `store` inline. -/
def storeC (shared : Bool) (len output : Nat) : Prog isa :=
  if shared then storeV len output else store len output

/-- Whether `power` and `productMod` of a `len`-byte value load and store it by calls: all but
the 1024-bit p's (`n = 16`), whose verification measured slower with them. -/
def sharesLoads (len : Nat) : Bool := decide ((len + 7) / 8 ≠ 16)

/-- The modulus, the base and the exponent, then a call of
`vg_dsa_pow_{n}_{e}` (`Pow.lean`), which sets up their context itself. The loads and store are
calls but at `n = 16` (`sharesLoads`). -/
def power (len expLen : Nat) (modulus : Field) (a e : Pointer) (output : Nat) : Prog isa :=
  let n := (len + 7) / 8
  let sh := sharesLoads len
  .seq (loadC sh n len (modS n) (.input modulus))
  (.seq (.seq (loadC sh n len (baseS n) a) (loadC sh n expLen (expS n) e))
  (.seq (Pow.call umaal n ((expLen + 3) / 4)) (storeC sh len output)))

/-- The exponents' words in `vg_dsa_pow2_{n}_{e}`: the most of any width's (`q_len ≤ 32`), but no
more than a value's `2 n`. -/
def expWords2 (n : Nat) : Nat := min 8 (2 * n)

/-- What `powers2` runs before its call: the table and `R mod m`, by a call of `vg_dsa_table2_{n}`
(`Pow.callT`), and the exponents shifted to the top of their `expWords2 n` words. -/
def powersPre (n w : Nat) : Prog isa :=
  .seq (Pow.callT umaal n) (preShift2 n (expWords2 n) (16 * (expWords2 n - w)))

/-- `[slot 9] = [slot 8]^E · [slot 28]^E2 mod m` for the exponents of `w` words in slots 11 and 29
(`w ≤ expWords2 n`): the table and `R mod m`, then the exponents shifted to the top of their words and the
`16 w` windows that hold them, by a call that every width shares. -/
def powers2 (n w : Nat) : Prog isa :=
  .seq (powersPre umaal n w) (Pow.call2 umaal n (expWords2 n) (16 * w))

/-- The widths `(p_len, q_len)` the functions are generated for (`Generate.widths`). -/
def widths : List (Nat × Nat) := [(128, 20), (256, 28), (256, 32), (384, 32), (256, 20)]

/-- Whether more than one generated width has p's `n = ⌈p_len / 8⌉`: only then do they share the
windows of a product of two powers, `vg_dsa_pow2_{n}_{e}`, by a call (`powers2`); a single width
keeps them inline (`exponentiate2`), which a call and the exponents' pre-shift would only make
larger. Chosen when the code is generated, from the widths. -/
def sharesPow2 (len : Nat) : Bool :=
  decide (1 < (widths.filter fun w => (w.1 + 7) / 8 = (len + 7) / 8).length)

/-- `[slot 9] = [slot 8]^E · [slot 28]^E2 mod m` for the exponents of `w` words in slots 11 and 29,
by `vg_dsa_pow2_{n}_{e}` where other widths share it (`sharesPow2`), else inline. -/
def powers (len n w : Nat) : Prog isa :=
  if sharesPow2 len then powers2 umaal n w else exponentiate2 umaal n w

/-- The product of two powers, `a^e · a2^e2`, in one pass over both exponents
(`powers`): the second base and exponent, the modulus and the first
base and exponent, then the context, set up here, and the product. Its loads
and store are calls where the windows are (`sharesPow2`), and inline where the
windows are inline too, whose loop measured slower after them. -/
def power2 (len expLen : Nat) (modulus : Field) (a e a2 e2 : Pointer) (output : Nat) : Prog isa :=
  let n := (len + 7) / 8
  let sh := sharesPow2 len
  .seq (loadC sh n len (base2S n) a2) <| .seq (loadC sh n expLen (exp2S n) e2) <|
  .seq (loadC sh n len (modS n) (.input modulus))
  (.seq (.seq (loadC sh n len (baseS n) a) (loadC sh n expLen (expS n) e))
  (.seq (.seq (Context.call umaal n) (powers umaal len n ((expLen + 3) / 4))) (storeC sh len output)))

/-- As `power`, calling `vg_dsa_mulmod_{n}` (`Arith.lean`). -/
def productMod (len : Nat) (modulus : Field) (a b : Pointer) (output : Nat) : Prog isa :=
  let n := (len + 7) / 8
  let sh := sharesLoads len
  .seq (loadC sh n len (modS n) (.input modulus))
  (.seq (.seq (loadC sh n len (baseS n) a) (loadC sh n len (expS n) b))
  (.seq (Arith.mulCall umaal n) (storeC sh len output)))

def product (len : Nat) (a b : Pointer) (output : Nat) : Prog isa :=
  productMod umaal len .q a b output

def sum (len : Nat) (a b : Pointer) (output : Nat) : Prog isa :=
  let n := (len + 7) / 8
  .seq (setup len .q)
  (.seq (.seq (load n len (baseS n) a) (load n len (expS n) b))
  (.seq (ordinaryAdd n) (store len output)))

/-- The byte count of a reduction: an immediate, or a saved public length. -/
inductive Count where
  | imm (len : Nat)
  | field (f : Field)
  deriving DecidableEq, Repr

/-- `lr = r11 + count`. -/
def countEnd : Count → List Instr
  | .imm len => [.movw .lr (BitVec.ofNat 16 len), .dp .add .lr .lr (.reg .r11)]
  | .field f => [.ldr .lr .r12 (Layout.field f), .dp .add .lr .lr (.reg .r11)]

/-- Reduce `count` bytes at `input` modulo q, by a call of `vg_dsa_reduce_{n}`. -/
def reduce (qLen : Nat) (count : Count) (input : Pointer) (output : Nat) : Prog isa :=
  let n := (qLen + 7) / 8
  .seq (loadV n qLen (modS n) (.input .q))
  (.seq (.block (pointer input ++ countEnd count))
  (.seq (Arith.reduceCall n) (storeV qLen output)))

/-- The digest prefix the shape check saved. -/
def digestPrefix : Count := .field .digestPrefixLen

/-- Compute r and s, retaining all range/key checks in the caller's mask. -/
def signStart (pLen qLen : Nat) : Prog isa := sequence [
  power umaal pLen qLen .p (.input .g) (.input .nonce) t,
  reduce qLen (.imm pLen) (.local t) r,
  power umaal qLen qLen .q (.input .nonce) (.local qMinusTwo) inverse]

def signFinish (qLen : Nat) : Prog isa := sequence [
  product umaal qLen (.input .x) (.local r) u,
  reduce qLen digestPrefix (.input .digest) z,
  sum qLen (.local z) (.local u) v,
  product umaal qLen (.local inverse) (.local v) s]

def sign (pLen qLen : Nat) : Prog isa :=
  .seq (signStart umaal pLen qLen) (signFinish umaal qLen)

/-- Verification's scalars, modulo q. -/
def verifyScalars (qLen : Nat) : Prog isa := sequence [
  power umaal qLen qLen .q .signatureS (.local qMinusTwo) inverse,
  reduce qLen digestPrefix (.input .digest) z,
  product umaal qLen (.local z) (.local inverse) u,
  product umaal qLen (.input .signature) (.local inverse) v]

/-- `g^u₁ y^u₂ mod p`, as one product of two powers, then modulo q. -/
def verifyPowers (pLen qLen : Nat) : Prog isa := sequence [
  power2 umaal pLen qLen .p (.input .g) (.local u) (.input .y) (.local v) t,
  reduce qLen (.imm pLen) (.local t) u]

def verify (pLen qLen : Nat) : Prog isa :=
  .seq (verifyScalars umaal qLen) (verifyPowers umaal pLen qLen)

end VG.Impl.Dsa.Arm.Core
