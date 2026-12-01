module

public import VerifiedGarbage.Impl.Mont.AArch64.P256Square
public import VerifiedGarbage.Impl.Mont.AArch64.RegMod
public import VerifiedGarbage.Impl.Weierstrass.AArch64.Mont
public import VerifiedGarbage.Impl.Weierstrass.AArch64.P521
public import VerifiedGarbage.Impl.Weierstrass.Rcb0

/-!
# Short Weierstrass curves on AArch64: points and scalar multiplication

Code for any curve `y² = x³ + ax + b` over a prime field of `n` 64-bit
words, with the Montgomery arithmetic of `Impl/Mont/AArch64.lean`. Field
elements are in Montgomery form (`x R mod p`, `R = 2^(64 n)`) in slots of
the working space, whose base is in `x0`; a point is three slots, projective
coordinates `(X : Y : Z)`.

* `fprog`: field operations on slots (`FOp`, `Impl/Weierstrass/Slots.lean`),
  such as the complete addition `rcb`, one after the other.
* `ladder`: `[k]G` by double-and-add from the top bit, 256 times (or as many
  bits as the table has): `D = R + R`, `S = D + G` and `R = D` or `S` by a
  mask of the bit, so every iteration does the same.
* powers are by chains of the exponent (`AArch64/Chain.lean`).
* `bits`: the bits of a little-endian number in a slot, one byte each.

The loops count down in `x19`. The only branches are on it, and every
address is `x0` plus a constant, or plus the counter: nothing but `x0` may
affect timing.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.AArch64

open VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass

/-- The code of a field operation. -/
def opCode (M : Mod) : FOp → List Instr
  | .mul o a b => if a == b && P256Square.supported M then
      P256Square.square M o a else Mont.AArch64.mul M o a b
  | .add o a b => if P521.supported M then Mont.AArch64.P521.add o a b else Mont.AArch64.add M o a b
  | .sub o a b => if P521.supported M then Mont.AArch64.P521.sub o a b else Mont.AArch64.sub M o a b

/-! ## The shared product of a Brainpool field

The Brainpool curves' field programs (`fprogB` with `share`) call one
product for each field, through three pointers, which their caller
computes: a call is then three additions, a `bl` and a `ret` beside the
product. The program keeps the link and the pointers' registers in lanes,
once for all of its calls. -/

/-- The fields whose programs share a product: their words, `-p⁻¹ mod 2⁶⁴`
and the product's name. -/
def prodFields : List (Nat × Nat × String) :=
  [(4, 16306726568708391169, "vg_brainpoolp224r1_prod"), (4, 14314504021056784825, "vg_brainpoolp256r1_prod"),
   (5, 4404128606415658601, "vg_brainpoolp320r1_prod"), (6, 11128018014536910885, "vg_brainpoolp384r1_prod"),
   (8, 9483228555485245381, "vg_brainpoolp512r1_prod")]

/-- The modulus of the product of a field of `n` words (no product reads the
temporary area). -/
def prodMod (n minv tmp : Nat) : Mod :=
  { n := n, mo := 64, tmp := tmp, minv := BitVec.ofNat 64 minv, tight := true }

/-- Whether the modulus is the field's; every field affecting the product is fixed. -/
def prodLayout (M : Mod) (P : Nat × Nat × String) : Bool :=
  M.n == P.1 && M.mo == 64 && M.minv == BitVec.ofNat 64 P.2.1 &&
  (match M.red with | .general => true | .friendly _ => false) &&
  M.tight && !M.adx && !M.sparse && !M.inl && !M.fnN && M.fnMod.isNone && M.fn.isNone

/-- The field whose product a modulus' programs share, if any. -/
def prodField? (M : Mod) : Option (Nat × Nat × String) := prodFields.find? (prodLayout M)

/-- The pointers to a product's result and factors: registers the product of
`n` words does not write (but `x24`, once it has read the second factor). -/
def prodO (n : Nat) : Reg := if n ≤ 6 then .x21 else .x23
def prodA (n : Nat) : Reg := if n ≤ 6 then .x22 else .x25
def prodB (n : Nat) : Reg := if n ≤ 6 then .x23 else .x24

/-- The registers of the modulus's first words, as many as the product of `n`
words leaves. -/
def prodM (n : Nat) : List Reg :=
  if n = 4 then [.x14, .x15, .x24, .x25] else if n = 5 then [.x15, .x24, .x25] else if n = 6 then [.x24, .x25] else []

/-- `vg_<curve>_prod`: `[o] = [a] [b] R⁻¹ mod p`, through the pointers. -/
def prodBody (P : Nat × Nat × String) : Prog isa :=
  .block (mulKeep (prodMod P.1 P.2.1 0) (prodA P.1) (prodB P.1) (prodO P.1) (prodM P.1) 0 0 0)

/-- A call of the product. -/
def prodCall (P : Nat × Nat × String) (o a b : Nat) : Prog isa :=
  .seq (.block [.addImm .x (prodO P.1) .x0 o, .addImm .x (prodA P.1) .x0 a, .addImm .x (prodB P.1) .x0 b])
    (.call P.2.2 (prodBody P))

/-- A field operation, a call for a product. -/
def opShared (P : Nat × Nat × String) (M : Mod) : FOp → Prog isa
  | .mul o a b => prodCall P o a b
  | op => .block (opCode M op)

/-- Whether the offsets of a program's products are immediates of additions. -/
def prodSlots (ops : List FOp) : Bool := ops.all fun
  | .mul o a b => decide (o < 4096) && decide (a < 4096) && decide (b < 4096)
  | _ => true

/-- The registers a shared program's calls change that its other operations
do not, and the lanes it keeps them in. -/
def prodKept (n : Nat) : List (Reg × VReg × Nat) :=
  [(.x30, .v31, 1), (prodO n, .v31, 0), (prodA n, .v30, 0), (prodB n, .v30, 1)] ++
    if n ≤ 6 then [(.x24, .v27, 0), (.x25, .v27, 1)] else []

/-- A straight-line sequence of field operations. -/
def fprog (M : Mod) (ops : List FOp) : List Instr := ops.flatMap (opCode M)

/-- A call of the function `f`, whose code is `code`, on the working space
at `x0` and the offsets `o`, `a` and `b`: `x30`, which the call changes, is
kept in `v29`, which the function does not write, and the offsets are the
arguments (below `2¹⁶`). -/
def callProg (f : String) (code : Prog isa) (o a b : Nat) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 0 .x30), .movz .x .x1 (BitVec.ofNat 16 o) 0,
      .movz .x .x2 (BitVec.ofNat 16 a) 0, .movz .x .x3 (BitVec.ofNat 16 b) 0]) <|
    .seq (.call f code) (.block [.umov .x .x30 .v29 0])

/-- `[o] = [a] [b] R⁻¹ mod m` by a call of the function `f`, whose code is
`Mont.mulFn n m`. -/
def mulCall (f : String) (n m o a b : Nat) : Prog isa := callProg f (Mont.mulFn n m) o a b

/-- The product of four words through `x14` and `x15`, left in registers. -/
def mulRegsFn (M : Mod) : Prog isa := .block (Mont.AArch64.mulRegs M .x14 .x15 0 0)

/-- `[o] = [a] [b] R⁻¹ mod m` by a call of the function `f`, whose code is `mulRegsFn M`:
`x30`, which the call changes, is kept in `v29`, which the function does not write, the
operands' addresses are its arguments, and its result is stored here. -/
def mulRegsCall (f : String) (M : Mod) (o a b : Nat) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 0 .x30), .addImm .x .x14 .x0 a, .addImm .x .x15 .x0 b]) <|
    .seq (.call f (mulRegsFn M))
      (.block (.umov .x .x30 .v29 0 :: Mont.AArch64.storesR .x0 ((List.range M.n).map (win M.n M.n)) o))

/-- `mulRegsCall` that does not keep `x30`, for code that keeps it around several. -/
def mulRegsBare (f : String) (M : Mod) (o a b : Nat) : Prog isa :=
  .seq (.block [.addImm .x .x14 .x0 a, .addImm .x .x15 .x0 b])
    (.seq (.call f (mulRegsFn M))
      (.block (Mont.AArch64.storesR .x0 ((List.range M.n).map (win M.n M.n)) o)))

/-- `[o] = [a]^2 R⁻¹ mod p` by a call of `vg_p384_sqr_mod_p`. -/
def sqrCall (o a : Nat) : Prog isa :=
  callProg (Impl.Weierstrass.Mont.p384p.fn "sqr") Mont.sqrFn384 o a a

/-- `[o] = [a] [b] R⁻¹ mod p`, or the square where `a` is `b`, by a call of
P-521's field functions. -/
def fieldCall521 (o a b : Nat) : Prog isa :=
  if a == b then callProg (Impl.Weierstrass.Mont.p521p.fn "sqr") P521.sqrFn o a a
  else callProg (Impl.Weierstrass.Mont.p521p.fn "prod") P521.prodFn o a b

/-- The code of a field operation: a call for a product modulo a modulus
whose products are functions (`Mont.callOf`), using the dedicated square for
P-384's field prime when both input slots agree, and P-521's field functions,
else `opCode`. -/
def opProg (M : Mod) (op : FOp) : Prog isa :=
  match op, Mont.callOf M with
  | .mul o a b, some (f, m) => if a == b && sparseOk M.n m then sqrCall o a
      else if P521.isField M.n m then fieldCall521 o a b else mulCall f M.n m o a b
  | op, _ => .block (opCode M op)

/-- Programs one after the other. -/
def progs : List (Prog isa) → Prog isa
  | [] => .block []
  | [p] => p
  | p :: ps => .seq p (progs ps)

/-- Straight-line code as a sequence of blocks (the same instructions as their
concatenation; the kernel handles many short blocks better than one long one). -/
def blocks : List (List Instr) → Prog isa
  | [] => .block []
  | [b] => .block b
  | b :: bs => .seq (.block b) (blocks bs)

/-- A field program whose products are calls of the field's shared product. -/
def fprogShared (P : Nat × Nat × String) (M : Mod) (ops : List FOp) : Prog isa :=
  .seq (.block ((prodKept P.1).map fun k => .vop (.ins .d2 k.2.1 k.2.2 k.1))) <|
  .seq (progs (ops.map (opShared P M)))
    (.block ((prodKept P.1).map fun k => .umov .x k.1 k.2.1 k.2.2))

/-- `fprog`, a block per operation, or a call for a product: of the field's
shared product, if the modulus has one, with `share`. -/
def fprogB (M : Mod) (ops : List FOp) (share : Bool := false) : Prog isa :=
  match share with
  | false => progs (ops.map (opProg M))
  | true => match prodField? M with
    | some P => if prodSlots ops then fprogShared P M ops else progs (ops.map (opProg M))
    | none => progs (ops.map (opProg M))

/-- A field program of code that runs once: by calls of the field's shared
product if the modulus has one, else inline. -/
def fprogOnce (M : Mod) (ops : List FOp) : Prog isa :=
  match prodField? M with
  | some P => if prodSlots ops then fprogShared P M ops else blocks (ops.map (opCode M))
  | none => blocks (ops.map (opCode M))

/-- `[o] = [a] [b] R⁻¹ mod m` in code that runs once (`fprogOnce`). -/
def mulOnce (M : Mod) (o a b : Nat) : Prog isa :=
  match prodField? M with
  | some P => if prodSlots [.mul o a b] then fprogShared P M [.mul o a b] else .block (Mont.AArch64.mul M o a b)
  | none => .block (Mont.AArch64.mul M o a b)

/-- A field operation, its product a call of `f`, which does not keep the link (`mulRegsBare`). -/
def opProgL (f : String) (M : Mod) : FOp → Prog isa
  | .mul o a b => mulRegsBare f M o a b
  | op => .block (opCode M op)

/-- The operands of `mulRegsBare`'s products are four words, at immediate offsets. -/
def regsFit (M : Mod) (ops : List FOp) : Bool :=
  M.n == 4 && ops.all fun
    | .mul _ a b => a < 4096 && b < 4096
    | _ => true

/-- `fprogB`, or, where the function `f` for products of four words is given, with calls for its
products: of the field's shared product (`prodField?`), if it has one, else of `f`, around which the
link is kept in `v29` once. -/
def fprogL (f : Option String) (M : Mod) (ops : List FOp) : Prog isa :=
  match f with
  | some f => match prodField? M with
    | some _ => fprogB M ops true
    | none =>
      if regsFit M ops then
        .seq (.block [.vop (.ins .d2 .v29 0 .x30)])
          (.seq (progs (ops.map (opProgL f M))) (.block [.umov .x .x30 .v29 0]))
      else fprogB M ops
  | none => fprogB M ops

/-- `[o] = [a]` if the mask `x3` is zero, `[b]` if it is all ones, `n`
words, through `x1` and `x2`. -/
def sel : Nat → Nat → Nat → Nat → List Instr
  | 0, _, _, _ => []
  | k + 1, o, a, b => [ld .x1 a, ld .x2 b, .logic .eor .x .x2 .x2 .x1, .logic .and .x .x2 .x2 .x3,
      .logic .eor .x .x1 .x1 .x2, st .x1 o] ++ sel k (o + 8) (a + 8) (b + 8)

/-- `o = a` or `b`, a point, by the mask `x3`. -/
def selPt (n : Nat) (o a b : Pt) : List Instr :=
  sel n o.x a.x b.x ++ sel n o.y a.y b.y ++ sel n o.z a.z b.z

/-- `[o] = [a]`, `n` words, through `x1`. -/
def copy : Nat → Nat → Nat → List Instr
  | 0, _, _ => []
  | k + 1, o, a => [ld .x1 a, st .x1 o] ++ copy k (o + 8) (a + 8)

/-- The mask `x3 = -[x0 + x19 + d]` of the bit of iteration `x19`, through
`x1`, `x7` and `x16`. -/
def bitMask (d : Nat) : List Instr :=
  [.movz .x .x7 0 0, .add .x .x16 .x0 .x19, .ldrb .x1 .x16 d, .sub .x .x3 .x7 .x1]

/-- `x19 -= 1`. -/
def decCounter : Instr := .subImm .x .x19 .x19 1

/-- One iteration of the ladder, for the bit `t = x19 - 1`: `D = R + R`,
`T = D + G` (for `a0`, by the formulas for `a = 0` and an affine `G`,
`ladDblOps`), then `R = T` if bit `t` is set, else `D`. -/
def ladderBody (L : LadderCfg) (a0 : Bool := false) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (fprogB L.M (ladDblOps L a0) true) <|
    .seq (fprogB L.M (ladAddOps L a0) true) <|
    .block (bitMask L.bits ++ selPt L.M.n L.R L.D L.T)

/-- The ladder over the bits `nbits - 1` down to 0, from `R` as set up by the
caller (the point at infinity). -/
def ladder (L : LadderCfg) (a0 : Bool := false) : Prog isa :=
  .seq (.block [.movz .x .x19 (BitVec.ofNat 16 L.nbits) 0]) (.loop (ladderBody L a0) (.nonzero .x .x19))

/-- `x2` all ones iff `x1 = 0` (below 1), with `x7 = 0`, through `x5` and `x16`. -/
def isZeroMask : List Instr := [.movz .x .x5 1 0, .subs .x .x16 .x1 .x5, .sbc .x .x2 .x7 .x7]

/-- `x2` all ones iff the `n`-word number at `a` is zero: the `orr` of its words
in `x1`, through `x2`. -/
def zeroMask (n a : Nat) : List Instr :=
  [zero7, ld .x1 a] ++ ((List.range (n - 1)).flatMap fun j =>
    [ld .x2 (a + 8 * (j + 1)), .logic .orr .x .x1 .x1 .x2]) ++ isZeroMask

/-- Byte `j` of the table at `dst` for byte `x19` of the number: bit `j` of
`x1` (with `x5 = 1`), stored at `x17 + dst + j`, where `x17 = x0 + 8 x19`. -/
def bitJ (dst j : Nat) : List Instr :=
  (if j = 0 then [.logic .and .x .x2 .x1 .x5] else [.lsr .x .x2 .x1 j, .logic .and .x .x2 .x2 .x5]) ++
    [.strb .x2 .x17 (dst + j)]

/-- The table at `dst` of the bits of the `nbytes`-byte little-endian number at
`src`: byte `8i + j` is bit `j` of byte `i` (so byte `t` is bit `t`), from
the top byte down. -/
def bits (src dst nbytes : Nat) : Prog isa :=
  .seq (.block [.movz .x .x19 (BitVec.ofNat 16 nbytes) 0, .movz .x .x5 1 0]) (.loop (.block (
    [decCounter, .add .x .x16 .x0 .x19, .ldrb .x1 .x16 src, .lsl .x .x17 .x19 3,
      .add .x .x17 .x0 .x17] ++
    (List.range 8).flatMap (bitJ dst))) (.nonzero .x .x19))

/-! ## Numbers as bytes -/

/-- `[x0 + o] = ` the `len`-byte big-endian number at `[src]`, `n` words
(`8 (n - 1) ≤ len ≤ 8 n`, `8 ≤ len`), through `x5` (and `x17`): word `j` the
byte reversal of the eight bytes at `src + len - 8 (j + 1)` (through
`x17 = ` that address unless `len` is a multiple of 8, as `ldr` needs), and a
top word of fewer bytes `t` the first eight bytes' reversal shifted right by
`8 (8 - t)`. -/
def loadBytes (len n o : Nat) (src : Reg) : List Instr :=
  (List.range n).flatMap fun j =>
    if 8 * (j + 1) ≤ len then
      if len % 8 = 0 then [.ldr .x .x5 src (len - 8 * (j + 1)), .rev .x5 .x5, st .x5 (o + 8 * j)]
      else [.addImm .x .x17 src (len - 8 * (j + 1)), .ldr .x .x5 .x17 0, .rev .x5 .x5, st .x5 (o + 8 * j)]
    else if len ≤ 8 * j then const64 .x5 0 ++ [st .x5 (o + 8 * j)]
    else [.ldr .x .x5 src 0, .rev .x5 .x5, .lsr .x .x5 .x5 (8 * (8 * (j + 1) - len)), st .x5 (o + 8 * j)]

/-- `[x0 + o] = [x0 + o] >> sh`, `n` words (`0 < sh < 64`), through `x1` and
`x2`: word `j` is bits `sh … sh + 63` of words `j + 1` and `j` (`extr`), the
top word shifted right. -/
def shrWords (n o sh : Nat) : List Instr :=
  (List.range n).flatMap fun j =>
    [ld .x1 (o + 8 * j)] ++
    (if j + 1 < n then [ld .x2 (o + 8 * (j + 1)), .extr .x .x1 .x2 .x1 sh] else [.lsr .x .x1 .x1 sh]) ++
    [st .x1 (o + 8 * j)]

/-- `[dst + d] = ` the `n`-word number at `[x0 + a]` masked with `x3`, in
`len` bytes big-endian (`8 (n - 1) ≤ len ≤ 8 n`), through `x1`, `x2` (and
`x17`): its whole words byte-reversed to `dst + d + len - 8 (j + 1)`
(through `x17 = ` that address unless `d + len` is a multiple of 8), and a
top word of fewer bytes a byte at a time. -/
def storeBytes (len n : Nat) (dst : Reg) (d a : Nat) : List Instr :=
  (List.range n).flatMap fun j =>
    if 8 * (j + 1) ≤ len then
      [ld .x1 (a + 8 * j), .logic .and .x .x1 .x1 .x3, .rev .x1 .x1] ++
      (if (d + len) % 8 = 0 then [.str .x .x1 dst (d + (len - 8 * (j + 1)))]
      else [.addImm .x .x17 dst (d + (len - 8 * (j + 1))), .str .x .x1 .x17 0])
    else
      [ld .x1 (a + 8 * j), .logic .and .x .x1 .x1 .x3] ++
      (List.range (len - 8 * j)).flatMap fun i =>
        if len - 8 * j - 1 - i = 0 then [.strb .x1 dst (d + i)]
        else [.lsr .x .x2 .x1 (8 * (len - 8 * j - 1 - i)), .strb .x2 dst (d + i)]

/-- `[x0 + o] = x`, `n` words, through `x1`. -/
def setConst (n : Nat) (o x : Nat) : List Instr :=
  (List.range n).flatMap (constStep o x)

/-- The 16-bit parts of `v` that are not zero. -/
def parts64 (v : BitVec 64) : List Nat := (List.range 4).filter fun i => v.extractLsb' (16 * i) 16 != 0

/-- `r = v`, by its parts that are not zero. -/
def tight64 (r : Reg) (v : BitVec 64) : List Instr :=
  match parts64 v with
  | [] => [.movz .x r 0 0]
  | i :: is => .movz .x r (v.extractLsb' (16 * i) 16) i ::
      is.map fun i => .movk .x r (v.extractLsb' (16 * i) 16) i

/-- `setConst`, each word by its parts that are not zero. -/
def setTight (n : Nat) (o x : Nat) : List Instr :=
  (List.range n).flatMap fun j => tight64 .x1 (BitVec.ofNat 64 (x >>> (64 * j))) ++ [st .x1 (o + 8 * j)]

end VG.Impl.Weierstrass.AArch64
