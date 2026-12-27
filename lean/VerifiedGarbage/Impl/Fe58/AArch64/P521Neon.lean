module

public import VerifiedGarbage.Impl.Fe58.AArch64.P521
public import VerifiedGarbage.Impl.AArch64Weave

/-!
# Two P-521 field products at once in AdvSIMD (AArch64)

`sqr2 f₁ f₂ o₁ o₂` and `mul2 f₁ g₁ f₂ g₂ o₁ o₂` compute two squares or two products of the operands that the forms `f`
and `g` give (`Fo`, as the scalar steps' operands), into the even slots `o₁` and `o₂`, lane `e` of each vector holding
the operation `e + 1`. Each operand is nine limbs of 58 bits as the scalar code keeps them; its form is normalized to
limbs of 58 bits and split into eighteen of 29 bits: vector `t` holds limbs `2t` (32-bit lanes 0 and 1, one per
operation) and `2t + 1` (lanes 2 and 3). `umull`/`umlal` multiply limbs of the same parity, and `umull2`/`umlal2` the
next ones, by vectors of the right operand or of its copy shifted by one limb (`ext`). A product of limbs whose
positions add to 18 or more is at the position less 18, twice (`2⁵²² ≡ 2` modulo `2⁵²² - 2`), and twice again where a
square counts it twice. The eighteen columns, in 64-bit lanes, are carried twice in radix 2²⁹, and packed into limbs
of 58 bits.

The code is in parts, so that a doubling can run a scalar product among them: `prep`, the operands, which loads from
slots, and the rest, which reads and writes only registers and the vector working space, but for its stores to the
results' slots, at its end. That space is bytes `SL` to `SL + 720` of the area, its words 144 to 233: between slot 15,
where ECDH's loop keeps its digits, and slot 26, where the tables of ECDH's and of verification's loops start. A result's last store also writes the word after the slot.

The code uses every vector register, and no general-purpose register but `x0`, the area, and `T0`. `v29` holds the
bias of a difference (`2⁶⁰ - 4` in each lane) and `v31` the mask `2²⁹ - 1` (`consts`). It leaves `v30` as it is.
-/

@[expose] public section

namespace VG.Impl.Fe58.AArch64.Neon

open VG.AArch64 VG.Impl.Fe58.AArch64

def V (n : Nat) : VReg := VReg.ofNat n
def vo (op : VOp) : Instr := .vop op
def ldq (t off : Nat) : Instr := .ldrq (V t) .x0 off
def stq (t off : Nat) : Instr := .strq (V t) .x0 off

/-! ## The vector working space (bytes from `x0`) -/

/-- The left operand's copies: times 1, 2 and 4. -/
def SL : Nat := 1152
/-- The columns of the first pass. -/
def SC : Nat := SL + 432
/-- The bias of limbs 0 and 1 of a difference. -/
def SB : Nat := SL + 576
/-- What a doubling saves: `v8`–`v15`. -/
def SV : Nat := SL + 592

/-- `v31 = 2²⁹ - 1` and `v29 = 2⁶⁰ - 4` in each lane, and at `SB` the bias of limbs 0 and 1,
`2⁶⁰ - 8` and `2⁶⁰ - 4`. -/
def consts : List Instr :=
  [vo (.movi0 (V 29)), vo (.not (V 29) (V 29)), vo (.shift .ushr .d2 (V 29) (V 29) 6), vo (.shift .ushr .d2 (V 31) (V 29) 29),
    vo (.shift .shl .d2 (V 29) (V 29) 2), .movz .x T0 4 0, vo (.movi0 (V 28)), vo (.ins .d2 (V 28) 0 T0),
    vo (.sub .d2 (V 28) (V 29) (V 28)), stq 28 SB]

/-! ## Operands -/

/-- Limbs `2u` and `2u + 1` of slot `n` into `r` (by way of `t`, for an odd slot, which is eight bytes from a multiple of 16). -/
def ldS (r t n u : Nat) : List Instr :=
  if n % 2 = 0 then [ldq r (72 * n + 16 * u)]
  else [ldq r (72 * n - 8 + 16 * u), ldq t (72 * n + 8 + 16 * u), vo (.ext (V r) (V r) (V t) 8)]

/-- Limbs `2u` and `2u + 1` of an operand into `r`, by way of `t` and `t'`: a slot, twice a slot (`c` is 1 or 2), a
sum or a difference, plus the bias. -/
def formU (r t t' u : Nat) : Fo → List Instr
  | .sc c n => ldS r t n u ++ (if c = 2 then [vo (.shift .shl .d2 (V r) (V r) 1)] else [])
  | .sum n k => ldS r t n u ++ ldS t' t k u ++ [vo (.add .d2 (V r) (V r) (V t'))]
  | .diff n k => ldS r t n u ++ (if u = 0 then [ldq t' SB, vo (.add .d2 (V r) (V r) (V t'))] else [vo (.add .d2 (V r) (V r) (V 29))]) ++
      ldS t' t k u ++ [vo (.sub .d2 (V r) (V r) (V t'))]

/-- The limbs of the two operands, in pairs: vector `t` (`v0`–`v8`) holds limb `t` of each, in its 64-bit lanes. -/
def pairs (f₁ f₂ : Fo) : List Instr :=
  (List.range 5).flatMap fun u =>
    formU 9 11 12 u f₁ ++ formU 10 11 12 u f₂ ++
      vo (.perm .trn1 .d2 (V (2 * u)) (V 9) (V 10)) :: (if u < 4 then [vo (.perm .trn2 .d2 (V (2 * u + 1)) (V 9) (V 10))] else [])

/-- A carry pass over the `n` limbs in registers `R 0`, …, `R (n - 1)` (lanes of 64 bits), in radix `2 ^ s`: what is
above the top limb twice into limb 0, by way of `tmp`, with `mask` holding `2 ^ s - 1` in each lane. -/
def cpass (R : Nat → Nat) (n s tmp mask : Nat) : List Instr :=
  [vo (.shift .ushr .d2 (V tmp) (V (R (n - 1))) s), vo (.shift .shl .d2 (V tmp) (V tmp) 1)] ++
  ((List.range (n - 1)).flatMap fun k =>
    [vo (.logic .and (V (R (n - 1 - k))) (V (R (n - 1 - k))) (V mask)),
      vo (.shift .usra .d2 (V (R (n - 1 - k))) (V (R (n - 2 - k))) s)]) ++
  [vo (.logic .and (V (R 0)) (V (R 0)) (V mask)), vo (.add .d2 (V (R 0)) (V (R 0)) (V tmp))]

/-- The limbs reduced to 58 bits, what is above limb 8 twice into limb 0, with the mask `2⁵⁸ - 1` in `v9`, from `v29`. -/
def norm : List Instr := vo (.shift .ushr .d2 (V 9) (V 29) 2) :: cpass (fun t => t) 9 58 18 9

/-- Each limb split into two of 29 bits: vector `t` holds limbs `2t` (32-bit lanes 0 and 1) and `2t + 1` (2 and 3). -/
def split : List Instr :=
  (List.range 9).flatMap fun t =>
    [vo (.shift .ushr .d2 (V (9 + t)) (V t) 29), vo (.logic .and (V t) (V t) (V 31)), vo (.perm .uzp1 .s4 (V t) (V t) (V (9 + t)))]

/-- The operands `f₁` and `f₂`, in limbs of 29 bits in `v0`–`v8`. -/
def prep (f₁ f₂ : Fo) : List Instr := pairs f₁ f₂ ++ norm ++ split

/-! ## Products -/

/-- The right operand shifted by one limb: vector `9 + m` holds limbs `2m - 1` and `2m` (limb 17 for `m = 0`). -/
def shifted : List Instr := (List.range 9).map fun m => vo (.ext (V (9 + m)) (V ((m + 8) % 9)) (V m) 8)

/-- The vector whose lanes `2 hi` and `2 hi + 1` hold limb `q` of the right operand. -/
def rv (hi : Bool) (q : Nat) : Nat :=
  if hi then (if q % 2 = 1 then q / 2 else 9 + q / 2) else (if q % 2 = 0 then q / 2 else 9 + (q + 1) / 2 % 9)

/-- A product of limbs `p` and `q`, `c` times, at column `col`. -/
structure Term where
  p : Nat
  q : Nat
  c : Nat
  col : Nat
  deriving DecidableEq, Repr

/-- The product of limbs `p` and `q`, `c` times: at column `p + q`, or `p + q - 18` twice. -/
def term (p q c : Nat) : Term := if p + q < 18 then ⟨p, q, c, p + q⟩ else ⟨p, q, 2 * c, p + q - 18⟩

/-- A square's terms: each pair once, twice where the limbs differ. -/
def sqTerms : List Term :=
  (List.range 18).flatMap fun p => (List.range (18 - p)).map fun j => term p (p + j) (if j = 0 then 1 else 2)

/-- A product's terms. -/
def mulTerms : List Term := (List.range 18).flatMap fun p => (List.range 18).map fun q => term p q 1

/-- Accumulate a term into column `col - c₀`'s register, starting it the first time. -/
def mac (c₀ : Nat) (seen : List Nat) (l : Nat) (t : Term) : Instr :=
  let d := V (18 + (t.col - c₀))
  if t.col ∈ seen then vo (.umlal (t.p % 2 == 1) d (V l) (V (rv (t.p % 2 == 1) t.q)))
  else vo (.umull (t.p % 2 == 1) d (V l) (V (rv (t.p % 2 == 1) t.q)))

/-- The terms, the columns started before. -/
def macs (c₀ : Nat) (l : Nat) : List Nat → List Term → List Instr
  | _, [] => []
  | seen, t :: ts => mac c₀ seen l t :: macs c₀ l (t.col :: seen) ts

/-- The columns the terms start. -/
def cols (seen : List Nat) (ts : List Term) : List Nat := ts.foldl (fun s t => t.col :: s) seen

/-- The left operand's vector `i`, `c` times: in its register (`left` gives `none`), or loaded into `v27`. -/
def grp (left : Nat → Nat → Option Nat) (c₀ : Nat) (ts : List Term) (seen : List Nat) (i c : Nat) : List Instr :=
  let g := ts.filter fun t => t.p / 2 == i && t.c == c
  if g = [] then [] else
  match left i c with
  | none => macs c₀ i seen g
  | some off => ldq 27 off :: macs c₀ 27 seen g

/-- The groups `(i, c)` from `ks`, in order. -/
def grps (left : Nat → Nat → Option Nat) (c₀ : Nat) (ts : List Term) : List Nat → List (Nat × Nat) → List Instr
  | _, [] => []
  | seen, (i, c) :: ks =>
    grp left c₀ ts seen i c ++ grps left c₀ ts (cols seen (ts.filter fun t => t.p / 2 == i && t.c == c)) ks

/-- The groups: each vector of the left operand, each multiple. -/
def keys : List (Nat × Nat) := (List.range 9).flatMap fun i => [(i, 1), (i, 2), (i, 4)]

/-- The columns `[c₀, c₀ + 9)` of the terms, in `v18`–`v26`. -/
def pass (left : Nat → Nat → Option Nat) (ts : List Term) (c₀ : Nat) : List Instr :=
  grps left c₀ (ts.filter fun t => c₀ ≤ t.col && t.col < c₀ + 9) [] keys

/-- Both passes: the first's columns to `SC`, then into `v0`–`v8`, and the second's in `v18`–`v26`. -/
def products (left : Nat → Nat → Option Nat) (ts : List Term) : List Instr :=
  pass left ts 0 ++ (List.range 9).map (fun k => stq (18 + k) (SC + 16 * k)) ++ pass left ts 9 ++
    (List.range 9).map fun k => ldq k (SC + 16 * k)

/-! ## The columns into limbs -/

/-- Column `k`'s register. -/
def C (k : Nat) : Nat := if k < 9 then k else 9 + k

/-- A carry pass in radix 2²⁹, what is above column 17 twice into column 0. -/
def carry : List Instr := cpass C 18 29 27 31

/-- Columns `2t` and `2t + 1` into limb `t`, in column `2t`'s register. -/
def pack : List Instr :=
  (List.range 9).flatMap fun t =>
    [vo (.shift .shl .d2 (V (C (2 * t + 1))) (V (C (2 * t + 1))) 29), vo (.add .d2 (V (C (2 * t))) (V (C (2 * t))) (V (C (2 * t + 1))))]

/-- The limbs into the even slots `o₁` and `o₂`. -/
def store (o₁ o₂ : Nat) : List Instr :=
  (List.range 5).flatMap fun u =>
    [vo (.perm .zip1 .d2 (V 27) (V (C (4 * u))) (V (C (if u < 4 then 4 * u + 2 else 4 * u)))),
      vo (.perm .zip2 .d2 (V 28) (V (C (4 * u))) (V (C (if u < 4 then 4 * u + 2 else 4 * u)))),
      stq 27 (72 * o₁ + 16 * u), stq 28 (72 * o₂ + 16 * u)]

/-- The columns into the results. -/
def finish (o₁ o₂ : Nat) : List Instr := carry ++ carry ++ pack ++ store o₁ o₂

/-! ## Squares and products -/

/-- After `prep`: the squares, into `o₁` and `o₂`. -/
def sqrRest (o₁ o₂ : Nat) : List Instr :=
  ((List.range 9).flatMap fun i =>
    [vo (.shift .shl .s4 (V 27) (V i) 1), stq 27 (SL + 144 + 16 * i), vo (.shift .shl .s4 (V 28) (V i) 2), stq 28 (SL + 288 + 16 * i)]) ++
  shifted ++ products (fun i c => if c = 1 then none else some (SL + (if c = 2 then 144 else 288) + 16 * i)) sqTerms ++ finish o₁ o₂

/-- The left operands, after their `prep`, saved, and the right operands' `prep`. -/
def mulPrep (f₁ g₁ f₂ g₂ : Fo) : List Instr :=
  prep f₁ f₂ ++
  ((List.range 9).flatMap fun i => [stq i (SL + 16 * i), vo (.shift .shl .s4 (V 27) (V i) 1), stq 27 (SL + 144 + 16 * i)]) ++
  prep g₁ g₂

/-- After `mulPrep`: the products' columns, carried and packed into the registers `C (2 t)`. -/
def mulCore : List Instr :=
  shifted ++ products (fun i c => some (SL + (if c = 1 then 0 else 144) + 16 * i)) mulTerms ++ carry ++ carry ++ pack

/-- After `mulPrep`: the products, into `o₁` and `o₂`. -/
def mulRest (o₁ o₂ : Nat) : List Instr := mulCore ++ store o₁ o₂

def sqr2 (f₁ f₂ : Fo) (o₁ o₂ : Nat) : List Instr := prep f₁ f₂ ++ sqrRest o₁ o₂

def mul2 (f₁ g₁ f₂ g₂ : Fo) (o₁ o₂ : Nat) : List Instr := mulPrep f₁ g₁ f₂ g₂ ++ mulRest o₁ o₂

/-- `mul2`, with `mulCore` a function of its own, which leaves `x9` as it is: `x30` waits in `x9`. -/
def mul2C (f₁ g₁ f₂ g₂ : Fo) (o₁ o₂ : Nat) : Prog isa :=
  .seq (.block (mulPrep f₁ g₁ f₂ g₂ ++ [.addImm .x .x9 .x30 0]))
    (.seq (.call "vg_p521_mul58_neon_core" (.block mulCore)) (.block (.addImm .x .x30 .x9 0 :: store o₁ o₂)))

/-! ## A doubling -/

/-- Save `v8`–`v15`, which its caller keeps, and restore them. -/
def save : List Instr := (List.range 8).map fun i => stq (8 + i) (SV + 16 * i)
def restore : List Instr := (List.range 8).map fun i => ldq (8 + i) (SV + 16 * i)

/-- The scalar product `e f` (or `e²`), into slot `o`, after its operands: through `x0`. -/
def scal (e : Fo) (f : Option Fo) (o : Nat) : List Instr × List Instr :=
  ((match f with | some f => form B f | none => []) ++ form A e,
    match f with | some _ => mulC false .x0 (72 * o) | none => sqrC false .x0 (72 * o))

/-- Two NEON squares or products and a scalar one at once: the NEON operands, the scalar ones, then both products woven. -/
def hyb (np nr : List Instr) (s : List Instr × List Instr) : List Instr := np ++ s.1 ++ Impl.AArch64Weave.weave s.2 nr

/-- After `mulPrep` and a scalar product's operands: the scalar product into slot 7, woven with the two of `mulPrep`'s
operands, into slots 10 and 8. -/
def prodS : List Instr := Impl.AArch64Weave.weave (mulC false .x0 (72 * 7)) (mulRest 10 8)

/-- `hyb` of the products `f₁ g₁` (into slot 10) and `f₂ g₂` (8) and the scalar one `e f` (7), its products (`prodS`) a
function of its own, which the doubling and the mixed addition share and which leaves `x27` as it is: `x30` waits in
`x27`. -/
def hybC (f₁ g₁ f₂ g₂ e f : Fo) : Prog isa :=
  .seq (.block (mulPrep f₁ g₁ f₂ g₂ ++ ((scal e (some f) 7).1 ++ [.addImm .x OP .x30 0])))
    (.seq (.call "vg_p521_mul58_neon_scalar" (.block prodS)) (.block [.addImm .x .x30 OP 0]))

/-- The doubling's first six steps: `d = Z²` (slot 8), `g = Y²` (10) and `Z = 2 Y Z` (6), then `s = (2 g)²` (10),
`a = (X - d) (X + d)` (8) and `b = 4 X g` (7). -/
def dblNcode : Prog isa :=
  .seq (.block (save ++ consts ++ hyb (prep (.sc 1 6) (.sc 1 5)) (sqrRest 8 10) (scal (.sc 2 5) (some (.sc 1 6)) 6))) <|
  .seq (hybC (.sc 2 10) (.sc 2 10) (.diff 4 8) (.sum 4 8) (.sc 1 4) (.sc 4 10)) (.block restore)

/-- The doubling's last steps, in scalar code: `X = 9 a² - 2 b`, `Y = 3 a (b - X) - 2 s`. -/
def dblNS : List Step := [⟨4, .sc 3 8, none, .one 2 7⟩, ⟨5, .sc 3 8, some (.diff 7 4), .one 2 10⟩]

/-- The accumulator doubled, two of its products at a time in AdvSIMD: its first six products in a function that
calls only `prodS`'s, and its last two steps in scalar code. -/
def dblN : Prog isa :=
  .seq (.call "vg_p521_dbl58_neon" dblNcode) (stepsFn "vg_p521_dbl58_neon_tail" dblNS)

/-! ## A mixed addition -/

/-- A scalar step's code, in line: its operands, and for `ad` the number it adds (`addend`), then its product into slot `o`,
through `x0`. -/
def scalO (e : Fo) (f : Option Fo) (o : Nat) (ad : Ad := .no) : List Instr × List Instr :=
  (addend ad ++ (match f with | some f => form B f | none => []) ++ form A e ++ [.addImm .x OP .x0 (72 * o)],
    match f with | some _ => mulC (ad != .no) .x0 (72 * o) | none => sqrC (ad != .no) .x0 (72 * o))

/-- The mixed addition's first step, `a = Z²` (slot 7), and its last, `Y = r (w - X) - q`. -/
def maddNH : List Step := [⟨7, .sc 1 6, none, .no⟩]
def maddNT : List Step := [⟨5, .diff 7 5, some (.diff 8 4), .one 1 10⟩]

/-- The mixed addition's last pair of products and the restore of `v8`–`v15`. -/
def maddNlast : List Instr :=
  hyb (mulPrep (.sc 1 5) (.sc 1 10) (.sc 1 5) (.sc 1 10)) (mulRest 10 2) (scalO (.diff 7 5) none 4 (.two 1 10 2 8)) ++
  restore

/-- The affine point in slots 13 and 14 added to the accumulator, as `maddS 13 14`, between its first and last steps,
its products two at a time in AdvSIMD: `b = Z a` (8) and `u = x a` (10); `c = h²` (12) and `Z = Z h` (6) for
`h = u - X`; `e = h c` (10) and `w = X c` (8), with `v = y b` (7) in scalar code; and `q = Y e` (10, and again in slot 2,
which nothing reads), with `X = r² - e - 2 w` for `r = v - Y` in scalar code. -/
def maddNcode : Prog isa :=
  .seq (.block (save ++ consts)) <|
  .seq
    (.seq (.seq (mul2C (.sc 1 6) (.sc 1 7) (.sc 1 13) (.sc 1 7) 8 10) (mul2C (.diff 10 4) (.diff 10 4) (.sc 1 6) (.diff 10 4) 12 6))
      (hybC (.diff 10 4) (.sc 1 12) (.sc 1 4) (.sc 1 12) (.sc 1 14) (.sc 1 8)))
    (.block maddNlast)

/-- The mixed addition, its products two at a time in AdvSIMD where they do not wait on each other: its first and last
steps in scalar code, in functions of their own, and the others in a function that calls only `mulCore`'s and `prodS`'s. -/
def maddN : Prog isa :=
  .seq (stepsFn "vg_p521_madd58_neon_head" maddNH) <|
    .seq (.call "vg_p521_madd58_neon" maddNcode) (stepsFn "vg_p521_madd58_neon_tail" maddNT)

end VG.Impl.Fe58.AArch64.Neon
