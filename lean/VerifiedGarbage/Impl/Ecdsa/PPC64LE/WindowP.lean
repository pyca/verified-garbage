module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.LadderP
public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.Window

/-!
# `[k]P` by four-bit windows over the point functions, on PPC64LE

`R = [k]P` as `Window.lean`'s windows compute it, but with every addition
and doubling a call of the curve's point functions
(`vg_<curve>_point_add`, `vg_<curve>_point_double`,
`Impl/Weierstrass/PPC64LE/Point.lean`), as the ladder `ladderP` calls them,
for a curve whose coordinates fit their slots (at most six words), on the
signature's layout of the working space (`Impl/Ecdsa/PPC64LE.lean`): `P`
affine in the point functions' `Q` (the caller copies it there), `a` and `3 b`
at the slots `AP` and `B3P`, `k`'s bits in the table of bits at `bitsAt n 0`
(one byte each), and the result in `R`. It is one function,
`vg_<curve>_windows` (`Cfg.winCall`), which the signature, the public key and
ECDH call:

1. `a` and `3 b` to the point functions' slots, and `r30` kept past where
   `Cfg.winFn` keeps `r31` and `lr`;
2. the table of `[e]P` for `e < 16` at `Window.Cfg.entry` (`O`, `P`, then
   `O = P + Q` for `e` from 2 to 15, each stored to entry `e` and copied to
   `P`): a loop over the counter `r31 = 15 - e`, the entry's address `r5`
   as `Window.Cfg.entPtr` computes it;
3. from `R = O = (0 : 1 : 0)` held in the point functions' `O`, for the
   windows `j` from `16 n - 1` down to 0 (the counter `r31 = j + 1`, then
   `j`), `O = 16 O + [k_j]P`: `P = O` and four doublings (`O = P + P`,
   `P = O`; a loop over `r30`), the nibble `k_j` into `r9`
   (`Window.Cfg.nibble`), `Q` = entry `k_j` by a loop over the sixteen entries
   (the counter `r8`, every entry read and selected under the mask of
   `r8 = k_j`), and `O = P + Q`;
4. `R = O`, and `r30` restored.

The only branches are on the counters, and every address is `r3` plus a
constant, plus `4 j` for the nibble's bits or `24 n` times a counter for the
table: only the pointer may affect timing.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.PPC64LE.WindowP

open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Ecdsa.PPC64LE
open Impl.Weierstrass.Point (aAt b3At oAt pAt qAt)
open VG.Impl.Ecdsa.PPC64LE.Window.Cfg (entry eb tblAt nibble)

namespace Cfg

variable (c : Impl.Ecdsa.PPC64LE.Cfg)

/-- The point functions' `P`, `Q` and `O`. -/
def pP : Pt := Point.ptAt c.n (pAt c.n)
def qP : Pt := Point.ptAt c.n (qAt c.n)
def oP : Pt := Point.ptAt c.n (oAt c.n)

/-- `o = a`. -/
def cp (o a : Pt) : List Instr := Point.copyPt c.n o a

/-- A doubling, `O = P + P`, and an addition, `O = P + Q`. -/
def dbl : Prog isa := Point.ptCall c.SP true
def add : Prog isa := Point.ptCall c.SP false

/-- `O` to the table at `r5`, through `r4`. -/
def stO : List Instr :=
  Window.Cfg.copyTo c.n 0 (oP c).x ++ (Window.Cfg.copyTo c.n (8 * c.n) (oP c).y ++
    Window.Cfg.copyTo c.n (16 * c.n) (oP c).z)

/-- One addition of the table: `r31 -= 1`, `O = P + Q`, stored to entry
`15 - r31` (through `r5`) and copied to `P`. -/
def buildBody : Prog isa :=
  .seq (.block [decCounter]) <| .seq (add c) <|
  .block (Window.Cfg.entPtr c 16 ++ stO c ++ cp c (pP c) (oP c))

/-- The table: `O`, `P` (from `Q`), and `[e]P` for `e = 2 … 15`, from
`P = Q`, in a loop over `r31` from 14. -/
def build : Prog isa :=
  .seq (.block (cp c (entry c 0) (c.pt ZERO ONEP ZERO) ++ cp c (entry c 1) (qP c) ++ cp c (pP c) (qP c) ++
    [.li .r31 14])) (.loop (buildBody c) more)

/-- `[q] = [q]` or `[r5 + o]`, `k` words, by the mask `r10`, through `r4` and
`r6`. -/
def selR : Nat → Nat → Nat → List Instr
  | 0, _, _ => []
  | k + 1, q, o => [.load .d .r4 wb q, .load .d .r6 .r5 o, .logic .xor .r6 .r6 .r4, .logic .and .r6 .r6 .r10,
      .logic .xor .r4 .r4 .r6, .store .d .r4 wb q] ++ selR k (q + 8) (o + 8)

/-- The mask `r10` of `r9 = r8` and the address `r5 = r3 + tblAt + 24 n r8`
of entry `r8`, after `r8 -= 1` (through `r5` and `r6`). -/
def scanHead : List Instr :=
  [.subi .r8 .r8 1, .logic .xor .r10 .r9 .r8, .subi .r10 .r10 1, .lsr .d .r10 .r10 63, .li .r5 0,
    .sub .r10 .r5 .r10, .li .r6 (eb c), .mul .r6 .r6 .r8, .addi .r5 wb (tblAt c), .add .r5 .r5 .r6]

/-- One entry of the scan, for `r8` counting down: `Q = entry r8` under the
mask of `r9 = r8`. -/
def scanBody : List Instr :=
  scanHead c ++ (selR c.n (qP c).x 0 ++ (selR c.n (qP c).y (8 * c.n) ++ selR c.n (qP c).z (16 * c.n)))

/-- `Q` = entry `r9`: a loop over the sixteen entries. -/
def scan : Prog isa := .seq (.block [.li .r8 16]) (.loop (.block (scanBody c)) (.nonzero .d .r8))

/-- Where `r30` is kept: past where `Cfg.winFn` keeps `r31` and `lr`. -/
def at30 : Nat := c.mulAtLr + 8

/-- `O = 16 P`: four doublings, `P = O` after each but the last (a loop
over `r30`, `P = O` after each, so the last copy is harmless). -/
def quad : Prog isa :=
  .seq (.block [.li .r30 4])
    (.loop (.seq (.block [.subi .r30 .r30 1]) (.seq (dbl c) (.block (cp c (pP c) (oP c))))) (.nonzero .d .r30))

/-- One window, `R` held in `O`: `r31 -= 1`, `P = O`, four doublings, the
entry of the nibble to `Q`, and `O = P + Q`. -/
def step : Prog isa :=
  .seq (.block (decCounter :: cp c (pP c) (oP c))) <| .seq (quad c) <|
  .seq (.block (nibble c)) <| .seq (scan c) (add c)

/-- The windows' body: `a`, `3 b` and `r30` kept, the table, `O = (0 : 1 : 0)`,
the windows, then `R = O` and `r30` restored. -/
def body : Prog isa :=
  .seq (.block (copy c.n (aAt c.n) (c.sl AP) ++ copy c.n (b3At c.n) (c.sl B3P) ++
    [.store .d .r30 wb (at30 c)])) <|
  .seq (build c) <| .seq (.block (cp c (oP c) (c.pt ZERO ONEP ZERO) ++ [.li .r31 (16 * c.n)])) <|
  .seq (.loop (step c) more) (.block (cp c (c.pt RX RY RZ) (oP c) ++ [.load .d .r30 wb (at30 c)]))

/-- `R = [k]P` for `P` affine at the slots `px`, `py`: `P` copied to the
point functions' `Q`, then a call of `vg_<curve>_windows`. -/
def mulAt (px py : Nat) : Prog isa :=
  .seq (.block (cp c (qP c) (c.pt px py ONEP))) (c.winCall (body c))

end Cfg

end VG.Impl.Ecdsa.PPC64LE.WindowP
