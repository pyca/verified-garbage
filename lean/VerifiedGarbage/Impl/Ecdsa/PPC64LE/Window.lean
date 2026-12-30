module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TComb
public import VerifiedGarbage.Impl.Ecdsa.PPC64LE

/-!
# `[k]P` by four-bit windows, on PPC64LE

`R = [k]P` for a curve with `a = -3`, on the signature's layout of the
working space (`Impl/Ecdsa/PPC64LE.lean`), in place of the ladder over every
bit, as on RISC-V (`Impl/Ecdsa/RISCV64/Window.lean`): `P` affine at the slots
`gx`, `gy` (and `ONEP` for `Z = 1`), `b` in Montgomery's form at the slot
`bp`, `k`'s bits in the table of bits at `bitsAt n 0` (one byte each), and the
result in `R`.

1. The table of `[e]P` for `e < 16`, past the tables of bits (`entry e`,
   `24 n` bytes each, from `bitsAt n 3`): `O = (0 : 1 : 0)` and
   `P = (x : y : 1)` copied in, then `D = P` and, for `e` from 2 to 15,
   `T = D + P` by the complete addition for `a = -3` (`rcb3`), copied to
   entry `e` and to `D`: a loop over the counter `r31 = 15 - e`, the entry's
   address `r5 = r3 + entry 15 - 24 n r31` (`entPtr`).
2. From `R = O`, for the windows `j` from `16 n - 1` down to 0 (the counter
   `r31 = j + 1`, then `j`), `R = 16 R + [k_j]P` for the nibble `k_j` of `k`:
   * `R = 16 R` (`quad`): `R` in Jacobian coordinates in `D` (`toJ`), four
     doublings between `D` and `T` (`dblJ`, dbl-2001-b), back in projective
     coordinates in `R` (`fromJ`), and `Y = 1` where `Z = 0` (the double of
     `O`);
   * the nibble into `r9` (`nibble`: its four bits from the table of bits,
     at `4 j` from it, by Horner's rule), and every entry `e` scanned, in a
     loop over `r7 = e` (`scan`): its bytes, 16 at a time, selected into the
     comb's vector registers (`TCombCfg.accV`) under the mask of `k_j = e`,
     so that they hold entry `k_j`, stored to `D` after the loop; this
     selection is a function of its own (`selectCall`), which every curve
     with as many words calls;
   * `T = R + D` by the complete addition, copied to `R`.

The field operations are calls of the functions of `p`
(`Impl/Weierstrass/PPC64LE/Call.lean`). The only branches are on counters,
and every address is `r3` plus a constant, plus `4 j` for the nibble's bits
or `24 n` times a counter for the table:
only the pointer may affect timing. The registers written are `r31`, those
the calls write (`r0`, `r4`–`r12`) and the scan's vector registers.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.PPC64LE.Window

open VG.PPC64LE VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Ecdsa.PPC64LE

namespace Cfg

variable (c : Impl.Ecdsa.PPC64LE.Cfg)

/-- The table's start: past the three tables of bits. -/
def tblAt : Nat := bitsAt c.n 3

/-- The bytes of an entry. -/
def eb : Nat := 24 * c.n

/-- Entry `e` of the table. -/
def entry (e : Nat) : Pt := ⟨tblAt c + eb c * e, tblAt c + eb c * e + 8 * c.n, tblAt c + eb c * e + 16 * c.n⟩

/-- The complete addition's slots, with `b R mod p` at the slot `bp` (`rcb3`
reads it as `S.b3`). -/
def slots (bp : Nat) : RcbSlots :=
  ⟨c.sl AP, c.sl bp, c.sl T0, c.sl T1, c.sl T2, c.sl T3, c.sl T4, c.sl T5⟩

/-- Zero, as a point (`toJ` and `fromJ` add zero to copy). -/
def zeroPt : Pt := c.pt ZERO ZERO ZERO

/-- `R`, `D` and `T`. -/
def rPt : Pt := c.pt RX RY RZ
def dPt : Pt := c.pt DX DY DZ
def tPt : Pt := c.pt TX TY TZ

/-- `o = p`. -/
def copyPt (o p : Pt) : List Instr := Point.copyPt c.n o p

/-- `[r5 + o] = [a]`, `k` 64-bit words, through `r4`. -/
def copyTo : Nat → Nat → Nat → List Instr
  | 0, _, _ => []
  | k + 1, o, a => [.load .d .r4 wb a, .store .d .r4 .r5 o] ++ copyTo k (o + 8) (a + 8)

/-- `r5` at entry `E - 1 - r31` of a table of `E` entries, through `r6`:
`r3 + entry (E - 1) - 24 n r31`. -/
def entPtr (E : Nat) : List Instr :=
  [.li .r6 (eb c), .mul .r6 .r6 .r31, .addi .r5 wb (tblAt c + eb c * (E - 1)), .sub .r5 .r5 .r6]

/-- `T` to entry `E - 1 - r31` (through `r5`) and to `D`. -/
def storeT (E : Nat) : List Instr :=
  entPtr c E ++ copyTo c.n 0 (tPt c).x ++ copyTo c.n (8 * c.n) (tPt c).y ++
    copyTo c.n (16 * c.n) (tPt c).z ++ copyPt c (dPt c) (tPt c)

/-- One addition of a table of `E` entries, by the addition `add` (`T = D + G`):
`r31 -= 1`, `T = D + G`, copied to entry `E - 1 - r31` and to `D`. -/
def addStep (add : Prog isa) (E : Nat) : Prog isa :=
  .seq (.block [decCounter]) (.seq add (.block (storeT c E)))

/-- A table of `E` entries: `O`, `P`, and `[e]P` for `e = 2 … E - 1`, by the
addition `add` (`T = D + G`), from `D = P`, in a loop over `r31` from
`E - 2`. -/
def buildWith (gx gy : Nat) (add : Prog isa) (E : Nat) : Prog isa :=
  .seq (.block (copyPt c (entry c 0) (c.pt ZERO ONEP ZERO) ++ copyPt c (entry c 1) (c.pt gx gy ONEP) ++
    copyPt c (dPt c) (c.pt gx gy ONEP) ++ [.li .r31 (E - 2)]))
    (.loop (addStep c add E) more)

/-- The table's additions unrolled, by the addition `add` (`T = D + G`):
`T` copied to entry `e + 2` and to `D`, for `e` from 0 up to `e`. -/
def addsWith (add : Prog isa) : Nat → Prog isa
  | 0 => .block []
  | e + 1 => .seq (addsWith add e) (.seq add (.block (copyPt c (entry c (e + 2)) (tPt c) ++ copyPt c (dPt c) (tPt c))))

/-- `buildWith` with the additions unrolled, for a table where the loop
measured slower (brainpoolP512r1's eight entries). -/
def buildU (gx gy : Nat) (add : Prog isa) (E : Nat) : Prog isa :=
  .seq (.block (copyPt c (entry c 0) (c.pt ZERO ONEP ZERO) ++ copyPt c (entry c 1) (c.pt gx gy ONEP) ++
    copyPt c (dPt c) (c.pt gx gy ONEP)))
    (addsWith c add (E - 2))

/-- The table: `O`, `P`, and `[e]P` for `e = 2 … 15`. -/
def build (gx gy bp : Nat) : Prog isa :=
  buildWith c gx gy (fprog c.SP (rcb3 (slots c bp) (dPt c) (c.pt gx gy ONEP) (tPt c))) 16

/-- `R = 16 R`: to Jacobian coordinates in `D`, four doublings between `D`
and `T`, back to `R`, then `Y = 1` where `Z` is zero (the mask of `Z ≠ 0`
in `r10`). -/
def quad (bp : Nat) : Prog isa :=
  let S := slots c bp
  progs [fprog c.SP (toJ S (rPt c) (zeroPt c) (dPt c)), fprog c.SP (dblJ S (dPt c) (tPt c)),
    fprog c.SP (dblJ S (tPt c) (dPt c)), fprog c.SP (dblJ S (dPt c) (tPt c)),
    fprog c.SP (dblJ S (tPt c) (dPt c)), fprog c.SP (fromJ S (dPt c) (zeroPt c) (rPt c)),
    .block (c.nonzero (c.sl RZ) ++ [mov .r10 .r5] ++ sel c.n (c.sl RY) (c.sl ONEP) (c.sl RY))]

/-- The nibble `k_j` into `r9`, for `j` in `r31`: its bits, bytes `4 j + i`
of the table of bits (through `r4 = r3 + 4 j` and `r5`), by Horner's rule. -/
def nibble : List Instr :=
  [.lsl .r4 .r31 2, .add .r4 wb .r4, .lbz .r9 .r4 (bitsAt c.n 0 + 3),
    .add .r9 .r9 .r9, .lbz .r5 .r4 (bitsAt c.n 0 + 2), .add .r9 .r9 .r5,
    .add .r9 .r9 .r9, .lbz .r5 .r4 (bitsAt c.n 0 + 1), .add .r9 .r9 .r5,
    .add .r9 .r9 .r9, .lbz .r5 .r4 (bitsAt c.n 0), .add .r9 .r9 .r5]

/-- The 16-byte chunks that hold an entry: for an odd `n`, the last one
reads 8 bytes past it. -/
def chunks : Nat := (3 * c.n + 1) / 2

/-- The table's address in `r8`, the accumulators zero, and `r7 = 0`. -/
def scanInit : List Instr :=
  .addi .r8 wb (tblAt c) ::
    (List.range (chunks c)).map (fun i => .vop (.logic .xor (TCombCfg.accV i) (TCombCfg.accV i) (TCombCfg.accV i))) ++
    [.li .r7 0]

/-- `r8` back by the 8 bytes read past an entry, for an odd `n`. -/
def scanBack : List Instr := if c.n % 2 = 0 then [] else [.subi .r8 .r8 8]

/-- Entry `r7` of a table of `E`, at `r8`: selected into the accumulators
under the mask of `r9 = r7`, then `r8` at the next one, `r7 += 1` and
`r6 = r7 - E`. -/
def scanBody (E : Nat) : List Instr :=
  TCombCfg.eqMask .r7 ++ TCombCfg.vMask ++ (List.range (chunks c)).flatMap TCombCfg.selectChunk ++
    (scanBack c ++ [.addi .r7 .r7 1, .subi .r6 .r7 E])

/-- Entry `r9` of a table of `E` entries to `D`, every entry read; for an odd
`n`, the 8 bytes after it too (to `T`, which the addition overwrites). -/
def scan (E : Nat) : Prog isa :=
  .seq (.block (scanInit c)) (.seq (.loop (.block (scanBody c E)) (.nonzero .d .r6))
    (.block (TCombCfg.accStore (chunks c) (dPt c).x)))

/-- Entry `k_j` to `D`: the nibble, then the sixteen entries scanned. -/
def select : Prog isa := .seq (.block (nibble c)) (scan c 16)

/-- The name of `select` as a function of its own: its code depends only on
the number of words `n` (the layout of the working space is every curve's),
so the curves with as many words call one function. Each name is a literal,
which the kernel compares without evaluating a string's construction. -/
def selectName : String :=
  match c.n with
  | 3 => "vg_ec_window_select_n3"
  | 4 => "vg_ec_window_select_n4"
  | 5 => "vg_ec_window_select_n5"
  | 6 => "vg_ec_window_select_n6"
  | 7 => "vg_ec_window_select_n7"
  | _ => "vg_ec_window_select"

/-- `select`, called. -/
def selectCall : Prog isa := .call (selectName c) (select c)

/-- One window: `r31 -= 1`, `R = 16 R`, the entry `D` of the nibble, and
`R = R + D` (through `T`). -/
def step (bp : Nat) : Prog isa :=
  .seq (.block [decCounter]) <|
  .seq (quad c bp) <|
  .seq (selectCall c) <|
  .seq (fprog c.SP (rcb3 (slots c bp) (rPt c) (dPt c) (tPt c))) (.block (copyPt c (rPt c) (tPt c)))

/-- The number of windows of `k`. -/
def windows : Nat := 16 * c.n

/-- `R = [k]P`: the table, `R = O`, then the windows. -/
def mul (gx gy bp : Nat) : Prog isa :=
  .seq (build c gx gy bp) <|
  .seq (.block (copyPt c (rPt c) (c.pt ZERO ONEP ZERO) ++ [.li .r31 (windows c)]))
    (.loop (step c bp) more)

end Cfg

end VG.Impl.Ecdsa.PPC64LE.Window
