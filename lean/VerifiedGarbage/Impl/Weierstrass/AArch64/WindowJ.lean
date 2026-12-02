module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.Window
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombJ

/-!
# Short Weierstrass curves on AArch64: windows in Jacobian coordinates

The window method of `Window.lean` (the same recoding, table, selection and
negation), but keeping `R` in Jacobian coordinates from one window to the
next, and adding the entries by the mixed addition (`maddJ`, 8 products and
3 squares), which saves each window the conversions into Jacobian
coordinates and back and the complete addition: as `windowJ` on x86-64
(`Impl/Weierstrass/X86_64/WindowJ.lean`).

The table of `Window.lean` (`build`, projective) is brought into affine
coordinates by one inversion (`normTbl`, Montgomery's trick: the prefix
products of the entries' `Z`, the inversion `inv` of the last, then back
from entry `8`). For a curve whose points all have order `n` (prime), an
iteration's addition `[16 e]P + [d]P` for `|d| ≤ 8` has operands that are
neither equal nor opposite, unless one of them is `O`, as long as
`16 e + 8 < n`: which holds of every digit but the last
(`Proof/Weierstrass/WindowJ.lean`). So each iteration but the last
(`stepJ`) adds the entry by the mixed addition (into `D`), then keeps it,
or `E` where `R` is `O`, or `R` where `E` is `O` (`selSum`, by masks of their
`Z` being zero). The last digit's iteration (`stepLast`) adds by the
complete formulas, `R` into projective coordinates first (`toProjR`), so `R`
ends in projective coordinates as in `window`.

The digits stay secret as in `window`: every entry's every word is loaded
and masked, and the sums are chosen by masks. The counter `x19` (its low
half the window, its high half the doublings) is public, as are every
address and branch.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.AArch64

open VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass

namespace WinCfg

variable (K : WinCfg)

/-- The prefix products of the table's `Z`, `c_m = Z_1 ⋯ Z_m`: `c_1` a copy
of `Z_1` in `D.z`, `c_2 … c_7` in the addition's temporaries, `c_8` in
`R.z`. -/
def prodSl : Nat → Nat
  | 2 => K.S.t0
  | 3 => K.S.t1
  | 4 => K.S.t2
  | 5 => K.S.t3
  | 6 => K.S.t4
  | 7 => K.S.t5
  | 8 => K.R.z
  | _ => K.D.z

/-- Pieces `0 … N - 1` of code, in order. -/
def seqRange (f : Nat → Prog isa) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq (seqRange f i) (f i)

/-- A call of `name`, whose code is `body`, the link kept in lane 0 of `v`, which `body` does
not write. -/
def callKept (v : VReg) (name : String) (body : Prog isa) : Prog isa :=
  .seq (.block [.vop (.ins .d2 v 0 .x30)]) (.seq (.call name body) (.block [.umov .x .x30 v 0]))

/-- `x1` at the slot `x` (a slot of the table may be past the offsets `add` encodes). -/
def tblPtr (x : Nat) : List Instr := [.movz .x .x1 (BitVec.ofNat 16 x) 0, .add .x .x1 .x0 .x1]

/-- `D.y` from the `n` words at `x1`. -/
def loadBody : Prog isa :=
  .block ((List.range K.M.n).flatMap fun i => [.ldr .x .x4 .x1 (8 * i), st .x4 (K.D.y + 8 * i)])

/-- The `n` words at `x1` from `D.y`. -/
def storeBody : Prog isa :=
  .block ((List.range K.M.n).flatMap fun i => [ld .x4 (K.D.y + 8 * i), .str .x .x4 .x1 (8 * i)])

/-- The functions that copy a slot of the table into `D.y` and back. -/
structure TblFns where
  load : String
  store : String

/-- `D.y = [x]` for a slot of the table, inline or by `F`'s function. -/
def loadTbl (F : Option TblFns) (x : Nat) : Prog isa :=
  match F with
  | some F => .seq (.block (tblPtr x)) (callKept .v31 F.load (loadBody K))
  | none => .block (copy K.M.n K.D.y x)

/-- `[x] = D.y` for a slot of the table, inline or by `F`'s function. -/
def storeTbl (F : Option TblFns) (x : Nat) : Prog isa :=
  match F with
  | some F => .seq (.block (tblPtr x)) (callKept .v31 F.store (storeBody K))
  | none => .block (copy K.M.n x K.D.y)

/-- `o = a [b]` for `b` a slot of the table, copied into `D.y` first. -/
def mulTb (F : Option TblFns) (o a b : Nat) : Prog isa :=
  .seq (loadTbl K F b) (fprogB K.M [.mul o a K.D.y])

/-- `[x] = [x] d` for `x` a slot of the table, through `D.y`. -/
def mulTx (F : Option TblFns) (x d : Nat) : Prog isa :=
  .seq (loadTbl K F x) <| .seq (fprogB K.M [.mul K.D.y K.D.y d]) (storeTbl K F x)

/-- `c_{i+2} = c_{i+1} Z_{i+2}`. -/
def prodStep (F : Option TblFns) (i : Nat) : Prog isa := mulTb K F (prodSl K (i + 2)) (prodSl K (i + 1)) (K.tblPt (i + 2)).z

/-- Entry `m ≥ 2` into affine coordinates, from `c_m^(p-2)` in `E.x`:
`D.x = c_m^(p-2) c_{m-1} = Z_m^(p-2)`, `E.x = c_m^(p-2) Z_m = c_{m-1}^(p-2)`,
and `X`, `Y` times `D.x`. -/
def backStep (F : Option TblFns) (m : Nat) : Prog isa :=
  .seq (fprogB K.M [.mul K.D.x K.E.x (prodSl K (m - 1))]) <|
  .seq (mulTb K F K.E.x K.E.x (K.tblPt m).z) <|
  .seq (mulTx K F (K.tblPt m).x K.D.x) (mulTx K F (K.tblPt m).y K.D.x)

/-- Entry `1`, by `E.x = Z_1^(p-2)`. -/
def backOne (F : Option TblFns) : Prog isa := .seq (mulTx K F (K.tblPt 1).x K.E.x) (mulTx K F (K.tblPt 1).y K.E.x)

/-- The table into affine coordinates, by one inversion (Montgomery's
trick): `Z_1` copied into `D.z`, the prefix products, `inv` (`E.x =
R.z^(p-2)`), the entries' `X` and `Y` by their `Z^(p-2)` from entry `8`, and
every `Z` one. -/
def normTbl (inv : Prog isa) (F : Option TblFns := none) : Prog isa :=
  .seq (.block (copy K.M.n K.D.z (K.tblPt 1).z)) <| .seq (seqRange (prodStep K F) 7) <| .seq inv <|
  .seq (seqRange (fun i => backStep K F (8 - i)) 7) <| .seq (backOne K F) <|
  .block ((List.range 8).flatMap fun i => setConst K.M.n (K.tblPt (i + 1)).z K.one)

/-- `R = 4R`: the doubling `dd` in place twice, or the field program's from `R` into `D`
and back. -/
def dblTwice (dd : Option (Prog isa)) : Prog isa :=
  match dd with
  | some d => .seq d d
  | none => .seq (fprogB K.M (double K K.R K.D)) (fprogB K.M (double K K.D K.R))

/-- A pair of Jacobian doublings, then the count in
the high half of `x19` less one, into `x2`, as `dbl2`. -/
def jacPair (dd : Option (Prog isa)) : Prog isa :=
  .seq (dblTwice K dd) <|
  .block [.movz .x .x2 1 2, .sub .x .x19 .x19 .x2, .lsr .x .x2 .x19 32]

/-- `R = 16 R` in Jacobian coordinates: two pairs of doublings between `R`
and `D`. -/
def quadJ (dd : Option (Prog isa) := none) : Prog isa :=
  .seq (.block [.movz .x .x2 2 2, .add .x .x19 .x19 .x2]) (.loop (jacPair K dd) (.nonzero .x .x2))

/-- After the Jacobian addition into `D`: `D = R` where `E` is `O`, then
`R = E` where `R` is `O`, else `D` (the masks of `Z ≠ 0`, `nzMask`, in
`x3`). -/
def selSum : List Instr :=
  nzMask K.M.n K.E.z ++ selPt K.M.n K.D K.R K.D ++ nzMask K.M.n K.R.z ++ selPt K.M.n K.R K.E K.D

/-- `D = R + E` by the mixed addition: its field program by `fprogB`, or the
block `ma` gives. -/
def maddRD (ma : Option (Prog isa)) : Prog isa :=
  match ma with
  | some m => m
  | none => fprogB K.M (maddJ K.S K.R K.E K.D)

/-- `R = R + E` for an affine `E`, by the mixed addition (`maddRD`), unless
`R` and `E` are equal but not `O`. -/
def sumJ (ma : Option (Prog isa) := none) : Prog isa :=
  .seq (maddRD K ma) (.block (selSum K))

/-- The selection of digit `x19`'s entry into `E`: `sl` if given, else the
digit's masks and `select`. -/
def selOf (sl : Option (List Instr)) : List Instr :=
  match sl with
  | some c => c
  | none => digit K.bits ++ select K

/-- The entry of digit `x19` into `E` (by `selOf`), its `y` negated for a
negative digit. -/
def entry (sl : Option (List Instr) := none) : List Instr :=
  selOf K sl ++ negY K.M K.neg K.zero K.E.y K.bits

/-- The body of `entryOf`. -/
def entryBody (sl : Option (List Instr)) : Prog isa := .block (entry K sl)

/-- `entry`, inline or a call of the function `en`. -/
def entryOf (en : Option String) (sl : Option (List Instr)) : Prog isa :=
  match en with
  | some name => callKept .v29 name (entryBody K sl)
  | none => entryBody K sl

/-- The pointers to a shared sum's result and operands, for fields of `n` words. -/
def linO (n : Nat) : Reg := if n = 9 then .x5 else .x15
def linA (n : Nat) : Reg := if n = 9 then .x3 else .x1
def linB (n : Nat) : Reg := if n = 9 then .x4 else .x3

/-- The field's sum or (`sb`) difference through the pointers. -/
def linFn (M : Mod) (sb : Bool) : Prog isa :=
  .block (match P521.supported M, sb with
    | true, false => Mont.AArch64.P521.addR (linO 9) (linA 9) (linB 9)
    | true, true => Mont.AArch64.P521.subR (linO 9) (linA 9) (linB 9)
    | false, false => Mont.AArch64.addR M (linO M.n) (linA M.n) (linB M.n)
    | false, true => Mont.AArch64.subR M (linO M.n) (linA M.n) (linB M.n))

/-- A call of the sum or difference, which does not keep the link. -/
def linCall (f : String) (M : Mod) (sb : Bool) (o a b : Nat) : Prog isa :=
  .seq (.block [.addImm .x (linO M.n) .x0 o, .addImm .x (linA M.n) .x0 a, .addImm .x (linB M.n) .x0 b])
    (.call f (linFn M sb))

/-- Whether `linCall` is for the field and the slots. -/
def linFits (M : Mod) (o a b : Nat) : Bool :=
  (M.n == 6 || P521.supported M) && (o < 4096 && a < 4096 && b < 4096)

/-- The functions of a field's sums and differences. -/
structure LinFns where
  add : String
  sub : String

/-- A field operation, a call for a sum or difference. -/
def opLin (F : LinFns) (M : Mod) : FOp → Prog isa
  | .add o a b => if linFits M o a b then linCall F.add M false o a b else .block (opCode M (.add o a b))
  | .sub o a b => if linFits M o a b then linCall F.sub M true o a b else .block (opCode M (.sub o a b))
  | op => opProg M op

/-- The operations of the complete addition `D = R + E`, its sums and differences calls. -/
def addLin (F : LinFns) : Prog isa := progs ((rcb3 K.S K.R K.E K.D).map (opLin F K.M))

/-- The operations `ops`: for `F`, their sums and differences are calls, the link kept in `v30`
around them all. -/
def linProg (F : Option LinFns) (M : Mod) (ops : List FOp) : Prog isa :=
  match F with
  | some F => .seq (.block [.vop (.ins .d2 .v30 0 .x30)])
      (.seq (progs (ops.map (opLin F M))) (.block [.umov .x .x30 .v30 0]))
  | none => fprogB M ops

/-- The complete addition `D = R + E`, by `linProg`. -/
def addBody (F : Option LinFns) : Prog isa := linProg F K.M (rcb3 K.S K.R K.E K.D)

/-- `addBody` (whose calls keep their link in `v29`), inline or a call of the function `name`. -/
def addRE (ca : Option String) (F : Option LinFns := none) : Prog isa :=
  match ca with
  | some name => callKept .v31 name (addBody K F)
  | none => addBody K F

/-- The functions that a window calls for what its code has more than once: the complete addition
(whose sums and differences `lin` names), the selection of a digit's entry, and the copies of the
table's slots (`TblFns`). -/
structure Calls where
  add : Option String := none
  lin : Option LinFns := none
  entry : Option String := none
  tbl : Option TblFns := none

/-- Iteration `j = x19 - 1 ≥ 1`: `R = 16 R + [d_j]P` in Jacobian coordinates;
then `x4 = x19 - 1`, zero after the iteration of digit 1. -/
def stepJ (dd : Option (Prog isa) := none) (ma : Option (Prog isa) := none)
    (sl : Option (List Instr) := none) (en : Option String := none) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (quadJ K dd) <| .seq (entryOf K en sl) <|
  .seq (sumJ K ma) (.block [.subImm .x .x4 .x19 1])

/-- `R` from Jacobian into projective coordinates `(XZ : Y : Z³)` (through
`D`), with `Y` Montgomery's one where `Z` (so `Z³`) is zero. -/
def toProjR : Prog isa :=
  .seq (fprogB K.M (fromJ K.S K.R (zeroPt K) K.D)) <|
  .block (copyPt K.M.n K.R K.D ++ zeroMask K.M.n K.R.z ++ (List.range K.M.n).flatMap (ySelWord K))

/-- The last iteration, `j = 0` (with `x19 = 1`): `R = 16 R` in Jacobian
coordinates, `R` into projective coordinates, and its sum with the entry
(affine, so projective too) by the complete formulas. -/
def stepLast (dd : Option (Prog isa) := none)
    (sl : Option (List Instr) := none) (f : Calls := {}) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (quadJ K dd) <| .seq (toProjR K) <| .seq (entryOf K f.entry sl) <|
  .seq (addRE K f.add f.lin) (.block (copyPt K.M.n K.R K.D))

/-- `[k]P` into `R`, in projective coordinates, for the table of the bits of
`k + offset J` at `K.bits` (`J ≥ 2`), with `inv` leaving `R.z^(p-2)` in
`E.x`. The doublings are `dd`'s blocks if given, the mixed additions `ma`'s,
the entries' selections `sl`'s, and what `f` names is called. -/
def windowJ (inv : Prog isa) (dd : Option (Prog isa) := none)
    (ma : Option (Prog isa) := none) (sl : Option (List Instr) := none) (f : Calls := {}) : Prog isa :=
  .seq (build K none (f.add.map fun _ => addRE K f.add f.lin)) <| .seq (normTbl K inv f.tbl) <| .seq (.block (init K)) <|
  .seq (.loop (stepJ K dd ma sl f.entry) (.nonzero .x .x4)) (stepLast K dd sl f)

end WinCfg

end VG.Impl.Weierstrass.AArch64
