module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.LazyP521

/-!
# Short Weierstrass curves on x86-64: windows in Jacobian coordinates

The window method of `Window.lean` (the same recoding, table selection and
negation), but keeping `R` in Jacobian coordinates from one window to the
next, and adding the entries by the mixed addition (`maddJ`, 11 products),
which saves each window the conversions into Jacobian coordinates and back
and the complete addition's 29 field additions and 3 of its products.

The table of `Window.lean` (`build`, projective) is brought into affine
coordinates by one inversion (`normTbl`, Montgomery's trick: the prefix
products of the entries' `Z`, the inversion `inv` of the last, then back
from entry `8`, entries `8` to `3` in a loop where the products are calls,
`backL`). For a curve whose points all have order `n` (prime), an
iteration's addition `[16 e]P + [d]P` for `|d| ≤ 8` has operands that are
neither equal nor opposite, unless one of them is `O`, as long as
`16 e + 8 < n`: which holds of every digit but the last. So each iteration
but the last (`stepJ`) adds the entry by the mixed addition (into `D`), then
keeps it, or `E` where `R` is `O`, or `R` where `E` is `O` (`selSum`, by
masks of their `Z` being zero). The last digit's iteration only doubles, in
the loop too, so that the doublings are there once; after the loop
(`stepLast`) its entry is added by the complete formulas, `R` into projective
coordinates first (`toProjR`), so `R` ends in projective coordinates as in
`window`.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86_64

open VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass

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

/-- `o = a [b]` for `b` a slot of the table: a product of nine words calls
`vg_p521_mul_mod_p`, whose operands may lie above its own working space, as
the table does. -/
def mulTb (o a b : Nat) : Prog isa := fprogB K.M [.mul o a b]

/-- `[x] = [x] d` for `x` a slot of the table. -/
def mulTx (x d : Nat) : Prog isa := fprogB K.M [.mul x x d]

/-- `c_{i+2} = c_{i+1} Z_{i+2}`. -/
def prodStep (i : Nat) : Prog isa := mulTb K (prodSl K (i + 2)) (prodSl K (i + 1)) (K.tblPt (i + 2)).z

/-- Entry `m ≥ 2` into affine coordinates, from `c_m^(p-2)` in `E.x`:
`D.x = c_m^(p-2) c_{m-1} = Z_m^(p-2)`, `E.x = c_m^(p-2) Z_m = c_{m-1}^(p-2)`,
and `X`, `Y` times `D.x`. -/
def backStep (m : Nat) : Prog isa :=
  .seq (fprogB K.M [.mul K.D.x K.E.x (prodSl K (m - 1))]) <|
  .seq (mulTb K K.E.x K.E.x (K.tblPt m).z) <|
  .seq (mulTx K (K.tblPt m).x K.D.x) (mulTx K (K.tblPt m).y K.D.x)

/-- Entry `1`, by `E.x = Z_1^(p-2)`. -/
def backOne : Prog isa := .seq (mulTx K (K.tblPt 1).x K.E.x) (mulTx K (K.tblPt 1).y K.E.x)

/-- An offset of a product by a call: `.inl o`, the offset `o`, or
`.inr (k3, d)`: `rbx + d`, or `3 rbx + d` if `k3`. -/
abbrev ArgL := Nat ⊕ (Bool × Nat)

/-- The offset `x` into `r`: `mov r32, o`, `lea r64, [rbx + d]` or
`lea r64, [rbx + 2 rbx + d]`. -/
def argL (r : Reg) : ArgL → Instr
  | .inl o => .mov32 r (.imm (BitVec.ofNat 32 o))
  | .inr (false, d) => .lea r { base := .rbx, disp := d }
  | .inr (true, d) => .lea r { base := .rbx, index := some .rbx, scale := 2, disp := d }

/-- `Mont.mulCall`, with offsets that may be `rbx` or `3 rbx` plus a constant (`ArgL`). -/
def mulCallL (f : String) (body : Prog isa) (o a b : ArgL) : Prog isa :=
  .seq (.block [argL .rsi o, argL .rdx a, argL .rcx b]) (.call f body)

/-- Coordinate `c` of entry `m` is `3 rbx` plus this, for `rbx` at `c_{m-1}`
(`t0 + 8 n (m - 3)`, `3 ≤ m ≤ 8`). -/
def tblD (c : Nat) : Nat := K.tbl + 48 * K.M.n + 8 * K.M.n * c - 3 * K.S.t0

/-- Whether `c_2 … c_7` are `t0 … t5` one after the other, the table past
three times `t0`, and `t0` past `8 n`: what `backStepL` addresses them by. -/
def layoutL : Bool :=
  K.S.t1 == K.S.t0 + 8 * K.M.n && K.S.t2 == K.S.t0 + 16 * K.M.n && K.S.t3 == K.S.t0 + 24 * K.M.n &&
    K.S.t4 == K.S.t0 + 32 * K.M.n && K.S.t5 == K.S.t0 + 40 * K.M.n && decide (8 * K.M.n ≤ K.S.t0) &&
    decide (3 * K.S.t0 ≤ K.tbl + 48 * K.M.n)

/-- Whether the products of `backStep m` are calls of `vg_<curve>_mul_mod_p`
(`Mont.lowArgs`). -/
def backLowL (m : Nat) : Bool :=
  Mont.lowArgs K.M.n K.D.x K.E.x (prodSl K (m - 1)) && Mont.lowArgs K.M.n K.E.x K.E.x (K.tblPt m).z &&
    Mont.lowArgs K.M.n (K.tblPt m).x (K.tblPt m).x K.D.x && Mont.lowArgs K.M.n (K.tblPt m).y (K.tblPt m).y K.D.x

/-- The function of the products (`Mont.callOf`), if every product of
`backStep m` for `3 ≤ m ≤ 8` is a call of it (`backLowL`), `M` has no other
(`Mod.fn`), and the slots are laid out for the loop (`layoutL`). -/
def callL : Option (String × Prog isa) :=
  match Mont.callOf K.M with
  | some fb => if K.M.fn.isNone && layoutL K && (List.range 6).all (fun i => backLowL K (8 - i)) then some fb
      else none
  | none => none

/-- `backStep m`, for `3 ≤ m ≤ 8`, by calls of `f` (`body`), from `rbx` at
`c_{m-1}`: entry `m`'s slots at `3 rbx` plus a constant (`tblD`); then `rbx`
at `c_{m-2}`, compared with the slot below `c_2`. -/
def backStepL (f : String) (body : Prog isa) : Prog isa :=
  progs [mulCallL f body (.inl K.D.x) (.inl K.E.x) (.inr (false, 0)),
    mulCallL f body (.inl K.E.x) (.inl K.E.x) (.inr (true, tblD K 2)),
    mulCallL f body (.inr (true, tblD K 0)) (.inr (true, tblD K 0)) (.inl K.D.x),
    mulCallL f body (.inr (true, tblD K 1)) (.inr (true, tblD K 1)) (.inl K.D.x),
    .block [.alu .sub .rbx (.imm (BitVec.ofNat 32 (8 * K.M.n))),
      .alu .cmp .rbx (.imm (BitVec.ofNat 32 (K.S.t0 - 8 * K.M.n)))]]

/-- The entries' `X` and `Y` by their `Z^(p-2)`, from entry `8` down to `2`:
where the products are calls (`callL`), entries `8` down to `3` in a loop
over `rbx` (`backStepL`), whose calls dominate its cost, then entry `2`;
else written out. -/
def backL : Prog isa :=
  match callL K with
  | some (f, body) => .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (prodSl K 7)))])
      (.seq (.loop (backStepL K f body) .ne) (backStep K 2))
  | none => seqRange (fun i => backStep K (8 - i)) 7

/-- The table into affine coordinates, by one inversion (Montgomery's
trick): `Z_1` copied into `D.z`, the prefix products, `inv` (`E.x =
R.z^(p-2)`), the entries' `X` and `Y` by their `Z^(p-2)` from entry `8`
(`backL`), and every `Z` one. -/
def normTbl (inv : Prog isa) : Prog isa :=
  .seq (.block (copy K.M.n K.D.z (K.tblPt 1).z)) <| .seq (seqRange (prodStep K) 7) <| .seq inv <|
  .seq (backL K) <| .seq (backOne K) <|
  .block ((List.range 8).flatMap fun i => setConst K.M.n (K.tblPt (i + 1)).z K.one)

/-- A pair of Jacobian doublings, `a` into `b` and back, with the public
count in the bits above the window index in `rbx`, as `jacPair`. -/
def jacPairOn (a b : Pt) : Prog isa :=
  .seq (fprogB K.M (double K a b)) <|
  .seq (fprogB K.M (double K b a)) <|
  .block [.alu .sub .rbx (.imm 4096), .alu .cmp .rbx (.imm 4096)]

/-- A doubling `D = 2 R`, its code wrapped by `w` (a call of a function, as
emitted, or itself), then `R = D`, with the public count in the bits above the
window index in `rbx`. -/
def dblCopy (w : Prog isa → Prog isa) : Prog isa :=
  .seq (w (fprogB K.M (double K K.R K.D))) <|
  .block (copyPt K.M.n K.R K.D ++ [.alu .sub .rbx (.imm 4096), .alu .cmp .rbx (.imm 4096)])

/-- `R = 16 R` in Jacobian coordinates: four doublings into `D`, each copied
back to `R` (`dblCopy`), so that the code of one doubling serves all four. -/
def quadG (w : Prog isa → Prog isa := id) : Prog isa :=
  .seq (.block [.alu .add .rbx (.imm 16384)]) (.loop (dblCopy K w) .ae)

/-- `R = 16 R` in Jacobian coordinates: `quadLazy` for P-521 with BMI2 and ADX,
else `quadG`, its doublings wrapped by `w`. -/
def quadJ (w : Prog isa → Prog isa := id) : Prog isa := if lazyOk K then quadLazy K else quadG K w

/-- The mask `rdx` of `[z] = 0` (all ones if it is), as `zeroMask`. -/
def zmask (z : Nat) : List Instr :=
  ([.mov .rdx (.mem (sc z))] : List Instr) ++ (((List.range (K.M.n - 1)).map fun j => .alu .or .rdx (.mem (sc (z + 8 * (j + 1))))) : List Instr) ++
  ([.alu .cmp .rdx (.imm 1), .alu .sbb .rdx (.reg .rdx)] : List Instr)

/-- After the Jacobian addition into `D`: `D = R` where `E` is `O`, then
`R = E` where `R` is `O`, else `D` (the masks in `rcx`). -/
def selSum : List Instr :=
  zmask K K.E.z ++ [.mov .rcx (.reg .rdx)] ++ selPt K.M.n K.D K.D K.R ++
    zmask K K.R.z ++ [.mov .rcx (.reg .rdx)] ++ selPt K.M.n K.R K.D K.E

/-- `R = R + E` for an affine `E`, by the mixed addition, unless `R` and `E`
are equal but not `O`. -/
def sumJ : Prog isa :=
  .seq (maddP K) (.block (selSum K))

/-- The digit of window `rbx`, the entry it selects from the table, and the entry negated
for a negative digit, as a call of a function that the loop and the last iteration share
(and, as no product is in it, the code with and without BMI2 and ADX). -/
def entryC : Prog isa := .call "vg_p521_win_entry" (.block (((tc K).digit ++ select K) ++ (tc K).negY))

/-- Iteration `j = rbx - 1` (with `rbx` counting down from `J`):
`R = 16 R + [d_j]P` in Jacobian coordinates, but `R = 16 R` for `j = 0`
(the counter is public), whose digit `stepLast` adds; then `ZF` of `rbx = 0`. -/
def stepJ (w : Prog isa → Prog isa := id) : Prog isa :=
  .seq (.block [.alu .sub .rbx (.imm 1)]) <|
  .seq (quadJ K w) <|
  .seq (.block [.alu .test .rbx (.reg .rbx)]) <|
  .seq (.ite .e (.block []) (.seq (entryC K) (sumJ K))) <|
  .block [.alu .test .rbx (.reg .rbx)]

/-- `R` from Jacobian into projective coordinates `(XZ : Y : Z³)` (through
`D`), with `Y` Montgomery's one where `Z` (so `Z³`) is zero. -/
def toProjR : Prog isa :=
  .seq (fprogB K.M (fromJ K.S K.R (zeroPt K) K.D)) <|
  .block (copyPt K.M.n K.R K.D ++ zmask K K.R.z ++ (List.range K.M.n).flatMap (ySelWord K))

/-- The end of the last iteration, `j = 0`, after the loop's doublings (with
`rbx = 0`): `R` into projective coordinates, and its sum with the entry
(affine, so projective too) by the complete formulas (`add`, written out
unless a caller calls part of it). -/
def stepLast (add : Prog isa := fprogB K.M (rcb3 K.S K.R K.E K.D)) : Prog isa :=
  .seq (toProjR K) <|
  .seq (entryC K) <|
  .seq add (.block (copyPt K.M.n K.R K.D))

/-- `[k]P` into `R`, for the table of the bits of `k + offset J` at `K.bits`
(`J ≥ 2`), with `inv` leaving `R.z^(p-2)` in `E.x`; `addB` and `addL` are the
complete additions of the table and of the last iteration (`build`,
`stepLast`). -/
def windowJ (inv : Prog isa) (addB : Prog isa := fprogB K.M (rcb3 K.S K.E K.P K.D))
    (addL : Prog isa := fprogB K.M (rcb3 K.S K.R K.E K.D)) (w : Prog isa → Prog isa := id) : Prog isa :=
  .seq (build K addB) <| .seq (normTbl K inv) <| .seq (.block (init K)) <| .seq (.loop (stepJ K w) .ne) (stepLast K addL)

/-- `o = p + q` by the complete formulas (`rcb3`), its last 30 operations, which
read only the temporaries and `o`, a call of the function `fn`: additions
into the same `o` share them. -/
def rcb3Call (fn : String) (p q o : Pt) : Prog isa :=
  progs (((rcb3 K.S p q o).take 15).map (opProg K.M) ++ [.call fn (fprogB K.M ((rcb3 K.S p q o).drop 15))])

end WinCfg

end VG.Impl.Weierstrass.X86_64
