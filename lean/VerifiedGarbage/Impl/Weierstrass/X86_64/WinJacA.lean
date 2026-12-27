module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJac

/-!
# Short Weierstrass curves on x86-64: 5-bit windows with an affine table

The window method of `WinJac.lean`, with its table brought into affine
coordinates once it is built, so that each iteration adds the entry by the
mixed addition (`maddJ`, 8 products and 3 squares) rather than by the
Jacobian addition with the entry's cached powers (11 and 3). The code of an
iteration is then also smaller: on some processors the doubling and the
Jacobian addition together no longer fit the instruction cache.

The table is made affine by one inversion (`normA`, Montgomery's trick): the
prefix products of the entries' `Z`, `c_1 = Z_1` and `c_m = c_{m-1} Z_m`,
`c_m` in entry `m`'s `Z²` for `2 ≤ m < 16` (which the window no longer
reads) and `c_16` in `R.z`; then `inv` leaves `c_16^(p-2)` in `E.x`, from
which, for `m = 16` down to `2`, `D.x = c_m^(p-2) c_{m-1} = Z_m^(p-2)`,
`E.x = c_m^(p-2) Z_m = c_{m-1}^(p-2)`, and entry `m`'s `X`, `Y` are
multiplied by `D.x²` and `D.x³`; entry `1`'s by `E.x`'s. Where the products
are calls, entries `16` down to `3` are a loop over `rbx` (`normB`), the
offsets of the calls from it. Then every entry's `Z`, `Z²` and `Z³` is set to Montgomery's one
(`ones`), so that the table still holds Jacobian triples with their powers.

The iterations (`stepA`) are those of `WinJac.lean`, but selecting only the
entry's `X` and `Y` (`selectA`, `T`'s `Z` set to one), with `D = R + T` by
the mixed addition: it is right unless `R = T` (the Jacobian addition's
exception, which the recoding rules out) or `R = O` (where `D = T`, as
before). The top digit is an iteration too, from `R = O` (`initA`) and without
the doublings, so that the code selects an entry in one place.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86_64

open VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass

namespace JacWinCfg

variable (K : JacWinCfg)

/-- Coordinate `c` of entry `m` (from 1): `X`, `Y`, `Z`, `Z²`, `Z³`. -/
def ent (m c : Nat) : Nat := K.tbl + 8 * K.M.n * (5 * (m - 1) + c)

/-- Where the prefix product `c_m` is, `1 ≤ m ≤ 16`: `c_1 = Z_1` in entry
`1`'s `Z`, `c_16` in `R.z`, the others in entry `m`'s `Z²`. -/
def pre (m : Nat) : Nat := if m = 1 then K.ent 1 2 else if m = 16 then K.R.z else K.ent m 3

/-- `c_2 … c_16`. -/
def prodOps : List FOp := (List.range 15).map fun i => .mul (K.pre (i + 2)) (K.pre (i + 1)) (K.ent (i + 2) 2)

/-- Entry `m ≥ 2` into affine coordinates, from `c_m^(p-2)` in `E.x`:
`D.x = c_m^(p-2) c_{m-1} = Z_m^(p-2)`, `E.x = c_m^(p-2) Z_m = c_{m-1}^(p-2)`,
`X` by `D.x²` (in `D.y`) and `Y` by `D.x³` (in `D.z`). -/
def backOps (m : Nat) : List FOp :=
  [.mul K.D.x K.E.x (K.pre (m - 1)), .mul K.E.x K.E.x (K.ent m 2), .mul K.D.y K.D.x K.D.x,
    .mul (K.ent m 0) (K.ent m 0) K.D.y, .mul K.D.z K.D.y K.D.x, .mul (K.ent m 1) (K.ent m 1) K.D.z]

/-- Entry `1`, by `E.x = c_1^(p-2) = Z_1^(p-2)`: `X` by its square (in `D.y`)
and `Y` by its cube (in `D.z`). -/
def oneOps : List FOp :=
  [.mul K.D.y K.E.x K.E.x, .mul (K.ent 1 0) (K.ent 1 0) K.D.y, .mul K.D.z K.D.y K.E.x,
    .mul (K.ent 1 1) (K.ent 1 1) K.D.z]

/-- Entries `16` down to `2`, then entry `1`. -/
def normOps : List FOp := (List.range 15).flatMap (fun i => K.backOps (16 - i)) ++ K.oneOps

/-- An offset of a product by a call: `.inl o`, the offset `o`, or `.inr d`,
`rbx + d`. -/
abbrev ArgR := Nat ⊕ Int

/-- The offset `x` into `r`: `mov r32, o`, or `lea r64, [rbx + d]`. -/
def argR (r : Reg) : ArgR → Instr
  | .inl o => .mov32 r (.imm (BitVec.ofNat 32 o))
  | .inr d => .lea r { base := .rbx, disp := d }

/-- `Mont.mulCall`, with offsets that may be `rbx` plus a constant (`ArgR`). -/
def mulCallR (f : String) (body : Prog isa) (o a b : ArgR) : Prog isa :=
  .seq (.block [argR .rsi o, argR .rdx a, argR .rcx b]) (.call f body)

/-- Whether the products of `backOps m` are calls of `vg_<curve>_mul_mod_p`
(`Mont.lowArgs`). -/
def backLow (m : Nat) : Bool :=
  Mont.lowArgs K.M.n K.D.x K.E.x (K.pre (m - 1)) && Mont.lowArgs K.M.n K.E.x K.E.x (K.ent m 2) &&
    Mont.lowArgs K.M.n K.D.y K.D.x K.D.x && Mont.lowArgs K.M.n (K.ent m 0) (K.ent m 0) K.D.y &&
    Mont.lowArgs K.M.n K.D.z K.D.y K.D.x && Mont.lowArgs K.M.n (K.ent m 1) (K.ent m 1) K.D.z

/-- The function of the products (`Mont.callOf`), if every product of
`backOps m` for `3 ≤ m ≤ 16` is a call of it (`backLow`), `M` has no other
(`Mod.fn`), and its elements are six words: P-384's function keeps `rbx`. -/
def callR : Option (String × Prog isa) :=
  match Mont.callOf K.M with
  | some fb => if K.M.n == 6 && K.M.fn.isNone && (List.range 14).all (fun i => K.backLow (16 - i)) then some fb
      else none
  | none => none

/-- `backOps m`, for `3 ≤ m ≤ 16`, by calls of `f` (`body`), with `c_{m-1}`
and the slots of entry `m` (its `Z`, `X` and `Y`, `32 n`, `16 n` and `24 n`
bytes past it) from `rbx` at `c_{m-1}`, entry `m - 1`'s `Z²`; then `rbx` at
`c_{m-2}`, compared with entry `1`'s `Z²`. -/
def backStepR (f : String) (body : Prog isa) : Prog isa :=
  progs [mulCallR f body (.inl K.D.x) (.inl K.E.x) (.inr 0),
    mulCallR f body (.inl K.E.x) (.inl K.E.x) (.inr ((32 * K.M.n : Nat) : Int)),
    opProg K.M (.mul K.D.y K.D.x K.D.x),
    mulCallR f body (.inr ((16 * K.M.n : Nat) : Int)) (.inr ((16 * K.M.n : Nat) : Int)) (.inl K.D.y),
    opProg K.M (.mul K.D.z K.D.y K.D.x),
    mulCallR f body (.inr ((24 * K.M.n : Nat) : Int)) (.inr ((24 * K.M.n : Nat) : Int)) (.inl K.D.z),
    .block [.alu .sub .rbx (.imm (BitVec.ofNat 32 K.st)), .alu .cmp .rbx (.imm (BitVec.ofNat 32 (K.ent 1 3)))]]

/-- The entries' `X` and `Y` from `c_16^(p-2)` in `E.x` (`normOps`): where
the products are calls (`callR`), entries `16` down to `3` in a loop over
`rbx` (`backStepR`), whose calls dominate its cost, then entries `2` and
`1`; else `normOps` written out. -/
def normB : Prog isa :=
  match K.callR with
  | some (f, body) => .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.ent 15 3)))])
      (.seq (.loop (K.backStepR f body) .ne) (fprogB K.M (K.backOps 2 ++ K.oneOps)))
  | none => fprogB K.M K.normOps

/-- `[rdx + d] = x`, `n` words, through `rax`. -/
def setConstAt (n d x : Nat) : List Instr :=
  (List.range n).flatMap fun j => constLoad x j ++ ([.store (tblAt (d + 8 * j)) .rax] : List Instr)

/-- The `Z`, `Z²` and `Z³` of the entry at `rdx` set to Montgomery's one;
then `rdx` at the next entry, and the count `rcx` down by one. -/
def onesStep : List Instr :=
  setConstAt K.M.n (16 * K.M.n) K.one ++ setConstAt K.M.n (24 * K.M.n) K.one ++
    setConstAt K.M.n (32 * K.M.n) K.one ++
    ([.alu .add .rdx (.imm (BitVec.ofNat 32 K.st)), .alu .sub .rcx (.imm 1)] : List Instr)

/-- Every entry's `Z`, `Z²` and `Z³` set to Montgomery's one: `onesStep`
sixteen times, from `rdx = rdi + tbl`. -/
def ones : Prog isa :=
  .seq (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 K.tbl)), .mov32 .rcx (.imm 16)])
    (.loop (.block K.onesStep) .ne)

/-- The table into affine coordinates, by one inversion: the prefix products,
`inv` (`E.x = R.z^(p-2)`), the entries' `X` and `Y`, and the powers of `Z`
one. -/
def normA (inv : Prog isa) : Prog isa :=
  .seq (fprogB K.M K.prodOps) <| .seq inv <| .seq K.normB K.ones

/-- An iteration's selection: `select`, but of the entry's `X` and `Y` alone
(`2n` words, the first `n` 16-byte pieces), and `T`'s `Z` set to one, which
every entry's is: the mixed addition reads neither `Z²` nor `Z³`. For
`a = 0`, `T = (0, 0, 1)`, which the iteration does not keep. -/
def selectA : List Instr :=
  [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 K.tbl))] ++
  (if K.avx2 then selPassY K.T 16 K.st ((K.M.n + 1) / 2) (qY K.M.n)
  else selPassAt K.T 16 K.st K.M.n (16 * ·)) ++
  setConst K.M.n K.E.z K.one

/-- `R = O`, its coordinates copied from the slot of zero, and `rbx = J`:
the iterations (`stepA`) then add the top digit's entry to `O` too, so that
its selection is the loop's code. -/
def initA : List Instr :=
  copyPt K.M.n K.R ⟨K.zero, K.zero, K.zero⟩ ++ [.mov32 .rbx (.imm (BitVec.ofNat 32 K.J))]

/-- Iteration `j = rbx - 1` (with `rbx` counting down from `J`):
`R = 32 R + [d_j]P`, but without the doublings for the top digit (`j = J - 1`,
the counter is public), where `R` is `O`: the mixed addition is then wrong,
and the selection after it keeps the entry (`T` where `R = O`). The affine
entry is added by the mixed addition, whose
products are calls where `opProg` makes them (`fprogB`): written out, they
made the function 17 KB longer, for no speed measured. -/
def stepA (dbl : Pt → Prog isa) : Prog isa :=
  .seq (.block [.alu .sub .rbx (.imm 1)]) <|
  .seq (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 (K.J - 1)))]) <|
  .seq (.ite .e (.block []) (K.dbls dbl)) <|
  .seq (.block (K.tc.digit ++ K.selectA)) <|
  .seq (.block K.tc.negY) <|
  .seq (fprogB K.M (maddJ K.S K.R K.E K.D)) <|
  .block (nzMask K.M.n K.R.z ++ selPt K.M.n K.D K.E K.D ++
    K.tc.digit ++ eqMask 0 ++ selPt K.M.n K.R K.D K.R ++ [.alu .test .rbx (.reg .rbx)])

/-- `[k]P` into `R`, in projective coordinates, for the table of the bits of
`k + offset J` at `K.bits`, with `inv` leaving `R.z^(p-2)` in `E.x`. -/
def windowA (inv : Prog isa) (dbl : Pt → Prog isa) : Prog isa :=
  .seq K.build <| .seq (K.normA inv) <| .seq (.block K.initA) <| .seq (.loop (K.stepA dbl) .ne) <|
  .seq (.block K.tc.outFix) (ForwardField.programB K.M K.tc.outOps)

end JacWinCfg

end VG.Impl.Weierstrass.X86_64
