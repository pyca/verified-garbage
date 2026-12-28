module

public import VerifiedGarbage.Impl.P384.AArch64.Field
public import VerifiedGarbage.Impl.Fe58.AArch64.P521
public import VerifiedGarbage.Impl.P384.AArch64.DblCode

/-! # P-384's scalar multiplication on AArch64, not in Montgomery's form -/

@[expose] public section

namespace VG.Impl.P384.AArch64

open VG VG.AArch64
open VG.Impl.Mont.AArch64.P384Field (adds subs shl tl th)

/-! ## Points

The accumulator, in slots 0 to 3 and 8 and 9, is a point `(X, Y)` of `Z²` and `Z³` in Jacobian coordinates and its tangent:
`X`, `2 Y`, `Z`, and two numbers `K` and `E`, `E` of twelve words, with `2 Y K + E = 3 X² + a Z⁴`, the numerator of the tangent's
slope. A doubling needs that, and leaves it for the next one, so that it never computes `3 X² + a Z⁴`. Slots 4 to 7 are temporaries. -/

/-- The accumulator `T` to `-2 T`. -/
def dblS : List Step := [
  ⟨.sqr, 4, 1, 0⟩,      -- g = N²
  ⟨.mulw, 3, 3, 1⟩,     -- L = K N + E
  ⟨.muln, 5, 0, 4⟩,     -- v = -X g
  ⟨.sqr2, 0, 3, 5⟩,     -- X = L² + 2 v
  ⟨.add, 6, 0, 5⟩,      -- s = X + v
  ⟨.mul, 2, 2, 1⟩,      -- Z = Z N
  ⟨.wsqr, 8, 4, 0⟩,     -- w = g²
  ⟨.mul2w, 1, 3, 6⟩,    -- N = 2 L s + w
  ⟨.wsqr, 8, 6, 0⟩]     -- E = s²

/-- The accumulator `T` to `-(T + P)`, for the affine point `P` of `x` and `2 y` in slots `x` and `y`, which is neither `T` nor its
negative. -/
def maddS (x y : Nat) : List Step := [
  ⟨.sqr, 3, 2, 0⟩,      -- a = Z²
  ⟨.mul, 4, 2, 3⟩,      -- b = Z a
  ⟨.mul, 3, x, 3⟩,      -- u = x a
  ⟨.mul, 4, y, 4⟩,      -- s = 2 y b
  ⟨.sub, 3, 3, 0⟩,      -- h = u - X
  ⟨.sub, 4, 4, 1⟩,      -- r = s - N
  ⟨.sqr, 5, 3, 0⟩,      -- c = h²
  ⟨.mul, 2, 2, 3⟩,      -- Z = Z h
  ⟨.muln, 6, 0, 5⟩,     -- v = -X c
  ⟨.mul, 7, 3, 5⟩,      -- j = h c
  ⟨.half, 3, 4, 0⟩,     -- K = r / 2
  ⟨.sqr2, 0, 3, 6⟩,     -- X = K² + 2 v
  ⟨.sub, 0, 0, 7⟩,      -- X = X - j
  ⟨.add, 5, 0, 6⟩,      -- s = X + v
  ⟨.wmul, 8, 7, 1⟩,     -- w = j N
  ⟨.mulw, 1, 4, 5⟩,     -- N = r s + w
  ⟨.sub, 6, 5, 7⟩,      -- t = s - j
  ⟨.wmul, 8, 5, 6⟩]     -- E = s t

/-- The accumulator's `K` and `E` from `X` and `Z`: zero and `3 (X - Z²) (X + Z²)`. -/
def tanS (z : Nat) : List Step := [
  ⟨.sqr, 3, z, 0⟩, ⟨.sub, 4, 0, 3⟩, ⟨.add, 5, 0, 3⟩, ⟨.add, 3, 4, 4⟩, ⟨.add, 4, 3, 4⟩, ⟨.wmul, 8, 4, 5⟩, ⟨.sub, 3, 3, 3⟩]

/-- The accumulator doubled: `dblS`'s operations as one block (`DblCode.double`), which uses `x19`
(and not `x28`, the goroutine's register under Go's ABI); `x19` waits in lane 1 of `OV`, which the
steps' result addresses leave alone. -/
def dbl1 : Prog isa :=
  .call "vg_p384_plain_double" (.block (.vop (.ins .d2 OV 1 .x19) :: (DblCode.double ++ [.umov .x .x19 OV 1])))

/-! ## Slots -/

/-- Seven words. -/
abbrev ds : List Reg := [.x1, .x2, .x8, .x9, .x10, .x16, .x24]

/-- `r` at slot `n`. -/
def at_ (r : Reg) (n : Nat) : Instr := .addImm .x r .x0 (48 * n)

/-- Slot `n` in registers, and back. -/
def lod (rs : List Reg) (n : Nat) : List Instr := at_ PA n :: ld2 PA rs 0
def sto (rs : List Reg) (n : Nat) : List Instr := at_ PA n :: st2 PA rs 0

/-- The point `P`: the two coordinates in slots 14 and 15 are in Montgomery's form, `R x` and `R y` for the number `R` in slot 13,
which is the accumulator's `Z`. -/
def start : Prog isa :=
  .seq (.block (lod tl 13 ++ sto tl 2)) (steps [⟨.mul, 0, 14, 13⟩, ⟨.mul, 1, 15, 13⟩, ⟨.mul, 1, 1, 13⟩])

/-! ## The table

Entry `i` is `(2 i + 1) P`, its `x` in slot `32 + 2 i` and its `y` in the next. Until they are affine its `Z` is the one before it
times the difference in slot `16 + i`. -/

/-- Before the doubling of `(X, Y)`, its `X` also in slot 32: the negative of that point with the doubled one's `Z`, `2 Y Z`. -/
def dbluS : List Step := [⟨.sqr, 33, 1, 0⟩, ⟨.mul, 32, 32, 33⟩, ⟨.muln, 33, 33, 33⟩, ⟨.half, 33, 33, 0⟩]

/-- The doubled point `(U, V)` in slots 0 and 1 and entry `i` to entry `i + 1`, their sum, and the doubled point with its `Z`. -/
def zadduS (i : Nat) : List Step := [
  ⟨.sub, 17 + i, 0, 32 + 2 * i⟩,    -- h = U - x
  ⟨.sqr, 3, 17 + i, 0⟩,             -- c = h²
  ⟨.mul, 4, 32 + 2 * i, 3⟩,         -- w = x c
  ⟨.mul, 0, 0, 3⟩,                  -- U = U c
  ⟨.sub, 5, 1, 33 + 2 * i⟩,         -- r = V - y
  ⟨.sub, 6, 0, 4⟩,
  ⟨.mul, 1, 1, 6⟩,                  -- V = V (U - w)
  ⟨.add, 7, 0, 4⟩,
  ⟨.sqr, 3, 5, 0⟩,
  ⟨.sub, 34 + 2 * i, 3, 7⟩,         -- x' = r² - U - w
  ⟨.sub, 6, 0, 34 + 2 * i⟩,
  ⟨.mul, 6, 5, 6⟩,
  ⟨.sub, 35 + 2 * i, 6, 1⟩,         -- y' = r (U - x') - V
  ⟨.mul, 2, 2, 17 + i⟩]             -- Z = Z h

/-- Entry `i` in affine coordinates, from the inverse of its `Z` in slot 12. -/
def affS (i : Nat) : List Step := [
  ⟨.sqr, 3, 12, 0⟩,
  ⟨.mul, 32 + 2 * i, 32 + 2 * i, 3⟩,
  ⟨.mul, 3, 12, 3⟩,
  ⟨.mul, 33 + 2 * i, 33 + 2 * i, 3⟩,
  ⟨.add, 33 + 2 * i, 33 + 2 * i, 33 + 2 * i⟩]

/-! The sums and the conversions are loops over the entries, `x19` pointing `96 i` bytes past the area's start at entry `i`. -/

/-- A slot of a loop's step, at entry `i`. -/
inductive Slot where
  /-- Slot `n`. -/
  | at0 (n : Nat)
  /-- Slot `n + i`. -/
  | at1 (n : Nat)
  /-- Slot `n + 2 i`. -/
  | at2 (n : Nat)
  deriving DecidableEq, Repr

/-- The slot's number at entry `i`. -/
def Slot.no (i : Nat) : Slot → Nat
  | .at0 n => n
  | .at1 n => n + i
  | .at2 n => n + 2 * i

/-- Its address. -/
def Slot.ptr (d : Reg) : Slot → List Instr
  | .at0 n => [.addImm .x d .x0 (48 * n)]
  | .at1 n => [.sub .x d .x19 .x0, .lsr .x d d 1, .add .x d d .x0, .addImm .x d d (48 * n)]
  | .at2 n => [.addImm .x d .x19 (48 * n)]

/-- A loop's step, `o = a k b`. -/
structure LStep where
  k : Op
  o : Slot
  a : Slot
  b : Slot := .at0 0

/-- The step at entry `i`. -/
def LStep.at_ (i : Nat) (s : LStep) : Step := ⟨s.k, s.o.no i, s.a.no i, s.b.no i⟩

def lstep (s : LStep) : Prog isa :=
  .seq (.block ((if s.k.lin then s.o.ptr PO else s.o.ptr PA ++ [.vop (.ins .d2 OV 0 PA)]) ++ (s.a.ptr PA ++ s.b.ptr PB)))
    (.call s.k.name (.block s.k.code))

/-- A loop's steps, one after the other. -/
def lsteps : List LStep → Prog isa
  | [] => .block []
  | [s] => lstep s
  | s :: ss => .seq (lstep s) (lsteps ss)

/-- `zadduS i` for the loop. -/
def zadduL : List LStep := [
  ⟨.sub, .at1 17, .at0 0, .at2 32⟩,
  ⟨.sqr, .at0 3, .at1 17, .at0 0⟩,
  ⟨.mul, .at0 4, .at2 32, .at0 3⟩,
  ⟨.mul, .at0 0, .at0 0, .at0 3⟩,
  ⟨.sub, .at0 5, .at0 1, .at2 33⟩,
  ⟨.sub, .at0 6, .at0 0, .at0 4⟩,
  ⟨.mul, .at0 1, .at0 1, .at0 6⟩,
  ⟨.add, .at0 7, .at0 0, .at0 4⟩,
  ⟨.sqr, .at0 3, .at0 5, .at0 0⟩,
  ⟨.sub, .at2 34, .at0 3, .at0 7⟩,
  ⟨.sub, .at0 6, .at0 0, .at2 34⟩,
  ⟨.mul, .at0 6, .at0 5, .at0 6⟩,
  ⟨.sub, .at2 35, .at0 6, .at0 1⟩,
  ⟨.mul, .at0 2, .at0 2, .at1 17⟩]

/-- `affS i` for the loop, and the inverse of the entry's `Z` before it. -/
def affL : List LStep := [
  ⟨.sqr, .at0 3, .at0 12, .at0 0⟩,
  ⟨.mul, .at2 32, .at2 32, .at0 3⟩,
  ⟨.mul, .at0 3, .at0 12, .at0 3⟩,
  ⟨.mul, .at2 33, .at2 33, .at0 3⟩,
  ⟨.add, .at2 33, .at2 33, .at2 33⟩,
  ⟨.mul, .at0 12, .at0 12, .at1 16⟩]

/-- Code as a function that keeps `x30` and `x19` in `v31`, which its callees do not write. -/
def fn31 (name : String) (c : Prog isa) : Prog isa :=
  .call name <| .seq (.block [.vop (.ins .d2 .v31 0 .x30), .vop (.ins .d2 .v31 1 .x19)]) <| .seq c
    (.block [.umov .x .x30 .v31 0, .umov .x .x19 .v31 1])

/-- The sums `-3 P`, …, `-(2 w + 1) P`, the last one's `Z` in slot 2 and in slot 12 that times `R²`, for `96 w` in `x1`: a
function, the last entry's `x19` in lane 0 of `v19`. -/
def tfwdF : Prog isa :=
  fn31 "vg_p384_table_forward" <|
  .seq (.block [.add .x .x1 .x1 .x0, .vop (.ins .d2 .v19 0 .x1)]) <|
  .seq start <| .seq (steps (⟨.mul, 32, 14, 13⟩ :: ⟨.add, 1, 1, 1⟩ :: tanS 2 ++ dbluS)) <| .seq dbl1 <| .seq (steps [⟨.half, 1, 1, 0⟩]) <|
  .seq (.block [.addImm .x .x19 .x0 0]) <|
  .seq (.loop (.seq (lsteps zadduL) (.block [.addImm .x .x19 .x19 96, .umov .x .x16 .v19 0, .sub .x .x16 .x16 .x19])) (.nonzero .x .x16))
    (steps [⟨.mul, 12, 2, 13⟩, ⟨.mul, 12, 12, 13⟩])

/-- The sums in affine coordinates, from the inverse of the last one's `Z` in slot 12, for `96 w` in `x1`: a function. -/
def tbackF : Prog isa :=
  fn31 "vg_p384_table_back" <|
  .seq (.block [.add .x .x19 .x1 .x0]) <|
  .seq (.loop (.seq (lsteps affL) (.block [.subImm .x .x19 .x19 96, .sub .x .x16 .x19 .x0])) (.nonzero .x .x16)) (steps (affS 0))

/-- `tfwdF` and `tbackF` for entries 0 to `w`. -/
def tfwdW (w : Nat) : Prog isa := .seq (.block [.movz .x .x1 (BitVec.ofNat 16 (96 * w)) 0]) tfwdF
def tbackW (w : Nat) : Prog isa := .seq (.block [.movz .x .x1 (BitVec.ofNat 16 (96 * w)) 0]) tbackF

/-- The table of eight entries. -/
def tfwd : Prog isa := tfwdW 7
def tback : Prog isa := tbackW 7

/-! ## The loop

The scalar's digits are odd, of five bits, from a table of sixteen entries. -/

/-- The word of the area that holds the scalar's low bits. -/
def LO : Nat := 768

/-- `ts = hs` if the bit in `c` is one, through `x20`. -/
def pick (c : Reg) (ts hs : List Reg) : List Instr :=
  ([.movz .x .x20 1 0, .subs .x c c .x20] : List Instr) ++ List.zipWith (fun t h => .csel .x t h t) ts hs

/-- `2^62 (n + κ)`, for the order `n` in slot 11 and the even one `κ` of the scalar `k` in slot 10 and `n - k`: its high six words to
slot 12 and its low one to the word at `LO`, which hold the digits of that odd sum but the highest. -/
def digits : List Instr :=
  zero7 ++ lod tl 64 ++ lod d6 65 ++ subs true th d6 tl ++ ([.movz .x .x3 1 0, .logic .and .x .x3 .x17 .x3] : List Instr) ++ pick .x3 tl th ++
  adds true tl tl d6 ++ ([.adc .x .x6 .x7 .x7] : List Instr) ++ shl 62 ds (tl ++ [.x6]) ++ sto [.x2, .x8, .x9, .x10, .x16, .x24] 12 ++ [.str .x .x1 .x0 LO]

/-- The next digit, `2 e - 31`: whether it is negative in `x3`, and the entry's number in `v24`. -/
def digit : List Instr :=
  (Instr.ldr .x .x6 .x0 LO :: (lod tl 12 ++ shl 5 (.x14 :: ds) (.x6 :: tl))) ++ Instr.str .x .x14 .x0 LO :: (sto d6 12 ++
  [.lsr .x .x3 .x24 4, .subImm .x .x3 .x3 1, .logic .eor .x .x1 .x24 .x3, .movz .x .x2 15 0, .logic .and .x .x1 .x1 .x2, .lsr .x .x3 .x3 63, .vop (.dup .d2 .v24 .x1)])

/-- The registers that a selection sums in. -/
def Q (i : Nat) : VReg := [.v0, .v1, .v2, .v3, .v4, .v5].getD i .v0

/-- The sum's part from the entry at `x16 + 96 e`, whose number is in `v19`: the entry if that is the number in `v24`. -/
def sel1 (e : Nat) : List Instr :=
  ([.vop (.cmeq .d2 .v18 .v19 .v24), .vop (.add .d2 .v19 .v19 .v20)] : List Instr) ++
    (List.range 3).flatMap fun i => [.ldpq .v16 .v17 .x16 (96 * e + 32 * i), .vop (.bsel .bit (Q (2 * i)) .v16 .v18),
      .vop (.bsel .bit (Q (2 * i + 1)) .v17 .v18)]

/-- The entry into slots 10 and 11, from all sixteen, two at a time. -/
def select : Prog isa :=
  .seq (.block ([.addImm .x .x16 .x0 1536, .movz .x .x17 1 0, .vop (.dup .d2 .v20 .x17), .vop (.movi0 .v19), .movz .x .x17 8 0] ++
    (List.range 6).map fun i => .vop (.movi0 (Q i)))) <|
  .seq (.loop (.block (sel1 0 ++ (sel1 1 ++ [.addImm .x .x16 .x16 192, .subImm .x .x17 .x17 1]))) (.nonzero .x .x17)) <|
  .block ([.addImm .x .x16 .x0 480] ++ (List.range 6).map fun i => .strq (Q i) .x16 (16 * i))

/-- The entry's `y` negated if the digit is negative. -/
def negY : List Instr :=
  lod tl 11 ++ ([.movn .x .x24 0 0] : List Instr) ++ prime ++ subs true d6 ps tl ++ pick .x3 tl d6 ++ sto tl 11

/-- The next digit's entry, into slots 10 and 11, which the doublings use for spills: its `y` negated if the digit is negative. -/
def nextEntry : Prog isa :=
  .seq (.block (([.umov .x .x4 .v30 0, .umov .x .x5 .v30 1] : List Instr) ++ digit)) <| .seq select <|
    .block (negY ++ ([.vop (.ins .d2 .v30 0 .x4), .vop (.ins .d2 .v30 1 .x5)] : List Instr))

/-- Thirty-two times the accumulator, and the next digit's multiple of `P`, each step negating the accumulator. -/
def body : Prog isa :=
  .seq dbl1 <| .seq dbl1 <| .seq dbl1 <| .seq dbl1 <| .seq dbl1 <| .seq nextEntry <| .seq (steps (maddS 10 11)) (.block Fe58.AArch64.next)

/-- The number in slot `n` also in slot `o`. -/
def cp (o n : Nat) : List Instr := lod tl n ++ sto tl o

/-- One in slot `n`. -/
def one (n : Nat) : List Instr := [at_ PA n, .movz .x .x1 1 0, .movz .x .x2 0 0, .stp .x1 .x2 PA 0, .stp .x2 .x2 PA 16, .stp .x2 .x2 PA 32]

/-- The table over the last sum's `Z`, `F`, which slot 13 gets: `(x F², y F³)` for each entry `(x, y)`. -/
def tableF : Prog isa := .seq (tfwdW 15) <| .seq (.block (cp 13 2 ++ one 12)) (tbackW 15)

/-- `k P`, from `tableF`. -/
def mult : Prog isa :=
  .seq (.block digits) <| .seq (.block (cp 0 32)) <| .seq (steps (tanS 13 ++ ([⟨.sub, 1, 3, 33⟩] : List Step))) <| .seq (.block (one 2)) <|
  .seq (.block (Fe58.AArch64.cnt 77)) <| .seq (.loop body (.nonzero .x Fe58.AArch64.T0)) (steps [⟨.mul, 2, 2, 13⟩, ⟨.sqr, 1, 2, 0⟩])

end VG.Impl.P384.AArch64
