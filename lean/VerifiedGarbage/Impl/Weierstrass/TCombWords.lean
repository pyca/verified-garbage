module

/-!
# The fixed-base comb's tables as words, on any target

The words of a comb's tables of constants (`Artifact.consts`), as every
target's comb reads them (`Impl/Weierstrass/<Target>/TComb.lean`): table
after table, entry after entry, `x` then `y`, each in Montgomery form, `n`
64-bit words little-endian (`tcombWords`).
-/

@[expose] public section

namespace VG.Impl.Weierstrass

/-- Word `w` of `v`. -/
def wordOf (v w : Nat) : BitVec 64 := BitVec.ofNat 64 (v >>> (64 * w))

/-- The words of the tables `tbl` (affine points, below `p`) in Montgomery form
(`R`), `n` words a coordinate, little-endian: table after table, entry after
entry, `x` then `y`. -/
def tcombWords (n R p : Nat) (tbl : List (List (Nat × Nat))) : List (BitVec 64) :=
  tbl.flatMap fun t => t.flatMap fun (x, y) =>
    (List.range n).map (wordOf (x * R % p)) ++ (List.range n).map (wordOf (y * R % p))

/-- The words of the tables `tbl` (affine points, below `p`), plain (not in
Montgomery form), `n` words a coordinate, little-endian, by columns: table
after table, and in each table word `w` of every entry's `x` for `w < n`, then
of every entry's `y`, entry after entry; so that one load reads the same word
of consecutive entries. -/
def tcombWordsCols (n : Nat) (tbl : List (List (Nat × Nat))) : List (BitVec 64) :=
  tbl.flatMap fun t => (List.range (2 * n)).flatMap fun c =>
    t.map fun e => wordOf (if c < n then e.1 else e.2) (c % n)

/-- Elements `0, 2, 4, …` of `l`: of a row of `[m]G` for `m = 1, 2, …`, the odd
multiples. -/
def evens {α : Type} : List α → List α
  | a :: _ :: l => a :: evens l
  | l => l

/-- The table of the odd multiples in the first row of `tbl`, which digits that
are odd index (a verifier's generator table). -/
def oddRows (tbl : List (List (Nat × Nat))) : List (List (Nat × Nat)) :=
  [evens (tbl.headD [])]

/-- The first `n` entries of the first row of `tbl`: the table of a narrower digit. -/
def firstRow (n : Nat) (tbl : List (List (Nat × Nat))) : List (List (Nat × Nat)) :=
  [(tbl.headD []).take n]

end VG.Impl.Weierstrass
