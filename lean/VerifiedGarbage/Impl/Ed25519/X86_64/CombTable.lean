module

public import VerifiedGarbage.Spec.Ed25519
public import VerifiedGarbage.Impl.Ed25519.HCombTable

/-!
# Ed25519: the comb's constant tables, as x86-64 reads them

The tables are those of the signed comb of `Impl/Ed25519/HCombTable.lean`: 13 combs of 5 teeth,
4 bits apart. The code reads the entries, without their `2Z`, from the static
`combSym`, whose words are `combWords`: 13 tables of sixteen entries of 96 bytes,
then the magnitudes `1 … 16` that the AVX2 selection compares with.
-/

@[expose] public section

-- The interpreter looks up each constant extracted from a table at every evaluation of it.
set_option compiler.extract_closed false

namespace VG.Impl.Ed25519.X86_64

export VG.Impl.Ed25519.HComb (combTable combCached combStartAff combStart)

/-- Word `w` of a field element. -/
def feWord (v : Spec.X25519.Fe) (w : Nat) : BitVec 64 := BitVec.ofNat 64 (v.val / 2 ^ (64 * w))

/-- The four words of a field element, little-endian. -/
def feWords (v : Spec.X25519.Fe) : List (BitVec 64) := (List.range 4).map (feWord v)

/-- The static holding the tables. -/
def combSym : String := "VG_ED25519_COMB"

/-- The bytes of an entry, `[Y - X, Y + X, 2dT]`. -/
def combEntryBytes : Nat := 96

/-- The bytes of a table, sixteen entries. -/
def combTblBytes : Nat := 1536

/-- The words of the tables: table after table, entry after entry, `Y - X`,
`Y + X` and `2dT` (`Z = 1`), four words each, little-endian. -/
def combTblWords : List (BitVec 64) :=
  combTable.flatMap fun row => row.flatMap fun e => feWords e.1 ++ feWords e.2.1 ++ feWords e.2.2

/-- The magnitudes `m = 1 … 16`, each in all eight doublewords of 32 bytes, for the AVX2
selection to compare with the magnitude in every doubleword of a register (`vpcmpeqd`). -/
def combMagWords : List (BitVec 64) :=
  (List.range 16).flatMap fun m => List.replicate 4 (BitVec.ofNat 32 (m + 1) ++ BitVec.ofNat 32 (m + 1))

/-- The byte of the static where the magnitudes begin: after the 13 tables. -/
def combMagBytes : Nat := 19968

/-- The words of the static `combSym`: the tables, then the magnitudes. -/
def combWords : List (BitVec 64) := combTblWords ++ combMagWords

/-- The number of words of the static: 13 tables of sixteen entries of twelve words, and
sixteen magnitudes of four words. -/
def combWordCount : Nat := 2560

/-- The static the comb reads. -/
def combConsts : List (String × List (BitVec 64)) := [(combSym, combWords)]

/-- `(x, y)` of the start of the comb with two accumulated points (`combStart2`). -/
def combStart2Aff : Spec.X25519.Fe × Spec.X25519.Fe :=
  (42974186820332148894558805581479726224299582251459831945748325610686765658510,
    16248940273264210732065820963044031571754916569728407782304375841061383096231)

/-- Where both accumulated points of `CombZmm.lean`'s comb start: `[4 s / 3]B` for `combStart`'s
`[s]B`, the division modulo the group's order, with `Z = 1`. The first is doubled three times and the
second twice: `(8 + 4) (4 s / 3) = 2^4 s`. -/
def combStart2 : Spec.Ed25519.Point :=
  ⟨combStart2Aff.1, combStart2Aff.2, 1, combStart2Aff.1 * combStart2Aff.2⟩

end VG.Impl.Ed25519.X86_64
