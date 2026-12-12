module

public import VerifiedGarbage.Spec.Ed25519
public import VerifiedGarbage.Impl.Ed25519.Comb26Table

/-!
# Ed25519: the comb's constant tables, as x86-64 reads them

The tables are `Impl/Ed25519/Comb26Table.lean`'s: table `j < 26` holds `[k]([1024^j]B)` for
`k ≤ 16`. The code reads the entries `k ≥ 1`, without their `2Z`, from the static
`combSym`, whose words are `combWords`: 26 tables of sixteen entries of 96 bytes,
then the magnitudes `1 … 16` that the AVX2 selection compares with.
-/

@[expose] public section

-- The interpreter looks up each constant extracted from a table at every evaluation of it.
set_option compiler.extract_closed false

namespace VG.Impl.Ed25519.X86_64

export VG.Impl.Ed25519.Comb26 (combTable combGAff combCached combG combStartAff combStart)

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

/-- The words of the tables: table after table, entry `k = 1 … 16` after entry, `Y - X`,
`Y + X` and `2dT` of `[k 1024^j]B` (`Z = 1`), four words each, little-endian. -/
def combTblWords : List (BitVec 64) :=
  combTable.flatMap fun row => row.flatMap fun e => feWords e.1 ++ feWords e.2.1 ++ feWords e.2.2

/-- The magnitudes `m = 1 … 16`, each in all eight doublewords of 32 bytes, for the AVX2
selection to compare with the magnitude in every doubleword of a register (`vpcmpeqd`). -/
def combMagWords : List (BitVec 64) :=
  (List.range 16).flatMap fun m => List.replicate 4 (BitVec.ofNat 32 (m + 1) ++ BitVec.ofNat 32 (m + 1))

/-- The byte of the static where the magnitudes begin: after the 26 tables. -/
def combMagBytes : Nat := 39936

/-- The words of the static `combSym`: the tables, then the magnitudes. -/
def combWords : List (BitVec 64) := combTblWords ++ combMagWords

/-- The number of words of the static: 26 tables of sixteen entries of twelve words, and
sixteen magnitudes of four words. -/
def combWordCount : Nat := 5056

/-- The static the comb reads. -/
def combConsts : List (String × List (BitVec 64)) := [(combSym, combWords)]

/-- `[G]B`, cached. -/
def combGCached : Spec.Ed25519.Point :=
  ⟨combGAff.2 - combGAff.1, combGAff.2 + combGAff.1, combGAff.1 * combGAff.2 * 2 * Spec.Ed25519.d, 2⟩

end VG.Impl.Ed25519.X86_64
