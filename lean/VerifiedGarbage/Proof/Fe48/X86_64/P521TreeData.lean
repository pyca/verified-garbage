module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521C6
public import VerifiedGarbage.Proof.Fe48.X86_64.P521W
public import VerifiedGarbage.Proof.Fe48.X86_64.FldSym

/-!
# The P-521 comb's four-lane products in 24 KiB

Where the four-lane steps (`P521C6.Step`) of the comb's tail may write (`zTr`), and their parameters in a working space
of 24 KiB (`parTr`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Tree

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W
open VG.Impl.Fe48.X86_64.P521K VG.Impl.Fe48.X86_64

deriving instance DecidableEq for Tm

/-- What the steps write: the slots and the products' own part. -/
def zTr : List (Nat × Nat) := [(3328, 4320), (8192, 15904)]

/-- The working space is 24 KiB. -/
noncomputable def parTr : Par := { parW with win := 24576, zs := zTr }

end VG.Proof.Fe48.X86_64.P521Tree
