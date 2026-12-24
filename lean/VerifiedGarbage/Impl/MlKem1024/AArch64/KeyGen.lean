module

public import VerifiedGarbage.Impl.MlKem.AArch64.KeyGen

/-!
# ML-KEM-1024 on AArch64: `vg_mlkem1024_keygen`

ML-KEM-768's code (`Impl/MlKem/AArch64/KeyGen.lean`) for the parameters of
ML-KEM-1024 (`lay1024`): `k = 4`, `d_u = 11` and `d_v = 5`, with the first
20736 bytes of `scratch` and ML-KEM-1024's compression functions.
-/

@[expose] public section

namespace VG.Impl.MlKem1024.AArch64

open VG.AArch64

/-- ML-KEM-1024: `k = 4`, `d_u = 11`, `d_v = 5`, the first 20736 bytes of `scratch`. -/
def lay1024 : Impl.MlKem.AArch64.KemLay where
  k := 4
  du := 11
  dv := 5
  scl := 20736

end VG.Impl.MlKem1024.AArch64
