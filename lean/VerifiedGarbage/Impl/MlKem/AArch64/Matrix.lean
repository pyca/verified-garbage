module

public import VerifiedGarbage.Impl.MlKem.AArch64.Kem16P
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Copy

/-!
# ML-KEM on AArch64: key generation keeping the matrix after the key

`vg_mlkem768_keygen_matrix` (`Spec/MlKem/Matrix.lean`) takes `dk` followed by
room for the matrix `Â` and a flag, a 64-bit word. Key generation with
16-bit polynomials (`Kem16P.keyGen`) keeps `Â` there: once the keys are
written, and before the epilogue, where every `SampleNTT` succeeded (`x24` is
1) it copies each entry of `Â`, 512 bytes in the first half of its 1024-byte
slot of `scratch`, to the bytes after the key, and sets the flag
(`keepMat`).
-/

@[expose] public section

namespace VG.Impl.MlKem.AArch64.Kem16P

open VG VG.AArch64 VG.Impl.MlKem.AArch64

/-- Where `x24` is not zero, the `k²` entries of `Â` from `scratch` to after
the key in `dk`, and the flag, after them, set to `x24`. -/
def keepMat (L : KemLay) : Prog isa :=
  .ite (.zero .x .x24) (.block [])
    (.seq (seqs ((List.range (L.k * L.k)).map fun e =>
        Impl.MlDsa.AArch64.PreparedKey.copy (.x27, L.dkLen + 512 * e) (.x28, KG.AH + 1024 * e) 512))
      (.block [.str .x .x24 .x27 (L.dkLen + 512 * L.k * L.k)]))

/-- `keyGen`, keeping `Â` after the key (`keepMat`) before the epilogue. -/
def keyGenM (sha3 : Bool) (hash : FixedHashCallers.HashFn) (c : Impl.Sha3.AArch64.Callee) (L : KemLay)
    (via : Bool := false) : Prog isa :=
  .seq (keyGenWith sha3 hash L (Kem16.kgTailWith c L [.block (Kem16.kgFin L)]) via)
    (.seq (keepMat L) (.block (Kem16.kgEpi L)))

end VG.Impl.MlKem.AArch64.Kem16P
