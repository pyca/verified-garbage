module

public import VerifiedGarbage.Impl.MlKem.AArch64.Ntt16.ReadonlyCalls
public import VerifiedGarbage.Impl.MlKem.AArch64.Ops16
import VerifiedGarbage.Impl.MlKem.AArch64.Noise

/-! # Paired sampling and fused polynomial products for AArch64 ML-KEM

The hardware-SHA3 path samples independent noise streams in pairs, retains
error polynomials at the end of scratch, and reduces a complete polynomial
dot product after accumulating its terms. Public and private key decoding
reuse the consumed first matrix row; decapsulation rebuilds the matrix
before re-encryption.
-/

@[expose] public section
namespace VG.Impl.MlKem.AArch64.Optimized
open VG VG.AArch64 VG.Impl.MlKem.AArch64
open VG.Impl.MlKem.AArch64.Noise

/-- Row `i` of `u`: decoded and decompressed at `yOff i` and transformed by `vg_mlkem16_ntt`. -/
def deU (L : KemLay) (i : Nat) : Prog isa :=
 seqs [Kem16.ddWAt .x26 (32*L.du*i) L.du (KEM.yOff L i),Ntt16.Readonly.nttAtWithW (KEM.yOff L i) KEM.NS]
/-- `m = Compress₁(v - NTT⁻¹(ŝᵀ ∘ û))`, with `ŝ` and `û` stored with 16 bits: the dot product,
the inverse transform and the subtraction in 16 bits. -/
def decryptM (L : KemLay) : Prog isa :=
 seqs (((List.range L.k).map (deU L)) ++ ((List.range L.k).map fun j => Kem16.dec12WAt .x25 (384*j) (KEM.aOff L 0 j)) ++
 [DotW.rowDot .x27 .x27 .x27 (KEM.TP L) (KEM.aOff L 0 0) (KEM.yOff L 0) L.k 1024 1024
  ((List.range L.k).map fun j => (KEM.aOff L 0 j,KEM.yOff L j)),
 Ntt16.Readonly.nttInvAtWithW (KEM.TP L) KEM.NS,
 Kem16.ddWAt .x26 (32*L.du*L.k) L.dv (KEM.EP L),Kem16.subCe1At (KEM.EP L) (KEM.TP L) .x27 KEM.MB])
end VG.Impl.MlKem.AArch64.Optimized
