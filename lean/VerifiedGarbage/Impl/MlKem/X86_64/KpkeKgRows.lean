module

public import VerifiedGarbage.Impl.MlKem.X86_64.Kpke16

/-!
# ML-KEM on x86-64: K-PKE key generation a row at a time, with 16-bit polynomials

The two halves of `vg_mlkem*_kpke_keygen` (`Kpke16.lean`), for a caller that
encodes each row of `t̂` as soon as it has the row of `Â`
(`Proof/MlKem/X86_64/KgRow.lean`). They keep `ŝ` and `ê` between them in a form
of their own (`KgRep` there).

* `kgNtt`, `vg_mlkem*_kpke_keygen_ntt(dk = rdi, s = rsi, e = rdx, se = rcx, scratch = r8)`:
  `NTT` of the `k` polynomials of `s` and the `k` of `e`, `u16`s at `se`, to `s`
  and `e`, and `ByteEncode₁₂(ŝ[j])` to `dk`.
* `kgRow`, `vg_mlkem*_kpke_keygen_row(ek = rdi, a = rsi, s = rdx, e = rcx, scratch = r8)`:
  `ByteEncode₁₂` of the products of the row `Â[i]` at `a` and `ŝ` at `s`, added
  to `ê[i]` at `e`, to `ek`.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64

open VG.X86_64

/-- The code of `vg_mlkem*_kpke_keygen_ntt` and `vg_mlkem*_kpke_keygen_row` of the parameter set `L`. -/
def KMul.kgNtt (L : Kem) : KMul → Prog isa
  | .avx2 => Y.kgNtt L.k
  | .avx512 => Z.kgNtt L.k

@[inherit_doc KMul.kgNtt]
def KMul.kgRow (L : Kem) : KMul → Prog isa
  | .avx2 => Y.kgRow L.k
  | .avx512 => Z.kgRow L.k

/-- `vg_mlkem*_kpke_keygen_ntt(dk, s, e, se, scratch)`. -/
def Kem.kgNttAt (L : Kem) (M : KMul) (dk s e se z : Ptr) : Prog isa :=
  .seq (.block (lea .rdi dk ++ lea .rsi s ++ lea .rdx e ++ lea .rcx se ++ lea .r8 z))
    (.call (L.p.fn "kpke_keygen_ntt" ++ M.encS) (M.kgNtt L))

/-- `vg_mlkem*_kpke_keygen_row(ek, a, s, e, scratch)`. -/
def Kem.kgRowAt (L : Kem) (M : KMul) (ek a s e z : Ptr) : Prog isa :=
  .seq (.block (lea .rdi ek ++ lea .rsi a ++ lea .rdx s ++ lea .rcx e ++ lea .r8 z))
    (.call (L.p.fn "kpke_keygen_row" ++ M.encS) (M.kgRow L))

end VG.Impl.MlKem.X86_64
