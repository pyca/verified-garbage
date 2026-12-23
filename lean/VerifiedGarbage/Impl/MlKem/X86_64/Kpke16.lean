module

public import VerifiedGarbage.Impl.MlKem.X86_64.Kem
public import VerifiedGarbage.Impl.MlKem.X86_64.Arith
public import VerifiedGarbage.Impl.MlKem.X86_64.NttAvx2
public import VerifiedGarbage.Impl.MlKem.X86_64.Kg512
public import VerifiedGarbage.Impl.MlKem.X86_64.KgAvx2
public import VerifiedGarbage.Impl.MlKem.X86_64.EncAvx2
public import VerifiedGarbage.Impl.MlKem.X86_64.DecAvx2
public import VerifiedGarbage.Impl.MlKem.X86_64.Frag

/-!
# ML-KEM on x86-64: K-PKE in one call, with 16-bit polynomials

The functions of K-PKE that the KEM's functions call (`KMul`), of the parameter
set `L`, with AVX2 (`KgAvx2.lean`, `EncAvx2.lean`, `DecAvx2.lean`) or with
AVX-512 (`Kg512.lean`, `Enc512.lean`, `Dec512.lean`), and the code of their
calls:

* `vg_mlkem*_kpke_keygen(ek = rdi, dk = rsi, a = rdx, se = rcx, scratch = r8)`;
* `vg_mlkem*_kpke_encrypt(ct = rdi, a = rsi, t = rdx, r = rcx, m = r8, scratch = r9)`;
* `vg_mlkem*_kpke_decrypt(m = rdi, s = rsi, ct = rdx, scratch = rcx)`.

Their contracts are in `Proof/MlKem/X86_64/KpkeKg.lean`, `KpkeEnc.lean` and
`KpkeDec.lean`.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64

open VG.X86_64

/-! ## Calls of the K-PKE functions -/

/-- What the names of the K-PKE functions end with. -/
def KMul.encS : KMul → String
  | .avx2 => ""
  | .avx512 => "_avx512"

/-- The code of `vg_mlkem*_kpke_keygen` of the parameter set `L`. -/
def KMul.kg (L : Kem) : KMul → Prog isa
  | .avx2 => Y.keygen L.k
  | .avx512 => Z.keygen L.k

/-- `vg_mlkem*_kpke_keygen(ek, dk, a, se, scratch)`. -/
def Kem.kpkeKgAt (L : Kem) (M : KMul) (ek dk a se z : Ptr) : Prog isa :=
  .seq (.block (lea .rdi ek ++ lea .rsi dk ++ lea .rdx a ++ lea .rcx se ++ lea .r8 z))
    (.call (L.p.fn "kpke_keygen" ++ M.encS) (M.kg L))

/-- The code of `vg_mlkem*_kpke_encrypt` of the parameter set `L`. -/
def KMul.enc (L : Kem) : KMul → Prog isa
  | .avx2 => Y.encrypt L.k L.du L.dv
  | .avx512 => Z.encrypt L.k L.du L.dv

/-- `vg_mlkem*_kpke_encrypt(ct, a, t, r, m, scratch)`. -/
def Kem.kpkeEncAt (L : Kem) (M : KMul) (ct a t r m z : Ptr) : Prog isa :=
  .seq (.block (lea .rdi ct ++ lea .rsi a ++ lea .rdx t ++ lea .rcx r ++ lea .r8 m ++ lea .r9 z))
    (.call (L.p.fn "kpke_encrypt" ++ M.encS) (M.enc L))

/-- The code of `vg_mlkem*_kpke_decrypt` of the parameter set `L`. -/
def KMul.dec (L : Kem) : KMul → Prog isa
  | .avx2 => Y.decrypt L.k L.du L.dv
  | .avx512 => Z.decrypt L.k L.du L.dv

/-- `vg_mlkem*_kpke_decrypt(m, s, ct, scratch)`. -/
def Kem.kpkeDecAt (L : Kem) (M : KMul) (m s ct z : Ptr) : Prog isa :=
  .seq (.block (lea .rdi m ++ lea .rsi s ++ lea .rdx ct ++ lea .rcx z))
    (.call (L.p.fn "kpke_decrypt" ++ M.encS) (M.dec L))

end VG.Impl.MlKem.X86_64
