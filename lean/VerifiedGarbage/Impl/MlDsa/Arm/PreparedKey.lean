module

public import VerifiedGarbage.Impl.MlDsa.Arm.Sign.Frag
public import VerifiedGarbage.Impl.MlDsa.Arm.Sign.Sign
public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Impl.MlDsa.Arm.Pack.Encode
public import VerifiedGarbage.Spec.MlDsa

/-!
# ML-DSA on 32-bit ARM: preparing keys

`vg_mldsa*_prepare_verifying_key_matrix(pk, prepared, scratch)` and
`vg_mldsa*_prepare_signing_key_matrix(sk, prepared, scratch)` copy the encoded
key to `prepared`, and write its flag and rows after it: for each row `r`,
`NTT(t₁[r] · 2ᵈ)` of a public key or `NTT(t₀[r])` of a private key, and
`Â[r, 0], …, Â[r, ℓ - 1]`, each made in its place. The flag, in memory, starts
as 1 and is ANDed with each sampler's result.

As the signing function does (`Sign/Frag.lean`), they keep the address of
each buffer in a callee-saved register: the key in `r4`, `prepared` in `r8`
and `scratch`, in the layout of the signing function's, in `r7`. These and
`lr` are saved in one frame (`entry`), whose pop restores `r4`, after `r7`,
`r8` and `lr` are loaded back from it.
-/

@[expose] public section

namespace VG.Impl.MlDsa.Arm.PreparedKey

open VG.Arm VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyKind)
open VG.Impl.MlDsa.Arm.Sign (Prims Ptr Arg callR lea setB copy seqR sc oRS oPS nttAt bitUnpackAt skT0)

/-- `body` with the key in `r4`, `prepared` in `r8` and `scratch` in `r7`, in
a frame saving our caller's `r4`, `r7`, `r8` and `lr`. -/
def entry (body : Prog isa) : Prog isa :=
  .frame (.push [.r4, .r7, .r8, .lr])
    (.seq (.block [.mov .r4 (.reg .r0), .mov .r8 (.reg .r1), .mov .r7 (.reg .r2)])
      (.seq body (.seq (.block [.ldrSp .r7 4]) (.seq (.block [.ldrSp .r8 8]) (.block [.ldrSp .lr 12])))))
    (.pop .r4 16)

/-- Row `r` of the matrix key. -/
abbrev rowAt (p : Params) (k : KeyKind) (r : Nat) : Ptr := (.r8, matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * r))

/-- Entry `e` of `Â`, `Â[e / ℓ, e % ℓ]`, in the matrix key. -/
abbrev entAt (p : Params) (k : KeyKind) (e : Nat) : Ptr :=
  (.r8, matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * (e / p.ℓ) + (e % p.ℓ + 1)))

/-- The flag starts as 1. -/
def initFlag (p : Params) (k : KeyKind) : List Instr :=
  lea .r1 (.r8, k.len p) ++
    ([.mov .r0 (.imm 1), .str .r0 .r1 0, .mov .r0 (.imm 0), .str .r0 .r1 4] : List Instr)

/-- The flag ANDed with the result in `r0`. -/
def andFlag (p : Params) (k : KeyKind) : List Instr :=
  lea .r1 (.r8, k.len p) ++ ([.ldr .r2 .r1 0, .dp .and .r2 .r2 (.reg .r0), .str .r2 .r1 0] : List Instr)

/-- The polynomial of the key that row `r` begins with, before its NTT: `t₁[r] · 2ᵈ` or `t₀[r]`. -/
def unpack (P : Prims) (p : Params) : KeyKind → Nat → Prog isa
  | .verifying, r => callR "vg_mldsa_unpack_t1" Pack.unpackT1 [.ptr (.r4, 32 + 320 * r), .ptr (rowAt p .verifying r)]
  | .signing, r => bitUnpackAt P (.r4, skT0 p r) 416 4095 4096 (rowAt p .signing r)

/-- Entry `e` of `Â`, sampled from the seed at `RS`, which begins with `ρ`. -/
def sample (P : Prims) (p : Params) (k : KeyKind) (e : Nat) : Prog isa :=
  .seq (.block (setB (sc (oRS + 32)) (e % p.ℓ) ++ setB (sc (oRS + 33)) (e / p.ℓ)))
    (.seq (callR "vg_mldsa_rej_ntt_poly" P.rejNTT [.ptr (sc oRS), .ptr (entAt p k e), .ptr (sc oPS)])
      (.block (andFlag p k)))

/-- Row `r`. -/
def row (P : Prims) (p : Params) (k : KeyKind) (r : Nat) : Prog isa :=
  .seq (unpack P p k r) (.seq (nttAt P (rowAt p k r)) (seqR (sample P p k) (p.ℓ * r) p.ℓ))

/-- The matrix key, with the buffers in their registers. -/
def body (P : Prims) (p : Params) (k : KeyKind) : Prog isa :=
  .seq (copy (.r8, 0) (.r4, 0) (k.len p)) (.seq (copy (sc oRS) (.r4, 0) 32)
    (.seq (.block (initFlag p k)) (seqR (row P p k) 0 p.k)))

/-- `vg_mldsa*_prepare_verifying_key_matrix(pk = r0, prepared = r1, scratch = r2)` and
`vg_mldsa*_prepare_signing_key_matrix(sk = r0, prepared = r1, scratch = r2)`. -/
def prepare (P : Prims) (p : Params) (k : KeyKind) : Prog isa := entry (body P p k)

end VG.Impl.MlDsa.Arm.PreparedKey
