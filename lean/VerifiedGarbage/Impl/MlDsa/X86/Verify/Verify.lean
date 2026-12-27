module

public import VerifiedGarbage.Impl.MlDsa.X86.KeyGen.Call
public import VerifiedGarbage.Spec.MlDsa
public import VerifiedGarbage.Spec.MlDsa.MatrixKey

/-!
# ML-DSA on x86 (32-bit): `vg_mldsa{44,65,87}_verify_core`

`verify P p (pk, mu, sig, scratch) -> eax`: `ML-DSA.Verify_internal(pk, M′, σ)`
(FIPS 204 Algorithm 8) with the message representative `μ` given
(`verifyMu`), for the parameter set `p`, as calls of the primitives `P`
(`Prims`, any implementations of them) and of the SHA-3 sponge functions. As
key generation (`Impl/MlDsa/X86/KeyGen/`), it is a leaf that keeps `scratch`
(argument 3) in `esi`, and its result so far in the word `oACC` of
`scratch`. It is the code that `vg_mldsa*_verify` and
`vg_mldsa*_verify_prepared_matrix` share (`Entry.lean`): if the word `oKEYS`
of `scratch` is not 0, `pk` is a matrix key with rows, `t̂₁[r] = NTT(t₁[r] · 2ᵈ)`
and `Â[r, 0], …, Â[r, ℓ - 1]`, which it uses where they are; and otherwise it
computes a row at a time in `scratch`. The products of a row are a function of
their own (`rowProducts`), so that both have the same code.

The layout of `scratch` (in bytes): the Keccak state at 0 and the sponge
functions' working space at 200; the result at 900 (`oACC`); whether `Â` is
given at 1088 (`oKEYS`); the seed of `RejNTTPoly` at 1152 (`oSB`, 34 bytes); `w1Encode(w′₁)` at 2048 (`oB`, at
most 1024 bytes); `c̃′` at 3072 (`oCT`, at most 64 bytes); the working space
of the primitives at 4096 (2048 bytes); and polynomials of 1024 bytes from
8192 (`oP j`): the hint `h` (polynomials 0 to `k - 1`), `z` (8 to 14), `c`
(15), `w′₁` (16), a temporary (17), `w′` (18), and, if `Â` is not given, the
row in use, `t̂₁[r]` (19) and `Â[r, s]` (`20 + s`).

1. `h ← HintBitUnpack` of the last `ω + k` bytes of `σ`, and the result is
   its value: 0 if the hint is malformed, and then it returns 0.
2. `z[i] = BitUnpack` of the `i`-th piece of `σ`, and the result ANDed with
   `‖z[i]‖∞ < γ₁ - β`; it returns 0 if one of them is not.
3. `ρ` (`pk[0 : 32]`) to the seed, and `c = SampleInBall(c̃)`.
4. `ẑ[i] = NTT(z[i])`, `ĉ = NTT(c)`; for each row `r`, if it is not
   given, `Â[r, s] = RejNTTPoly(ρ ‖ s ‖ r)` and `t̂₁[r]`;
   `w′ = NTT⁻¹(Σₛ Â[r, s] ẑ[s] - ĉ · t̂₁[r])`, `w′₁ = UseHint(h[r], w′)`,
   and its `SimpleBitPack` to `oB + r · 32 bitlen b`.
   Each sampler's result, of `c` and of `Â[r, s]`, is ANDed into the result,
   and its output masked with it (`maskA`), so that it is reduced whatever the
   sampler returns, without a branch on it.
5. `c̃′ = H(μ ‖ w1Encode(w′₁), λ/4)` to `oCT`, and the result ANDed with
   `c̃′ = c̃`, without a branch.

It returns the result. Every address and branch depends only on the pointers,
the public key and the signature (which the function may leak), whether `Â` is
given, and not on the results of the samplers.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86.Verify

open VG.X86
open VG.Impl.MlKem.X86 (Buf ptrTo st8 copyW maskA hash2 leaf at_ ldsc)
open VG.Impl.MlDsa.X86.KeyGen (Arg callP callPR seqR)
open VG.Spec.MlDsa (Params bitlen q matrixKeyRows)

/-- The code of the primitives verification calls. -/
structure Prims where
  /-- `vg_mldsa_ntt` -/
  ntt : Prog isa
  /-- `vg_mldsa_inv_ntt` -/
  invNtt : Prog isa
  /-- `vg_mldsa_row_products{ℓ}` (`rowProducts`) -/
  row : Nat → Prog isa
  /-- `vg_mldsa_rej_ntt_poly` -/
  rejNtt : Prog isa
  /-- `vg_mldsa_sample_in_ball` -/
  ball : Prog isa
  /-- `vg_mldsa_use_hint` -/
  useHint : Prog isa
  /-- `vg_mldsa_simple_bit_pack` -/
  simpleBitPack : Prog isa
  /-- `vg_mldsa_bit_unpack` -/
  bitUnpack : Prog isa
  /-- `vg_mldsa_unpack_t1` -/
  unpackT1 : Prog isa
  /-- `vg_mldsa_hint_bit_unpack` -/
  hintUnpack : Prog isa
  /-- `vg_mldsa_norm_lt` -/
  normLt : Prog isa

/-! ## The layout of the working space -/

/-- `scratch` is argument 3. -/
abbrev vS : Nat := 3
def oACC : Nat := 900
def oKEYS : Nat := 1088
def oSB : Nat := 1152
def oB : Nat := 2048
def oCT : Nat := 3072
def oSS : Nat := 4096
/-- Polynomial `j`. -/
def oP (j : Nat) : Nat := 8192 + 1024 * j

/-- A buffer of `scratch`. -/
abbrev sb (o l : Nat) : Buf := ⟨vS, o, l⟩
/-- Polynomial `j` of `scratch`. -/
abbrev pB (j : Nat) : Buf := sb (oP j) 1024
abbrev pZ (i : Nat) : Buf := pB (8 + i)
abbrev pC : Buf := pB 15
abbrev pW1 : Buf := pB 16
abbrev pW : Buf := pB 18
/-- `t̂₁[r] = NTT(t₁[r] · 2ᵈ)`, for the row `r` in use. -/
abbrev pT1 : Buf := pB 19
/-- `Â[r, s]`, for the row `r` in use. -/
abbrev pA (s : Nat) : Buf := pB (20 + s)

/-- The hint, as `k` polynomials. -/
abbrev hB (k : Nat) : Buf := sb (oP 0) (256 * k * 4)
/-- The working space of the primitives. -/
abbrev ssB (l : Nat) : Buf := sb oSS l

section
variable (p : Params)

/-- The length of a packed `z[i]`, `32(1 + bitlen (γ₁ - 1))` bytes. -/
def lenZ : Nat := 32 * (1 + bitlen (p.γ₁ - 1))

/-- The offset of the hint in the signature. -/
def oHint : Nat := p.ctildeLen + lenZ p * p.ℓ

/-- The bound `(q - 1)/(2γ₂) - 1` of the coefficients of `w₁`. -/
def w1Max : Nat := (q - 1) / (2 * p.γ₂) - 1

/-- The length of a packed `w₁[i]`, `32 · bitlen b`. -/
def w1Len : Nat := 32 * bitlen (w1Max p)

/-- The bytes of `scratch` that it uses. -/
abbrev coreLen : Nat := 8192 + 1024 * (20 + p.ℓ)

/-- `t̂₁[r], Â[r, 0], …, Â[r, ℓ - 1]`, row `r` of the matrix key `pk`. -/
abbrev rowK (r : Nat) : Buf := ⟨0, matrixKeyRows p.pkLen + 1024 * ((p.ℓ + 1) * r), 1024 * (p.ℓ + 1)⟩

/-- The same polynomials, computed in `scratch`. -/
abbrev rowS : Buf := sb (oP 19) (1024 * (p.ℓ + 1))

end

/-! ## The products of a row -/

/-- `vg_mldsa_row_products{ℓ}(w, z, row)`: `w[1] = Σₛ row[s + 1] z[s] - z[7] row[0]`, for `s < ℓ`,
of polynomials in the NTT domain, with `w[0]` a temporary; for any code of
`vg_mldsa_multiply_ntt`, `vg_mldsa_multiply_add_ntt` and `vg_mldsa_sub`. A leaf that keeps `w` in `esi`. -/
def rowProducts (mul mulAdd sub : Prog isa) (ℓ : Nat) : Prog isa :=
  leaf <| .seq (.block [.mov .esi (.mem (at_ .esp 20))]) <|
    .seq (callP 0 "vg_mldsa_multiply_ntt" mul [.buf ⟨0, 1024, 1024⟩, .buf ⟨2, 1024, 1024⟩, .buf ⟨1, 0, 1024⟩]) <|
    .seq (seqR (fun s => callP 0 "vg_mldsa_multiply_add_ntt" mulAdd
      [.buf ⟨0, 1024, 1024⟩, .buf ⟨2, 1024 * (s + 1), 1024⟩, .buf ⟨1, 1024 * s, 1024⟩]) 1 (ℓ - 1)) <|
    .seq (callP 0 "vg_mldsa_multiply_ntt" mul [.buf ⟨0, 0, 1024⟩, .buf ⟨1, 7168, 1024⟩, .buf ⟨2, 0, 1024⟩])
      (callP 0 "vg_mldsa_sub" sub [.buf ⟨0, 1024, 1024⟩, .buf ⟨0, 0, 1024⟩])

/-- The name of `rowProducts` for `ℓ`. -/
def rowName (ℓ : Nat) : String := s!"vg_mldsa_row_products{ℓ}"

/-! ## The result -/

/-- The result ANDed with `eax`. -/
def accAnd : List Instr :=
  [.mov .ecx (.mem (at_ .esi oACC)), .alu .and .ecx (.reg .eax), .store (at_ .esi oACC) .ecx]

/-- `c` if the result is not 0. -/
def ifOk (c : Prog isa) : Prog isa :=
  .seq (.block [.mov .eax (.mem (at_ .esi oACC)), .alu .test .eax (.reg .eax)]) (.ite .ne c (.block []))

/-- `c` if `Â` is not given, and `d` if it is. -/
def ifNoKeys (c d : Prog isa) : Prog isa :=
  .seq (.block [.mov .eax (.mem (at_ .esi oKEYS)), .alu .test .eax (.reg .eax)]) (.ite .e c d)

/-- The OR of the XORs of the bytes at `edi` and `esi`, to `edx`. -/
def cmpBody : List Instr :=
  [.movzx8 .eax (at_ .edi 0), .movzx8 .ebx (at_ .esi 0), .alu .xor .eax (.reg .ebx), .alu .or .edx (.reg .eax),
    .alu .add .edi (.imm 1), .alu .add .esi (.imm 1), .alu .sub .ecx (.imm 1)]

/-- The result ANDed with the equality of the `n` bytes at `a` and `b`, without a
branch: `edx` is the OR of the XORs of their bytes, so 0 exactly when they
are equal (`sub edx, 1` borrows then), and `eax` the mask `-borrow`. The
pointer into `b` is in `esi`, and `scratch` is loaded into it again after
the loop. -/
def cmpAnd (a b : Buf) (n : Nat) : Prog isa :=
  .seq (.block (ptrTo vS .edi a ++ ptrTo vS .esi b ++
      ([.mov .ecx (.imm (BitVec.ofNat 32 n)), .mov .edx (.imm 0)] : List Instr)))
    (.seq (.loop (.block cmpBody) .ne) (.seq (.block (ldsc vS))
      (.block (([.alu .sub .edx (.imm 1), .alu .sbb .eax (.reg .eax)] : List Instr) ++ accAnd))))

/-! ## The pieces -/

section
variable (P : Prims) (p : Params)

/-- `h`, and the result its value. -/
def hint : Prog isa :=
  .seq (callPR vS "vg_mldsa_hint_bit_unpack" P.hintUnpack
      [.buf ⟨2, oHint p, p.ω + p.k⟩, .imm (p.ω + p.k), .imm p.ω, .buf (hB p.k), .imm (256 * p.k)])
    (.block [.store (at_ .esi oACC) .eax])

/-- `z[i]`, and the result ANDed with `‖z[i]‖∞ < γ₁ - β`. -/
def zOne (i : Nat) : Prog isa :=
  .seq (callP vS "vg_mldsa_bit_unpack" P.bitUnpack
      [.buf ⟨2, p.ctildeLen + lenZ p * i, lenZ p⟩, .imm (lenZ p), .imm (p.γ₁ - 1), .imm p.γ₁, .buf (pZ i)])
    (.seq (callPR vS "vg_mldsa_norm_lt" P.normLt [.buf (pZ i), .imm (p.γ₁ - p.β)]) (.block accAnd))

/-- `Â[r, s]`, sampled. -/
def aOne (r s : Nat) : Prog isa :=
  .seq (.block (st8 (oSB + 32) s)) <| .seq (.block (st8 (oSB + 33) r)) <|
  .seq (callPR vS "vg_mldsa_rej_ntt_poly" P.rejNtt [.buf (sb oSB 34), .buf (pA s), .buf (ssB 2048)])
    (maskA oACC (oP (20 + s)))

/-- `ρ` to the seed, and `c`. -/
def samples : Prog isa :=
  .seq (copyW vS ⟨0, 0, 32⟩ (sb oSB 32) 8) <|
  .seq (callPR vS "vg_mldsa_sample_in_ball" P.ball
      [.buf ⟨2, 0, p.ctildeLen⟩, .imm p.ctildeLen, .imm p.τ, .buf pC, .buf (ssB 2048)])
    (maskA oACC (oP 15))

/-- `f ← NTT(f)`. -/
def nttAt (f : Buf) : Prog isa := callP vS "vg_mldsa_ntt" P.ntt [.buf f, .buf (ssB 1024)]

/-- `t̂₁[r]`, computed. -/
def t1Own (r : Nat) : Prog isa :=
  .seq (callP vS "vg_mldsa_unpack_t1" P.unpackT1 [.buf ⟨0, 32 + 320 * r, 320⟩, .buf pT1]) (nttAt P pT1)

/-- `w′ ← Σₛ Â[r, s] ẑ[s] - ĉ · t̂₁[r]`, with row `r` at `b`. -/
def products (b : Buf) : Prog isa :=
  callP vS (rowName p.ℓ) (P.row p.ℓ) [.buf (sb (oP 17) 2048), .buf (sb (oP 8) 8192), .buf b]

/-- Row `r` of `w′` in the NTT domain, with the row computed or in the key. -/
def rowW (r : Nat) : Prog isa :=
  ifNoKeys (.seq (seqR (aOne P r) 0 p.ℓ) (.seq (t1Own P r) (products P p (rowS p)))) (products P p (rowK p r))

/-- Row `r` of `w′` and of `w′₁`, packed to `oB`. -/
def row (r : Nat) : Prog isa :=
  .seq (rowW P p r) <|
  .seq (callP vS "vg_mldsa_inv_ntt" P.invNtt [.buf pW, .buf (ssB 1024)]) <|
  .seq (callP vS "vg_mldsa_use_hint" P.useHint [.buf (pB r), .buf pW, .imm p.γ₂, .buf pW1])
    (callP vS "vg_mldsa_simple_bit_pack" P.simpleBitPack
      [.buf pW1, .imm (w1Max p), .buf (sb (oB + w1Len p * r) (w1Len p)), .imm (w1Len p)])

/-- The NTTs of `z` and `c`, the rows, the hash and the comparison. -/
def compute : Prog isa :=
  .seq (seqR (fun i => nttAt P (pZ i)) 0 p.ℓ) <| .seq (nttAt P pC) <| .seq (seqR (row P p) 0 p.k) <|
  .seq (hash2 vS 0 200 136 0x1f ⟨1, 0, 64⟩ (sb oB (p.k * w1Len p)) (sb oCT p.ctildeLen))
    (cmpAnd (sb oCT p.ctildeLen) ⟨2, 0, p.ctildeLen⟩ p.ctildeLen)

/-- The body: everything between the leaf's saves and restores. -/
def body : Prog isa :=
  .seq (.block [.mov .esi (.mem (at_ .esp (20 + 4 * vS)))]) <| .seq (hint P p) <|
  .seq (ifOk (.seq (seqR (zOne P p) 0 p.ℓ) (ifOk (.seq (samples P p) (compute P p)))))
    (.block [.mov .eax (.mem (at_ .esi oACC))])

/-- `vg_mldsa*_verify` for the parameter set `p`, calling the primitives `P`. -/
def verify : Prog isa := leaf (body P p)

end

end VG.Impl.MlDsa.X86.Verify
