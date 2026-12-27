module

public import VerifiedGarbage.Impl.MlDsa.X86.KeyGen.Call
public import VerifiedGarbage.Spec.MlDsa

/-!
# ML-DSA on x86 (32-bit): `vg_mldsa44_keygen`, `vg_mldsa65_keygen`, `vg_mldsa87_keygen`

`keyGen P p (seed, pk, sk, scratch) -> eax`: `ML-DSA.KeyGen_internal(ξ)`
(FIPS 204 Algorithm 6) of the parameter set `p`, with `ξ` at `seed`, as calls
of the primitives `P` (`Prims`, any implementations of them) and of the
SHA-3 sponge functions. It is a leaf (`Impl.MlKem.X86.leaf`) that keeps
`scratch` (argument 3) in `esi`, as ML-KEM's top-level functions do, and the
AND of the results of the samplers in the word `oACC` of `scratch`.

The layout of `scratch` (in bytes): the Keccak state at 0 and the sponge
functions' working space at 200; `k` and `ℓ` at 896 (`oKL`); the AND of the
samplers' results at 900 (`oACC`); `(ρ, ρ′, K)` at 1024 (`oHX`, 128 bytes);
the seed of `RejNTTPoly` at 1152 (`oSA`, 34 bytes) and of `RejBoundedPoly`
at 1216 (`oSB`, 66 bytes); the working space of the primitives at 2048
(2048 bytes); and polynomials of 1024 bytes from 4096 (`oP j`): `s₁[j]`
(then `ŝ₁[j]`) is polynomial `j`, `s₂[i]` polynomial `ℓ + i`, `t`, `t₁` and
`t₀` the three after them, and then the row of `Â` in use, `Â[r, s]`
polynomial `ℓ + k + 3 + s`: each row of `Â` is sampled over the one before
it, once that is used.

1. `oACC ← 1`; `(ρ, ρ′, K) = H(ξ ‖ k ‖ ℓ, 128)`, and `ρ` and `ρ′` to the seeds.
2. `s₁ ‖ s₂ = RejBoundedPoly(ρ′ ‖ r ‖ 0)` (`ExpandS`). After each, `oACC ← oACC ∧ result`, and the
   polynomial is ANDed with `-result` (`maskA`): it is zero if the sampler
   failed, so that every polynomial is reduced, and small, whatever the
   samplers return, without a branch.
3. `ρ` to `pk` and `ρ` and `K` to `sk`; `s₁` and `s₂`, `BitPack`ed, to `sk`;
   `ŝ₁ = NTT(s₁)`.
4. For each row `i`: `Â[i, j] = RejNTTPoly(ρ ‖ j ‖ i)` (`ExpandA`), masked as
   in 2; `t = NTT⁻¹(Σⱼ Â[i, j] ŝ₁[j]) + s₂[i]`, `Power2Round`,
   and `t₁` `SimpleBitPack`ed to `pk`, `t₀` `BitPack`ed to `sk`.
5. `tr = H(pk, 64)` to `sk`; return `oACC`.

Every address and branch depends only on the pointers, but for what the
samplers leak (`ρ` and which half-bytes `RejBoundedPoly` rejects).
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86.KeyGen

open VG.X86
open VG.Impl.MlKem.X86 (Buf st8 copyW maskA hash1 hash2 leaf at_)
open VG.Spec.MlDsa (Params bitlen)

/-- The code of the primitives key generation calls. -/
structure Prims where
  /-- `vg_mldsa_ntt` -/
  ntt : Prog isa
  /-- `vg_mldsa_inv_ntt` -/
  invNtt : Prog isa
  /-- `vg_mldsa_multiply_ntt` -/
  mul : Prog isa
  /-- `vg_mldsa_multiply_add_ntt` -/
  mulAdd : Prog isa
  /-- `vg_mldsa_add` -/
  add : Prog isa
  /-- `vg_mldsa_rej_ntt_poly` -/
  rejNtt : Prog isa
  /-- `vg_mldsa_rej_bounded_poly` -/
  rejBounded : Prog isa
  /-- `vg_mldsa_power2round` -/
  power2Round : Prog isa
  /-- `vg_mldsa_simple_bit_pack` -/
  simpleBitPack : Prog isa
  /-- `vg_mldsa_bit_pack` -/
  bitPack : Prog isa

/-! ## The layout of the working space -/

/-- `scratch` is argument 3. -/
abbrev kS : Nat := 3
def oKL : Nat := 896
def oACC : Nat := 900
def oHX : Nat := 1024
def oSA : Nat := 1152
def oSB : Nat := 1216
def oSS : Nat := 2048
/-- Polynomial `j`. -/
def oP (j : Nat) : Nat := 4096 + 1024 * j

/-- A buffer of `scratch`. -/
abbrev sb (o l : Nat) : Buf := ⟨kS, o, l⟩
/-- Polynomial `j` of `scratch`. -/
abbrev pB (j : Nat) : Buf := sb (oP j) 1024
/-- `s₁ ‖ s₂`, entry `r`. -/
abbrev sB (r : Nat) : Buf := pB r
abbrev tB (p : Params) : Buf := pB (p.ℓ + p.k)
abbrev t1B (p : Params) : Buf := pB (p.ℓ + p.k + 1)
abbrev t0B (p : Params) : Buf := pB (p.ℓ + p.k + 2)
/-- Entry `j` of the row of `Â` in use. -/
abbrev wB (p : Params) (j : Nat) : Buf := pB (p.ℓ + p.k + 3 + j)
/-- The working space of the primitives: 1024 bytes for the NTTs, 2048 for the samplers. -/
abbrev ssB (l : Nat) : Buf := sb oSS l

/-- The length of a packed polynomial of `s₁` or `s₂`, `32 · bitlen (2η)`. -/
def lenS (p : Params) : Nat := 32 * bitlen (2 * p.η)
/-- Where `t₀` starts in `sk`. -/
def oT0 (p : Params) : Nat := 128 + lenS p * (p.ℓ + p.k)

/-! ## The pieces -/

section
variable (P : Prims) (p : Params)

/-- `oACC ← 1`; `(ρ, ρ′, K) = H(ξ ‖ k ‖ ℓ, 128)`, `ρ` to the seed of
`RejNTTPoly`, and `ρ′ ‖ 0` to that of `RejBoundedPoly`. -/
def seeds : Prog isa :=
  .seq (.block [.mov .eax (.imm 1), .store (at_ .esi oACC) .eax]) <|
  .seq (.block (st8 oKL p.k)) <| .seq (.block (st8 (oKL + 1) p.ℓ)) <|
  .seq (hash2 kS 0 200 136 0x1f ⟨0, 0, 32⟩ (sb oKL 2) (sb oHX 128)) <|
  .seq (copyW kS (sb oHX 32) (sb oSA 32) 8) <|
  .seq (copyW kS (sb (oHX + 32) 64) (sb oSB 64) 16) (.block (st8 (oSB + 65) 0))

/-- `Â[i, j] = RejNTTPoly(ρ ‖ j ‖ i)`, masked. -/
def expA (i j : Nat) : Prog isa :=
  .seq (.block (st8 (oSA + 32) j)) <| .seq (.block (st8 (oSA + 33) i)) <|
  .seq (callPR kS "vg_mldsa_rej_ntt_poly" P.rejNtt [.buf (sb oSA 34), .buf (wB p j), .buf (ssB 2048)])
    (maskA oACC (oP (p.ℓ + p.k + 3 + j)))

/-- Entry `r` of `s₁ ‖ s₂`: `RejBoundedPoly(ρ′ ‖ r ‖ 0)`, masked. -/
def expS (r : Nat) : Prog isa :=
  .seq (.block (st8 (oSB + 64) r)) <|
  .seq (callPR kS "vg_mldsa_rej_bounded_poly" P.rejBounded
      [.buf (sb oSB 66), .imm p.η, .buf (sB r), .buf (ssB 2048)])
    (maskA oACC (oP r))

/-- `ρ` to `pk` and `sk`, and `K` to `sk`. -/
def copies : Prog isa :=
  .seq (copyW kS (sb oHX 32) ⟨1, 0, 32⟩ 8) <| .seq (copyW kS (sb oHX 32) ⟨2, 0, 32⟩ 8)
    (copyW kS (sb (oHX + 96) 32) ⟨2, 32, 32⟩ 8)

/-- Entry `r` of `s₁ ‖ s₂`, packed to `sk`. -/
def packS (r : Nat) : Prog isa :=
  callP kS "vg_mldsa_bit_pack" P.bitPack
    [.buf (sB r), .imm p.η, .imm p.η, .buf ⟨2, 128 + lenS p * r, lenS p⟩, .imm (lenS p)]

/-- `ŝ₁[j] = NTT(s₁[j])`. -/
def nttS (j : Nat) : Prog isa := callP kS "vg_mldsa_ntt" P.ntt [.buf (sB j), .buf (ssB 1024)]

/-- `t ← t + Â[i, j] ŝ₁[j]`, in row `i`. -/
def mulAddS (j : Nat) : Prog isa :=
  callP kS "vg_mldsa_multiply_add_ntt" P.mulAdd [.buf (tB p), .buf (wB p j), .buf (sB j)]

/-- Row `i`, once its row of `Â` is sampled: `t = NTT⁻¹(Σⱼ Â[i, j] ŝ₁[j]) + s₂[i]`, and its `t₁` to `pk` and `t₀` to `sk`. -/
def row (i : Nat) : Prog isa :=
  .seq (callP kS "vg_mldsa_multiply_ntt" P.mul [.buf (tB p), .buf (wB p 0), .buf (sB 0)]) <|
  .seq (seqR (mulAddS P p) 1 (p.ℓ - 1)) <|
  .seq (callP kS "vg_mldsa_inv_ntt" P.invNtt [.buf (tB p), .buf (ssB 1024)]) <|
  .seq (callP kS "vg_mldsa_add" P.add [.buf (tB p), .buf (sB (p.ℓ + i))]) <|
  .seq (callP kS "vg_mldsa_power2round" P.power2Round [.buf (tB p), .buf (t1B p), .buf (t0B p)]) <|
  .seq (callP kS "vg_mldsa_simple_bit_pack" P.simpleBitPack
      [.buf (t1B p), .imm 1023, .buf ⟨1, 32 + 320 * i, 320⟩, .imm 320])
    (callP kS "vg_mldsa_bit_pack" P.bitPack
      [.buf (t0B p), .imm 4095, .imm 4096, .buf ⟨2, oT0 p + 416 * i, 416⟩, .imm 416])

/-- Row `i`, with the sampling of its row of `Â`. -/
def rowA (i : Nat) : Prog isa := .seq (seqR (expA P p i) 0 p.ℓ) (row P p i)

/-- `tr = H(pk, 64)` to `sk`. -/
def trHash : Prog isa := hash1 kS 0 200 136 0x1f ⟨1, 0, p.pkLen⟩ ⟨2, 64, 64⟩

/-- The body: everything between the leaf's saves and restores. -/
def body : Prog isa :=
  .seq (.block [.mov .esi (.mem (at_ .esp (20 + 4 * kS)))]) <| .seq (seeds p) <|
  .seq (seqR (expS P p) 0 (p.ℓ + p.k)) <|
  .seq (copies) <| .seq (seqR (packS P p) 0 (p.ℓ + p.k)) <| .seq (seqR (nttS P) 0 p.ℓ) <|
  .seq (seqR (rowA P p) 0 p.k) <| .seq (trHash p) (.block [.mov .eax (.mem (at_ .esi oACC))])

/-- `vg_mldsa*_keygen` for the parameter set `p`, calling the primitives `P`. -/
def keyGen : Prog isa := leaf (body P p)

end

end VG.Impl.MlDsa.X86.KeyGen
