module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.KeyGen.Frag
public import VerifiedGarbage.Spec.MlDsa

/-!
# ML-DSA on PPC64LE: `vg_mldsa44_keygen`, `vg_mldsa65_keygen`, `vg_mldsa87_keygen`

As on 32-bit ARM (`Impl/MlDsa/Arm/KeyGen/KeyGen.lean`).
`keyGen P p (seed = r3, pk = r4, sk = r5, scratch = r6) -> r3`:
`ML-DSA.KeyGen_internal(ξ)` (FIPS 204 Algorithm 6) of the parameter set
`p`, with `ξ` at `seed`, as calls of the primitives `P` and of the SHA-3
sponge functions. It keeps `seed` in `r30`, `pk` in `r29`, `sk` in `r28`,
`scratch` in `r31` and the AND of the results of the samplers in `r24`, and
saves our caller's `r24`–`r31` and our return address in `scratch`
(`Frag.lean`).

The layout of `scratch` (in bytes): the Keccak state at 0 and the sponge
functions' working space at 200, the saved registers at 840 (as ML-KEM's);
`k` and `ℓ` at 920 (`oKL`); `(ρ, ρ′, K)` at 1024 (`oHX`, 128 bytes); `ρ`
at 1152 (`oSA`, 32 bytes); the seed of `RejBoundedPoly` at
1216 (`oSB`, 66 bytes); the working space of the primitives at 2048
(2048 bytes); and polynomials of 1024 bytes from 4096 (`oP j`): `s₁[j]`
(then `ŝ₁[j]`) is polynomial `j`, `s₂[i]` polynomial `ℓ + i`, `t`, `t₁` and
`t₀` the three after them, and then, from polynomial `ℓ + k + 5`, the two
rows of `Â` in use: each two rows of `Â` are sampled over the two before
them, once those are used.

1. `(ρ, ρ′, K) = H(ξ ‖ k ‖ ℓ, 128)`, and `ρ` and `ρ′` to the seeds.
2. `s₁ ‖ s₂ = RejBoundedPoly(ρ′ ‖ r ‖ 0)` (`ExpandS`). After each, `r24 ← r24 ∧ result`, and the
   polynomial is ANDed with `-result` (`mask`): it is zero if the sampler
   failed, so that every polynomial is reduced, and small, whatever the
   samplers return, without a branch.
3. `ρ` and `K` to `sk`; `s₁` and `s₂`, `BitPack`ed, to `sk`; `ŝ₁ = NTT(s₁)`.
4. For each two rows of `Â`: `Â[i, j] = RejNTTPoly(ρ ‖ j ‖ i)` (`ExpandA`),
   two entries at a time (`vg_mldsa_rej_ntt_x2`), masked as in 2; and for
   each row `i` of them, `t = NTT⁻¹(Σⱼ Â[i, j] ŝ₁[j]) + s₂[i]`, `Power2Round`, and
   `t₁` `SimpleBitPack`ed to `pk`, `t₀` `BitPack`ed to `sk`; `ρ` to `pk`.
5. `tr = H(pk, 64)` to `sk`; return `r24`.

Every address and branch depends only on the pointers, but for what the
samplers leak (`ρ` and which half-bytes `RejBoundedPoly` rejects).
-/

@[expose] public section

namespace VG.Impl.MlDsa.PPC64LE.KeyGen

open VG.PPC64LE
open VG.Impl.MlKem.PPC64LE (hash copy topEnd)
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
  /-- `vg_mldsa_rej_bounded_poly` -/
  rejBounded : Prog isa
  /-- `vg_mldsa_power2round` -/
  power2Round : Prog isa
  /-- `vg_mldsa_simple_bit_pack` -/
  simpleBitPack : Prog isa
  /-- `vg_mldsa_bit_pack` -/
  bitPack : Prog isa

/-! ## The layout of the working space -/

def oKL : Nat := 920
def oHX : Nat := 1024
def oSA : Nat := 1152
def oSB : Nat := 1216
def oSS : Nat := 2048
/-- Polynomial `j`. -/
def oP (j : Nat) : Nat := 4096 + 1024 * j

/-- `scratch + off`. -/
abbrev sc (off : Nat) : Ptr := (.r31, off)
/-- `s₁ ‖ s₂`, entry `r`. -/
abbrev sP (r : Nat) : Ptr := sc (oP r)
abbrev tP (p : Params) : Ptr := sc (oP (p.ℓ + p.k))
abbrev t1P (p : Params) : Ptr := sc (oP (p.ℓ + p.k + 1))
abbrev t0P (p : Params) : Ptr := sc (oP (p.ℓ + p.k + 2))
/-- Entry `e` of the two rows of `Â` in use. -/
abbrev wP (p : Params) (e : Nat) : Ptr := sc (oP (p.ℓ + p.k + 5 + e))

/-- The length of a packed polynomial of `s₁` or `s₂`, `32 · bitlen (2η)`. -/
def lenS (p : Params) : Nat := 32 * bitlen (2 * p.η)
/-- Where `t₀` starts in `sk`. -/
def oT0 (p : Params) : Nat := 128 + lenS p * (p.ℓ + p.k)

/-! ## Calls of the primitives -/

section
variable (P : Prims)

def nttAt (f : Ptr) : Prog isa := callAt "vg_mldsa_ntt" P.ntt [(.r3, .ptr f), (.r4, .ptr (sc oSS))]

def invNttAt (f : Ptr) : Prog isa :=
  callAt "vg_mldsa_inv_ntt" P.invNtt [(.r3, .ptr f), (.r4, .ptr (sc oSS))]

def mulAt (h f g : Ptr) : Prog isa :=
  callAt "vg_mldsa_multiply_ntt" P.mul [(.r3, .ptr h), (.r4, .ptr f), (.r5, .ptr g)]

def mulAddAt (h f g : Ptr) : Prog isa :=
  callAt "vg_mldsa_multiply_add_ntt" P.mulAdd [(.r3, .ptr h), (.r4, .ptr f), (.r5, .ptr g)]

def addAt (f g : Ptr) : Prog isa := callAt "vg_mldsa_add" P.add [(.r3, .ptr f), (.r4, .ptr g)]

def rejBoundedAt (seed : Ptr) (eta : Nat) (a : Ptr) : Prog isa :=
  callAt "vg_mldsa_rej_bounded_poly" P.rejBounded
    [(.r3, .ptr seed), (.r4, .imm eta), (.r5, .ptr a), (.r6, .ptr (sc oSS))]

def power2RoundAt (t t1 t0 : Ptr) : Prog isa :=
  callAt "vg_mldsa_power2round" P.power2Round [(.r3, .ptr t), (.r4, .ptr t1), (.r5, .ptr t0)]

def simpleBitPackAt (f : Ptr) (b : Nat) (out : Ptr) (len : Nat) : Prog isa :=
  callAt "vg_mldsa_simple_bit_pack" P.simpleBitPack [(.r3, .ptr f), (.r4, .imm b), (.r5, .ptr out), (.r6, .imm len)]

def bitPackAt (f : Ptr) (a b : Nat) (out : Ptr) (len : Nat) : Prog isa :=
  callAt "vg_mldsa_bit_pack" P.bitPack
    [(.r3, .ptr f), (.r4, .imm a), (.r5, .imm b), (.r6, .ptr out), (.r7, .imm len)]

end

/-! ## The pieces -/

/-- `(ρ, ρ′, K) = H(ξ ‖ k ‖ ℓ, 128)`, `ρ` to the seed of `RejNTTPoly`, and
`ρ′ ‖ 0` to that of `RejBoundedPoly`. -/
def seeds (p : Params) : Prog isa :=
  .seq (.block (setB (sc oKL) p.k ++ setB (sc (oKL + 1)) p.ℓ))
    (.seq (hash 136 0x1f [⟨.r30, 0, 32⟩, ⟨.r31, oKL, 2⟩] [⟨.r31, oHX, 128⟩])
      (.seq (copy .r31 oHX .r31 oSA 32) (.seq (copy .r31 (oHX + 32) .r31 oSB 64) (.block (setB (sc (oSB + 65)) 0)))))

/-- Entries `2e` and `2e + 1` of the two rows of `Â` from row `b`, entry `e'` of
which is `Â[b + e' / ℓ, e' % ℓ] = RejNTTPoly(ρ ‖ e' % ℓ ‖ b + e' / ℓ)`, both from
one call of `vg_mldsa_rej_ntt_x2`, whose working space is that of `t`, `t₁` and
`t₀` and what follows them. -/
def expP (p : Params) (b e : Nat) : Prog isa :=
  .seq (pairAt (sc oSA) (wP p (2 * e)) (wP p (2 * e + 1)) (tP p) (2 * e % p.ℓ) (b + 2 * e / p.ℓ)
      ((2 * e + 1) % p.ℓ) (b + (2 * e + 1) / p.ℓ))
    (sampled2 (wP p (2 * e)) (wP p (2 * e + 1)))

/-- Entry `r` of `s₁ ‖ s₂`: `RejBoundedPoly(ρ′ ‖ r ‖ 0)`. -/
def expS (P : Prims) (p : Params) (r : Nat) : Prog isa :=
  .seq (.block (setB (sc (oSB + 64)) r)) (sampled (rejBoundedAt P (sc oSB) p.η (sP r)) (sP r))

/-- `ρ` to `pk` and `sk`, and `K` to `sk`. -/
def copies : Prog isa :=
  .seq (copy .r31 oHX .r29 0 32) (.seq (copy .r31 oHX .r28 0 32) (copy .r31 (oHX + 96) .r28 32 32))

/-- Entry `r` of `s₁ ‖ s₂`, packed to `sk`. -/
def packS (P : Prims) (p : Params) (r : Nat) : Prog isa :=
  bitPackAt P (sP r) p.η p.η (.r28, 128 + lenS p * r) (lenS p)

/-- `ŝ₁[j] = NTT(s₁[j])`. -/
def nttS (P : Prims) (j : Nat) : Prog isa := nttAt P (sP j)

/-- Row `i`, whose row of `Â` is from entry `w` of the two in use:
`t = NTT⁻¹(Σⱼ Â[i, j] ŝ₁[j]) + s₂[i]`, and its `t₁` to `pk` and `t₀` to `sk`. -/
def row (P : Prims) (p : Params) (w i : Nat) : Prog isa :=
  .seq (mulAt P (tP p) (wP p w) (sP 0))
    (.seq (seqR (fun j => mulAddAt P (tP p) (wP p (w + j)) (sP j)) 1 (p.ℓ - 1))
    (.seq (invNttAt P (tP p)) (.seq (addAt P (tP p) (sP (p.ℓ + i)))
    (.seq (power2RoundAt P (tP p) (t1P p) (t0P p))
    (.seq (simpleBitPackAt P (t1P p) 1023 (.r29, 32 + 320 * i) 320)
      (bitPackAt P (t0P p) 4095 4096 (.r28, oT0 p + 416 * i) 416))))))

/-- `tr = H(pk, 64)` to `sk`. -/
def trHash (p : Params) : Prog isa := hash 136 0x1f [⟨.r29, 0, p.pkLen⟩] [⟨.r28, 64, 64⟩]

/-- Rows `2h` and `2h + 1`, with the sampling of their rows of `Â`. -/
def rows2 (P : Prims) (p : Params) (h : Nat) : Prog isa :=
  .seq (seqR (expP p (2 * h)) 0 p.ℓ) (.seq (row P p 0 (2 * h)) (row P p p.ℓ (2 * h + 1)))

/-- Everything after `s₁` and `s₂` are sampled. -/
def rest (P : Prims) (p : Params) : Prog isa :=
  .seq copies (.seq (seqR (packS P p) 0 (p.ℓ + p.k)) (.seq (seqR (nttS P) 0 p.ℓ)
    (.seq (seqR (rows2 P p) 0 (p.k / 2)) (trHash p))))

/-- `vg_mldsa*_keygen` for the parameter set `p`, calling the primitives `P`. -/
def keyGen (P : Prims) (p : Params) : Prog isa :=
  .seq (.block pro) (.seq (seeds p) (.seq (seqR (expS P p) 0 (p.ℓ + p.k))
    (.seq (rest P p) (.block topEnd))))

end VG.Impl.MlDsa.PPC64LE.KeyGen
