module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.KeyGen

/-!
# ML-DSA on AArch64: `vg_mldsa44_verify`, `vg_mldsa65_verify`, `vg_mldsa87_verify`

The layout and the pieces of `vg_mldsa*_verify(pk = x0, mu = x1, sig = x2, scratch = x3) -> w0`
(the function is `Optimized.lean`'s):
`ML-DSA.Verify_internal(pk, M′, σ)` (FIPS 204 Algorithm 8) with the message
representative `μ` given (`verifyMu`), for the parameter set `p`, as calls of
the primitives `P` and of the SHA-3 sponge functions (`KeyGen/Frag.lean`).
It copies `mu` to `scratch` (`muIn`), and keeps
`pk` in `x25`, `sig` in `x27` and `scratch` in `x26`, and its result so far in `x24`.

The layout of `scratch` (in bytes) is that of key generation where they
share a buffer: the Keccak state at 0 and the sponge functions' working
space at 200, the saved registers at 840; the recomputed commitment hash
`c̃′` at 1024 (`oCT`, at most 64 bytes); the seed of `RejNTTPoly` at 1152
(`oSA`, 34 bytes); the working space of the primitives at 2048 (2048
bytes); and polynomials of 1024 bytes from 4096 (`oP j`): `w1Encode(w′₁)` (at
most 1024 bytes), the hint `h` (`k` polynomials), `-c`, `z` (`ℓ`), `w′`, and
`c`, which is not needed once `-c` is there. What only a key without the
matrix needs comes last: the `3ℓ` entries of three rows of `Â` (`gP`), which
each three rows sampled take in turn, and the working space of the matrix's
samplers (`oRV`, 8 KiB).

1. `h ← HintBitUnpack` of the last `ω + k` bytes of `σ`
   (`vg_mldsa_hint_bit_unpack`); `x24` is its result, and it returns 0 at
   once if the hint is malformed.
2. `z[i] = BitUnpack` of the `i`-th piece of `σ`, and
   `x24 ← x24 ∧ (‖z[i]‖∞ < γ₁ - β)`; it returns 0 if one of them is not.
3. `c = SampleInBall(c̃)`, `ẑ[i] = NTT(z[i])`, and `NTT(-c)` just before them.
4. For each three rows: `ρ` (`pk[0 : 32]`) to the seeds, and their entries
   `Â[r, s] = RejNTTPoly(ρ ‖ s ‖ r)`, three at a time. Each sampler's result,
   `c`'s too, is ANDed into `x24`. A sampler that fails leaves its output
   unspecified, and masking it with the result makes it reduced (zero):
   without a branch on the result (`sampled`), but for the matrix's
   three-at-a-time sampler, whose result is a function of `ρ` and which is
   masked only if it failed (`mask3`). Then, for each row `r` of them:
   `t̂ = NTT(t₁[r] · 2ᵈ)`, written just before the row's entries (over `c`, or the
   last entry of the row before, which are no longer needed), so that
   `w′ = NTT⁻¹(Σₛ Â[r, s] ẑ[s] + t̂ · NTT(-c))` is one sum of `ℓ + 1` products;
   `w′₁ = UseHint(h[r], w′)`, and its `SimpleBitPack` to `w1Encode(w′₁)`.
5. `c̃′ = H(μ ‖ w1Encode(w′₁), λ/4)`, and `x24 ← 0` unless `c̃′ = c̃`, without
   a branch.

It returns `x24`. Every address and branch depends only on the pointers,
the public key and the signature (which the function may leak).
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Verify

variable (c : Impl.Sha3.AArch64.Callee)

open VG.AArch64 VG.Impl.MlDsa.AArch64.Call
open VG.Impl.MlDsa.AArch64.KeyGen
open VG.Impl.MlKem.AArch64 (copy32)
open VG.Spec.MlDsa (Params bitlen q)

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

/-! ## The layout of the working space -/

/-- `c̃′`. -/
def oCT : Nat := 1024
/-- Where `μ` is copied in `scratch` before the prologue
(`muIn`). -/
def oMV : Nat := 896

/-- Copy the 64 bytes of `μ` (at `x1`) to `scratch + oMV`, before the
prologue (`KeyGen.pro`), which keeps `pk` in `x25`, `sig` in `x27` and
`scratch` in `x26`. -/
def muIn : List Instr := copy32 .x1 0 .x3 oMV ++ copy32 .x1 32 .x3 (oMV + 32)

/-- `w1Encode(w′₁)` (at most 1024 bytes), first, so that its offset is below 2¹⁶, which the sponge takes. -/
abbrev bP (_ : Params) : Ptr := sc (oP 0)
abbrev hP (_ : Params) (r : Nat) : Ptr := sc (oP (1 + r))
/-- `-c`, just before `z`. -/
abbrev nP : Ptr := sc (oP (1 + p.k))
abbrev zP (i : Nat) : Ptr := sc (oP (2 + p.k + i))
abbrev wP : Ptr := sc (oP (2 + p.k + p.ℓ))
/-- `c`, just before the entries of `Â`. -/
abbrev cP : Ptr := sc (oP (3 + p.k + p.ℓ))
/-- Entry `g` of three rows of `Â`. -/
abbrev gP (g : Nat) : Ptr := sc (oP (4 + p.k + p.ℓ + g))
/-- `NTT(t₁[r] · 2ᵈ)`, the polynomial just before the entries of row `r`, where those of row `i` (of 3) go. -/
abbrev tP (i : Nat) : Ptr := sc (oP (3 + p.k + p.ℓ) + 1024 * (p.ℓ * i))
/-- The 8 KiB of working space of the matrix's samplers, after the entries of `Â`. -/
def oRV : Nat := oP (4 + p.k + p.ℓ + 3 * p.ℓ)

end

/-! ## The comparison -/

/-- One byte of `a ⊕ b` ORed into `x10`. -/
def cmpBody : List Instr :=
  [.ldrb .x9 .x0 0, .ldrb .x11 .x1 0, .logic .eor .x .x9 .x9 .x11, .logic .orr .x .x10 .x10 .x9,
    .addImm .x .x0 .x0 1, .addImm .x .x1 .x1 1, .subImm .x .x2 .x2 1]

/-- `x24 ← 0` unless the `n` bytes at `a` and `b` are equal, without a
branch: `x10` is the OR of the XORs of their bytes, so 0 exactly when they
are equal, and `(x10 - 1) >> 63` then 1, and 0 otherwise. -/
def cmpAnd (a b : Ptr) (n : Nat) : Prog isa :=
  .seq (.block (glue [(.x0, .ptr a), (.x1, .ptr b), (.x2, .imm n)] ++ ([.movz .x .x10 0 0] : List Instr)))
    (.seq (.loop (.block cmpBody) (.nonzero .x .x2))
      (.block [.subImm .x .x10 .x10 1, .lsr .x .x10 .x10 63, .logic .and .w .x24 .x24 .x10]))

/-! ## The pieces -/

section
variable (P : Prims) (p : Params)

/-- `h`, and `x24 ←` the result. -/
def hint : Prog isa :=
  .seq (hintUnpackAt P (.x27, oHint p) (p.ω + p.k) p.ω (hP p 0) (256 * p.k)) (.block and24)

/-- `z[i]`, and `x24 ← x24 ∧ (‖z[i]‖∞ < γ₁ - β)`. -/
def zOne (i : Nat) : Prog isa :=
  .seq (bitUnpackAt P (.x27, p.ctildeLen + lenZ p * i) (lenZ p) (p.γ₁ - 1) p.γ₁ (zP p i))
    (.seq (normLtAt P (zP p i) (p.γ₁ - p.β)) (.block and24))

/-- `c`. -/
def ball : Prog isa := sampled (ballAt P (sc oSS) (.x27, 0) p.ctildeLen p.τ (cP p)) (cP p)

end

end VG.Impl.MlDsa.AArch64.Verify
