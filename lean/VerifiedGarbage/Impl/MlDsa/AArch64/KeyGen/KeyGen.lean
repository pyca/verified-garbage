module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.Frag
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejTwo
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Copy
public import VerifiedGarbage.Spec.MlDsa
public import VerifiedGarbage.Impl.MlKem.AArch64.KeyGen

/-!
# ML-DSA on AArch64: `vg_mldsa44_keygen`, `vg_mldsa65_keygen`, `vg_mldsa87_keygen`

`keyGen P p (seed = x0, pk = x1, sk = x2, scratch = x3) -> w0`:
`ML-DSA.KeyGen_internal(ξ)` (FIPS 204 Algorithm 6) of the parameter set
`p`, with `ξ` at `seed`, as calls of the primitives `P` and of the SHA-3
sponge functions (`Frag.lean`). It copies `ξ` to `scratch` (`enter`), and keeps `pk` in `x25`,
`sk` in `x27` and `scratch` in `x26`, and the AND of the results of the
samplers in `x24`.

The layout of `scratch` (in bytes): the Keccak state at 0 and the sponge
functions' working space at 200, the saved registers at 840; `k` and `ℓ`
at 896 (`oKL`); `ξ` at 904 (`oXI`); `(ρ, ρ′, K)` at 1024 (`oHX`, 128 bytes); the seed of
`RejNTTPoly` at 1152 (`oSA`, 34 bytes) and of `RejBoundedPoly` at 1216
(`oSB`, 66 bytes); the seeds of a sampler of several polynomials at 1408 (`oSA4`, 34 or
66 bytes each); the working space of the primitives at 2048 (2048 bytes), and of
the sampler of `s₁ ‖ s₂` (`OptimizedSecrets.lean`);
polynomials of 1024 bytes from 4096 (`oP j`): `s₁[j]` (then `ŝ₁[j]`) is polynomial
`j`, `s₂[i]` polynomial `ℓ + i`, `t` the one after them, and then at most 14
entries of `Â`, from the first of the next row (`wP`); and those samplers' working
space after that (`oR4`, 8 KiB).

1. `(ρ, ρ′, K) = H(ξ ‖ k ‖ ℓ, 128)`, and `ρ` and `ρ′` to the seeds.
2. `s₁ ‖ s₂ = RejBoundedPoly(ρ′ ‖ r ‖ 0)` (`ExpandS`), `BitPack`ed to `sk`;
   `ρ` to `pk`, and `ρ` and `K` to `sk`; `ŝ₁ = NTT(s₁)`.
3. `Â[r, s] = RejNTTPoly(ρ ‖ s ‖ r)` (`ExpandA`): the first entries three per
   call of a sampler, then the others two at a time, while the same call absorbs
   blocks of `pk` for `tr = H(pk, 64)`; between the calls, the rows (step 4) whose
   entries are there, by the plan of the parameter set (`plan`), after which the
   entries left move to the start (`shift`). After each call, `x24 ← x24 ∧ result`. A failed
   sampler of `Â`'s entries has its polynomials zeroed (`maskPub`, which
   branches on the sampler's public result), and that of `s₁ ‖ s₂` gives small
   polynomials whatever it returns, so that every polynomial is reduced, and small.
4. Row `i`, when its entries of `Â` are there:
   `t = NTT⁻¹(Σⱼ Â[i, j] ŝ₁[j])`; then `Power2Round` of
   `t + s₂[i]`, and `t₁` `SimpleBitPack`ed to `pk`, `t₀` `BitPack`ed to `sk`, in
   one call (`Optimized/RowPack.lean`).
5. The rest of `tr` to `sk`; return `x24`.

Every address and branch depends only on the pointers, but for what the
samplers leak (`ρ` and which half-bytes `RejBoundedPoly` rejects).
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.KeyGen

variable (c : Impl.Sha3.AArch64.Callee)

open VG.AArch64 VG.Impl.MlDsa.AArch64.Call
open VG.Impl.MlKem.AArch64 (copy32)
open VG.Spec.MlDsa (Params bitlen)

/-! ## The layout of the working space -/

def oKL : Nat := 896
/-- `ξ`, copied from `seed` before the prologue (`enter`). -/
def oXI : Nat := 904

/-- Copy `ξ` to `scratch + oXI` and move `pk` to `x0`, before the prologue
(`pro`), which keeps `x0` (`pk`) in `x25`, `x2` (`sk`) in `x27` and
`scratch` in `x26`. -/
def enter : List Instr := copy32 .x0 0 .x3 oXI ++ ([.addImm .x .x0 .x1 0] : List Instr)
def oHX : Nat := 1024
def oSA : Nat := 1152
def oSA4 : Nat := 1408
def oSB : Nat := 1216
def oSS : Nat := 2048
/-- Polynomial `j`. -/
def oP (j : Nat) : Nat := 4096 + 1024 * j

/-- Polynomial `j`, as a pointer. -/
abbrev aP (j : Nat) : Ptr := sc (oP j)
/-- `s₁ ‖ s₂`, entry `r`. -/
abbrev sP (r : Nat) : Ptr := sc (oP r)
abbrev tP (p : Params) : Ptr := sc (oP (p.ℓ + p.k))
/-- `Â[r, s]`, entry `e = rℓ + s`, once `r₀` rows are done: entry `ℓr₀` is the first after `t`. -/
def wP (p : Params) (r₀ e : Nat) : Ptr := sc (oP (p.ℓ + p.k + 1 + (e - p.ℓ * r₀)))
/-- The eight KiB of scratch of the samplers of several polynomials, after 14 entries of `Â`. -/
def oR4 (p : Params) : Nat := oP (p.ℓ + p.k + 15)

/-- The state of the public key's hash while entries of `Â` are sampled: in the samplers' scratch, where
`vg_mldsa_rej_ntt_poly2_absorb` keeps it. -/
def oTr (p : Params) : Nat := oR4 p + 4016

/-- The length of a packed polynomial of `s₁` or `s₂`, `32 · bitlen (2η)`. -/
def lenS (p : Params) : Nat := 32 * bitlen (2 * p.η)
/-- Where `t₀` starts in `sk`. -/
def oT0 (p : Params) : Nat := 128 + lenS p * (p.ℓ + p.k)

/-! ## The pieces -/

/-- `(ρ, ρ′, K) = H(ξ ‖ k ‖ ℓ, 128)`, `ρ` to the seed of `RejNTTPoly`, and
`ρ′ ‖ 0` to that of `RejBoundedPoly`. -/
def seedsWith (p : Params) : Prog isa :=
  .seq (.block (setB (sc oKL) p.k ++ setB (sc (oKL + 1)) p.ℓ))
    (.seq (shake256With c [⟨.x26, oXI, 32⟩, ⟨.x26, oKL, 2⟩] [⟨.x26, oHX, 128⟩])
      (.block (copy32 .x26 oHX .x26 oSA ++ copy32 .x26 (oHX + 32) .x26 oSB ++
        copy32 .x26 (oHX + 64) .x26 (oSB + 32) ++ setB (sc (oSB + 65)) 0)))

/-- Copy rho to one 34-byte seed, allowing the unaligned seed stride. -/
def copySeed (j : Nat) : List Instr :=
  lea .x10 .x26 (oSA4+34*j) ++ Impl.MlKem.AArch64.copy32 .x26 oSA .x10 0

/-- Entries `e`, `e + 1` and `e + 2` of `Â`, once `r₀` rows are done. -/
def expA3 (P : Prims) (p : Params) (r₀ e : Nat) : Prog isa :=
  .seq (setIdx3 p.ℓ e)
    (.seq (rej3At P (sc (oR4 p)) (sc oSA4) (wP p r₀ e))
      (.seq (.block and24) (mask3 (wP p r₀ e))))

/-- `ρ` to `pk` and `sk`, and `K` to `sk`. -/
def copies : List Instr :=
  copy32 .x26 oHX .x25 0 ++ copy32 .x26 oHX .x27 0 ++ copy32 .x26 (oHX + 96) .x27 32

/-! ## `Â` beside the hash of `pk` -/

/-- Entries `e` and `e + 1` of `Â`, once `r₀` rows are done, and blocks `d, …, d + n - 1` of `pk` absorbed. -/
def expA2 (P : Prims) (p : Params) (r₀ e d n : Nat) : Prog isa :=
  .seq (setIdx3 p.ℓ e)
    (.seq (rej2AbsorbAt P (sc (oR4 p)) (sc oSA4) (wP p r₀ e) (.x25, 136*d) n)
      (.seq (.block and24) (maskPub (wP p r₀ e) 512)))

/-- What a call of a sampler does. -/
inductive Batch.Kind where
  /-- Three entries. -/
  | three
  /-- Two entries, beside `m` blocks of `pk`. -/
  | two (m : Nat)

/-- The number of entries. -/
def Batch.Kind.num : Batch.Kind → Nat
  | .three => 3
  | .two _ => 2

/-- The number of blocks of `pk`. -/
def Batch.Kind.blocks : Batch.Kind → Nat
  | .three => 0
  | .two m => m

/-- A step of the schedule: a call of a sampler, for the entries that follow, and then `n` rows. -/
structure Batch where
  kind : Batch.Kind
  n : Nat

/-- When the entries of `Â` are sampled: in the batches `first`, before the hash of `pk` starts, and then in
those of `hash`. -/
structure Plan where
  first : List Batch
  hash : List Batch

/-- `m` calls for three entries each, and then `n` rows. -/
def threes (m n : Nat) : List Batch := List.replicate (m - 1) ⟨.three, 0⟩ ++ [⟨.three, n⟩]

/-- The schedule of a parameter set, in which there are never more than 14 entries. -/
def plan (p : Params) : Plan :=
  if p.ℓ = 4 then ⟨threes 4 3, [⟨.two 5, 0⟩, ⟨.two 2, 1⟩]⟩
  else if p.ℓ = 5 then ⟨threes 4 2 ++ threes 4 2, [⟨.two 5, 1⟩, ⟨.two 5, 0⟩, ⟨.two 2, 1⟩]⟩
  else ⟨threes 3 1 ++ threes 4 2 ++ threes 3 1 ++ threes 4 2 ++ threes 2 0,
    [⟨.two 5, 1⟩, ⟨.two 5, 0⟩, ⟨.two 5, 0⟩, ⟨.two 1, 1⟩]⟩

/-- The blocks of `pk` that the batches absorb. -/
def planBlocks (p : Params) : Nat := ((plan p).hash.map (·.kind.blocks)).sum

/-- The entries of `Â` of a batch, from entry `e`, once `r₀` rows are done and `d` blocks of `pk` absorbed. -/
def expB (P : Prims) (p : Params) (r₀ e d : Nat) : Batch.Kind → Prog isa
  | .three => expA3 P p r₀ e
  | .two m => expA2 P p r₀ e d m

/-- After rows `r, …, r + n - 1`: the entries from row `r + n` on, up to entry `e`, to where those of row `r` were. -/
def shift (p : Params) (r n e : Nat) : Prog isa :=
  if n = 0 ∨ e = p.ℓ * (r + n) then .block []
  else PreparedKey.copy (wP p r (p.ℓ * r)) (wP p r (p.ℓ * (r + n))) (1024 * (e - p.ℓ * (r + n)))

/-- No blocks of `pk` absorbed. -/
def trStart (p : Params) : List Instr :=
  lea .x10 .x26 (oTr p) ++ ([.movz .x .x9 0 0] : List Instr) ++ Impl.MlKem.AArch64.zero25 .x9 .x10

/-- The state to `scratch`, for the sponge functions. -/
def trMove (p : Params) : List Instr :=
  lea .x10 .x26 (oTr p) ++ Impl.MlDsa.AArch64.Optimized.ResidentRej.Two.copy25 .x10 .x26

/-- The rest of `tr = H(pk, 64)` to `sk`, after the batches' blocks. -/
def trHashWith (p : Params) : Prog isa :=
  Impl.MlKem.AArch64.hashFromWith c .x26 0 200 136 0x1f
    [⟨.x25, 136 * planBlocks p, p.pkLen - 136 * planBlocks p⟩] [⟨.x27, 64, 64⟩]

end VG.Impl.MlDsa.AArch64.KeyGen
