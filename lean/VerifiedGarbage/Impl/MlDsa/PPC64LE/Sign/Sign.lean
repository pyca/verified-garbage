module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.KeyGen.Frag
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Copy
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.ExpandMask
public import VerifiedGarbage.Spec.MlDsa

/-!
# ML-DSA on PPC64LE: `vg_mldsa{44,65,87}_sign`, `_sign_prepared` and `_sign_with_cache`

As on 32-bit ARM (`Impl/MlDsa/Arm/Sign/Sign.lean`), on the pieces of key
generation (`KeyGen/Frag.lean`).

`withCache P p (sk = r3, mu = r4, rnd = r5, sig = r6, scratch = r7,
cache = r8, cache_len = r9) -> r3`, the internal function
`vg_mldsa*_sign_with_cache`, keeps `cache` in `r14` and `cache_len` in `r15`,
in the frames saving them (`Arith.saving`), and runs `sign P p`. The entries
`vg_mldsa*_sign(sk, mu, rnd, sig, scratch)` and
`vg_mldsa*_sign_prepared(sk, mu, rnd, sig, scratch)` (`entry`) call it with
an empty cache, or with the `ℓ + 2k` polynomials a prepared private key
(`Spec/MlDsa/PreparedKey.lean`) holds after its encoded key.

`sign P p (sk = r3, mu = r4, rnd = r5, sig = r6, scratch = r7) -> r3`:
`ML-DSA.Sign_internal(sk, M′, rnd)` (FIPS 204 Algorithm 7) with the message
representative `μ` given (`Spec.MlDsa.signMu`), for the parameter set `p`,
as calls of the primitives `P` and of the sponge functions. It keeps
`scratch` in `r31`, `sk` in `r30`, `mu` in `r29` and `rnd` in `r28`, and
stores `sig` in `scratch` (at `SIG`), loading it into `r28` once `rnd` is no
longer needed; the AND of the results so far in `r24`; and, in the loop, the
iterations left in `r25`, the number of 1s of the hint in `r26` and the
counter `κ` in `r27`. It saves our caller's `r24`–`r31` and our return
address in `scratch`, as key generation does: callee-saved registers, which
the functions it calls preserve.

1. `ρ` (the first 32 bytes of `sk`) to `RS`, and `Â[r, s] = RejNTTPoly(ρ ‖ s ‖ r)`
   for the `kℓ` entries, two at a time (`vg_mldsa_rej_ntt_x2`, with
   polynomials 0–4 as its working space), with `r24` the AND of the results.
   If one failed (`r24 = 0`), it returns 0 at once.
2. `ρ″ = H(K ‖ rnd ‖ μ, 64)` to `MS`, with `rnd ‖ μ` first copied to `W1`
   (so that the sponge reads one argument besides `scratch`, as its proof
   requires of arguments that may overlap), then `sig` to `r28`; and `ŝ₁`, `ŝ₂`
   and `t̂₀`: the `NTT` of the `BitUnpack` of their pieces of `sk`, or, if
   `r15 ≠ 0`, copies of the `ℓ + 2k` polynomials at `r14`.
3. The rejection sampling loop, at most 814 iterations (`minBounds.sign`):
   the commitment (`y ← ExpandMask(ρ″, κ)`, two polynomials at a time
   (`vg_mldsa_expand_mask_x2_{17,19}`, with polynomials 0–4 as its working
   space) and the last alone if `ℓ` is odd, `ŷ = NTT(y)`, `w = NTT⁻¹(Â ŷ)`,
   and `c̃ = H(μ ‖ w1Encode(HighBits(w)), λ/4)` at `CT`), then
   `c = SampleInBall(c̃)` and, if it succeeded, the validity checks in order,
   stopping at the first failing `z` or `r₀` polynomial: the norms of
   `z = y + NTT⁻¹(ĉ ŝ₁)`, of `r₀ = LowBits(w - NTT⁻¹(ĉ ŝ₂))` and of
   `ct₀ = NTT⁻¹(ĉ t̂₀)`, and the number of 1s of the hint
   `h = MakeHint(-ct₀, w - cs₂ + ct₀)`. The loop ends when `SampleInBall`
   fails (with `r24 = 0`), when the checks pass (`r24 = 1`), or after 814
   iterations.
4. If `r24 = 1`: `c̃`, the `BitPack` of `z` and `HintBitPack(h)` to `sig`.

Only the calls of `vg_mldsa_rej_ntt_x2` (whose seeds are `ρ` and two
indices each), and the branch on their results, depend on `ρ`; only the calls of
`vg_mldsa_sample_in_ball`, and the branch on their results, on `c̃`; only
the branches on validity checks on which check rejected the iteration and,
for `z` and `r₀`, the first failing polynomial; and only the call of `vg_mldsa_hint_bit_pack` on the hint of the signature. Every other
address and branch depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlDsa.PPC64LE.Sign

open VG.PPC64LE
open VG.Impl.MlKem.PPC64LE (hash copy topEnd)
open VG.Impl.MlDsa.PPC64LE.KeyGen (Ptr Arg callAt setB seqR and24 pairAt and2)
open VG.Impl.Sha3.PPC64LE.Stream (mov)
open VG.Spec.MlDsa (Params bitlen q)

/-- The code of the polynomial primitives that signing calls. -/
structure Prims where
  ntt : Prog isa
  invNtt : Prog isa
  mul : Prog isa
  mulAdd : Prog isa
  add : Prog isa
  sub : Prog isa
  expandMask : Prog isa
  ball : Prog isa
  highBits : Prog isa
  lowBits : Prog isa
  normLt : Prog isa
  makeHint : Prog isa
  simpleBitPack : Prog isa
  bitPack : Prog isa
  bitUnpack : Prog isa
  hintBitPack : Prog isa

/-! ## The layout of the working space (in bytes)

The Keccak state at 0 and the sponge functions' working space at 200, our
caller's registers at 840 (as ML-KEM's); `sig` at 912 (`SIG`, 8 bytes); `ρ`
(`RS`, 32 bytes) at 920; the seed of `ExpandMask` (`MS`,
`ρ″` and two bytes) at 960; `c̃` (`CT`, up to 64 bytes) at 1040; the
encoding of `w₁` (`W1`, up to 1024 bytes) at 2048; the working space of the
primitives (`PS`, 2048 bytes) at 3072; and polynomials of 1024 bytes from
5120 (`P i`). -/

def oSIG : Nat := 912
def oRS : Nat := 920
def oMS : Nat := 960
def oCT : Nat := 1040
def oW1 : Nat := 2048
def oPS : Nat := 3072
/-- Polynomial `i`. -/
def oP (i : Nat) : Nat := 5120 + 1024 * i

/-- `scratch + off`. -/
abbrev sc (off : Nat) : Ptr := (.r31, off)

/-! ## The constants of a parameter set -/

section
variable (p : Params)

/-- `λ/4`, the length of `c̃`. -/
abbrev cLen : Nat := p.ctildeLen
/-- The bound `(q - 1)/(2γ₂) - 1` of the coefficients of `w₁`. -/
abbrev w1Max : Nat := (q - 1) / (2 * p.γ₂) - 1
/-- The length of the encoding of a polynomial of `w₁`. -/
abbrev w1Len : Nat := 32 * bitlen (w1Max p)
/-- The length of the encoding of a polynomial of `z`. -/
abbrev zLen : Nat := 32 * (1 + bitlen (p.γ₁ - 1))
/-- The length of the encoding of a polynomial of `s₁` or `s₂`. -/
abbrev sLen : Nat := 32 * bitlen (2 * p.η)

/-- The offsets of `s₁[r]`, `s₂[i]` and `t₀[i]` in `sk`. -/
abbrev skS1 (r : Nat) : Nat := 128 + sLen p * r
abbrev skS2 (i : Nat) : Nat := 128 + sLen p * p.ℓ + sLen p * i
abbrev skT0 (i : Nat) : Nat := 128 + sLen p * (p.ℓ + p.k) + 416 * i

/-- The offsets of `z[r]` and of the hint in `sig`. -/
abbrev sigZ (r : Nat) : Nat := cLen p + zLen p * r
abbrev sigH : Nat := cLen p + zLen p * p.ℓ

/-! ## The polynomials of the working space

`ĉ` (0), four temporaries (1–4), then `h` (`k`), `y` (`ℓ`), `ŷ` (`ℓ`),
`w` (`k`), `ŝ₁` (`ℓ`), `ŝ₂` (`k`), `t̂₀` (`k`) and `Â` (`kℓ`, row by row). -/

abbrev pS (i : Nat) : Ptr := sc (oP i)
abbrev cP : Ptr := pS 0
abbrev t1P : Ptr := pS 1
abbrev t2P : Ptr := pS 2
abbrev t3P : Ptr := pS 3
abbrev t4P : Ptr := pS 4
abbrev hP (i : Nat) : Ptr := pS (5 + i)
abbrev yP (r : Nat) : Ptr := pS (5 + p.k + r)
abbrev yhP (r : Nat) : Ptr := pS (5 + p.k + p.ℓ + r)
abbrev wP (i : Nat) : Ptr := pS (5 + p.k + 2 * p.ℓ + i)
abbrev s1P (r : Nat) : Ptr := pS (5 + 2 * p.k + 2 * p.ℓ + r)
abbrev s2P (i : Nat) : Ptr := pS (5 + 2 * p.k + 3 * p.ℓ + i)
abbrev t0P (i : Nat) : Ptr := pS (5 + 3 * p.k + 3 * p.ℓ + i)
abbrev aP (i j : Nat) : Ptr := pS (5 + 4 * p.k + 3 * p.ℓ + p.ℓ * i + j)

end

/-! ## The polynomial primitives

Each takes its working space (if any) at `PS`. -/

section
variable (P : Prims)

def nttAt (f : Ptr) : Prog isa := callAt "vg_mldsa_ntt" P.ntt [(.r3, .ptr f), (.r4, .ptr (sc oPS))]

def invNttAt (f : Ptr) : Prog isa := callAt "vg_mldsa_inv_ntt" P.invNtt [(.r3, .ptr f), (.r4, .ptr (sc oPS))]

def mulAt (h f g : Ptr) : Prog isa :=
  callAt "vg_mldsa_multiply_ntt" P.mul [(.r3, .ptr h), (.r4, .ptr f), (.r5, .ptr g)]

def mulAddAt (h f g : Ptr) : Prog isa :=
  callAt "vg_mldsa_multiply_add_ntt" P.mulAdd [(.r3, .ptr h), (.r4, .ptr f), (.r5, .ptr g)]

def addAt (f g : Ptr) : Prog isa := callAt "vg_mldsa_add" P.add [(.r3, .ptr f), (.r4, .ptr g)]

def subAt (f g : Ptr) : Prog isa := callAt "vg_mldsa_sub" P.sub [(.r3, .ptr f), (.r4, .ptr g)]

/-- A polynomial of `ExpandMask` from the seed at `MS` to `a`. -/
def maskAt (gamma1 : Nat) (a : Ptr) : Prog isa :=
  callAt "vg_mldsa_expand_mask_poly" P.expandMask
    [(.r3, .ptr (sc oMS)), (.r4, .imm gamma1), (.r5, .ptr a), (.r6, .ptr (sc oPS))]

/-- `SampleInBall` of the `len` bytes at `CT` to `c`. -/
def ballAt (len tau : Nat) (c : Ptr) : Prog isa :=
  callAt "vg_mldsa_sample_in_ball" P.ball
    [(.r3, .ptr (sc oCT)), (.r4, .imm len), (.r5, .imm tau), (.r6, .ptr c), (.r7, .ptr (sc oPS))]

def highBitsAt (r : Ptr) (gamma2 : Nat) (out : Ptr) : Prog isa :=
  callAt "vg_mldsa_high_bits" P.highBits [(.r3, .ptr r), (.r4, .imm gamma2), (.r5, .ptr out)]

def lowBitsAt (r : Ptr) (gamma2 : Nat) (out : Ptr) : Prog isa :=
  callAt "vg_mldsa_low_bits" P.lowBits [(.r3, .ptr r), (.r4, .imm gamma2), (.r5, .ptr out)]

/-- `‖f‖∞ < bound`, and `r24 ← r24 ∧ result`. -/
def normAt (f : Ptr) (bound : Nat) : Prog isa :=
  .seq (callAt "vg_mldsa_norm_lt" P.normLt [(.r3, .ptr f), (.r4, .imm bound)]) (.block and24)

/-- `MakeHint` of `z` and `r` to `h`, and the number of 1s (the low word of
`r3`) added to `r26`. -/
def makeHintAt (z r : Ptr) (gamma2 : Nat) (h : Ptr) : Prog isa :=
  .seq (callAt "vg_mldsa_make_hint" P.makeHint [(.r3, .ptr z), (.r4, .ptr r), (.r5, .imm gamma2), (.r6, .ptr h)])
    (.block [.lsr .w .r3 .r3 0, .add .r26 .r26 .r3])

def simpleBitPackAt (f : Ptr) (b : Nat) (out : Ptr) (len : Nat) : Prog isa :=
  callAt "vg_mldsa_simple_bit_pack" P.simpleBitPack [(.r3, .ptr f), (.r4, .imm b), (.r5, .ptr out), (.r6, .imm len)]

def bitPackAt (f : Ptr) (a b : Nat) (out : Ptr) (len : Nat) : Prog isa :=
  callAt "vg_mldsa_bit_pack" P.bitPack
    [(.r3, .ptr f), (.r4, .imm a), (.r5, .imm b), (.r6, .ptr out), (.r7, .imm len)]

def bitUnpackAt (v : Ptr) (len a b : Nat) (f : Ptr) : Prog isa :=
  callAt "vg_mldsa_bit_unpack" P.bitUnpack
    [(.r3, .ptr v), (.r4, .imm len), (.r5, .imm a), (.r6, .imm b), (.r7, .ptr f)]

def hintBitPackAt (h : Ptr) (hlen omega : Nat) (y : Ptr) (len : Nat) : Prog isa :=
  callAt "vg_mldsa_hint_bit_pack" P.hintBitPack
    [(.r3, .ptr h), (.r4, .imm hlen), (.r5, .imm omega), (.r6, .ptr y), (.r7, .imm len)]

end

/-! ## Branches, entry and exit -/

/-- `t` if `r24 ≠ 0`, and `e` otherwise. -/
def ifOkElse (t e : Prog isa) : Prog isa := .ite (.nonzero .d .r24) t e

/-- `c` if `r24 ≠ 0`. -/
def ifOk (c : Prog isa) : Prog isa := ifOkElse c (.block [])

/-- Our caller's `r24`–`r31` and our return address saved in `scratch` (in
`r7`), the pointers moved to `r28`–`r31`, `sig` stored at `SIG`, and
`r24 ← 1`. -/
def pro : List Instr :=
  Impl.MlKem.PPC64LE.topSave .r7 ++
    ([mov .r30 .r3, mov .r29 .r4, mov .r28 .r5, mov .r31 .r7, .store .d .r6 .r31 oSIG, .li .r24 1] : List Instr)

/-- Run checks in order, stopping at the first failing polynomial. -/
def seqOk (f : Nat → Prog isa) (a : Nat) : Nat → Prog isa
  | 0 => .block []
  | n+1 => .seq (f a) (ifOk (seqOk f (a+1) n))

/-! ## The pieces -/

section
variable (P : Prims) (p : Params)

/-- Entries `2i` and `2i + 1` of `Â` (entry `e` is `Â[e / ℓ, e % ℓ] =
RejNTTPoly(ρ ‖ e % ℓ ‖ e / ℓ)`), side by side, with `ρ` at `RS` and polynomials
0–4 as the working space, and `r24 ← r24 ∧ results`. -/
def sampleP (i : Nat) : Prog isa :=
  .seq (pairAt (sc oRS) (aP p (2 * i / p.ℓ) (2 * i % p.ℓ)) (aP p ((2 * i + 1) / p.ℓ) ((2 * i + 1) % p.ℓ)) (pS 0)
      (2 * i % p.ℓ) (2 * i / p.ℓ) ((2 * i + 1) % p.ℓ) ((2 * i + 1) / p.ℓ))
    (.block and2)

/-- `ρ` to `RS`, and the `kℓ` entries of `Â`, two at a time (`kℓ` is even). -/
def expandA : Prog isa := .seq (copy .r30 0 .r31 oRS 32) (seqR (sampleP p) 0 (p.k * p.ℓ / 2))

/-- `ρ″ = H(K ‖ rnd ‖ μ, 64)` to `MS`, from `rnd ‖ μ` copied to `W1`, then `sig` to `r28`. -/
def rhoPP : Prog isa :=
  .seq (copy .r28 0 .r31 oW1 32) (.seq (copy .r29 0 .r31 (oW1 + 32) 64)
    (.seq (hash 136 0x1f [⟨.r30, 32, 32⟩, ⟨.r31, oW1, 96⟩] [⟨.r31, oMS, 64⟩]) (.block [.load .d .r28 .r31 oSIG])))

/-- `ŝ₁[r]`. -/
def decS1 (r : Nat) : Prog isa :=
  .seq (bitUnpackAt P (.r30, skS1 p r) (sLen p) p.η p.η (s1P p r)) (nttAt P (s1P p r))

/-- `ŝ₂[i]`. -/
def decS2 (i : Nat) : Prog isa :=
  .seq (bitUnpackAt P (.r30, skS2 p i) (sLen p) p.η p.η (s2P p i)) (nttAt P (s2P p i))

/-- `t̂₀[i]`. -/
def decT0 (i : Nat) : Prog isa :=
  .seq (bitUnpackAt P (.r30, skT0 p i) 416 4095 4096 (t0P p i)) (nttAt P (t0P p i))

/-- `ŝ₁`, `ŝ₂` and `t̂₀`, from `sk`. -/
def keys : Prog isa := .seq (seqR (decS1 P p) 0 p.ℓ) (.seq (seqR (decS2 P p) 0 p.k) (seqR (decT0 P p) 0 p.k))

/-- `ŝ₁`, `ŝ₂` and `t̂₀`, copied from the `ℓ + 2k` polynomials at `r14`. -/
def cached : Prog isa :=
  .seq (seqR (fun r => copyW (.r14, 1024 * r) (s1P p r) 128) 0 p.ℓ)
    (.seq (seqR (fun i => copyW (.r14, 1024 * (p.ℓ + i)) (s2P p i) 128) 0 p.k)
      (seqR (fun i => copyW (.r14, 1024 * (p.ℓ + p.k + i)) (t0P p i) 128) 0 p.k))

/-- `ρ″` and `sig`, then `ŝ₁`, `ŝ₂` and `t̂₀`: copied if `r15 ≠ 0`, and
decoded from `sk` otherwise. -/
def decode : Prog isa := .seq (rhoPP) (.ite (.nonzero .d .r15) (cached p) (keys P p))

/-! ### An iteration -/

/-- The two bytes of `κ + r` to `MS + 64`. -/
def setKappa (r : Nat) : List Instr :=
  [.addi .r3 .r27 r, .stb .r3 .r31 (oMS + 64), .lsr .d .r3 .r3 8, .stb .r3 .r31 (oMS + 65)]

/-- `ŷ[r] = NTT(y[r])`. -/
def nttYR (r : Nat) : Prog isa :=
  .seq (copyW (.r31, oP (5 + p.k + r)) (.r31, oP (5 + p.k + p.ℓ + r)) 128) (nttAt P (yhP p r))

/-- `y[r]` and `ŷ[r]`. -/
def maskR (r : Nat) : Prog isa := .seq (.block (setKappa r)) (.seq (maskAt P p.γ₁ (yP p r)) (nttYR P p r))

/-- The exponent `g` of `γ₁ = 2^g`. -/
def gOf : Nat := if p.γ₁ = 2 ^ 17 then 17 else 19

/-- `y[2i]` and `y[2i + 1]`, side by side, of the seeds `ρ″ ‖ κ + 2i` and
`ρ″ ‖ κ + 2i + 1` (`ρ″` at `MS`), with polynomials 0–4 as the working space. -/
def maskPairAt (i : Nat) : Prog isa :=
  .seq (.block [.addi .r7 .r27 (2 * i), .addi .r8 .r27 (2 * i + 1)])
    (callAt (Impl.MlDsa.PPC64LE.Sample.maskPairName (gOf p)) (Impl.MlDsa.PPC64LE.Sample.maskPair (gOf p))
      [(.r3, .ptr (sc oMS)), (.r4, .ptr (yP p (2 * i))), (.r5, .ptr (yP p (2 * i + 1))), (.r6, .ptr (pS 0))])

/-- `y[2i]`, `y[2i + 1]`, `ŷ[2i]` and `ŷ[2i + 1]`. -/
def maskP (i : Nat) : Prog isa := .seq (maskPairAt p i) (.seq (nttYR P p (2 * i)) (nttYR P p (2 * i + 1)))

/-- `y` and `ŷ`: two polynomials at a time, and the last alone if `ℓ` is odd. -/
def masks : Prog isa :=
  .seq (seqR (maskP P p) 0 (p.ℓ / 2)) (if p.ℓ % 2 = 1 then maskR P p (p.ℓ - 1) else .block [])

/-- `w[i] = NTT⁻¹(∑_j Â[i, j] ŷ[j])`. -/
def rowW (i : Nat) : Prog isa :=
  .seq (mulAt P (wP p i) (aP p i 0) (yhP p 0))
    (.seq (seqR (fun j => mulAddAt P (wP p i) (aP p i j) (yhP p j)) 1 (p.ℓ - 1)) (invNttAt P (wP p i)))

/-- `w1Encode(HighBits(w[i]))` to `W1 + i · w1Len`. -/
def w1R (i : Nat) : Prog isa :=
  .seq (highBitsAt P (wP p i) p.γ₂ t1P) (simpleBitPackAt P t1P (w1Max p) (sc (oW1 + w1Len p * i)) (w1Len p))

/-- `y`, `ŷ`, `w`, `w₁` and `c̃ = H(μ ‖ w1Encode(w₁), λ/4)` to `CT`. -/
def commit : Prog isa :=
  .seq (masks P p) (.seq (seqR (rowW P p) 0 p.k) (.seq (seqR (w1R P p) 0 p.k)
    (hash 136 0x1f [⟨.r29, 0, 64⟩, ⟨.r31, oW1, p.k * w1Len p⟩] [⟨.r31, oCT, cLen p⟩])))

/-- `z[r] = y[r] + NTT⁻¹(ĉ ŝ₁[r])` (in `y[r]`), and its norm. -/
def zR (r : Nat) : Prog isa :=
  .seq (mulAt P t1P cP (s1P p r)) (.seq (invNttAt P t1P) (.seq (addAt P (yP p r) t1P)
    (normAt P (yP p r) (p.γ₁ - p.β))))

/-- `w[i] - NTT⁻¹(ĉ ŝ₂[i])` (in `w[i]`), and the norm of its `LowBits`. -/
def r0R (i : Nat) : Prog isa :=
  .seq (mulAt P t1P cP (s2P p i)) (.seq (invNttAt P t1P) (.seq (subAt P (wP p i) t1P)
    (.seq (lowBitsAt P (wP p i) p.γ₂ t2P) (normAt P t2P (p.γ₂ - p.β)))))

/-- `ct₀[i] = NTT⁻¹(ĉ t̂₀[i])` and its norm, `-ct₀[i] = (ct₀[i] - ct₀[i]) - ct₀[i]`
(in `T4`),
`w[i] - cs₂[i] + ct₀[i]` (in `w[i]`), and `h[i] = MakeHint(-ct₀[i], w[i] - cs₂[i] + ct₀[i])`. -/
def hR (i : Nat) : Prog isa :=
  .seq (mulAt P t3P cP (t0P p i)) (.seq (invNttAt P t3P) (.seq (normAt P t3P p.γ₂)
    (.seq (copyW (.r31, oP 3) (.r31, oP 4) 128) (.seq (subAt P t4P t3P) (.seq (subAt P t4P t3P)
      (.seq (addAt P (wP p i) t3P) (makeHintAt P t4P (wP p i) p.γ₂ (hP i))))))))

/-- `r24 ← r24 ∧ (r26 ≤ ω)`: `r26 - (ω + 1)` is negative exactly then. -/
def onesOk : List Instr :=
  [.subi .r3 .r26 (p.ω + 1), .lsr .d .r3 .r3 63, .logic .and .r24 .r24 .r3]

/-- Stop the low-part phase at its first failed polynomial and skip hints. -/
def checksR0 : Prog isa :=
  .seq (seqOk (r0R P p) 0 p.k) (ifOk (.seq (seqR (hR P p) 0 p.k) (.block (onesOk p))))

/-- Reject at the first failing response or low-part polynomial. -/
def checks : Prog isa :=
  .seq (nttAt P cP) (.seq (.block [.li .r24 1,.li .r26 0])
    (.seq (.seq (seqOk (zR P p) 0 p.ℓ) (ifOk (checksR0 P p)))
      (ifOkElse (.block [.li .r25 1]) (.block [.addi .r27 .r27 p.ℓ]))))

/-- An iteration: the commitment, `SampleInBall`, and the checks if it
succeeded (and otherwise `r24 ← 0`, `r25 ← 1`); then `r25 ← r25 - 1`. -/
def iter : Prog isa :=
  .seq (commit P p) (.seq (ballAt P (cLen p) p.τ cP)
    (.seq (.ite (.nonzero .w .r3) (checks P p) (.block [.li .r24 0, .li .r25 1])) (.block [.subi .r25 .r25 1])))

/-- The rejection sampling loop: `κ ← 0`, `r25 ← 814`, and iterations while
`r25 ≠ 0`. -/
def signLoop : Prog isa := .seq (.block [.li .r27 0, .li .r25 814]) (.loop (iter P p) (.nonzero .d .r25))

/-! ### The signature -/

/-- `BitPack(z[r], γ₁ - 1, γ₁)` to `sig`. -/
def packZ (r : Nat) : Prog isa := bitPackAt P (yP p r) (p.γ₁ - 1) p.γ₁ (.r28, sigZ p r) (zLen p)

/-- `c̃`, `z` and `HintBitPack(h)` to `sig`. -/
def output : Prog isa :=
  .seq (copy .r31 oCT .r28 0 (cLen p)) (.seq (seqR (packZ P p) 0 p.ℓ)
    (hintBitPackAt P (hP 0) (256 * p.k) p.ω (.r28, sigH p) (p.ω + p.k)))

/-- Once `Â` is sampled: the private key, the loop, and the signature if the
loop succeeded. -/
def rest : Prog isa := .seq (decode P p) (.seq (signLoop P p) (ifOk (output P p)))

end

/-- Signing for the parameter set `p`, with the primitives `P`, with the
polynomials of the key at `r14` if `r15 ≠ 0`. -/
def sign (P : Prims) (p : Params) : Prog isa :=
  .seq (.block pro) (.seq (expandA p) (.seq (ifOk (rest P p)) (.block topEnd)))

/-- `vg_mldsa{44,65,87}_sign_with_cache`: `cache` (`r8`) to `r14` and
`cache_len` (`r9`) to `r15`, in the frames saving them, then `sign P p`. -/
def withCache (P : Prims) (p : Params) : Prog isa :=
  Arith.saving (.seq (.block [mov .r14 .r8, mov .r15 .r9]) (sign P p))

/-- An entry calling `code`, named `name`, the kernel `withCache`: with the
`ℓ + 2k` polynomials after the encoded key of a prepared private key at `sk`
(`vg_mldsa*_sign_prepared`), or with none (`vg_mldsa*_sign`). It saves the
link register (in `r0`) in a frame. -/
def entry (name : String) (code : Prog isa) (p : Params) (prepared : Bool) : Prog isa :=
  .seq (.block [.mflr .r0]) (.seq (.frame (.push .r0)
    (.seq (.block (if prepared then [.addi .r8 .r3 p.skLen, .li .r9 (1024 * (p.ℓ + 2 * p.k))]
      else [mov .r8 .r3, .li .r9 0])) (.call name code)) (.pop .r0)) (.block [.mtlr .r0]))

end VG.Impl.MlDsa.PPC64LE.Sign
