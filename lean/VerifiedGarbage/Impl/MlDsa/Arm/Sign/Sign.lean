module

public import VerifiedGarbage.Impl.MlDsa.Arm.Sign.Frag
public import VerifiedGarbage.Spec.MlDsa
public import VerifiedGarbage.Spec.MlDsa.MatrixKey

/-!
# ML-DSA on 32-bit ARM: `vg_mldsa{44,65,87}_sign_core`

`core(sk = r0, mu = r1, rnd = r2, sig = r3, scratch = [sp]) -> r0`:
`ML-DSA.Sign_internal(sk, M′, rnd)` (FIPS 204 Algorithm 7) with the message
representative `μ` given (`Spec.MlDsa.signMu`) and `sk` a matrix key
(`Spec.MlDsa.MatrixKey`), for the parameter set `p`,
as calls of the primitives `P` and the sponge functions (`Frag.lean`), as
on x86-64. It keeps `scratch` in `r7`, `sk` in `r4`, `mu` in `r5`, `rnd` in
`r6` and `sig` in `r8`, the AND of the results so far in `r11`, and saves
its caller's `r4`–`r11` and `lr` in `scratch`.

1. The flag of the matrix key to `r11`. If it is 0, an entry of `Â` could not
   be sampled, and it returns 0 at once. Otherwise `t̂₀` and `Â` are the rows
   of the key, where every use reads them.
2. `ŝ₁` and `ŝ₂`: the `NTT` of the `BitUnpack` of their pieces of
   `sk`; and `ρ″ = H(K ‖ rnd ‖ μ, 64)` to `MS`.
3. The rejection sampling loop, at most 814 iterations (`minBounds.sign`),
   with the counter `κ` at `KAP`: the commitment (`y ← ExpandMask(ρ″, κ)`,
   `ŷ = NTT(y)`, `w = NTT⁻¹(Â ŷ)`, and `c̃ = H(μ ‖ w1Encode(HighBits(w)), λ/4)`
   at `CT`), then `c = SampleInBall(c̃)` and, if it succeeded, the validity
   checks in order, stopping at the first failing `z` or `r₀` polynomial: the norms
   of `z = y + NTT⁻¹(ĉ ŝ₁)`, of `r₀ = LowBits(w - NTT⁻¹(ĉ ŝ₂))` and of
   `ct₀ = NTT⁻¹(ĉ t̂₀)`, and the number of 1s of the hint
   `h = MakeHint(-ct₀, w - cs₂ + ct₀)`. The loop ends when `SampleInBall`
   fails (with `r11 = 0`), when the checks pass (`r11 = 1`), or after 814
   iterations.
4. If `r11 = 1`: `c̃`, the `BitPack` of `z` and `HintBitPack(h)` to `sig`.

Only the branch on the flag depends on the flag, which is public; only the calls of
`vg_mldsa_sample_in_ball`, and the branch on their results, on `c̃`; only
the branches on validity checks on which check rejected the iteration and,
for `z` and `r₀`, the first failing polynomial; and only the call of `vg_mldsa_hint_bit_pack` on the hint of the signature. Every other
address and branch depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlDsa.Arm.Sign

open VG.Arm
open VG.Spec.MlDsa (Params bitlen q matrixKeyRows)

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

/-- The offset of polynomial `i` of row `r` of the matrix key. -/
abbrev rowOff (r i : Nat) : Nat := matrixKeyRows p.skLen + 1024 * ((p.ℓ + 1) * r + i)

/-- The offsets of `z[r]` and of the hint in `sig`. -/
abbrev sigZ (r : Nat) : Nat := cLen p + zLen p * r
abbrev sigH : Nat := cLen p + zLen p * p.ℓ

/-! ## The polynomials of the working space

`ĉ` (0), four temporaries (1–4), then `h` (`k`), `y` (`ℓ`), `w` (`k`),
`ŝ₁` (`ℓ`) and `ŝ₂` (`k`). `ŷ` (`ℓ`, and `ℓ ≤ k`) is where `h` is: `w` is
made of it before `h` is. `t̂₀` and `Â` are in the matrix key. -/

abbrev pS (i : Nat) : Ptr := sc (oP i)
abbrev cP : Ptr := pS 0
abbrev t1P : Ptr := pS 1
abbrev t2P : Ptr := pS 2
abbrev t3P : Ptr := pS 3
abbrev t4P : Ptr := pS 4
abbrev hP (i : Nat) : Ptr := pS (5 + i)
abbrev yP (r : Nat) : Ptr := pS (5 + p.k + r)
abbrev yhP (_ : Params) (r : Nat) : Ptr := pS (5 + r)
abbrev wP (i : Nat) : Ptr := pS (5 + p.k + p.ℓ + i)
abbrev s1P (r : Nat) : Ptr := pS (5 + 2 * p.k + p.ℓ + r)
abbrev s2P (i : Nat) : Ptr := pS (5 + 2 * p.k + 2 * p.ℓ + i)
abbrev t0P (i : Nat) : Ptr := (.r4, rowOff p i 0)
abbrev aP (i j : Nat) : Ptr := (.r4, rowOff p i (1 + j))

/-- The core's working space, in 64-bit words. -/
def kWords : Nat := 128 * (10 + 3 * p.k + 2 * p.ℓ)

end

/-! ## The pieces -/

section
variable (P : Prims) (p : Params)

/-- `ŝ₁[r]`. -/
def decS1 (r : Nat) : Prog isa :=
  .seq (bitUnpackAt P (.r4, skS1 p r) (sLen p) p.η p.η (s1P p r)) (nttAt P (s1P p r))

/-- `ŝ₂[i]`. -/
def decS2 (i : Nat) : Prog isa :=
  .seq (bitUnpackAt P (.r4, skS2 p i) (sLen p) p.η p.η (s2P p i)) (nttAt P (s2P p i))

/-- `ŝ₁`, `ŝ₂`, and `ρ″ = H(K ‖ rnd ‖ μ, 64)` to `MS`. -/
def decode : Prog isa :=
  .seq (seqR (decS1 P p) 0 p.ℓ) (.seq (seqR (decS2 P p) 0 p.k)
    (shakeAt [((.r4, 32), 32), ((.r6, 0), 32), ((.r5, 0), 64)] (sc oMS) 64))

/-! ### An iteration -/

/-- The two bytes of `κ + r` to `MS + 64`. -/
def setKappa (r : Nat) : List Instr :=
  [.ldr .r0 .r7 oKAP, .dp .add .r0 .r0 (.imm (BitVec.ofNat 32 r)), .strb .r0 .r7 (oMS + 64),
    .mov .r0 (.shifted .r0 .lsr 8), .strb .r0 .r7 (oMS + 65)]

/-- `y[r]` and `ŷ[r] = NTT(y[r])`. -/
def maskR (r : Nat) : Prog isa :=
  .seq (.block (setKappa r)) (.seq (maskAt P p.γ₁ (yP p r)) (.seq (copy (yhP p r) (yP p r) 1024) (nttAt P (yhP p r))))

/-- `w[i] = NTT⁻¹(∑_j Â[i, j] ŷ[j])`. -/
def rowW (i : Nat) : Prog isa :=
  .seq (mulAt P (wP p i) (aP p i 0) (yhP p 0))
    (.seq (seqR (fun j => mulAddAt P (wP p i) (aP p i j) (yhP p j)) 1 (p.ℓ - 1)) (invNttAt P (wP p i)))

/-- `w1Encode(HighBits(w[i]))` to `W1 + i · w1Len`. -/
def w1R (i : Nat) : Prog isa :=
  .seq (highBitsAt P (wP p i) p.γ₂ t1P) (simpleBitPackAt P t1P (w1Max p) (sc (oW1 + w1Len p * i)) (w1Len p))

/-- `y`, `ŷ`, `w`, `w₁` and `c̃ = H(μ ‖ w1Encode(w₁), λ/4)` to `CT`. -/
def commit : Prog isa :=
  .seq (seqR (maskR P p) 0 p.ℓ) (.seq (seqR (rowW P p) 0 p.k) (.seq (seqR (w1R P p) 0 p.k)
    (shakeAt [((.r5, 0), 64), (sc oW1, p.k * w1Len p)] (sc oCT) (cLen p))))

/-- `z[r] = y[r] + NTT⁻¹(ĉ ŝ₁[r])` (in `y[r]`), and its norm. -/
def zR (r : Nat) : Prog isa :=
  .seq (mulAt P t1P cP (s1P p r)) (.seq (invNttAt P t1P) (.seq (addAt P (yP p r) t1P)
    (normAt P (yP p r) (p.γ₁ - p.β))))

/-- `w[i] - NTT⁻¹(ĉ ŝ₂[i])` (in `w[i]`), and the norm of its `LowBits`. -/
def r0R (i : Nat) : Prog isa :=
  .seq (mulAt P t1P cP (s2P p i)) (.seq (invNttAt P t1P) (.seq (subAt P (wP p i) t1P)
    (.seq (lowBitsAt P (wP p i) p.γ₂ t2P) (normAt P t2P (p.γ₂ - p.β)))))

/-- `ct₀[i] = NTT⁻¹(ĉ t̂₀[i])` and its norm, `w[i] - cs₂[i] + ct₀[i]` (in `w[i]`),
`-ct₀[i]` (in `T4`), and `h[i] = MakeHint(-ct₀[i], w[i] - cs₂[i] + ct₀[i])`. -/
def hR (i : Nat) : Prog isa :=
  .seq (mulAt P t3P cP (t0P p i)) (.seq (invNttAt P t3P) (.seq (normAt P t3P p.γ₂)
    (.seq (copy t4P (wP p i) 1024) (.seq (addAt P (wP p i) t3P) (.seq (subAt P t4P (wP p i))
      (makeHintAt P t4P (wP p i) p.γ₂ (hP i)))))))

/-- `r11 ← r11 ∧ (ONES ≤ ω)`: `ONES - (ω + 1)` is negative exactly then. -/
def onesOk : List Instr :=
  [.ldr .r0 .r7 oONES, .dp .sub .r0 .r0 (.imm (BitVec.ofNat 32 (p.ω + 1))), .mov .r0 (.shifted .r0 .lsr 31),
    .dp .and .r11 .r11 (.reg .r0)]

/-- Check low-part norms until one polynomial fails, then construct hints
only when every low-part norm passed. -/
def checksR0 : Prog isa :=
  .seq (seqOk (r0R P p) 0 p.k) (ifOk (.seq (seqR (hR P p) 0 p.k) (.block (onesOk p))))

/-- Check response norms and low-part norms polynomial by polynomial,
skipping the remaining phases as soon as a check fails. -/
def checks : Prog isa :=
  .seq (nttAt P cP) (.seq (.block (([.mov .r11 (.imm 1)] : List Instr) ++ setW (sc oONES) 0))
    (.seq (seqOk (zR P p) 0 p.ℓ) (.seq (ifOk (checksR0 P p))
      (ifOkElse (.block (setW (sc oCNT) 1))
        (.block [.ldr .r0 .r7 oKAP, .dp .add .r0 .r0 (.imm (BitVec.ofNat 32 p.ℓ)), .str .r0 .r7 oKAP])))))

/-- An iteration: the commitment, `SampleInBall`, and the checks if it
succeeded (and otherwise `r11 ← 0`, `CNT ← 1`); then `CNT ← CNT - 1`, which
sets Z when the loop ends. -/
def iter : Prog isa :=
  .seq (commit P p) (.seq (ballAt P (cLen p) p.τ cP)
    (.seq (.block [.cmp .r0 (.imm 0)]) (.seq (.ite .ne (checks P p) (.block (([.mov .r11 (.imm 0)] : List Instr) ++ setW (sc oCNT) 1)))
      (.block [.ldr .r0 .r7 oCNT, .subs .r0 .r0 (.imm 1), .str .r0 .r7 oCNT]))))

/-- The rejection sampling loop: `κ ← 0`, `CNT ← 814`, and iterations while
`CNT ≠ 0`. -/
def signLoop : Prog isa :=
  .seq (.block (setW (sc oKAP) 0 ++ setW (sc oCNT) 814)) (.loop (iter P p) .ne)

/-! ### The signature -/

/-- `BitPack(z[r], γ₁ - 1, γ₁)` to `sig`. -/
def packZ (r : Nat) : Prog isa := bitPackAt P (yP p r) (p.γ₁ - 1) p.γ₁ (.r8, sigZ p r) (zLen p)

/-- `c̃`, `z` and `HintBitPack(h)` to `sig`. -/
def output : Prog isa :=
  .seq (copy (.r8, 0) (sc oCT) (cLen p)) (.seq (seqR (packZ P p) 0 p.ℓ)
    (hintBitPackAt P (hP 0) (256 * p.k) p.ω (.r8, sigH p) (p.ω + p.k)))

/-- The key's flag, 0 or 1, to `r11`. -/
def setFlag : List Instr := lea .r11 (.r4, p.skLen) ++ ([.ldr .r11 .r11 0] : List Instr)

/-- With a key that has its rows: the private key, the loop, and the signature
if the loop succeeded. -/
def rest : Prog isa := .seq (decode P p) (.seq (signLoop P p) (ifOk (output P p)))

end

/-- `vg_mldsa{44,65,87}_sign_core(sk = r0, mu = r1, rnd = r2, sig = r3,
scratch = [sp]) -> r0` for the parameter set `p`, with the
primitives `P`: what `vg_mldsa*_sign` and `vg_mldsa*_sign_prepared_matrix`
(`Entry.lean`) sign with. `sk` is a matrix key, and `scratch` has `kWords p` words. -/
def core (P : Prims) (p : Params) : Prog isa :=
  .seq (.block (pro ++ setFlag p)) (.seq (ifOk (rest P p)) (.block Impl.MlKem.Arm.topEnd))

end VG.Impl.MlDsa.Arm.Sign
