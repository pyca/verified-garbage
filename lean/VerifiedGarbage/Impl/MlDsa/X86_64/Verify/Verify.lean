module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Verify.Frag
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Frag
public import VerifiedGarbage.Spec.MlDsa

/-!
# ML-DSA on x86-64: `vg_mldsa{44,65,87}_verify_with_cache`

`verify(pk = rdi, mu = rsi, sig = rdx, scratch = rcx, prepared = r8) -> eax`:
`ML-DSA.Verify_internal(pk, M′, σ)` (FIPS 204 Algorithm 8) with the message
representative `μ` given (`verifyMu`), for the parameter set `p`, as calls of
the primitives `P` and of the sponge functions (`Frag.lean`). It keeps
`scratch` in `rbx`, `pk` in `rbp`, `mu` in `r12` and `sig` in `r13`, and its
result so far in `r15`; it saves its caller's values of them (and of `r14`)
in `scratch`, and `prepared` at `FL`. If `prepared ≠ 0`, `pk` is a prepared
key (`Spec.MlDsa.PreparedPublicKey`), whose polynomials `NTT(t₁[r] · 2ᵈ)`
step 4 copies instead of computing them (`keyRow`).
`vg_mldsa{44,65,87}_verify` (`entry`) calls it with `prepared = 0`.

1. `h ← HintBitUnpack` of the last `ω + k` bytes of `σ` to polynomials
   `0, …, k - 1` (`vg_mldsa_hint_bit_unpack`); `r15` is its result, and it
   returns 0 at once if the hint is malformed.
2. `z[i] = BitUnpack` of the `i`-th piece of `σ` (polynomial `8 + i`), and
   `r15 ← r15 ∧ (‖z[i]‖∞ < γ₁ - β)`; it returns 0 if one of them is not.
3. `ρ` (`pk[0 : 32]`) to `SB` and to each seed of `SB4`, and
   `Â[r, s] = RejNTTPoly(ρ ‖ s ‖ r)` (entry `e = ℓr + s`, polynomial
   `20 + e`), four entries at a time (`vg_mldsa_rej_ntt_poly4`), then the
   last `kℓ mod 4` one at a time; `c = SampleInBall(c̃)` (polynomial 15). Each
   sampler's result is ANDed into `r15`, and its output masked with it
   (`sampled`): a sampler that fails leaves its output unspecified, and
   masking makes it reduced (zero) without a branch on the result, which
   is not a function of the inputs when it fails.
4. `ẑ[i] = NTT(z[i])`, `ĉ = NTT(c)`; for each row `r`:
   `w′ = NTT⁻¹(Σₛ Â[r, s] ẑ[s] - ĉ · NTT(t₁[r] · 2ᵈ))` (polynomial 18),
   `w′₁ = UseHint(h[r], w′)` (polynomial 19), and its `SimpleBitPack` to
   `B + r · 32 bitlen b`.
5. `c̃′ = H(μ ‖ w1Encode(w′₁), λ/4)` to `CT`, and `r15 ← 0` unless `c̃′ = c̃`,
   without a branch.

It returns `r15`. Every address and branch depends only on the pointers,
the public key and the signature (which the function may leak) and not on
the results of the samplers.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Verify

open VG.X86_64
open VG.Spec.MlDsa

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

end

section
variable (P : Prims) (p : Params)

/-- `h` to polynomials `0, …, k - 1`, and `r15 ←` the result. -/
def hint : Prog isa :=
  .seq (hintUnpackAt P (.r13, oHint p) (p.ω + p.k) p.ω (pH 0) (256 * p.k)) (.block [.mov32 .r15 (.reg .rax)])

/-- `z[i]`, and `r15 ← r15 ∧ (‖z[i]‖∞ < γ₁ - β)`. -/
def zOne (i : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (bitUnpackAt P (.r13, p.ctildeLen + lenZ p * i) (lenZ p) (p.γ₁ - 1) p.γ₁ (pZ i))
    (.seq (normLtAt P (pZ i) (p.γ₁ - p.β) cl) (.block and15))

/-- Where `vg_mldsa_rej_ntt_poly4` works: after the last row of `Â`. -/
def oR4 : Nat := oP (20 + 8 * p.k)

/-- The bytes `s ‖ r` of entry `e + k` to seed `k` of `SB4`. -/
def setSR (e k : Nat) : List Instr :=
  setB (sc (oSB4 + 34 * k + 32)) ((e + k) % p.ℓ) ++ setB (sc (oSB4 + 34 * k + 33)) ((e + k) / p.ℓ)

/-- Entries `e, …, e + 3` of `Â`. -/
def aQuad (e : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (.block (setSR p e 0)) (.seq (.block (setSR p e 1)) (.seq (.block (setSR p e 2))
    (.seq (.block (setSR p e 3)) (sampled4 (rej4At P (pS (20 + e)) (sc (oR4 p)) cl) (pS (20 + e))))))

/-- Entries `4g, …, 4g + 3` of `Â`. -/
abbrev aGrp (g : Nat) (cl : Caller := direct) : Prog isa := aQuad P p (4 * g) cl

/-- The entries after the last four `4g, …, 4g + 3`, if there are any: the
last four entries, `kℓ - 4, …, kℓ - 1`, sampling again some done already. -/
abbrev aTail (cl : Caller := direct) : Prog isa := seqR (fun _ => aQuad P p (p.k * p.ℓ - 4) cl) 0 ((p.k * p.ℓ % 4 + 3) / 4)

/-- `ρ` to `SB` and to the four seeds of `SB4`. -/
def rhos : Prog isa :=
  .seq (copy (sc oSB) (.rbp, 0) 32) (.seq (copy (sc oSB4) (.rbp, 0) 32) (.seq (copy (sc (oSB4 + 34)) (.rbp, 0) 32)
    (.seq (copy (sc (oSB4 + 68)) (.rbp, 0) 32) (copy (sc (oSB4 + 102)) (.rbp, 0) 32))))

/-- `ρ` to `SB` and `SB4`, `Â`, and `c`. -/
def samples (cl : Caller := direct) : Prog isa :=
  .seq rhos (.seq (seqR (aGrp P p · cl) 0 (p.k * p.ℓ / 4)) (.seq (aTail P p cl)
    (sampled (ballAt P (.r13, 0) p.ctildeLen p.τ pC) pC)))

/-- `Σₛ Â[r, s] ẑ[s]` to `W`. -/
def dot (r : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (mulAt P pW (pA p.ℓ r 0) (pZ 0) cl) (seqR (fun s => mulAddAt P pW (pA p.ℓ r s) (pZ s) cl) 1 (p.ℓ - 1))

/-- `NTT(t₁[r] · 2ᵈ)` to `T`: copied from the prepared key after the encoded key
at `pk` if the flag is set, and otherwise unpacked from `pk` and transformed. -/
def keyRow (r : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (.block testFlag) (.ite .ne (Impl.MlDsa.X86_64.Sign.copy pT (.rbp, p.pkLen + 1024 * r) 1024)
    (.seq (unpackT1At P (.rbp, 32 + 320 * r) pT) (nttAt P pT cl)))

/-- Row `r` of `w′`, `w′₁`, packed to `B`. -/
def row (r : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (dot P p r cl) (.seq (keyRow P p r cl)
    (.seq (mulAt P pT2 pC pT cl) (.seq (subAt P pW pT2 cl) (.seq (invNttAt P pW cl)
      (.seq (useHintAt P (pH r) pW p.γ₂ pW1 cl) (sbpAt P pW1 (w1Max p) (sc (oB + w1Len p * r)) (w1Len p)))))))

/-- The NTTs of `z` and `c`, the rows, the hash and the comparison. -/
def compute (cl : Caller := direct) : Prog isa :=
  .seq (seqR (fun i => nttAt P (pZ i) cl) 0 p.ℓ) (.seq (nttAt P pC cl) (.seq (seqR (row P p · cl) 0 p.k)
    (.seq (hash2 (.r12, 0) 64 (sc oB) (p.k * w1Len p) (sc oCT) p.ctildeLen)
      (cmpAnd (sc oCT) (.r13, 0) p.ctildeLen))))

def body (cl : Caller := direct) : Prog isa :=
  .seq (hint P p) (ifOk (.seq (seqR (zOne P p · cl) 0 p.ℓ) (ifOk (.seq (samples P p cl) (compute P p cl)))))

/-- `vg_mldsa*_verify_with_cache` for the parameter set `p`, calling the primitives `P`. -/
def verify (cl : Caller := direct) : Prog isa := .seq (.block proF) (.seq (body P p cl) (.block epi))

/-! ## The code every variant shares -/

/-- The functions that differ between the variants, in their slots' order. -/
def slotNames : List String :=
  ["vg_mldsa_ntt" ++ P.asfx, (if P.montgomery then "vg_mldsa_montgomery_inv_ntt" else "vg_mldsa_inv_ntt") ++ P.asfx,
    (if P.montgomery then "vg_mldsa_montgomery_multiply_ntt" else "vg_mldsa_multiply_ntt") ++ P.asfx,
    (if P.montgomery then "vg_mldsa_montgomery_multiply_add_ntt" else "vg_mldsa_multiply_add_ntt") ++ P.asfx,
    "vg_mldsa_sub" ++ P.asfx, "vg_mldsa_use_hint" ++ P.asfx, "vg_mldsa_norm_lt" ++ P.asfx,
    "vg_mldsa_rej_ntt_poly4" ++ P.sfx]

/-- Calls through slots `d` bytes above `rsp`. -/
abbrev slots (d : Nat) : Caller := fun i n c =>
  .icall (.callm { base := .rsp, disp := ((d + 8 * i : Nat) : Int) }) n c (.block [])

end

/-- An entry of the verification function `c` on `μ`, named `n`: `r8 ← flag`,
then a call of `c` with the arguments as they are. -/
def entry (n : String) (c : Prog isa) (flag : Nat) : Prog isa :=
  .seq (.block [.mov32 .r8 (.imm (BitVec.ofNat 32 flag))]) (.call n c)

end VG.Impl.MlDsa.X86_64.Verify
