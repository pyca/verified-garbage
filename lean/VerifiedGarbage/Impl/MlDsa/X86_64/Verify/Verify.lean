module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Verify.Frag
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Frag
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
public import VerifiedGarbage.Impl.ForwardCall.X86_64Slots

/-!
# ML-DSA on x86-64: `vg_mldsa{44,65,87}_verify_with_cache`

`verify(pk = rdi, mu = rsi, sig = rdx, scratch = rcx, matrix = r8) -> eax`:
`ML-DSA.Verify_internal(pk, M′, σ)` (FIPS 204 Algorithm 8) with the message
representative `μ` given (`verifyMu`), for the parameter set `p`, as calls of
the primitives `P` and of the sponge functions (`Frag.lean`). It keeps
`scratch` in `rbx`, `pk` in `r14`, `mu` in `r12` and `sig` in `r13`, and its
result so far in `r15`; it saves its caller's values of them (and of `rbp`)
in `scratch`, and `matrix` at `FL`. If `matrix ≠ 0`, `pk` is a matrix key with
its rows (`Spec.MlDsa.MatrixPublicKey`): step 4 then samples no `Â`, and takes
`Â` and the polynomials `NTT(t₁[r] · 2ᵈ)` from the key (`keyRow`).
`vg_mldsa{44,65,87}_verify` (`entry`) calls it with `matrix = 0`, and
`vg_mldsa{44,65,87}_verify_prepared_matrix` with the flag of its key.

1. `h ← HintBitUnpack` of the last `ω + k` bytes of `σ` to polynomials
   `0, …, k - 1` (`vg_mldsa_hint_bit_unpack`); `r15` is its result, and it
   returns 0 at once if the hint is malformed.
2. `z[i] = BitUnpack` of the `i`-th piece of `σ` (polynomial `9 + i`), and
   `r15 ← r15 ∧ (‖z[i]‖∞ < γ₁ - β)`; it returns 0 if one of them is not.
3. `ρ` (`pk[0 : 32]`) to each seed of `SB8`, and `c = SampleInBall(c̃)`
   (polynomial 16). A sampler's result is ANDed into `r15`, and its output
   masked with it (`sampled`, `sampled8`): a sampler that fails leaves its
   output unspecified, and masking makes it reduced (zero). For `c` that takes
   no branch on the result; for `Â`, nothing is masked if the result is 1.
4. `ẑ[i] = NTT(z[i])`, `ĉ = NTT(c)` and `-ĉ` (polynomial 8); for each row `r`:
   `w′ = NTT⁻¹(Σₛ Â[r, s] ẑ[s] - ĉ · NTT(t₁[r] · 2ᵈ))` (polynomial 18),
   and the `SimpleBitPack` of `w′₁ = UseHint(h[r], w′)` to
   `B + r · 32 bitlen b` (`vg_mldsa_use_hint_pack`). The product with `ĉ` is another term of the sum, its
   first one: `-ĉ` is just before `ẑ`, and `NTT(t₁[r] · 2ᵈ)` is written just
   before row `r` of `Â`. The entries `Â[r, s] = RejNTTPoly(ρ ‖ s ‖ r)` are
   sampled between the rows that use them (`batches`), eight at a time
   (`vg_mldsa_rej_ntt_poly8`) in the order of their numbers `ℓr + s`, so that
   only a few rows of `Â` are in `scratch` at once: from polynomial 20, those
   from the first row that is not done, the entries left over by the rows done
   being moved there (`shift`). Of ML-DSA-65, whose matrix has 30 entries, the
   last 14 are sampled seven at a time, and beside their seven hashes the
   blocks of `μ ‖ w1Encode(w′₁)` that are complete by then are absorbed
   (`vg_mldsa_rej_ntt_poly7_absorb`).
5. `c̃′ = H(μ ‖ w1Encode(w′₁), λ/4)` to `CT`, from what is absorbed already
   (nothing, if the key has `Â`), and `r15 ← 0` unless `c̃′ = c̃`, without a
   branch.

It returns `r15`. Every address and branch depends only on the pointers,
the public key and the signature (which the function may leak).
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
  .seq (bitUnpackAt P (.r13, p.ctildeLen + lenZ p * i) (lenZ p) (p.γ₁ - 1) p.γ₁ (pZ i) cl)
    (.seq (normLtAt P (pZ i) (p.γ₁ - p.β) cl) (.block and15))

/-- Where `vg_mldsa_rej_ntt_poly8` works in preparing a key: after the last row of `Â`. -/
def oR8 : Nat := oP (20 + 8 * p.k)

/-- The bytes `s ‖ r` of entry `e + k` to seed `k` of `SB8`. -/
def setSR (e k : Nat) : List Instr :=
  setB (sc (oSB8 + 34 * k + 32)) ((e + k) % p.ℓ) ++ setB (sc (oSB8 + 34 * k + 33)) ((e + k) / p.ℓ)

/-- Entries `e, …, e + 7` of `Â`. -/
def aOct (e : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (seqR (fun k => .block (setSR p e k)) 0 8) (sampled8 (rej8At P (pS (20 + e)) (sc (oR8 p)) cl) (pS (20 + e)))

/-- Entries `8g, …, 8g + 7` of `Â`. -/
abbrev aGrp (g : Nat) (cl : Caller := direct) : Prog isa := aOct P p (8 * g) cl

/-- The entries after the last eight `8g, …, 8g + 7`, if there are any: the
last eight entries, `kℓ - 8, …, kℓ - 1`, sampling again some done already. -/
abbrev aTail (cl : Caller := direct) : Prog isa := seqR (fun _ => aOct P p (p.k * p.ℓ - 8) cl) 0 ((p.k * p.ℓ % 8 + 7) / 8)

/-- The entries of `Â` that `scratch` has room for, from polynomial 20. -/
def ring : Nat := p.k + p.ℓ

/-- Where the samplers work in verification: after the entries. -/
def oRW : Nat := oP (20 + ring p)

/-- A step of the schedule: entries of `Â`, then `n` rows. If `m` is `none`, the eight entries
`e, …, e + 7`; if it is `some m`, `e + 1, …, e + 7`, with `m` blocks of the message of the hash absorbed. -/
structure Batch where
  e : Nat
  m : Option Nat
  n : Nat

/-- The schedule of a parameter set. ML-DSA-65's matrix has 30 entries, so its last 14 leave two of 16
hashes over, which absorb what they can of the message of the hash. The others' are a multiple of eight. -/
def batches : List Batch :=
  if p.ℓ = 4 then [⟨0, none, 2⟩, ⟨8, none, 2⟩]
  else if p.ℓ = 5 then [⟨0, none, 1⟩, ⟨8, none, 2⟩, ⟨15, some 3, 1⟩, ⟨22, some 1, 2⟩]
  else [⟨0, none, 1⟩, ⟨8, none, 1⟩, ⟨16, none, 1⟩, ⟨24, none, 1⟩, ⟨32, none, 1⟩, ⟨40, none, 1⟩, ⟨48, none, 2⟩]

/-- `ρ` to the eight seeds of `SB8`. -/
def rhos : Prog isa := seqR (fun k => Impl.MlDsa.X86_64.Sign.copy (sc (oSB8 + 34 * k)) (.r14, 0) 32) 0 8

/-- `ρ` to `SB8`, and all of `Â`: what preparing a key does. -/
def matrix (cl : Caller := direct) : Prog isa :=
  .seq rhos (.seq (seqR (aGrp P p · cl) 0 (p.k * p.ℓ / 8)) (aTail P p cl))

/-- `ρ` to `SB8`, and `c`. -/
def samples (cl : Caller := direct) : Prog isa :=
  .seq rhos (sampled (ballAt P (.r13, 0) p.ctildeLen p.τ pC cl) pC)

/-- `Σₛ Â[r, s] ẑ[s] - ĉ NTT(t₁[r] · 2ᵈ)` to `W`, with row `r` of `Â` the `i`-th in `scratch`. -/
def dot (i : Nat) (cl : Caller := direct) : Prog isa :=
  dotAt P (p.ℓ + 1) pW (pT p.ℓ i) pN cl

/-- Where row `r` of a matrix key is: `NTT(t₁[r] · 2ᵈ)`, then `Â[r, 0], …, Â[r, ℓ - 1]`. -/
def pKey (r : Nat) : Ptr := (.r14, matrixKeyRows p.pkLen + 1024 * ((p.ℓ + 1) * r))

/-- `Σₛ Â[r, s] ẑ[s] - ĉ NTT(t₁[r] · 2ᵈ)` to `W`: from the key's row if the flag
is set, and otherwise from the row sampled, the `i`-th in `scratch`, with `t₁[r]`
unpacked from `pk`, and transformed, to `T`. -/
def keyRow (i r : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (.block testFlag) (.ite .ne (dotAt P (p.ℓ + 1) pW (pKey p r) pN cl)
    (.seq (.seq (unpackT1At P (.r14, 32 + 320 * r) (pT p.ℓ i) cl) (nttAt P (pT p.ℓ i) cl)) (dot P p i cl)))

/-- Row `r` of `w′`, `w′₁`, packed to `B`. -/
def row (i r : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (keyRow P p i r cl) (.seq (invNttAt P pW cl)
    (useHintPackAt P (pH r) pW p.γ₂ (sc (oB + w1Len p * r)) (w1Len p) cl))

/-- 0 to `N`, masking it by 0. -/
def zeroN : Prog isa := .seq (.block [.mov32 .rax (.imm 0)]) (mask pN)

/-- `-ĉ` to `N`: the transform of `-c`, since it leaves coefficients that
`vg_mldsa_sub` does not take. -/
def negC (cl : Caller := direct) : Prog isa := .seq zeroN (.seq (subAt P pN pC cl) (nttAt P pN cl))

/-- An empty sponge, and `μ` before `w1Encode(w′₁)`. -/
def openMsg : Prog isa := .seq (.block kzero) (Impl.MlDsa.X86_64.Sign.copy (sc oMu) (.r12, 0) 64)

/-- The length of `μ ‖ w1Encode(w′₁)`. -/
def msgLen : Nat := 64 + p.k * w1Len p

/-- Entries `e, …, e + 7` of `Â`, the first of them the `x`-th in `scratch`. -/
def aOct8 (x e : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (seqR (fun k => .block (setSR p e k)) 0 8) (sampled8 (rej8At P (pS (20 + x)) (sc (oRW p)) cl) (pS (20 + x)))

/-- Entries `e + 1, …, e + 7` of `Â`, and blocks `d, …, d + m - 1` of the message of the hash absorbed. -/
def aHept (x e d m : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (seqR (fun k => .block (setSR p e k)) 0 8)
    (.seq (rej7At P (pS (20 + x)) (sc (oRW p)) (sc (oMu + 136 * d)) m cl)
      (.seq (.block and15) (maskPub (pS (20 + (x + 1))) 1792)))

/-- `c`, unless the key has `Â` (the flag is set): then nothing. -/
def unlessKey (c : Prog isa) : Prog isa := .seq (.block testFlag) (.ite .ne (.block []) c)

/-- The entries of a batch, with row `r` of `Â` the first in `scratch`. -/
def batch (r e d : Nat) (m : Option Nat) (cl : Caller := direct) : Prog isa :=
  unlessKey (match m with
    | none => aOct8 P p (e - p.ℓ * r) e cl
    | some m => aHept P p (e - p.ℓ * r) e d m cl)

/-- After `n` rows, the entries before `e` that are left, from row `r` on, to the start of the entries. -/
def shift (r n e : Nat) : Prog isa :=
  if e = p.ℓ * r then .block []
  else unlessKey (Impl.MlDsa.X86_64.Sign.copy (pS 20) (pS (20 + p.ℓ * n)) (1024 * (e - p.ℓ * r)))

/-- The message of the hash from its block `d`. -/
def absorbFrom (d : Nat) (cl : Caller := direct) : Prog isa :=
  kabs P (sc (oMu + 136 * d)) (msgLen p - 136 * d) 136 0 cl

/-- What is not absorbed yet of the message of the hash: from block `d`, or all of it if the key has `Â`. -/
def absorbRest (d : Nat) (cl : Caller := direct) : Prog isa :=
  if d = 0 then absorbFrom P p 0 cl
  else .seq (.block testFlag) (.ite .ne (absorbFrom P p 0 cl) (absorbFrom P p d cl))

/-- The end of the hash, after `d` blocks, and the comparison. -/
def finish (d : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (absorbRest P p d cl) (.seq (kpad P 136 (msgLen p % 136) 0x1f cl)
    (.seq (ksqz P 136 (sc oCT) p.ctildeLen cl) (cmpAnd (sc oCT) (.r13, 0) p.ctildeLen)))

/-- The batches, each with its rows, from row `r` and block `d`, and the end. -/
def rest (cl : Caller := direct) : List Batch → (r d : Nat) → Prog isa
  | [], _, d => finish P p d cl
  | b :: bs, r, d => .seq (batch P p r b.e d b.m cl)
      (.seq (seqR (fun r' => row P p (r' - r) r' cl) r b.n)
        (.seq (shift p (r + b.n) b.n (b.e + 8)) (rest cl bs (r + b.n) (d + b.m.getD 0))))

/-- The NTTs of `z` and `-c`, the entries of `Â` and the rows, the hash and the comparison. -/
def compute (cl : Caller := direct) : Prog isa :=
  .seq (seqR (fun i => nttAt P (pZ i) cl) 0 p.ℓ) (.seq (negC P cl) (.seq openMsg (rest P p cl (batches p) 0 0)))

def body (cl : Caller := direct) : Prog isa :=
  .seq (hint P p) (ifOk (.seq (seqR (zOne P p · cl) 0 p.ℓ) (ifOk (.seq (samples P p cl) (compute P p cl)))))

/-- `vg_mldsa*_verify_with_cache` for the parameter set `p`, calling the primitives `P`. -/
def verify (cl : Caller := direct) : Prog isa := .seq (.block proF) (.seq (body P p cl) (.block epi))

/-! ## The code every variant shares -/

/-- The functions that differ between the variants, in their slots' order. -/
def slotNames : List String :=
  ["vg_mldsa_ntt" ++ P.nsfx, (if P.montgomery then "vg_mldsa_montgomery_inv_ntt" else "vg_mldsa_inv_ntt") ++ P.nsfx,
    dotName (p.ℓ + 1) ++ P.nsfx,
    "vg_mldsa_sub" ++ P.nsfx, "vg_mldsa_use_hint_pack" ++ P.asfx, "vg_mldsa_norm_lt" ++ P.nsfx,
    "vg_mldsa_rej_ntt_poly8" ++ P.sfx, "vg_mldsa_bit_unpack" ++ P.nsfx, "vg_mldsa_unpack_t1" ++ P.asfx,
    "vg_keccak_absorb_scratch" ++ P.ksfx, "vg_keccak_pad_scratch" ++ P.ksfx, "vg_keccak_squeeze_scratch" ++ P.ksfx,
    "vg_mldsa_sample_in_ball" ++ P.ksfx] ++
    (if p.ℓ ≠ 5 then [] else ["vg_mldsa_rej_ntt_poly7_absorb" ++ P.sfx])

/-- Calls through slots `d` bytes above `rsp`: each loads its slot into `r11`
and calls that, which Go's `-spectre=ret` can make a retpoline (a call
through memory it cannot). -/
abbrev slots (d : Nat) : Caller := fun i n c =>
  .seq (.block [.mov .r11 (.mem { base := .rsp, disp := ((d + 8 * i : Nat) : Int) })])
    (.icall (.callr .r11) n c (.block []))

/-- Direct calls of each function with its address in `r11`, as the calls
through the slots reach it (`VG.Impl.ForwardCall.X86_64.leaCall`): the code
whose proof is that of the calls through the slots. -/
abbrev viaR : Caller := fun _ n c => .call n (VG.Impl.ForwardCall.X86_64.leaCall n c)

end

/-- `P`, with each function the slots call reached with its address in `r11`,
as `viaR` calls it. -/
def Prims.lea (P : Prims) : Prims :=
  { P with
    ntt := VG.Impl.ForwardCall.X86_64.leaCall ("vg_mldsa_ntt" ++ P.nsfx) P.ntt
    invNtt := VG.Impl.ForwardCall.X86_64.leaCall
      ((if P.montgomery then "vg_mldsa_montgomery_inv_ntt" else "vg_mldsa_inv_ntt") ++ P.nsfx) P.invNtt
    dot5 := VG.Impl.ForwardCall.X86_64.leaCall (dotName 5 ++ P.nsfx) P.dot5
    dot6 := VG.Impl.ForwardCall.X86_64.leaCall (dotName 6 ++ P.nsfx) P.dot6
    dot8 := VG.Impl.ForwardCall.X86_64.leaCall (dotName 8 ++ P.nsfx) P.dot8
    sub := VG.Impl.ForwardCall.X86_64.leaCall ("vg_mldsa_sub" ++ P.nsfx) P.sub
    useHintPack := VG.Impl.ForwardCall.X86_64.leaCall ("vg_mldsa_use_hint_pack" ++ P.asfx) P.useHintPack
    normLt := VG.Impl.ForwardCall.X86_64.leaCall ("vg_mldsa_norm_lt" ++ P.nsfx) P.normLt
    rej8 := VG.Impl.ForwardCall.X86_64.leaCall ("vg_mldsa_rej_ntt_poly8" ++ P.sfx) P.rej8
    rej7 := VG.Impl.ForwardCall.X86_64.leaCall ("vg_mldsa_rej_ntt_poly7_absorb" ++ P.sfx) P.rej7
    bitUnpack := VG.Impl.ForwardCall.X86_64.leaCall ("vg_mldsa_bit_unpack" ++ P.nsfx) P.bitUnpack
    unpackT1 := VG.Impl.ForwardCall.X86_64.leaCall ("vg_mldsa_unpack_t1" ++ P.asfx) P.unpackT1
    absorb := VG.Impl.ForwardCall.X86_64.leaCall ("vg_keccak_absorb_scratch" ++ P.ksfx) P.absorb
    pad := VG.Impl.ForwardCall.X86_64.leaCall ("vg_keccak_pad_scratch" ++ P.ksfx) P.pad
    squeeze := VG.Impl.ForwardCall.X86_64.leaCall ("vg_keccak_squeeze_scratch" ++ P.ksfx) P.squeeze
    ball := VG.Impl.ForwardCall.X86_64.leaCall ("vg_mldsa_sample_in_ball" ++ P.ksfx) P.ball }

/-- An entry of the verification function `c` on `μ`, named `n`: `r8` is the
flag of the key at `rdi`, then a call of `c` with the arguments as they are. -/
def entry (n : String) (c : Prog isa) (key : KeyForm) (p : Params) : Prog isa :=
  .seq (.block (flagAt .r8 .rdi p.pkLen key)) (.call n c)

end VG.Impl.MlDsa.X86_64.Verify
