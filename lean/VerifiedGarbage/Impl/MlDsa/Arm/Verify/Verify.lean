module

public import VerifiedGarbage.Impl.MlDsa.Arm.KeyGen.Frag
public import VerifiedGarbage.Spec.MlDsa

/-!
# ML-DSA on 32-bit ARM: `vg_mldsa44_verify`, `vg_mldsa65_verify`, `vg_mldsa87_verify`

`verify P p (pk = r0, mu = r1, sig = r2, scratch = r3) -> r0`:
`ML-DSA.Verify_internal(pk, M′, σ)` (FIPS 204 Algorithm 8) with the message
representative `μ` given (`verifyMu`), for the parameter set `p`, as calls of
the primitives `P` and of the sponge functions (`KeyGen/Frag.lean`). It keeps
`pk` in `r4`, `mu` in `r5`, `sig` in `r6`, `scratch` in `r7`, and its result
so far in `r11`; it saves our caller's `r4`–`r11` and `lr` in `scratch`.

The layout of `scratch` (in bytes): the Keccak state at 0 (200 bytes) and
the sponge functions' working space at 200 (640 bytes); our caller's
registers at 840 (36 bytes); the seed of `RejNTTPoly` (`SB`, 34 bytes) at
896; `w1Encode(w′₁)` at 1024 (at most 1024 bytes); the recomputed commitment
hash `c̃′` at 2048 (at most 64 bytes); the working space of the primitives
at 4096 (2048 bytes); and polynomials of 1024 bytes from 8192 (`oP j`): the
hint `h` (polynomials 0 to 7, of which the first `k`), `z` (8 to 14), `c`
(15), two temporaries (16, 17), `w′` (18), `w′₁` (19), and `Â[r, s]`
(`20 + 8r + s`).

1. `h ← HintBitUnpack` of the last `ω + k` bytes of `σ` to polynomials
   `0, …, k - 1` (`vg_mldsa_hint_bit_unpack`); `r11` is its result, and it
   returns 0 at once if the hint is malformed.
2. `z[i] = BitUnpack` of the `i`-th piece of `σ` (polynomial `8 + i`), and
   `r11 ← r11 ∧ (‖z[i]‖∞ < γ₁ - β)`; it returns 0 if one of them is not.
3. `ρ` (`pk[0 : 32]`) to `SB`, and `Â[r, s] = RejNTTPoly(ρ ‖ s ‖ r)`
   (polynomial `20 + 8r + s`), by a loop over the entries in row order with
   `s` in `r9` and `r` in `r10` (`aLoop`); `c = SampleInBall(c̃)`
   (polynomial 15). Each
   sampler's result is ANDed into `r11`. `RejNTTPoly` zeroes its output
   when it fails (`sampledZ`); that of `SampleInBall` is masked with its
   result (`sampled`): a sampler that fails leaves its output unspecified,
   and masking makes it reduced (zero) without a branch on the result, which
   is not a function of the inputs when it fails.
4. `ẑ[i] = NTT(z[i])`, `ĉ = NTT(c)`; for each row `r`:
   `w′ = NTT⁻¹(Σₛ Â[r, s] ẑ[s] - ĉ · NTT(t₁[r] · 2ᵈ))` (polynomial 18),
   `w′₁ = UseHint(h[r], w′)` (polynomial 19), and its `SimpleBitPack` to
   `1024 + r · 32 bitlen b`.
5. `c̃′ = H(μ ‖ w1Encode(w′₁), λ/4)` to `2048`, and `r11 ← 0` unless
   `c̃′ = c̃`, without a branch.

It returns `r11`. Every address and branch depends only on the pointers,
the public key and the signature (which the function may leak) and not on
the results of the samplers.
-/

@[expose] public section

namespace VG.Impl.MlDsa.Arm.Verify

open VG.Arm
open VG.Impl.MlKem.Arm (hash copy copyBody ptrTo topEnd cmpBody)
open VG.Impl.MlDsa.Arm.KeyGen (Ptr Arg callAt callAtS callIx seqR and11 sampled sampledZ pro ldc)
open VG.Spec.MlDsa

/-- The code of the primitives `vg_mldsa_*` that verification calls. -/
structure Prims where
  ntt : Prog isa
  invNtt : Prog isa
  mul : Prog isa
  mulAdd : Prog isa
  sub : Prog isa
  rejNtt : Prog isa
  ball : Prog isa
  useHint : Prog isa
  simpleBitPack : Prog isa
  bitUnpack : Prog isa
  unpackT1 : Prog isa
  hintUnpack : Prog isa
  normLt : Prog isa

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

/-! ## The layout of the working space -/

def oSB : Nat := 896
def oB : Nat := 1024
def oCT : Nat := 2048
def oSS : Nat := 4096
/-- Polynomial `j`. -/
def oP (j : Nat) : Nat := 8192 + 1024 * j

/-- `scratch + off`. -/
abbrev sc (off : Nat) : Ptr := (.r7, off)

/-- Polynomial `j` of the working space. -/
abbrev pS (j : Nat) : Ptr := sc (oP j)

abbrev pH (r : Nat) : Ptr := pS r
abbrev pZ (i : Nat) : Ptr := pS (8 + i)
abbrev pC : Ptr := pS 15
abbrev pT : Ptr := pS 16
abbrev pT2 : Ptr := pS 17
abbrev pW : Ptr := pS 18
abbrev pW1 : Ptr := pS 19
abbrev pA (r s : Nat) : Ptr := pS (20 + 8 * r + s)

/-! ## The primitives -/

section
variable (P : Prims)

def nttAt (f : Ptr) : Prog isa := callAt "vg_mldsa_ntt" P.ntt [(.r0, .ptr f), (.r1, .ptr (sc oSS))]

def invNttAt (f : Ptr) : Prog isa :=
  callAt "vg_mldsa_inv_ntt" P.invNtt [(.r0, .ptr f), (.r1, .ptr (sc oSS))]

def mulAt (h f g : Ptr) : Prog isa :=
  callAt "vg_mldsa_multiply_ntt" P.mul [(.r0, .ptr h), (.r1, .ptr f), (.r2, .ptr g)]

def mulAddAt (h f g : Ptr) : Prog isa :=
  callAt "vg_mldsa_multiply_add_ntt" P.mulAdd [(.r0, .ptr h), (.r1, .ptr f), (.r2, .ptr g)]

def subAt (f g : Ptr) : Prog isa := callAt "vg_mldsa_sub" P.sub [(.r0, .ptr f), (.r1, .ptr g)]

def rejNttAt (a : Ptr) : Prog isa :=
  callAt "vg_mldsa_rej_ntt_poly" P.rejNtt [(.r0, .ptr (sc oSB)), (.r1, .ptr a), (.r2, .ptr (sc oSS))]

def ballAt (ct : Ptr) (len tau : Nat) (c : Ptr) : Prog isa :=
  callAtS "vg_mldsa_sample_in_ball" P.ball [(.r0, .ptr ct), (.r1, .imm len), (.r2, .imm tau), (.r3, .ptr c)]
    (.ptr (sc oSS))

def useHintAt (h r : Ptr) (g2 : Nat) (out : Ptr) : Prog isa :=
  callAt "vg_mldsa_use_hint" P.useHint [(.r0, .ptr h), (.r1, .ptr r), (.r2, .imm g2), (.r3, .ptr out)]

def sbpAt (f : Ptr) (b : Nat) (out : Ptr) (len : Nat) : Prog isa :=
  callAt "vg_mldsa_simple_bit_pack" P.simpleBitPack [(.r0, .ptr f), (.r1, .imm b), (.r2, .ptr out), (.r3, .imm len)]

def bitUnpackAt (v : Ptr) (len a b : Nat) (f : Ptr) : Prog isa :=
  callAtS "vg_mldsa_bit_unpack" P.bitUnpack [(.r0, .ptr v), (.r1, .imm len), (.r2, .imm a), (.r3, .imm b)]
    (.ptr f)

def unpackT1At (v f : Ptr) : Prog isa :=
  callAt "vg_mldsa_unpack_t1" P.unpackT1 [(.r0, .ptr v), (.r1, .ptr f)]

def hintUnpackAt (y : Ptr) (len omega : Nat) (h : Ptr) (hlen : Nat) : Prog isa :=
  callAtS "vg_mldsa_hint_bit_unpack" P.hintUnpack [(.r0, .ptr y), (.r1, .imm len), (.r2, .imm omega), (.r3, .ptr h)]
    (.imm hlen)

def normLtAt (f : Ptr) (bound : Nat) : Prog isa :=
  callAt "vg_mldsa_norm_lt" P.normLt [(.r0, .ptr f), (.r1, .imm bound)]

end

/-! ## Control -/

/-- `c` if `r11 ≠ 0`. -/
def ifOk (c : Prog isa) : Prog isa := .seq (.block [.cmp .r11 (.imm 0)]) (.ite .ne c (.block []))

/-- `r11 ← 0` unless the `n` bytes at `a` and `b` are equal, without a
branch: `r12` is the OR of the XORs of their bytes (`cmpBody`), so 0 exactly
when they are equal, and then `(r12 - 1) >> 31` is 1 (and 0 otherwise, as
`r12 < 256`). -/
def cmpAnd (a b : Ptr) (n : Nat) : Prog isa :=
  .seq (.block (Arg.instrs .r0 (.ptr a) ++ Arg.instrs .r1 (.ptr b) ++ ldc .r9 n ++ ([.mov .r12 (.imm 0)] : List Instr)))
    (.seq (.loop (.block cmpBody) .ne)
      (.block [.dp .sub .r12 .r12 (.imm 1), .mov .r12 (.shifted .r12 .lsr 31), .dp .and .r11 .r11 (.reg .r12)]))

/-! ## The function -/

section
variable (P : Prims) (p : Params)

/-- `h` to polynomials `0, …, k - 1`, and `r11 ←` the result. -/
def hint : Prog isa :=
  .seq (hintUnpackAt P (.r6, oHint p) (p.ω + p.k) p.ω (pH 0) (256 * p.k)) (.block [.mov .r11 (.reg .r0)])

/-- `z[i]`, and `r11 ← r11 ∧ (‖z[i]‖∞ < γ₁ - β)`. -/
def zOne (i : Nat) : Prog isa :=
  .seq (bitUnpackAt P (.r6, p.ctildeLen + lenZ p * i) (lenZ p) (p.γ₁ - 1) p.γ₁ (pZ i))
    (.seq (normLtAt P (pZ i) (p.γ₁ - p.β)) (.block and11))

/-- `r1 ←` the address of `Â[r, s]`, polynomial `20 + 8r + s`, with `s` in
`r9` and `r` in `r10`. -/
def aPtr : List Instr :=
  Arg.instrs .r1 (.ptr (pS 20)) ++ ([.dp .add .r1 .r1 (.shifted .r10 .lsl 13), .dp .add .r1 .r1 (.shifted .r9 .lsl 10)] :
    List Instr)

/-- `Â[r, s]`, with `s` in `r9` and `r` in `r10`: `s` and `r` to the seed, and
`RejNTTPoly` of it to polynomial `20 + 8r + s`. -/
def aEntry : Prog isa :=
  .seq (.block (([.strb .r9 .r7 (oSB + 32), .strb .r10 .r7 (oSB + 33)] : List Instr) ++ aPtr))
    (sampledZ (callAt "vg_mldsa_rej_ntt_poly" P.rejNtt [(.r0, .ptr (sc oSB)), (.r2, .ptr (sc oSS))]))

/-- The next entry in row order: `s ← s + 1`, or `s ← 0` and `r ← r + 1` at
the end of a row; then `Z` set iff `r = k`. -/
def aStep : Prog isa :=
  .seq (.block [.dp .add .r9 .r9 (.imm 1), .cmp .r9 (.imm (BitVec.ofNat 32 p.ℓ))])
    (.seq (.ite .eq (.block [.mov .r9 (.imm 0), .dp .add .r10 .r10 (.imm 1)]) (.block []))
      (.block [.cmp .r10 (.imm (BitVec.ofNat 32 p.k))]))

/-- The `kℓ` entries of `Â`, by a loop in row order (`r9`, `r10` from 0). -/
def aLoop : Prog isa := .seq (.block [.mov .r9 (.imm 0), .mov .r10 (.imm 0)]) (.loop (.seq (aEntry P) (aStep p)) .ne)

/-- `ρ` to `SB`, `Â`, and `c`. -/
def samples : Prog isa :=
  .seq (copy .r4 0 .r7 oSB 32) (.seq (aLoop P p)
    (sampled (ballAt P (.r6, 0) p.ctildeLen p.τ pC) pC))

/-! The rows are a loop, with the row `r` in `r10`: a pointer into row `r` is
that into row 0, moved by a multiple of `r10` (`callIx`). -/

/-- `Σₛ Â[r, s] ẑ[s]` to `W`. -/
def dot : Prog isa :=
  .seq (callIx "vg_mldsa_multiply_ntt" P.mul [(.r0, .ptr pW), (.r1, .ptr (pA 0 0)), (.r2, .ptr (pZ 0))] .r1 .r10 [13])
    (seqR (fun s => callIx "vg_mldsa_multiply_add_ntt" P.mulAdd
      [(.r0, .ptr pW), (.r1, .ptr (pA 0 s)), (.r2, .ptr (pZ s))] .r1 .r10 [13]) 1 (p.ℓ - 1))

/-- The 1024 bytes at `r8 + 1024 r` to `T`. -/
def copyRow : Prog isa :=
  .seq (.block [.dp .add .r0 .r8 (.shifted .r10 .lsl 10), ptrTo .r1 .r7 (oP 16), .mov .r2 (.imm (BitVec.ofNat 32 1024))])
    (.loop (.block copyBody) .ne)

/-- `t̂₁[r] = NTT(t₁[r] · 2ᵈ)` to `T`: copied from the prepared polynomials at
`r8` if it is not 0, and otherwise unpacked from the public key and
transformed. -/
def keyRow : Prog isa :=
  .seq (.block [.cmp .r8 (.imm 0)]) (.ite .ne copyRow
    (.seq (callIx "vg_mldsa_unpack_t1" P.unpackT1 [(.r0, .ptr (.r4, 32)), (.r1, .ptr pT)] .r0 .r10 [8, 6]) (nttAt P pT)))

/-- The shifts whose powers of 2 sum to `w1Len p`, 128 or 192. -/
def w1Shs : List Nat := if w1Len p = 128 then [7] else [7, 6]

/-- Row `r` of `w′`, `w′₁`, packed to `B`. -/
def row : Prog isa :=
  .seq (dot P p) (.seq (keyRow P)
    (.seq (mulAt P pT2 pC pT) (.seq (subAt P pW pT2) (.seq (invNttAt P pW)
      (.seq (callIx "vg_mldsa_use_hint" P.useHint
          [(.r0, .ptr (pH 0)), (.r1, .ptr pW), (.r2, .imm p.γ₂), (.r3, .ptr pW1)] .r0 .r10 [10])
        (callIx "vg_mldsa_simple_bit_pack" P.simpleBitPack
          [(.r0, .ptr pW1), (.r1, .imm (w1Max p)), (.r2, .ptr (sc oB)), (.r3, .imm (w1Len p))] .r2 .r10 (w1Shs p)))))))

/-- The `k` rows, by a loop (`r10` from 0). -/
def rows : Prog isa :=
  .seq (.block [.mov .r10 (.imm 0)])
    (.loop (.seq (row P p) (.block [.dp .add .r10 .r10 (.imm 1), .cmp .r10 (.imm (BitVec.ofNat 32 p.k))])) .ne)

/-- The NTTs of `z` and `c`, the rows, the hash and the comparison. -/
def compute : Prog isa :=
  .seq (seqR (fun i => nttAt P (pZ i)) 0 p.ℓ) (.seq (nttAt P pC) (.seq (rows P p)
    (.seq (hash 136 0x1f [⟨.r5, 0, 64⟩, ⟨.r7, oB, p.k * w1Len p⟩] [⟨.r7, oCT, p.ctildeLen⟩])
      (cmpAnd (sc oCT) (.r6, 0) p.ctildeLen))))

def body : Prog isa :=
  .seq (hint P p) (ifOk (.seq (seqR (zOne P p) 0 p.ℓ) (ifOk (.seq (samples P p) (compute P p)))))

/-- `vg_mldsa{44,65,87}_verify_with_cache(pk = r0, mu = r1, sig = r2,
scratch = r3, cache = [sp]) -> r0` for the parameter set `p`, calling the
primitives `P`: the verification kernel of `vg_mldsa*_verify` and of the
prepared keys' `vg_mldsa*_verify_prepared`. `cache` is 0, or the `t̂₁` of a
prepared public key, which it copies rather than computes; it keeps it in
`r8`. -/
def withCache : Prog isa := .seq (.block (pro ++ [.ldrSp .r8 0])) (.seq (body P p) (.block topEnd))

end

/-! ## The entries -/

/-- The module of the parameter set `p`. -/
def modName (p : Params) : String :=
  if p.k = 4 then "mldsa44" else if p.k = 6 then "mldsa65" else "mldsa87"

/-- The name of the kernel. -/
def withCacheName (p : Params) : String := s!"vg_{modName p}_verify_with_cache"

/-- `cache` to `r12`: the polynomials after the encoded key at `pk` for a
prepared public key, and 0 otherwise. -/
def setCache (p : Params) (prepared : Bool) : List Instr :=
  if prepared then
    [.movw .r12 (BitVec.ofNat 16 p.pkLen), .movt .r12 (BitVec.ofNat 16 (p.pkLen / 65536)),
      .dp .add .r12 .r0 (.reg .r12)]
  else [.movw .r12 (BitVec.ofNat 16 0), .movt .r12 (BitVec.ofNat 16 0)]

/-- `vg_mldsa{44,65,87}_verify` (`prepared` false) or `vg_mldsa{44,65,87}_verify_prepared`
(`prepared` true, with a prepared public key at `pk`), `(pk = r0, mu = r1,
sig = r2, scratch = r3) -> r0`: a call of the kernel, in a frame saving `r4`
(and `lr`, which it keeps in `r4` across the call), with `cache` pushed as its
argument on the stack. -/
def verifyEntry (P : Prims) (p : Params) (prepared : Bool) : Prog isa :=
  .frame (.push [.r4, .lr])
    (.seq (.block (([.mov .r4 (.reg .lr)] : List Instr) ++ setCache p prepared))
      (.seq (.frame (.push [.r12, .lr]) (.call (withCacheName p) (withCache P p)) (.pop .r12 8))
        (.block [.mov .lr (.reg .r4)])))
    (.pop .r4 8)

/-- `vg_mldsa*_verify` for the parameter set `p`, calling the primitives `P`. -/
def verify (P : Prims) (p : Params) : Prog isa := verifyEntry P p false

/-- `vg_mldsa*_verify_prepared` for the parameter set `p`, calling the primitives `P`. -/
def verifyPrepared (P : Prims) (p : Params) : Prog isa := verifyEntry P p true

end VG.Impl.MlDsa.Arm.Verify
