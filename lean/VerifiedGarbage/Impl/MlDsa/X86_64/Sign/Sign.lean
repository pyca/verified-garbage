module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Frag
public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Hint
public import VerifiedGarbage.Spec.MlDsa.MatrixKey

/-!
# ML-DSA on x86-64: `vg_mldsa{44,65,87}_sign_with_cache`

`sign(sk = rdi, mu = rsi, rnd = rdx, sig = rcx, scratch = r8, matrix = r9) -> eax`:
`ML-DSA.Sign_internal(sk, M′, rnd)` (FIPS 204 Algorithm 7) with the message
representative `μ` given (`Spec.MlDsa.signMu`), for the parameter set `p`,
as calls of the primitives `P` and the sponge functions (`Frag.lean`). It
keeps `scratch` in `rbx`, `sk` in `r13`, `mu` in `r12` and `sig` in `r14`,
and saves its caller's values of them (and of `rbp` and `r15`) in `scratch`,
`matrix` at `FL`, and copies `rnd` to `RND`. If `matrix ≠ 0`, `sk` is a matrix key with its
rows (`Spec.MlDsa.MatrixSecretKey`), and `Â` is read there instead of
computed: `scratch` then need not have room for it. `vg_mldsa{44,65,87}_sign` (`entry`) calls it with
`matrix = 0`, and `vg_mldsa{44,65,87}_sign_prepared_matrix` with the flag of
its key.

1. `ρ` (the first 32 bytes of `sk`) to each of the eight seeds at `RS8`, and
   `Â[r, s] = RejNTTPoly(ρ ‖ s ‖ r)` for the `kℓ` entries: eight consecutive
   entries at a time (`vg_mldsa_rej_ntt_poly8`, each seed at `RS8` with its
   entry's indices), the last eight sampled again where `8 ∤ kℓ`, with `r15`
   the AND of the results. If one failed (`r15 = 0`), it returns 0 at once.
   With the rows of a matrix key, nothing (`matrix`), and `r15 = 1`.
2. The tables of `s₁` and `s₂` (`Arith/Small.lean`), from their pieces of
   `sk`; and `ρ″ = H(K ‖ rnd ‖ μ, 64)` to `MS`.
3. The rejection sampling loop, at most 814 iterations (`minBounds.sign`),
   with the counter `κ` at `KAP`: the commitment (`y ← ExpandMask(ρ″, κ)`:
   four polynomials at a time (`vg_mldsa_expand_mask_poly4`, from the seeds
   `ρ″ ‖ κ + r` at `MS4`); when one is left, every fourth iteration samples its own with
   those of the next three (`refill`), and each copies its own (`kept`);
   `ŷ = NTT(y)`, `w = NTT⁻¹(Â ŷ)`, and `c̃ = H(μ ‖ w1Encode(HighBits(w)), λ/4)`
   at `CT`), then `c = SampleInBall(c̃)` and, if it succeeded, its windows
   (with which `cs₁` and `cs₂` are sums of `τ` rows of their tables) and the validity
   checks of the iteration in three groups, each combined without a branch
   into `r15` and run only if the groups before it passed: the norms of
   `z = y + cs₁`; those of `r₀ = LowBits(w - cs₂)`; and those
   of `ct₀`, also sums of rows, of a table of the packed `t₀`
   (`vg_mldsa_hint_t0`), with the number of 1s of the hint
   `h = MakeHint(-ct₀, w - cs₂ + ct₀)`. The loop ends when `SampleInBall`
   fails (with `r15 = 0`), when the checks pass (`r15 = 1`), or after 814
   iterations.
4. If `r15 = 1`: `c̃`, the `BitPack` of `z` and `HintBitPack(h)` to `sig`.

Only the calls of `vg_mldsa_rej_ntt_poly8` (whose seeds are `ρ` and two
indices), and the branch on their results, depend on `ρ`; only the calls of
`vg_mldsa_sample_in_ball`, the branch on their results, and the calls of
`vg_mldsa_windows`, `vg_mldsa_add_windows` and `vg_mldsa_hint_t0` (which read the tables at the
challenge's windows) on `c̃`; only
the branches on the validity checks on which of them rejected the
iteration, and at which polynomial, if one did (`signRejectTag`), and only the call
of `vg_mldsa_hint_bit_pack` on the hint of the signature. Every other
address and branch depends only on the pointers and the number of the iteration.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Sign

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_)
open VG.Spec.MlDsa (Params bitlen matrixKeyRows q)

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

/-- Polynomial `i` of row `r` of a matrix key: `t̂₀[r]`, then `Â[r, 0], …, Â[r, ℓ - 1]`. -/
abbrev rowP (r i : Nat) : Ptr := (.r13, matrixKeyRows p.skLen + 1024 * ((p.ℓ + 1) * r + i))

/-- The offsets of `z[r]` and of the hint in `sig`. -/
abbrev sigZ (r : Nat) : Nat := cLen p + zLen p * r
abbrev sigH : Nat := cLen p + zLen p * p.ℓ

/-! ## The polynomials of the working space

`c` (0), then `h` (`k`, in which the hint's function finds the low bits of `w - cs₂`), `y` (`ℓ`),
`w` (`k`), the tables of `s₁` (`ℓ`) and `s₂` (`k`), the working space of
`vg_mldsa_rej_ntt_poly8` (8 KiB), the last polynomials of `y` of four iterations (4), and last,
unless it is in the key, `Â` (`kℓ`, row by row), which that working space's last KiB may not reach.`ŷ` (`ℓ`, and `ℓ ≤ k`) is where
`h` is: `w` is made of it before `h` is. -/

abbrev pS (i : Nat) : Ptr := sc (oP i)
abbrev cP : Ptr := pS 0
abbrev hP (i : Nat) : Ptr := pS (1 + i)
abbrev yP (r : Nat) : Ptr := pS (1 + p.k + r)
abbrev yhP (_ : Params) (r : Nat) : Ptr := pS (1 + r)
abbrev wP (i : Nat) : Ptr := pS (1 + p.k + p.ℓ + i)
abbrev s1P (r : Nat) : Ptr := pS (1 + 2 * p.k + p.ℓ + r)
abbrev s2P (i : Nat) : Ptr := pS (1 + 2 * p.k + 2 * p.ℓ + i)
abbrev aP (i j : Nat) : Ptr := pS (13 + 3 * p.k + 2 * p.ℓ + p.ℓ * i + j)
/-- Entry `e = ℓi + j` of `Â`. -/
abbrev aE (e : Nat) : Ptr := pS (13 + 3 * p.k + 2 * p.ℓ + e)
/-- The working space of `vg_mldsa_rej_ntt_poly8`. -/
abbrev r8P : Ptr := pS (1 + 3 * p.k + 2 * p.ℓ)
/-- The working space of the challenge's sampler: for ML-DSA-65, it is after the masks sampled ahead, where `aheadFn 5` may leave
the state of its hash (`Prims.ballOf`). -/
abbrev ballW : Ptr := if p.ℓ = 5 then ((r8P p).1, (r8P p).2 + 4080) else sc oPS
/-- The last polynomial of `y` of iteration `4g + j`. -/
abbrev kpP (j : Nat) : Ptr := pS (9 + 3 * p.k + 2 * p.ℓ + j)

end

/-! ## The pieces -/

/-- Where the prologue keeps `r9`, which says whether `sk` has the rows of a matrix key. -/
def oFL : Nat := 952

/-- Where the prologue copies `rnd`. -/
def oRND : Nat := 1104

/-- The flag at `FL` (the entry's `r9`). -/
def testFlag : List Instr := [.mov .rax (.mem (at_ .rbx oFL)), .alu .test .rax (.reg .rax)]


section
variable (P : Prims) (p : Params)

/-- `ρ` to seed `k` of `RS8`. -/
def cpR8 (k : Nat) : Prog isa := copy (sc (oRS8 + 34 * k)) (.r13, 0) 32

/-- The indices of entry `e + k` of `Â` to seed `k` of `RS8`. -/
def setSR (e k : Nat) : List Instr :=
  setB (sc (oRS8 + 34 * k + 32)) ((e + k) % p.ℓ) ++ setB (sc (oRS8 + 34 * k + 33)) ((e + k) / p.ℓ)

/-- Entries `e, …, e + 7` of `Â`. -/
def sample8 (e : Nat) : Prog isa :=
  .seq (seqR (fun j => .block (setSR p e j)) 0 8) (rej8At P (aE p e) (r8P p))

/-- `ρ` to the eight seeds of `RS8`, and the `kℓ` entries of `Â`: eight at a time, then, if there are
any left, the last eight, sampling again some done already. -/
def expandA : Prog isa :=
  .seq (seqR cpR8 0 8) (.seq (seqR (fun g => sample8 P p (8 * g)) 0 (p.k * p.ℓ / 8))
    (seqR (fun _ => sample8 P p (p.k * p.ℓ - 8)) 0 ((p.k * p.ℓ % 8 + 7) / 8)))

/-- `Â`, sampled unless the flag is set: it is then in the key. -/
def matrix : Prog isa := .seq (.block testFlag) (.ite .e (expandA P p) (.block []))

/-- The table of `s₁[r]`. -/
def decS1 (r : Nat) : Prog isa := smallTableAt P p.η (.r13, skS1 p r) (s1P p r)

/-- The table of `s₂[i]`. -/
def decS2 (i : Nat) : Prog isa := smallTableAt P p.η (.r13, skS2 p i) (s2P p i)

/-- `ρ″ = H(K ‖ rnd ‖ μ, 64)` to `MS`. -/
def rpp : Prog isa := shakeAt P [((.r13, 32), 32), (sc oRND, 32), ((.r12, 0), 64)] (sc oMS) 64

/-! ### An iteration -/

/-- The two bytes of `κ + r` to `scratch + o`. -/
def setKap (o r : Nat) : List Instr :=
  [.mov .rax (.mem (at_ .rbx oKAP)), .alu .add .rax (.imm (BitVec.ofNat 32 r)), .store8 (at_ .rbx o) .rax,
    .shift .shr .rax 8, .store8 (at_ .rbx (o + 1)) .rax]

/-- `ŷ[r] = NTT(y[r])`. -/
def yhR (r : Nat) : Prog isa := nttAt P (yhP p r) (yP p r)

/-- `ρ″ ‖ κ + 4g + k` to seed `k` of the seeds at `o` (`MS4` or `MS8`). -/
def cpM4 (o g k : Nat) : Prog isa :=
  .seq (copy (sc (o + 66 * k)) (sc oMS) 64) (.block (setKap (o + 66 * k + 64) (4 * g + k)))

/-- `y[4g], …, y[4g + 3]`, four at a time, and their `ŷ`. -/
def mask4 (g : Nat) : Prog isa :=
  .seq (seqR (cpM4 oMS4 g) 0 4) (.seq (mask4At P p.ℓ p.γ₁ (yP p (4 * g)) (r8P p)) (seqR (yhR P p) (4 * g) 4))

/-- `y`, eight at a time, from `y[0]` (the eighth polynomial, of `κ + 7`, is not
used: it lands on `w[0]` when `ℓ = 7`), and its `ŷ`. -/
def mask8 : Prog isa :=
  .seq (seqR (cpM4 oMS8 0) 0 8) (.seq (mask8At P p.ℓ p.γ₁ (yP p 0) (r8P p)) (seqR (yhR P p) 0 p.ℓ))

/-- `∑_j Â[i, j] ŷ[j]`, with the row `i` of `Â` of the key if the flag is set. -/
def rowDot (i : Nat) : Prog isa :=
  .seq (.block testFlag) (.ite .e (dotAt P p.ℓ (wP p i) (aP p i 0) (yhP p 0)) (dotAt P p.ℓ (wP p i) (rowP p i 1) (yhP p 0)))

/-- `w[i] = NTT⁻¹(∑_j Â[i, j] ŷ[j])`. -/
def rowW (i : Nat) : Prog isa := .seq (rowDot P p i) (invNttAt P (wP p i))

/-- `w1Encode(HighBits(w[i]))` to `W1 + i · w1Len`. -/
def w1R (i : Nat) : Prog isa :=
  highPackAt P (wP p i) p.γ₂ (sc (oW1 + w1Len p * i)) (w1Len p)

/-- `ρ″ ‖ κ + (ℓ - 1) + ℓk` to seed `k` of `MS4`: that of the last polynomial of `y` of the `k`-th
iteration from this one. -/
def cpK (k : Nat) : Prog isa :=
  .seq (copy (sc (oMS4 + 66 * k)) (sc oMS) 64) (.block (setKap (oMS4 + 66 * k + 64) (p.ℓ - 1 + p.ℓ * k)))

/-- When `ℓ mod 4 = 1`, in every fourth iteration (`κ mod 4 = 0`): the last polynomials of `y` of it
and of the three after it, four at a time. -/
def refill : Prog isa :=
  bif p.ℓ % 4 == 1 then .seq (.block [.mov .rax (.mem (at_ .rbx oKAP)), .alu .and .rax (.imm 3)])
    (.ite .e (.seq (seqR (cpK p) 0 4) (mask4At P p.ℓ p.γ₁ (kpP p 0) (r8P p))) (.block []))
  else .block []

/-- `y[ℓ - 1]`, which `refill` sampled, and its `ŷ`. -/
def kept : Prog isa :=
  .seq (.block [.mov .rax (.mem (at_ .rbx oKAP)), .alu .and .rax (.imm 3), .shift .shl .rax 10,
      .alu .add .rax (.reg .rbx)])
    (.seq (copy (yP p (p.ℓ - 1)) (.rax, (kpP p 0).2) 1024) (yhR P p (p.ℓ - 1)))

/-- The polynomial of `y` after the groups of four that `refill` sampled, if any. -/
def maskRest : Prog isa :=
  bif p.ℓ % 4 == 1 then kept P p else .block []

/-- `y` and `ŷ`: eight at a time when `ℓ mod 4 = 3`, and otherwise four at a time and the rest. -/
def maskY : Prog isa :=
  bif p.ℓ % 4 == 3 then mask8 P p else .seq (seqR (mask4 P p) 0 (p.ℓ / 4)) (maskRest P p)

/-! Where a variant samples the masks of an attempt beside the commitment hash of the one before it
(`withAhead`): `aheadFn ℓ` absorbs the hash's whole message, which has its padding after it (`hashPad`), and writes the
output of the seeds of the next attempt's masks to `r8P`, that of `y[r]` at byte `680 (r + 1)`. The masks of the first
attempt come from a call before the loop, which has no hash beside them (`Beside.nothing`). The hash's message is `μ`, copied
just before `W1`, and `w1Encode(w₁)`. -/

/-- Where the message of the commitment hash is: `μ`, then `W1`. -/
abbrev hMsg : Ptr := sc (oW1 - 64)

/-- `y[r]`, from its output, and its `ŷ`. -/
def aheadR (r : Nat) : Prog isa :=
  .seq (bitUnpackAt P (.rbx, (r8P p).2 + 680 * (r + 1)) (zLen p) (p.γ₁ - 1) p.γ₁ (yP p r)) (yhR P p r)

/-- `μ` to the message, and the masks of the first attempt. -/
def aheadInit : Prog isa :=
  .seq (copy hMsg (.r12, 0) 64) (.seq (.block (setQ (sc oKN) 0)) (aheadAt P .nothing p.ℓ hMsg (r8P p)))

/-- The length of the commitment hash's message. -/
abbrev hLen : Nat := 64 + p.k * w1Len p

/-- How many bytes SHAKE256's padding adds to it. -/
abbrev padLen : Nat := 136 - hLen p % 136

/-- Where that message ends. -/
abbrev padP (i : Nat) : Ptr := sc (oW1 + p.k * w1Len p + i)

/-- SHAKE256's padding of that message. -/
def hashPad : List Instr :=
  setQ (padP p 0) 0x1f ++ (Impl.MlKem.X86_64.loadImm .rax 0 ::
    (List.range (padLen p / 8 - 1)).flatMap fun r => ([.store (at_ .rbx (oW1 + p.k * w1Len p + 8 * (r + 1))) .rax] : List Instr)) ++
    setB (padP p (padLen p - 1)) 0x80

/-- `c̃`, and the output for the masks of the next attempt. -/
def aheadHash : Prog isa :=
  .seq (.block [.mov .rax (.mem (at_ .rbx oKAP)), .alu .add .rax (.imm (BitVec.ofNat 32 p.ℓ)), .store (at_ .rbx oKN) .rax])
    (.seq (.block (hashPad p)) (.seq (aheadAt P .hash p.ℓ hMsg (r8P p)) (ksqz P 136 (sc oCT) (cLen p))))

/-- `y`, `ŷ`, `w`, `w₁` and `c̃ = H(μ ‖ w1Encode(w₁), λ/4)` to `CT`. -/
def commit : Prog isa :=
  .seq (withAhead P p.ℓ (seqR (aheadR P p) 0 p.ℓ) (.seq (refill P p) (maskY P p)))
    (.seq (seqR (rowW P p) 0 p.k) (.seq (seqR (w1R P p) 0 p.k)
      (withAhead P p.ℓ (aheadHash P p) (shakeAt P [((.r12, 0), 64), (sc oW1, p.k * w1Len p)] (sc oCT) (cLen p)))))

/-- What `vg_mldsa_add_windows` adds to the coefficients of a table, which are then not negative
and at most twice this. -/
abbrev tabBias : Nat := if p.η = 2 then 5 else 11

/-- What a table of two coefficients in a byte lacks where it has `-s`. -/
abbrev tabK : Nat := if p.η = 2 then 3 else 7

/-- The windows of `-cs` (if `neg`) or `cs` are those from here, for the table of `s` at `t`. -/
abbrev tabP (neg : Bool) (t : Ptr) : Ptr := (t.1, t.2 + bif neg then 256 else 0)

/-- How many windows sum to at most a byte: odd for `cs`, and even for `-cs`. -/
abbrev tabGroup (neg : Bool) : Nat := 255 / (2 * tabBias p) - bif neg then 1 else 0

/-- `f - cs` (if `neg`) or `f + cs`, for the table of `s` at `t`. -/
def csAt (neg : Bool) (f t : Ptr) : Prog isa :=
  addWinAt P f (tabP neg t) p.τ (tabGroup p neg) (tabBias p * p.τ)

/-- `z[r] = y[r] + cs₁[r]` (in `y[r]`), and its norm. -/
def zR (r : Nat) : Prog isa := .seq (csAt P p false (yP p r) (s1P p r)) (normAt P (yP p r) (p.γ₁ - p.β))

/-- `w[i] - cs₂[i]` (in `w[i]`), and the norm of its `LowBits` (to `h[i]`). -/
def r0R (i : Nat) : Prog isa :=
  .seq (csAt P p true (wP p i) (s2P p i))
    (.seq (lowBitsAt P (wP p i) p.γ₂ (hP i)) (normAt P (hP i) (p.γ₂ - p.β)))

/-- The norm of `ct₀[i]`, and `h[i] = MakeHint(-ct₀[i], w[i] - cs₂[i] + ct₀[i])`, from `w[i] - cs₂[i]` (in `w[i]`)
and its `LowBits` (in `h[i]`). -/
def hR (i : Nat) : Prog isa :=
  hintT0At P (.r13, skT0 p i) p.τ p.γ₂ (hP i) (wP p i)

/-- `r15 ← r15 ∧ (ONES ≤ ω)`: `ONES - (ω + 1)` is negative exactly then. -/
def onesOk : List Instr :=
  [.mov32 .rax (.mem (at_ .rbx oONES)), .alu .sub .rax (.imm (BitVec.ofNat 32 (p.ω + 1))), .shift .shr .rax 63,
    .alu32 .and .r15 (.reg .rax)]

/-- The checks of `r₀`, stopping at the first polynomial that fails, and if
they pass, those of `ct₀` and the hint. -/
def checksR0 : Prog isa :=
  .seq (seqOk (r0R P p) 0 p.k) (ifOk (.seq (seqR (hR P p) 0 p.k) (.block (onesOk p))))

/-- The challenge's windows, and the validity checks of an iteration in the order of Algorithm 7, each
combined into `r15` and run only if those before it passed: the norms of
`z`, then those of `r₀`, each stopping at the first polynomial that fails,
then those of `ct₀` and the number of 1s of the hint; then, if they passed, `CNT ← 1` (the loop ends with `r15 = 1`), and
otherwise `κ ← κ + ℓ`. -/
def checks : Prog isa :=
  .seq (windowsAt P cP p.τ (tabK p) (tabBias p * p.τ)) (.seq (.block (([.mov32 .r15 (.imm 1)] : List Instr) ++ setQ (sc oONES) 0))
    (.seq (seqOk (zR P p) 0 p.ℓ) (.seq (ifOk (checksR0 P p))
      (ifOkElse (.block (setQ (sc oCNT) 1))
        (.block [.mov .rax (.mem (at_ .rbx oKAP)), .alu .add .rax (.imm (BitVec.ofNat 32 p.ℓ)),
          .store (at_ .rbx oKAP) .rax])))))

/-- An iteration: the commitment, `SampleInBall`, and the checks if it
succeeded (and otherwise `r15 ← 0`, `CNT ← 1`); then `CNT ← CNT - 1`, which
sets ZF when the loop ends. -/
def iter : Prog isa :=
  .seq (commit P p) (.seq (ballAt P p.ℓ (cLen p) p.τ cP (ballW p))
    (.seq (.block [.alu32 .test .rax (.reg .rax)]) (.seq (.ite .ne (checks P p) (.block (([.mov32 .r15 (.imm 0)] : List Instr) ++ setQ (sc oCNT) 1)))
      (.block [.mov .rax (.mem (at_ .rbx oCNT)), .alu .sub .rax (.imm 1), .store (at_ .rbx oCNT) .rax]))))

/-- The rejection sampling loop: `κ ← 0`, `CNT ← 814`, the masks of the first
attempt if they are sampled ahead, and iterations while `CNT ≠ 0`. -/
def signLoop : Prog isa :=
  .seq (.block (setQ (sc oKAP) 0 ++ setQ (sc oCNT) 814))
    (.seq (withAhead P p.ℓ (aheadInit P p) (.block [])) (.loop (iter P p) .ne))

/-! ### The signature -/

/-- `BitPack(z[r], γ₁ - 1, γ₁)` to `sig`. -/
def packZ (r : Nat) : Prog isa := bitPackAt P (yP p r) (p.γ₁ - 1) p.γ₁ (.r14, sigZ p r) (zLen p)

/-- `c̃`, `z` and `HintBitPack(h)` to `sig`. -/
def output : Prog isa :=
  .seq (copy (.r14, 0) (sc oCT) (cLen p)) (.seq (seqR (packZ P p) 0 p.ℓ)
    (hintBitPackAt P (hP 0) (256 * p.k) p.ω (.r14, sigH p) (p.ω + p.k)))

def pro : List Instr :=
  topPro .r8 [(.r13, .rdi), (.r12, .rsi), (.r14, .rcx)] ++ [.store (at_ .r8 oFL) .r9, .store (at_ .r8 oAH) .r10]

/-- `rnd` to `RND`, right after the prologue, while `rdx` still holds its address. -/
def rndCopy : Prog isa := copy (sc oRND) (.rdx, 0) 32

/-- The tables of `s₁` and `s₂`, and `ρ″`. -/
def decode : Prog isa :=
  .seq (seqR (decS1 P p) 0 p.ℓ) (.seq (seqR (decS2 P p) 0 p.k) (rpp P))

/-- Once `Â` is sampled: the private key, the loop, and the signature if the
loop succeeded. -/
def rest : Prog isa := .seq (decode P p) (.seq (signLoop P p) (ifOk (output P p)))

/-! ### Wiping `scratch` -/

/-- `r9 ← scratch + o`, `r10 ← n`, `xmm0 ← 0`: `zeroBlocks` then zeroes the `64 n` bytes from `scratch + o`. -/
def wipeSetup (o n : Nat) : List Instr :=
  [.lea .r9 (at_ .rbx o), .mov32 .r10 (.imm (BitVec.ofNat 32 n)), .xop (.bin .pxor .xmm0 .xmm0)]

/-- The `64 n` bytes from `scratch + o`, zeroed. -/
def wipe (o n : Nat) : Prog isa := .seq (.block (wipeSetup o n)) Impl.MlDsa.X86_64.Pack.zeroBlocks

/-- The offset of `Â` in `scratch`, and of the `ℓ` polynomials after it, which signing never writes. -/
abbrev oA : Nat := oP (13 + 3 * p.k + 2 * p.ℓ)
abbrev oTail : Nat := oP (13 + 3 * p.k + 2 * p.ℓ + p.k * p.ℓ)

/-- After `rest`: without the flag, the polynomials after `Â` zeroed, so that
all of `scratch` from `Â` on is `Â` and zeros. -/
def wipeTail : Prog isa := .seq (.block testFlag) (.ite .e (wipe (oTail p) (16 * p.ℓ)) (.block []))

/-- If sampling `Â` failed (which it can only without the flag): `Â` and the
polynomials after it zeroed. -/
def wipeA : Prog isa := wipe (oA p) (16 * (p.k * p.ℓ + p.ℓ))

/-- `topEpi`, keeping `scratch`'s address in `r9`, then what `zeroBlocks`
needs to zero the part of `scratch` before `Â`, where the callee-saved
registers were saved too. -/
def epiWipe : List Instr :=
  .mov32 .rax (.reg .r15) :: .mov .r9 (.reg .rbx) ::
    ((List.range 4).map fun k => .mov (savedRegs.getD (5 - k) .rbx) (.mem (at_ .rbx (oSV + 8 * (5 - k))))) ++
    ([.mov .rbx (.mem (at_ .rbx oSV)), .mov32 .r10 (.imm (BitVec.ofNat 32 (oA p / 64))),
      .xop (.bin .pxor .xmm0 .xmm0)] : List Instr)

end

/-- `vg_mldsa{44,65,87}_sign` for the parameter set `p`, with the primitives `P`:
it returns with all of `scratch` zero but `Â`, which it leaves there when
it sampled it (without the flag). -/
def sign (P : Prims) (p : Params) : Prog isa :=
  .seq (.block pro) (.seq rndCopy (.seq (matrix P p) (.seq (ifOkElse (.seq (rest P p) (wipeTail p)) (wipeA p))
    (.seq (.block (epiWipe p)) Impl.MlDsa.X86_64.Pack.zeroBlocks))))

/-- An entry of the signing function `c` on `μ`, named `n`: `r9` is the flag of
the key at `rdi`, then a call of `c` with the arguments as they are (`callFlag`). -/
def entry (n : String) (c : Prog isa) (key : KeyForm) (p : Params) : Prog isa :=
  .seq (.block (flagAt .r9 .rdi p.skLen key)) (callFlag .r9 key n c)

/-- The addresses of the functions `ns`, each to the next word from `rsp + o`. -/
def fillSlots : Nat → List String → List Instr
  | _, [] => []
  | o, n :: ns => .leaSym .rax n :: .store (at_ .rsp o) .rax :: fillSlots (o + 8) ns

/-- The bytes of `signVia`'s frame for the callees `ns`: their words, and one more
if they are even in number, so that the body is called with `rsp` aligned as the function was. -/
abbrev viaBytes (ns : List String) : Nat := 8 * (2 * (ns.length / 2) + 1)

/-- A signing function whose callees are `ns`: their addresses in the words
of a frame, then the call of the body `c`, named `n`, that calls them by
those words (`Prims.viaSlots`), and that the variants share. `a` is `Prims.aheadBit`. -/
def signVia (a : Nat) (ns : List String) (n : String) (c : Prog isa) : Prog isa :=
  .frame (.subRsp (viaBytes ns)) (.seq (.block (fillSlots 0 ns ++ ([.mov32 .r10 (.imm (BitVec.ofNat 32 a))] : List Instr)))
    (.call n c)) (.addRsp (viaBytes ns))

end VG.Impl.MlDsa.X86_64.Sign
