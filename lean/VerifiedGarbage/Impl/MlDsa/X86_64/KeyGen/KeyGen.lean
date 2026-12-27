module

public import VerifiedGarbage.Impl.MlDsa.X86_64.KeyGen.Prims
public import VerifiedGarbage.Spec.MlDsa
public import VerifiedGarbage.Impl.MlKem.X86_64.Frag
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Frag
public import VerifiedGarbage.Impl.MlDsa.X86_64.MaskFn
public import VerifiedGarbage.Impl.ForwardCall.X86_64Slots

/-!
# ML-DSA on x86-64: `vg_mldsa44_keygen`, `vg_mldsa65_keygen`, `vg_mldsa87_keygen`

`keyGen P p (seed = rdi, pk = rsi, sk = rdx, scratch = rcx) -> eax`:
`ML-DSA.KeyGen_internal(ξ)` (FIPS 204 Algorithm 6) of the parameter set
`p`, with `ξ` at `seed`, as calls of the primitives `P` and of the SHA-3
sponge functions. Like ML-KEM's top-level functions
(`Impl/MlKem/X86_64/Frag.lean`, whose pieces it uses), it keeps `scratch` in
`rbx`, `pk` in `r12` and `sk` in `r13`, `seed` in `r14` until the first hash
reads it (the samplers' calls use `r14` afterwards), and the AND of the
results of the samplers in `r15`, and saves its caller's values of them
(and of `rbp`) in `scratch`.

The layout of `scratch` (in bytes): the Keccak state at 0 and the sponge
functions' working space at 200, the saved registers at 840 (as ML-KEM's);
`k` and `ℓ` at 896 (`oKL`); `(ρ, ρ′, K)` at 1024 (`oHX`, 128 bytes); the
seed of `RejBoundedPoly` at 1216 (`oSB`, 66 bytes); the eight seeds of
`vg_mldsa_rej_ntt_poly8` at 1408 (`oSA8`, 272 bytes); the working space of the primitives at 2048
(2048 bytes); and polynomials of 1024 bytes from 4096 (`oP j`): `s₁[j]`
(then `ŝ₁[j]`) is polynomial `j`, `s₂[i]` polynomial `ℓ + i`, `t` the one
after them, and then the entries of `Â` there are, from the first row that is
not done, at most eleven: `Â[r, s]`, entry `rℓ + s`, is `ℓr₀` entries
before where it would be if the rows started at row 0, once `r₀` rows are done
(`aP`); then the working space of `vg_mldsa_rej_ntt_poly8` (9 KiB, `oR8`) and
of eight calls of `vg_mldsa_rej_bounded_poly` (which overlap, `Streams.oWs`, and what
`vg_mldsa_bounded_streams`, which starts them, needs after them).

1. `(ρ, ρ′, K) = H(ξ ‖ k ‖ ℓ, 128)`, and `ρ` and `ρ′` to the seeds.
2. `s₁ ‖ s₂ = RejBoundedPoly(ρ′ ‖ r ‖ 0)` (`ExpandS`), the hashes
   of eight consecutive entries, or of the last four or fewer, `vg_mldsa_bounded_streams` starts at
   once, where the variant does (`r14` is whether it did). After each
   call, `r15 ← r15 ∧ result`, and the polynomials it sampled are ANDed with
   `-result` (`mask`): they are zero if the sampler failed, so that every
   polynomial is reduced, and small, whatever the samplers return. The
   results are public, those for `Â` from the public `ρ` and those for
   `s₁ ‖ s₂` from which half-bytes `RejBoundedPoly` accepts, which may leak
   (`rejBoundedLeak`), so they are branched on (`maskPub`), and nothing is
   masked if they are 1.
3. `ρ` and `K` to `sk`; `s₁` and `s₂`, `BitPack`ed, to `sk`; `ŝ₁ = NTT(s₁)`; `ρ` to `pk`.
4. The entries of `Â` (`ExpandA`: `Â[r, s] = RejNTTPoly(ρ ‖ s ‖ r)`), some at a time (`batches`, by the plan of the
   parameter set, `plan`), so that only a few rows are in `scratch` at once: eight
   (`vg_mldsa_rej_ntt_poly8`, from the seeds at `oSA8`, each `ρ` with its
   entry's indices), or seven or three (`vg_mldsa_rej_ntt_poly7_absorb`, `_poly3_absorb`) with some blocks of
   the public key, whose rows so far are done, absorbed into the state of `tr = H(pk, 64)`.
5. After each batch, the rows it completes: `t = NTT⁻¹(Σⱼ Â[i, j] ŝ₁[j]) + s₂[i]`, the sum in one
   call (`vg_mldsa_dot{ℓ}`), and the addition, `Power2Round` and the packing of
   `t₁` to `pk` and `t₀` to `sk` in another (`vg_mldsa_row_pack`); and the entries left over move to the start of the
   entries (`shift`).
6. The rest of the public key absorbed, and `tr` to `sk`; return `r15`.

Every address and branch depends only on the pointers, but for what the
samplers leak (`ρ` and which half-bytes `RejBoundedPoly` rejects).
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.KeyGen

open VG.X86_64
open VG.Impl.MlDsa.X86_64.Sample.Rej8 (Count)
open VG.Impl.MlKem.X86_64 (Ptr sc lea setB copy kzero totLen loadImm seqR topPro topEpi at_ oSS)
open VG.Spec.MlDsa (Params bitlen)

/-! ## The layout of the working space -/

def oKL : Nat := 896
def oHX : Nat := 1024
def oSB : Nat := 1216
def oSA8 : Nat := 1408
/-- Polynomial `j`. -/
def oP (j : Nat) : Nat := 4096 + 1024 * j

/-- `s₁ ‖ s₂`, entry `r`. -/
abbrev sP (r : Nat) : Ptr := sc (oP r)
abbrev tP (p : Params) : Ptr := sc (oP (p.ℓ + p.k))
/-- `Â[r, s]`, entry `e = rℓ + s`, or the polynomial before it where `e + 1` is one, once `r₀` rows are done: entry
`ℓr₀` is the first after `t`. -/
def aP (p : Params) (r₀ e : Nat) : Ptr := sc (oP (p.ℓ + p.k + (e + 1 - p.ℓ * r₀)))
/-- The working space of `vg_mldsa_rej_ntt_poly8`, after eleven entries of `Â`. -/
def oR8 (p : Params) : Nat := oP (p.ℓ + p.k + 12)

/-- The length of a packed polynomial of `s₁` or `s₂`, `32 · bitlen (2η)`. -/
def lenS (p : Params) : Nat := 32 * bitlen (2 * p.η)
/-- Where `t₀` starts in `sk`. -/
def oT0 (p : Params) : Nat := 128 + lenS p * (p.ℓ + p.k)

/-! ## Calls of the primitives -/

/-- `r ← v`, a 32-bit immediate. -/
def imm (r : Reg) (v : Nat) : List Instr := [.mov32 r (.imm (BitVec.ofNat 32 v))]

/-- How the functions that differ between the variants are called: which of
them (0–12: `vg_mldsa_ntt`, `vg_mldsa_dot*`, `vg_mldsa_row_pack`,
`vg_mldsa_rej_ntt_poly8`, `vg_mldsa_bounded_streams`, the inverse NTT,
`vg_mldsa_bit_pack`, `vg_mldsa_rej_bounded_poly`, and
`vg_keccak_absorb_scratch`, `_pad_scratch`, `_squeeze_scratch`, `vg_mldsa_rej_ntt_poly7_absorb`, and
`_poly3_absorb`), its name and its code. -/
abbrev Caller := Nat → String → Prog isa → Prog isa

/-- Calls by name. -/
abbrev direct : Caller := fun _ n c => .call n c

/-! ## The sponge, calling `P`'s functions by `cl` -/

section
variable (P : Prims) (cl : Caller)

/-- `Impl.MlKem.X86_64.kabsWith`: absorb the `len` bytes at `src`, at
position `pos` of the block of `rate` bytes. -/
def kabsC (src : Ptr) (len rate pos : Nat) : Prog isa :=
  .seq (.block (lea .rdi (sc 0) ++ [.mov32 .rsi (.imm (BitVec.ofNat 32 rate)), loadImm .rdx (BitVec.ofNat 32 pos)] ++
      lea .rcx src ++ [.mov32 .r8 (.imm (BitVec.ofNat 32 len))] ++ lea .r9 (sc 200)))
    (cl 8 ("vg_keccak_absorb_scratch" ++ P.ksfx) P.absorb)

/-- `Impl.MlKem.X86_64.kpadWith`: pad, at position `pos`, with the suffix `suffix`. -/
def kpadC (rate pos suffix : Nat) : Prog isa :=
  .seq (.block (lea .rdi (sc 0) ++ [.mov32 .rsi (.imm (BitVec.ofNat 32 rate)), .mov32 .rdx (.imm (BitVec.ofNat 32 pos)),
      .mov32 .rcx (.imm (BitVec.ofNat 32 suffix))] ++ lea .r8 (sc 200)))
    (cl 9 ("vg_keccak_pad_scratch" ++ P.ksfx) P.pad)

/-- `Impl.MlKem.X86_64.ksqzWith`: squeeze `len` bytes from position 0 to `dst`. -/
def ksqzC (rate : Nat) (dst : Ptr) (len : Nat) : Prog isa :=
  .seq (.block (lea .rdi (sc 0) ++ [.mov32 .rsi (.imm (BitVec.ofNat 32 rate)), .alu32 .xor .rdx (.reg .rdx)] ++
      lea .rcx dst ++ [.mov32 .r8 (.imm (BitVec.ofNat 32 len))] ++ lea .r9 (sc 200)))
    (cl 10 ("vg_keccak_squeeze_scratch" ++ P.ksfx) P.squeeze)

/-- Absorb the pieces `ps`, from position `pos` of the block. -/
def absAllC (rate : Nat) : List (Ptr × Nat) → Nat → Prog isa
  | [], _ => .block []
  | (p, l) :: ps, pos => .seq (kabsC P cl p l rate pos) (absAllC rate ps ((pos + l) % rate))

/-- `Impl.MlKem.X86_64.hashAtWith`: the SHA-3 function or SHAKE (of rate
`rate`, with the suffix `suffix`) of the concatenation of the pieces `ps`,
`len` bytes of it to `out`. -/
def hashC (ps : List (Ptr × Nat)) (rate suffix : Nat) (out : Ptr) (len : Nat) : Prog isa :=
  .seq (.block kzero) (.seq (absAllC P cl rate ps 0) (.seq (kpadC P cl rate (totLen ps % rate) suffix)
    (ksqzC P cl rate out len)))

end

def nttAt (sfx : String) (c : Prog isa) (f : Ptr) (cl : Caller := direct) : Prog isa :=
  .seq (.block (lea .rdi f ++ lea .rsi (sc oSS))) (cl 0 ("vg_mldsa_ntt" ++ sfx) c)

/-- The name of the inverse NTT. -/
abbrev Prims.invNttName (P : Prims) : String :=
  (if P.montgomery then "vg_mldsa_montgomery_inv_ntt" else "vg_mldsa_inv_ntt") ++ P.nsfx

def invNttAt (n : String) (c : Prog isa) (f : Ptr) (cl : Caller := direct) : Prog isa :=
  .seq (.block (lea .rdi f ++ lea .rsi (sc oSS))) (cl 5 n c)

/-- `h = Σⱼ f[j] g[j]` over the `count` polynomials from `f` and from `g`. -/
def dotAt (sfx : String) (c : Prog isa) (count : Nat) (h f g : Ptr) (cl : Caller := direct) : Prog isa :=
  .seq (.block (lea .rdi h ++ lea .rsi f ++ lea .rdx g)) (cl 1 (Sign.dotName count ++ sfx) c)

/-- `t₁` and `t₀` of `t + s`, packed, to `pk` and `sk`. -/
def rowPackAt (sfx : String) (c : Prog isa) (t s pk sk : Ptr) (cl : Caller := direct) : Prog isa :=
  .seq (.block (lea .rdi t ++ lea .rsi s ++ lea .rdx pk ++ lea .rcx sk)) (cl 2 ("vg_mldsa_row_pack" ++ sfx) c)

def rej8At (c : Prog isa) (sfx : String) (a w : Ptr) (cl : Caller := direct) : Prog isa :=
  .seq (.block (lea .rdi (sc oSA8) ++ lea .rsi a ++ lea .rdx w)) (cl 3 ("vg_mldsa_rej_ntt_poly8" ++ sfx) c)

/-- The name of the sampler of `N - 1` polynomials that also absorbs blocks. -/
def rejName : Count → String
  | .four => "vg_mldsa_rej_ntt_poly3_absorb"
  | .eight => "vg_mldsa_rej_ntt_poly7_absorb"

/-- Its slot. -/
def rejSlot : Count → Nat
  | .eight => 11
  | .four => 12

/-- `rejName N`: the polynomials after that at `a`, and the `m` blocks at `d` absorbed into the Keccak state at 0. -/
def rejhAt (N : Count) (c : Prog isa) (sfx : String) (a w d : Ptr) (m : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (.block (lea .rdi (sc oSA8) ++ lea .rsi a ++ lea .rdx w ++ lea .rcx (sc 0) ++ lea .r8 d ++ imm .r9 (5 - m)))
    (cl (rejSlot N) (rejName N ++ sfx) c)

def streamsAt (c : Prog isa) (sfx : String) (seed : Ptr) (r : Nat) (w : Ptr) (n : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (.block (lea .rdi seed ++ imm .rsi r ++ lea .rdx w ++ imm .rcx n)) (cl 4 ("vg_mldsa_bounded_streams" ++ sfx) c)

/-- `r14` is whether the working space at `w` is ready. -/
def rejBoundedAt (sfx : String) (c : Prog isa) (seed : Ptr) (eta : Nat) (a w : Ptr) (cl : Caller := direct) : Prog isa :=
  .seq (.block (lea .rdi seed ++ imm .rsi eta ++ lea .rdx a ++ lea .rcx w ++ ([.mov32 .r8 (.reg .r14)] : List Instr)))
    (cl 7 ("vg_mldsa_rej_bounded_poly" ++ sfx) c)

def bitPackAt (sfx : String) (c : Prog isa) (f : Ptr) (a b : Nat) (out : Ptr) (len : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (.block (lea .rdi f ++ imm .rsi a ++ imm .rdx b ++ lea .rcx out ++ imm .r8 len))
    (cl 6 ("vg_mldsa_bit_pack" ++ sfx) c)

/-- `r15 ← r15 ∧ eax`, and the polynomial at `a` (or the `N` coefficients from `a`, `N` a multiple of
4) ANDed with `-eax` (`eax` is 0 or 1), by `vg_mldsa_mask`. -/
def mask (a : Ptr) (N : Nat) : Prog isa :=
  .seq (.block (.alu32 .and .r15 (.reg .rax) :: (lea .rdi a ++ imm .rcx (N / 4)))) maskCall

/-- `mask` where `eax` is public: the coefficients only if it is 0, since 1 leaves them as they are. -/
def maskPub (a : Ptr) (N : Nat) : Prog isa :=
  .seq (.block [.alu32 .test .rax (.reg .rax)]) (.ite .e (mask a N) (.block []))

/-! ## The pieces -/

def pro : List Instr := topPro .rcx [(.r14, .rdi), (.r12, .rsi), (.r13, .rdx)]

/-- `(ρ, ρ′, K) = H(ξ ‖ k ‖ ℓ, 128)`, `ρ′ ‖ 0` to the seed of `RejBoundedPoly`, and
`ρ` to the eight of `vg_mldsa_rej_ntt_poly8`. -/
def seeds (P : Prims) (p : Params) (cl : Caller := direct) : Prog isa :=
  .seq (.block (setB (sc oKL) p.k ++ setB (sc (oKL + 1)) p.ℓ))
    (.seq (hashC P cl [((.r14, 0), 32), (sc oKL, 2)] 136 0x1f (sc oHX) 128)
      (.seq (copy (sc oSB) (sc (oHX + 32)) 64) (.seq (.block (setB (sc (oSB + 65)) 0))
        (seqR (fun j => copy (sc (oSA8 + 34 * j)) (sc oHX) 32) 0 8))))

/-- The indices of entry `e + k` of `Â` to seed `k` of `oSA8`. -/
def setSR (p : Params) (e k : Nat) : List Instr :=
  setB (sc (oSA8 + 34 * k + 32)) ((e + k) % p.ℓ) ++ setB (sc (oSA8 + 34 * k + 32 + 1)) ((e + k) / p.ℓ)

/-- Entries `e, …, e + 7` of `Â`, once `r₀` rows are done. -/
def expA8 (P : Prims) (p : Params) (r₀ e : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (seqR (fun j => .block (setSR p e j)) 0 8)
    (.seq (rej8At P.rej8 P.sfx (aP p r₀ e) (sc (oR8 p)) cl) (maskPub (aP p r₀ e) 2048))

/-- Entries `e + 1, …, e + N - 1` of `Â`, once `r₀` rows are done, and blocks `d, …, d + m - 1` of `pk` absorbed. -/
def expAh (P : Prims) (p : Params) (N : Count) (r₀ e d m : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (seqR (fun j => .block (setSR p e j)) 0 8)
    (.seq (rejhAt N (P.rejh N) P.sfx (aP p r₀ e) (sc (oR8 p)) (.r12, 136 * d) m cl)
      (maskPub (aP p r₀ (e + 1)) (256 * (N.num - 1))))

/-- Which entries of `Â` a step of the schedule samples: the next eight, or the next `N - 1` with `m` blocks of `pk`
absorbed. -/
inductive Batch.Kind where
  | eight
  | absorb (N : Count) (m : Nat)

/-- How many entries. -/
def Batch.Kind.num : Batch.Kind → Nat
  | .eight => 8
  | .absorb N _ => N.num - 1

/-- How many blocks of `pk`. -/
def Batch.Kind.blocks : Batch.Kind → Nat
  | .eight => 0
  | .absorb _ m => m

/-- A step of the schedule: some entries of `Â`, then `n` rows. -/
structure Batch where
  kind : Batch.Kind
  n : Nat

/-- The schedule of a parameter set: when the entries of `Â` are sampled. After each batch at most four entries are left
over. ML-DSA-65's matrix leaves two polynomials over from its last batch of eight, where
the hash takes two seeds' places. ML-DSA-87's leaves none: the hash takes a batch of four more, which would be too much
for the smaller key of ML-DSA-44. -/
def plan (p : Params) : List Batch :=
  if p.ℓ = 4 then [⟨.eight, 2⟩, ⟨.eight, 2⟩]
  else if p.ℓ = 5 then [⟨.eight, 1⟩, ⟨.eight, 2⟩, ⟨.absorb .eight 5, 1⟩, ⟨.absorb .eight 4, 2⟩]
  else [⟨.eight, 1⟩, ⟨.eight, 1⟩, ⟨.eight, 1⟩, ⟨.eight, 1⟩, ⟨.absorb .eight 5, 1⟩, ⟨.absorb .four 5, 1⟩,
    ⟨.absorb .eight 4, 1⟩, ⟨.absorb .eight 2, 1⟩]

/-- Whether a batch calls the sampler of `N - 1` entries. -/
def Batch.Kind.calls (N : Count) : Batch.Kind → Bool
  | .eight => false
  | .absorb M _ => M = N

/-- Which samplers the schedule's batches call. -/
def counts (p : Params) : List Count :=
  [Count.eight, .four].filter fun N => (plan p).any fun b => b.kind.calls N

/-- How many times four hashes group `g` of the entries of `s₁ ‖ s₂`, `8g, …, 8g + 7`, takes: two, or one if the
last group has four entries or fewer. -/
def fours (p : Params) (g : Nat) : Nat := if p.ℓ + p.k ≤ 8 * g + 4 then 1 else 2

/-- The working space of the sampler of entry `r` of `s₁ ‖ s₂`: in a group, those of later entries are lower. -/
abbrev wP (p : Params) (r : Nat) : Ptr := sc (oR8 p + 1152 * (4 * fours p (r / 8) - 1 - r % 8))

/-- Entry `r` of `s₁ ‖ s₂`: `RejBoundedPoly(ρ′ ‖ r ‖ 0)`. -/
def expS (P : Prims) (p : Params) (r : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (.block (setB (sc (oSB + 64)) r))
    (.seq (rejBoundedAt P.bsfx P.rejBounded (sc oSB) p.η (sP r) (wP p r) cl) (maskPub (sP r) 256))

/-- Starts the hashes of the entries of `s₁ ‖ s₂` of group `g`, or not, and whether it did to `r14`. -/
def startS (P : Prims) (p : Params) (g : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (streamsAt P.streams P.sfx (sc oSB) (8 * g + 4 * fours p g - 1) (sc (oR8 p)) (fours p g) cl) (.block [.mov32 .r14 (.reg .rax)])

/-- Entries `8g, …, 8g + 7` of `s₁ ‖ s₂`, those there are. -/
def expS8 (P : Prims) (p : Params) (g : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (startS P p g cl) (seqR (expS P p · cl) (8 * g) (min 8 (p.ℓ + p.k - 8 * g)))

/-- `ρ` to `pk` and `sk`, and `K` to `sk`. -/
def copies : Prog isa :=
  .seq (copy (.r12, 0) (sc oHX) 32) (.seq (copy (.r13, 0) (sc oHX) 32) (copy (.r13, 32) (sc (oHX + 96)) 32))

/-- Entry `r` of `s₁ ‖ s₂`, packed to `sk`. -/
def packS (P : Prims) (p : Params) (r : Nat) (cl : Caller := direct) : Prog isa :=
  bitPackAt P.asfx P.bitPack (sP r) p.η p.η (.r13, 128 + lenS p * r) (lenS p) cl

/-- `ŝ₁[j] = NTT(s₁[j])`. -/
def nttS (P : Prims) (j : Nat) (cl : Caller := direct) : Prog isa := nttAt P.nsfx P.ntt (sP j) cl

/-- Row `i`, where `r₀` rows were done when its entries of `Â` were sampled: `t = NTT⁻¹(Σⱼ Â[i, j] ŝ₁[j]) + s₂[i]`,
and its `t₁` to `pk` and `t₀` to `sk`. -/
def row (P : Prims) (p : Params) (r₀ i : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (dotAt P.nsfx (P.dot p.ℓ) p.ℓ (tP p) (aP p r₀ (p.ℓ * i)) (sP 0) cl)
    (.seq (invNttAt P.invNttName P.invNtt (tP p) cl)
      (rowPackAt P.asfx P.rowPack (tP p) (sP (p.ℓ + i)) (.r12, 32 + 320 * i) (.r13, oT0 p + 416 * i) cl))

/-- After `n` rows from row `r`, the entries before `e` that are left to the start of the entries. -/
def shift (p : Params) (r n e : Nat) : Prog isa :=
  if e = p.ℓ * (r + n) then .block []
  else Impl.MlDsa.X86_64.Sign.copy (aP p r (p.ℓ * r)) (aP p r (p.ℓ * (r + n))) (1024 * (e - p.ℓ * (r + n)))

/-- `tr = H(pk, 64)` to `sk`, from the state with the first `d` blocks of `pk` absorbed. -/
def trHash (P : Prims) (p : Params) (d : Nat) (cl : Caller := direct) : Prog isa :=
  .seq (absAllC P cl 136 [((.r12, 136 * d), p.pkLen - 136 * d)] 0)
    (.seq (kpadC P cl 136 (p.pkLen % 136) 0x1f) (ksqzC P cl 136 (.r13, 64) 64))

/-- The entries of `Â` of a batch, from entry `e`, once `r₀` rows are done and `d` blocks of `pk` absorbed. -/
def expB (P : Prims) (p : Params) (r₀ e d : Nat) (cl : Caller := direct) : Batch.Kind → Prog isa
  | .eight => expA8 P p r₀ e cl
  | .absorb N m => expAh P p N r₀ (e - 1) d m cl

/-- The batches `l` and the rows after each, from entry `e`, row `r` and block `d` of `pk`, and `tr`. -/
def batches (P : Prims) (p : Params) (cl : Caller := direct) : List Batch → Nat → Nat → Nat → Prog isa
  | [], _, _, d => trHash P p d cl
  | b :: l, e, r, d => .seq (expB P p r e d cl b.kind) (.seq (seqR (row P p r · cl) r b.n)
      (.seq (shift p r b.n (e + b.kind.num)) (batches P p cl l (e + b.kind.num) (r + b.n) (d + b.kind.blocks))))

/-- Everything after the samplers of the secrets. -/
def rest (P : Prims) (p : Params) (cl : Caller := direct) : Prog isa :=
  .seq copies (.seq (seqR (packS P p · cl) 0 (p.ℓ + p.k)) (.seq (seqR (nttS P · cl) 0 p.ℓ)
    (.seq (.block kzero) (batches P p cl (plan p) 0 0 0))))

/-- `vg_mldsa*_keygen` for the parameter set `p`, calling the primitives `P`,
those that differ between the variants by `cl`. -/
def keyGen (P : Prims) (p : Params) (cl : Caller := direct) : Prog isa :=
  .seq (.block pro) (.seq (seeds P p cl) (.seq (seqR (expS8 P p · cl) 0 ((p.ℓ + p.k + 7) / 8))
    (.seq (rest P p cl) (.block topEpi))))

/-! ## The code every variant shares -/

/-- The functions that differ between the variants, in their slots' order. -/
def slotNames (P : Prims) (p : Params) : List String :=
  ("vg_mldsa_ntt" ++ P.nsfx) :: (Sign.dotName p.ℓ ++ P.nsfx) :: ("vg_mldsa_row_pack" ++ P.asfx) ::
    ("vg_mldsa_rej_ntt_poly8" ++ P.sfx) :: ("vg_mldsa_bounded_streams" ++ P.sfx) :: P.invNttName ::
    ("vg_mldsa_bit_pack" ++ P.asfx) :: ("vg_mldsa_rej_bounded_poly" ++ P.bsfx) ::
    ("vg_keccak_absorb_scratch" ++ P.ksfx) :: ("vg_keccak_pad_scratch" ++ P.ksfx) :: ("vg_keccak_squeeze_scratch" ++ P.ksfx) ::
    (counts p).map (rejName · ++ P.sfx)

/-- The size of the slots, the frame of a variant's entry. -/
def frame (p : Params) : Nat := 88 + 8 * (counts p).length

/-- Calls through the slots, which are above the return address: each loads
its slot into `r11` and calls that, which Go's `-spectre=ret` can make a
retpoline (a call through memory it cannot). -/
abbrev slots : Caller := fun i n c =>
  .seq (.block [.mov .r11 (.mem { base := .rsp, disp := ((8 * (1 + i) : Nat) : Int) })])
    (.icall (.callr .r11) n c (.block []))

/-- Direct calls of each function with its address in `r11`, as the calls
through the slots reach it (`VG.Impl.ForwardCall.X86_64.leaCall`): the code
whose proof is that of the calls through the slots. -/
abbrev viaR : Caller := fun _ n c => .call n (VG.Impl.ForwardCall.X86_64.leaCall n c)

/-- `P`, with each function called with its address in `r11`, as `viaR` calls it. -/
def Prims.lea (P : Prims) : Prims :=
  { P with
    ntt := VG.Impl.ForwardCall.X86_64.leaCall ("vg_mldsa_ntt" ++ P.nsfx) P.ntt
    rejBounded := VG.Impl.ForwardCall.X86_64.leaCall ("vg_mldsa_rej_bounded_poly" ++ P.bsfx) P.rejBounded
    rowPack := VG.Impl.ForwardCall.X86_64.leaCall ("vg_mldsa_row_pack" ++ P.asfx) P.rowPack
    bitPack := VG.Impl.ForwardCall.X86_64.leaCall ("vg_mldsa_bit_pack" ++ P.asfx) P.bitPack
    rej8 := VG.Impl.ForwardCall.X86_64.leaCall ("vg_mldsa_rej_ntt_poly8" ++ P.sfx) P.rej8
    rej7 := VG.Impl.ForwardCall.X86_64.leaCall ("vg_mldsa_rej_ntt_poly7_absorb" ++ P.sfx) P.rej7
    rej3 := VG.Impl.ForwardCall.X86_64.leaCall ("vg_mldsa_rej_ntt_poly3_absorb" ++ P.sfx) P.rej3
    streams := VG.Impl.ForwardCall.X86_64.leaCall ("vg_mldsa_bounded_streams" ++ P.sfx) P.streams
    dot4 := VG.Impl.ForwardCall.X86_64.leaCall (Sign.dotName 4 ++ P.nsfx) P.dot4
    dot5 := VG.Impl.ForwardCall.X86_64.leaCall (Sign.dotName 5 ++ P.nsfx) P.dot5
    dot7 := VG.Impl.ForwardCall.X86_64.leaCall (Sign.dotName 7 ++ P.nsfx) P.dot7
    invNtt := VG.Impl.ForwardCall.X86_64.leaCall P.invNttName P.invNtt
    absorb := VG.Impl.ForwardCall.X86_64.leaCall ("vg_keccak_absorb_scratch" ++ P.ksfx) P.absorb
    pad := VG.Impl.ForwardCall.X86_64.leaCall ("vg_keccak_pad_scratch" ++ P.ksfx) P.pad
    squeeze := VG.Impl.ForwardCall.X86_64.leaCall ("vg_keccak_squeeze_scratch" ++ P.ksfx) P.squeeze }

/-- `keyGen`, calling those functions through slots. -/
def shared (P : Prims) (p : Params) : Prog isa := keyGen P p slots

/-- A variant's entry: the addresses of its functions in the slots, then the
shared code, called as `n`. -/
def entry (n : String) (P : Prims) (p : Params) : Prog isa :=
  VG.Impl.ForwardCall.X86_64.forwardAt (frame p) 0 (slotNames P p) n (shared P p)

end VG.Impl.MlDsa.X86_64.KeyGen
