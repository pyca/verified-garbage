module

public import VerifiedGarbage.Impl.MlKem.X86_64.Encaps16
public import VerifiedGarbage.Impl.MlKem.X86_64.KpkeKgRows

/-!
# ML-KEM on x86-64: key generation hashing `ek` while it samples `Â`

Key generation with 16-bit polynomials that samples `Â` straight to its place
after the key in `dk` (`Matrix.lean`), computes and encodes a row of
`t̂` to `ek` as soon as `Â` has it, and absorbs `ek`, as it grows, in the
fourth Keccak state of the matrix's samplers (the fragment `b`, an
implementation's `Callee4.batchHM16`, as encapsulation's `sampleH` does).
The pieces, for any parameter set (`KeyGenH16`):

* `nttAt`, `vg_mlkem*_kpke_keygen_ntt`: `ŝ` to `SH`, `ê` to `EH` and
  `ByteEncode₁₂(ŝ)` to `dk`;
* `rowAt i`, `vg_mlkem*_kpke_keygen_row`: row `i` of `t̂`, encoded to `ek`,
  run if every `SampleNTT` so far succeeded;
* `frag f`: the entries `f.e` to `f.e + 2` of `Â`, with `b f.m`, which
  absorbs the `f.m` blocks of `ek` from block `f.d`, which the rows before
  have written (copied to `HB` first);
* `fragCopy f`: the same for the last three entries of `Â`, sampled to
  `scratch` and copied after the key, since a sampler writes 2048 bytes;
* `tail hd`: `ρ` to `ek`, `ek` to `dk`, `H(ek)` from the sponge's state (the
  bytes of `ek` after its first `hd` blocks absorbed, the padding, the
  squeeze) to `dk`, and `z` to `dk`.

ML-KEM-768 (`kemKeyGenH16With`): the prologue, `(ρ, σ) = G(d ‖ k)` and `ρ` to
`SB` (`gRho`); the noise but its first two polynomials; row 0 of `Â` with
the outputs of `PRF₂` for those two (`frag0`); the sponge's state zeroed,
and `nttAt`; then row 0 of `t̂`, row 1 of `Â` with blocks 0 and 1 of `ek`
(bytes 0 to 272), row 1 of `t̂`, row 2 of `Â` with blocks 2 to 4 (to byte
680), row 2 of `t̂` and the tail.

With the functions of eight states (`Callee4.s8`), ML-KEM-768 samples rows 0
and 1 of `Â` and all the noise at once (`six`, `sixThen`), in a layout with room
for two working spaces; then rows 0 and 1 of `t̂`, and row 2 of `Â` with blocks 0
to 2 of `ek` (to byte 408).

ML-KEM-1024 (`kemKeyGenH1024With`): the same prologue; the first eight entries
of `Â`, which are its rows 0 and 1, eight or four at a time (`first8`); the
noise; the sponge's state zeroed, `nttAt`, and rows 0 and 1 of `t̂`; then
entries 8 to 10 with blocks 0 to 2 of `ek` and 11 to 13 with blocks 3 and 4,
row 2 of `t̂`, and entries 13 to 15 (13 again, to the same value) with
blocks 5 to 7 (to byte 1088), row 3 of `t̂` and the tail.

The layout of `scratch` is that of `Kem16`, with the last entries of `Â` at
`oA`, and with `ŝ` and `ê` (`oSH`, `oEH`) after the samplers' working space,
where `PRF₂`'s outputs, read before `ŝ` is written, are too. The K-PKE
functions' working space (`oZ`) is the samplers'.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64

open VG.X86_64

/-- Three entries of `Â`, from entry `e`, sampled while `m` blocks of `ek`,
from block `d`, are absorbed. -/
structure HFrag where
  e : Nat
  m : Nat
  d : Nat

namespace KeyGenH16

variable (K : Kem16)

/-- Entry `e` of `Â`, after the key in `dk`. -/
abbrev kP (e : Nat) : Ptr := (.r13, K.L.dkLen + 512 * e)

/-- `vg_mlkem*_kpke_keygen_ntt(dk, SH, EH, R, Z)`. -/
def nttAt (M : KMul) : Prog isa := K.L.kgNttAt M (.r13, 0) (sc K.oSH) (sc K.oEH) (sc K.oR) (sc K.oZ)

/-- `vg_mlkem*_kpke_keygen_row(ek + 384 i, Â[i], SH, EH + 1024 i, Z)`. -/
def rowAt (M : KMul) (i : Nat) : Prog isa :=
  K.L.kgRowAt M (.r12, 384 * i) (kP K (K.L.k * i)) (sc K.oSH) (sc (K.oEH + 1024 * i)) (sc K.oZ)

/-- Row 0 of `Â`, with the function `p` (an implementation's
`Callee4.batchP16`, named `n`), which samples its three entries and computes
`PRF₂(σ, 0)` and `PRF₂(σ, 1)` (and `PRF₂(σ, 2)`, unused) from `σ`, copied first to the samplers'
working space. -/
def frag0 (n : String) (p : Prog isa) : Prog isa :=
  .seq (copyV (sc (K.oW + Sample4.oPS)) (sc (oG + 32)) 32)
    (.seq (seedAt .ymm 0 0 0) (.seq (seedAt .ymm 1 0 1) (.seq (seedAt .ymm 2 0 2) (.seq (seedAt .ymm 3 1 0)
      (Encaps.samplePAt n p 0 (kP K 0) (sc K.oW))))))

/-- The seed of entry `e + J` of `Â`, to seed `J`. -/
abbrev seedE (e J : Nat) : Prog isa := seedAt .ymm J ((e + J) / K.L.k) ((e + J) % K.L.k)

/-- The blocks of `ek` to `HB`, the seeds of entries `f.e` to `f.e + 3`, and
`b f.m`, which samples the first three to `a` and absorbs the blocks, calling the
shared hash helper for three blocks when available. -/
def fragTo (c : Callee4) (b : Nat → Prog isa) (f : HFrag) (a : Ptr) : Prog isa :=
  .seq (copyV (sc (Encaps16.oHB K)) (.r12, 136 * f.d) (136 * f.m))
    (.seq (seedE K f.e 0) (.seq (seedE K f.e 1) (.seq (seedE K f.e 2) (.seq (seedE K f.e 3)
      (Encaps.sampleHAt (c.hashBlocks b f.m).1 (c.hashBlocks b f.m).2 a (sc K.oW))))))

/-- `fragTo`, to the entries' place after the key. -/
abbrev frag (c : Callee4) (b : Nat → Prog isa) (f : HFrag) : Prog isa := fragTo K c b f (kP K f.e)

/-- `fragTo`, to `scratch`, and the three entries copied to their place after
the key: the last ones of `Â`, where the 2048 bytes a sampler writes don't fit. -/
def fragCopy (c : Callee4) (b : Nat → Prog isa) (f : HFrag) : Prog isa :=
  .seq (fragTo K c b f (sc K.oA)) (copyY (kP K f.e) (sc K.oA) 1536)

/-- `SamplePolyCBD₂(PRF₂(σ, N))` to polynomial `N`, for `N < 2`, from the
output of `frag0`. -/
def cbdP (A : Arith) (N : Nat) : Prog isa :=
  cbd2_16At A (sc (K.oW + Sample4.oPO + 128 * N)) (Top16.rP K N)

/-- `ρ` to `ek`, `ek` to `dk`, `H(ek)` to `dk` from the sponge's state, which
has absorbed `hd` blocks, and the rest of `ek`, with the permutation `kc`,
and `z` to `dk`. -/
def tail (kc : VG.Impl.Sha3.X86_64.Stream.Callee) (hd : Nat) : Prog isa :=
  .seq (copyV (.r12, 384 * K.L.k) (sc oG) 32) (.seq (copyV (.r13, 384 * K.L.k) (.r12, 0) K.L.ekLen)
    (.seq (copyV (sc 0) (sc (Encaps16.oHS K)) 200) (.seq (absAllWith kc 136 [((.r12, 136 * hd), K.L.ekLen - 136 * hd)] 0)
      (.seq (kpadWith kc 136 ((K.L.ekLen - 136 * hd) % 136) 6) (.seq (ksqzWith kc 136 (.r13, 384 * K.L.k + K.L.ekLen) 32)
        (copyV (.r13, 384 * K.L.k + K.L.ekLen + 32) (.r14, 32) 32))))))

/-- ML-KEM-768's row 0, with `PRF₂(σ, 0)` and `PRF₂(σ, 1)` (`frag0`), the sponge's
state zeroed, the noise they give, `nttAt`, and the rows but the last, with the
matrix's fragments `b`, then `fin`, for the last row and what follows. -/
def rowsThen (c : Callee4) (b : Nat → Prog isa) (p : Prog isa) (fin : Prog isa) : Prog isa :=
  .seq (frag0 K c.prfName p) (.seq (.block (Encaps16.hzero K)) (.seq (cbdP K c.arith 0) (.seq (cbdP K c.arith 1) (.seq (nttAt K c.mul)
    (.seq (ifOk (rowAt K c.mul 0)) (.seq (frag K c b ⟨3, 2, 0⟩) (.seq (ifOk (rowAt K c.mul 1)) (.seq (fragCopy K c b ⟨6, 3, 2⟩) fin))))))))

/-- `SamplePolyCBD₂(PRF₂(σ, N))` to polynomial `N`, from the output of the
eight-way squeezes, which the fourth state of the first group (`N < 3`) or of
the second has in its buffer. -/
def cbd8 (A : Arith) (N : Nat) : Prog isa :=
  cbd2_16At A (sc (K.oW + 8192 * (N / 3) + (Sample4.oBuf + 504 * 3 + 168 * (N % 3)))) (Top16.rP K N)

/-- Rows 0 and 1 of ML-KEM-768's `Â` and the noise with eight Keccak states: the
seeds (of which entry 3's is also the fourth of the first group), the squeezes of
their six entries and of `PRF₂(σ, 0)` to `PRF₂(σ, 5)`, the polynomials sampled
from those, before the working space they are in is used again, and the entries. -/
def six (A : Arith) (c : Bool) : Prog isa :=
  .seq (seqR (fun k => seedAt .ymm k (k / 3) (k % 3)) 0 8)
    (.seq (start16 0 (kP K 0) K.oW) (.seq (start16 102 (kP K 3) (K.oW + 8192)) (.seq (squeezeP16 K.oW (oG + 32))
      (.seq (seqR (cbd8 K A) 0 6) (.seq (fin3At 0 (kP K 0) K.oW c) (fin3At 102 (kP K 3) (K.oW + 8192) c))))))

/-- ML-KEM-768's matrix and noise with eight Keccak states (`six`), the sponge's
state zeroed, `nttAt`, rows 0 and 1 of `t̂`, and the last three entries of `Â` with
the matrix's fragments `b`, then `fin`, for the last row and what follows. -/
def sixThen (c : Callee4) (b : Nat → Prog isa) (fin : Prog isa) : Prog isa :=
  .seq (six K c.arith c.cmp) (.seq (.block (Encaps16.hzero K)) (.seq (nttAt K c.mul) (.seq (ifOk (rowAt K c.mul 0))
    (.seq (ifOk (rowAt K c.mul 1)) (.seq (fragCopy K c b ⟨6, 3, 0⟩) fin)))))

/-- The first eight entries of `Â`, with the samplers `p` (an implementation's
`Callee4.s16`), or, with `s8`, all at once. -/
def first8 (s8 : Bool) (p : String × Prog isa) (cm : Bool) : Prog isa :=
  if s8 = true then oct16 4 0 (kP K 0) K.oW cm
  else .seq (quad16 p K.L.k 0 (kP K 0) (sc K.oW)) (quad16 p K.L.k 4 (kP K 4) (sc K.oW))

/-- ML-KEM-1024's rows of `t̂`, once `Â` has its first two rows and the noise
is sampled, but the last, with the other entries of `Â`, then `fin`, for the
last row and what follows. -/
def rows4Then (c : Callee4) (b : Nat → Prog isa) (fin : Prog isa) : Prog isa :=
  .seq (.block (Encaps16.hzero K)) (.seq (nttAt K c.mul) (.seq (ifOk (rowAt K c.mul 0)) (.seq (ifOk (rowAt K c.mul 1))
    (.seq (frag K c b ⟨8, 3, 0⟩) (.seq (frag K c b ⟨11, 2, 3⟩) (.seq (ifOk (rowAt K c.mul 2)) (.seq (fragCopy K c b ⟨13, 3, 5⟩) fin)))))))

end KeyGenH16

open KeyGen KeyGenH16 in
/-- ML-KEM-768's key generation with 16-bit polynomials, hashing `ek` with
the matrix's fragments `b` and computing two outputs of `PRF₂` with `p`,
of the implementation `c`: `PRF₂(σ, 2)` to `PRF₂(σ, 5)` and their
polynomials first (`c.prfs`, four at a time), then the rows, with `fin`
for the last one and what follows. -/
def kemKeyGenH16With (K : Kem16) (c : Callee4) (b : Nat → Prog isa) (p : Prog isa) (fin : Prog isa) : Prog isa :=
  .seq (.block pro) (.seq (gRho K.L c.keccak) (.seq (c.prfs 2 4 (K.oPR + 256) (K.oW / 32))
    (.seq (seqR (Top16.cbdN K c.arith) 2 4) (.seq (rowsThen K c b p fin) (.block topEpi)))))

open KeyGen KeyGenH16 in
/-- `kemKeyGenH16With` with eight Keccak states (`sixThen`). -/
def kemKeyGenH8With (K : Kem16) (c : Callee4) (b : Nat → Prog isa) (fin : Prog isa) : Prog isa :=
  .seq (.block pro) (.seq (gRho K.L c.keccak) (.seq (sixThen K c b fin) (.block topEpi)))

open KeyGen KeyGenH16 in
/-- ML-KEM-1024's key generation with 16-bit polynomials, hashing `ek` with
the matrix's fragments `b`, of the implementation `c` with the samplers `p`,
with `fin` for the last row and what follows. -/
def kemKeyGenH1024With (K : Kem16) (c : Callee4) (p : String × Prog isa) (b : Nat → Prog isa) (fin : Prog isa) : Prog isa :=
  .seq (.block pro) (.seq (gRho K.L c.keccak) (.seq (first8 K c.s8 p c.cmp)
    (.seq (c.prfs 0 8 K.oPR (K.oW / 32)) (.seq (seqR (Top16.cbdN K c.arith) 0 8)
      (.seq (rows4Then K c b fin) (.block topEpi))))))

/-- `vg_mlkem768_keygen`. -/
abbrev keyGen (c : Callee4) : Prog isa := kemKeyGenSel kem768w c

end VG.Impl.MlKem.X86_64
