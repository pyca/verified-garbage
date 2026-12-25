module

public import VerifiedGarbage.Impl.MlKem.AArch64.Kem16

/-! # ML-KEM with the noise's PRF outputs in the matrix's idle Keccak lanes

The 16-bit encapsulation and `Kem16.decaps`, with the outputs of `PRF₂` (the noise
of the encryption) computed in Keccak states the matrix leaves idle, rather than
in permutations of their own after it:

* the third state of the `vg_keccak_f1600_x3` calls of the pairs after
  those hashing `ek` (`z ‖ c`): each main squeeze computes `PRF₂(r, N)` from a
  fresh third state (`slotPrf`), and copies its first 128 bytes to buffer `N`;
* the second state of the singleton (`lastP`), which `Paired.lastSample`
  spends on the same stream as the first: each of its three main squeezes
  computes `PRF₂(r, N)` there (`reinitB`), whose 168-byte squeeze lands in
  buffer `N`.

`r` must be known before these pairs: encapsulation computes `G(m ‖ H(ek))`
in an idle state too, right after the pairs hashing `ek` (`matrixG`),
decapsulation before the matrix. The buffers (`bufOff`), 168 bytes apart, are from `TP` on,
which nothing uses until the rows of `u`. After the matrix, `noiseP` samples
`SamplePolyCBD₂` of each buffer into its polynomial (and transforms `ŷ`), and
`PRF₂` with its own permutation computes the outputs no lane took; `v` takes
`e₂` from `EP` when a lane computed it.

Key generation (`keyGen`) computes `PRF₂(σ, N)` for the first six noise
polynomials the same way, in the third state of the matrix's first two pairs,
which absorb no block of `ek` (`Kem16.hashedBy`): its noise (`kgPre`) then
runs after them, from their buffers in `KG.TP`, before the first row of `t̂`.
Where the matrix is odd (ML-KEM-768), the second pair's third state squeezes
the final entry's stream instead (`kgPairXof`).
-/

@[expose] public section
namespace VG.Impl.MlKem.AArch64.Kem16P
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM
open VG.Impl.MlKem.AArch64.Kem16
open VG.Impl.MlKem.AArch64.Noise (noiseOff)
open VG.Impl.MlKem.AArch64.Ntt16.Readonly (nttAtWithW nttInvAtWithW)

/-- The number of PRF outputs the encryption needs: `ŷ`, `e₁` and `e₂`. -/
def prfs (L : KemLay) : Nat := 2 * L.k + 1

/-- The pairs of the matrix. -/
def pairs (L : KemLay) : Nat := L.k * L.k / 2

/-- Whether the matrix ends with a singleton. -/
def single (L : KemLay) : Bool := L.k * L.k % 2 = 1

/-- The PRF outputs the first `j` pairs after those hashing the message compute, if the
encryption needs as many: three each, or, where there is no singleton, two and three in turn,
so that encapsulation's first pair has a lane left for `G` (`pairG`) and its other pairs are
decapsulation's too. -/
def prfStart (L : KemLay) (j : Nat) : Nat := if single L then 3 * j else 5 * j / 2

/-- The PRF outputs the idle lanes compute: those of the pairs after the first
`hp` (`prfStart`), and three in the singleton, at most `prfs`. -/
def placed (L : KemLay) (hp : Nat) : Nat :=
  min (prfs L) (prfStart L (pairs L - hp) + if single L then 3 else 0)

/-- Buffer `N`: 168 bytes from `bt` on (`TP` here, `KG.TP` in key generation). -/
def bufOff (bt N : Nat) : Nat := bt + 168 * N

/-- Where `CBD(PRF₂(r, N))` goes: `ŷ[N]`, `e₁[N - k]`, or `e₂` at `EP`. -/
def target (L : KemLay) (N : Nat) : Nat :=
  if N < L.k then yOff L N else if N < 2 * L.k then noiseOff L (N - L.k) else EP L

/-! ## A PRF in the third state -/

/-- Word `k` of `PRF₂(r, N)`'s padded block (`Noise.seedState`) to `dst + off k`,
through `x9`: word `k` of `r` from `rb + sd`, `N` and the suffix `0x1f` by `w4`, the
final bit `0x80` of byte 135, or zero. -/
def prfWordBy (rb : Reg) (sd : Nat) (w4 : Instr) (dst : Reg) (off : Nat → Nat) (k : Nat) : List Instr :=
  if k < 4 then [.ldr .x .x9 rb (sd + 8 * k), .str .x .x9 dst (off k)]
  else if k = 4 then [w4, .str .x .x9 dst (off k)]
  else if k = 16 then [.movz .x .x9 0x8000 3, .str .x .x9 dst (off k)]
  else [.movz .x .x9 0 0, .str .x .x9 dst (off k)]

/-- `prfWordBy` with `r` at `x27 + sd` (`RB` here, `σ` at `KG.SG` in key generation) and `N`
an immediate. -/
def prfWord (sd : Nat) (dst : Reg) (off : Nat → Nat) (N k : Nat) : List Instr :=
  prfWordBy .x27 sd (.movz .x .x9 (BitVec.ofNat 16 (N + 0x1f00)) 0) dst off k

/-- The 25 words of `PRF₂(r, N)`'s padded block to `dst + off 0`, …. -/
def prfWords (sd : Nat) (dst : Reg) (off : Nat → Nat) (N : Nat) : List Instr :=
  (List.range 25).flatMap (prfWord sd dst off N)

/-- `PRF₂(r, N)`'s padded block into the third state at `ST`, `r` at `x1` and `N` and its
suffix in `x2`. -/
def prfBlock : List Instr :=
  (List.range 25).flatMap (prfWordBy .x1 0 (mov .x9 .x2) .x27 (fun k => KEM.ST + 8 * k))

/-- The call of `prfBlock`, one function for all PRF slots. -/
def prfBlockCall (sd N : Nat) : Prog isa :=
  .seq (.block (ptrTo .x1 .x27 sd ++ [.movz .x .x2 (BitVec.ofNat 16 (N + 0x1f00)) 0]))
    (Paired.linked "vg_mlkem_prf_block" (.block prfBlock))

/-- The first 128 bytes of the third state to the buffer at `x2`. -/
def prfOut : List Instr :=
  (List.range 16).flatMap fun k => [.ldr .x .x9 .x27 (KEM.ST + 8 * k), .str .x .x9 .x2 (8 * k)]

/-- The call of `prfOut` for buffer `N`, one function for all PRF slots. -/
def prfOutCall (bt N : Nat) : Prog isa :=
  .seq (.block (ptrTo .x2 .x27 (bufOff bt N))) (Paired.linked "vg_mlkem_prf_out" (.block prfOut))

/-- A main squeeze computing `PRF₂(r, N)` in the third state. -/
def slotPrf (sha3 : Sha3.AArch64.PairKernel) (sd bt N : Nat) (via : Bool := false) : Prog isa :=
  .seq (prfBlockCall sd N) (.seq (Hybrid.x3call (via := via) sha3) (.seq Paired.squeezeTailCall (prfOutCall bt N)))

/-- Main squeeze `k` of a pair whose first `m` squeezes compute `PRF₂(r, N₀)`, …. -/
def stepP (sha3 : Sha3.AArch64.PairKernel) (sd bt N₀ m k : Nat) (via : Bool := false) : Prog isa :=
  if k < m then slotPrf (via := via) sha3 sd bt (N₀ + k) else Hybrid.plainStep (via := via) sha3

/-- A pair (`Paired.pair`, its seed at `sb`, its working space at `ss` and its
entries at `off`) whose first `m` main squeezes compute `PRF₂(r, N₀)`, …. -/
def pairP (sha3 : Sha3.AArch64.PairKernel) (sb ss off sd bt : Nat) (L : KemLay) (a N₀ m : Nat) (via : Bool := false) : Prog isa :=
  seqs [Paired.initCall sb ss a (a+1) L.k,
    .seq (stepP (via := via) sha3 sd bt N₀ m 0) (.seq (stepP (via := via) sha3 sd bt N₀ m 1) (stepP (via := via) sha3 sd bt N₀ m 2)),
    Paired.rejectBoth (off+544*a) (off+544*(a+1)),
    .ite (.zero .x .x6) (Paired.extraPairCall (via := via) sha3) (.block []),
    .block ((Paired.saved.zipIdx.reverse.map fun (r,i) => .ldr .x r .x19 (1800+8*i)))]

/-- A pair of the matrix, entries `a` and `a + 1`, with the main squeezes `sq 0`, `sq 1` and `sq 2`. -/
def pairOf (sha3 : Sha3.AArch64.PairKernel) (sb ss off : Nat) (L : KemLay) (a : Nat) (sq : Nat → Prog isa)
    (via : Bool := false) : Prog isa :=
  seqs [Paired.initCall sb ss a (a + 1) L.k,
    .seq (sq 0) (.seq (sq 1) (sq 2)),
    Paired.rejectBoth (off + 544 * a) (off + 544 * (a + 1)),
    .ite (.zero .x .x6) (Paired.extraPairCall (via := via) sha3) (.block []),
    .block (Paired.saved.zipIdx.reverse.map fun (r, i) => .ldr .x r .x19 (1800 + 8 * i))]

/-- Share a PRF pair across the hash variants and the encapsulation and
decapsulation entry points. `pairP` already saves and restores its link
register, so this call needs no additional frame. Its name includes every
parameter that determines its code (only `k` of `L` is used by `pairP`). -/
def pairPCall (sha3 : Sha3.AArch64.PairKernel) (sb ss off sd bt : Nat) (L : KemLay) (a N₀ m : Nat) (via : Bool := false) : Prog isa :=
  .call (s!"vg_mlkem{256 * L.k}_pair_prf_{sb}_{ss}_{off}_{sd}_{bt}_{a}_{N₀}_{m}")
    (pairP (via := via) sha3 sb ss off sd bt L a N₀ m)

/-! ## PRFs in the singleton's second state -/

/-- The second state of the pair at `x19` set to `PRF₂(r, N)`'s padded block. -/
def reinitB (sd N : Nat) : List Instr := prfWords sd .x19 (fun w => 8 + 16 * w) N

/-- A main squeeze of the singleton, whose second state computes `PRF₂(r, N)`
into the buffer at `x21`. -/
def stepB (sha3 : Sha3.AArch64.PairKernel) (sd N : Nat) (via : Bool := false) : Prog isa := .seq (.block (reinitB sd N)) (Hybrid.plainStep (via := via) sha3)

/-- The singleton (`Paired.lastSample`), its second state computing
`PRF₂(r, N₀)`, `PRF₂(r, N₀ + 1)` and `PRF₂(r, N₀ + 2)` into buffers `N₀`, …. -/
def lastP (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (N₀ : Nat) (via : Bool := false) : Prog isa :=
  let a := L.k*L.k-1
  seqs [.block (Paired.init SB SS a a L.k ++ ptrTo .x21 .x27 (bufOff (TP L) N₀)),
    .seq (stepB (via := via) sha3 RB N₀) (.seq (stepB (via := via) sha3 RB (N₀ + 1)) (stepB (via := via) sha3 RB (N₀ + 2))),
    .block Rej8.rejConsts,
    Paired.reject 400 (AH+544*a) .x22,
    .ite (.zero .x .x22) (Paired.fullSample (via := via) sha3 L false (L.k*L.k-1)) (.block []),
    .block (Paired.saved.zipIdx.reverse.map fun (r,i) => .ldr .x r .x19 (1800+8*i))]

/-- Share the singleton across the hash variants and the encapsulation and
decapsulation entry points, as `pairPCall` the pairs: `lastP` saves and
restores its link register. -/
def lastPCall (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (N₀ : Nat) (via : Bool := false) : Prog isa :=
  .call (s!"vg_mlkem{256 * L.k}_last_prf_{N₀}") (lastP (via := via) sha3 L N₀)

/-- The same, for a pair that computes no PRF output. -/
def plainPairCall (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (a : Nat) (via : Bool := false) : Prog isa :=
  .call (s!"vg_mlkem{256 * L.k}_pair_{a}") (Paired.pair (via := via) sha3 L false a)

/-! ## The matrix -/

/-- The PRF outputs pair `hp + j` computes, after the first `hp`. -/
def pairCount (L : KemLay) (hp j : Nat) : Nat := min (prfStart L (j + 1) - prfStart L j) (placed L hp - prfStart L j)

/-- Pair `hp + j` of the matrix, computing PRF outputs from `prfStart L j` on. -/
def prfPair (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (hp j : Nat) (via : Bool := false) : Prog isa :=
  if pairCount L hp j = 0 then plainPairCall (via := via) sha3 L (2 * (hp + j))
  else pairPCall (via := via) sha3 SB SS AH RB (TP L) L (2 * (hp + j)) (prfStart L j) (pairCount L hp j)

/-- The matrix: the first `hp` pairs hash the message `S` (`Hybrid.pair3`),
then `between` (which computes `r`), then pairs and the singleton compute the
first `placed` PRF outputs. -/
def matrixP (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (S : Hybrid.HSrc) (between : Prog isa) (via : Bool := false) : Prog isa :=
  let hp := Hybrid.hashPairs S
  seqs (((List.range (pairs L)).filter (· < hp)).map (fun i => Hybrid.pair3 (via := via) sha3 L S (2*i) i) ++
    [between] ++
    (List.range (pairs L - hp)).map (prfPair (via := via) sha3 L hp) ++
    (if single L then
      [if placed L hp ≥ prfStart L (pairs L - hp) + 3 then lastPCall (via := via) sha3 L (prfStart L (pairs L - hp)) else Paired.lastSample (via := via) sha3 L false]
      else []))

/-! ## `G` in the singleton's second state

When the matrix has a singleton, encapsulation computes `G(m ‖ H(ek))` in the
second state of the singleton's first main squeeze, right after the pairs
hashing `ek` (`lastG`), rather than with a permutation of its own between
them: the singleton samples the entry after theirs in its first state, and its
two other main squeezes compute four PRF outputs, two in its second state and
two in its third. -/

/-- Word `k` of `G(m ‖ H(ek))`'s padded block (rate 72, suffix `0x06`) into the
second state of the pair at `x19`, through `x9`: `m` from `MB`, `H(ek)` from
`HB`, the suffix and the final bit `0x80` of byte 71, or zero. -/
def gWord (k : Nat) : List Instr :=
  if k < 4 then [.ldr .x .x9 .x27 (MB + 8 * k), .str .x .x9 .x19 (8 + 16 * k)]
  else if k < 8 then [.ldr .x .x9 .x27 (HB + 8 * (k - 4)), .str .x .x9 .x19 (8 + 16 * k)]
  else if k = 8 then [.movz .x .x9 6 0, .movk .x .x9 0x8000 3, .str .x .x9 .x19 (8 + 16 * k)]
  else [.movz .x .x9 0 0, .str .x .x9 .x19 (8 + 16 * k)]

/-- `H(ek)`, the first 32 bytes of the third state, into `HB`, then the second
state of the pair set to `G(m ‖ H(ek))`'s padded block. -/
def gBlock : List Instr := copy32 .x27 KEM.ST .x27 HB ++ (List.range 25).flatMap gWord

/-- `G`'s output, the first 64 bytes of the second state as the squeeze left
them in its stream buffer (`x19 + 904`): the key to `x26` and `r` to `RB`. -/
def gOut : List Instr := copy32 .x19 904 .x26 0 ++ copy32 .x19 936 .x27 RB

/-- The singleton's first main squeeze, `G` in its second state: the pair's
two-state permutation. -/
def stepG (sha3 : Sha3.AArch64.PairKernel) (via : Bool := false) : Prog isa :=
  .seq (.block gBlock) (.seq (Hybrid.plainStep (via := via) sha3) (.block gOut))

/-- A main squeeze of the singleton computing `PRF₂(r, N)` in its third state
and `PRF₂(r, N')` in its second, into the buffer at `x21`. -/
def stepBX (sha3 : Sha3.AArch64.PairKernel) (sd bt N N' : Nat) (via : Bool := false) : Prog isa :=
  .seq (.block (reinitB sd N')) (slotPrf (via := via) sha3 sd bt N)

/-- The singleton sampling entry `a` with `G` in its first main squeeze
(`stepG`), then `PRF₂(r, N₀)` and `PRF₂(r, N₀ + 1)` in its third state and
`PRF₂(r, N₀ + 2)` and `PRF₂(r, N₀ + 3)` in its second. -/
def lastG (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (a N₀ : Nat) (via : Bool := false) : Prog isa :=
  seqs [.block (Paired.init SB SS a a L.k), stepG (via := via) sha3,
    .seq (.block (ptrTo .x21 .x27 (bufOff (TP L) (N₀ + 2))))
      (.seq (stepBX (via := via) sha3 RB (TP L) N₀ (N₀ + 2)) (stepBX (via := via) sha3 RB (TP L) (N₀ + 1) (N₀ + 3))),
    .block Rej8.rejConsts,
    Paired.reject 400 (AH+544*a) .x22,
    .ite (.zero .x .x22) (Paired.fullSample (via := via) sha3 L false a) (.block []),
    .block (Paired.saved.zipIdx.reverse.map fun (r,i) => .ldr .x r .x19 (1800+8*i))]

/-- `lastG` as a function of its own: it saves and restores its link register. -/
def lastGCall (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (a N₀ : Nat) (via : Bool := false) : Prog isa :=
  .call (s!"vg_mlkem{256 * L.k}_last_g_{a}_{N₀}") (lastG (via := via) sha3 L a N₀)

/-! ## `G` in a pair's third state

When the matrix has no singleton, the first pair after those hashing `ek`
computes `G(m ‖ H(ek))` in the third state of its first main squeeze, where
those pairs left `H(ek)`, and a PRF output in each of its two others. -/

/-- `G(m ‖ H(ek))`'s padded block (rate 72, suffix `0x06`) into the third state, whose
first 32 bytes are `H(ek)`, `m` at `MB`. -/
def gBlock3 : List Instr :=
  copy32 .x27 KEM.ST .x27 (KEM.ST + 32) ++ copy32 .x27 MB .x27 KEM.ST ++
    ([.movz .x .x9 6 0, .movk .x .x9 0x8000 3, .str .x .x9 .x27 (KEM.ST + 64), .movz .x .x9 0 0] : List Instr) ++
    (List.range 16).flatMap fun k => [.str .x .x9 .x27 (KEM.ST + (72 + 8 * k))]

/-- `G`'s output, the first 64 bytes of the third state: the key to `x26` and `r` to `RB`. -/
def gOut3 : List Instr := copy32 .x27 KEM.ST .x26 0 ++ copy32 .x27 (KEM.ST + 32) .x27 RB

/-- A main squeeze computing `G` in the third state. -/
def slotG (sha3 : Sha3.AArch64.PairKernel) (via : Bool := false) : Prog isa :=
  .seq (.block gBlock3) (.seq (Hybrid.x3call (via := via) sha3) (.seq Paired.squeezeTailCall (.block gOut3)))

/-- The pair of entries `a` and `a + 1` computing `G`, `PRF₂(r, 0)` and `PRF₂(r, 1)`. -/
def pairG (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (a : Nat) (via : Bool := false) : Prog isa :=
  pairOf (via := via) sha3 SB SS AH L a fun b =>
    if b = 0 then slotG (via := via) sha3 else slotPrf (via := via) sha3 RB (TP L) (b - 1)

/-- `pairG` as a function of its own: it saves and restores its link register. -/
def pairGCall (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (a : Nat) (via : Bool := false) : Prog isa :=
  .call (s!"vg_mlkem{256 * L.k}_pair_g_{a}") (pairG (via := via) sha3 L a)

/-- The PRF outputs the matrix computes with `G` in it: four in the singleton
and three per pair after it, at most `prfs`, or as many as without `G`. -/
def placedG (L : KemLay) (hp : Nat) : Nat :=
  if single L then min (prfs L) (4 + 3 * (pairs L - hp)) else placed L hp

/-- The PRF outputs pair `hp + j` computes after the singleton. -/
def pairCountG (L : KemLay) (hp j : Nat) : Nat := min 3 (placedG L hp - (4 + 3 * j))

/-- The matrix with `G` in it: the first `hp` pairs hash `ek` (`Hybrid.pair3`);
then the singleton samples entry `2 hp` and computes `G` and the first four PRF
outputs (`lastG`), or, where there is none, the next pair computes `G` and the
first two (`pairG`); and the pairs of the entries after it compute the rest. -/
def matrixG (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (S : Hybrid.HSrc) (via : Bool := false) : Prog isa :=
  let hp := Hybrid.hashPairs S
  seqs ((List.range hp).map (fun i => Hybrid.pair3 (via := via) sha3 L S (2*i) i) ++
    if single L then
      lastGCall (via := via) sha3 L (2 * hp) 0 :: (List.range (pairs L - hp)).map (fun j =>
        if pairCountG L hp j = 0 then plainPairCall (via := via) sha3 L (2 * (hp + j) + 1)
        else pairPCall (via := via) sha3 SB SS AH RB (TP L) L (2 * (hp + j) + 1) (4 + 3 * j) (pairCountG L hp j))
    else
      pairGCall (via := via) sha3 L (2 * hp) :: (List.range (pairs L - hp - 1)).map
        fun j => prfPair (via := via) sha3 L hp (j + 1))

/-! ## The noise and the encryption -/

/-- `SamplePolyCBD₂` of buffer `N` into its polynomial, transformed for `ŷ`. -/
def outBuf (L : KemLay) (N : Nat) : Prog isa :=
  seqs [.block (ptrTo .x0 .x27 (bufOff (TP L) N) ++ ptrTo .x1 .x27 (target L N)), Noise.cbdCall,
    if N < L.k then nttAtWithW (target L N) NS else .block []]

/-- The noise, the first `n ≥ 2k` PRF outputs in their buffers. -/
def noiseP (L : KemLay) (n : Nat) : Prog isa := seqs ((List.range (min n (prfs L))).map (outBuf L))

/-- `e₂` at `EP`, by `PRF₂` with its own permutation, if it is not one of the first `n` PRF outputs. -/
def e2P (prf : Nat → Nat → Prog isa) (L : KemLay) (n : Nat) : Prog isa :=
  if prfs L ≤ n then .block [] else prf (2 * L.k) (EP L)

/-- `v = NTT⁻¹(t̂ ∘ ŷ) + e₂ + Decompress₁(m)`, compressed and encoded, with `t̂` decoded
from the key into the first row of the matrix and `e₂` at `EP`. -/
def vRestP (L : KemLay) (ek : Reg) (eo : Nat) (m : Reg) (mo : Nat) (ct : Reg) (co : Nat) : Prog isa :=
  seqs (((List.range L.k).map fun j => dec12WAt ek (eo + 384 * j) (aOff L 0 j)) ++
    [DotW.rowDot .x27 .x27 .x27 (TP L) (aOff L 0 0) (yOff L 0) L.k 544 544
      ((List.range L.k).map fun j => (aOff L 0 j, yOff L j)),
    nttInvAtWithW (TP L) NS, addWAt (TP L) (EP L), ddWAt m mo 1 (EP L),
    addCeAt (TP L) (EP L) L.dv ct (co + 32 * L.du * L.k)])

/-- The noise, `u` and `v`, the first `n` PRF outputs in their buffers (and `e₂` at `EP` if it
is not one of them), `ek` at `x19`, the ciphertext at `x24` and `Â` at `M`. -/
def encryptRestP (L : KemLay) (n : Nat) (M : MatAt := .scratch) : Prog isa :=
  .seq (noiseP L n) (seqs (((List.range L.k).map (uRow L M .x24 0)) ++ [vRestP L .x19 0 .x27 MB .x24 0]))

/-- Where `encryptRestBody` saves its registers: past those `kemPrologue` saves. -/
def restSave (L : KemLay) : Nat := SV L + 48

/-- The registers `encryptRestBody` saves. -/
def restOwn : List Reg := [.x30, .x24, .x19]

/-- `encryptRestP`, `ek` at `x0` and the ciphertext at `x1`, keeping `restOwn`. -/
def encryptRestBody (L : KemLay) (n : Nat) (M : MatAt := .scratch) : Prog isa :=
  .seq (.block (((List.range 3).map fun k => .str .x (restOwn.getD k .x0) .x27 (restSave L + 8 * k)) ++
      ([mov .x19 .x0, mov .x24 .x1] : List Instr)))
    (.seq (encryptRestP L n M)
      (.block ((List.range 3).map fun k => .ldr .x (restOwn.getD k .x0) .x27 (restSave L + 8 * k))))

/-- The encryption after the matrix: `e₂` if the matrix did not compute it (`e2P`, outside the
shared function, as it calls a Keccak backend's permutation), then one function for the
encapsulation and the decapsulation, whose name includes every parameter that determines its code. -/
def encryptRestCall (prf : Nat → Nat → Prog isa) (L : KemLay) (n : Nat) (ek : Reg) (eo : Nat) (ct : Reg)
    (co : Nat) (M : MatAt := .scratch) (ctLd : Bool := false) : Prog isa :=
  .seq (e2P prf L n) (if ctLd then
    .seq (.block [.ldr .x .x1 ct co]) (.seq (.block (ptrTo .x0 ek eo))
      (.call (s!"vg_mlkem{256 * L.k}_enc_rest{M.tag}_{n}") (encryptRestBody L n M)))
  else .seq (.block (ptrTo .x0 ek eo ++ ptrTo .x1 ct co))
    (.call (s!"vg_mlkem{256 * L.k}_enc_rest{M.tag}_{n}") (encryptRestBody L n M)))

/-! ## Encapsulation and decapsulation -/

/-- The encapsulation: the matrix, whose pairs and singleton hash `ek` and
compute `G` and PRF outputs (`matrixG`), then the noise, `u`, `v` and the
epilogue. -/
def encapsG (sha3 : Sha3.AArch64.PairKernel) (prf : Nat → Nat → Prog isa) (L : KemLay) (via : Bool := false) : Prog isa :=
  .seq (Hybrid.startH L) (.seq (matrixG (via := via) sha3 L (Hybrid.ekSrc L))
    (.seq (encryptRestCall prf L (placedG L (Hybrid.hashPairs (Hybrid.ekSrc L))) .x25 0 .x27 (KEM.A2 L) (ctLd := true))
      (.block L.kemEpilogue)))

/-- `vg_mlkem<n>_encaps_h`: `encapsG` after `hArgs`, which ignores `h` (`H(ek)` is hashed in the pairs
that sample the matrix). -/
def encapsHG (sha3 : Sha3.AArch64.PairKernel) (prf : Nat → Nat → Prog isa) (L : KemLay) (via : Bool := false) : Prog isa :=
  .seq (.block hArgs) (encapsG (via := via) sha3 prf L)

/-- Decapsulation after the matrix: re-encryption from the first `n` PRF
outputs in their buffers, and the selection (`Kem16.deRest`). -/
def deRestP (prf : Nat → Nat → Prog isa) (L : KemLay) (n : Nat) (M : MatAt := .scratch) : Prog isa :=
  seqs [encryptRestCall prf L n .x25 (384 * L.k) .x27 (CB L) M, L.deCmp, keyTo14 L, .block (deSel ++ L.kemEpilogue)]

/-- The decapsulation: `m'`, `G` and `z ‖ c` to `scratch`, the pairs hashing
`z ‖ c`, `J(z ‖ c)` to `JB` (`Kem16.tailJ`), the pairs and singleton computing
PRF outputs, then the re-encryption and the selection. -/
def decaps (sha3 : Sha3.AArch64.PairKernel) (hash : FixedHashCallers.HashFn) (prf : Nat → Nat → Prog isa) (L : KemLay) (via : Bool := false) : Prog isa :=
  .seq (FixedHashDecaps.deStartUsing hash L) (.seq (.block (startJ L))
    (.seq (matrixP (via := via) sha3 L (jSrc L) (.block tailJ)) (deRestP prf L (placed L (Hybrid.hashPairs (jSrc L))))))

/-! ## Key generation -/

/-- Where `CBD(PRF₂(σ, N))` goes in key generation: `ŝ[N]` or `e[N - k]`. -/
def kgTarget (L : KemLay) (N : Nat) : Nat := if N < L.k then KG.sOff L N else noiseOff L (N - L.k)

/-- `SamplePolyCBD₂` of buffer `N` (from `KG.TP`) into its polynomial, transformed. -/
def kgOut (L : KemLay) (N : Nat) : Prog isa :=
  seqs [.block (ptrTo .x0 .x27 (bufOff (KG.TP L) N) ++ ptrTo .x1 .x27 (kgTarget L N)), Noise.cbdCall,
    nttAtWithW (kgTarget L N) KG.NS]

/-- Pair `p` of key generation's matrix (`Kem16.kgPair`, which absorbs no block of
`ek` for `p < 2`), its main squeezes computing `PRF₂(σ, 3p)`, `PRF₂(σ, 3p + 1)`
and `PRF₂(σ, 3p + 2)` instead. -/
def kgPairP (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (p : Nat) (via : Bool := false) : Prog isa :=
  pairP (via := via) sha3 KG.SB KG.SS KG.AH KG.SG (KG.TP L) L (2 * p) (3 * p) 3

/-! ### An odd matrix (ML-KEM-768)

The final entry of an odd matrix has no partner. Its three SHAKE128 blocks are
squeezed in the third state of the second pair (`kgPairXof`), straight into its
polynomial's place in `scratch`, and sampled from there at its turn (`kgLast`).
The PRF outputs that pair would compute are the paired `PRF₂`'s, but `e[2]`'s,
which is the third pair's (`kgPairMix`), before it absorbs the first two
blocks of `ek`. -/

/-- The final entry of the matrix. -/
def lastIdx (L : KemLay) : Nat := L.k * L.k - 1

/-- Word `w` of the padded block of `SHAKE128(ρ ‖ j ‖ i)`, for entry `a = k i + j`, into the
third state at `KG.ST`, through `x9`. -/
def xofWord (k a w : Nat) : List Instr :=
  (if w < 4 then [.ldr .x .x9 .x27 (KG.SB + 8 * w)]
    else if w = 4 then [.movz .x .x9 (BitVec.ofNat 16 (a % k + 256 * (a / k))) 0, .movk .x .x9 31 1]
    else if w = 20 then [.movz .x .x9 0x8000 3]
    else [.movz .x .x9 0 0]) ++ [.str .x .x9 .x27 (KG.ST + 8 * w)]

/-- The first 21 words of the third state to `x2`. -/
def xofOut : List Instr :=
  (List.range 21).flatMap fun w => [.ldr .x .x9 .x27 (KG.ST + 8 * w), .str .x .x9 .x2 (8 * w)]

/-- A main squeeze that also squeezes block `b` of the final entry's stream, in the third state,
into the final entry's place. -/
def slotXof (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (b : Nat) (via : Bool := false) : Prog isa :=
  .seq (Hybrid.x3call (via := via) sha3) (.seq Paired.squeezeTailCall
    (.seq (.block (ptrTo .x2 .x27 (KG.AH + 544 * lastIdx L + 168 * b)))
      (Paired.linked "vg_mlkem_xof_out" (.block xofOut))))

/-- The second pair of an odd matrix, squeezing the final entry's three blocks too. -/
def kgPairXof (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (via : Bool := false) : Prog isa :=
  pairOf (via := via) sha3 KG.SB KG.SS KG.AH L 2 fun b =>
    if b = 0 then .seq (.block ((List.range 25).flatMap (xofWord L.k (lastIdx L)))) (slotXof (via := via) sha3 L 0)
    else slotXof (via := via) sha3 L b

/-- The third pair of an odd matrix: `PRF₂(σ, 5)`, then the first two blocks of `ek`. -/
def kgPairMix (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (via : Bool := false) : Prog isa :=
  pairOf (via := via) sha3 KG.SB KG.SS KG.AH L 4 fun b =>
    if b = 0 then slotPrf (via := via) sha3 KG.SG (KG.TP L) 5
    else if b = 1 then .seq (.block (zeroState .x27 KG.ST)) (Hybrid.step3 (via := via) sha3 (kgSrc L) 0)
    else Hybrid.step3 (via := via) sha3 (kgSrc L) 1

/-- 512 bytes, the final entry's three blocks and 8 more, from `x2` to `x19 + 400`. -/
def lastCopy : List Instr :=
  (List.range 32).flatMap fun i => [.ldrq .v0 .x2 (16 * i), .strq .v0 .x19 (400 + 16 * i)]

/-- The final entry, sampled from its three blocks, which `kgPairXof` left in its place. -/
def kgLast (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (via : Bool := false) : Prog isa :=
  seqs [.block (ptrTo .x2 .x27 KG.SS ++ (Paired.saved.zipIdx.map fun (r, i) => .str .x r .x2 (1800 + 8 * i)) ++
      [mov .x19 .x2] ++ ptrTo .x2 .x27 (KG.AH + 544 * lastIdx L)),
    .block lastCopy,
    .block Rej8.rejConsts,
    Paired.reject 400 (KG.AH + 544 * lastIdx L) .x22,
    .ite (.zero .x .x22) (Paired.fullSample (via := via) sha3 L true (lastIdx L)) (.block []),
    .block (Paired.saved.zipIdx.reverse.map fun (r, i) => .ldr .x r .x19 (1800 + 8 * i))]

/-- The second pair of the matrix. -/
def kgPair1 (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (via : Bool := false) : Prog isa :=
  if single L then kgPairXof (via := via) sha3 L else kgPairP (via := via) sha3 L 1

/-- The noise the first two pairs leave: of an odd matrix, `ŝ` from the first three PRF outputs
and `e[0]` and `e[1]` by the paired `PRF₂`; otherwise from six PRF outputs, then the paired
`PRF₂` for the rest (`e[2]` and `e[3]` of ML-KEM-1024). -/
def kgNoise (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (via : Bool := false) : List (Prog isa) :=
  if single L then (List.range 3).map (kgOut L) ++ [Noise.noisePairWith (via := via) sha3 nttAtWithW L true 3]
  else (List.range 6).map (kgOut L) ++
    (List.range (L.k - 3)).map fun i => Noise.noisePairWith (via := via) sha3 nttAtWithW L true (6 + 2 * i)

/-- The noise (`kgNoise`), `ŝ` into `dk`, and the all-zero third state, which an
odd matrix has in its third pair instead (`kgPairMix`). -/
def kgPre (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (via : Bool := false) : Prog isa :=
  seqs (kgNoise (via := via) sha3 L ++
    ((List.range L.k).map fun j => enc12WArg (KG.sOff L j) (KG.DK L) (384 * j)) ++
    if single L then [] else [.block (zeroState .x27 KG.ST)])

/-- The matrix after its first two pairs, each row of `t̂` as soon as its
entries are sampled (`Kem16.kgMatrixRows`). -/
def kgMatrixRows (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (via : Bool := false) : List (Prog isa) :=
  if single L then [kgRow L 0, kgPairMix (via := via) sha3 L, kgOut L 5, kgRow L 1, kgPair (via := via) sha3 L 3,
    kgLast (via := via) sha3 L, kgRow L 2]
  else kgRows L 0 (rowsBy L 2) ++
    (List.range (pairs L - 2)).flatMap fun q =>
      kgPair (via := via) sha3 L (q + 2) :: kgRows L (rowsBy L (q + 2)) (rowsBy L (q + 3))

/-- The key generation up to its tail `tl`: `G`, the first two pairs of the
matrix with PRF outputs or the final entry's stream (`kgPair1`) in the third
state, the noise and `ŝ` into `dk` (`kgPre`), and the rest of the matrix with
the rows of `t̂` (`kgMatrixRows`). -/
def keyGenWith (sha3 : Sha3.AArch64.PairKernel) (hash : FixedHashCallers.HashFn) (L : KemLay) (tl : Prog isa) (via : Bool := false) : Prog isa :=
  seqs [FixedHashCallers.kgAUsing hash L, kgPairP (via := via) sha3 L 0, kgPair1 (via := via) sha3 L, kgPre (via := via) sha3 L, seqs (kgMatrixRows (via := via) sha3 L),
    tl]

/-- The key generation (`keyGenWith`), then the rest of `H(ek)` (`Kem16.kgTail`). -/
def keyGen (sha3 : Sha3.AArch64.PairKernel) (hash : FixedHashCallers.HashFn) (c : Impl.Sha3.AArch64.Callee) (L : KemLay) (via : Bool := false) : Prog isa :=
  keyGenWith sha3 hash L (kgTail c L) via

end VG.Impl.MlKem.AArch64.Kem16P
