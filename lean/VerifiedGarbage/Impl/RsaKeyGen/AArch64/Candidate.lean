module

public import VerifiedGarbage.Impl.RsaKeyGen.Primes
public import VerifiedGarbage.Impl.MillerRabin.AArch64.Core

/-!
# A candidate for a prime of an RSA key on AArch64

`vg_rsa_keygen_candidate(out, out_len, used, e, e_len, p, p_len, rand,
rand_len, scratch, scratch_len)`: the first eight arguments in `x0`–`x7`,
the others on the stack. x86-64's computation
(`Impl/RsaKeyGen/X86_64/Candidate.lean`) in the layout of the RSA key
routines (`Impl/Rsa/AArch64/Keys.lean`): a header of 32 words, then arrays
of `w + 2` words for `w = out_len / 8`, array `j` at
`256 + 8 (w + 2) j`, its base computed from `x0` and the stride. Besides
`vg_rsa_public`'s eight arrays: `b R mod c` (`aB`), `R mod c` (`aR1`),
`c − R mod c` (`aRm1`), then the table of small primes (`aTab`, 256 words),
which Miller–Rabin's table of 16 arrays (`aT0`) overlaps, and its exponent
(`aE`).
The candidate `c` is in `aN`, where Montgomery multiplication `mul` (the
baseline `mm`, or one for other CPU features) takes its modulus.

1. `out` is zeroed; if `rand` is shorter than `out_len`, the result is 0.
2. `c`: the first `out_len` octets of `rand`, its two top bits and its low
   bit set.
3. If `p` is given: `c − p` and `p − c` (subtractions), the one that does
   not borrow selected under the mask of the first's borrow, compared with
   `2^(8 out_len − 100)`; the result is 2 if it is not above.
4. Trial division by the primes 3 to 8161 (3 to 3671 for `w ≤ 16`), from
   the table of four 16-bit primes a word (`Impl/RsaKeyGen/Primes.lean`):
   for each prime `s`, `c 2^(−64 w) mod s` by Montgomery reduction of `c`'s
   32-bit halves, from the least significant
   (`acc := (acc + h) 2^(−32) mod s`, kept below `2 s`), with
   `−s⁻¹ mod 2^64` by Newton's iteration; `s` divides `c` iff `acc` is 0 or
   `s`. The masks of all primes are or'ed, and the result is 3 if one is
   set.
5. `gcd(c − 1, e)`: 3 if `e` is even; for `e = 1` nothing; otherwise
   `(c − 1) mod e` bit by bit, then 128 steps of a binary gcd on words with
   masks (`Proof/RsaKeyGen/Gcd.lean`); 3 unless it is 1.
6. `-c⁻¹`, `R² mod c` as `vg_rsa_public_precompute` computes it (`r2Steps`),
   `R mod c` (`aR1`) and `c − R mod c` (`aRm1`): 1 and `−1` in Montgomery
   form; and the number of uniform witnesses needed. Then Miller–Rabin's
   exponent: for `c − 1 = m 2^a` (`m` odd), `E = (c − 1) / 2^σ` with
   `σ ∈ [1, 4]` and `σ ≡ a (mod 4)`, so that `E = m 16^v`: `c / 2`, halved
   again under the masks of `σ > 1`, `σ > 2` and `σ > 3`, which come from
   the lowest set bit of `c − 1`'s lowest nonzero word (found by masks over
   its words).
7. Miller–Rabin, one witness an iteration: 0 if `rand` has fewer than
   `out_len` octets left; else the witness `x`, the next `out_len` octets,
   uniform if `2 ≤ x < c − 1`, otherwise bit 1 set and the top bit cleared;
   its Montgomery form (`aB`), the table of its powers `T_j = x^j R mod c`
   (`j < 16`); then `E`'s windows of 4 bits from the top
   (`Proof/RsaKeyGen/MrWindow.lean`): four squarings `y := y²`, each or'ing
   the flag with `y = −1`, then `y := y T_d` for the window's digit `d`, the
   entry selected from all 16 under the masks of `j = d`, and if `d ≠ 0`
   the flag `y = 1 ∨ y = −1`; then three more squarings, or'ing the flag
   with `y = −1` under the masks of `σ > 1`, `σ > 2`, `σ > 3`. The flag is
   `mrIteration`'s result: the windows end at `b^m`'s lowest set bit, and
   the squarings after it look at `b^m` squared up to `a − 1` times. A
   clear flag ends with 3; otherwise the witness counts, and the loop goes
   on while fewer than 16 witnesses or fewer than
   `BN_prime_checks_for_size` uniform ones have passed; then the result is
   1 and `c` is written to `out`.

`used` is written at the end: the octets read (`out_len` per number), or 0
for the result 0.

Every branch is a `cbz`/`cbnz` on a register, and every flag a comparison's
carry made a mask or a value by `csel`. The code branches only on what the
leak allows: the lengths, `e`, the result of each check, and whether each
witness passed. No callee-saved register is written.
-/

@[expose] public section

namespace VG.Impl.RsaKeyGen.AArch64.Candidate

open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Public VG.Impl.Rsa.AArch64
open VG.Impl.Rsa.AArch64.Keys VG.Impl.RsaKeyGen

/-! ## Entry and exit -/

/-- The arguments in the header at `scratch` (the second stack argument),
whose base goes in `x0`. -/
def kEntry : List Instr :=
  [.ldrSp .x8 8, .str .x .x0 .x8 (8 * kOut), .str .x .x1 .x8 (8 * kLen), .str .x .x2 .x8 (8 * kUsedP),
    .str .x .x3 .x8 (8 * kE), .str .x .x4 .x8 (8 * kElen), .str .x .x5 .x8 (8 * kP), .str .x .x6 .x8 (8 * kPlen),
    .str .x .x7 .x8 (8 * kRand), .ldrSp .x9 0, .str .x .x9 .x8 (8 * kRandLen), mov .x0 .x8]

/-- `x3` to `used`, and the status `r` returned. -/
def finish (r : Nat) : List Instr := [ldh .x2 kUsedP, st .x3 .x2, movi .x0 r]

/-- Status 0: `used` is 0. -/
def finNone : Prog isa := .block ([movi .x3 0] ++ finish 0)

/-- Status `r` (2 or 3): `used` is the octets read. -/
def finUsed (r : Nat) : Prog isa := .block ([ldh .x3 kUsed] ++ finish r)

/-- Status 1: `used` the octets read, and `c` to `out` under the mask
`sMask`, all ones. -/
def finPrime : Prog isa :=
  seqs (([.block [ldh .x3 kUsed, ldh .x2 kUsedP, st .x3 .x2]] : List (Prog isa)) ++ storeA aN kOut kLen sMask ++
    ([.block [movi .x0 1]] : List (Prog isa)))

/-- `x5 := 1` if `[x3] − [x4]` does not borrow, else 0 (`x7 := 0`). -/
def geFlag : List Instr := [.subs .x .x3 .x3 .x4, movi .x7 0, movi .x4 1, .csel .x .x5 .x4 .x7]

/-! ## The candidate -/

/-- `w := out_len / 8`, the arrays' bases, the stride and the mask; `c` from
the first `out_len` octets of `rand` with its two top bits and its low bit
set; and `used := out_len`. -/
def loadC : List (Prog isa) :=
  ([.block Keys.head] : List (Prog isa)) ++ loadA aN kRand kLen ++
  ([.block (ws ++ base aN .x16 ++ [ld .x3 .x16, movi .x4 1, .logic .orr .x .x3 .x3 .x4, st .x3 .x16,
    .lsl .x .x5 .x12 3, .add .x .x5 .x16 .x5, .subImm .x .x5 .x5 8, ld .x3 .x5, .movz .x .x4 0xC000 3,
    .logic .orr .x .x3 .x3 .x4, st .x3 .x5, ldh .x3 kLen, sth .x3 kUsed])] : List (Prog isa))

/-! ## Too close to `p` -/

/-- `[o] := [a] − [b]` over `w` words, the carry flag clear on a borrow:
`subMBody` under the mask all ones. -/
def subA (o a b : Nat) : List (Prog isa) := [
  .block (ws ++ [movi .x7 0, .subImm .x .x15 .x7 1, mov .x14 .x12, .subs .x .x3 .x7 .x7] ++ base a .x16 ++
    base b .x17 ++ base o .x8),
  countLoop .x14 subMBody]

/-- `x15` the mask of `|c − p| ≤ 2^(64 w − 100)`, or 0 without `p`: `c − p`
into `aAcc` and `p − c` into `aTmp`, the latter selected into `aAcc` under
the mask of the former's borrow (kept in `kT0`); the bound in `aY` (word
`w − 2` is `2^28`), then the mask of `bound < |c − p|`'s complement. -/
def closeCheck : List (Prog isa) :=
  [.block [ldh .x3 kPlen, movi .x15 0],
   .ite (.zero .x .x3) (.block []) (seqs (loadA aX kP kPlen ++ subA aAcc aN aX ++
      ([.block (borrowMask ++ [sth .x15 kT0])] : List (Prog isa)) ++ subA aTmp aX aN ++ ([
      .block (ws ++ [ldh .x15 kT0, mov .x14 .x12] ++ base aTmp .x16 ++ base aAcc .x17),
      Crt.selLoop,
      .block [ldh .x12 sW, .movz .x .x9 0x1000 1, .subImm .x .x13 .x12 2],
      setWord aY,
      .block (ws ++ [movi .x7 0, mov .x14 .x12, .subs .x .x3 .x7 .x7] ++ base aY .x16 ++ base aAcc .x17),
      cmpLoop,
      .block carryMask] : List (Prog isa))))]

/-! ## Trial division -/

/-- `acc := (acc + h) 2^(−32) mod s` (below `2 s`) for the 32-bit `h` in
`x4`, `acc` in `x2`, `s` in `x13` and `−s⁻¹ mod 2^64` in `x15`: Montgomery
reduction of `x = acc + h < s 2^32`, with `q = x (−s⁻¹) mod 2^32` by a
32-bit multiplication. -/
def redc32 : List Instr :=
  [.add .x .x4 .x4 .x2, .mul .w .x6 .x4 .x15, .mul .x .x6 .x6 .x13, .add .x .x6 .x6 .x4, .lsr .x .x2 .x6 32]

/-- For entry `j` of the table word in `x17`: `s` into `x3` and `x13`,
`−s⁻¹` into `x15`, `acc` over `c`'s halves, and the mask of `acc ∈ {0, s}`
or'ed into `x1` (`x7 = 0`, `x8` all ones). -/
def trialEntry (j : Nat) : List (Prog isa) := [
  .block ((if j = 0 then [mov .x3 .x17] else [.lsr .x .x3 .x17 (16 * j)]) ++
    ([.movz .x .x4 0xFFFF 0, .logic .and .x .x3 .x3 .x4] : List Instr) ++ minv ++ [mov .x13 .x3] ++ ws ++
      base aN .x16 ++
    [mov .x14 .x12, movi .x2 0]),
  countLoop .x14 ([ld .x5 .x16, .addImm .w .x4 .x5 0] ++ redc32 ++ ([.lsr .x .x4 .x5 32] : List Instr) ++ redc32 ++
    [next .x16]),
  .block [movi .x4 1, .subs .x .x3 .x2 .x4, .csel .x .x5 .x7 .x8, .logic .eor .x .x3 .x2 .x13,
    .subs .x .x3 .x3 .x4, .csel .x .x6 .x7 .x8, .logic .orr .x .x5 .x5 .x6, .logic .orr .x .x1 .x1 .x5]]

/-! ### The table

An entry is the one before it and a gap, 2 to 32 but for one of 34 and around
the second 3: half the gap less one is a nibble. A constant holds 16 of them,
for four words, word `i`'s in the `i`-th nibbles of its 16-bit lanes, and
`vg_prime_table_words` makes the words: the prefix sums of a word's gaps are the
lanes of a product, added to the entry before the word in every lane. -/

/-- The entry before entry `e`, as the gaps count. -/
def tabPrev (e : Nat) : Nat := if e = 0 then 1 else if e = 512 then tabEntry 510 else tabEntry (e - 1)

/-- The nibble of entry `e`. -/
def tabNib (e : Nat) : Nat := min 15 ((tabEntry e - tabPrev e) / 2 - 1)

/-- The nibbles of words `m` to `m + 3`. -/
def tabNibs (m : Nat) : Nat :=
  ((List.range 16).foldl (fun a e => a + tabNib (4 * m + e) * 2 ^ (16 * (e % 4) + 4 * (e / 4))) 0)

/-- What the table writer does: four words of a constant of nibbles, the last `k` words dropped
and the entry before the next one, or a word. -/
inductive TabOp
  | words (c : Nat)
  | back (k p : Nat)
  | raw (w : Nat)

def tabOps : List TabOp :=
  (List.range 14).map (fun i => .words (tabNibs (4 * i))) ++ ([.back 2 (tabEntry 215 + 2)] : List TabOp) ++
    (List.range 19).map (fun i => .words (tabNibs (54 + 4 * i))) ++
    ([.back 3 (tabEntry 510), .raw (tabWord 127)] : List TabOp) ++
    (List.range 32).map (fun i => .words (tabNibs (128 + 4 * i)))

/-- `r = W`. -/
def tabConst (r : Reg) (W : Nat) : List Instr :=
  [.movz .x r (BitVec.ofNat 16 W) 0, .movk .x r (BitVec.ofNat 16 (W / 2 ^ 16)) 1,
    .movk .x r (BitVec.ofNat 16 (W / 2 ^ 32)) 2, .movk .x r (BitVec.ofNat 16 (W / 2 ^ 48)) 3]

/-- Store word `i` of the table at `[x9 + 8 i]`. -/
def tabStore (i : Nat) : List Instr := tabConst .x3 (tabWord i) ++ ([st .x3 .x9 (8 * i)] : List Instr)

/-- Word `i` of the constant in `x3`, at `[x2 + 8 i]`, the entry before it in the lanes of `x5`. -/
def tabStep (i : Nat) : List Instr :=
  [.logic .and .x .x6 .x3 .x7, .lsr .x .x3 .x3 4, .add .x .x6 .x6 .x8, .mul .x .x6 .x6 .x10, .lsr .x .x13 .x6 48,
    .mul .x .x13 .x13 .x8, .add .x .x6 .x5 .x6, st .x6 .x2 (8 * i), .add .x .x5 .x5 .x13]

/-- `vg_prime_table_words`. -/
def tabLeaf : List Instr := (List.range 4).flatMap tabStep ++ ([.addImm .x .x2 .x2 32] : List Instr)

def tabOp : TabOp → Prog isa
  | .words c => .seq (.block (tabConst .x3 c)) (.call "vg_prime_table_words" (.block tabLeaf))
  | .back k p => .block [.subImm .x .x2 .x2 (8 * k), movi .x5 p, .mul .x .x5 .x5 .x8]
  | .raw w => .block (tabConst .x3 w ++ ([st .x3 .x2, next .x2] : List Instr))

/-- The masks, the nibbles' and 1 and 2 in every lane. -/
def tabMask : Nat := 0x000F000F000F000F
def tabOnes : Nat := 0x0001000100010001
def tabTwos : Nat := 0x0002000200020002

/-- The table, at `x9`. -/
def tabWrite : Prog isa :=
  .seq (.block (([mov .x2 .x9, mov .x15 .x30] : List Instr) ++ tabConst .x7 tabMask ++ tabConst .x8 tabOnes ++
    tabConst .x10 tabTwos ++ ([mov .x5 .x8] : List Instr)))
    (.seq (seqs (tabOps.map tabOp)) (.block [mov .x30 .x15]))

/-- The table writer, shared by RSA, DSA and FFDH; `x4` saves the return address across its call. -/
def tabWriteShared : Prog isa :=
  .seq (.block [mov .x4 .x30])
    (.seq (.call "vg_prime_table_write" tabWrite) (.block [mov .x30 .x4]))

/-- The trial division's counts and masks, after the table is written. -/
def trialInit : List Instr :=
  [movi .x3 128, movi .x4 256, movi .x5 17, .subs .x .x6 .x12 .x5, .csel .x .x10 .x4 .x3, movi .x1 0,
    movi .x7 0, .subImm .x .x8 .x7 1]

/-- The table at `aTab` and the trial division's initial counts. -/
def trialHead : Prog isa :=
  .seq (.block (ws ++ base aTab .x9)) (.seq tabWriteShared (.block trialInit))

/-- The table at `aTab`, then for each of its first `128` words (`256` for
`w > 16`, counted in `x10`, read through `x9`) its four entries; `x1` not
zero if one divides `c`. -/
def trial : List (Prog isa) := [
  trialHead,
  .loop (seqs (([.block [ld .x17 .x9, next .x9]] : List (Prog isa)) ++ trialEntry 0 ++ trialEntry 1 ++ trialEntry 2 ++
      trialEntry 3 ++ ([.block [.subImm .x .x10 .x10 1]] : List (Prog isa)))) (.nonzero .x .x10)]

/-! ## `gcd(c − 1, e)` -/

/-- `e` (`e_len` octets, most significant first) into `x3`. -/
def loadE : List (Prog isa) := [
  .block [ldh .x1 kE, ldh .x2 kElen, movi .x3 0],
  countLoop .x2 [.lsl .x .x3 .x3 8, .ldrb .x4 .x1 0, .add .x .x3 .x3 .x4, .addImm .x .x1 .x1 1]]

/-- One bit of `(c − 1) mod e`: the top bit of `x2` shifted out into
`r = x3` (`r := 2 r + bit`, its carry into `x4`), then `r − e` (`x13`) kept
if that carried or did not borrow (`x7 = 0`, `x8` all ones). -/
def modBit : List Instr :=
  [.adds .x .x2 .x2 .x2, .adcs .x .x3 .x3 .x3, .adc .x .x4 .x7 .x7, .subs .x .x5 .x3 .x13, .csel .x .x6 .x8 .x7,
    .sub .x .x4 .x7 .x4, .logic .orr .x .x6 .x6 .x4, .logic .eor .x .x5 .x5 .x3, .logic .and .x .x5 .x5 .x6,
    .logic .eor .x .x3 .x3 .x5]

/-- `x3 := (c − 1) mod e` for `e` in `kG`: `c` copied to `aX`, its low bit
cleared, then its words from the top (`x10` walking down, `x14` counting),
64 bits each (`x9` counting). -/
def modLoop : List (Prog isa) := [
  copyA aX aN,
  .block (ws ++ base aX .x16 ++ [ld .x3 .x16, movi .x4 1, .logic .eor .x .x3 .x3 .x4, st .x3 .x16,
    .lsl .x .x5 .x12 3, .add .x .x10 .x16 .x5, mov .x14 .x12, ldh .x13 kG, movi .x3 0, movi .x7 0,
    .subImm .x .x8 .x7 1]),
  .loop (seqs [.block [.subImm .x .x10 .x10 8, ld .x2 .x10, movi .x9 64], countLoop .x9 modBit,
    .block [.subImm .x .x14 .x14 1]]) (.nonzero .x .x14)]

/-- One step of the binary gcd on `u = x3` and the odd `v = x13`
(`x7 = 0`, `x8` all ones): if `u` is odd, `(|u − v|, min u v)`; then
`u / 2`. -/
def bgcdStep : List Instr :=
  [movi .x4 1, .logic .and .x .x4 .x3 .x4, .sub .x .x4 .x7 .x4,
    .subs .x .x5 .x3 .x13, .csel .x .x6 .x7 .x8, .logic .eor .x .x5 .x5 .x6, .sub .x .x5 .x5 .x6,
    .logic .eor .x .x10 .x3 .x13, .logic .and .x .x10 .x10 .x6, .logic .eor .x .x10 .x10 .x13,
    .logic .eor .x .x5 .x5 .x3, .logic .and .x .x5 .x5 .x4, .logic .eor .x .x3 .x3 .x5,
    .logic .eor .x .x10 .x10 .x13, .logic .and .x .x10 .x10 .x4, .logic .eor .x .x13 .x13 .x10,
    .lsr .x .x3 .x3 1]

/-- `kG := gcd(c − 1, e)` for the odd `e > 1` in `kG`: `(c − 1) mod e`, then
128 steps. -/
def gcdE : List (Prog isa) :=
  modLoop ++ ([.block [movi .x9 128], countLoop .x9 bgcdStep, .block [sth .x13 kG]] : List (Prog isa))

/-- `gcd(c − 1, e)` into `kG`, or `e` for an even `e`; then `x3 = 0` iff it
is 1. -/
def gcdCheck : List (Prog isa) :=
  loadE ++ ([
  .block [sth .x3 kG, movi .x4 1, .logic .and .x .x5 .x3 .x4],
  .ite (.zero .x .x5) (.block [])
    (.seq (.block [.subImm .x .x5 .x3 1]) (.ite (.zero .x .x5) (.block []) (seqs gcdE))),
  .block [ldh .x3 kG, .subImm .x .x3 .x3 1]] : List (Prog isa))

/-! ## Montgomery arithmetic modulo `c` -/

/-- `x5 := v` if `w ≥ k`. -/
def checksIf (k v : Nat) : List Instr := [movi .x4 k, .subs .x .x3 .x12 .x4, movi .x6 v, .csel .x .x5 .x6 .x5]

/-- `-c⁻¹`, the number 1, `R² mod c`, `R mod c` into `aR1` and `c − R mod c`
into `aRm1`, and the number of uniform witnesses needed (`checksW w`). -/
def montSetup (mul : Nat → Nat → Nat → Prog isa) : List (Prog isa) :=
  ([.block ([ldh .x8 (sArr aN), ld .x3 .x8] ++ minv ++ [sth .x15 sMinv, ldh .x12 sW, movi .x9 1, movi .x13 0]),
    setWord aOne] : List (Prog isa)) ++
  r2Steps mul ++
  [mul aY aR2 aOne, copyA aR1 aY] ++ subA aRm1 aN aR1 ++
  ([.block ([ldh .x12 sW, movi .x5 27] ++ checksIf 5 8 ++ checksIf 6 7 ++ checksIf 7 6 ++ checksIf 8 5 ++
    checksIf 22 4 ++ checksIf 59 3 ++ [sth .x5 kChecks])] : List (Prog isa))

/-- The witness in `aX` from the next `out_len` octets of `rand`, `used`
advanced; the mask of `2 ≤ x < c − 1` (`x ≥ 2` and `(x | 1) < c`) into
`kU`; if it is clear, bit 1 set and the top bit cleared. -/
def mrWitness : List (Prog isa) := [
  zeroA aX,
  .block (ws ++ base aX .x8 ++ [ldh .x1 kRand, ldh .x3 kUsed, .add .x .x1 .x1 .x3, ldh .x2 kLen,
    .add .x .x3 .x3 .x2, sth .x3 kUsed]),
  loadBE,
  -- `x5 := (x_0 >> 1) | x_1 | … | x_(w−1)`, zero iff `x < 2`.
  .block (ws ++ base aX .x16 ++ [ld .x5 .x16, .lsr .x .x5 .x5 1, next .x16, .subImm .x .x14 .x12 1]),
  countLoop .x14 [ld .x3 .x16, .logic .orr .x .x5 .x5 .x3, next .x16],
  -- `x9 := ` the mask of `x ≥ 2`; the carry of `(x | 1) − c`.
  .block ([movi .x7 0, .subImm .x .x8 .x7 1, movi .x4 1, .subs .x .x3 .x5 .x4, .csel .x .x9 .x8 .x7] ++ ws ++
    base aX .x16 ++ base aN .x17 ++ [ld .x3 .x16, .logic .orr .x .x3 .x3 .x4, ld .x4 .x17, .subs .x .x3 .x3 .x4,
    next .x16, next .x17, .subImm .x .x14 .x12 1]),
  cmpLoop,
  .block (([.csel .x .x15 .x7 .x8, .logic .and .x .x9 .x9 .x15, sth .x9 kU,
      .logic .eor .x .x9 .x9 .x8] : List Instr) ++
    base aX .x16 ++ [movi .x4 2, .logic .and .x .x4 .x4 .x9, ld .x3 .x16, .logic .orr .x .x3 .x3 .x4, st .x3 .x16,
    .lsl .x .x5 .x12 3, .add .x .x16 .x16 .x5, .subImm .x .x16 .x16 8, .movz .x .x4 0x8000 3,
    .logic .and .x .x4 .x4 .x9, .logic .eor .x .x4 .x4 .x8, ld .x3 .x16, .logic .and .x .x3 .x3 .x4, st .x3 .x16])]

/-! ## `vg_rsa_keygen_candidate` -/

/-- The result of Miller–Rabin, from `kStat`. -/
def mrResult : Prog isa :=
  .seq (.block [ldh .x3 kStat])
    (.ite (.zero .x .x3) finNone (.seq (.block [.subImm .x .x3 .x3 1]) (.ite (.zero .x .x3) finPrime (finUsed 3))))

/-! ## Generic prepared-round callers

Witness preparation and the RSA policy stay here; the prepared round can be
inlined or called through the shared Miller–Rabin entry point.
-/

def mrRoundWith (mul : Nat → Nat → Nat → Prog isa) (roundCode : List (Prog isa)) : List (Prog isa) :=
  mrWitness ++ [mul aXm aX aR2, copyA aB aXm] ++ roundCode ++ ([
  .block [ldh .x3 kFlag],
  .ite (.zero .x .x3) (.block [movi .x3 3, sth .x3 kStat])
    (.block [ldh .x3 kI, .addImm .x .x3 .x3 1, sth .x3 kI, ldh .x4 kU, movi .x5 1, .logic .and .x .x4 .x4 .x5,
      ldh .x5 kUni, .add .x .x4 .x4 .x5, sth .x4 kUni,
      -- `x13 := 4` if `i ≤ 16` or `uniform < checks`, else 1.
      movi .x9 4, movi .x10 1, movi .x5 17, .subs .x .x6 .x3 .x5, .csel .x .x13 .x10 .x9, ldh .x5 kChecks,
      .subs .x .x6 .x4 .x5, .csel .x .x13 .x13 .x9, sth .x13 kStat])] : List (Prog isa))


def millerRabinWith (mul : Nat → Nat → Nat → Prog isa) (roundCode : List (Prog isa)) : List (Prog isa) := [
  .block [movi .x3 1, sth .x3 kI, movi .x3 0, sth .x3 kUni],
  .loop (seqs [
    .block ([ldh .x3 kRandLen, ldh .x4 kUsed, .sub .x .x3 .x3 .x4, ldh .x4 kLen] ++ geFlag),
    .ite (.zero .x .x5) (.block [movi .x3 0, sth .x3 kStat]) (seqs (mrRoundWith mul roundCode)),
    .block [ldh .x3 kStat, .subImm .x .x3 .x3 4]]) (.zero .x .x3)]


def kMainWith (mul : Nat → Nat → Nat → Prog isa) (roundCode : List (Prog isa)) : Prog isa :=
  seqs (loadC ++ closeCheck ++ ([.ite (.nonzero .x .x15) (finUsed 2) (seqs (trial ++
    ([.ite (.nonzero .x .x1) (finUsed 3) (seqs (gcdCheck ++
      ([.ite (.nonzero .x .x3) (finUsed 3) (seqs (montSetup mul ++ expSetup ++ millerRabinWith mul roundCode ++
        [mrResult]))] : List (Prog isa))))] : List (Prog isa))))] : List (Prog isa)))


def codeWith (mul : Nat → Nat → Nat → Prog isa) (roundCode : List (Prog isa)) : Prog isa :=
  seqs [.block kEntry, zeroOut kOut kLen, .block ([ldh .x3 kRandLen, ldh .x4 kLen] ++ geFlag),
    .ite (.zero .x .x5) finNone (kMainWith mul roundCode)]

end VG.Impl.RsaKeyGen.AArch64.Candidate
