module

public import VerifiedGarbage.Impl.Rsa.PPC64LE.CrtValues
public import VerifiedGarbage.Impl.Dsa.PPC64LE.Common
public import VerifiedGarbage.Impl.MlKem.PPC64LE.Top
public import VerifiedGarbage.Impl.MdStream.PPC64LE
public import VerifiedGarbage.Impl.Sha1.PPC64LE
public import VerifiedGarbage.Impl.Sha256.PPC64LE
public import VerifiedGarbage.Spec.Sha1
public import VerifiedGarbage.Spec.Sha256

/-!
# DSA parameter generation over refillable random tapes on PPC64LE

`vg_dsa_parameter_search(out, out_len, used, rand, rand_len, scratch,
scratch_len, state)`, all in `r3`–`r10` (`Spec/Dsa/ParameterSearch.lean`),
for the modulus width `state[1]`, and `vg_dsa_parameter_search_init(state,
p_len)`. The seeds, the witnesses of their tests and the generator's `h`
candidates are all read from one tape, `rand`. Each seed, at the cursor
`fC` (FIPS 186-4 A.1.1.2 and A.2.1, as on ARMv7,
`Impl/Dsa/Arm/Generation.lean`):

1. q: the seed's `q_len` octets hashed (SHA-1 for a 160-bit q, else
   SHA-256: one block, by the compression function), its top and low bits
   set, tested by `vg_dsa_probable_prime_{N}` with witnesses from `rand`
   after the seed (`fUsed`, the octets of `rand` read so far).
2. p: for each of the `4 L` counters, the hashes of `seed + offset + j`
   (big-endian, `seedlen` bytes) for `j ≤ count`, assembled into `X` with its
   top bit set; `p = X − (X mod 2q) + 1`, by division of `X` by `q` in the
   RSA key working space (`Impl/Rsa/PPC64LE/KeyWs.lean`: the quotient's
   parity gives `X mod 2q`, and the quotient with its low bit cleared is
   `(p − 1) / q`); if `p` has `L` bits, tested by
   `vg_dsa_probable_prime_{L}`.
3. g: for each `h` of the window of `rand` after p's witnesses (at most
   `generatorAttempts` candidates of `p_len` octets) with `1 < h < p − 1` (in
   the key working space), `g = h^((p−1)/q) mod p` by the fixed-window power
   of the RSA code (`ModExp.powSecret`, in a working space of the DSA
   functions' P space layout, `Impl/Dsa/PPC64LE/Common.lean`), until
   `1 < g` (`elemRange`). The candidates it read count as consumed; without
   a g, a window shorter than `generatorAttempts` candidates ran out.
4. p||q||g checked by `vg_dsa_check_parameters`.

A seed sets `fStatus` to 2 if `rand` ran out inside it, to 1 with p||q||g
when the domain passes, and leaves it 0 when it is rejected: the controller
(`search`) then counts it against the seeds left (`fSeedLeft`, from
`state[0]`) and moves the cursor past it. It stops with no seeds left
(`fStatus` = 3), a tape too short for the next seed or one that ran out
(2), or parameters (1); `finish` writes `out`, `used` and `state` and
returns the protocol's status (`Entropy.Outcome.status`), asking, after a
tape that ran out, for twice the octets left (at least `256 p_len`, at most
the entropy budget), unless they reached the budget.

`scratch` (`S`) holds, from byte 0, the search's state (`f…`), our
caller's `r2`, `r14`–`r31` and our return address, then small buffers (`s…`),
then the P space (at `pB`), the key working space (at `kB pLen`) and the
working space of the functions we call (at `wB pLen`). `S` stays in `r28`,
which no code here or that we call writes: every value of the search is
loaded from and stored to `S`'s header, so that it survives the calls and
the arithmetic, which use every other register.

One body (`Geo`) serves every modulus width of a subgroup width: the code
reads the width's sizes, which `entry` stores in the header (`fPL`, `fPL4`,
`fKB`, `fWB`, `fWW`), and loops over p's hashes, so that a geometry fixes
only `q_len`, the hash, the tests it calls and the check. `dispatch` runs
the geometry of a 160-bit q for `p_len` = 128, and that of a 256-bit q,
whose test of p is that of the width (`pCall2`), for 256 and 384.
-/

@[expose] public section
namespace VG.Impl.Dsa.PPC64LE.Generation
open VG VG.PPC64LE VG.Impl.Rsa.PPC64LE.Keys

/-! ## The state -/

def fOut : Nat := 0
def fSeed : Nat := 8
def fSeedLeft : Nat := 16
def fUsed : Nat := 24
def fCounter : Nat := 32
def fOffset : Nat := 40
def fH : Nat := 48
def fHLeft : Nat := 56
def fStatus : Nat := 64
def fWit : Nat := 72
def fWitLen : Nat := 80
/-- A test's result, the p search's and the generator search's state. -/
def fRes : Nat := 88
def fP : Nat := 96
def fG : Nat := 104
/-- The octets a test read, a 64-bit word. -/
def fUsedOut : Nat := 112
def fLR : Nat := 120
def fHs : Nat := 128
def fHsLen : Nat := 136
/-- The pointers to `used` and to `state`. -/
def fUsedP : Nat := 144
def fStP : Nat := 152
/-- The cursor: the current seed's start in `rand`. -/
def fC : Nat := 160
/-- The result's words: `used`, `state[0]`, `state[3]` and the status. -/
def fRU : Nat := 168
def fR0 : Nat := 176
def fR3 : Nat := 184
def fRet : Nat := 192
/-- Our caller's `r2` and `r14`–`r31`. -/
def fSave : Nat := 200

/-- After them, the words of the modulus's width `p_len`, which `entry` sets:
`p_len`, `p_len / 4`, and the addresses of the key working space and of the
working space of the functions we call, and the 64-bit words of the latter. -/
def fPL : Nat := 352
def fPL4 : Nat := 360
def fKB : Nat := 368
def fWB : Nat := 376
def fWW : Nat := 384

/-- The nonvolatile registers saved, `r28` (which keeps `S`) last. -/
def saved : List Reg :=
  [.r2, .r14, .r15, .r16, .r17, .r18, .r19, .r20, .r21, .r22, .r23, .r24, .r25, .r26, .r27, .r29, .r30,
    .r31, .r28]

/-- `r :=` the state word at `o`. -/
def ld (r : Reg) (o : Nat) : Instr := .load .d r .r28 o

/-- The state word at `o` := `r`. -/
def st (r : Reg) (o : Nat) : Instr := .store .d r .r28 o

/-- The state word at `o` := `v`. -/
def stImm (o v : Nat) : List Instr := [.li .r3 v, st .r3 o]

/-- `r0 := ` the state word at `o` minus `v`, for a test against zero (through
`r3`: `subi` reads `r0` as 0). -/
def cmpF (o v : Nat) : List Instr := [ld .r3 o, .subi .r0 .r3 v]

/-- `r0 := 0` exactly when `r3 < r4`: the carry of `r3 − r4`. -/
def ltR : List Instr := [.subc .r0 .r3 .r4, .li .r0 0, .addze .r0 .r0]

/-- `r := p_len · 2^sh`. -/
def shl (r : Reg) (sh : Nat) : List Instr := [ld r fPL, .lsl r r sh]

/-- `r4 := 32769 p_len`, the entropy budget, through `r5`. -/
def budget : List Instr := [ld .r4 fPL, .lsl .r5 .r4 15, .add .r4 .r4 .r5]

/-! ## The scratch -/

def sMsg : Nat := 512
def sState : Nat := 576
def sQ : Nat := 608
def sX : Nat := 672
def sPBE : Nat := 1056
def sE : Nat := 1440
def sG : Nat := 1824
def sPacked : Nat := 2208

/-- The P space. -/
def pB : Nat := 3072

/-- The key working space: after the P space's header and its 28 arrays of
`p_len / 8 + 2` words. -/
def kB (pLen : Nat) : Nat := pB + 256 + 28 * (pLen + 16)

/-- The key working space's arrays. -/
def aQt : Nat := 0
def aRm : Nat := 1
def aDv : Nat := 2
def aDt : Nat := 3
def aX : Nat := 4
def aT : Nat := 5
def aS : Nat := 6
def aPm1 : Nat := 7
def aP : Nat := 8
def aE : Nat := 9
def aH : Nat := 10
def aOne : Nat := 11
def aZero : Nat := 13
def aTmp : Nat := 14
def nArrs : Nat := 15

/-- The key working space's slots (past those of its shared routines). -/
def slOdd : Nat := 136
def slLo : Nat := 140
def slHi : Nat := 144

/-- The working space of the functions we call, 64-byte aligned, past the
key working space's header and its `nArrs` arrays of `p_len / 8 + 1` words. -/
def wB (pLen : Nat) : Nat := 43 * pLen + 4096

/-- Its 64-bit words: the rest of `scratch`. -/
def wWords (pLen : Nat) : Nat := 64 * pLen + 1024 - wB pLen / 8

/-- `rd := S + o`. -/
def scr (rd : Reg) (o : Nat) : Instr := .addi rd .r28 o

/-! ## Bytes -/

/-- `r5 > 0` bytes copied: `src` sets `r3` to the source, `dst` sets `r4` to
the destination, then `len` sets `r5`. -/
def copyL (src dst len : List Instr) : Prog isa :=
  .seq (.block (src ++ dst ++ len))
    (.loop (.block VG.Impl.MlKem.PPC64LE.copyBody) (.nonzero .d .r5))

/-- `n > 0` bytes copied. -/
def copyN (src dst : List Instr) (n : Nat) : Prog isa := copyL src dst [.li .r5 n]

/-- `p_len` bytes copied. -/
def copyP (src dst : List Instr) : Prog isa := copyL src dst [ld .r5 fPL]

/-- A byte of the big-endian addition: `[r3] + r4`, its carry and the
addend's higher bytes on in `r4`. -/
def addStep : List Instr :=
  [.lbz .r5 .r3 0, .add .r5 .r5 .r4, .stb .r5 .r3 0, .lsr .d .r4 .r5 8, .subi .r3 .r3 1,
    .subi .r6 .r6 1]

/-- `r25` (`offset + j`) added to the `n`-byte seed at `sMsg`, modulo
`2^(8 n)`. -/
def seedAdd (n : Nat) : Prog isa :=
  .seq (.block [scr .r3 (sMsg + n - 1), .addi .r4 .r25 0, .li .r6 n])
    (.loop (.block addStep) (.nonzero .d .r6))

/-- `n > 0` bytes from `r3` zeroed. -/
def zeroN : Prog isa :=
  .seq (.block [.li .r0 0]) (.loop (.block [.stb .r0 .r3 0, .addi .r3 .r3 1, .subi .r5 .r5 1]) (.nonzero .d .r5))

/-! ## Hashes -/

/-- A hash function by its compression function. -/
structure Hash where
  /-- The words of the hash value. -/
  k : Nat
  iv : List (BitVec 32)
  name : String
  code : Prog isa

/-- SHA-1. -/
def sha1 : Hash := ⟨5, Spec.Sha1.H0.toList, "vg_sha1_compress", VG.Impl.Sha1.PPC64LE.compress⟩

/-- SHA-256. -/
def sha256 : Hash := ⟨8, Spec.Sha256.H0.toList, "vg_sha256_compress", VG.Impl.Sha256.PPC64LE.compress⟩

/-- `r ← v`, for `v < 2³²`: `lis` of the high half and `ori` of the low one. -/
def loadImm (r : Reg) (v : Nat) : List Instr :=
  [.lis r (BitVec.ofNat 16 (v / 65536)), .ori r r (BitVec.ofNat 16 (v % 65536))]

/-- The initial hash value at `sState`. -/
def ivStore (iv : List (BitVec 32)) : List Instr :=
  iv.zipIdx.flatMap fun (v, i) => loadImm .r0 v.toNat ++ [.store .w .r0 .r28 (sState + 4 * i)]

/-- The block at `sMsg` compressed into the initial hash value at `sState`
(`MdStream.PPC64LE.compressAt`, with the hash value in `r26` and the working
space of the compression function, at `wB`, in `r27`). -/
def compress (G : Hash) : Prog isa :=
  .seq (.block (ivStore G.iv ++ [scr .r26 sState, ld .r27 fWB, scr .r4 sMsg]))
    (VG.Impl.MdStream.PPC64LE.compressAt G.name G.code)

/-- The block at `sMsg` hashed into `S + dst`: compressed, and its words
big-endian at `dst` (`MdStream.PPC64LE.out32`, to `r28`, which is moved to
`dst` and back). -/
def hash (G : Hash) (dst : Nat) : Prog isa := seqs [
  compress G,
  .block ([.addi .r28 .r28 dst] ++ VG.Impl.MdStream.PPC64LE.out32 G.k true ++ [.subi .r28 .r28 dst])]

/-- The block at `sMsg` hashed into `S + r24`, as `hash`. -/
def hashAt (G : Hash) : Prog isa := seqs [
  compress G,
  .block ([.add .r28 .r28 .r24] ++ VG.Impl.MdStream.PPC64LE.out32 G.k true ++ [.sub .r28 .r28 .r24])]

/-- The block's padding after a message of `n < 56` bytes. -/
def padInit (n : Nat) : List Instr :=
  [.li .r0 0] ++ (List.range 8).map (fun i => st .r0 (sMsg + 8 * i)) ++
    [.li .r0 0x80, .stb .r0 .r28 (sMsg + n), .li .r0 ((8 * n) / 256), .stb .r0 .r28 (sMsg + 62),
      .li .r0 ((8 * n) % 256), .stb .r0 .r28 (sMsg + 63)]

/-! ## Tests -/

/-- A probable-prime test, by `call`, of the candidate at the start of the
working space `wB`, copied there from `S + src` (`len` sets the length), with
the witnesses left (from `witnesses` itself when none is: an empty range
within the tape): its result, zero-extended, into `fRes`, and the octets it
read added to `fUsed` unless it ran out. -/
def test (src : Nat) (len : List Instr) (call : Prog isa) : Prog isa := seqs [
  copyL [scr .r3 src] [ld .r4 fWB] len,
  .block [ld .r3 fWB, ld .r4 fWW, ld .r9 fUsed, ld .r5 fWit, ld .r6 fWitLen,
    .add .r5 .r5 .r9, .sub .r6 .r6 .r9, scr .r7 fUsedOut],
  .ite (.zero .d .r6) (.block [ld .r5 fWit]) (.block []),
  call,
  .block [.lsr .w .r3 .r3 0, st .r3 fRes],
  .ite (.zero .d .r3) (.block [])
    (.block [ld .r4 fUsedOut, ld .r5 fUsed, .add .r5 .r5 .r4, st .r5 fUsed])]

/-! ## Arithmetic, in the key working space -/

/-- `r31`, `r29` and `r30`: the key working space, its digits and its stride. -/
def ksRegs : List Instr := [ld .r31 fKB, ld .r29 fPL4] ++ stride

/-- Every array zeroed, and 1 set. -/
def ksSetup : Prog isa :=
  .seq (.block [.li .r8 nArrs, .mul .r8 .r8 .r30, .lsr .d .r8 .r8 2])
    (.seq (zeroArrays .r8) (.block (setOne aOne)))

/-- Array `j` := the big-endian bytes at `S + o`, `len` setting their number
in `r8`. -/
def loadS (j o : Nat) (len : List Instr) : Prog isa :=
  .seq (.block ([scr .r6 o] ++ len)) (VG.Impl.Rsa.PPC64LE.CrtValues.load j)

/-- `S + o` := `[j]`'s low bytes, big-endian, `len` setting their number in
`r8`. -/
def storeS (j o : Nat) (len : List Instr) : Prog isa :=
  .seq (.block ([scr .r5 o] ++ len ++ [.li .r9 0, .subi .r9 .r9 1]))
    (VG.Impl.Rsa.PPC64LE.CrtValues.storeBytes j)

/-- The slot `d` := `[a] < [b]`. -/
def ltS (d a b : Nat) : List (Prog isa) := [sub3 aTmp a b, .block (stBorrow d)]

/-- The octets of `(p − 1) / q` kept: `8 (p_len − q_len) + 1` bits. -/
def eBytes (pLen qLen : Nat) : Nat := pLen - qLen + 1

/-- `r := eBytes p_len q_len`. -/
def eLen (r : Reg) (qLen : Nat) : List Instr := [ld r fPL, .subi r r (qLen - 1)]

/-- `p` and `(p − 1) / q` from `X` at `sX` and `q` at `sQ`: `p − 1` in array
`aPm1`, `p` in array `aP` and to `sPBE` (big-endian), `(p − 1) / q` in
array `aE` and to `sE`. -/
def pArith (qLen : Nat) : Prog isa := seqs [
  seqs [.block ksRegs, ksSetup, loadS aQt sX [ld .r8 fPL], loadS aX sX [ld .r8 fPL], loadS aDv sQ [.li .r8 qLen]],
  VG.Impl.Rsa.PPC64LE.Div.div aQt aRm aDv aDt,
  seqs [sub3 aT aX aRm, .block (bitOf slOdd aQt), sel aS aZero aDv slOdd, sub3 aPm1 aT aS],
  seqs [copy aP aPm1, .block (orOne aP), copy aE aQt, .block (clrLow aE), storeS aP sPBE [ld .r8 fPL],
    storeS aE sE (eLen .r8 qLen)]]

/-! ## The power, in the P space -/

/-- Into the P space at `pB`, with `w = p_len / 8`. -/
def enterP : List Instr :=
  [scr .r21 pB, .addi .r23 .r21 0, .addi .r31 .r21 0, .addi .r10 .r21 VG.Impl.Bignum.hdrBytes,
    ld .r11 fPL4, ld .r29 fPL, .addi .r29 .r29 16]

/-- Array 4's word `w` := 0 (as `elemRange` reads it), and `r10` back to array 0. -/
def zeroTop4 : List Instr :=
  VG.Impl.Bignum.PPC64LE.PublicChecked.base .r10 4 ++
    [.add .r14 .r10 .r29, .subi .r14 .r14 16, .li .r0 0, .store .d .r0 .r14 0,
      .addi .r10 .r31 VG.Impl.Bignum.hdrBytes]

/-- `[4] := h^((p−1)/q) mod p` for `h` at `fH`: p into array 0, `R² mod p`
into array 1, `h` into array 4, then the power over the `eBytes` octets at
`sE` (their number from the P space's stride, `p_len + 16`, in `r29`);
`r0 := 0` exactly when `1 < [4] < p`. -/
def power (qLen : Nat) : Prog isa := seqs [
  .block (enterP ++ [scr .r12 sPBE, ld .r6 fPL]), VG.Impl.Dsa.PPC64LE.loadArr 0,
  .block (VG.Impl.Bignum.PPC64LE.PublicChecked.base .r5 1 ++ VG.Impl.Bignum.PPC64LE.PublicChecked.base .r8 2 ++
    VG.Impl.Bignum.PPC64LE.PublicChecked.base .r9 3),
  VG.Impl.Bignum.PPC64LE.Precompute.r2,
  .block [ld .r12 fH, ld .r6 fPL], VG.Impl.Dsa.PPC64LE.loadArr 4,
  .block (VG.Impl.Bignum.PPC64LE.PublicChecked.minv ++ [scr .r30 sE, .subi .r31 .r29 (qLen + 15)]),
  VG.Impl.Bignum.PPC64LE.ModExp.powSecret,
  .block ([.addi .r31 .r23 0] ++ zeroTop4),
  VG.Impl.Dsa.PPC64LE.elemRange]

/-! ## The search -/

/-- The geometry and the functions called, for every modulus width with the
subgroup's width `qLen` (in octets). -/
structure Geo where
  qLen : Nat
  G : Hash
  qName : String
  qCode : Prog isa
  /-- The probable-prime test of p, for the width in `fPL`. -/
  pCall : Prog isa
  checkName : String
  checkCode : Prog isa

/-- `(L − 1) / N`. -/
def count (pLen qLen : Nat) : Nat := (8 * pLen - 1) / (8 * qLen)

/-- The hashes of `X` end there: `sX + p_len − (count + 2) q_len`, for each
modulus width. -/
def xEnd : Nat := sX - 32

/-- The probable-prime test of p, by `vg_dsa_probable_prime_{L}` for the
first width when `fPL` holds `p1`, else for the second. -/
def pCall2 (p1 : Nat) (n1 : String) (c1 : Prog isa) (n2 : String) (c2 : Prog isa) : Prog isa :=
  .seq (.block [ld .r11 fPL, .subi .r0 .r11 p1]) (.ite (.zero .d .r0) (.call n1 c1) (.call n2 c2))

namespace Geo
variable (g : Geo)

/-- q from the seed: hashed, shaped, and tested. -/
def qPart : Prog isa := seqs [
  copyN [ld .r3 fSeed] [scr .r4 sMsg] g.qLen,
  hash g.G sQ,
  .block [.lbz .r0 .r28 sQ, .ori .r0 .r0 0x80, .stb .r0 .r28 sQ,
    .lbz .r0 .r28 (sQ + g.qLen - 1), .ori .r0 .r0 1, .stb .r0 .r28 (sQ + g.qLen - 1)],
  test sQ [.li .r5 g.qLen] (.call g.qName g.qCode)]

/-- The hash of `seed + r25` into `S + r24`, its place in `X`; then the next
`j` (`r25`) and place, and `r0 = 0` after the last. -/
def pHash : Prog isa := seqs [
  copyN [ld .r3 fSeed] [scr .r4 sMsg] g.qLen,
  seedAdd g.qLen,
  hashAt g.G,
  .block [.addi .r25 .r25 1, .subi .r24 .r24 g.qLen, .subi .r0 .r24 xEnd]]

/-- `X`: the hashes of `seed + offset + j` for `j ≤ count`, from `offset`
(`fOffset`, which then moves past them, to the next counter's), the top bit
set. -/
def pX : Prog isa := seqs [
  .block [ld .r25 fOffset, ld .r24 fPL, .addi .r24 .r24 (sX - g.qLen)],
  .loop g.pHash (.nonzero .d .r0),
  .block [st .r25 fOffset, .lbz .r0 .r28 sX, .ori .r0 .r0 0x80, .stb .r0 .r28 sX]]

/-- A counter's candidate: `fP` := 0 if the witnesses ran out, 1 if it is a
probable prime, else as it was. -/
def pAttempt : Prog isa := seqs [
  g.pX, pArith g.qLen,
  .block [.lbz .r0 .r28 sPBE, .lsr .d .r0 .r0 7],
  .ite (.zero .d .r0) (.block [])
    (seqs [test sPBE [ld .r5 fPL] g.pCall,
      .block (cmpF fRes 0), .ite (.zero .d .r0) (.block (stImm fP 0))
        (seqs [.block (cmpF fRes 1), .ite (.zero .d .r0) (.block (stImm fP 1)) (.block [])])])]

/-- The next counter: `r0 = 0` when the `4 L` are done. -/
def pAdvance : List Instr :=
  [ld .r3 fCounter, .addi .r3 .r3 1, st .r3 fCounter] ++ shl .r4 5 ++ [.sub .r0 .r3 .r4]

/-- p: `fP` := 0, 1 or 2 (none found). -/
def pPart : Prog isa := seqs [
  .block (stImm fCounter 0 ++ stImm fOffset 1 ++ stImm fP 4),
  .loop (seqs [g.pAttempt, .block (cmpF fP 4),
    .ite (.zero .d .r0) (.seq (.block pAdvance) (.ite (.zero .d .r0) (.block (stImm fP 2)) (.block [])))
      (.block []),
    .block (cmpF fP 4)]) (.zero .d .r0)]

/-- An `h` (into array `aH`, zeroed first, as `load` needs): `fG` := 1 with
`g` at `sG` if `1 < h < p − 1` and `1 < g`. -/
def gStep : Prog isa := seqs [
  .block ksRegs, copy aH aZero, .block [ld .r6 fH, ld .r8 fPL],
  VG.Impl.Rsa.PPC64LE.CrtValues.load aH,
  seqs (ltS slLo aOne aH), seqs (ltS slHi aH aPm1),
  .block (andS slLo slLo slHi ++ [.load .w .r0 .r31 slLo]),
  .ite (.zero .d .r0) (.block [])
    (seqs [power g.qLen,
      .ite (.zero .d .r0)
        (seqs [.block [scr .r12 sG, .subi .r6 .r29 16], VG.Impl.Dsa.PPC64LE.storeBE 4, .block (stImm fG 1)])
        (.block [])])]

/-- The window of `h` candidates: `rand` after the octets read, at most
`generatorAttempts` candidates' octets (`fHs`, `fHsLen`). -/
def gWindow : Prog isa :=
  .seq (.block ([ld .r3 fWit, ld .r4 fUsed, .add .r3 .r3 .r4, st .r3 fHs, ld .r3 fWitLen, .sub .r3 .r3 .r4] ++
      shl .r4 7 ++ ltR))
    (.ite (.zero .d .r0) (.block [st .r3 fHsLen]) (.block [st .r4 fHsLen]))

/-- The candidates the search for g read count as read. -/
def gUsed : List Instr := [ld .r3 fH, ld .r4 fWit, .sub .r3 .r3 .r4, st .r3 fUsed]

/-- Without a g, a window shorter than `generatorAttempts` candidates ran out. -/
def gShort : Prog isa :=
  .seq (.block ([ld .r3 fHsLen] ++ shl .r4 7 ++ ltR))
    (.ite (.zero .d .r0) (.block (stImm fStatus 2)) (.block []))

/-- g over the window: `fG` := 1, or 2 if no `h` gives one, with at least
`p_len` octets left before each. -/
def gPart : Prog isa := seqs [
  .block [ld .r3 fHs, st .r3 fH, ld .r3 fHsLen, st .r3 fHLeft], .block (stImm fG 4),
  .loop (seqs [.block ([ld .r3 fHLeft, ld .r4 fPL] ++ ltR),
    .ite (.zero .d .r0) (.block (stImm fG 2))
      (seqs [g.gStep, .block [ld .r4 fPL, ld .r3 fH, .add .r3 .r3 .r4, st .r3 fH, ld .r3 fHLeft,
        .sub .r3 .r3 .r4, st .r3 fHLeft]]),
    .block (cmpF fG 4)]) (.zero .d .r0)]

/-- `r := 2 p_len + q_len`, the length of p||q||g. -/
def outLenR (r : Reg) : List Instr := [ld r fPL, .add r r r, .addi r r g.qLen]

/-- p||q||g, checked: `fStatus` := 1 if it passes. -/
def checkPart : Prog isa := seqs [
  copyP [scr .r3 sPBE] [scr .r4 sPacked],
  copyN [scr .r3 sQ] [ld .r4 fPL, .add .r4 .r4 .r28, .addi .r4 .r4 sPacked] g.qLen,
  copyP [scr .r3 sG] [ld .r4 fPL, .add .r4 .r4 .r28, .addi .r4 .r4 (sPacked + g.qLen)],
  .block ([scr .r3 sPacked] ++ g.outLenR .r4 ++ [ld .r5 fPL, .li .r6 g.qLen, ld .r7 fWB, ld .r8 fWW]),
  .call g.checkName g.checkCode,
  .block [.lsr .w .r3 .r3 0, .subi .r0 .r3 1],
  .ite (.zero .d .r0) (.block (stImm fStatus 1)) (.block [])]

/-- A seed. -/
def attempt : Prog isa := seqs [
  g.qPart, .block (cmpF fRes 0),
  .ite (.zero .d .r0) (.block (stImm fStatus 2))
    (seqs [.block (cmpF fRes 1),
      .ite (.zero .d .r0)
        (seqs [g.pPart, .block (cmpF fP 0),
          .ite (.zero .d .r0) (.block (stImm fStatus 2))
            (seqs [.block (cmpF fP 1),
              .ite (.zero .d .r0)
                (seqs [gWindow, g.gPart, .block gUsed, .block (cmpF fG 1),
                  .ite (.zero .d .r0) g.checkPart gShort])
                (.block [])])])
        (.block [])])]

/-- The next seed starts at the cursor, its witnesses after it. -/
def seedStart : List Instr :=
  [ld .r3 fWit, ld .r4 fC, .add .r3 .r3 .r4, st .r3 fSeed, .addi .r4 .r4 g.qLen, st .r4 fUsed]

/-- A rejected seed: the cursor past it, one seed fewer left. -/
def rejected : List Instr := [ld .r3 fUsed, st .r3 fC, ld .r3 fSeedLeft, .subi .r3 .r3 1, st .r3 fSeedLeft]

/-- The seeds, one at a time, until a domain passes (`fStatus` = 1), `rand`
runs out (2) or the seeds do (3). -/
def search : Prog isa := seqs [
  .block (padInit g.qLen),
  .loop (seqs [.block (cmpF fSeedLeft 0),
    .ite (.zero .d .r0) (.block (stImm fStatus 3))
      (seqs [.block ([ld .r3 fWitLen, ld .r4 fC, .sub .r3 .r3 .r4, .li .r4 g.qLen] ++ ltR),
        .ite (.zero .d .r0) (.block (stImm fStatus 2))
          (seqs [.block g.seedStart, g.attempt, .block (cmpF fStatus 0),
            .ite (.zero .d .r0) (.block rejected) (.block [])])]),
    .block (cmpF fStatus 0)]) (.zero .d .r0)]

/-- The result's words into the header: `used` from the header word `u`, the
status `v`, `state[0]` from `r5` and `state[3]` from `r6`. -/
def results (u v : Nat) : List Instr := [ld .r3 u, st .r3 fRU, .li .r3 v, st .r3 fRet, st .r5 fR0, st .r6 fR3]

/-- Exhausted: no seeds left, no request, nothing past the cursor used. -/
def exhausted : List Instr := [.li .r5 0, .li .r6 0] ++ results fC 3

/-- `rand` ran out at the cursor: exhausted if the octets left reach the
budget; else the seeds left, and the next tape's length, twice the octets
left, at least `256 p_len` and at most the budget. -/
def ranOut : Prog isa := seqs [
  .block ([ld .r3 fWitLen, ld .r4 fC, .sub .r3 .r3 .r4] ++ budget ++ ltR),
  .ite (.zero .d .r0)
    (seqs [.block (shl .r4 8 ++ ltR),
      .ite (.zero .d .r0) (.block [.addi .r3 .r4 0]) (.block []),
      .block ([.add .r3 .r3 .r3] ++ budget ++ ltR),
      .ite (.zero .d .r0) (.block []) (.block [.addi .r3 .r4 0]),
      .block ([.addi .r6 .r3 0, ld .r5 fSeedLeft] ++ results fC 0)])
    (.block exhausted)]

/-- The result's words to `state` and `used`, and the status into `r3`. -/
def writeBack : List Instr :=
  [ld .r3 fStP, ld .r4 fR0, .store .d .r4 .r3 0, ld .r4 fR3, .store .d .r4 .r3 24, ld .r3 fUsedP, ld .r4 fRU,
    .store .d .r4 .r3 0, ld .r3 fRet]

/-- The result: its words into the header; p||q||g to `out` for status 1,
else zeros; then the words to `state` and `used`, and the status. -/
def finish : Prog isa := seqs [
  .block (cmpF fStatus 1),
  .ite (.zero .d .r0) (.block ([.li .r5 0, .li .r6 0] ++ results fUsed 1))
    (seqs [.block (cmpF fStatus 2), .ite (.zero .d .r0) ranOut (.block exhausted)]),
  .block (cmpF fStatus 1),
  .ite (.zero .d .r0) (copyL [scr .r3 sPacked] [ld .r4 fOut] (g.outLenR .r5))
    (seqs [.block ([ld .r3 fOut] ++ g.outLenR .r5), zeroN]),
  .block writeBack]

def generate : Prog isa := .seq g.search g.finish

end Geo

/-! ## Entry -/

/-- The words `entry` stores into the header (through `r8`, `scratch`): our
return address, our caller's registers, `out`, `used`, `rand` and its
length, `state`, the seeds left; the cursor at 0, searching. -/
def entryStores : List (Reg × Nat) :=
  [(.r0, fLR)] ++ saved.zipIdx.map (fun (r, i) => (r, fSave + 8 * i)) ++
    [(.r3, fOut), (.r5, fUsedP), (.r6, fWit), (.r7, fWitLen), (.r10, fStP), (.r11, fSeedLeft), (.r4, fC),
      (.r4, fStatus)]

/-- The words of the modulus's width `p_len` (in `r12`) into `r3`–`r6`,
once `entryStores` has saved those: `p_len / 4`, `S + kB p_len`,
`S + wB p_len` and `wWords p_len`. -/
def widthRegs : List Instr :=
  [.lsr .d .r3 .r12 2,
    .li .r4 28, .mul .r4 .r4 .r12, .add .r4 .r4 .r8, .addi .r4 .r4 (kB 0),
    .li .r5 43, .mul .r5 .r5 .r12, .add .r5 .r5 .r8, .addi .r5 .r5 (wB 0),
    .li .r6 469, .mul .r6 .r6 .r12, .lsr .d .r6 .r6 3, .addi .r6 .r6 512]

/-- Where `entry` stores them, and `p_len`, in the header. -/
def widthStores : List (Reg × Nat) := [(.r12, fPL), (.r3, fPL4), (.r4, fKB), (.r5, fWB), (.r6, fWW)]

/-- Our return address into `r0`, `state[0]` into `r11`, `state[1]` (the
modulus's width) into `r12`, 0 into `r4`; the stores of `entryStores`, then
the words of the width (`widthRegs`, `widthStores`); `r28` := `scratch`. -/
def entry : List Instr :=
  [.mflr .r0, .load .d .r11 .r10 0, .load .d .r12 .r10 8, .li .r4 0] ++
    entryStores.map (fun p => .store .d p.1 .r8 p.2) ++ widthRegs ++
    widthStores.map (fun p => .store .d p.1 .r8 p.2) ++ [.addi .r28 .r8 0]

/-- Our caller's registers but `r28`, and where they are in the header. -/
def restoreLoads : List (Reg × Nat) := (saved.zipIdx.map fun (r, i) => (r, fSave + 8 * i)).take 18

/-- Our return address and our caller's registers back, `r28` last. -/
def restore : List Instr :=
  [ld .r0 fLR, .mtlr .r0] ++ restoreLoads.map (fun p => .load .d p.1 .r28 p.2) ++ [ld .r28 (fSave + 8 * 18)]

/-- The two geometries, by the modulus's width (in `r12`): `g1` for 1024
bits, `g2` for the others. -/
def dispatch (g1 g2 : Geo) : Prog isa :=
  .seq (.block [.subi .r0 .r12 128]) (.ite (.zero .d .r0) g1.generate g2.generate)

/-- `vg_dsa_parameter_search`. -/
def code (g1 g2 : Geo) : Prog isa :=
  .seq (.block entry) (.seq (dispatch g1 g2) (.block restore))

/-! ## `vg_dsa_parameter_search_init` -/

/-- `state` (`r3`) := `[4096, p_len, 32769 p_len, 512 p_len]`, and 1. -/
def initWords : List Instr :=
  [.li .r5 4096, .store .d .r5 .r3 0, .store .d .r4 .r3 8, .lsl .r5 .r4 15, .add .r5 .r5 .r4,
    .store .d .r5 .r3 16, .lsl .r5 .r4 9, .store .d .r5 .r3 24, .li .r3 1]

/-- `state` := zeros, and 0. -/
def initZeros : List Instr :=
  [.li .r5 0, .store .d .r5 .r3 0, .store .d .r5 .r3 8, .store .d .r5 .r3 16, .store .d .r5 .r3 24, .li .r3 0]

/-- `vg_dsa_parameter_search_init(state, p_len)`. -/
def init : Prog isa :=
  .seq (.block [.subi .r0 .r4 128])
    (.ite (.zero .d .r0) (.block initWords)
      (.seq (.block [.subi .r0 .r4 256])
        (.ite (.zero .d .r0) (.block initWords)
          (.seq (.block [.subi .r0 .r4 384])
            (.ite (.zero .d .r0) (.block initWords) (.block initZeros))))))

end VG.Impl.Dsa.PPC64LE.Generation
