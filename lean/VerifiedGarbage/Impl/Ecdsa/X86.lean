module

public import VerifiedGarbage.Impl.Weierstrass.X86.TCombJ
public import VerifiedGarbage.Impl.Weierstrass.X86.TCombC
public import VerifiedGarbage.Impl.Weierstrass.X86.TCombS
public import VerifiedGarbage.Impl.Weierstrass.CombForm
public import VerifiedGarbage.Impl.Weierstrass.X86.LadderP
public import VerifiedGarbage.Impl.Weierstrass.X86.InvCfg
public import VerifiedGarbage.Impl.Weierstrass.X86.ScalarPower
public import VerifiedGarbage.Spec.Weierstrass
public import VerifiedGarbage.Spec.Ecdsa
public import VerifiedGarbage.Impl.Weierstrass.Layout.Mul
public import VerifiedGarbage.Impl.Weierstrass.TCombWords

/-!
# ECDSA signing on x86 (32-bit)

`vg_ecdsa_<curve>_sign(out, d, digest, k, scratch) -> eax` (cdecl: the
arguments at `[esp + 4]` to `[esp + 20]`), for a curve whose field elements
and scalars are `n` 64-bit words (`2n` 32-bit words; `n = 4` for the 256-bit
curves), from the code of `Impl/Weierstrass/X86.lean`, as on x86-64
(`Impl/Ecdsa/X86_64.lean`):

1. the callee-saved registers are saved in the working space, whose base is
   then `edi`; `k`, `d` and the hash are read big-endian into slots, and the
   constants (the moduli, `a`, `3b`, `G` and Montgomery's ones in
   Montgomery form, `R² mod n`, and the exponents `p - 2` and `n - 2`) are
   stored as immediates;
2. the bits of `k`, `p - 2` and `n - 2` are expanded into tables;
3. `R = [k]G` by the ladder from `R = O = (0 : 1 : 0)` (for coordinates of
   at most 6 words, calling the point functions,
   `Impl/Weierstrass/X86/LadderP.lean`), or, for a curve with a comb's
   tables (`CombData`), by the comb (`Impl/Weierstrass/X86/TComb.lean`), then
   `x = X Z^(p-2)` (Montgomery's form left by a multiplication by 1) and
   `r = x mod n` (a conditional subtraction, as `x < p < 2n`);
4. `s = k^(n-2) (e + r d) mod n`, in Montgomery form modulo `n`, then left;
5. the flag: `d` and `k` in `[1, n-1]`, `r ≠ 0` and `s ≠ 0`, as a mask, which
   selects `r ‖ s` or zeros for `out` (big-endian), and is returned as 0 or 1.

The field arithmetic is calls of the functions of `p` and `n`
(`Proof/Weierstrass/MontContract.lean`, `Impl/Weierstrass/X86/Mont.lean`), which use
the `64 n` bytes below byte 4096 for themselves; every slot is below them,
and the tables of bits are past byte 4096. `R = O` (impossible for `k` in
`[1, n-1]`) gives `Z = 0`, so `x = 0` and `r = 0`, as the specification
says. Everything is computed whatever the flag, and only
the pointers may affect timing.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.X86

open VG.X86 VG.Impl.Mont.X86 VG.Impl.Mont VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass

/-- `-m⁻¹ mod 2⁶⁴`, for odd `m`, by Newton's iteration. -/
def minv (m : Nat) : Nat :=
  let inv := (List.range 6).foldl (fun x _ => x * ((2 + 2 ^ 64 - m * x % 2 ^ 64) % 2 ^ 64) % 2 ^ 64) 1
  (2 ^ 64 - inv) % 2 ^ 64

/-- The working space: the saved registers in bytes `[0, 16)`, the copy
of a modulus the inversions' shared function reads in `[16, 48)` (`invMod`),
the comb's table address at byte 60 (`combPtr`), then slots of `n` words
(`slot n i`) from byte 64, then the inversions' table
(`invAt`), then the field arithmetic's own working space (its `64 n` bytes
below byte 4096), then the tables of bits (`bitsAt`). -/
def slot (n i : Nat) : Nat := 64 + 8 * n * i

/-! Slot numbers. -/
def MP := 0
def MN := 1
def TMP := 2
def ZERO := 3
def ONE := 4
def ONEP := 5
def AP := 6
def B3P := 7
def GX := 8
def GY := 9
def R2N := 10
def ONEN := 11
def EXPP := 12
def EXPN := 13
def RX := 14
def RY := 15
def RZ := 16
def DX := 17
def DY := 18
def DZ := 19
def TX := 20
def TY := 21
def TZ := 22
def T0 := 23
def T1 := 24
def T2 := 25
def T3 := 26
def T4 := 27
def T5 := 28
def ACC := 29
def PT := 30
def K := 31
def D := 32
def E := 33
def XM := 34
def X := 35
def RR := 36
def KM := 37
def RM := 38
def DM := 39
def EM := 40
def TT := 41
def SM := 42
def SS := 43
def FLAG := 44
/-- The number of slots. -/
def nslots := 45

/-- The table of the bits of `k` (`j = 0`), `p - 2` (1) and `n - 2` (2):
past byte 4096, after the field arithmetic's own working space. -/
def bitsAt (n j : Nat) : Nat := 4096 + (64 * n + 4) * j

/-- The batched inversions' space: after the slots. -/
def invAt (n : Nat) : Nat := slot n nslots

/-- Where the inversions' shared function reads the modulus, for four words:
bytes 16 to 47, between the saved registers and the comb's table address
(`combPtr`), which nothing else uses. -/
def invMod : Nat := 16

/-- Where the inversions' shared function reads the modulus: for six words,
whose modulus does not fit below the comb's table address, the start of the
inversions' space (`invAt`); for nine, whose inversions' space does not fit
below the field arithmetic's own working space, past the three tables of bits
(`bitsAt n 3`); else `invMod`. -/
def invSm (n : Nat) : Nat := if n = 6 then invAt n else if n = 9 then bitsAt n 3 else invMod

/-- The batched inversions' table (`InvCfg.tbl`): the inversions' space, past the
copy of the modulus for six and nine words (`invSm`). -/
def invTbl (n : Nat) : Nat := if n = 6 then invAt n + 8 * n else if n = 9 then bitsAt n 3 + 8 * n else invAt n

/-- The arguments the setup reads: the working space, `k`, `d` and the hash
(the functions built on the signature's code read some of them from the same
argument), and the slot, if any, holding a hash to shift. -/
structure Args where
  sc : Nat
  k : Nat
  d : Nat
  e : Nat
  hs : Option Nat
  /-- Whether the function reads the table of `k`'s bits. -/
  t₀ : Bool := true
  /-- Whether it reads the table of `p - 2`'s bits, where the curve's
  `Z^(p-2)` reads one (`Cfg.readsP`). -/
  t₁ : Bool := true
  /-- Whether it reads the table of `n - 2`'s bits, where the curve's
  `k^(n-2)` reads one (`Cfg.readsN`). -/
  t₂ : Bool := true
  /-- Whether it reads the table of `p - 2`'s bits only for a curve with
  `p > 2 n` or `p < n` (verification's, which compares projective
  coordinates otherwise). -/
  proj : Bool := false

/-- The signature's: `(out, d, digest, k, scratch)`, shifting the hash in
`E`. -/
abbrev Args.sign : Args := { sc := 4, k := 3, d := 1, e := 2, hs := some E }

/-- The offset from `esp` of the argument holding the working space, which
the ladder's calls of the point functions read it again from
(`Impl/Weierstrass/X86/LadderP.lean`). -/
abbrev Args.ao (A : Args) : Nat := 4 + 4 * A.sc

/-- A fixed-base comb's digit width, affine tables, offset point and symbol,
and which comb reads them: the one with Booth's digits and Jacobian mixed
additions (`TCombJ.lean`: for `a = -3`, and scalars of as many bits as the
order of `G`), or the one by complete additions (`TComb.lean`: any curve). -/
structure CombData where
  w : Nat
  tbl : List (List (Nat × Nat))
  start : Nat × Nat
  tsym : String
  jac : Bool := true
  /-- Hamburg's signed comb in two rounds (`Cfg.hcombCfg`), with no Booth's
  digits: `tbl` is its `Cfg.hamNc w` tables. -/
  ham : Bool := false

/-- A curve as the code has it: `n` words, its parameters, the functions
of its arithmetic modulo `p` and `n` (`SP`, `SN`), and an optional
fixed-base comb. -/
structure Cfg where
  n : Nat
  C : Spec.Weierstrass.Curve
  SP : Impl.Weierstrass.Mont.Modulus
  SN : Impl.Weierstrass.Mont.Modulus
  comb : Option CombData := none
  /-- The curve whose `vg_<curve>_mul` (`Proof/Weierstrass/MulContract.lean`) computes
  `[k]Q` (`mulFn`), which the signature, the public key, ECDH and
  verification call (`gen`, `qMul`), if any; else they run the ladder inline. -/
  mul : Option Impl.Weierstrass.Mul.Curve := none
  /-- Whether `Z^(p-2)` and `k^(n-2)` are by batched divsteps
  (`Impl/Weierstrass/X86/Inv.lean`, for a curve of four, six or nine words:
  `Cfg.divs`), else by the powers. -/
  divsteps : Bool := false
  /-- Whether Hamburg's comb runs in four rounds of half as many combs, with
  the top comb's rows scaled by `2`, `4` and `8` after the combs' rows in its
  table, so that the tops' accumulator is not doubled (`TCombCfg.combC`): its
  `N` bits are the two rounds' (`Cfg.hamN`). -/
  hc4 : Bool := false
  /-- For Hamburg's comb, `(J, w')` where it is the comb of `TCombCfg.combS`
  (`Cfg.scomb`): in each of two rounds, `J` combs of the table's teeth and a
  top comb of `w'`, into one XYZZ accumulator, the comb's table its `J` rows
  and the top comb's. -/
  short : Option (Nat × Nat) := none
  /-- For that comb, `(e, x, y)` where its last addition fails for the scalars
  `e` and `n - e` (and no other below `n`), with `[e]G = (x, y)`: the code sets
  `R` to `[e]G` or `[n - e]G` for them after the comb (`Cfg.sFix`). -/
  fix : Option (Nat × Nat × Nat) := none
  /-- Whether the comb's rows are selected from its counter's low byte alone
  (`TCombCfg.rowR`), for rows whose bytes `2²²` times are not a multiple of `2³²`. -/
  rowR : Bool := false
  /-- Whether that comb weaves each full addition with the next comb's selection and runs its
  rounds as one loop (`TCombCfg.combSW`, its row's address kept past `Cfg.sPtr`). -/
  woven : Bool := false
  /-- Whether that comb, not woven, runs its rounds as one loop (`TCombCfg.combSL`), each comb's
  code once. -/
  looped : Bool := false
  /-- Whether that comb, its top comb as wide as the others (`w' = w`), runs `J + 1` combs of `w`
  teeth in each round, the rounds one loop (`TCombCfg.combSF`, of the configuration of `J + 1`
  combs and no top comb). -/
  folded : Bool := false
  /-- Whether the comb's scans of its table are calls of shared functions (`TCombCfg.selFn`). -/
  selFn : Bool := false
  /-- Whether the setup's constants and tables of bits, `Z^(p-2)` and the
  checks of a public key are internal functions that the functions running
  them call (`vg_<curve>_setup`, `vg_<curve>_inv_mod_p`,
  `vg_<curve>_check_key`), rather than code of their own in each. -/
  calls : Bool := false

/-- The number of 64-bit words, as a name's digit (`Nat.repr` would not
reduce where the code is evaluated as a literal), for the functions every
curve of `n` words shares. -/
def wordsTag : Nat → String
  | 3 => "3" | 4 => "4" | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8" | 9 => "9" | _ => "n"

namespace Cfg

variable (c : Cfg)

/-- `R = 2^(64 n)`. -/
def R : Nat := 2 ^ (64 * c.n)

/-- The bits of the hash's `len` bytes that are not `e`'s: `8 len - N`, for
`N` the bits of `n` (0 but for P-521's 7). -/
def sh : Nat := 8 * c.C.len - Spec.Ecdsa.nBits c.C

/-- `x R mod p`. -/
def mont (x : Nat) : Nat := x * c.R % c.C.p

def sl (i : Nat) : Nat := slot c.n i

def MP' : Mod where
  n := c.n
  mo := c.sl MP
  tmp := c.sl TMP
  minv := BitVec.ofNat 64 (minv c.C.p)
def MN' : Mod := { n := c.n, mo := c.sl MN, tmp := c.sl TMP, minv := BitVec.ofNat 64 (minv c.C.n) }

def pt (x y z : Nat) : Pt := ⟨c.sl x, c.sl y, c.sl z⟩

def rcbSlots : RcbSlots := ⟨c.sl AP, c.sl B3P, c.sl T0, c.sl T1, c.sl T2, c.sl T3, c.sl T4, c.sl T5⟩

def ladderCfg : LadderCfg where
  M := c.MP'
  S := c.rcbSlots
  G := c.pt GX GY ONEP
  R := c.pt RX RY RZ
  D := c.pt DX DY DZ
  T := c.pt TX TY TZ
  bits := bitsAt c.n 0
  nbits := 64 * c.n

/-- The number of signed windows covering the scalar. -/
def combJ (w : Nat) : Nat := (64 * c.n + w - 1) / w

/-- The comb's pointer is in the unused tail of the saved-register header. -/
def combPtr : Nat := 60

def combCfg (d : CombData) : TCombCfg where
  M := c.MP'
  S := { c.rcbSlots with b3 := c.sl EM }
  A := c.pt RX RY RZ
  E := c.pt TX TY TZ
  D := c.pt DX DY DZ
  neg := c.sl PT
  zero := c.sl ZERO
  bits := bitsAt c.n 0
  kbytes := 64 * c.n
  tsym := d.tsym
  w := d.w
  J := c.combJ d.w
  start := (c.mont d.start.1, c.mont d.start.2)
  one := c.mont 1
  F := c.SP
  ptr := combPtr
  rowR := c.rowR
  selFn := c.selFn

/-- Whether Hamburg's comb covers only the `8 len` bits of the curve's
scalars (`Cfg.hamNc`), where they are shorter than their `64 n` bits: `B = k + c₀`
for a scalar of `len` bytes, or (`combRed`) `(k mod n) + c₀`. -/
def combShort : Bool :=
  match c.comb with
  | none => false
  | some d => d.ham && decide (8 * c.C.len < 64 * c.n)

/-- The combs of each of the two rounds of Hamburg's comb of `w` teeth: its
`N = 2 w nc` bits are more than `k`'s `64 n`, so that `B = k + c₀ < 2^N` for
any `k < 2^(64 n)` (`c₀ < 2^(N-1)`), or, for short scalars (`combShort`), at
least their `8 len`. -/
def hamNc (w : Nat) : Nat :=
  if c.combShort then (8 * c.C.len + 2 * w - 1) / (2 * w) else (64 * c.n + 2 * w) / (2 * w)

/-- The bits of Hamburg's comb of `w` teeth. -/
def hamN (w : Nat) : Nat := 2 * w * c.hamNc w

/-- Where Hamburg's comb reads the bits of `B`: past the table of the bits of
`n - 2`, ending at a multiple of four bytes. -/
def sBits (N : Nat) : Nat := bitsAt c.n 3 + (4 - N % 4) % 4

/-- Where Hamburg's comb of `w` teeth reads the bits of `B`. -/
def hamBits (w : Nat) : Nat := c.sBits (c.hamN w)

/-- Hamburg's comb, on the comb's layout, reading `B`'s bits at `hamBits`. -/
def hcombCfg (d : CombData) : TCombCfg :=
  { c.combCfg d with bits := c.hamBits d.w, kbytes := c.hamN d.w, J := 2 * c.hamNc d.w }

/-- Whether Hamburg's comb takes `k mod n` first (`Cfg.hPrep`, for `k < 2 n`):
for short scalars (`combShort`) whose `8 len` bits the comb's `N` covers
without one to spare, so that `B = k + c₀` could reach `2^N`. -/
def combRed : Bool :=
  match c.comb with
  | none => false
  | some d => c.combShort && decide (c.hamN d.w ≤ 8 * c.C.len)

/-- `c₀ = (2^N - 1 - n) / 2`. -/
def hC0 (N : Nat) : Nat := (2 ^ N - 1 - c.C.n) / 2

/-- Where `Cfg.hPrep` keeps a number's `n` words, for its bits, when it takes
`k mod n`: past the `64 n + 4` bytes of the fourth table of bits. -/
def hWords : Nat := bitsAt c.n 3 + 64 * c.n + 4

/-- The `N` bits of `B = (k mod n) + c₀` at `sBits N`, for `k < 2 n`: the
bits of `T = k + 2^(64 n) - n` to the working space (`hadd`, from those of
`2^(64 n) - n`), whose carry is `k ≥ n`, by which `hsel` keeps `T`'s or takes
`k`'s, and `c₀`'s bits (`n` words) at `sBits N`, to which they are added. -/
def prepRed (N : Nat) : Prog isa :=
  .seq (.block (setConst c.n c.hWords (2 ^ (64 * c.n) - c.C.n))) <|
  .seq (bits c.hWords (Mont.own c.n) (8 * c.n)) <|
  .seq (.block [.mov .ecx (.imm 0)]) <|
  .seq (hadd (some (bitsAt c.n 0)) (Mont.own c.n) (64 * c.n)) <|
  .seq (hsel (bitsAt c.n 0) (Mont.own c.n) (64 * c.n)) <|
  .seq (.block (setConst c.n c.hWords (c.hC0 N))) <|
  .seq (bits c.hWords (c.sBits N) (8 * c.n)) <|
  .seq (.block [.mov .ecx (.imm 0)]) (hadd (some (Mont.own c.n)) (c.sBits N) N)

/-- The bits of `B = k + c₀` at `hamBits w`, from those of `k`: `c₀`'s (`n + 1`
words in the working space) to `hamBits w`, then `k`'s added to its first `64 n`, and the
carry to the rest. Where the comb takes `k mod n` first (`combRed`, `k < 2 n`),
the bits of `T = k + 2^(64 n) - n` go to the working space (`hadd`, from those of
`2^(64 n) - n`), whose carry is `k ≥ n`, by which `hsel` keeps `T`'s or takes
`k`'s, and `c₀`'s are added to them at `hamBits w`, its `N` bits. For short
scalars otherwise (`combShort`), `c₀`'s bits (`n` words in the working space)
go to `hamBits w`, and `k`'s are added to its `N` bits. -/
def hPrep (w : Nat) : Prog isa :=
  if c.combRed then c.prepRed (c.hamN w)
  else if c.combShort then
    .seq (.block (setConst c.n (Mont.own c.n) (c.hC0 (c.hamN w)))) <|
    .seq (bits (Mont.own c.n) (c.hamBits w) (8 * c.n)) <|
    .seq (.block [.mov .ecx (.imm 0)]) (hadd (some (bitsAt c.n 0)) (c.hamBits w) (c.hamN w))
  else
  .seq (.block (setConst (c.n + 1) (Mont.own c.n) (c.hC0 (c.hamN w)))) <|
  .seq (bits (Mont.own c.n) (c.hamBits w) (8 * (c.n + 1))) <|
  .seq (.block [.mov .ecx (.imm 0)]) <|
  .seq (hadd (some (bitsAt c.n 0)) (c.hamBits w) (64 * c.n))
    (hadd none (c.hamBits w + 64 * c.n) (c.hamN w - 64 * c.n))

def combWords (d : CombData) : List (BitVec 64) := tcombWords c.n c.R c.C.p d.tbl

/-- Whether the curve has the comb with Booth's digits and Jacobian additions. -/
def combJac : Bool :=
  match c.comb with
  | none => false
  | some d => d.jac

def combConsts : List (String × List (BitVec 64)) :=
  match c.comb with
  | none => []
  | some d => [(d.tsym, c.combWords d)]

/-- Obtain the table address before setup; restore ESP before reading cdecl
arguments. The saved EIP is popped into the caller-saved ECX. -/
def tableAddr : Prog isa :=
  match c.comb with
  | none => .block []
  | some d => .frame (.symPush .eax d.tsym) (.block []) (.pop .ecx 1)

/-- The formulas of Hamburg's comb's additions, by the curve's `a`. -/
def combForm : CombForm := CombForm.ofA c.C.p c.C.a

/-- Hamburg's comb of the curve's form: for `a = -3`, with one Jacobian
accumulator and incomplete additions (`TCombCfg.combB`, or in four rounds with
the tops undoubled, `TCombCfg.combC`, for `hc4`), else with complete additions
(`TCombCfg.combH`). -/
def hcomb (d : CombData) : Prog isa :=
  if c.hc4 then (c.hcombCfg d).combC 4 (c.hamNc d.w / 2) c.combForm else
  match c.combForm with
  | .m3 => (c.hcombCfg d).combB 2 (c.hamNc d.w) c.combForm
  | _ => (c.hcombCfg d).combH 2 (c.hamNc d.w) c.combForm

/-- The bits of the comb of `TCombCfg.combS`, `J` combs of `w` teeth and a top
comb of `w'` in each of its two rounds. -/
def sN (w J w' : Nat) : Nat := 2 * (w * J + w')

/-- Where it keeps its top comb's row's address: the word past the bits of
`prepRed`'s numbers. -/
def sPtr : Nat := bitsAt c.n 3 + 64 * c.n + 64

/-- Its bits: those of `B = (k mod n) + c₀` (`prepRed`), and a zero past them,
which its top comb's last digit of round `1` reads as its digit's top half's
byte. -/
def sPrep (N : Nat) : Prog isa :=
  .seq (c.prepRed N) (.block [.mov .eax (.imm 0), .store8 (sc (c.sBits N + N)) .al])

/-- Its configuration: the comb's layout, its `2 J` combs of the table's `w`
teeth reading `2 w J` bits at `sBits`. -/
def scombCfg (d : CombData) (J w' : Nat) : TCombCfg :=
  { c.combCfg d with bits := c.sBits (sN d.w J w'), kbytes := 2 * d.w * J, w := d.w, J := 2 * J }

/-- The comb of `TCombCfg.combS`, `(J, w')`, of `TCombCfg.combSW` (`woven`), of
`TCombCfg.combSL` (`looped`), or of `TCombCfg.combSF` (`folded`, for `w' = w`). -/
def scomb (d : CombData) (J w' : Nat) : Prog isa :=
  if c.woven then (c.scombCfg d J w').combSW J w' c.sPtr (c.sPtr + 4)
  else if c.looped then (c.scombCfg d J w').combSL J w' c.sPtr
  else if c.folded then (c.scombCfg d (J + 1) 0).combSF (J + 1) else (c.scombCfg d J w').combS J w' c.sPtr

/-- The four bytes `4 i` to `4 i + 3` of the table of the bits of `v`, as a
word: its bits `4 i` to `4 i + 3`, one a byte. -/
def bitWord (v i : Nat) : Nat :=
  (v >>> (4 * i)) % 2 + (v >>> (4 * i + 1)) % 2 * 256 + (v >>> (4 * i + 2)) % 2 * 65536 +
    (v >>> (4 * i + 3)) % 2 * 16777216

/-- `eax |=` the `xor` of the `k` words at `o` with those of the table of the
bits of `v` from its word `i`, through `edx`. -/
def eqSteps (v : Nat) : Nat → Nat → Nat → List Instr
  | 0, _, _ => []
  | k + 1, o, i => [.mov .edx (.mem (sc o)), .alu .xor .edx (.imm (BitVec.ofNat 32 (bitWord v i))),
      .alu .or .eax (.reg .edx)] ++ eqSteps v k (o + 4) (i + 1)

/-- `ecx` all ones iff the table of `N` bits at `sBits N` is `v`'s, else zero:
the `or` of its words' `xor`s with `v`'s, in `eax`, then the complement of its
mask of being nonzero; through `edx`. -/
def sEq (N v : Nat) : List Instr :=
  .mov .eax (.imm 0) :: eqSteps v (N / 4) (c.sBits N) 0 ++
    [.mov .ecx (.imm 0), .alu .sub .ecx (.reg .eax), .alu .sbb .ecx (.reg .ecx), .alu .xor .ecx (.imm (-1))]

/-- After the comb, for `B = k + c₀` at `sBits N`: `R = (x : y : 1)` where
`k = e`, then `R = (x : -y : 1)` where `k = n - e`, in Montgomery's form, by
the masks of `sEq` and `D` set to those points. -/
def sFix (N e x y : Nat) : List Instr :=
  c.sEq N (e + c.hC0 N) ++ setConst c.n (c.sl DX) (c.mont x) ++ setConst c.n (c.sl DY) (c.mont y) ++
    setConst c.n (c.sl DZ) (c.mont 1) ++ selPt c.n (c.pt RX RY RZ) (c.pt RX RY RZ) (c.pt DX DY DZ) ++
  c.sEq N (c.C.n - e + c.hC0 N) ++ setConst c.n (c.sl DY) (c.mont (c.C.p - y)) ++
    selPt c.n (c.pt RX RY RZ) (c.pt RX RY RZ) (c.pt DX DY DZ)

/-- The curve's comb, with what its addition reads in `EM` (`b`, or `3b` for
the complete addition; for Hamburg's comb, its form's `CombForm.b3`): the code
of `vg_<curve>_comb`. Hamburg's comb first writes the bits of `B = k + c₀`
(`hPrep`). -/
def combBody (d : CombData) : Prog isa :=
  if d.ham then .seq (.block (setConst c.n (c.sl EM) (c.mont (c.combForm.b3 c.C.b))))
    (match c.short with
      | some (J, w') => .seq (c.sPrep (sN d.w J w'))
        (match c.fix with
          | none => c.scomb d J w'
          | some (e, x, y) => .seq (c.scomb d J w') (.block (c.sFix (sN d.w J w') e x y)))
      | none => .seq (c.hPrep d.w) (c.hcomb d))
  else if d.jac then .seq (.block (setConst c.n (c.sl EM) (c.mont c.C.b))) (c.combCfg d).combJ
  else .seq (.block (setConst c.n (c.sl EM) (c.mont (3 * c.C.b)))) (c.combCfg d).comb

/-- The name of the internal function of the curve's comb. -/
def combName : String := s!"vg_{c.SP.curve}_comb"

/-- The fixed-base multiplication, after setup saved the table pointer: the
ladder, or a call of the curve's comb (`combBody`), an internal function that
the public key, the signature and verification share. It keeps the working
space in `edi`, as its caller has it, and takes no argument. -/
def gMul : Prog isa :=
  match c.comb with
  | none => ladder c.ladderCfg c.SP
  | some d => .call c.combName (c.combBody d)

def powP : PowCfg := ⟨c.MP', c.sl ACC, c.sl PT, c.sl RZ, c.sl ONEP, bitsAt c.n 1, 64 * c.n⟩
def powN : PowCfg := ⟨c.MN', c.sl ACC, c.sl PT, c.sl KM, c.sl ONEN, bitsAt c.n 2, 64 * c.n⟩

def invP : InvCfg := InvCfg.ofMod c.MP' c.SP (c.sl ACC) (c.sl RZ) (invTbl c.n) (invSm c.n) c.C.p
def invN : InvCfg := InvCfg.ofMod c.MN' c.SN (c.sl ACC) (c.sl KM) (invTbl c.n) (invSm c.n) c.C.n

/-- Whether the inversions are by batched divsteps: where the curve says so
(`divsteps`), for four, six or nine words. -/
def divs : Bool := (c.n == 4 || c.n == 6 || c.n == 9) && c.divsteps

/-- Whether `pPow` reads the table of the bits of `p - 2`: neither by
divsteps nor by an addition chain (`powField`). -/
def readsP : Bool :=
  !c.divs && !decide (c.C.p = p256Prime) && !decide (c.C.p = Impl.Weierstrass.X86.Mont.p521Prime)

/-- Whether `nPow` reads the table of the bits of `n - 2`: not by divsteps. -/
def readsN : Bool := !c.divs

/-- Whether the functions of the arguments `A` write the table of `p - 2`'s
bits: where they read it. -/
def tab₁ (A : Args) : Bool :=
  A.t₁ && c.readsP && !(A.proj && decide (c.C.n < c.C.p ∧ c.C.p ≤ 2 * c.C.n))

/-- Whether they write the table of `n - 2`'s bits. -/
def tab₂ (A : Args) : Bool := A.t₂ && c.readsN

/-- Batched divsteps invert field elements of four, six or nine words, where
the curve says so (`divs`). -/
def pPow : Prog isa := if c.divs = true then c.invP.inv (if c.n = 6 then "vg_inv384_mod_p" else if c.n = 9 then "vg_inv521_mod_p" else "vg_inv256_mod_p") else
  if c.calls then .call s!"vg_{c.SP.curve}_inv_mod_p" (powField c.powP c.SP c.C.p) else powField c.powP c.SP c.C.p

/-- Batched divsteps invert scalars of four, six or nine words, where the curve
says so (`divs`). -/
def nPow : Prog isa := if c.divs = true then c.invN.inv (if c.n = 6 then "vg_inv384_mod_n" else if c.n = 9 then "vg_inv521_mod_n" else "vg_inv256_mod_n") else
  powScalar c.powN c.SN c.C.n

/-- The callee-saved registers, and where they are saved. -/
def saved : List (Reg × Nat) := [(.ebx, 0), (.esi, 4), (.edi, 8), (.ebp, 12)]

/-- The constants, and `R = (0 : 1 : 0)`: slots and values. -/
def consts : List (Nat × Nat) :=
  [(MP, c.C.p), (MN, c.C.n), (ZERO, 0), (ONE, 1), (ONEP, c.mont 1), (AP, c.mont c.C.a),
    (B3P, c.mont (3 * c.C.b)), (GX, c.mont c.C.gx), (GY, c.mont c.C.gy), (R2N, c.R * c.R % c.C.n),
    (ONEN, c.R % c.C.n), (EXPP, c.C.p - 2), (EXPN, c.C.n - 2), (RX, 0), (RY, c.mont 1), (RZ, 0)]

/-- `[esp + 4 + 4 i]`: argument `i`. -/
def argOp (i : Nat) : MemOp := at_ .esp (4 + 4 * i)

/-- Saves them at `[eax]`. -/
def saveCode : List Instr := saved.map fun (r, d) => .store (at_ .eax d) r

/-- The slot `hs` (if any) shifted right by the bits of a hash's `len`
bytes that are not `e`'s (`sh`: none but for P-521's 7). -/
def shiftCode : Option Nat → List Instr
  | none => []
  | some i => if c.sh = 0 then [] else shrWords c.n (c.sl i) c.sh

/-- Save the public table address supplied in EAX before ordinary setup
uses EAX for the scratch pointer. -/
def prepTable (A : Args) : List Instr :=
  match c.comb with
  | none => []
  | some _ => [.mov .edx (.mem (argOp A.sc)), .store (at_ .edx combPtr) .eax]

/-- Saves them through `eax`, with the working space from its argument, which
then goes to `edi`; reads `k`, `d` and the hash (`len` bytes each) through
`ebx` from the arguments `A` names, and shifts the slot `A.hs` holding a hash;
stores the constants; and sets `R = (0 : 1 : 0)` and the flag (a word) to
all ones. -/
def setupWith (A : Args) : List Instr :=
  c.prepTable A ++ ([.mov .eax (.mem (argOp A.sc))] : List Instr) ++ saveCode ++
  ([.mov .edi (.reg .eax), .mov .ebx (.mem (argOp A.k))] : List Instr) ++ loadBytes c.C.len c.n (c.sl K) .ebx ++
  ([.mov .ebx (.mem (argOp A.d))] : List Instr) ++ loadBytes c.C.len c.n (c.sl D) .ebx ++
  ([.mov .ebx (.mem (argOp A.e))] : List Instr) ++ loadBytes c.C.len c.n (c.sl E) .ebx ++
  c.shiftCode A.hs ++
  c.consts.flatMap (fun (i, x) => setConst c.n (c.sl i) x) ++
  ([.mov .eax (.imm (BitVec.allOnes 32)), .store (sc (c.sl FLAG)) .eax] : List Instr)

/-- `setupWith` up to the constants: the saves, the working space to `edi`,
and `k`, `d` and the hash read and shifted. -/
def setupLoads (A : Args) : List Instr :=
  c.prepTable A ++ ([.mov .eax (.mem (argOp A.sc))] : List Instr) ++ saveCode ++
  ([.mov .edi (.reg .eax), .mov .ebx (.mem (argOp A.k))] : List Instr) ++ loadBytes c.C.len c.n (c.sl K) .ebx ++
  ([.mov .ebx (.mem (argOp A.d))] : List Instr) ++ loadBytes c.C.len c.n (c.sl D) .ebx ++
  ([.mov .ebx (.mem (argOp A.e))] : List Instr) ++ loadBytes c.C.len c.n (c.sl E) .ebx ++
  c.shiftCode A.hs

/-- The rest of `setupWith`: the constants, `R = (0 : 1 : 0)` and the flag. -/
def setupConsts : List Instr :=
  c.consts.flatMap (fun (i, x) => setConst c.n (c.sl i) x) ++
  ([.mov .eax (.imm (BitVec.allOnes 32)), .store (sc (c.sl FLAG)) .eax] : List Instr)

/-- `vg_<curve>_setup`'s body: `setupConsts`, then the tables of the bits of
`k`, and of `p - 2` and `n - 2` where the curve reads them (`readsP`,
`readsN`), on the working space at `edi`. -/
def setupBody : Prog isa :=
  .seq (.block c.setupConsts) <|
  .seq (bits (c.sl K) (bitsAt c.n 0) (8 * c.n)) <|
  .seq (optBits c.readsP (c.sl EXPP) (bitsAt c.n 1) (8 * c.n)) (optBits c.readsN (c.sl EXPN) (bitsAt c.n 2) (8 * c.n))

/-- The setup of `sign`. -/
def setup : List Instr := c.setupWith .sign

/-- The mask `edx` of `[a] ≠ 0` (all ones if it is not zero), through `ecx`. -/
def nonzero (a : Nat) : List Instr :=
  ([.mov .edx (.mem (sc a))] : List Instr) ++
  ((List.range (2 * c.n - 1)).map fun j => .alu .or .edx (.mem (sc (a + 4 * (j + 1))))) ++
  ([.mov .ecx (.imm 0), .alu .sub .ecx (.reg .edx), .alu .sbb .edx (.reg .edx)] : List Instr)

/-- The mask `eax` of `[a] < n` (all ones if it is), through `edx`. -/
def ltN (a : Nat) : List Instr :=
  ((List.range (2 * c.n)).flatMap fun j =>
    [.mov .edx (.mem (sc (a + 4 * j))), .alu (if j = 0 then .sub else .sbb) .edx (.mem (sc (c.sl MN + 4 * j)))]) ++
  ([.alu .sbb .eax (.reg .eax)] : List Instr)

/-- The flag `&=` the mask `edx`, through `eax`. -/
def andFlag : List Instr :=
  [.mov .eax (.mem (sc (c.sl FLAG))), .alu .and .eax (.reg .edx), .store (sc (c.sl FLAG)) .eax]

/-- `[a]` is in `[1, n-1]`: the flag `&=` both masks (the first kept in `ebx`). -/
def checkRange (a : Nat) : List Instr :=
  c.ltN a ++ ([.mov .ebx (.reg .eax)] : List Instr) ++ c.nonzero a ++ ([.alu .and .edx (.reg .ebx)] : List Instr) ++ c.andFlag

/-- `checkRange a`, as the function `vg_ec<n>_check_<tag>`, `tag` naming the
slot `a`: its code depends only on the number of words, so that every curve
of `n` words shares it. -/
def rangeCall (tag : String) (a : Nat) : Prog isa :=
  .call ("vg_ec" ++ wordsTag c.n ++ "_check_" ++ tag) (.block (c.checkRange a))

/-- `[a] ≠ 0`: the flag `&=` its mask. -/
def checkNonzero (a : Nat) : List Instr := c.nonzero a ++ c.andFlag

/-- `x = X Z⁻¹`, `r = x mod n`, `k R mod n`, and the checks of `d`, `k`, `r`. -/
def middle : Prog isa :=
  progs [Mont.mulCall c.SP (c.sl XM) (c.sl RX) (c.sl ACC),
    Mont.mulCall c.SP (c.sl X) (c.sl XM) (c.sl ONE),
    Mont.addCall c.SN (c.sl RR) (c.sl X) (c.sl ZERO),
    Mont.mulCall c.SN (c.sl KM) (c.sl K) (c.sl R2N),
    c.rangeCall "d" (c.sl D), c.rangeCall "k" (c.sl K), .block (c.checkNonzero (c.sl RR))]

/-- The callee-saved registers restored, through `edx`, `edi` last. -/
def restore : List Instr :=
  [.mov .edx (.reg .edi), .mov .ebx (.mem (at_ .edx 0)), .mov .esi (.mem (at_ .edx 4)),
    .mov .ebp (.mem (at_ .edx 12)), .mov .edi (.mem (at_ .edx 8))]

/-- `r ‖ s` (or zeros) to `out` (through `ebx`), the flag's low bit to `eax`,
and the callee-saved registers restored. -/
def finish : List Instr :=
  ([.mov .ecx (.mem (sc (c.sl FLAG))), .mov .ebx (.mem (argOp 0))] : List Instr) ++
  storeBytes c.C.len c.n .ebx 0 (c.sl RR) ++ storeBytes c.C.len c.n .ebx c.C.len (c.sl SS) ++
  ([.mov .eax (.reg .ecx), .alu .and .eax (.imm 1)] : List Instr) ++ restore

/-- `s = k⁻¹ (e + r d) mod n`, with `k⁻¹ R` in `ACC`, and its check. -/
def scalar : Prog isa :=
  progs [Mont.mulCall c.SN (c.sl RM) (c.sl RR) (c.sl R2N),
    Mont.mulCall c.SN (c.sl DM) (c.sl D) (c.sl R2N),
    Mont.mulCall c.SN (c.sl EM) (c.sl E) (c.sl R2N),
    Mont.mulCall c.SN (c.sl TT) (c.sl RM) (c.sl DM),
    Mont.addCall c.SN (c.sl TT) (c.sl TT) (c.sl EM),
    Mont.mulCall c.SN (c.sl SM) (c.sl ACC) (c.sl TT),
    Mont.mulCall c.SN (c.sl SS) (c.sl SM) (c.sl ONE),
    .block (c.checkNonzero (c.sl SS) ++ c.finish)]

/-- The setup and the tables of bits that the functions of the arguments `A`
read (`Args.t₀`, `tab₁`, `tab₂`): inline, or, where the curve calls them
(`calls`), `setupLoads` and a call of `vg_<curve>_setup` (`setupBody`),
which every function of the curve shares. -/
def prepareWith (A : Args) : Prog isa :=
  if c.calls then .seq (.block (c.setupLoads A)) (.call s!"vg_{c.SP.curve}_setup" c.setupBody) else
  .seq (.block (c.setupWith A)) <|
  .seq (optBits A.t₀ (c.sl K) (bitsAt c.n 0) (8 * c.n)) <|
  .seq (optBits (c.tab₁ A) (c.sl EXPP) (bitsAt c.n 1) (8 * c.n)) <|
  .seq (optBits (c.tab₂ A) (c.sl EXPN) (bitsAt c.n 2) (8 * c.n)) (.block [])

def signPrep : Prog isa := c.prepareWith .sign

def signTail : Prog isa :=
  .seq c.pPow <|
  .seq c.middle <|
  .seq c.nPow c.scalar

def signWithMul (fixed : Prog isa) : Prog isa :=
  .seq c.signPrep (.seq fixed c.signTail)

/-! ## `vg_<curve>_mul`

`[k]Q` (`Proof/Weierstrass/MulContract.lean`) as a function, which the signature,
the public key, ECDH and verification call: the inline ladder (`ladder`,
whose field operations are calls of the Montgomery functions), its point at
`ACC`, `PT`, `ONEP` (a copy of `Q`, which the contract has in `R`'s first
two slots), over the bits of `k` at `K`'s slot. It saves the callee-saved
registers past the numbered slots (slot 45's place, the start of the
contract's tail), keeps the working space in `edi`, and uses 20 bytes of
stack (the Montgomery functions' calls).

Not `ladderP`, as on the other targets: its calls of the point functions
load `edi` again from the argument holding the working space, and inside
`vg_<curve>_mul` that is its caller's frame, whose word the stores of the
table of bits (through `ebx`) leave unknown to a constant-time analysis of
the caller. -/

/-- The ladder of `vg_<curve>_mul`: the signature's, from the point at `ACC`,
`PT`, `ONEP`. -/
def mulLadder : LadderCfg := { c.ladderCfg with G := c.pt ACC PT ONEP }

/-- Where `vg_<curve>_mul` keeps the callee-saved registers: past the
numbered slots. -/
def mulSaved : List (Reg × Nat) := saved.map fun (r, d) => (r, c.sl nslots + d)

/-- `vg_<curve>_mul`'s body: the table of `k`'s bits, `Q` (in `R`'s first
two slots) copied to `ACC` and `PT`, `R = O = (0 : 1 : 0)` (from zero and
one), then `R = [k]Q` by the ladder. -/
def mulBody : Prog isa :=
  .seq (bits (c.sl K) (bitsAt c.n 0) (8 * c.n)) <|
  .seq (.block (copy (2 * c.n) (c.sl ACC) (c.sl RX) ++ copy (2 * c.n) (c.sl PT) (c.sl RY) ++
    copy (2 * c.n) (c.sl RX) (c.sl ZERO) ++ copy (2 * c.n) (c.sl RY) (c.sl ONEP) ++
    copy (2 * c.n) (c.sl RZ) (c.sl ZERO)))
    (ladder c.mulLadder c.SP)

/-- The callee-saved registers restored, through `edx`, `edi` last. -/
def mulRestore : List Instr :=
  [.mov .edx (.reg .edi), .mov .ebx (.mem (at_ .edx (c.sl nslots))), .mov .esi (.mem (at_ .edx (c.sl nslots + 4))),
    .mov .ebp (.mem (at_ .edx (c.sl nslots + 12))), .mov .edi (.mem (at_ .edx (c.sl nslots + 8)))]

/-- `vg_<curve>_mul(ws)`: the working space from its argument to `edi`, the
callee-saved registers kept (`mulSaved`) around the body. -/
def mulFn : Prog isa :=
  .seq (.block (.mov .eax (.mem (argOp 0)) :: c.mulSaved.map (fun (r, d) => .store (at_ .eax d) r) ++
    [.mov .edi (.reg .eax)])) <|
  .seq c.mulBody (.block c.mulRestore)

/-- A call of `vg_<curve>_mul` (`C`'s) on the point at `px`, `py`: the point
copied to `R`'s first two slots, the working space `edi` pushed as the
argument, in a frame that `pop eax` releases, and `edi` loaded again from the
caller's argument holding it (at `[esp + ao]`), which no store changes. -/
def mulAt (C : Impl.Weierstrass.Mul.Curve) (px py ao : Nat) : Prog isa :=
  .seq (.block (copy (2 * c.n) (c.sl RX) (c.sl px) ++ copy (2 * c.n) (c.sl RY) (c.sl py))) <|
  .seq (.frame (.push [.edi]) (.call s!"vg_{C.curve}_mul" c.mulFn) (.pop .eax 1)) (.block [.mov .edi (.mem (at_ .esp ao))])

/-- Whether `qMul`'s inline ladder doubles and adds by the point functions
for `a = 0` (`vg_<curve>_point_a0_double`, `vg_<curve>_point_a0_add_affine`):
for a curve without `vg_<curve>_mul` whose `a` is zero and whose
coordinates fit the point functions' slots. -/
def qA0 : Bool := c.mul.isNone && (c.C.a == 0 && decide (3 ≤ c.n ∧ c.n ≤ 6))

/-- `R = [k]P` for the point `P` at `px`, `py`, `ONEP` and the number `k` at
`K`'s slot: a call of `vg_<curve>_mul` if the curve has it (`Cfg.mul`), else
the ladder of `ladderP` inline, from the table of `k`'s bits (by the point
functions for `a = 0` if `qA0`: `P` is affine). -/
def qMul (px py ao : Nat) : Prog isa :=
  match c.mul with
  | some C => c.mulAt C px py ao
  | none => Point.ladderP { c.ladderCfg with G := c.pt px py ONEP } c.SP ao c.qA0

/-- `R = [k]G`: `qMul` from `G`. -/
def gen (ao : Nat) : Prog isa := c.qMul GX GY ao

/-- The signature, through `gen`. -/
def sign : Prog isa :=
  .seq (.block c.setup) <|
  .seq (bits (c.sl K) (bitsAt c.n 0) (8 * c.n)) <|
  .seq (bits (c.sl EXPP) (bitsAt c.n 1) (8 * c.n)) <|
  .seq (bits (c.sl EXPN) (bitsAt c.n 2) (8 * c.n)) <|
  .seq (c.gen Args.sign.ao) c.signTail

/-- The table address is obtained before reading the cdecl arguments. -/
def signComb : Prog isa := .seq c.tableAddr (c.signWithMul c.gMul)

end Cfg

end VG.Impl.Ecdsa.X86
