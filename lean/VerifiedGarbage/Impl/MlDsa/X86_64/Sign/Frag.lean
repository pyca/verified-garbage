module

public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Small
public import VerifiedGarbage.Impl.MlKem.X86_64.Common
public import VerifiedGarbage.Impl.Sha3.X86_64.Stream
public import VerifiedGarbage.Impl.ICall
public import VerifiedGarbage.Impl.Zeroize.X86_64

/-!
# ML-DSA on x86-64, signing: the pieces of the top-level function

`vg_mldsa{44,65,87}_sign` is a sequence of calls of the polynomial
primitives (`Proof/MlDsa/Contract.lean`) and of the SHA-3 sponge functions, on
buffers in its working space `scratch` (whose address it keeps in `rbx`)
and its arguments (whose addresses it keeps in `r12`, `r13` and `r14`): all callee-saved registers, which the functions it calls preserve.
A buffer is at `p.1 + p.2` for a pointer `p` (a register and an offset).
Each call is preceded by the moves of its arguments into their registers
(`lea`, a `mov` and an `add`, and `mov`s of immediates).

The code is generic in the implementations of the primitives (`Prims`): the
proofs hold for any code that meets their contracts.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64

open VG.X86_64

/-- `d` is the flag of the key of this form at `key`, whose encoding has `len` bytes: 0 if it has none. -/
def flagAt (d key : Reg) (len : Nat) : KeyForm → List Instr
  | .encoded => [.mov32 d (.imm 0)]
  | .matrix => [.mov d (.mem (VG.Impl.MlKem.X86_64.at_ key len))]

/-- The call of the signing or verification function `c` on `μ`, named `n`, with the flag of a key of the form `key` in
`d`: with a matrix key without rows, whose matrix can't be sampled, 0 instead, as `scratch` has no room for `Â`. -/
def callFlag (d : Reg) (key : KeyForm) (n : String) (c : Prog isa) : Prog isa :=
  match key with
  | .encoded => .call n c
  | .matrix => .seq (.block [.alu .test d (.reg d)]) (.ite .ne (.call n c) (.block [.mov32 .rax (.imm 0)]))

end VG.Impl.MlDsa.X86_64

namespace VG.Impl.MlDsa.X86_64.Sign

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_)
open VG.Impl.MlDsa.X86_64.Arith (copyBody)

/-- A pointer: a register and an offset. -/
abbrev Ptr := Reg × Nat

/-- The code of the polynomial primitives that signing calls. -/
structure Prims where
  nttFrom : Prog isa
  invNtt : Prog isa
  ball : Prog isa
  /-- `vg_mldsa_high_pack` -/
  highPack : Prog isa
  lowBits : Prog isa
  normLt : Prog isa
  /-- `vg_mldsa_hint_t0` -/
  hintT0 : Prog isa
  bitPack : Prog isa
  bitUnpack : Prog isa
  hintBitPack : Prog isa
  /-- `vg_mldsa_rej_ntt_poly8` -/
  rej8 : Prog isa
  /-- `vg_mldsa_expand_mask_poly4` -/
  expandMask4 : Prog isa
  /-- `vg_mldsa_expand_mask_poly8` -/
  expandMask8 : Prog isa := .block []
  /-- `vg_mldsa_masks_ahead4`, `5` or `7`, for as many masks, if this variant samples the masks of an attempt
  beside the commitment hash of the one before it (`withAhead`) for `ℓ`
  polynomials of `y`. It then calls neither of the two samplers above. -/
  ahead : Nat → Option (Prog isa) := fun _ => none
  /-- `vg_mldsa_ball_of_state`, if `ahead ℓ` leaves the state of the challenge's hash at `ballW` for it. It is
  then called instead of `ball`. -/
  ballOf : Nat → Option (Prog isa) := fun _ => none
  /-- What the names of the polynomial arithmetic's functions end with (`Arith.Backend`). -/
  sfx : String := ""
  /-- What the names of the polynomial arithmetic\'s functions but the samplers end with
  (`Arith.Backend.asfx`). -/
  asfx : String := sfx
  /-- What those that `Arith.Backend.nsfx` lists end with. -/
  nsfx : String := asfx
  montgomery : Bool := false
  /-- `vg_mldsa_dot4`, `5` and `7` -/
  dot4 : Prog isa := .block []
  dot5 : Prog isa := .block []
  dot7 : Prog isa := .block []
  /-- `vg_mldsa_add_windows` -/
  addWin : Prog isa := .block []
  /-- `vg_mldsa_windows` -/
  windows : Prog isa := .block []
  /-- `vg_mldsa_small_table2` and `4` -/
  smallTable : Nat → Prog isa := fun _ => .block []
  /-- What they write (`Arith.Backend.tables`). -/
  tables : Arith.Small.TableForm := .byte
  /-- Whether the callees the variants differ in are called by the addresses in
  the words above the return address (`callV`), which each variant's entry
  fills, so that the variants share one body. -/
  viaSlots : Bool := false
  /-- The sponge functions `vg_keccak_absorb_scratch`, `_pad_scratch` and
  `_squeeze_scratch`, over an implementation of Keccak-f[1600], and what
  their names end with. -/
  absorb : Prog isa := Impl.Sha3.X86_64.Stream.absorb
  pad : Prog isa := Impl.Sha3.X86_64.Stream.pad
  squeeze : Prog isa := Impl.Sha3.X86_64.Stream.squeeze
  ksfx : String := ""
  /-- The wipe of `scratch` before returning (`Sign.wipe`). -/
  zero : Prog isa := Impl.Zeroize.X86_64.zeroize
  zeroName : String := "vg_zeroize_core"

/-! ## The layout of the working space (in bytes)

The Keccak state at 0 (200 bytes) and the sponge functions' working space
at 200 (640 bytes); the caller's callee-saved registers at 840 (48 bytes);
the iterations left (`CNT`), the counter `κ` (`KAP`) and the number of 1s
of the hint (`ONES`) at 888, 896 and 904 (8 bytes each); whether masks are
sampled ahead (`AH`) at 944; the seed of
`ExpandMask` (`MS`, `ρ″`) at 960, and after it the counter of the masks sampled
ahead (`KN`, 8 bytes); `c̃` (`CT`, up to 64 bytes) at 1040; signing's copy of `rnd` (`RND`, 32
bytes) at 1104; the eight
seeds of `vg_mldsa_rej_ntt_poly8` (`RS8`, 272 bytes) at 1152; the four
seeds of `vg_mldsa_expand_mask_poly4` (`MS4`, 264 bytes) at 1424; the
offsets of the challenge's windows (`WN`, 244 bytes) at 1696; the
encoding of `w₁` (`W1`, up to 1024 bytes) at 2048; the working space of
the primitives (`PS`, 2048 bytes) at 3072, whose first 528 bytes also hold
the eight seeds of `vg_mldsa_expand_mask_poly8` (`MS8`) until it is called;
and polynomials of 1024 bytes from 5120 (`P i`). -/

def oSV : Nat := 840
def oCNT : Nat := 888
def oKAP : Nat := 896
def oONES : Nat := 904
def oMS : Nat := 960
def oCT : Nat := 1040
def oRS8 : Nat := 1152
def oMS4 : Nat := 1424
def oWN : Nat := 1696
def oAH : Nat := 944
def oKN : Nat := 1024
def oW1 : Nat := 2048
def oPS : Nat := 3072
def oMS8 : Nat := 3072
/-- Polynomial `i`. -/
def oP (i : Nat) : Nat := 5120 + 1024 * i

/-- `scratch + off`. -/
abbrev sc (off : Nat) : Ptr := (.rbx, off)

/-! ## Moves -/

/-- `d ← p.1 + p.2`. -/
def lea (d : Reg) (p : Ptr) : List Instr := [.mov d (.reg p.1), .alu .add d (.imm (BitVec.ofNat 32 p.2))]

/-- `d ← v` (32 bits, zero-extended). -/
def movi (d : Reg) (v : Nat) : List Instr := [Impl.MlKem.X86_64.loadImm d (BitVec.ofNat 32 v)]

/-- The byte `v` to `p`. -/
def setB (p : Ptr) (v : Nat) : List Instr := [Impl.MlKem.X86_64.loadImm .rax (BitVec.ofNat 32 v), .store8 (at_ p.1 p.2) .rax]

/-- The 8 bytes `v` to `p`. -/
def setQ (p : Ptr) (v : Nat) : List Instr := [Impl.MlKem.X86_64.loadImm .rax (BitVec.ofNat 32 v), .store (at_ p.1 p.2) .rax]

/-- How many registers of 16 bytes an iteration of `copy` copies. -/
def copyBy (n : Nat) : Nat := bif n % 1024 == 0 then 4 else 1

/-- Copy `n` bytes, a multiple of 16, from `src` to `dst`: 64 at a time for polynomials (`n` a multiple
of 1024), and otherwise 16. -/
def copy (dst src : Ptr) (n : Nat) : Prog isa :=
  .seq (.block (lea .rdi dst ++ lea .rsi src ++ ([.mov32 .rcx (.imm (BitVec.ofNat 32 (n / (16 * copyBy n))))] : List Instr)))
    (.loop (.block (copyBody (copyBy n))) .ne)

/-! ## Calls

A call's arguments are pointers or immediates (`Arg`), moved into the
argument registers `rdi, rsi, rdx, rcx, r8, r9` in order (`setArgs`). -/

/-- An argument: a pointer, or an immediate. -/
inductive Arg
  | ptr (p : Ptr)
  | imm (v : Nat)

/-- Move the argument `a` into `d`. -/
def Arg.mov (d : Reg) : Arg → List Instr
  | .ptr p => lea d p
  | .imm v => movi d v

/-- The argument registers, in order. -/
abbrev argRegs6 : List Reg := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- Move the arguments into their registers. -/
def setArgs (as : List Arg) : List Instr := (argRegs6.zip as).flatMap fun (d, a) => a.mov d

/-- A call of `c`, named `name`, with the arguments `as`. -/
def callP (name : String) (c : Prog isa) (as : List Arg) : Prog isa := .seq (.block (setArgs as)) (.call name c)

/-- The word above the return address that holds the address of the variant
callee `i`, when the body calls them by their addresses (`Prims.viaSlots`). -/
def slotM (i : Nat) : MemOp := at_ .rsp (8 + 8 * i)

/-- The moves before the call of the variant callee `i`: the arguments', then,
if `viaSlots`, the load of its address from its word (`slotM`) into `r11`. -/
def glueV (viaSlots : Bool) (i : Nat) (as : List Arg) : List Instr :=
  if viaSlots then setArgs as ++ [.mov .r11 (.mem (slotM i))] else setArgs as

/-- The call of the variant callee `i`, `name`: by the address in its word
(`slotM`), loaded into `r11`, if `viaSlots` (a call through a register, which
Go's `-spectre=ret` can make a retpoline, as it cannot one through memory),
else directly. -/
def callV (viaSlots : Bool) (i : Nat) (name : String) (c : Prog isa) (as : List Arg) : Prog isa :=
  if viaSlots then .seq (.block (glueV true i as)) (Code.icalls (.callr .r11) [(name, c)])
  else callP name c as

/-! ## The sponge -/

/-- The 25 lanes at `b + off`, zeroed (with `rax = 0`). -/
def zeroSt (b : Reg) (off : Nat) : List Instr := (List.range 25).flatMap fun k => [.store (at_ b (off + 8 * k)) .rax]

/-- Zero the Keccak state. -/
def kzero : List Instr := .alu32 .xor .rax (.reg .rax) :: zeroSt .rbx 0

section
variable (P : Prims)

/-- Absorb the `len` bytes at `src`, at position `pos` of the block of `rate` bytes. -/
def kabs (src : Ptr) (len rate pos : Nat) : Prog isa :=
  callV P.viaSlots 12 ("vg_keccak_absorb_scratch" ++ P.ksfx) P.absorb
    [.ptr (sc 0), .imm rate, .imm pos, .ptr src, .imm len, .ptr (sc 200)]

/-- Pad, at position `pos`, with the suffix `suffix`. -/
def kpad (rate pos suffix : Nat) : Prog isa :=
  callV P.viaSlots 13 ("vg_keccak_pad_scratch" ++ P.ksfx) P.pad
    [.ptr (sc 0), .imm rate, .imm pos, .imm suffix, .ptr (sc 200)]

/-- Squeeze `len` bytes from position 0 to `dst`. -/
def ksqz (rate : Nat) (dst : Ptr) (len : Nat) : Prog isa :=
  callV P.viaSlots 14 ("vg_keccak_squeeze_scratch" ++ P.ksfx) P.squeeze
    [.ptr (sc 0), .imm rate, .imm 0, .ptr dst, .imm len, .ptr (sc 200)]

/-- Absorb the pieces `ps`, from position `pos` of the block. -/
def absAll (rate : Nat) : List (Ptr × Nat) → Nat → Prog isa
  | [], _ => .block []
  | (p, l) :: ps, pos => .seq (kabs P p l rate pos) (absAll rate ps ((pos + l) % rate))

/-- The total length of the pieces. -/
def totLen (ps : List (Ptr × Nat)) : Nat := (ps.map (·.2)).sum

/-- SHAKE256 (rate 136, suffix `0x1f`) of the concatenation of the pieces
`ps`, `len` bytes of it to `out`. -/
def shakeAt (ps : List (Ptr × Nat)) (out : Ptr) (len : Nat) : Prog isa :=
  .seq (.block kzero) (.seq (absAll P 136 ps 0) (.seq (kpad P 136 (totLen ps % 136) 0x1f) (ksqz P 136 out len)))

end

/-! ## Sequences -/

/-- `f a, f (a + 1), …, f (a + n - 1)`, in sequence. -/
def seqR (f : Nat → Prog isa) (a : Nat) : Nat → Prog isa
  | 0 => .block []
  | n + 1 => .seq (f a) (seqR f (a + 1) n)

/-! ## The polynomial primitives

Each takes its working space (if any) at `PS`. -/

section
variable (P : Prims)

/-- The transform of the polynomial at `g`, to `f`. -/
def nttAt (f g : Ptr) : Prog isa :=
  callV P.viaSlots 0 ("vg_mldsa_ntt_from" ++ P.nsfx) P.nttFrom [.ptr f, .ptr (sc oPS), .ptr g]

def invNttAt (f : Ptr) : Prog isa := callV P.viaSlots 1 ((if P.montgomery then "vg_mldsa_montgomery_inv_ntt" else "vg_mldsa_inv_ntt") ++ P.nsfx) P.invNtt [.ptr f, .ptr (sc oPS)]

/-- `vg_mldsa_dot{c}`, for `c` of 4, 5 and 7. -/
abbrev Prims.dot (P : Prims) (c : Nat) : Prog isa := if c = 4 then P.dot4 else if c = 5 then P.dot5 else P.dot7

/-- The name of `vg_mldsa_dot{c}`, written out (the kernel evaluates code, and
`toString` on `Nat` is well-founded recursion). -/
abbrev dotName (c : Nat) : String :=
  if c = 4 then "vg_mldsa_dot4" else if c = 5 then "vg_mldsa_dot5" else "vg_mldsa_dot7"

/-- The sum of the products of the `c` polynomials from `f` and the `c` from `g`, to `h`. -/
def dotAt (c : Nat) (h f g : Ptr) : Prog isa :=
  callV P.viaSlots 2 (dotName c ++ P.nsfx) (P.dot c) [.ptr h, .ptr f, .ptr g]

/-- `RejNTTPoly` of the eight seeds at `RS8` to the eight polynomials from `a`, with the working
space `w`, and `r15 ← r15 ∧ result`. -/
def rej8At (a w : Ptr) : Prog isa :=
  .seq (callV P.viaSlots 3 ("vg_mldsa_rej_ntt_poly8" ++ P.sfx) P.rej8 [.ptr (sc oRS8), .ptr a, .ptr w])
    (.block [.alu32 .and .r15 (.reg .rax)])

/-- The name of the function that samples `ℓ` masks beside the commitment hash. -/
def aheadFn (ℓ : Nat) : String :=
  if ℓ = 4 then "vg_mldsa_masks_ahead4" else if ℓ = 5 then "vg_mldsa_masks_ahead5" else "vg_mldsa_masks_ahead7"

/-- The name and the code of slot 4's callee: `aheadFn ℓ` for a variant that has it, and
otherwise `c`, named `n`. -/
def Prims.orAhead (ℓ : Nat) (n : String) (c : Prog isa) : String × Prog isa :=
  match P.ahead ℓ with
  | some a => (aheadFn ℓ ++ P.sfx, a)
  | none => (n ++ P.sfx, c)

/-- Four polynomials of `ExpandMask` from the four seeds at `MS4` to the four polynomials from `a`,
with the working space `w`. -/
def mask4At (ℓ gamma1 : Nat) (a w : Ptr) : Prog isa :=
  let f := P.orAhead ℓ "vg_mldsa_expand_mask_poly4" P.expandMask4
  callV P.viaSlots 4 f.1 f.2 [.ptr (sc oMS4), .imm gamma1, .ptr a, .ptr w]

/-- `vg_mldsa_expand_mask_poly8` from the seeds at `MS8`, to the eight polynomials from `a`, with the
working space `w`. -/
def mask8At (ℓ gamma1 : Nat) (a w : Ptr) : Prog isa :=
  let f := P.orAhead ℓ "vg_mldsa_expand_mask_poly8" P.expandMask8
  callV P.viaSlots 4 f.1 f.2 [.ptr (sc oMS8), .imm gamma1, .ptr a, .ptr w]

/-- The name and the code of slot 15's callee. -/
def Prims.ballFn (ℓ : Nat) : String × Prog isa :=
  match P.ballOf ℓ with
  | some a => ("vg_mldsa_ball_of_state" ++ P.ksfx, a)
  | none => ("vg_mldsa_sample_in_ball" ++ P.ksfx, P.ball)

/-- `SampleInBall` of the `len` bytes at `CT` to `c`, with the working space `w`, signing with `ℓ` polynomials of `y`. -/
def ballAt (ℓ len tau : Nat) (c w : Ptr) : Prog isa :=
  callV P.viaSlots 15 (P.ballFn ℓ).1 (P.ballFn ℓ).2 [.ptr (sc oCT), .imm len, .imm tau, .ptr c, .ptr w]

/-- `HighBits` of `r`, packed to the `len` bytes at `out`. -/
def highPackAt (r : Ptr) (gamma2 : Nat) (out : Ptr) (len : Nat) : Prog isa :=
  callV P.viaSlots 5 ("vg_mldsa_high_pack" ++ P.nsfx) P.highPack [.ptr r, .imm gamma2, .ptr out, .imm len]

def lowBitsAt (r : Ptr) (gamma2 : Nat) (out : Ptr) : Prog isa :=
  callV P.viaSlots 6 ("vg_mldsa_low_bits" ++ P.nsfx) P.lowBits [.ptr r, .imm gamma2, .ptr out]

/-- `‖f‖∞ < bound`, and `r15 ← r15 ∧ result`. -/
def normAt (f : Ptr) (bound : Nat) : Prog isa :=
  .seq (callV P.viaSlots 7 ("vg_mldsa_norm_lt" ++ P.nsfx) P.normLt [.ptr f, .imm bound]) (.block [.alu32 .and .r15 (.reg .rax)])

/-- `h = MakeHint(-ct₀, w - cs₂ + ct₀)` to `low`, for the `t₀` whose encoding is at `v`, the challenge's
windows at `WN`, `LowBits(w - cs₂)` at `low` and `w - cs₂` at `u`; the number of 1s added to `ONES`, and
`r15 ← r15 ∧ (‖ct₀‖∞ < γ₂)`. It works in the 3,232 bytes from `WN`, which hold the windows, `W1` and `PS`, and
keeps the windows. -/
def hintT0At (v : Ptr) (tau gamma2 : Nat) (low u : Ptr) : Prog isa :=
  .seq (callV P.viaSlots 8 ("vg_mldsa_hint_t0" ++ P.nsfx) P.hintT0 [.ptr v, .ptr (sc oWN), .imm tau, .imm gamma2, .ptr low, .ptr u])
    (.block [.mov32 .rcx (.mem (at_ .rbx oONES)), .alu32 .add .rcx (.reg .rax), .store (at_ .rbx oONES) .rcx,
      .shift .shr .rax 32, .alu32 .and .r15 (.reg .rax)])

def bitPackAt (f : Ptr) (a b : Nat) (out : Ptr) (len : Nat) : Prog isa :=
  callV P.viaSlots 11 ("vg_mldsa_bit_pack" ++ P.asfx) P.bitPack [.ptr f, .imm a, .imm b, .ptr out, .imm len]

def bitUnpackAt (v : Ptr) (len a b : Nat) (f : Ptr) : Prog isa :=
  callV P.viaSlots 10 ("vg_mldsa_bit_unpack" ++ P.nsfx) P.bitUnpack [.ptr v, .imm len, .imm a, .imm b, .ptr f]

def hintBitPackAt (h : Ptr) (hlen omega : Nat) (y : Ptr) (len : Nat) : Prog isa :=
  callP "vg_mldsa_hint_bit_pack" P.hintBitPack [.ptr h, .imm hlen, .imm omega, .ptr y, .imm len]

/-- The sum of `f` and the windows at the offsets at `WN` of the table at `e`, less `bias`, to `f`. -/
def addWinAt (f e : Ptr) (tau group bias : Nat) : Prog isa :=
  callV P.viaSlots 9 ("vg_mldsa_add_windows" ++ P.nsfx) P.addWin
    [.ptr f, .ptr (sc oWN), .ptr e, .imm tau, .imm group, .imm bias]

/-- The windows of the challenge `c`, with `tau` coefficients that are not 0, to `WN`. For tables of two coefficients
in a byte, also what makes up for what they lack, `k` in the coefficients with `-s`, less `bias`, to `PS`. -/
def windowsAt (c : Ptr) (tau k bias : Nat) : Prog isa :=
  callV P.viaSlots 17 P.tables.windows P.windows [.ptr c, .ptr (sc oWN), .ptr (sc oPS), .imm tau, .imm k, .imm bias]

/-- The name of `vg_mldsa_small_table{η}`. -/
abbrev smallTableName (eta : Nat) : String :=
  if eta = 2 then "vg_mldsa_small_table2" else "vg_mldsa_small_table4"

/-- The table at `e` of the polynomial whose encoding is at `v`, with coefficients from `-η` to `η`. -/
def smallTableAt (eta : Nat) (v e : Ptr) : Prog isa :=
  callV P.viaSlots 16 (smallTableName eta ++ P.nsfx) (P.smallTable eta) [.ptr v, .ptr e]

/-- The sampler of `y` that signing calls for `ℓ` polynomials of `y`: eight at a time if `ℓ mod 4 = 3`,
and otherwise four at a time. -/
def maskName (ℓ : Nat) : String :=
  if ℓ % 4 = 3 then "vg_mldsa_expand_mask_poly8" else "vg_mldsa_expand_mask_poly4"

/-- Its code. -/
def Prims.mask (ℓ : Nat) : Prog isa := if ℓ % 4 = 3 then P.expandMask8 else P.expandMask4

/-- What is at the message of a call of `aheadFn ℓ`. -/
inductive Beside where
  /-- Nothing: the masks are those of the first attempt. -/
  | nothing
  /-- The commitment hash's message. -/
  | hash

/-- The argument that says so. -/
def Beside.arg : Beside → Nat
  | .nothing => 0
  | .hash => 1

/-- `aheadFn ℓ` on the padded message `msg`, from `ρ″` and `KN` after it: the output, then the
working space, at `w`, and the first state to the Keccak state, that of the message if `b` says that it is there. -/
def aheadAt (b : Beside) (ℓ : Nat) (msg w : Ptr) : Prog isa :=
  let f := P.orAhead ℓ (maskName ℓ) (P.mask ℓ)
  callV P.viaSlots 4 f.1 f.2 [.ptr (sc oMS), .ptr msg, .ptr w, .ptr (sc 0), .ptr (w.1, w.2 + 6528), .imm b.arg]

/-- 1 if masks are sampled ahead, and otherwise 0. -/
def Prims.aheadBit (ℓ : Nat) : Nat := if (P.ahead ℓ).isSome then 1 else 0

/-- `a` if masks are sampled ahead, and otherwise `b`: by the word at `AH` if the variants share the
code (`viaSlots`), which then has both, though a variant runs only its own. -/
def withAhead (ℓ : Nat) (a b : Prog isa) : Prog isa :=
  if P.viaSlots then .seq (.block [.mov .rax (.mem (at_ .rbx oAH)), .alu .test .rax (.reg .rax)]) (.ite .ne a b)
  else if (P.ahead ℓ).isSome then a else b

/-- The variant callees the body calls by their words when `viaSlots`
(`callV`), in the order of their words, for `ℓ` the number of products of
each dot product (`dotAt`): `η` is 4 where it is 5 (ML-DSA-65), and otherwise 2. -/
def slotNames (ℓ : Nat) : List String :=
  ["vg_mldsa_ntt_from" ++ P.nsfx,
    (if P.montgomery then "vg_mldsa_montgomery_inv_ntt" else "vg_mldsa_inv_ntt") ++ P.nsfx,
    dotName ℓ ++ P.nsfx,
    "vg_mldsa_rej_ntt_poly8" ++ P.sfx, (P.orAhead ℓ (maskName ℓ) (P.mask ℓ)).1,
    "vg_mldsa_high_pack" ++ P.nsfx, "vg_mldsa_low_bits" ++ P.nsfx, "vg_mldsa_norm_lt" ++ P.nsfx,
    "vg_mldsa_hint_t0" ++ P.nsfx, "vg_mldsa_add_windows" ++ P.nsfx, "vg_mldsa_bit_unpack" ++ P.nsfx,
    "vg_mldsa_bit_pack" ++ P.asfx, "vg_keccak_absorb_scratch" ++ P.ksfx, "vg_keccak_pad_scratch" ++ P.ksfx,
    "vg_keccak_squeeze_scratch" ++ P.ksfx, (P.ballFn ℓ).1,
    smallTableName (if ℓ = 5 then 4 else 2) ++ P.nsfx, P.tables.windows, P.zeroName]

/-- The callees in the words above the return address: `slotNames` if
`viaSlots`, else none. -/
def slotsOf (ℓ : Nat) : List String := if P.viaSlots then slotNames P ℓ else []

end

/-! ## Branches, entry and exit -/

/-- `t` if `r15 ≠ 0`, and `e` otherwise. -/
def ifOkElse (t e : Prog isa) : Prog isa := .seq (.block [.alu32 .test .r15 (.reg .r15)]) (.ite .ne t e)

/-- `c` if `r15 ≠ 0`. -/
def ifOk (c : Prog isa) : Prog isa := ifOkElse c (.block [])

/-- `f a`, `f (a + 1)`, …, `f (a + n - 1)` while `r15 ≠ 0`: the first that
leaves `r15 = 0` is the last. -/
def seqOk (f : Nat → Prog isa) (a : Nat) : Nat → Prog isa
  | 0 => .block []
  | n + 1 => .seq (f a) (ifOk (seqOk f (a + 1) n))

/-- The callee-saved registers the function saves, at `scratch + 840 + 8k`. -/
def savedRegs : List Reg := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- Save the callee-saved registers in the working space at `scr`, keep `scr`
in `rbx` and the pointers in the other registers (`moves`), and `r15 ← 1`. -/
def topPro (scr : Reg) (moves : List (Reg × Reg)) : List Instr :=
  (List.range 6).map (fun k => .store (at_ scr (oSV + 8 * k)) (savedRegs.getD k .rbx)) ++
    ([.mov .rbx (.reg scr)] : List Instr) ++ moves.map (fun m => .mov m.1 (.reg m.2)) ++ ([.mov32 .r15 (.imm 1)] : List Instr)

/-- Return `r15`, and restore the callee-saved registers (`rbx` last) but
`rbp`, which the function never writes. -/
def topEpi : List Instr :=
  .mov32 .rax (.reg .r15) ::
    ((List.range 4).map fun k => .mov (savedRegs.getD (5 - k) .rbx) (.mem (at_ .rbx (oSV + 8 * (5 - k))))) ++
    ([.mov .rbx (.mem (at_ .rbx oSV))] : List Instr)

end VG.Impl.MlDsa.X86_64.Sign
