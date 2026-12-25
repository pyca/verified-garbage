module

public import VerifiedGarbage.Impl.MlKem.X86_64.Sample
public import VerifiedGarbage.Impl.MlDsa.X86_64.MaskFn
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Frag

/-!
# ML-DSA on x86-64: the pieces of `vg_mldsa*_verify`

`vg_mldsa44_verify`, `vg_mldsa65_verify` and `vg_mldsa87_verify` are
sequences of calls of the polynomial primitives (`vg_mldsa_*`) and of the
SHA-3 sponge functions, on buffers in their working space `scratch` (whose
address they keep in `rbx`) and their arguments `pk`, `mu` and `sig` (in
`r14`, `r12` and `r13`): all callee-saved registers, which the functions
they call preserve. A buffer is at `p.1 + p.2` for a pointer `p` (a register
and an offset). Each call is preceded by the moves of its arguments into
their registers (`glue`: a `mov` and an `add` for a pointer, a `mov` for an
integer).

The code is generic in the primitives it calls (`Prims`, their code), so
that it can be proven for any implementations of them.

The layout of `scratch` (in bytes): the Keccak state at 0 (200 bytes) and
the sponge functions' working space at 200 (640 bytes); the caller's
callee-saved registers at 840 (48 bytes); a copy of `μ` at 960, and after it
`w1Encode(w′₁)`, at 1024 (at most 1024 bytes); the recomputed commitment hash `c̃′` at 2048 (at most 64
bytes); the seeds of `vg_mldsa_rej_ntt_poly8` (`SB8`, 272 bytes) at 2560; the working
space of the primitives at 4096 (2048 bytes); and polynomials of 1024 bytes
from 8192 (`P j`): the hint `h` (polynomials 0 to 7, of which the first
`k`), `-ĉ` (8), `z` (9 to 15), `c` (16), `w′₁` (17), `w′` (18), `NTT(t₁[0] · 2ᵈ)`
(19), and `Â[r, s]` (`20 + ℓr + s`, entry `ℓr + s` of `Â` in order), then the
working space of `vg_mldsa_rej_ntt_poly8` (9 KiB, from polynomial `20 + 8k`, after
`Â` for every `ℓ` ≤ 8).
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Verify

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_)

/-- A pointer: a register and an offset. -/
abbrev Ptr := Reg × Nat

/-! ## The layout of the working space -/

def oSV : Nat := 840
def oB : Nat := 1024
/-- The message of the hash: `μ`, and then `w1Encode(w′₁)`, at `oB`. -/
def oMu : Nat := oB - 64
def oCT : Nat := 2048
def oSB8 : Nat := 2560
def oSS : Nat := 4096
/-- Polynomial `j`. -/
def oP (j : Nat) : Nat := 8192 + 1024 * j

/-- `scratch + off`. -/
abbrev sc (off : Nat) : Ptr := (.rbx, off)

/-- Polynomial `j` of the working space. -/
abbrev pS (j : Nat) : Ptr := sc (oP j)

abbrev pH (r : Nat) : Ptr := pS r
/-- `-ĉ`, just before `ẑ`. -/
abbrev pN : Ptr := pS 8
abbrev pZ (i : Nat) : Ptr := pS (9 + i)
abbrev pC : Ptr := pS 16
abbrev pW : Ptr := pS 18
/-- `NTT(t₁[r] · 2ᵈ)`, just before row `r` of `Â` (of `l` entries), over the last entry of the row before. -/
abbrev pT (l r : Nat) : Ptr := pS (19 + l * r)
/-- `Â[r, s]`, for rows of `l` entries. -/
abbrev pA (l r s : Nat) : Ptr := pS (20 + l * r + s)

/-! ## Moves -/

/-- An argument: a pointer, or an integer (an immediate). -/
inductive Arg
  | ptr (p : Ptr)
  | imm (v : Nat)

/-- `d ← a`. -/
def Arg.instrs (d : Reg) : Arg → List Instr
  | .ptr p => [.mov d (.reg p.1), .alu .add d (.imm (BitVec.ofNat 32 p.2))]
  | .imm v => [Impl.MlKem.X86_64.loadImm d (BitVec.ofNat 32 v)]

/-- The moves of the arguments `as` into their registers. -/
def glue : List (Reg × Arg) → List Instr
  | [] => []
  | (d, a) :: as => a.instrs d ++ glue as

/-- How the functions that differ between the variants are called: which of
them (0–13: `vg_mldsa_ntt`, `_inv_ntt`, `_dot{ℓ + 1}`,
`_sub`, `_use_hint_pack`, `_norm_lt`, `_rej_ntt_poly8`, `_bit_unpack`, `_unpack_t1`,
`vg_keccak_absorb_scratch`, `_pad_scratch`, `_squeeze_scratch`,
`vg_mldsa_sample_in_ball` and `_rej_ntt_poly7_absorb`), its name and its code. -/
abbrev Caller := Nat → String → Prog isa → Prog isa

/-- Calls by name. -/
abbrev direct : Caller := fun _ n c => .call n c

/-- The moves of the arguments, then a call. -/
def callAt (name : String) (c : Prog isa) (as : List (Reg × Arg))
    (call : String → Prog isa → Prog isa := direct 0) : Prog isa :=
  .seq (.block (glue as)) (call name c)

/-- The byte `v` to `p`. -/
def setB (p : Ptr) (v : Nat) : List Instr :=
  [Impl.MlKem.X86_64.loadImm .rax (BitVec.ofNat 32 v), .store8 (at_ p.1 p.2) .rax]

/-! ## The sponge -/

/-- Zero the Keccak state. -/
def kzero : List Instr := .alu32 .xor .rax (.reg .rax) :: Impl.MlKem.X86_64.zeroSt .rbx 0

/-! ## The primitives -/

/-- The code of the primitives `vg_mldsa_*` that verification calls. -/
structure Prims where
  ntt : Prog isa
  invNtt : Prog isa
  /-- `vg_mldsa_dot5`, `6` and `8` (`Arith.Backend`). -/
  dot5 : Prog isa
  dot6 : Prog isa
  dot8 : Prog isa
  sub : Prog isa
  ball : Prog isa
  /-- `vg_mldsa_use_hint_pack` -/
  useHintPack : Prog isa
  bitUnpack : Prog isa
  unpackT1 : Prog isa
  hintUnpack : Prog isa
  normLt : Prog isa
  rej8 : Prog isa
  /-- `vg_mldsa_rej_ntt_poly7_absorb` -/
  rej7 : Prog isa
  /-- What the names of the polynomial arithmetic's functions end with (`Arith.Backend`). -/
  sfx : String := ""
  /-- What the names of the polynomial arithmetic\'s functions but the samplers end with
  (`Arith.Backend.asfx`). -/
  asfx : String := sfx
  /-- What those that `Arith.Backend.nsfx` lists end with. -/
  nsfx : String := asfx
  montgomery : Bool := false
  /-- The sponge functions `vg_keccak_absorb_scratch`, `_pad_scratch` and
  `_squeeze_scratch`, over an implementation of Keccak-f[1600], and what
  their names end with. -/
  absorb : Prog isa := Impl.Sha3.X86_64.Stream.absorb
  pad : Prog isa := Impl.Sha3.X86_64.Stream.pad
  squeeze : Prog isa := Impl.Sha3.X86_64.Stream.squeeze
  ksfx : String := ""

section
variable (P : Prims)

/-- Absorb the `len` bytes at `src`, at position `pos` of the block of `rate` bytes. -/
def kabs (src : Ptr) (len rate pos : Nat) (cl : Caller := direct) : Prog isa :=
  callAt ("vg_keccak_absorb_scratch" ++ P.ksfx) P.absorb
    [(.rdi, .ptr (sc 0)), (.rsi, .imm rate), (.rdx, .imm pos), (.rcx, .ptr src), (.r8, .imm len),
      (.r9, .ptr (sc 200))] (cl 9)

/-- Pad, at position `pos`, with the suffix `suffix`. -/
def kpad (rate pos suffix : Nat) (cl : Caller := direct) : Prog isa :=
  callAt ("vg_keccak_pad_scratch" ++ P.ksfx) P.pad
    [(.rdi, .ptr (sc 0)), (.rsi, .imm rate), (.rdx, .imm pos), (.rcx, .imm suffix), (.r8, .ptr (sc 200))] (cl 10)

/-- Squeeze `len` bytes from position 0 to `dst`. -/
def ksqz (rate : Nat) (dst : Ptr) (len : Nat) (cl : Caller := direct) : Prog isa :=
  callAt ("vg_keccak_squeeze_scratch" ++ P.ksfx) P.squeeze
    [(.rdi, .ptr (sc 0)), (.rsi, .imm rate), (.rdx, .imm 0), (.rcx, .ptr dst), (.r8, .imm len),
      (.r9, .ptr (sc 200))] (cl 11)

def nttAt (f : Ptr) (cl : Caller := direct) : Prog isa := callAt ("vg_mldsa_ntt" ++ P.nsfx) P.ntt [(.rdi, .ptr f), (.rsi, .ptr (sc oSS))] (cl 0)

def invNttAt (f : Ptr) (cl : Caller := direct) : Prog isa :=
  callAt ((if P.montgomery then "vg_mldsa_montgomery_inv_ntt" else "vg_mldsa_inv_ntt") ++ P.nsfx) P.invNtt [(.rdi, .ptr f), (.rsi, .ptr (sc oSS))] (cl 1)

/-- `vg_mldsa_dot{c}`, for `c` of 5, 6 and 8. -/
abbrev Prims.dot (c : Nat) : Prog isa := if c = 5 then P.dot5 else if c = 6 then P.dot6 else P.dot8

/-- Its name. -/
abbrev dotName (c : Nat) : String :=
  if c = 5 then "vg_mldsa_dot5" else if c = 6 then "vg_mldsa_dot6" else "vg_mldsa_dot8"

/-- The sum of the products of the `c` polynomials from `f` and the `c` from `g`, to `h`. -/
def dotAt (c : Nat) (h f g : Ptr) (cl : Caller := direct) : Prog isa :=
  callAt (dotName c ++ P.nsfx) (P.dot c) [(.rdi, .ptr h), (.rsi, .ptr f), (.rdx, .ptr g)] (cl 2)

def subAt (f g : Ptr) (cl : Caller := direct) : Prog isa := callAt ("vg_mldsa_sub" ++ P.nsfx) P.sub [(.rdi, .ptr f), (.rsi, .ptr g)] (cl 3)

def rej8At (a w : Ptr) (cl : Caller := direct) : Prog isa :=
  callAt ("vg_mldsa_rej_ntt_poly8" ++ P.sfx) P.rej8 [(.rdi, .ptr (sc oSB8)), (.rsi, .ptr a), (.rdx, .ptr w)] (cl 6)

/-- The seven polynomials after that at `a`, and the `m` blocks at `data` absorbed into the Keccak state. -/
def rej7At (a w data : Ptr) (m : Nat) (cl : Caller := direct) : Prog isa :=
  callAt ("vg_mldsa_rej_ntt_poly7_absorb" ++ P.sfx) P.rej7
    [(.rdi, .ptr (sc oSB8)), (.rsi, .ptr a), (.rdx, .ptr w), (.rcx, .ptr (sc 0)), (.r8, .ptr data), (.r9, .imm (5 - m))]
    (cl 13)

def ballAt (ct : Ptr) (len tau : Nat) (c : Ptr) (cl : Caller := direct) : Prog isa :=
  callAt ("vg_mldsa_sample_in_ball" ++ P.ksfx) P.ball
    [(.rdi, .ptr ct), (.rsi, .imm len), (.rdx, .imm tau), (.rcx, .ptr c), (.r8, .ptr (sc oSS))] (cl 12)

/-- `UseHint` of `h` and `r`, packed to the `len` bytes at `out`. -/
def useHintPackAt (h r : Ptr) (g2 : Nat) (out : Ptr) (len : Nat) (cl : Caller := direct) : Prog isa :=
  callAt ("vg_mldsa_use_hint_pack" ++ P.asfx) P.useHintPack
    [(.rdi, .ptr h), (.rsi, .ptr r), (.rdx, .imm g2), (.rcx, .ptr out), (.r8, .imm len)] (cl 4)

def bitUnpackAt (v : Ptr) (len a b : Nat) (f : Ptr) (cl : Caller := direct) : Prog isa :=
  callAt ("vg_mldsa_bit_unpack" ++ P.nsfx) P.bitUnpack
    [(.rdi, .ptr v), (.rsi, .imm len), (.rdx, .imm a), (.rcx, .imm b), (.r8, .ptr f)] (cl 7)

def unpackT1At (v f : Ptr) (cl : Caller := direct) : Prog isa :=
  callAt ("vg_mldsa_unpack_t1" ++ P.asfx) P.unpackT1 [(.rdi, .ptr v), (.rsi, .ptr f)] (cl 8)

def hintUnpackAt (y : Ptr) (len omega : Nat) (h : Ptr) (hlen : Nat) : Prog isa :=
  callAt "vg_mldsa_hint_bit_unpack" P.hintUnpack
    [(.rdi, .ptr y), (.rsi, .imm len), (.rdx, .imm omega), (.rcx, .ptr h), (.r8, .imm hlen)]

def normLtAt (f : Ptr) (bound : Nat) (cl : Caller := direct) : Prog isa :=
  callAt ("vg_mldsa_norm_lt" ++ P.nsfx) P.normLt [(.rdi, .ptr f), (.rsi, .imm bound)] (cl 5)

end

/-! ## Results -/

/-- `r15 ← r15 ∧ eax`. -/
def and15 : List Instr := [.alu32 .and .r15 (.reg .rax)]

/-- The polynomial at `a` (or the `N` coefficients from `a`, `N` a multiple of
4) masked by the result `eax` (0 or 1) of the sampler that wrote it, by
`vg_mldsa_mask`: unchanged if 1, and zero if 0, so that it is reduced either
way, without a branch. -/
def mask (a : Ptr) (N : Nat := 256) : Prog isa :=
  .seq (.block (glue [(.rdi, .ptr a), (.rcx, .imm (N / 4))])) maskCall

/-- A sampler's call, its result ANDed into `r15`, and its output masked. -/
def sampled (call : Prog isa) (a : Ptr) : Prog isa :=
  .seq call (.seq (.block and15) (mask a))

/-- `mask` where `eax` is public: only if it is 0, since 1 leaves the coefficients as they are. -/
def maskPub (a : Ptr) (N : Nat) : Prog isa :=
  .seq (.block [.alu32 .test .rax (.reg .rax)]) (.ite .e (mask a N) (.block []))

/-- The same for a call that samples the eight polynomials from `a`, whose result is public. -/
def sampled8 (call : Prog isa) (a : Ptr) : Prog isa :=
  .seq call (.seq (.block and15) (maskPub a 2048))

/-- `c` if `r15 ≠ 0`. -/
def ifOk (c : Prog isa) : Prog isa :=
  .seq (.block [.alu32 .test .r15 (.reg .r15)]) (.ite .ne c (.block []))

/-- `f a, f (a + 1), …, f (a + n - 1)`, in sequence. -/
def seqR (f : Nat → Prog isa) (a : Nat) : Nat → Prog isa
  | 0 => .block []
  | n + 1 => .seq (f a) (seqR f (a + 1) n)

/-- The OR of the XORs of the `n` bytes at `rsi` and `rdi`, to `rdx`. -/
def cmpBody : Prog isa :=
  .block [.movzx8 .rax (at_ .rsi 0), .movzx8 .r8 (at_ .rdi 0), .alu .xor .rax (.reg .r8), .alu .or .rdx (.reg .rax),
    .alu .add .rsi (.imm 1), .alu .add .rdi (.imm 1), .alu .sub .rcx (.imm 1)]

/-- `r15 ← 0` unless the `n` bytes at `a` and `b` are equal, without a
branch: `rdx` is the OR of the XORs of their bytes, so 0 exactly when they
are equal (`sub rdx, 1` borrows then), and `rax` the mask `-borrow`. -/
def cmpAnd (a b : Ptr) (n : Nat) : Prog isa :=
  .seq (.block (glue [(.rsi, .ptr a), (.rdi, .ptr b), (.rcx, .imm n)] ++ ([.mov32 .rdx (.imm 0)] : List Instr)))
    (.seq (.loop cmpBody .ne) (.block (([.alu .sub .rdx (.imm 1), .alu .sbb .rax (.reg .rax)] : List Instr) ++ and15)))

/-! ## Entry and exit -/

/-- The callee-saved registers, saved at `scratch + 840 + 8k`. -/
def savedRegs : List Reg := [.rbx, .r14, .r12, .r13, .rbp, .r15]

/-- Save the callee-saved registers in the working space at `rcx`, keep it
in `rbx`, `pk` in `r14`, `mu` in `r12` and `sig` in `r13`, and `r15 ← 1`. -/
def pro : List Instr :=
  (List.range 6).map (fun k => .store (at_ .rcx (oSV + 8 * k)) (savedRegs.getD k .rbx)) ++
    ([.mov .rbx (.reg .rcx), .mov .r14 (.reg .rdi), .mov .r12 (.reg .rsi), .mov .r13 (.reg .rdx),
      .mov32 .r15 (.imm 1)] : List Instr)

/-- Return `r15`, and restore the callee-saved registers (`rbx` last) but
`rbp` (slot 4), which the function never writes. -/
def epi : List Instr :=
  .mov32 .rax (.reg .r15) ::
    ([5, 3, 2, 1].map fun k => .mov (savedRegs.getD k .rbx) (.mem (at_ .rbx (oSV + 8 * k)))) ++
    ([.mov .rbx (.mem (at_ .rbx oSV))] : List Instr)

/-- Where the prologue keeps `r8`, which says whether `pk` is a prepared key. -/
def oFL : Nat := 888

/-- The flag at `FL` (the entry's `r8`). -/
def testFlag : List Instr := [.mov .rax (.mem (at_ .rbx oFL)), .alu .test .rax (.reg .rax)]

/-- The prologue, which also keeps the flag `r8` at `FL`. -/
def proF : List Instr := pro ++ [.store (at_ .rcx oFL) .r8]

end VG.Impl.MlDsa.X86_64.Verify
