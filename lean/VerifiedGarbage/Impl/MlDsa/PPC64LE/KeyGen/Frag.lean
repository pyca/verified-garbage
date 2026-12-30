module

public import VerifiedGarbage.Impl.MlKem.PPC64LE.Top
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Arith
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.Pair

/-!
# ML-DSA on PPC64LE: the pieces of the top-level functions

As on 32-bit ARM (`Impl/MlDsa/Arm/KeyGen/Frag.lean`): the top-level
functions are sequences of calls of ML-DSA's polynomial primitives
(`Proof/MlDsa/Contract.lean`) and of the SHA-3 sponge functions, on buffers in
their working space `scratch` and their arguments. Like ML-KEM's top-level
functions (`Impl/MlKem/PPC64LE/Top.lean`, whose sponge routine `hash`, byte
copy `copy` and saving of our caller's registers they use), they keep
`scratch` in `r31` and their other arguments in `r28`–`r30`, the AND of the
results so far in `r24`, and save our caller's `r24`–`r31` and our return
address in `scratch` (at 840, `oSave`): callee-saved registers, which the
functions they call preserve.

A buffer is at `p.1 + p.2` for a pointer `p` (a register and an offset).
Each call is preceded by the moves of its arguments into `r3`–`r10`
(`glue`): one `addi` or two for a pointer at a small offset, `li` for a small
integer, and otherwise `lis` and `ori` (then `add` for a pointer), so that
any offset or integer below 2³¹ can be moved, whatever the parameter set.
Every argument is in a register.
-/

@[expose] public section

namespace VG.Impl.MlDsa.PPC64LE.KeyGen

open VG.PPC64LE
open VG.Impl.MlDsa.PPC64LE.Arith (loadImm)
open VG.Impl.Sha3.PPC64LE.Stream (mov)

/-- A pointer: a register and an offset. -/
abbrev Ptr := Reg × Nat

/-! ## Moves -/

/-- An argument: a pointer, or an integer. -/
inductive Arg
  | ptr (p : Ptr)
  | imm (v : Nat)

/-- `d ← b + o`. In `addi`, `r0` stands for zero. -/
def addOff (d b : Reg) (o : Nat) : List Instr :=
  if b ≠ .r0 ∧ d ≠ .r0 ∧ o < 0xFFF0 then
    if o < 0x8000 then [.addi d b o] else [.addi d b 0x7FF0, .addi d d (o - 0x7FF0)]
  else loadImm d o ++ ([.add d b d] : List Instr)

/-- `d ← a`. -/
def Arg.instrs (d : Reg) : Arg → List Instr
  | .ptr p => addOff d p.1 p.2
  | .imm v => if v < 0x8000 then [.li d v] else loadImm d v

/-- The moves of the arguments `as` into their registers. -/
def glue : List (Reg × Arg) → List Instr
  | [] => []
  | (d, a) :: as => a.instrs d ++ glue as

/-- The moves of the arguments, then a call. -/
def callAt (name : String) (c : Prog isa) (as : List (Reg × Arg)) : Prog isa :=
  .seq (.block (glue as)) (.call name c)

/-- The byte `v` to `p` (`v`, `p.2 < 2¹⁵`). -/
def setB (p : Ptr) (v : Nat) : List Instr := [.li .r0 v, .stb .r0 p.1 p.2]

/-- `f a, f (a + 1), …, f (a + n - 1)`, in sequence. -/
def seqR (f : Nat → Prog isa) (a : Nat) : Nat → Prog isa
  | 0 => .block []
  | n + 1 => .seq (f a) (seqR f (a + 1) n)

/-! ## Results -/

/-- `r3 ←` its low word (the result is a `u32`, and the rest of the register
is anything), then `r24 ← r24 ∧ r3`. -/
def and24 : List Instr := [.lsr .w .r3 .r3 0, .logic .and .r24 .r24 .r3]

def maskBody : List Instr :=
  [.load .w .r6 .r4 0, .logic .andc .r6 .r6 .r7, .store .w .r6 .r4 0, .addi .r4 .r4 4, .subi .r5 .r5 1]

/-- `vg_mldsa_mask_poly(r4, r7)`: every coefficient of the polynomial at `r4` `∧ ¬r7`. -/
def maskPoly : Prog isa := .seq (.block [.li .r5 256]) (.loop (.block maskBody) (.nonzero .d .r5))

/-- The polynomial at `a` masked by the result `res` (0 or 1) of the sampler
that wrote it: unchanged if 1, and zero if 0, so that it is reduced either
way, without a branch: `r7 ← res - 1`, whose complement is `-res`. -/
def maskR (res : Reg) (a : Ptr) : Prog isa :=
  .seq (.block (([.subi .r7 res 1] : List Instr) ++ Arg.instrs .r4 (.ptr a))) (.call "vg_mldsa_mask_poly" maskPoly)

/-- `maskR` by `r3`, the result of a sampler (after `and24`). -/
def mask (a : Ptr) : Prog isa := maskR .r3 a

/-- A sampler's call, its result ANDed into `r24`, and its output masked. -/
def sampled (call : Prog isa) (a : Ptr) : Prog isa :=
  .seq call (.seq (.block and24) (mask a))

/-! ## Two entries of `Â` at once -/

/-- The arguments of `vg_mldsa_rej_ntt_x2`: `ρ`, the two outputs, its
working space and the indices `x₀ + 256 y₀` and `x₁ + 256 y₁` of the seeds
`ρ ‖ x₀ ‖ y₀` and `ρ ‖ x₁ ‖ y₁`. -/
def pairArgs (rho a0 a1 w : Ptr) (x0 y0 x1 y1 : Nat) : List (Reg × Arg) :=
  [(.r3, .ptr rho), (.r4, .ptr a0), (.r5, .ptr a1), (.r6, .ptr w), (.r7, .imm (x0 + 256 * y0)),
    (.r8, .imm (x1 + 256 * y1))]

def pairAt (rho a0 a1 w : Ptr) (x0 y0 x1 y1 : Nat) : Prog isa :=
  callAt Impl.MlDsa.PPC64LE.Sample.pairName Impl.MlDsa.PPC64LE.Sample.rejPair (pairArgs rho a0 a1 w x0 y0 x1 y1)

/-- `r24 ← r24 ∧ r3 ∧ r4`: the two results of `vg_mldsa_rej_ntt_x2`, each 0
or 1. -/
def and2 : List Instr := [.logic .and .r24 .r24 .r3, .logic .and .r24 .r24 .r4]

/-- `vg_mldsa_rej_ntt_x2`'s results ANDed into `r24`, and its outputs `a0`
and `a1` masked by them: `a1` first, by `r4`, which the mask overwrites. -/
def sampled2 (a0 a1 : Ptr) : Prog isa :=
  .seq (.block and2) (.seq (maskR .r4 a1) (maskR .r3 a0))

/-! ## Entry and exit -/

/-- Our caller's `r24`–`r31` and our return address saved in `scratch` (in
`r6`), the arguments moved to `r28`–`r31`, and `r24 ← 1`. -/
def pro : List Instr :=
  Impl.MlKem.PPC64LE.topSave .r6 ++
    ([mov .r30 .r3, mov .r29 .r4, mov .r28 .r5, mov .r31 .r6, .li .r24 1] : List Instr)

end VG.Impl.MlDsa.PPC64LE.KeyGen
