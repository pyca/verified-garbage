module

public import VerifiedGarbage.Impl.Dsa.X86_64.Joint
public import VerifiedGarbage.Impl.Dsa.X86_64.PublicPower

/-!
# DSA signing and verification arithmetic on x86-64

The core is called after workspace setup and public parameter checks. It
always evaluates every secret-dependent arithmetic operation. Range checks,
the key-consistency mask, final comparison and output masking belong to the
entry points; these internal programs are not separately exposed as APIs.

Scalar buffers use the caller's q_len, including leading-zero padding.
The digest operand uses the public min(digest_len, bitLength(q)/8).
-/

@[expose] public section

namespace VG.Impl.Dsa.X86_64.Core

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Rsa.X86_64 VG.Impl.Dsa.Layout

/-- A saved field at the outer workspace base. -/
def field (f : Field) : MemOp := { base := .rdi, disp := f.offset }

/-- Operand pointer in rax. The current workspace is the outer workspace. -/
def pointer : Pointer → List Instr
  | .input f => [.mov .rax (.mem (field f))]
  | .local offset => [.mov .rax (.reg .rdi), .alu .add .rax (.imm (BitVec.ofNat 32 offset))]
  | .signatureS => [.mov .rax (.mem (field .signature)), .alu .add .rax (.mem (field .qLen))]

/-- Store a pointer and its public byte length in the call header. -/
def operand (slot lenSlot : Nat) (value : Operand) : List Instr :=
  pointer value.pointer ++
    ([.store (hdr slot) .rax, .mov .rax (.mem (field value.length)), .store (hdr lenSlot) .rax] : List Instr)

/-- Enter the p or q workspace at its fixed offset. -/
def enter (offset : Nat) : List Instr := [.alu .add .rdi (.imm (BitVec.ofNat 32 offset))]

/-- Return to the outer workspace after writing an arithmetic result. -/
def finish (sh : String → Prog isa → Prog isa := fun _ c => c) : List (Prog isa) := [Arithmetic.store aY result resultLen sh, .block [Crt.leave]]

def pow (sq : Prog isa) (mul : Nat → Nat → Nat → Prog isa) (ws : Nat) (base exponent output : Operand) (sh : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  seqs ([.block (operand arg argLen base ++ operand arg2 arg2Len exponent ++
    operand result resultLen output ++ enter ws),
    Arithmetic.power sq mul arg argLen arg2 arg2Len sh] ++ finish sh)

/-- Only for exponents declared public by the caller's contract. -/
def publicPow (sq : Prog isa) (mul : Nat → Nat → Nat → Prog isa) (ws : Nat) (base exponent output : Operand) (sh : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  seqs ([.block (operand arg argLen base ++ operand arg2 arg2Len exponent ++
    operand result resultLen output ++ enter ws),
    PublicPower.power sq mul arg argLen arg2 arg2Len sh] ++ finish sh)

/-- Joint exponentiation uses the verification scalars u/v. -/
def joint (sq : Prog isa) (mul : Nat → Nat → Nat → Prog isa) (ws : Nat) (a b output : Operand) (sh : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  seqs ([.block (operand arg argLen a ++ operand arg2 arg2Len b ++
    operand result resultLen output ++ enter ws), Joint.power sq mul sh] ++ finish sh)

def product (mul : Nat → Nat → Nat → Prog isa) (ws : Nat) (a b output : Operand) (sh : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  seqs ([.block (operand arg argLen a ++ operand arg2 arg2Len b ++
    operand result resultLen output ++ enter ws),
    Arithmetic.product mul arg argLen arg2 arg2Len sh] ++ finish sh)

def reduce (mul : Nat → Nat → Nat → Prog isa) (input output : Operand) (sh : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  seqs ([.block (operand arg argLen input ++ operand result resultLen output ++ enter qWorkspace),
    Arithmetic.reduce mul arg argLen sh] ++ finish sh)

/-- Addition of two ordinary, already reduced scalar operands. -/
def add (a b output : Operand) (sh : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  seqs ([.block (operand arg argLen a ++ operand arg2 arg2Len b ++
    operand result resultLen output ++ enter qWorkspace),
    Arithmetic.load aX arg argLen sh, Arithmetic.load aXm arg2 arg2Len sh,
    Crt.addMod aY aX aXm] ++ finish sh)

def scalar (offset : Nat) : Operand := ⟨.local offset, .qLen⟩
def element (offset : Nat) : Operand := ⟨.local offset, .pLen⟩
def generator : Operand := ⟨.input .g, .pLen⟩
def publicValue : Operand := ⟨.input .y, .pLen⟩
def privateScalar : Operand := ⟨.input .x, .qLen⟩
def nonce : Operand := ⟨.input .nonce, .qLen⟩
def signatureR : Operand := ⟨.input .signature, .qLen⟩
def signatureS : Operand := ⟨.signatureS, .qLen⟩
def digest : Operand := ⟨.input .digest, .digestPrefixLen⟩

/-- Compute the signature into r and s. Rejected scalar inputs are still
processed; the caller combines their range masks with r/s nonzero masks. -/
def sign (sq : Prog isa) (mul : Nat → Nat → Nat → Prog isa) (sh : String → Prog isa → Prog isa := fun _ c => c) : Prog isa := seqs [
  pow sq mul pWorkspace generator nonce (element t) sh,
  reduce mul (element t) (scalar r) sh,
  pow sq mul qWorkspace nonce (scalar qMinusTwo) (scalar inverse) sh,
  product mul qWorkspace privateScalar (scalar r) (scalar u) sh,
  reduce mul digest (scalar z) sh,
  add (scalar z) (scalar u) (scalar v) sh,
  product mul qWorkspace (scalar inverse) (scalar v) (scalar s) sh]

/-- Compute the verification value into u; the caller compares it with r
and combines that equality with parameter, key and scalar-range checks. -/
def verify (sq : Prog isa) (mul : Nat → Nat → Nat → Prog isa) (sh : String → Prog isa → Prog isa := fun _ c => c) : Prog isa := seqs [
  pow sq mul qWorkspace signatureS (scalar qMinusTwo) (scalar inverse) sh,
  reduce mul digest (scalar z) sh,
  product mul qWorkspace (scalar z) (scalar inverse) (scalar u) sh,
  product mul qWorkspace signatureR (scalar inverse) (scalar v) sh,
  joint sq mul pWorkspace generator publicValue (element t) sh,
  reduce mul (element t) (scalar u) sh]

end VG.Impl.Dsa.X86_64.Core
