module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Verify.Verify
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Frag
public import VerifiedGarbage.Impl.MlKem.X86_64.Vec
public import VerifiedGarbage.Impl.ForwardCall.X86_64Slots
public import VerifiedGarbage.Spec.MlDsa.MatrixKey

/-!
# ML-DSA on x86-64: `vg_mldsa*_prepare_verifying_key_matrix`, `vg_mldsa*_prepare_signing_key_matrix`

`prepare(key = rdi, prepared = rsi, scratch = rdx)` writes the matrix key of
the encoded key of `len` bytes to `prepared` (`Spec/MlDsa/MatrixKey.lean`). It
works in `scratch` as verification does (`Verify/Frag.lean`): it keeps
`scratch` in `rbx` (and `r13`), `key` in `r14` and `prepared` in `r12`.

1. `Â` to `scratch`, from the first 32 bytes of the key, `ρ`, as verification
   samples it (`Verify.matrix`); `r15` is 1 if every `RejNTTPoly` finished, and
   0 otherwise.
2. For each row `r`: the polynomial of the key that belongs to the row, `t₁[r] · 2ᵈ`
   or `t₀[r]`, decoded to just before row `r` of `Â` (over the last entry of the
   row before, which is copied already), its NTT, whose coefficients
   `vg_mldsa_canonical` reduces to `[0, q)` as the matrix key has them, and then
   the `ℓ + 1` polynomials from there to the row's place in `prepared`.
3. The encoded key to `prepared`, and `r15` to the key's flag.

Every address and branch depends only on the pointers and on `ρ`.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64

namespace PreparedKey

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_)
open VG.Impl.MlDsa.X86_64.Verify (Ptr Prims Caller direct seqR sc pT unpackT1At bitUnpackAt nttAt matrix glue)
open VG.Impl.MlKem.X86_64 (xb xmov)
open VG.Impl.MlDsa.X86_64.Sign (copy)
open VG.Spec.MlDsa

/-- Where `t₀[r]` is in the private key. -/
def oT0 (p : Params) (r : Nat) : Nat := 128 + 32 * bitlen (2 * p.η) * (p.ℓ + p.k) + 416 * r

/-- `q` in the doublewords of `xmm2`, `11 q` in those of `xmm3`, and `rcx = 64`. -/
def canonPre : List Instr :=
  [.mov32 .rcx (.imm 8380417), .xop (.movq .xmm2 .rcx), .xop (.pshufd .xmm2 .xmm2 0),
    .mov32 .rcx (.imm 92184587), .xop (.movq .xmm3 .rcx), .xop (.pshufd .xmm3 .xmm3 0), .mov32 .rcx (.imm 64)]

/-- The four coefficients at `rdi`, signed and less than `11 q` in size, to `[0, q)`:
`y = x + 11 q` is `2²³ k + l`, and so `l + 2¹³ k - k`, less than `2 q`, modulo `q`. -/
def canonBody : List Instr :=
  [.movdquLoad .xmm0 (at_ .rdi 0), xb .paddd .xmm0 .xmm3,
    xmov .xmm1 .xmm0, .xop (.shift .psrld .xmm1 23), .xop (.shift .pslld .xmm0 9), .xop (.shift .psrld .xmm0 9),
    xb .psubd .xmm0 .xmm1, .xop (.shift .pslld .xmm1 13), xb .paddd .xmm0 .xmm1,
    xb .psubd .xmm0 .xmm2, xmov .xmm1 .xmm0, .xop (.shift .psrad .xmm1 31), xb .pand .xmm1 .xmm2, xb .paddd .xmm0 .xmm1,
    .movdquStore (at_ .rdi 0) .xmm0, .alu .add .rdi (.imm 16), .alu .sub .rcx (.imm 1)]

/-- `vg_mldsa_canonical(f = rdi)`: the 256 coefficients at `f`, as a forward transform leaves
them, to `[0, q)`. -/
def canonFn : Prog isa := .seq (.block canonPre) (.loop (.block canonBody) .ne)

/-- The polynomial at `f`, reduced. -/
def canonAt (f : Ptr) : Prog isa := .seq (.block (glue [(.rdi, .ptr f)])) (.call "vg_mldsa_canonical" canonFn)

section
variable (P : Prims) (p : Params) (k : KeyKind) (cl : Caller := direct)

/-- `t₁[r] · 2ᵈ` or `t₀[r]`, to just before row `r` of `Â`. -/
def unpack (r : Nat) : Prog isa :=
  match k with
  | .verifying => unpackT1At P (.r14, 32 + 320 * r) (pT p.ℓ r) cl
  | .signing => bitUnpackAt P (.r14, oT0 p r) 416 4095 4096 (pT p.ℓ r) cl

/-- Where row `r` of the matrix key is. -/
def pRow (r : Nat) : Ptr := (.r12, matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * r))

/-- Row `r` of the matrix key. -/
def row (r : Nat) : Prog isa :=
  .seq (.seq (unpack P p k cl r) (.seq (nttAt P (pT p.ℓ r) cl) (canonAt (pT p.ℓ r))))
    (copy (pRow p k r) (pT p.ℓ r) (1024 * (p.ℓ + 1)))

/-- `scratch` to `rcx`, where `Verify.pro` takes it, and the rest of the
prologue: `rbx = r13 = scratch`, `r14 = key`, `r12 = prepared`, and `r15 = 1`. -/
def pro : List Instr := .mov .rcx (.reg .rdx) :: Verify.pro

/-- The flag of the matrix key. -/
def setFlag : List Instr := [.store (at_ .r12 (k.len p)) .r15]

/-- `vg_mldsa*_prepare_verifying_key_matrix` or `vg_mldsa*_prepare_signing_key_matrix`. -/
def prepare : Prog isa :=
  .seq (.block pro) (.seq (matrix P p cl) (.seq (seqR (row P p k cl) 0 p.k)
    (.seq (copy (.r12, 0) (.r14, 0) (k.len p)) (.seq (.block (setFlag p k)) (.block Verify.epi)))))

end

/-! ## The code every variant shares -/

/-- The function that decodes the key's polynomials. -/
def unpackName (P : Prims) : KeyKind → String
  | .verifying => "vg_mldsa_unpack_t1" ++ P.asfx
  | .signing => "vg_mldsa_bit_unpack" ++ P.nsfx

/-- The functions that differ between the variants, in their slots' order. -/
def slotNames (P : Prims) (k : KeyKind) : List String :=
  ["vg_mldsa_ntt" ++ P.nsfx, "vg_mldsa_rej_ntt_poly8" ++ P.sfx, unpackName P k]

/-- The slot of a function, by its number in `Verify.Caller`. -/
def slotOf : Nat → Nat
  | 0 => 0
  | 6 => 1
  | _ => 2

/-- Calls through the slots, which are above the return address. -/
abbrev slots : Caller := fun i n c => Verify.slots 8 (slotOf i) n c

/-- `prepare`, calling those functions through slots. -/
def shared (P : Prims) (p : Params) (k : KeyKind) : Prog isa := prepare P p k slots

/-- A variant's entry: the addresses of its functions in the slots, then the
shared code, called as `n`. -/
def entry (n : String) (P : Prims) (p : Params) (k : KeyKind) : Prog isa :=
  VG.Impl.ForwardCall.X86_64.forwardAt 24 0 (slotNames P k) n (shared P p k)

end PreparedKey

end VG.Impl.MlDsa.X86_64
