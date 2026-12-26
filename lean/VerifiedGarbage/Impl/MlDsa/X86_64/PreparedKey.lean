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
keeps `scratch` in `rbx`, `key` in `r14` and `prepared` in `r12`, and makes
every polynomial in `prepared`: `scratch` holds only the registers it saves, the
seeds and the working space of what it calls (13 KiB in all).

1. The encoded key to `prepared`, where the rest reads it.
2. `Â` to its place, from the first 32 bytes of the key, `ρ` (`matrix`), eight
   entries at a time; `r15` is 1 if every `RejNTTPoly` finished, and 0
   otherwise. The sampler writes eight polynomials next to each other, but the
   place before each row is that of the key's polynomial, so those that belong
   to the next rows then move on by as many (`moveRun`).
3. For each row `r`, before its entries of `Â`: the polynomial of the key that
   belongs to the row, `t₁[r] · 2ᵈ` or `t₀[r]`, decoded, and its NTT, whose
   coefficients `vg_mldsa_canonical` reduces to `[0, q)` as the matrix key has
   them.
4. `r15` to the key's flag.

Every address and branch depends only on the pointers and on `ρ`.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64

namespace PreparedKey

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_)
open VG.Impl.MlDsa.X86_64.Verify (Ptr Prims Caller direct seqR sc oSB8 oSS unpackT1At bitUnpackAt nttAt rej8At sampled8 setSR glue)
open VG.Impl.MlKem.X86_64 (xb xmov)
open VG.Impl.MlDsa.X86_64.Sign (copy lea)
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

/-- An iteration of `copyUp`: the 64 bytes before `rdi`, `δ` bytes on. -/
def upBody (δ : Nat) : List Instr :=
  .alu .sub .rdi (.imm 64) ::
    (List.range 4).flatMap (fun i => [.movdquLoad .xmm0 (at_ .rdi (16 * i)), .movdquStore (at_ .rdi (δ + 16 * i)) .xmm0]) ++
    [.alu .sub .rcx (.imm 1)]

/-- Copy the `n` bytes at `src`, a multiple of 64, to `δ ≥ 64` bytes on, the last 64 first, so that
the two may overlap. -/
def copyUp (src : Ptr) (δ n : Nat) : Prog isa :=
  .seq (.block (lea .rdi (src.1, src.2 + n) ++ ([.mov32 .rcx (.imm (BitVec.ofNat 32 (n / 64)))] : List Instr)))
    (.loop (.block (upBody δ)) .ne)

section
variable (P : Prims) (p : Params) (k : KeyKind) (cl : Caller := direct)

/-- Polynomial `i` of row `r` of the matrix key: the key's, and then the entries of `Â`. -/
abbrev pE (r i : Nat) : Ptr := (.r12, matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * r + i))

/-- Where entry `e` of `Â`, `Â[e / ℓ, e % ℓ]`, is in the matrix key. -/
abbrev eP (e : Nat) : Ptr := pE p k (e / p.ℓ) (e % p.ℓ + 1)

/-- The polynomial `j` polynomials after entry `e`, in memory. -/
abbrev nP (e j : Nat) : Ptr := (.r12, (eP p k e).2 + 1024 * j)

/-- The first of the entries from `e` that is `s` rows after `e`'s, from `e` on. -/
def runA (e s : Nat) : Nat := p.ℓ * (e / p.ℓ + s) - e

/-- Those of entries `e, …, e + 7` that are `s` rows after `e`'s to their places, `s` polynomials
on from where they are right after entry `e`. -/
def moveRun (e s : Nat) : Prog isa :=
  if runA p e s < 8 then
    copyUp (nP p k e (runA p e s)) (1024 * s) (1024 * (min 8 (runA p e (s + 1)) - runA p e s))
  else .block []

/-- Entries `e, …, e + 7` of `Â`. -/
def aOct (e : Nat) : Prog isa :=
  .seq (seqR (fun j => .block (setSR p e j)) 0 8)
    (.seq (sampled8 (rej8At P (eP p k e) (sc oSS) cl) (eP p k e)) (.seq (moveRun p k e 2) (moveRun p k e 1)))

/-- `ρ` to the seeds. -/
def rhos : Prog isa := seqR (fun j => copy (sc (oSB8 + 34 * j)) (.r12, 0) 32) 0 8

/-- `Â`: its entries eight at a time, and then, if there are any after the last eight, its last
eight, sampling again some done already. -/
def matrix : Prog isa :=
  .seq rhos (.seq (seqR (fun g => aOct P p k cl (8 * g)) 0 (p.k * p.ℓ / 8))
    (seqR (fun _ => aOct P p k cl (p.k * p.ℓ - 8)) 0 ((p.k * p.ℓ % 8 + 7) / 8)))

/-- `t₁[r] · 2ᵈ` or `t₀[r]`, from the encoded key in `prepared`. -/
def unpack (r : Nat) : Prog isa :=
  match k with
  | .verifying => unpackT1At P (.r12, 32 + 320 * r) (pE p .verifying r 0) cl
  | .signing => bitUnpackAt P (.r12, oT0 p r) 416 4095 4096 (pE p .signing r 0) cl

/-- The polynomial of the key of row `r` of the matrix key. -/
def row (r : Nat) : Prog isa :=
  .seq (unpack P p k cl r) (.seq (nttAt P (pE p k r 0) cl) (canonAt (pE p k r 0)))

/-- `scratch` to `rcx`, where `Verify.pro` takes it, and the rest of the
prologue: `rbx = r13 = scratch`, `r14 = key`, `r12 = prepared`, and `r15 = 1`. -/
def pro : List Instr := .mov .rcx (.reg .rdx) :: Verify.pro

/-- The flag of the matrix key. -/
def setFlag : List Instr := [.store (at_ .r12 (k.len p)) .r15]

/-- `vg_mldsa*_prepare_verifying_key_matrix` or `vg_mldsa*_prepare_signing_key_matrix`. -/
def prepare : Prog isa :=
  .seq (.block pro) (.seq (copy (.r12, 0) (.r14, 0) (k.len p)) (.seq (matrix P p k cl)
    (.seq (seqR (row P p k cl) 0 p.k) (.seq (.block (setFlag p k)) (.block Verify.epi)))))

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
