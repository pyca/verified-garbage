module

public import VerifiedGarbage.Impl.MlDsa.RISCV64.CacheCopy
public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Impl.MlDsa.RISCV64.Verify.Verify
public import VerifiedGarbage.Spec.MlDsa.MatrixKey

/-!
# ML-DSA on RISC-V: preparing keys

`vg_mldsa*_prepare_verifying_key_matrix(pk = a0, prepared = a1, scratch = a2)`
and `vg_mldsa*_prepare_signing_key_matrix(sk = a0, prepared = a1, scratch = a2)`
write the matrix key (`Spec/MlDsa/MatrixKey.lean`) of the encoded key to
`prepared`: the key; then, from `matrixKeyRows`, the rows, each the NTT of its
polynomial of the key (`t₁[r] · 2ᵈ` or `t₀[r]`) and row `r` of `Â`; and the
flag, 1 if every entry of `Â` was sampled within its bound and 0 if not.

`prepared` need not be aligned, but the primitives' polynomials must be: each
is made in `scratch` (`oPB`) and copied a byte at a time to its place. The
working space is laid out as in verification (`Verify/Verify.lean`): the seed,
which begins with `ρ`, at `oSB`, and the primitives' working space at `oSS`.
The code keeps `scratch` in `s11`, the key in `s10` (and `s8`), `prepared` in
`s9` and the AND of the samplers' results in `s4`.

Every address and branch depends only on the pointers and `ρ`.
-/

@[expose] public section

namespace VG.Impl.MlDsa.RISCV64.PreparedKey

open VG.RISCV64
open VG.Impl.MlDsa (KeyKind)
open VG.Impl.MlKem.RISCV64 (copy topSave topEnd)
open VG.Impl.MlDsa.RISCV64.KeyGen (Ptr Arg setB seqR and24)
open VG.Impl.MlDsa.RISCV64.CacheCopy (copyN)
open VG.Impl.MlDsa.RISCV64.Verify (Prims sc oSB oP nttAt rejNttAt bitUnpackAt unpackT1At)
open VG.Impl.Sha3.RISCV64.Stream (mov)
open VG.Spec.MlDsa (Params bitlen matrixKeyRows)

section
variable (P : Prims) (p : Params) (k : KeyKind)

/-- The polynomial made in `scratch`. -/
abbrev pB : Ptr := sc (oP 0)

/-- Polynomial `j` of the rows. -/
abbrev slot (j : Nat) : Ptr := (.s9, matrixKeyRows (k.len p) + 1024 * j)

/-- The polynomial in `scratch` to polynomial `j` of the rows. -/
def out (j : Nat) : Prog isa := copyN pB (slot p k j) 1024

/-- Our caller's registers saved, the arguments moved to theirs, and `s4 ← 1`. -/
def pro : List Instr :=
  topSave .a2 ++ ([mov .s10 .a0, mov .s9 .a1, mov .s8 .a0, mov .s11 .a2, .li .s4 1] : List Instr)

/-- The key copied to `prepared`, and `ρ` to the seed. -/
def start : Prog isa := .seq (copyN (.s10, 0) (.s9, 0) (k.len p)) (copy .s10 0 .s11 oSB 32)

/-- The polynomial of the key that row `r` begins with, before its NTT: `t₁[r] · 2ᵈ` or `t₀[r]`. -/
def unpack : KeyKind → Nat → Prog isa
  | .verifying, r => unpackT1At P (.s10, 32 + 320 * r) pB
  | .signing, r => bitUnpackAt P (.s10, 128 + 32 * bitlen (2 * p.η) * (p.ℓ + p.k) + 416 * r) 416 4095 4096 pB

/-- Entry `e` of `Â`, `Â[e / ℓ, e % ℓ]`, sampled from the seed, which begins with `ρ`. -/
def sample (e : Nat) : Prog isa :=
  .seq (.block (setB (sc (oSB + 32)) (e % p.ℓ) ++ setB (sc (oSB + 33)) (e / p.ℓ))) <|
  .seq (rejNttAt P pB) <| .seq (.block and24) (out p k ((p.ℓ + 1) * (e / p.ℓ) + (e % p.ℓ + 1)))

/-- Row `r`. -/
def row (r : Nat) : Prog isa :=
  .seq (unpack P p k r) <| .seq (nttAt P pB) <| .seq (out p k ((p.ℓ + 1) * r)) (seqR (sample P p k) (p.ℓ * r) p.ℓ)

/-- The flag, `s4`, after the key: its bytes, the first `s4` and the others 0. -/
def flag : List Instr :=
  Arg.instrs .a1 (.ptr (.s9, k.len p)) ++
    ([.li .t0 0, .store .b .s4 .a1 0, .store .b .t0 .a1 1, .store .b .t0 .a1 2, .store .b .t0 .a1 3,
      .store .b .t0 .a1 4, .store .b .t0 .a1 5, .store .b .t0 .a1 6, .store .b .t0 .a1 7] : List Instr)

/-- `vg_mldsa{44,65,87}_prepare_verifying_key_matrix` and `vg_mldsa{44,65,87}_prepare_signing_key_matrix`,
with the primitives `P`. -/
def prepare : Prog isa :=
  .seq (.block pro) <| .seq (start p k) <| .seq (seqR (row P p k) 0 p.k) <| .seq (.block (flag p k)) (.block topEnd)

end

end VG.Impl.MlDsa.RISCV64.PreparedKey
