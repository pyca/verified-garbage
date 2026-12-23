module

public import VerifiedGarbage.Impl.MlDsa.X86.Verify.Verify
public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Spec.MlDsa.Contract

/-!
# ML-DSA on x86 (32-bit): `vg_mldsa{44,65,87}_verify` and `vg_mldsa{44,65,87}_verify_prepared_matrix`

Both are leaves that call the verification code they share,
`vg_mldsa*_verify_core` (`Verify.verify`, named `n`, with the code `f`), with
their own `pk`, `mu`, `sig` and `scratch`, and `t1`, the `k` polynomials
`t̂₁[r] = NTT(t₁[r] · 2ᵈ)` of the public key, in the last `1024 k` bytes of
`scratch` (`oT1 p`), which the core does not use:

* `vg_mldsa*_verify` computes them (`direct`): `t₁[r]` unpacked
  (`vg_mldsa_unpack_t1`) and transformed (`vg_mldsa_ntt`, with the first
  1024 bytes of `scratch` as its working space); and the core samples `Â`;
* `vg_mldsa*_verify_prepared_matrix`, whose `pk` is a matrix key
  (`Spec.MlDsa.MatrixKey`), copies them and `Â` from the key's rows to where
  the core finds them (`load`), if the key's flag is not 0, and otherwise
  does as `vg_mldsa*_verify`.

Every address and branch depends only on the pointers and the key's flag.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86.Verify

open VG.X86
open VG.Impl.MlDsa (KeyForm)
open VG.Impl.MlKem.X86 (Buf leaf at_ copyW)
open VG.Impl.MlDsa.X86.KeyGen (Arg callP callPR seqR)
open VG.Spec.MlDsa (Params matrixKeyRows)

/-- The name of `vg_mldsa*_verify_core`, for the module `module`. -/
def coreName (module : String) : String := s!"vg_{module}_verify_core"

/-- The name the message functions call `vg_mldsa*_verify` by, for the module
`module`: the same code as verified, without the cleanup of the exported
function, which the message functions' own cleanup covers. -/
def entryName (module : String) : String := s!"vg_{module}_verify_entry"

/-- The name the message functions call `vg_mldsa*_verify_prepared_matrix` by, for the
module `module`, likewise. -/
def preparedEntryName (module : String) : String := s!"vg_{module}_verify_prepared_matrix_entry"

/-- `t` if the flag of the matrix key at argument 0, whose encoding has `len` bytes, is not 0, and
`e` otherwise. The flag is 0 or 1, so its low word decides. -/
def ifFlag (len : Nat) (t e : Prog isa) : Prog isa :=
  .seq (.block [.mov .eax (.mem (at_ .esp 20))])
    (.seq (.block [.mov .eax (.mem (at_ .eax len)), .alu .test .eax (.reg .eax)]) (.ite .ne t e))

section
variable (p : Params)

/-- Where `t̂₁` is in `scratch`: its last `1024 k` bytes. -/
abbrev oT1 : Nat := Spec.MlDsa.scratchWords p * 8 - 1024 * p.k

/-- `t̂₁[r]`, in `scratch`. -/
abbrev t1S (r : Nat) : Buf := sb (oT1 p + 1024 * r) 1024

/-- The core's arguments. -/
def coreArgs : List Arg :=
  [.buf ⟨0, 0, p.pkLen⟩, .buf ⟨1, 0, 64⟩, .buf ⟨2, 0, p.sigLen⟩, .buf (sb 0 (oT1 p)), .buf (sb (oT1 p) (1024 * p.k))]

/-- `t̂₁[r] = NTT(t₁[r] · 2ᵈ)` to `t1S r`. -/
def t1One (P : Prims) (r : Nat) : Prog isa :=
  .seq (callP vS "vg_mldsa_unpack_t1" P.unpackT1 [.buf ⟨0, 32 + 320 * r, 320⟩, .buf (t1S p r)])
    (callP vS "vg_mldsa_ntt" P.ntt [.buf (t1S p r), .buf (sb 0 1024)])

/-- The word `KEYS` of `scratch` set to `v`, and the call of the core `f`, named `n`. -/
def coreWith (n : String) (f : Prog isa) (v : Nat) : Prog isa :=
  .seq (.block [.mov .eax (.imm (BitVec.ofNat 32 v)), .store (at_ .esi oKEYS) .eax]) (callPR vS n f (coreArgs p))

/-- `t̂₁` computed, and the core sampling `Â`. -/
def direct (P : Prims) (n : String) (f : Prog isa) : Prog isa :=
  .seq (seqR (t1One p P) 0 p.k) (coreWith p n f 0)

/-- Row `r` of the matrix key: `t̂₁[r]`, then `Â[r, 0], …, Â[r, ℓ - 1]`. -/
abbrev rowT (r : Nat) : Buf := ⟨0, matrixKeyRows p.pkLen + 1024 * ((p.ℓ + 1) * r), 1024⟩
abbrev rowA (r : Nat) : Buf := ⟨0, matrixKeyRows p.pkLen + 1024 * ((p.ℓ + 1) * r + 1), 1024 * p.ℓ⟩

/-- Row `r` of the matrix key to `t̂₁[r]` and `Â[r, 0], …`. -/
def loadOne (r : Nat) : Prog isa :=
  .seq (copyW vS (rowT p r) (t1S p r) 256) (copyW vS (rowA p r) (sb (oP (20 + 8 * r)) (1024 * p.ℓ)) (256 * p.ℓ))

/-- `t̂₁` and `Â` from the matrix key, and the core with them. -/
def load (n : String) (f : Prog isa) : Prog isa := .seq (seqR (loadOne p) 0 p.k) (coreWith p n f 1)

/-- The body, with a key of the form `k`. -/
def entryBody (P : Prims) (n : String) (f : Prog isa) : KeyForm → Prog isa
  | .encoded => .seq (.block [.mov .esi (.mem (at_ .esp (20 + 4 * vS)))]) (direct p P n f)
  | .matrix => .seq (.block [.mov .esi (.mem (at_ .esp (20 + 4 * vS)))]) (ifFlag p.pkLen (load p n f) (direct p P n f))

/-- `vg_mldsa{44,65,87}_verify`, calling the core `f`, named `n`, with the primitives `P`. -/
def verifyEntry (P : Prims) (n : String) (f : Prog isa) : Prog isa := leaf (entryBody p P n f .encoded)

/-- `vg_mldsa{44,65,87}_verify_prepared_matrix`, calling the core `f`, named `n`, likewise. -/
def verifyPrepared (P : Prims) (n : String) (f : Prog isa) : Prog isa := leaf (entryBody p P n f .matrix)

end

end VG.Impl.MlDsa.X86.Verify
