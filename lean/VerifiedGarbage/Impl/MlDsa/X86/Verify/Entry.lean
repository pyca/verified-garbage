module

public import VerifiedGarbage.Impl.MlDsa.X86.Verify.Verify
public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Spec.MlDsa.Contract

/-!
# ML-DSA on x86 (32-bit): `vg_mldsa{44,65,87}_verify` and `vg_mldsa{44,65,87}_verify_prepared_matrix`

Both are leaves that call the verification code they share,
`vg_mldsa*_verify_core` (`Verify.verify`, named `n`, with the code `f`), with
their own `pk`, `mu`, `sig` and `scratch`:

* `vg_mldsa*_verify` has it compute `t̂₁` and `Â` (`coreWith` 0);
* `vg_mldsa*_verify_prepared_matrix`, whose `pk` is a matrix key
  (`Spec.MlDsa.MatrixKey`), has it use the key's rows (`coreWith` 1), if the
  key's flag is not 0; otherwise it does as `vg_mldsa*_verify`.

Every address and branch depends only on the pointers and the key's flag.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86.Verify

open VG.X86
open VG.Impl.MlDsa (KeyForm)
open VG.Impl.MlKem.X86 (Buf leaf at_)
open VG.Impl.MlDsa.X86.KeyGen (Arg callPR)
open VG.Spec.MlDsa (Params)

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

/-- The core's arguments. (`pk` may be a matrix key, of which the core uses more than `pkLen` bytes.) -/
def coreArgs : List Arg :=
  [.buf ⟨0, 0, p.pkLen⟩, .buf ⟨1, 0, 64⟩, .buf ⟨2, 0, p.sigLen⟩, .buf (sb 0 (coreLen p))]

/-- The word `KEYS` of `scratch` set to `v`, and the call of the core `f`, named `n`. -/
def coreWith (n : String) (f : Prog isa) (v : Nat) : Prog isa :=
  .seq (.block [.mov .eax (.imm (BitVec.ofNat 32 v)), .store (at_ .esi oKEYS) .eax]) (callPR vS n f (coreArgs p))

/-- The body, with a key of the form `k`. -/
def entryBody (n : String) (f : Prog isa) : KeyForm → Prog isa
  | .encoded => .seq (.block [.mov .esi (.mem (at_ .esp (20 + 4 * vS)))]) (coreWith p n f 0)
  | .matrix => .seq (.block [.mov .esi (.mem (at_ .esp (20 + 4 * vS)))]) 
      (ifFlag p.pkLen (coreWith p n f 1) (.block [.mov .eax (.imm 0)]))

/-- `vg_mldsa{44,65,87}_verify`, calling the core `f`, named `n`. -/
def verifyEntry (n : String) (f : Prog isa) : Prog isa := leaf (entryBody p n f .encoded)

/-- `vg_mldsa{44,65,87}_verify_prepared_matrix`, calling the core `f`, named `n`, likewise. -/
def verifyPrepared (n : String) (f : Prog isa) : Prog isa := leaf (entryBody p n f .matrix)

end

end VG.Impl.MlDsa.X86.Verify
