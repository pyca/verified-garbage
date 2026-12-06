module

public import VerifiedGarbage.Impl.MlKem.X86_64.DecapsJ8
public import VerifiedGarbage.Impl.MlKem.X86_64.KeyGenH16

/-!
# ML-KEM on x86-64: decapsulation with the matrix kept after the key

`vg_mlkem*_decaps_matrix` (`Spec/MlKem/Matrix.lean`) takes `dk` followed by
room for the matrix `Â` and a flag, a 64-bit word that is 0 or 1. Its code
reads the flag (`onWord`): where it is 1, `Â` is there, as 16-bit
polynomials, and decapsulation reads it (`kemDecapsMat`, `Kem16.lean`)
rather than sample it; where it is 0, it is decapsulation's code. The code
that reads `Â` has 16-bit polynomials, so only the implementations that have
them read it.

`vg_mlkem*_keygen_matrix` keeps `Â`: key generation that hashes `ek` in the
rows (`KeyGenH16.lean`) copies it from `scratch` after the key once the keys
are written, and sets the flag (`keyGenM`).
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64

open VG.X86_64

/-- `mov rax, [rdi + off]; cmp rax, t`. -/
def testWord (off t : Nat) : List Instr :=
  [.mov .rax (.mem { base := .rdi, disp := off }), .alu .cmp .rax (.imm (BitVec.ofNat 32 t))]

/-- `c₁` where the word at `rdi + off` is at least `t` (unsigned), `c₂` where
it is not. -/
def onWord (off t : Nat) (c₁ c₂ : Prog isa) : Prog isa :=
  .seq (.block (testWord off t)) (Code.iteCold .ae c₁ c₂)

namespace KeyGenH16

variable (K : Kem16)

/-- `Â`, from `scratch`, to the `512 k²` bytes after the key in `dk`, and the
flag after them set to 1. -/
def keepMat : Prog isa :=
  .seq (copy (.r13, K.L.dkLen) (sc K.oA) (512 * K.L.k * K.L.k))
    (.block (setW (.r13, K.L.dkLen + 512 * K.L.k * K.L.k) 1))

/-- `rows`, keeping `Â` after the key (`keepMat`) once the keys are written. -/
def rowsM (c : Callee4) (b : Nat → Prog isa) (p : Prog isa) : Prog isa :=
  .seq (frag0 K c.prfName p) (.seq (.block (Encaps16.hzero K)) (.seq (cbdP K c.arith 0) (.seq (cbdP K c.arith 1) (.seq (nttAt K c.mul)
    (.seq (ifOk (rowAt K c.mul 0)) (.seq (frag K c b 1) (.seq (ifOk (rowAt K c.mul 1)) (.seq (frag K c b 2)
      (ifOk (.seq (rowAt K c.mul 2) (.seq (tail K c.keccak) (keepMat K))))))))))))

end KeyGenH16

open KeyGen KeyGenH16 in
/-- `kemKeyGenH16`, keeping `Â` after the key (`rowsM`). -/
def kemKeyGenH16M (K : Kem16) (c : Callee4) (b : Nat → Prog isa) (p : Prog isa) : Prog isa :=
  .seq (.block pro) (.seq (gRho K.L c.keccak) (.seq (c.prfs 2 4 (K.oPR + 256) (K.oW / 32))
    (.seq (seqR (Top16.cbdN K c.arith) 2 4) (.seq (rowsM K c b p) (.block topEpi)))))

/-- `vg_mlkem768_keygen_matrix`'s body: for an implementation that hashes
`ek` in the rows (`kemKeyGenHSel`), keeping `Â` after the key
(`kemKeyGenH16M`); for any other, as `keygen`, which leaves the bytes after
the key as they were. -/
def keyGenM (c : Callee4) : Prog isa :=
  match c.batchHM16, c.batchP16 with
  | some b, some p => kemKeyGenH16M kem768w c b p
  | _, _ => kemKeyGenSel kem768w c

/-- The name of `keyGenM c`: `keygen`'s body's where it keeps no matrix, its
code then being that body's, which is emitted once. -/
def keyGenMName (c : Callee4) : String :=
  match c.batchHM16, c.batchP16 with
  | some _, some _ => "vg_mlkem768_keygen_matrix_body"
  | _, _ => "vg_mlkem768_keygen_body"

/-- `vg_mlkem768_decaps_matrix`'s body: for an implementation with 16-bit
polynomials (`Callee4.s16`), with `Â` from `dk` where the flag after it (at
byte 7008) is set, and as `decaps` where it is not; for any other, as
`decaps`, which never reads the matrix. -/
def decapsM (c : Callee4) : Prog isa :=
  if c.s16.isSome then onWord 7008 1 (kemDecapsMat kem768w c) (decaps c) else decaps c

/-- The name of `decapsM c`: `decaps`'s body's where it never reads the
matrix, its code then being that body's, which is emitted once. -/
def decapsMName (c : Callee4) : String :=
  if c.s16.isSome then "vg_mlkem768_decaps_matrix_body" else "vg_mlkem768_decaps_body"

end VG.Impl.MlKem.X86_64
