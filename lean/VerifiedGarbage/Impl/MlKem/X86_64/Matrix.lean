module

public import VerifiedGarbage.Impl.MlKem.X86_64.DecapsJ16
public import VerifiedGarbage.Impl.MlKem.X86_64.DecapsLanes
public import VerifiedGarbage.Impl.MlKem.X86_64.KeyGenH16
public import VerifiedGarbage.Impl.MlKem1024.X86_64.Kem

/-!
# ML-KEM on x86-64: decapsulation with the matrix kept after the key

`vg_mlkem*_keygen_matrix` and `vg_mlkem*_decaps_matrix`
(`Spec/MlKem/Matrix.lean`) take `dk` followed by room for the matrix `Â` and
a flag, a 64-bit word that is 0 or 1 (`Kem16.flagAt`). The code here is
written once for both parameter sets.

Key generation with 16-bit polynomials (`kemKeyGenH16M` and
`kemKeyGenH1024M`, which hash `ek` in the matrix's fragments) samples `Â`
straight to its place after the key, and sets the flag once the keys are
written, where every `SampleNTT` succeeded (`lastRow`). Decapsulation reads
the flag (`onWord`): where it is 1, `Â` is there, as 16-bit polynomials, and
decapsulation reads it (`kemDecapsMatSel`, `DecapsLanes.lean`) rather than
sample it; where it is 0, it is decapsulation's code. Implementations without
16-bit polynomials keep no matrix and read none: their functions are
`keygen`'s and `decaps`'s.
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

/-- Where the flag is in `dk`: after the key and the `k²` entries of `Â`, 512
bytes each. -/
def Kem16.flagAt (K : Kem16) : Nat := K.L.dkLen + 512 * K.L.k * K.L.k

/-- The last row of `t̂` (`i`), the tail, `hd` blocks of `ek` absorbed, and the
flag set to 1, where every `SampleNTT` succeeded; where one did not, the
room for `Â` and the flag zeroed, so that what is there does not depend on
where it failed. -/
def lastRow (K : Kem16) (c : Callee4) (i hd : Nat) : Prog isa :=
  ifOkElse
    (.seq (KeyGenH16.rowAt K c.mul i) (.seq (KeyGenH16.tail K c.keccak hd) (.block (setW (.r13, K.flagAt) 1))))
    (.seq (zeroY (.r13, K.L.dkLen) (512 * K.L.k * K.L.k)) (.block (setW (.r13, K.flagAt) 0)))

/-- ML-KEM-768's key generation hashing `ek` in the matrix's fragments, keeping `Â` after the key. -/
abbrev kemKeyGenH16M (K : Kem16) (c : Callee4) (b : Nat → Prog isa) (p : Prog isa) : Prog isa :=
  kemKeyGenH16With K c b p (lastRow K c 2 5)

/-- `kemKeyGenH16M` with eight Keccak states. -/
abbrev kemKeyGenH8M (K : Kem16) (c : Callee4) (b : Nat → Prog isa) : Prog isa :=
  kemKeyGenH8With K c b (lastRow K c 2 3)

/-- ML-KEM-1024's key generation hashing `ek` in the matrix's fragments, keeping `Â` after the key. -/
abbrev kemKeyGenH1024M (K : Kem16) (c : Callee4) (p : String × Prog isa) (b : Nat → Prog isa) : Prog isa :=
  kemKeyGenH1024With K c p b (lastRow K c 3 8)

/-- ML-KEM-768's layout of `scratch` for key generation that keeps `Â` after
the key: `kem768w`'s with room for four entries of `Â`, not nine. -/
def kem768k : Kem16 := { kem768w with oR := 4096, oZ := 7168, oW := 7168, oPR := 15360, oSH := 15360, oEH := 18432 }

/-- ML-KEM-768's layout of `scratch` for key generation with eight Keccak states:
two working spaces of the samplers, from 5120, before which are the noise, read
before the last entries of `Â` are sampled to its place, and, in the second one's place
once the noise is sampled, `ŝ` and `ê`. -/
def kem768k8 : Kem16 := { kem768k with oR := 2048, oZ := 5120, oW := 5120 }

/-- ML-KEM-1024's layout of `scratch` for key generation that keeps `Â` after
the key: `kem1024w`'s with room for four entries of `Â`, not sixteen, and
eight other polynomials, not nine. -/
def kem1024k : Kem16 :=
  { VG.Impl.MlKem1024.X86_64.kem1024w with
    oR := 4096, oZ := 8192, oW := 8192, oPR := 16384, oSH := 16384, oEH := 20480 }

/-- `vg_mlkem768_keygen_matrix`'s body: hashing `ek` in the matrix's fragments,
keeping `Â`, where the implementation has them (with eight Keccak states where it
has their functions), and `kemKeyGen` otherwise,
which leaves the bytes after the key as they were. -/
def keyGenM (c : Callee4) : Prog isa :=
  match c.batchHM16, c.batchP16 with
  | some b, some p => if c.s8 = true then kemKeyGenH8M kem768k8 c b else kemKeyGenH16M kem768k c b p
  | _, _ => kemKeyGen kem768 c

/-- `vg_mlkem1024_keygen_matrix`'s body, as `keyGenM`. -/
def keyGen1024M (c : Callee4) : Prog isa :=
  match c.s16, c.batchHM16 with
  | some p, some b => kemKeyGenH1024M kem1024k c p b
  | _, _ => kemKeyGen VG.Impl.MlKem1024.X86_64.kem1024 c

/-- The name of the body of `vg_mlkem<256k>_<fn>_matrix`: that of `<fn>`'s
body where it keeps or reads no matrix (`keeps`), its code then being that
body's, which is emitted once. -/
def matrixName (k : Nat) (fn : String) (keeps : Bool) : String :=
  if keeps then s!"vg_mlkem{256 * k}_{fn}_matrix_body" else s!"vg_mlkem{256 * k}_{fn}_body"

/-- Whether `keyGenM c` keeps `Â`. -/
def keyGenKeeps (c : Callee4) : Bool := c.batchHM16.isSome && c.batchP16.isSome

/-- Whether `keyGen1024M c` keeps `Â`. -/
def keyGen1024Keeps (c : Callee4) : Bool := c.s16.isSome && c.batchHM16.isSome

/-- `vg_mlkem*_decaps_matrix`'s body, of the parameter set of `K`: for an
implementation with 16-bit polynomials (`Callee4.s16`), with `Â` from `dk`
where the flag after it is set, and as `decaps`, `d`, where it is not; for
any other, `d`, which never reads the matrix. -/
def decapsMWith (K : Kem16) (c : Callee4) (d : Prog isa) : Prog isa :=
  if c.s16.isSome then onWord K.flagAt 1 (kemDecapsMatSel K c) d else d

/-- `vg_mlkem768_decaps_matrix`'s body. -/
abbrev decapsM (c : Callee4) : Prog isa := decapsMWith kem768w c (decaps c)

/-- `vg_mlkem1024_decaps_matrix`'s body. -/
abbrev decaps1024M (c : Callee4) : Prog isa :=
  decapsMWith VG.Impl.MlKem1024.X86_64.kem1024w c (VG.Impl.MlKem1024.X86_64.decaps1024 c)

end VG.Impl.MlKem.X86_64
