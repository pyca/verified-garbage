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

Key generation with 16-bit polynomials keeps `Â`: once the keys are written,
where every `SampleNTT` succeeded, it copies `Â` from `scratch` after the
key and sets the flag (`keepMat`), whichever way it computes the keys
(`kemKeyGen16M`, and `kemKeyGenH16M` and `kemKeyGenH1024M`, which hash `ek`
in the matrix's fragments). Decapsulation reads the flag (`onWord`): where it is 1, `Â` is there,
as 16-bit polynomials, and decapsulation reads it (`kemDecapsMatSel`,
`DecapsLanes.lean`) rather than sample it; where it is 0, it is decapsulation's
code. Implementations without 16-bit polynomials keep no matrix and read
none: their functions are `keygen`'s and `decaps`'s.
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

/-- One step of `copyY`: 32 bytes from `rsi` to `rdi` through `ymm0`. -/
def copyYStep : List Instr :=
  [.vmovdquLoad .l256 .xmm0 (at_ .rsi 0), .vmovdquStore .l256 (at_ .rdi 0) .xmm0, .alu .add .rdi (.imm 32),
    .alu .add .rsi (.imm 32), .alu .sub .rcx (.imm 1)]

/-- Copy `n` bytes (a multiple of 32) from `src` to `dst`, 32 at a time through `ymm0`. -/
def copyY (dst src : Ptr) (n : Nat) : Prog isa :=
  .seq (.block (lea .rdi dst ++ lea .rsi src ++ [.mov32 .rcx (.imm (BitVec.ofNat 32 (n / 32)))]))
    (.loop (.block copyYStep) .ne)

/-- `Â`, from `scratch`, to the `512 k²` bytes after the key in `dk`, and the
flag after them set to 1. -/
def keepMat (K : Kem16) : Prog isa :=
  .seq (copyY (.r13, K.L.dkLen) (sc K.oA) (512 * K.L.k * K.L.k)) (.block (setW (.r13, K.flagAt) 1))

open KeyGen Top16 in
/-- `kemKeyGen16`, keeping `Â` after the key (`keepMat`) once the keys are written. -/
abbrev kemKeyGen16M (K : Kem16) (c : Callee4) (p : String × Prog isa) : Prog isa :=
  kemKeyGen16With K c p (.seq (Top16.kgRest K c) (keepMat K))

/-- `kemKeyGenH16`, keeping `Â` after the key (`keepMat`) once the keys are written. -/
abbrev kemKeyGenH16M (K : Kem16) (c : Callee4) (b : Nat → Prog isa) (p : Prog isa) : Prog isa :=
  kemKeyGenH16With K c b p (.seq (KeyGenH16.tail K c.keccak 5) (keepMat K))

/-- ML-KEM-1024's key generation hashing `ek` in the matrix's fragments,
keeping `Â` after the key (`keepMat`) once the keys are written. -/
abbrev kemKeyGenH1024M (K : Kem16) (c : Callee4) (p : String × Prog isa) (b : Nat → Prog isa) : Prog isa :=
  kemKeyGenH1024With K c p b (.seq (KeyGenH16.tail K c.keccak 8) (keepMat K))

/-- Key generation keeping `Â` with 16-bit polynomials (`kemKeyGen16M`), and
`kemKeyGen` otherwise, which leaves the bytes after the key as they were. -/
def kemKeyGenSelM (K : Kem16) (c : Callee4) : Prog isa :=
  match c.s16 with
  | some p => kemKeyGen16M K c p
  | none => kemKeyGen K.L c

/-- `vg_mlkem768_keygen_matrix`'s body: `keygen`'s (`kemKeyGenHSel`), keeping `Â`. -/
def keyGenM (c : Callee4) : Prog isa :=
  match c.batchHM16, c.batchP16 with
  | some b, some p => kemKeyGenH16M kem768w c b p
  | _, _ => kemKeyGenSelM kem768w c

/-- `vg_mlkem1024_keygen_matrix`'s body: hashing `ek` in the matrix's
fragments where the implementation has them, `keygen`'s (`kemKeyGenSel`)
otherwise, keeping `Â` with 16-bit polynomials. -/
def keyGen1024M (c : Callee4) : Prog isa :=
  match c.s16, c.batchHM16 with
  | some p, some b => kemKeyGenH1024M VG.Impl.MlKem1024.X86_64.kem1024w c p b
  | _, _ => kemKeyGenSelM VG.Impl.MlKem1024.X86_64.kem1024w c

/-- The name of the body of `vg_mlkem<256k>_<fn>_matrix`: that of `<fn>`'s
body where it keeps or reads no matrix (`keeps`), its code then being that
body's, which is emitted once. -/
def matrixName (k : Nat) (fn : String) (keeps : Bool) : String :=
  if keeps then s!"vg_mlkem{256 * k}_{fn}_matrix_body" else s!"vg_mlkem{256 * k}_{fn}_body"

/-- Whether `keyGenM c` keeps `Â`. -/
def keyGenKeeps (c : Callee4) : Bool :=
  match c.batchHM16, c.batchP16 with
  | some _, some _ => true
  | _, _ => c.s16.isSome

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
