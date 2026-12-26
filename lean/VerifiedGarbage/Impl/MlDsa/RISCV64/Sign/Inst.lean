module

public import VerifiedGarbage.Impl.MlDsa.RISCV64.Sign.Sign
public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Impl.MlDsa.RISCV64.Message
public import VerifiedGarbage.Impl.MlDsa.RISCV64.PreparedKey.Prepare
public import VerifiedGarbage.Impl.MlDsa.RISCV64.Verify.Inst
public import VerifiedGarbage.Impl.MlDsa.RISCV64.Arith
public import VerifiedGarbage.Impl.MlDsa.RISCV64.Round
public import VerifiedGarbage.Impl.MlDsa.RISCV64.Pack.Encode
public import VerifiedGarbage.Impl.MlDsa.RISCV64.Pack.Hint
public import VerifiedGarbage.Impl.MlDsa.RISCV64.PreparedKey.Entry

/-!
# ML-DSA signing on RISC-V, with this library's primitives

The signing function on a matrix key (`sign`, `Sign.lean`) called with the
RISC-V implementations of the primitives it calls:
`vg_mldsa*_sign_prepared_matrix`. And `vg_mldsa*_sign`, of an encoded key
(`signEncoded`): it prepares the matrix key in its own working space, and
signs with that.

`scratch` is, in order, the working space of the two functions it calls (of
`kWords p` words, of which preparing the key takes the first 13 KiB); 1 KiB
for our caller's registers and the return address (at `E`, kept in `s10`);
and the matrix key. The arguments stay in `s5`–`s9`, which the functions
called keep. It uses no stack of its own.
-/

@[expose] public section

namespace VG.Impl.MlDsa.RISCV64.Sign

open VG.RISCV64
open VG.Impl.MlDsa (KeyForm)
open VG.Impl.Sha3.RISCV64.Stream (mov)
open VG.Impl.Ed25519.RISCV64.Whole (saveRegs restoreRegs)

/-- The RISC-V implementations of the primitives signing calls. -/
def prims : Prims where
  ntt := Arith.ntt
  invNtt := Arith.nttInv
  mul := Arith.mul
  mulAdd := Arith.mulAdd
  add := Arith.add
  sub := Arith.sub
  expandMask := Sample.expandMask
  ball := Sample.sampleInBall
  highBits := Round.highBits
  lowBits := Round.lowBits
  normLt := Round.normLt
  makeHint := Round.makeHint
  simpleBitPack := Pack.simpleBitPack
  bitPack := Pack.bitPack
  bitUnpack := Pack.bitUnpack
  hintBitPack := Pack.hintBitPack

/-- The registers the encoded entry uses: `sk`, `mu`, `rnd`, `sig`,
`scratch` and `E` (the base of the saves, last). -/
def encRegs : List Reg := [.s5, .s6, .s7, .s8, .s9, .s10]

def encMs : List (Reg × Reg) :=
  [(.s5, .a0), (.s6, .a1), (.s7, .a2), (.s8, .a3), (.s9, .a4), (.s10, .t2)]

/-- Where the matrix key is, from `E`. -/
def oKey : Nat := 1024

/-- `E` in `t2`, our caller's registers and the return address saved there,
and the arguments in ours. -/
def encEnter (p : Spec.MlDsa.Params) : List Instr :=
  Message.base .a4 (kWords p) ++ (saveRegs .t2 0 encRegs ++ encMs.map (fun m => mov m.1 m.2))

/-- The arguments of the call that prepares the key, and of the one that signs. -/
def prepArgs : List Instr := [mov .a0 .s5, .addi .a1 .s10 oKey, mov .a2 .s9]
def matArgs : List Instr := [.addi .a0 .s10 oKey, mov .a1 .s6, mov .a2 .s7, mov .a3 .s8, mov .a4 .s9]

/-- `sign(sk = a0, mu = a1, rnd = a2, sig = a3, scratch = a4) -> a0` for the
parameter set `p`, whose name is `m`, of an encoded key: `prep` prepares the
matrix key, and `kernel` signs with it. -/
def signEncoded (p : Spec.MlDsa.Params) (m : String) (prep kernel : Prog isa) : Prog isa :=
  .seq (.block (encEnter p)) <|
  .seq (.seq (.block prepArgs) (.call s!"vg_{m}_prepare_signing_key_matrix_core" prep)) <|
  .seq (.seq (.block matArgs) (.call s!"vg_{m}_sign_prepared_matrix_core" kernel))
    (.block (restoreRegs .s10 0 encRegs))

/-- `vg_mldsa*_sign` and `vg_mldsa*_sign_prepared_matrix` for the parameter
set `p`, whose name is `m`. -/
def signE (p : Spec.MlDsa.Params) (m : String) : KeyForm → Prog isa
  | .encoded => signEncoded p m (PreparedKey.prepare Verify.prims p .signing) (sign prims p)
  | .matrix => sign prims p

/-- `vg_mldsa44_sign` and `vg_mldsa44_sign_prepared_matrix`. -/
def sign44E (kf : KeyForm) : Prog isa := signE Spec.MlDsa.mlDsa44 "mldsa44" kf
/-- `vg_mldsa65_sign` and `vg_mldsa65_sign_prepared_matrix`. -/
def sign65E (kf : KeyForm) : Prog isa := signE Spec.MlDsa.mlDsa65 "mldsa65" kf
/-- `vg_mldsa87_sign` and `vg_mldsa87_sign_prepared_matrix`. -/
def sign87E (kf : KeyForm) : Prog isa := signE Spec.MlDsa.mlDsa87 "mldsa87" kf

/-- `vg_mldsa44_sign` -/
def sign44 : Prog isa := sign44E .encoded
/-- `vg_mldsa65_sign` -/
def sign65 : Prog isa := sign65E .encoded
/-- `vg_mldsa87_sign` -/
def sign87 : Prog isa := sign87E .encoded

end VG.Impl.MlDsa.RISCV64.Sign
