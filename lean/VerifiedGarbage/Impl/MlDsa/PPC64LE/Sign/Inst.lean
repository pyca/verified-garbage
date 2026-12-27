module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sign.Sign
public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Message
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.PreparedKey.Prepare
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Verify.Inst
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Arith
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.VNttInv
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Round
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Pack.Encode
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Pack.Hint
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.RejNtt
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.ExpandMask
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.Ball

/-!
# ML-DSA signing on PPC64LE, with this library's primitives

The signing function on a matrix key (`sign`, `Sign.lean`) called with the
PPC64LE implementations of the primitives it calls:
`vg_mldsa*_sign_prepared_matrix`. And `vg_mldsa*_sign`, of an encoded key
(`signEncoded`): it prepares the matrix key in its own working space, and
signs with that.

`scratch` is, in order, the working space of the two functions it calls (of
`kWords p` words, of which preparing the key takes the first 13 KiB); 1 KiB
for our caller's registers and the link register (at `E`, kept in `r30`);
and the matrix key. The arguments stay in `r25`–`r29`, which the functions
called keep. It uses no stack of its own.
-/

@[expose] public section

namespace VG.Impl.MlDsa.PPC64LE.Sign

open VG.PPC64LE
open VG.Impl.MlDsa (KeyForm)
open VG.Impl.Sha3.PPC64LE.Stream (mov)
open VG.Impl.Ed25519.PPC64LE.Whole (saveRegs restoreRegs)

/-- The PPC64LE implementations of the primitives signing calls. -/
def prims : Prims where
  ntt := VNtt.ntt
  invNtt := VNtt.nttInv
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
def encRegs : List Reg := [.r25, .r26, .r27, .r28, .r29, .r30]

def encMs : List (Reg × Reg) :=
  [(.r25, .r3), (.r26, .r4), (.r27, .r5), (.r28, .r6), (.r29, .r7), (.r30, .r12)]

/-- Where the matrix key is, from `E`. -/
def oKey : Nat := 1024

/-- `E` in `r12`, our caller's registers and the link register saved there,
and the arguments in ours. -/
def encEnter (p : Spec.MlDsa.Params) : List Instr :=
  Message.base .r7 (kWords p) ++ (saveRegs .r12 0 encRegs ++ encMs.map (fun m => mov m.1 m.2))

/-- The arguments of the call that prepares the key, and of the one that signs. -/
def prepArgs : List Instr := [mov .r3 .r25, .addi .r4 .r30 oKey, mov .r5 .r29]
def matArgs : List Instr := [.addi .r3 .r30 oKey, mov .r4 .r26, mov .r5 .r27, mov .r6 .r28, mov .r7 .r29]

/-- `sign(sk = r3, mu = r4, rnd = r5, sig = r6, scratch = r7) -> r3` for the
parameter set `p`, whose name is `m`, of an encoded key: `prep` prepares the
matrix key, and `kernel` signs with it. -/
def signEncoded (p : Spec.MlDsa.Params) (m : String) (prep kernel : Prog isa) : Prog isa :=
  .seq (.block (encEnter p)) <|
  .seq (.seq (.block prepArgs) (.call s!"vg_{m}_prepare_signing_key_matrix_core" prep)) <|
  .seq (.seq (.block matArgs) (.call s!"vg_{m}_sign_prepared_matrix_core" kernel))
    (.block (restoreRegs .r30 0 encRegs))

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

end VG.Impl.MlDsa.PPC64LE.Sign
