module

public import VerifiedGarbage.Impl.RsaOaep.Arm
public import VerifiedGarbage.Impl.Md5.Arm.Stream
public import VerifiedGarbage.Impl.Sha1.Arm.Stream
public import VerifiedGarbage.Impl.Sha256.Arm.Stream
public import VerifiedGarbage.Impl.Sha512.Arm.Stream
public import VerifiedGarbage.Impl.ICall.Arm

/-!
# RSASSA-PSS on ARMv7, with its hash functions as tables

`sign` and `verifyPrecomputed` (`vg_rsa_pss_sign`,
`vg_rsa_pss_verify_precomputed`) with the pieces of `Impl/RsaPss/Arm.lean`,
the hash function `H` given as a table of the interface `MdHash`
(`Spec/MdHashTable.lean`) and MGF1's as a table of `MdHash`
(`Spec/MdHashTable.lean`), their last two arguments.

`ctHash` calls `H`'s streaming `init`, compression function and digest of a
hash value, the table's functions 0, 3 and 4, through the table
(`Impl.RsaOaep.Arm.tcall`: the table's address is copied to the slot
`sTab` first). MGF1 is RSAES-OAEP's (`Impl.RsaOaep.Arm.mgfXor`), over the
table `mgf1`: its source is `H` at `DB + dbLen` and its destination `DB`.

Everything else depends on `H` through its shape (`Sh`: its block size,
digest size, the sizes of its hash value and length field, and its length
field's code). Signing chooses its body by the index of `H` in
`Spec.Mgf1.hashes`, the table's word 5 (`ofIdx`, among `idxs`, by
`Impl.RsaOaep.Arm.byLen`), before anything else. Verifying has one body for
every hash function: it reads the digest length from the table's word 6,
and chooses only the hashing of `M'`, and the lengths before it, by the
class of `H` (`byClass`).
-/

@[expose] public section

namespace VG.Impl.RsaPss.Arm

open VG.Arm
open VG.Impl.RsaPkcs1Sig.Arm (wrap)
open VG.Impl.Bignum.Arm (copyBytes maskBytes compareBytes)
open VG.Impl.RsaOaep.Arm (tcall tabSlot byLen sSrc sSrcLen sDst sDstLen)

/-- The functions an indirect call of each of the functions of a table of
`MdHash` that the code calls may reach: for each of `init`, the compression
function and the digest, that function of every table of the interface. -/
structure MdFns where
  init : List (String × Prog isa)
  comp : List (String × Prog isa)
  dig : List (String × Prog isa)

variable (f : MdFns) (g : Impl.RsaOaep.Arm.Fns) (H : Sh)

/-! ## `ctHash` -/

/-- The table that is our argument `j` to `sTab`, and the hash value set to
the initial one. -/
def initPart (j : Nat) : Prog isa := .seq (.block (tabSlot j)) (.seq (.block initArgs) (tcall 0 f.init))

/-- One compression of the block at `r6` into the hash value at `r0`, with
the working space `r3`. -/
def compCall : Prog isa := .seq (.block [.mov .r1 (.reg .r6), .mov .r2 (.imm 1)]) (tcall 3 f.comp)

def compBody : Prog isa :=
  seqs [.block (compSet H), compCall f, .block (selSet H), countLoop selBody, .block compNext]

/-- Every block compressed, the last one's hash value selected. -/
def compLoop : Prog isa := .seq (.block compInit) (.loop (compBody f H) .ne)

/-- The digest of the selected hash value. -/
def outPart : Prog isa := .seq (.block outSet) (tcall 4 f.dig)

/-- The digest of the first `ℓ` bytes of `Y`, padded in `nbm` blocks, to
`scratch + oDig`, without revealing `ℓ`, with the hash function of the table
that is our argument `j`. -/
def ctHash (j : Nat) : Prog isa := seqs [initPart f j, lenPart H, padPart H, compLoop f H, outPart f]

/-! ## MGF1 -/

/-- MGF1's slots: its source `H` (`hLen` bytes at `DB + dbLen`), its
destination `DB` (`dbLen` bytes). -/
def mgfSlots : List Instr :=
  sp0 :: (atDb .r0 ++ [ld .r1 sDb, .dp .add .r2 .r0 (.reg .r1), mw .r3 (dig H), st .r0 sDst, st .r1 sDstLen,
    st .r2 sSrc, st .r3 sSrcLen])

/-- `DB ⊕= MGF1(H, dbLen)`, with the hash function of the table that is our
argument `j`. -/
def mgfPart (j : Nat) : Prog isa := .seq (.block (mgfSlots H)) (Impl.RsaOaep.Arm.mgfXor g j)

/-- `mgfSlots`, with `hLen` the table `hash`'s digest length (its word 6). -/
def mgfSlotsV : List Instr := sp0 :: (atDb .r0 ++ [ld .r1 sDb, .dp .add .r2 .r0 (.reg .r1), ld .r3 (arg 14)])

def mgfSlotsVD : List Instr := [.ldr .r3 .r3 24, st .r0 sDst, st .r1 sDstLen, st .r2 sSrc, st .r3 sSrcLen]

/-- `mgfPart`, with `hLen` from the table `hash`. -/
def mgfPartV (j : Nat) : Prog isa := seqs [.block mgfSlotsV, .block mgfSlotsVD, Impl.RsaOaep.Arm.mgfXor g j]

/-! ## The hash function of the table -/

/-- The indices in `Mgf1.hashes` of the hash functions whose tables of
`MdHash` the functions take: MD5, SHA-1, SHA-224, SHA-256, SHA-384,
SHA-512, SHA-512/224 and SHA-512/256. -/
def idxs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]

/-- The shape of the hash function of index `i`. -/
def ofIdx : Nat → Sh
  | 0 => ⟨64, 16, 16, 8, Impl.Md5.Arm.Stream.params.len⟩
  | 1 => ⟨64, 20, 20, 8, Impl.Sha1.Arm.Stream.params.len⟩
  | 2 => ⟨64, 28, 32, 8, Impl.Sha256.Arm.Stream.params.len⟩
  | 3 => ⟨64, 32, 32, 8, Impl.Sha256.Arm.Stream.params.len⟩
  | 4 => ⟨128, 48, 64, 16, Impl.Sha512.Arm.Stream.params.len⟩
  | 5 => ⟨128, 64, 64, 16, Impl.Sha512.Arm.Stream.params.len⟩
  | 6 => ⟨128, 28, 64, 16, Impl.Sha512.Arm.Stream.params.len⟩
  | _ => ⟨128, 32, 64, 16, Impl.Sha512.Arm.Stream.params.len⟩

/-- The index of the hash function of the table that is our argument `j`
(its word 5), to `r1`. -/
def idxLoad (j : Nat) : List Instr := [ld .r1 (arg j), .ldr .r1 .r1 20]

/-! ## Signing -/

/-- After the checks: `EM` at `scratch + oEm`. -/
def signEnc : Prog isa :=
  seqs [yDig H 16, .block (cpSalt H), .ite .eq (.block []) copyBytes, .block (lenSet H 19), ctHash f H 22,
    .block clrEm, maskBytes, .block saltPos, .block put1, .ite .eq (.block []) copyBytes, .block (putH H), copyBytes,
    .block bcSet, .block bcPut, mgfPart g H 23, .block topSet, .block topAnd]

variable (privN : String) (privC : Prog isa)

/-- The inner frame's body, for the hash function of shape `H`. -/
def signBody : Prog isa :=
  seqs [.block (signChk H), .block (params ++ saltFits),
    .ite .ne signFail (seqs [signEnc f g H, .block privArgs, .call privN privC])]

/-- The body for the hash function of the table `hash`. -/
def signTab : Prog isa := .seq (.block (idxLoad 22)) (byLen (fun i => signBody f g (ofIdx i) privN privC) idxs)

/-- `vg_rsa_pss_sign`, calling a checked private operation by its name. -/
def sign : Prog isa := wrap frameBytes (signTab f g privN privC)

/-- Signing's body, the same for every private operation. -/
def signBodyName : String := "vg_rsa_pss_sign_precomputed_body"

/-- `signBody`, calling `vg_rsa_private_checked_precomputed` with `pre`, by
its address, which the caller leaves in `r10` and the push saves at
`Impl.RsaOaep.Arm.oFn` (`Impl.Arm.callSlot`), so that the body is the same
code for every private operation (`signBodyName`), which `Fn` wraps for
each. -/
def signBodyP : Prog isa :=
  seqs [.block (signChk H), .block (params ++ saltFits),
    .ite .ne signFail (seqs [signEnc f g H, .block privArgsP, Impl.Arm.callSlot privN Impl.RsaOaep.Arm.oFn privC])]

/-- `signTab`, calling `vg_rsa_private_checked_precomputed`. -/
def signTabP : Prog isa := .seq (.block (idxLoad 22)) (byLen (fun i => signBodyP f g (ofIdx i) privN privC) idxs)

/-- `vg_rsa_pss_sign_precomputed`: `sign`, with the key's precomputed values
`pre` and `pre_len` (after `mgf1`), which it passes to
`vg_rsa_private_checked_precomputed`. -/
def signP : Prog isa := wrap frameBytes (signTabP f g privN privC)

/-! ## Verifying

Everything but the hashing of `M'` takes the digest length from the table
`hash` (its word 6, `r := hLen` by `.ldr r r 24` after `ld r (arg 14)`), so
one body serves every hash function. The hashing, and the lengths before it
(`lenSetV`, `anyLen`), are by the class of the hash function (`byClass`):
the shape of MD5, SHA-1, SHA-256 (and SHA-224) or SHA-512 (and SHA-384,
SHA-512/224, SHA-512/256), which differ in their block size, the sizes of
their hash value and length field, and their length field's code, but not
in anything `ctHash` uses. -/

/-- The code of the class of the hash function of the table `hash`, by its
index (its word 5): MD5 (0), SHA-1 (1), SHA-256's (2, 3), SHA-512's (4 to 7). -/
def byClass (b : Sh → Prog isa) : Prog isa :=
  .seq (.block [sp0, ld .r1 (arg 14)]) (.seq (.block [.ldr .r1 .r1 20, .cmp .r1 (.imm 0)]) (.ite .eq (b (ofIdx 0))
    (.seq (.block [.cmp .r1 (.imm 1)]) (.ite .eq (b (ofIdx 1))
      (.seq (.block [.dp .sub .r2 .r1 (.imm 2), .mov .r2 (.shifted .r2 .lsr 1), .cmp .r2 (.imm 0)])
        (.ite .eq (b (ofIdx 3)) (b (ofIdx 5))))))))

/-- `cpDig`, with the digest length from the table `hash`. -/
def cpDigV (j : Nat) : List Instr := sp0 :: (atS .r0 (oY + 8) ++ [ld .r1 (arg j), ld .lr (arg 14)])

def cpDigVD : List Instr := [.ldr .lr .lr 24]

/-- `yDig`, with the digest length from the table `hash`. -/
def yDigV (j : Nat) : Prog isa := seqs [.block clrY, maskBytes, .block (cpDigV j), .block cpDigVD, copyBytes]

/-- `lenSet`, with the digest length from the table `hash`. -/
def lenSetV (j : Nat) : List Instr := [sp0, ld .r0 (arg j), ld .r1 (arg 14)]

def lenSetVD : List Instr := [.ldr .r1 .r1 24, .dp .add .r0 .r0 (.reg .r1), .dp .add .r0 .r0 (.imm 8)]

def lenSetVE : List Instr :=
  [sp0, st .r0 sL, mw .r1 (lenL H), .dp .add .r0 .r0 (.reg .r1), .mov .r0 (.shifted .r0 .lsr (lgB H)),
    .dp .add .r0 .r0 (.imm 1), st .r0 sNb]

/-- A salt of the expected length: copied from the end of `DB`. -/
def fixedPath : Prog isa :=
  seqs [yDigV 4, .block fxSalt, .block fxSaltD, .ite .eq (.block []) copyBytes,
    byClass (fun H => seqs [.block (lenSetV 8), .block lenSetVD, .block (lenSetVE H), ctHash f H 14]), cmpH]

/-- A salt of any length: `DB` shifted into place, hashed over the blocks of
the longest salt. -/
def anyPath : Prog isa :=
  seqs [yDigV 4, .block cpDb, .block cpDbD, copyBytes, shift,
    byClass (fun H => seqs [.block anyLen, .block anyLenD, .block (anyLenE H), ctHash f H 14]), cmpH]

/-- The saved `r10`, the public operation's address, from the inner frame's
base. -/
def oPub : Nat := frameBytes + 40

/-- Verification's body, the same for every public operation. -/
def verifyBodyName : String := "vg_rsa_pss_verify_precomputed_body"

variable (pubN : String) (pubC : Prog isa)

/-- After the public checks: the public operation is called by its address,
which the caller leaves in `r10` and the push saves at `oPub`
(`Impl.Arm.callSlot`), so that the body is the same code for every public
operation (`verifyBodyName`), which `Fn` wraps for each. -/
def verifyMain : Prog isa :=
  seqs [.block pubArgs, Impl.Arm.callSlot pubN oPub pubC, .block accSet, .block acc0, mgfPartV g 15, .block topSet, .block topAnd,
    .block scanSet, countLoop scanBody, .block posSet, .block posChk, .block anySet,
    .ite .eq (fixedPath f) (anyPath f)]

/-- The inner frame's body, for every hash function. -/
def verifyBody : Prog isa :=
  seqs [.block verifyChk, .block verifyChkD, .block (params ++ expLen ++ saltFits),
    .ite .ne (.block [mw .r0 0]) (verifyMain f g pubN pubC)]

/-- `vg_rsa_pss_verify_precomputed`, calling a precomputed public operation
by its name. -/
def verifyPrecomputed : Prog isa := wrap frameBytes (verifyBody f g pubN pubC)

end VG.Impl.RsaPss.Arm
