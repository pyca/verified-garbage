module

public import VerifiedGarbage.TCB.VectorCrypto

/-!
# POWER8 vector cryptography values

**Trusted.** Power ISA v3.1C, Book I §§6.9.1.1 (modular adds), 6.9.1.2
(modular subtracts), 6.9.1.3 (multiplies), 6.9.1.4 (multiply-low-add), 6.9.2.2
(minimum), 6.9.4 (logical), 6.9.5.1 (rotates), 6.9.6 (halfword shifts), 6.8.4
(splats), 6.8.5/6.8.7 (permute/shift), 6.11.1 (AES), 6.11.2 (SHA sigma), 6.11.3
(polynomial multiply). All were available on POWER8 / ISA 2.07, but
`vmulhuw` (§6.9.1.3), which v3.1 (POWER10) adds, and which the model
`requires` `power10` for (`TCB/PPC64LE/Isa.lean`).
https://openpower.foundation/specifications/isa/
https://www.ibm.com/support/pages/power8-cryptography-core-instructions

Architectural element 0 is the most significant element, independently of
memory endianness. AES uses that byte order for FIPS 197's state array.
Reuse the existing FIPS transformations and polynomial product from
`VectorCrypto`; those are pure values, not Arm instruction semantics. Its
AES helpers number bytes from the least significant end, so reverse bytes
at that boundary. In particular, inverse cipher adds the round key BEFORE
InvMixColumns, unlike AESDEC's equivalent-inverse round.

Only volatile vector registers v0–v19 (VSR32–VSR51) are operands of the
vector instructions. ELFv2 §2.2.2.1, Table 2.21 preserves v20–v31; leaving
those out prevents code from modifying them. Of VSR0–VSR31, whose high
doublewords are the floating-point registers, only the volatile VSR0–VSR13
are modelled (`FReg`), as operands of the VSX logical instructions alone
(`VSR`, `Instr.xxlogic`): VSR14–VSR31 hold the nonvolatile f14–f31.
-/

@[expose] public section

namespace VG.PPC64LE

inductive VReg
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9
  | v10 | v11 | v12 | v13 | v14 | v15 | v16 | v17 | v18 | v19
  deriving DecidableEq, Repr, Inhabited

/-- The volatile vector-scalar registers VSR0–VSR13. ELFv2 ABI (OpenPOWER,
Revision 1.5), §2.2.2.1, "Register Roles": Table 2.22 makes `f0`–`f13`,
their high doublewords, volatile, and "the least-significant halves of those
VSX registers corresponding to the classic floating-point registers (that
is, vsr0–vsr31), are volatile". So all 128 bits of VSR0–VSR13 are volatile,
and a function may change them. VSR14–VSR31, whose high doublewords are the
nonvolatile `f14`–`f31`, are not modelled. -/
inductive FReg
  | vs0 | vs1 | vs2 | vs3 | vs4 | vs5 | vs6 | vs7 | vs8 | vs9
  | vs10 | vs11 | vs12 | vs13
  deriving DecidableEq, Repr, Inhabited

/-- An operand of a VSX instruction, by its vector-scalar register: VSR0–VSR13
(`f`), or VSR32–VSR51, which are the vector registers v0–v19 (`v`). -/
inductive VSR
  | f (r : FReg)
  | v (r : VReg)
  deriving DecidableEq, Repr

/-- The number of the vector-scalar register. -/
def VSR.index : VSR → Nat
  | .f r => r.ctorIdx
  | .v r => r.ctorIdx + 32

def vbyte (x : BitVec 128) (i : Nat) : BitVec 8 := x.extractLsb' (8 * (15 - i)) 8
def vword (x : BitVec 128) (i : Nat) : BitVec 32 := x.extractLsb' (32 * (3 - i)) 32
def vdword (x : BitVec 128) (i : Nat) : BitVec 64 := x.extractLsb' (64 * (1 - i)) 64

def vhword (x : BitVec 128) (i : Nat) : BitVec 16 := x.extractLsb' (16 * (7 - i)) 16

def ofVBytes (f : Nat → BitVec 8) : BitVec 128 :=
  (List.range 16).foldl (fun x i => x ||| ((f i).setWidth 128 <<< (8 * (15 - i)))) 0

/-- The vector whose halfword element `i` (from the most significant) is `f i`. -/
def ofVHwords (f : Nat → BitVec 16) : BitVec 128 :=
  (List.range 8).foldl (fun x i => x ||| ((f i).setWidth 128 <<< (16 * (7 - i)))) 0

/-- The vector whose word element `i` (from the most significant) is `f i`. -/
def ofVWords (f : Nat → BitVec 32) : BitVec 128 :=
  (List.range 4).foldl (fun x i => x ||| ((f i).setWidth 128 <<< (32 * (3 - i)))) 0

def rev128 (x : BitVec 128) : BitVec 128 := ofVBytes fun i => vbyte x (15 - i)

/-- Book I §6.11.1: SubBytes, ShiftRows, optionally MixColumns, AddRoundKey;
inverse: InvShiftRows, InvSubBytes, AddRoundKey, optionally InvMixColumns. -/
def vcipher (inverse last : Bool) (x k : BitVec 128) : BitVec 128 :=
  let x := rev128 x
  let k := rev128 k
  rev128 (if inverse then
    let y := VectorCrypto.aesMapBytes VectorCrypto.aesInvSbox (VectorCrypto.aesInvShiftRows x) ^^^ k
    if last then y else VectorCrypto.aesInvMixColumns y
  else
    let y := VectorCrypto.aesShiftRows (VectorCrypto.aesMapBytes VectorCrypto.aesSbox x)
    (if last then y else VectorCrypto.aesMixColumns y) ^^^ k)

/-- Book I §6.11.2, four SHA-256 functions; `st` selects upper-case Σ. -/
def sigma256 (st one : Bool) (x : BitVec 32) : BitVec 32 :=
  if st then
    if one then x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25
    else x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22
  else
    if one then x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)
    else x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

/-- Book I §6.11.2, four SHA-512 functions. -/
def sigma512 (st one : Bool) (x : BitVec 64) : BitVec 64 :=
  if st then
    if one then x.rotateRight 14 ^^^ x.rotateRight 18 ^^^ x.rotateRight 41
    else x.rotateRight 28 ^^^ x.rotateRight 34 ^^^ x.rotateRight 39
  else
    if one then x.rotateRight 19 ^^^ x.rotateRight 61 ^^^ (x >>> 6)
    else x.rotateRight 1 ^^^ x.rotateRight 8 ^^^ (x >>> 7)

/-- `vand`, `vor`, `vxor` and `vandc` (§6.9.4, "Vector Logical Instructions"):
`VA & VB`, `VA | VB`, `VA ^ VB` and `VA & ~VB`. Baseline AltiVec (v2.03). -/
inductive VLogic | and | or | xor | andc
  deriving DecidableEq, Repr

/-- Non-saturating vector instructions: none modifies VSCR or CR. -/
inductive VOp
  | cipher (inverse last : Bool) (d n m : VReg)
  | sbox (d n : VReg)
  | sha256 (d n : VReg) (st : Bool) (six : Nat)
  | sha512 (d n : VReg) (st : Bool) (six : Nat)
  | pmsumd (d n m : VReg)
  | logic (op : VLogic) (d n m : VReg)
  /-- `vsel`: mask bit zero selects VA, mask bit one selects VB.
  NXP AltiVec Programming Environments Manual (06/2014), p. 6-163,
  Figure 6-124; no other registers are changed. Baseline AltiVec.
  https://www.nxp.com/docs/en/reference-manual/ALTIVECPOWERISAPEM.pdf#page=257 -/
  | sel (d n m mask : VReg)
  /-- `vadduwm` / `vaddudm`: add modulo 2^32 / 2^64 per element. -/
  | add (doubleword : Bool) (d n m : VReg)
  /-- `vperm`: each byte selects the low five bits of its control byte. -/
  | perm (d n m c : VReg)
  /-- `vsldoi`: concatenate VA||VB and select bytes SHB through SHB+15. -/
  | sldoi (d n m : VReg) (sh : Nat)
  /-- `vrlw` (Book I §6.9.5.1, "Vector Rotate Left Word VX-form", p. 396):
  each word of VA rotated left by the low five bits of the same word of VB.
  Baseline AltiVec (Power ISA v2.03). -/
  | rlw (d n m : VReg)
  /-- `vrld` (Book I §6.9.5.1, "Vector Rotate Left Doubleword VX-form"):
  each doubleword of VA rotated left by the low six bits of the same
  doubleword of VB. v2.07 (POWER8). -/
  | rld (d n m : VReg)
  /-- `vadduhm` (§6.9.1.1, p. 315): add modulo 2^16 per halfword. Baseline
  AltiVec (v2.03). -/
  | addh (d n m : VReg)
  /-- `vsubuhm` / `vsubuwm` (§6.9.1.2, pp. 323–324): VA minus VB modulo
  2^16 / 2^32 per element. Baseline AltiVec (v2.03). -/
  | sub (word : Bool) (d n m : VReg)
  /-- `vminuh` / `vminuw` (§6.9.2.2, pp. 375–376): the unsigned minimum per
  element. Baseline AltiVec (v2.03). -/
  | minu (word : Bool) (d n m : VReg)
  /-- `vmuleuh` / `vmulouh` / `vmuleuw` / `vmulouw` (§6.9.1.3, pp. 332,
  334): the full unsigned product of the even (`odd = false`: elements
  `2i`) or odd (`2i + 1`) halfwords / words of VA and VB, into word /
  doubleword element `i`. Halfwords baseline AltiVec (v2.03), words v2.07
  (POWER8). -/
  | mulu (odd word : Bool) (d n m : VReg)
  /-- `vmuluwm` (§6.9.1.3, p. 337): the low 32 bits of each word's product.
  v2.07 (POWER8). -/
  | muluwm (d n m : VReg)
  /-- `vmulhuw` (Power ISA v3.1C Book I §6.9.1.3, "Vector Multiply High
  Unsigned Word VX-form"): the high 32 bits of the unsigned 64-bit product
  of each word of VA and the same word of VB
  (`VSR[VRT+32].word[i] ← CHOP32((EXTZ(VSR[VRA+32].word[i]) ×
  EXTZ(VSR[VRB+32].word[i])) >> 32)`). v3.1 (POWER10): `requires`
  `power10`. -/
  | mulhuw (d n m : VReg)
  /-- `vmladduhm` (§6.9.1.4, p. 341): `VA · VB + VC` modulo 2^16 per
  halfword. Baseline AltiVec (v2.03). -/
  | mladduhm (d n m c : VReg)
  /-- `vslh` / `vsrh` (§6.9.6, pp. 402, 405): each halfword of VA shifted
  left / logically right by the low four bits of the same halfword of VB.
  Baseline AltiVec (v2.03). -/
  | shifth (right : Bool) (d n m : VReg)
  /-- `vsplth` / `vspltw` (§6.8.4, pp. 283–284): every halfword / word is
  element `uim` of VB; `uim < 8` / `uim < 4`. Baseline AltiVec (v2.03). -/
  | splat (word : Bool) (d n : VReg) (uim : Nat)
  /-- `vspltish` / `vspltisw` (§6.8.4, p. 285): every halfword / word is the
  five-bit signed immediate `sim`, sign-extended; `-16 ≤ sim < 16`.
  Baseline AltiVec (v2.03). -/
  | splatImm (word : Bool) (d : VReg) (sim : Int)
  deriving DecidableEq, Repr

/-- The destination and result; reject unencodable and reserved immediates.
SHA SIX is numbered from its MSB: word i uses bit i, doubleword i bit 2i;
for the doubleword instruction the other two SIX bits are reserved. -/
def VOp.eval (v : VReg → BitVec 128) : VOp → Option (VReg × BitVec 128)
  | .cipher inv last d n m => some (d, vcipher inv last (v n) (v m))
  | .sbox d n => some (d, ofVBytes fun i => VectorCrypto.aesSbox (vbyte (v n) i))
  | .sha256 d n st six => if six < 16 then
      some (d, (List.range 4).foldl (fun x i => x |||
        ((sigma256 st (six.testBit (3 - i)) (vword (v n) i)).setWidth 128 <<< (32 * (3 - i)))) 0)
    else none
  | .sha512 d n st six => if six < 16 ∧ six &&& 5 = 0 then
      some (d, sigma512 st (six.testBit 3) (vdword (v n) 0) ++
        sigma512 st (six.testBit 1) (vdword (v n) 1))
    else none
  | .pmsumd d n m => some (d,
      VectorCrypto.polyMul (vdword (v n) 0) (vdword (v m) 0) ^^^
      VectorCrypto.polyMul (vdword (v n) 1) (vdword (v m) 1))
  | .logic op d n m => some (d, match op with
      | .and => v n &&& v m | .or => v n ||| v m | .xor => v n ^^^ v m
      | .andc => v n &&& ~~~v m)
  | .sel d n m mask => some (d, (v n &&& ~~~v mask) ||| (v m &&& v mask))
  | .add dw d n m => some (d, if dw then
      (vdword (v n) 0 + vdword (v m) 0) ++ (vdword (v n) 1 + vdword (v m) 1)
    else (List.range 4).foldl (fun x i => x |||
      ((vword (v n) i + vword (v m) i).setWidth 128 <<< (32 * (3 - i)))) 0)
  | .perm d n m c => some (d, ofVBytes fun i =>
      let j := (vbyte (v c) i).toNat % 32
      if j < 16 then vbyte (v n) j else vbyte (v m) (j - 16))
  | .sldoi d n m sh => if sh < 16 then
      some (d, ((v n ++ v m) <<< (8 * sh)).extractLsb' 128 128)
    else none
  | .rlw d n m => some (d, (List.range 4).foldl (fun x i => x |||
      (((vword (v n) i).rotateLeft ((vword (v m) i).toNat % 32)).setWidth 128 <<< (32 * (3 - i)))) 0)
  | .rld d n m => some (d,
      (vdword (v n) 0).rotateLeft ((vdword (v m) 0).toNat % 64) ++
      (vdword (v n) 1).rotateLeft ((vdword (v m) 1).toNat % 64))
  | .addh d n m => some (d, ofVHwords fun i => vhword (v n) i + vhword (v m) i)
  | .sub w d n m => some (d, if w then ofVWords fun i => vword (v n) i - vword (v m) i
      else ofVHwords fun i => vhword (v n) i - vhword (v m) i)
  | .minu w d n m => some (d, if w then
      ofVWords fun i => if (vword (v n) i).toNat < (vword (v m) i).toNat then vword (v n) i else vword (v m) i
    else
      ofVHwords fun i => if (vhword (v n) i).toNat < (vhword (v m) i).toNat then vhword (v n) i else vhword (v m) i)
  | .mulu odd w d n m => some (d, if w then
      let p := fun i => BitVec.ofNat 64
        ((vword (v n) (2 * i + odd.toNat)).toNat * (vword (v m) (2 * i + odd.toNat)).toNat)
      p 0 ++ p 1
    else ofVWords fun i => BitVec.ofNat 32
      ((vhword (v n) (2 * i + odd.toNat)).toNat * (vhword (v m) (2 * i + odd.toNat)).toNat))
  | .muluwm d n m => some (d, ofVWords fun i => vword (v n) i * vword (v m) i)
  | .mulhuw d n m => some (d, ofVWords fun i =>
      BitVec.ofNat 32 ((vword (v n) i).toNat * (vword (v m) i).toNat / 2 ^ 32))
  | .mladduhm d n m c => some (d, ofVHwords fun i => vhword (v n) i * vhword (v m) i + vhword (v c) i)
  | .shifth r d n m => some (d, ofVHwords fun i =>
      if r then vhword (v n) i >>> ((vhword (v m) i).toNat % 16)
      else vhword (v n) i <<< ((vhword (v m) i).toNat % 16))
  | .splat w d n uim =>
    if w then (if uim < 4 then some (d, ofVWords fun _ => vword (v n) uim) else none)
    else if uim < 8 then some (d, ofVHwords fun _ => vhword (v n) uim) else none
  | .splatImm w d sim => if -16 ≤ sim ∧ sim < 16 then
      some (d, if w then ofVWords fun _ => BitVec.ofInt 32 sim else ofVHwords fun _ => BitVec.ofInt 16 sim)
    else none

end VG.PPC64LE
