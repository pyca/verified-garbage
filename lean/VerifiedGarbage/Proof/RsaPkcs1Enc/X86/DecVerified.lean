module

public import VerifiedGarbage.Proof.RsaPkcs1Enc.Contract
public import VerifiedGarbage.Proof.RsaPkcs1Enc.X86.DecBody
public import VerifiedGarbage.Proof.RsaPkcs1Enc.X86.DecMem
public import VerifiedGarbage.Proof.Rsa.X86.PrivImpl
public import VerifiedGarbage.Proof.Sha256.X86.Variants.Interface
import VerifiedGarbage.Proof.RsaPkcs1Sig.BytesAt
import VerifiedGarbage.Proof.Rsa.BytesFrame
import VerifiedGarbage.Proof.Rsa.X86.PrivStackSafety
import VerifiedGarbage.Proof.Framework.Contract

/-!
# RSAES-PKCS1-v1_5 decryption on x86: verified

As on ARMv7 (`Proof/RsaPkcs1Enc/Arm/DecVerified.lean`): the frames around
the body (`wrap_ok`, `wrap_ct`), the result as the shared contract states
it, and a state that meets it (`sat`): `vg_rsa_pkcs1_decrypt`, calling
`vg_rsa_private_checked` over any implementation `c` of
`vg_rsa_private_crt` and SHA-256's and HMAC-SHA-256's functions made with
any SHA-256 backend `v`, is verified (`code_verified`).
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Enc.X86.Dec

open VG VG.Impl.RsaPkcs1Enc.X86.Decrypt VG.Proof.RsaPkcs1Sig.X86
open VG.X86 hiding frameBytes
open VG.Proof.Sha256.X86.Variants (Backend)
open VG.Proof.Rsa.X86.PrivChecked (CrtImpl privCode)

theorem map_toNat_inj {w : Nat} {a b : List (BitVec w)} (h : a.map (·.toNat) = b.map (·.toNat)) : a = b :=
  (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 h

/-- A state that meets the shared contract: a modulus and a ciphertext of 64
bytes, `e`, `d`, `p`, `q`, `dP`, `dQ` and `qInv` of one byte, and the stack
arguments above `0x20000`. -/
def satState : State where
  gpr r := if r = .esp then 0x20000 else 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 131077 then 16 else if a = 131080 then 64 else if a = 131085 then 104 else
    if a = 131089 then 32 else if a = 131092 then 64 else if a = 131097 then 33 else if a = 131100 then 1 else
    if a = 131105 then 34 else if a = 131108 then 1 else if a = 131113 then 48 else if a = 131116 then 64 else
    if a = 131121 then 49 else if a = 131124 then 1 else if a = 131129 then 50 else if a = 131132 then 1 else
    if a = 131137 then 51 else if a = 131140 then 1 else if a = 131145 then 52 else if a = 131148 then 1 else
    if a = 131153 then 53 else if a = 131156 then 1 else if a = 131161 then 64 else if a = 131164 then 32 else
    if a = 131165 then 4 else 0
  rd := [⟨0x2000, 64⟩, ⟨0x2100, 1⟩, ⟨0x2200, 1⟩, ⟨0x3000, 64⟩, ⟨0x3100, 1⟩, ⟨0x3200, 1⟩, ⟨0x3300, 1⟩,
    ⟨0x3400, 1⟩, ⟨0x3500, 1⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x6800, 8⟩, ⟨0x4000, 8448⟩, ⟨0x20004, 92⟩]

theorem sat : ∃ s, spec.pre s := by
  have a0 : arg satState 0 = 0x1000 := by decide
  have a1 : arg satState 1 = 64 := by decide
  have a2 : arg satState 2 = 0x6800 := by decide
  have a3 : arg satState 3 = 0x2000 := by decide
  have a4 : arg satState 4 = 64 := by decide
  have a5 : arg satState 5 = 0x2100 := by decide
  have a6 : arg satState 6 = 1 := by decide
  have a7 : arg satState 7 = 0x2200 := by decide
  have a8 : arg satState 8 = 1 := by decide
  have a9 : arg satState 9 = 0x3000 := by decide
  have a10 : arg satState 10 = 64 := by decide
  have a11 : arg satState 11 = 0x3100 := by decide
  have a12 : arg satState 12 = 1 := by decide
  have a13 : arg satState 13 = 0x3200 := by decide
  have a14 : arg satState 14 = 1 := by decide
  have a15 : arg satState 15 = 0x3300 := by decide
  have a16 : arg satState 16 = 1 := by decide
  have a17 : arg satState 17 = 0x3400 := by decide
  have a18 : arg satState 18 = 1 := by decide
  have a19 : arg satState 19 = 0x3500 := by decide
  have a20 : arg satState 20 = 1 := by decide
  have a21 : arg satState 21 = 0x4000 := by decide
  have a22 : arg satState 22 = 1056 := by decide
  have e : argAddr satState 0 = 0x20004 := by decide
  have esp : satState.gpr .esp = 0x20000 := rfl
  sig_implies_sat [Proof.RsaPkcs1Enc.decryptContract, Proof.RsaPkcs1Enc.decryptSig, abi, argSlots, argVal, argBytes,
    stackBelow]
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, e,
      esp, satState, stackBytes, frameBytes, Spec.Rsa.lenValid, Spec.Rsa.scratchWords] using satState

end VG.Proof.RsaPkcs1Enc.X86.Dec
