module

import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.MillerRabin.X86_64.Backend
public import VerifiedGarbage.Proof.Bignum.X86_64.MontFnBase
public import VerifiedGarbage.Proof.Bignum.X86_64.Template

/-!
# The baseline shared Miller–Rabin round: the variant's code and proofs

The variant `VG.Variants.MillerRabin.X86_64.Base.variant`
(`Variants/MillerRabin/X86_64/Base.lean`), with the proofs its interface asks
for. The round and its callers call the compact `vg_rsa_mont_mul` loop. DSA's
signing and verification, which inline it, were 2–5% slower by calls on AMD
Zen 3.
-/

@[expose] public section

namespace VG.Proof.Variants.MillerRabin.X86_64.Base

open VG VG.X86_64 VG.Proof.Bignum.X86_64 VG.Proof.MillerRabin.X86_64

def arith : RoundArith where
  mont := Mont.fnBase
  inlineMont := Mont.fnBase
  inlineDepth := by intro o a b; rfl
  inlineSafe := by intro o a b; rfl
  inlineNoMx := by intro o a b; rfl
  mm := Impl.Bignum.X86_64.MontFn.call "vg_rsa_mont_mul" Impl.Bignum.X86_64.MontFn.mulBase
  mmName := "vg_rsa_mont_mul"
  mmBody := Impl.Bignum.X86_64.MontFn.mulBase
  mmEq := rfl
  mmOk := call_inlineOk (by decide +kernel)
  mmInline _ _ _ := rfl
  mmNoMx := by intro o a b; rfl
  mxSafe := by decide +kernel
  fpSafe := by decide +kernel
  mmFp := by intro o a b; rfl
  arithDepth := by intro o a b; rfl
  arithSafe := by intro o a b; rfl
  montFp := by intro o a b; rfl


def variant : RoundImpl := RoundImpl.ofArith arith (by decide +kernel) (by decide +kernel) .sse (by lit_decide)
  (by intro o a b; rfl) (by intro o a b; rfl) (by intro o a b; rfl) "" []

end VG.Proof.Variants.MillerRabin.X86_64.Base
