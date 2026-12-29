module

public import VerifiedGarbage.Proof.Rsa.Arm.PrivImpl
public import VerifiedGarbage.Proof.Bignum.Arm.CrtVerified
public import VerifiedGarbage.Proof.Bignum.Arm.PcVerified
public import VerifiedGarbage.Proof.Bignum.Arm.PdVerified
public import VerifiedGarbage.Proof.Bignum.Arm.PcValid
public import VerifiedGarbage.Impl.Bignum.Arm.R2Normalized
public import VerifiedGarbage.Proof.Framework.Arm.ScrubFill
import VerifiedGarbage.Proof.Bignum.Arm.R2PublicCT
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Impl.Bignum.Arm.CrtCall
public import VerifiedGarbage.Proof.Bignum.Arm.CrtNarrowPower
public import VerifiedGarbage.Proof.Bignum.Arm.MontBackend
public import VerifiedGarbage.Proof.Bignum.Arm.TwoExpShared
public import VerifiedGarbage.Proof.Bignum.Arm.TwoExpSharedCT
public import VerifiedGarbage.Proof.Bignum.Arm.WindowCall
public import VerifiedGarbage.Proof.Rsa.Contract
public import VerifiedGarbage.Proof.Rsa.CrtPrecomputedContract
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.TCB.Arm.Target

section

/-! The private CRT over a shared Montgomery product

Each factor's power is a call of the window exponentiation whose products
call a `MontBackend`'s product (`WindowCall.call`, `vg_rsa_window_exp`), which
writes the 48 bytes below the stack the kernel's callers leave it
(`KernelStack`, `WindowCall.call_ok`): one CRT proof for every implementation
of the product. -/

@[expose] public section
namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm

/-- The window exponentiation whose products call `b`'s. -/
def callKernel (b : MontBackend) : WindowKernel where
  code := CrtCall.phase b.name b.mul
  mul := b.callOp
  correct := by
    intro s base ep len w M x eb h fits stack
    exact WindowCall.call_ok b.name b.mul (fun _ _ _ ho ha hb z input => b.correct z input ho ha hb)
      b.stackOk s h fits ⟨stack.fit, stack.separate⟩ stack.exponent
  ct := by
    intro base ep len w M1 M2 x1 x2 eb1 eb2 _ fits positive length
    exact (WindowCall.call_ct b.name b.mul (fun _ _ _ ho ha hb z input => b.correct z input ho ha hb)
      b.stackOk (fun _ _ _ ho ha hb => b.rawCT ho ha hb) fits positive length).mono
      (fun _ _ h => ⟨⟨h.1.1, ⟨h.1.2.fit, h.1.2.separate⟩, h.1.2.exponent⟩,
        ⟨h.2.1.1, ⟨h.2.1.2.fit, h.2.1.2.separate⟩, h.2.1.2.exponent⟩, h.2.2⟩) (fun _ _ _ => trivial)

open VG.Arm.ScrubFill in
/-- The private CRT writes no `r11`, over any product that writes none. -/
theorem crtCall_fp (b : MontBackend) : noFp (CrtCall.code b.name b.mul) = true :=
  (show FillF _ (CrtCall.code b.name b.mul) by have := b.mulFp; fill_holes).noFp
    (show noFp (CrtCall.code "" (holeStub 40)) = true by lit_decide)

open VG.Arm.ScrubFill in
theorem crtCall_fpP (b : MontBackend) : noFp (CrtCall.codeGiven b.name b.mul b.dbl) = true :=
  (show FillF _ (CrtCall.codeGiven b.name b.mul b.dbl) by have := b.mulFp; have := b.dblFp; fill_holes).noFp
    (show noFp (CrtCall.codeGiven "" (holeStub 40) (MontCall.op "" (holeStub 40) 4 7 4)) = true by lit_decide)

theorem crtCall_verified (b : MontBackend) :
    Verified target (CrtCall.code b.name b.mul) (Proof.Rsa.privateCrtContract abi 104) :=
  crt_verified (kernel := callKernel b) (hfp := crtCall_fp b)

theorem crtCall_verifiedP (b : MontBackend) :
    Verified target (CrtCall.codeGiven b.name b.mul b.dbl) (Proof.Rsa.privateCrtPrecomputedContract abi 104) :=
  crt_verifiedP (callKernel b) b.callDbl (crtCall_fpP b)

end VG.Proof.Bignum.Arm

end

end

/-!
# `vg_rsa_private_crt` on ARMv7, over each Montgomery product

The variant of the private CRT for a Montgomery product `b`
(`Variants/RsaMont/Arm.lean`): the window's products call `b`'s
(`CrtCall.code`), and `b`'s rewriting of its callers (`MontBackend.caller`)
applies to the CRT and its public precomputation and check, with the
proofs its interface asks for.
-/

@[expose] public section

namespace VG.Proof.Variants.RsaPrivateCrt.Arm.Backend

open VG.Arm VG.Arm.Scrub VG.Arm.ScrubFill VG.Impl.Bignum.Arm VG.Proof.Bignum.Arm

theorem crtStub : CodeOk (CrtCall.code "" (holeStub 40)) 104 := by lit_decide

theorem crtPStub : CodeOk (CrtCall.codeGiven "" (holeStub 40) (MontCall.op "" (holeStub 40) 4 7 4)) 104 := by
  lit_decide

theorem crtOk (b : MontBackend) : CodeOk (b.caller.code (CrtCall.code b.name b.mul)) 104 :=
  b.callerOk _ _ ((show FillB _ (CrtCall.code b.name b.mul) by have := b.mulOk; fill_holes).codeOk crtStub)

theorem crtPOk (b : MontBackend) : CodeOk (b.caller.code (CrtCall.codeGiven b.name b.mul b.dbl)) 104 :=
  b.callerOk _ _ ((show FillB _ (CrtCall.codeGiven b.name b.mul b.dbl) by
    have := b.mulOk; have := b.dblOk; fill_holes).codeOk crtPStub)

/-- The public precomputation, its squarings calling `b`'s product. -/
def pc (b : MontBackend) : Prog isa := PcFn.codeWith (callPublicPrecomputeKernel b.callOp b.callDbl).code

theorem pcStub : CodeOk (PcFn.codeWith (precomputeWith (r2PublicWith (MontCall.op "" (holeStub 40))
    (MontCall.op "" (holeStub 40) 4 7 4)))) 104 := by
  lit_decide

theorem pcOk (b : MontBackend) : CodeOk (pc b) 104 :=
  (show FillB _ (pc b) by have := b.mulOk; have := b.dblOk; fill_holes).codeOk pcStub

theorem pcFp (b : MontBackend) : noFp (pc b) = true :=
  (show FillF _ (pc b) by have := b.mulFp; have := b.dblFp; fill_holes).noFp
    (show noFp (PcFn.codeWith (precomputeWith (r2PublicWith (MontCall.op "" (holeStub 40))
      (MontCall.op "" (holeStub 40) 4 7 4)))) = true by lit_decide)

/-- The public operation on precomputed values, its products calling `b`'s. -/
def pd (b : MontBackend) : Prog isa := PdFn.code b.callOp.op

theorem pdStub : CodeOk (PdFn.code (MontCall.op "" (holeStub 40))) 104 := by lit_decide

theorem pdOk (b : MontBackend) : CodeOk (pd b) 104 :=
  (show FillB _ (pd b) by have := b.mulOk; fill_holes).codeOk pdStub

theorem pdFp (b : MontBackend) : noFp (pd b) = true :=
  (show FillF _ (pd b) by have := b.mulFp; fill_holes).noFp
    (show noFp (PdFn.code (MontCall.op "" (holeStub 40))) = true by lit_decide)

def variant (b : MontBackend) : Proof.Rsa.Arm.CrtImpl where
  name := "vg_rsa_private_crt" ++ b.suffix
  code := b.caller.code (CrtCall.code b.name b.mul)
  verified := b.caller.verified (crtCall_verified b)
  stack := (crtOk b).1
  fp := b.callerFp _ (crtCall_fp b)
  crtPName := "vg_rsa_private_crt_precomputed" ++ b.suffix
  crtP := b.caller.code (CrtCall.codeGiven b.name b.mul b.dbl)
  crtPVerified := b.caller.verified (crtCall_verifiedP b)
  crtPStack := (crtPOk b).1
  crtPCalleeOk := (crtPOk b).2
  crtPFp := b.callerFp _ (crtCall_fpP b)
  pcName := Spec.Rsa.publicPrecomputeApi.name ++ b.suffix
  pc := b.caller.code (pc b)
  pcVerified := b.caller.verified (precompute_verified (kernel := callPublicPrecomputeKernel b.callOp b.callDbl)
    (hfp := pcFp b))
  pcStack := (b.callerOk _ _ (pcOk b)).1
  pcCalleeOk := (b.callerOk _ _ (pcOk b)).2
  pcFp := b.callerFp _ (pcFp b)
  pdName := "vg_rsa_public_precomputed_checked" ++ b.suffix
  pd := b.caller.code (pd b)
  pdVerified := b.caller.verified (pd_verified b.callOp (pdFp b))
  pdStack := (b.callerOk _ _ (pdOk b)).1
  pdCalleeOk := (b.callerOk _ _ (pdOk b)).2
  pdFp := b.callerFp _ (pdFp b)
  suffix := b.suffix
  features := b.features

end VG.Proof.Variants.RsaPrivateCrt.Arm.Backend
