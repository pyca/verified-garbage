module

public import VerifiedGarbage.Impl.Dsa.Arm.Generate

/-! # Separate reusable public-key validation from DSA signature verification on ARMv7

`validate` is the domain checker's entry and public-width dispatch, with
the verifier's checks of the domain and public value (`PublicValidation.call`):
its arguments, `key, key_len, p_len, q_len, scratch, scratch_len`, are the
checker's, with the public value after the domain. `verify` is the verifier
with those checks replaced by rebuilding q−2: validation is a precondition on
the immutable key bytes, never a flag recovered from scratch.
-/

@[expose] public section
namespace VG.Impl.Dsa.Arm.Prevalidated
open VG VG.Arm VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic VG.Impl.Dsa.Layout

variable (umaal : Bool)

def validateSized (pLen qLen : Nat) : Prog isa :=
  .seq (Shape.check pLen qLen)
    (.ite .eq (.block [.mov .r0 (.imm 0)]) (.seq (PublicValidation.call umaal pLen qLen) (.block SignVerify.result)))

/-- `vg_dsa_validate_public_key(key, key_len, p_len, q_len, scratch,
scratch_len)`. -/
def validate : Prog isa := Core.sequence [
  .block Generate.checkEntry, Generate.dispatch (validateSized umaal) Generate.widths, .block Entry.restore]

/-! ### The scalars, which depend on q's width alone

q − 2, the signature's ranges and the scalars u₁ and u₂ (`Core.verifyScalars`) are the same code
for every width with the same `q_len`: where more than one generated width has it
(`sharesScalars`), they are the function `vg_dsa_verify_scalars_{q_len}`, which saves its
registers where the public-key validator does (`PublicValidation.save`, bytes 168–203, which
neither touches otherwise); a single width keeps them inline, which a call would only make
larger. -/

def scalarsInline (qLen : Nat) : Prog isa := Core.sequence [
  Validate.minus qLen .q 2 qMinusTwo,
  .seq (Validate.range qLen .q (.input .signature)) (Validate.range qLen .q .signatureS),
  Core.verifyScalars umaal qLen]

def scalarsBody (qLen : Nat) : Prog isa :=
  .seq (.block PublicValidation.save) (.seq (scalarsInline umaal qLen) (.block PublicValidation.restore))

def scalarsName (qLen : Nat) : String := s!"vg_dsa_verify_scalars_{qLen}" ++ Impl.Mont.Arm.Dynamic.suffix umaal

/-- A call: the working space `r12`, then `r12` back from `r11`, which the function keeps. -/
def scalarsCall (qLen : Nat) : Prog isa :=
  .seq (.block [.mov .r11 (.reg .r12), .mov .r0 (.reg .r12)])
    (.seq (.call (scalarsName umaal qLen) (scalarsBody umaal qLen)) (.block [.mov .r12 (.reg .r11)]))

/-- Whether more than one generated width has this `q_len`. Chosen when the code is generated. -/
def sharesScalars (qLen : Nat) : Bool :=
  decide (1 < (Core.widths.filter fun w => w.2 = qLen).length)

def scalars (qLen : Nat) : Prog isa :=
  if sharesScalars qLen then scalarsCall umaal qLen else scalarsInline umaal qLen

def compute (pLen qLen : Nat) : Prog isa := Core.sequence [
  scalars umaal qLen,
  Core.verifyPowers umaal pLen qLen,
  Validate.equalValues qLen (.local u) (.input .signature)]

def body (pLen qLen : Nat) : Prog isa := .seq (compute umaal pLen qLen) (.block SignVerify.result)

def sized (pLen qLen : Nat) : Prog isa :=
  .seq (Shape.check pLen qLen) (.ite .eq (Entry.failure false) (body umaal pLen qLen))

/-- `vg_dsa_verify_prevalidated`, with `vg_dsa_verify`'s arguments. -/
def verify : Prog isa := Core.sequence [
  .block Entry.verifyEntry, Generate.dispatch (sized umaal) Generate.widths, .block Entry.restore]

end VG.Impl.Dsa.Arm.Prevalidated
