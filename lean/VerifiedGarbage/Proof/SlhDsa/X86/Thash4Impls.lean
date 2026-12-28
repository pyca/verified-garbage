module

public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Impl
public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4CT
import VerifiedGarbage.Proof.Sha3.X86.Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.X86.Thash4CT
meta import VerifiedGarbage.Proof.Sha3.X86.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit

-- separate module: the variant list (`Proof/Variants/SlhDsaThash4/X86.lean`) only names the implementations; their records and the facts they are built from are the algorithm's proofs.

/-!
# SLH-DSA on x86 (32-bit): the implementations of SHAKE's `thash4`

For each output length `n` (16 and 32 bytes), the baseline (`base16`,
`base32`): the four lanes' SHAKE256 one after the other
(`Impl.SlhDsa.X86.Thash4.thash4`), each by the scalar Keccak-f[1600], whose
frames and calls take 28 bytes of stack (`Thash4.thash4_stack`); its
`thash1` is itself.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86

open VG VG.X86

/-- What a caller's cleanup needs of the baseline `thash4`: it calls nothing
indirectly, has no MMX instruction, and takes 28 bytes of stack. -/
theorem base_calleeOk16 : calleeOk (Impl.SlhDsa.X86.Thash4.thash4 16) = true := by lit_decide
theorem base_calleeOk32 : calleeOk (Impl.SlhDsa.X86.Thash4.thash4 32) = true := by lit_decide

/-- The baseline `thash4` for outputs of 16 bytes. -/
def base16 : Thash4Impl .shake 16 :=
  ⟨"", Impl.SlhDsa.X86.Thash4.thash4 16, 28, Thash4.verified16, Thash4.thash4_nosp 16, by decide,
    X86.Scrub.calleeSide_of_eq (Thash4.thash4_stack 16) base_calleeOk16, Impl.SlhDsa.X86.Thash4.thash4 16,
    verified_thash1 Thash4.verified16, Thash4.thash4_nosp 16,
    X86.Scrub.calleeSide_of_eq (Thash4.thash4_stack 16) base_calleeOk16, Thash4.thash4_fp 16, Thash4.thash4_fp 16⟩

/-- The baseline `thash4` for outputs of 32 bytes. -/
def base32 : Thash4Impl .shake 32 :=
  ⟨"", Impl.SlhDsa.X86.Thash4.thash4 32, 28, Thash4.verified32, Thash4.thash4_nosp 32, by decide,
    X86.Scrub.calleeSide_of_eq (Thash4.thash4_stack 32) base_calleeOk32, Impl.SlhDsa.X86.Thash4.thash4 32,
    verified_thash1 Thash4.verified32, Thash4.thash4_nosp 32,
    X86.Scrub.calleeSide_of_eq (Thash4.thash4_stack 32) base_calleeOk32, Thash4.thash4_fp 32, Thash4.thash4_fp 32⟩

end VG.Proof.SlhDsa.X86
