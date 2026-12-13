module

public import VerifiedGarbage.Proof.RsaOaep.X86.Base
meta import VerifiedGarbage.Proof.RsaOaep.X86.Base
public meta import VerifiedGarbage.Proof.Framework.X86.Taint

/-! # RSAES-OAEP on x86: the taint checks of the blocks that use the digest length, and the hash functions of RSASSA-PSS -/

@[expose] public section

namespace VG.Proof.RsaOaep.X86

open VG VG.X86 VG.Impl.RsaOaep.X86
open VG.Proof.RsaPss.X86 (PssHash)

/-- The checks, which are the same for every hash function. -/
theorem certsAll (H : VG.Impl.Pbkdf2.Stream.X86.Hash) : OCerts H := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, NoSp.of_all (by decide +kernel)⟩ <;>
    exact ⟨_, by taint_decide⟩

/-- The certificates of a digest length the library's hash functions have. -/
theorem certsOf {D : Nat} (_h : D = 20 ∨ D = 28 ∨ D = 32 ∨ D = 48 ∨ D = 64 ∨ D = 16) : OCerts (dShape D) :=
  certsAll _

/-- The RSASSA-PSS hash function's streaming functions. -/
def OHash.ofPss (h : PssHash) (hD : h.H.D = 20 ∨ h.H.D = 28 ∨ h.H.D = 32 ∨ h.H.D = 48 ∨ h.H.D = 64 ∨ h.H.D = 16) :
    OHash :=
  ⟨h.H.st, h.ok.hH, h.G, h.hash, h.glen, h.valid, OCerts.of_shape (certsOf hD), by
    show h.H.D ∈ Impl.RsaOaep.X86.lens
    rcases hD with e | e | e | e | e | e <;> rw [e] <;> decide⟩

end VG.Proof.RsaOaep.X86
