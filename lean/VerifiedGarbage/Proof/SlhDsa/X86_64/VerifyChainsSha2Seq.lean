module

-- separate module: the variant list only names the implementations, and the vector ones' proofs do not need this

public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyPkChains4
import VerifiedGarbage.Proof.SlhDsa.X86_64.KeyGenSha2CT
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Sha2

/-!
# SLH-DSA (SHA2) on x86-64: a signature's chains with `thash4`

`Sha2.chains4`, four chains at a time over an implementation of `thash4`,
is what `xmssPk` needs of its chains (`chains4_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.VerifyChainsSha2

open VG VG.X86_64
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86_64

theorem chains4_ok (T : Thash4Impl .sha2 16) (name : String) {st : Nat} (hs : T.stack ≤ 16) (h : 32 ≤ st) (h' : st < 2 ^ 62) :
    XmssCT.ChainsOk sha2_128s st (Sha2.chains4 sha2_128s name T.code) :=
  XmssCT.chains4_ok (p := sha2_128s) T rfl (.inl rfl) rfl KeyGenSha2.famOk_128s (by omega) (by omega)

theorem chains4_depth {t4 : Prog isa} (h : t4.depth ≤ 1) (name : String) :
    (Sha2.chains4 sha2_128s name t4).depth ≤ 3 := by
  simp only [Sha2.chains4, Verify.wotsChains, Verify.chainGroup, Verify.chainRest, Verify.permTable, Verify.permDigit,
    Verify.stepBody, Verify.restoreLane, thashCall, Code.depth, Nat.max_le]
  omega_using [h]

end VG.Proof.SlhDsa.X86_64.VerifyChainsSha2
