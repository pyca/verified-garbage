module

public import VerifiedGarbage.Proof.Ed25519.Comb26
public import VerifiedGarbage.Impl.Ed25519.X86_64.CombTable

/-!
# The comb's tables represent `[k 1024^j]B`, `combG` represents `[G]B`, and `combStart` `[G']B`

The facts are `Proof/Ed25519/Comb26.lean`'s, which AArch64's comb shares; x86-64's proofs name
them in their own namespace.
-/

@[expose] public section

namespace VG.Proof.Ed25519.X86_64

export VG.Proof.Ed25519.Comb26 (half uncache combCached_ok combGVal combG_ok combStartVal combStartW
  combStart_ok combStart_32)

end VG.Proof.Ed25519.X86_64
