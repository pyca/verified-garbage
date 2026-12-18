module

public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Thash4
public import VerifiedGarbage.Proof.Sha3.RISCV64.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.SlhDsa.RISCV64.Thash4
meta import VerifiedGarbage.Proof.Sha3.RISCV64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.RISCV64.Lit

/-!
# SLH-DSA on RISC-V: the SHAKE `thash`'s code as literals

Each instance of `Thash4.thash L n` as a literal (`materialize_code`,
`Proof/Framework/Lit.lean`), with the permutation's literal it calls, for
the checks that evaluate it (constant time, the cleanup of its callers).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Thash4

materialize_code thash1n16 := Impl.SlhDsa.RISCV64.Thash4.thash 1 16
materialize_code thash1n24 := Impl.SlhDsa.RISCV64.Thash4.thash 1 24
materialize_code thash1n32 := Impl.SlhDsa.RISCV64.Thash4.thash 1 32
materialize_code thash4n16 := Impl.SlhDsa.RISCV64.Thash4.thash 4 16
materialize_code thash4n24 := Impl.SlhDsa.RISCV64.Thash4.thash 4 24
materialize_code thash4n32 := Impl.SlhDsa.RISCV64.Thash4.thash 4 32

end VG.Proof.SlhDsa.RISCV64.Thash4
