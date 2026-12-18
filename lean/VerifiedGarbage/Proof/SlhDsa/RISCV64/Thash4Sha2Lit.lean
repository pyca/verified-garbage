module

-- separate module: the literals of SHA2's `thash` and `prep`, which their checks and their callers' evaluate

public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Thash4Sha2
public import VerifiedGarbage.Proof.Sha256.RISCV64.Compress
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.SlhDsa.RISCV64.Thash4Sha2
meta import VerifiedGarbage.Proof.Sha256.RISCV64.Compress
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.RISCV64.Lit

/-! # SLH-DSA on RISC-V: the code of SHA2's `thash` and `prep`, as literals -/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Thash4Sha2Lit

open VG.RISCV64

materialize_code thash1 := Impl.SlhDsa.RISCV64.Thash4Sha2.thash 1
materialize_code thash4 := Impl.SlhDsa.RISCV64.Thash4Sha2.thash 4
materialize_code prep := Impl.SlhDsa.RISCV64.Thash4Sha2.prep .t3 .t4

end VG.Proof.SlhDsa.RISCV64.Thash4Sha2Lit
