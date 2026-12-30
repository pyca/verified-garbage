module

public import VerifiedGarbage.Impl.Ed448.RISCV64.Fn
public import VerifiedGarbage.Proof.X448.RISCV64.R64.Lit
public import VerifiedGarbage.Proof.Sha3.RISCV64.Stream.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.Ed448.RISCV64.Fn
meta import VerifiedGarbage.Proof.X448.RISCV64.R64.Lit
meta import VerifiedGarbage.Proof.Sha3.RISCV64.Stream.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.RISCV64.Lit

/-!
# Ed448 on RISC-V: the code as literals

The point operations and the code around them, which every check of the
signing and verification functions (constant time, the cleanup's conditions)
otherwise generates again. The bodies that are called come first, so that the
literals of their callers refer to theirs.
-/

@[expose] public section

namespace VG.Proof.Ed448.RISCV64.Lit
open VG.Impl.Ed448.RISCV64

materialize_code dblBody := pointProg dblOps
materialize_code addAffBody := pointProg addOps

end VG.Proof.Ed448.RISCV64.Lit

namespace VG

materialize_code Impl.Ed448.RISCV64.addition
materialize_code Impl.Ed448.RISCV64.decodeCore
materialize_code Impl.Ed448.RISCV64.dblCall
materialize_code Impl.Ed448.RISCV64.addAffCall
materialize_code Impl.Ed448.RISCV64.additionCall
materialize_code Impl.Ed448.RISCV64.decodeCoreCall
materialize_code Impl.Ed448.RISCV64.scalarBase
materialize_code Impl.Ed448.RISCV64.vHead
materialize_code Impl.Ed448.RISCV64.verifyEquation
materialize_code Impl.Ed448.RISCV64.scalarMulAdd

end VG
