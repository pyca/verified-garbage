module
public import VerifiedGarbage.Impl.MlKem.AArch64.Basic
import VerifiedGarbage.Impl.MlKem.AArch64.Ntt


/-! # Eight ML-KEM coefficients encoded or decoded per iteration -/

@[expose] public section

namespace VG.Impl.MlKem.AArch64.Codec16
open VG VG.AArch64

def maskVec (v : VReg) (xs : List Nat) : List Instr :=
 let word (start : Nat) := (List.range 8).foldl (fun a i => a + (xs.getD (start+i) 255)*2^(8*i)) 0
 movImm .x9 (BitVec.ofNat 64 (word 0)) ++ [.vop (.dup .d2 v .x9)] ++
 movImm .x9 (BitVec.ofNat 64 (word 8)) ++ [.vop (.ins .d2 v 1 .x9)]
end VG.Impl.MlKem.AArch64.Codec16
