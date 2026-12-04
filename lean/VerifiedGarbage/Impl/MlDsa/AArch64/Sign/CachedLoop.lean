module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.CachedCommitment
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Sign
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedInitialization
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedOutput

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Sign.Cached
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call

/-- An attempt at signing: the commitment, its challenge, and the checks. -/
def iter (commit : Prog isa) (P : Prims) (p : Params) (checks : Prog isa) : Prog isa :=
  .seq commit (.seq (ballAt P (cLen p) p.τ cP)
    (.seq (.ite (.nonzero .w .x0) checks
      (.block (([.movz .x .x24 0 0] : List Instr)++setQ (sc oCNT) 1))) (.block cntDec)))

def signLoop (P : Prims) (p : Params) (checks : Prog isa) : Prog isa :=
  .seq (.block (setQ (sc oKAP) 0++setQ (sc oCNT) 814))
    (.loop (iter (commit P p) P p checks) (.nonzero .x .x9))

end VG.Impl.MlDsa.AArch64.Sign.Cached
