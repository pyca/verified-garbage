module

public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Copy
public import VerifiedGarbage.Impl.StackScratch.AArch64
public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.CachedLoop
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Three
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedPairedChecks
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedLoop
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedInitialization
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedOutput

/-! # Shared signing body for encoded and matrix ML-DSA keys

`x21` points at the rows of a matrix key, and `x22` is their size, or 0 without them: with them, `Â` is read from
the rows instead of sampled. -/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa VG.Impl.MlDsa.AArch64.Call

namespace Sign
open VG.Impl.MlDsa.AArch64.Sign

/-- `Â`: sampled, unless the key has it. -/
def matrix (P : Prims) (p : Params) : Prog isa :=
  .ite (.nonzero .x .x22) (.block []) (expandA P p)

def initialization (c : Impl.Sha3.AArch64.Callee) (p : Params) : Prog isa := .seq (secretTables p) (maskSeed c)

def core (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Params) : Prog isa :=
  let checks := Optimized.pairedChecks p
  let paired := c.pairedSha3 && p.k != 4
  let rest := .seq (initialization c p)
    (.seq (if c.pairedSha3 && c.threeStates then Three.signLoop c P p checks
      else if paired then Cached.signLoop P p checks else Optimized.signLoopWith c P p checks)
      (ifOk (Optimized.output P p)))
  .seq (.block pro)
    (.seq (matrix P p) (.seq (ifOk rest) (.block epi)))

/-- `x5` is where the rows of a matrix key are; `x6` is their size, or 0 without them.
The original ABI's `x21` and `x22` are saved outside the existing workspace. -/
def withCacheMain (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Params) : Prog isa :=
  Impl.StackScratch.AArch64.saving .x21
    (Impl.StackScratch.AArch64.saving .x22
      (.seq (.block [.addImm .x .x21 .x5 0, .addImm .x .x22 .x6 0])
        (core c P p)))

/-- `withCacheMain`, with its frame record: two of them for Go's functions (`.go`), as it keeps data
on the stack (`framedData`). -/
def withCache (frames : Impl.Frame.AArch64.Frames) (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Params) : Prog isa :=
  Impl.Frame.AArch64.framedData frames (withCacheMain c P p)

/-- A call of `code`, but for its frame record, unless the key is a matrix key without rows (`x6` is 0), which can't
sign: 0 then. -/
def callRows (name : String) (code : Prog isa) : KeyForm → Prog isa
  | .encoded => .call name code
  | .matrix => .ite (.nonzero .x .x6) (.call name code) (.block [.movz .x .x0 0 0])

/-- `callRows`, with a key of the form `key`. -/
def entry (name : String) (code : Prog isa) (p : Params) (key : KeyForm) : Prog isa :=
  .seq (.block (keyArgs .x5 .x6 p p.skLen key)) (callRows name code key)

end Sign
end VG.Impl.MlDsa.AArch64.PreparedKey
