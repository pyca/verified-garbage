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

`x21` points at the rows of a matrix key, and `x22` is their size, or 0 without them: with them, `Â` and `t̂₀` are
copied from the rows instead of sampled and decoded. -/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa VG.Impl.MlDsa.AArch64.Call

namespace Sign
open VG.Impl.MlDsa.AArch64.Sign

/-- `t̂₀` from the key's rows. -/
def restoreT0 (p : Params) : Prog isa :=
  seqR (fun r => copy (t0P p r) (rowP p r 0) 1024) 0 p.k

/-- `Â` from the key's rows. -/
def restoreA (p : Params) : Prog isa :=
  seqR (fun r => copy (aP p r 0) (rowP p r 1) (1024 * p.ℓ)) 0 p.k

/-- `Â`: from the key's rows, or sampled. -/
def matrix (P : Prims) (p : Params) : Prog isa :=
  .ite (.nonzero .x .x22) (restoreA p) (expandA P p)

def initialization (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Params) : Prog isa :=
  .seq (secretTables p) (.seq (.ite (.nonzero .x .x22) (restoreT0 p) (decodeT0 P p)) (maskSeed c))

def core (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Params) : Prog isa :=
  let checks := Optimized.pairedChecks p
  let paired := c.pairedSha3 && p.k != 4
  let rest := .seq (initialization c P p)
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

/-- A call of `code`, but for its frame record, with a key of the form `key`. -/
def entry (name : String) (code : Prog isa) (p : Params) (key : KeyForm) : Prog isa :=
  .seq (.block (keyArgs .x5 .x6 p p.skLen key)) (.call name code)

end Sign
end VG.Impl.MlDsa.AArch64.PreparedKey
