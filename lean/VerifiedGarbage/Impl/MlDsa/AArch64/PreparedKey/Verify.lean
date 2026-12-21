module

public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Copy
public import VerifiedGarbage.Impl.StackScratch.AArch64
public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.Prims
public import VerifiedGarbage.Impl.MlDsa.AArch64.Verify.Optimized

/-! # Shared verification body for ordinary and prepared ML-DSA keys -/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.PreparedKey.Verify
open VG VG.AArch64 VG.Spec.MlDsa VG.Impl.MlDsa.AArch64.Call
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify

/-- The public key's row `r`: from the prepared key, or unpacked and transformed. -/
def keyRow (P : Prims) (p : Params) (r : Nat) : Prog isa :=
  .ite (.nonzero .x .x22) (PreparedKey.copy (tP p r) (.x21, 1024 * r) 1024)
    (.seq (unpackT1At P (.x25, 32 + 320 * r) (tP p r)) (Optimized.forward (tP p r)))

/-- Row `r` of `w'₁`, with the positive transform arithmetic, which needs no
CPU feature. -/
def row (P : Prims) (p : Params) (r : Nat) : Prog isa :=
  .seq (keyRow P p r) (.seq (Optimized.dot p r)
    (.seq (Optimized.inverse (wP p)) (Optimized.hintPack p r)))

def compute (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Params) : Prog isa :=
  .seq (seqR (fun i => Optimized.forward (zP p i)) 0 p.ℓ)
    (.seq (Optimized.negC p) (.seq (seqR (row P p) 0 p.k)
      (.seq (shake256With c [⟨.x26, oMV, 64⟩, ⟨.x26, (bP p).2, p.k * w1Len p⟩]
        [⟨.x26, oCT, p.ctildeLen⟩]) (cmpAnd (sc oCT) (.x27, 0) p.ctildeLen))))

def body (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Params) : Prog isa :=
  .seq (hint P p) (ifOk (.seq (seqR (zOne P p) 0 p.ℓ)
    (ifOk (.seq (samples P p) (compute c P p)))))

def core (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Params) : Prog isa :=
  .seq (.block (muIn ++ pro)) (.seq (body c P p) (.block epi))

/-- `x4` is the optional cache pointer; `x5` is its public slice length. -/
def withCacheMain (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Params) : Prog isa :=
  Impl.StackScratch.AArch64.saving .x21 (Impl.StackScratch.AArch64.saving .x22
    (.seq (.block [.addImm .x .x21 .x4 0, .addImm .x .x22 .x5 0])
      (core c P p)))

/-- `withCacheMain`, with its frame record: two of them for Go's functions (`.go`), as it keeps data
on the stack (`framedData`). -/
def withCache (frames : Impl.Frame.AArch64.Frames) (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Params) : Prog isa :=
  Impl.Frame.AArch64.framedData frames (withCacheMain c P p)

/-- A call of `code`, but for its frame record. -/
def entry (name : String) (code : Prog isa) (p : Params) (prepared : Bool) : Prog isa :=
  .seq (.block (if prepared then lea .x4 .x0 p.pkLen ++ movV .x5 (1024 * p.k)
      else [.addImm .x .x4 .x0 0] ++ movV .x5 0)) (.call name code)

end VG.Impl.MlDsa.AArch64.PreparedKey.Verify
