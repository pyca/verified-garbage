module

public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Copy
public import VerifiedGarbage.Impl.StackScratch.AArch64
public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.Prims
public import VerifiedGarbage.Impl.MlDsa.AArch64.Verify.Optimized

/-! # Shared verification body for encoded and matrix ML-DSA keys

`x21` points at the rows of a matrix key, and `x22` is their size, or 0 without them: with them, no matrix is sampled,
and each row of `w'` is computed from the key's row where it is. -/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.PreparedKey.Verify
open VG VG.AArch64 VG.Spec.MlDsa VG.Impl.MlDsa.AArch64.Call
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify

/-- The product of a row: from the key's row, or from the sampled row, with the public key's
polynomial unpacked and transformed. -/
def keyRow (P : Prims) (p : Params) (r : Nat) : Prog isa :=
  .ite (.nonzero .x .x22) (Optimized.dotAt p (rowP p r 0))
    (.seq (unpackT1At P (.x25, 32 + 320 * r) (tP p r)) (.seq (Optimized.forward (tP p r)) (Optimized.dot p r)))

/-- Row `r` of `w'₁`, with the positive transform arithmetic, which needs no
CPU feature. -/
def row (P : Prims) (p : Params) (r : Nat) : Prog isa :=
  .seq (keyRow P p r) (.seq (Optimized.inverse (wP p)) (Optimized.hintPack p r))

/-- `Â`, unless the key has it, and `c`. -/
def samples (P : Prims) (p : Params) : Prog isa :=
  .seq (.ite (.nonzero .x .x22) (.block []) (matrix P p)) (ball P p)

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

/-- `x4` is where the rows of a matrix key are; `x5` is their size, or 0 without them. -/
def withCacheMain (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Params) : Prog isa :=
  Impl.StackScratch.AArch64.saving .x21 (Impl.StackScratch.AArch64.saving .x22
    (.seq (.block [.addImm .x .x21 .x4 0, .addImm .x .x22 .x5 0])
      (core c P p)))

/-- `withCacheMain`, with its frame record: two of them for Go's functions (`.go`), as it keeps data
on the stack (`framedData`). -/
def withCache (frames : Impl.Frame.AArch64.Frames) (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Params) : Prog isa :=
  Impl.Frame.AArch64.framedData frames (withCacheMain c P p)

/-- A call of `code`, but for its frame record, with a key of the form `key`. -/
def entry (name : String) (code : Prog isa) (p : Params) (key : KeyForm) : Prog isa :=
  .seq (.block (keyArgs .x4 .x5 p p.pkLen key)) (.call name code)

end VG.Impl.MlDsa.AArch64.PreparedKey.Verify
