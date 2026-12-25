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
open VG.Impl.MlKem.AArch64 (copy32)

/-- The product of a row: from the key's row, or from the sampled row, with the public key's
polynomial unpacked and transformed. -/
def keyRow (P : Prims) (p : Params) (r : Nat) : Prog isa :=
  .ite (.nonzero .x .x22) (Optimized.dotAt p (rowP p r 0))
    (.seq (unpackT1At P (.x25, 32 + 320 * r) (tP p r)) (.seq (Optimized.forward (tP p r)) (Optimized.dot p r)))

/-- Row `r` of `w'₁`, with the signed transform arithmetic, which needs no
CPU feature. -/
def row (P : Prims) (p : Params) (r : Nat) : Prog isa :=
  .seq (keyRow P p r) (.seq (Optimized.inverse (wP p)) (Optimized.hintPack p r))

/-- Whether the last two entries of `Â` are sampled beside blocks of the commitment's hash, after all rows but the
last: three-at-a-time sampling leaves two entries, whose sampler has a lane for a hash. -/
abbrev Beside (p : Params) : Prop := p.k * p.ℓ % 3 = 2

/-- The entries of `Â` sampled before the rows. -/
def early (p : Params) : Nat := if Beside p then 3 * (p.k * p.ℓ / 3) else p.k * p.ℓ

/-- `ρ` to the seeds, and the entries of `Â` sampled three at a time. -/
def matrix3 (P : Prims) (p : Params) : Prog isa :=
  .seq (.block (copy32 .x25 0 .x26 oSA)) (.seq (.block ((List.range 3).flatMap copySeed))
    (seqR (expA3 P p (r4 := oRV p)) 0 (p.k * p.ℓ / 3)))

/-- `Â`, unless the key has it, but for the entries sampled later, and `c`. -/
def samples (P : Prims) (p : Params) : Prog isa :=
  .seq (.ite (.nonzero .x .x22) (.block []) (if Beside p then matrix3 P p else matrix P p)) (ball P p)

/-- Copy the Keccak state at `scratch + a` to `scratch + b`. -/
def copyState (a b : Nat) : List Instr :=
  lea .x9 .x26 a ++ lea .x10 .x26 b ++ Impl.MlDsa.AArch64.Optimized.ResidentRej.Two.copy25 .x9 .x10

/-- Where the two-entry sampler keeps the state of its hash, in its working space. -/
def oSt (p : Params) : Nat := oRV p + 4016

/-- The first block of the commitment's hash: `μ` and 72 bytes of `w1Encode(w′₁)`. -/
def hashStart (c : Impl.Sha3.AArch64.Callee) (p : Params) : Prog isa :=
  .seq (.block (Impl.MlKem.AArch64.zeroState .x26 0))
    (Impl.MlKem.AArch64.absorbsWith c .x26 0 200 136 true [⟨.x26, oMV, 64⟩, ⟨.x26, (bP p).2, 72⟩])

/-- The next five blocks. -/
def hashFive (c : Impl.Sha3.AArch64.Callee) (p : Params) : Prog isa :=
  Impl.MlKem.AArch64.absorbsWith c .x26 0 200 136 true [⟨.x26, (bP p).2 + 72, 680⟩]

/-- The seeds of the last two entries of `Â`, and the state of the hash to their sampler's working space. -/
def lastSeeds (p : Params) : Prog isa :=
  .seq (.block (copy32 .x25 0 .x26 oSA)) (.seq (.block ((List.range 2).flatMap copySeed))
    (.seq (setIdx3 p.ℓ (early p)) (.block (copyState 0 (oSt p)))))

/-- The last two entries of `Â`, beside the next five blocks of the hash. The sampler's working space is over `c`,
whose transform the rows use. -/
def lastTwo (P : Prims) (p : Params) : Prog isa :=
  .seq (lastSeeds p) (.seq (.seq (rej2AbsorbAt P (sc (oRV p)) (sc oSA4) (aP (early p)) (sc ((bP p).2 + 72)) 5)
    (.seq (.block and24) (maskPub (aP (early p)) 512))) (.block (copyState (oSt p) 0)))

/-- The rest of the hash, after six blocks. -/
def hashRest (c : Impl.Sha3.AArch64.Callee) (p : Params) : Prog isa :=
  Impl.MlKem.AArch64.hashFromWith c .x26 0 200 136 0x1f [⟨.x26, (bP p).2 + 752, p.k * w1Len p - 752⟩]
    [⟨.x26, oCT, p.ctildeLen⟩]

/-- The rows of `w′₁`, and `c̃′`. With the matrix sampled, its last two entries come beside the hash. -/
def commitment (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Params) : Prog isa :=
  if Beside p then
    .seq (seqR (row P p) 0 (p.k - 1)) (.seq (hashStart c p)
      (.seq (.ite (.nonzero .x .x22) (hashFive c p) (lastTwo P p)) (.seq (row P p (p.k - 1)) (hashRest c p))))
  else .seq (seqR (row P p) 0 p.k)
    (shake256With c [⟨.x26, oMV, 64⟩, ⟨.x26, (bP p).2, p.k * w1Len p⟩] [⟨.x26, oCT, p.ctildeLen⟩])

def compute (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Params) : Prog isa :=
  .seq (seqR (fun i => Optimized.forward (zP p i)) 0 p.ℓ)
    (.seq (Optimized.negC p) (.seq (commitment c P p) (cmpAnd (sc oCT) (.x27, 0) p.ctildeLen)))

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
