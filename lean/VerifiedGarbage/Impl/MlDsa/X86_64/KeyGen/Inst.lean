module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.RejBounded
public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Encode
public import VerifiedGarbage.Impl.MlDsa.X86_64.KeyGen.Prims
import VerifiedGarbage.Impl.MlDsa.X86_64.KeyGen.KeyGen

/-!
# ML-DSA key generation on x86-64, with this library's primitives

`keyGen` (`KeyGen.lean`) called with the x86-64 implementations of the
primitives it calls (`Arith/`, `Sample/`, `Round/`, `Pack/`), with the
polynomial arithmetic of a `Backend` (`primsWith`).
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.KeyGen

open VG.X86_64

/-- The x86-64 implementations of the primitives key generation calls. -/
def prims : Prims where
  ntt := Arith.ntt
  rejBounded := Sample.rejBoundedShort
  rowPack := Round.RowPack.rowPack false
  bitPack := Pack.bitPack
  rej8 := Sample.Rej8.rej8 none
  rej7 := Sample.Rej8.rejh none .eight
  rej3 := Sample.Rej8.rejh none .four
  streams := Sample.Streams.streamsNone
  dot4 := Arith.dotSse2 4
  dot5 := Arith.dotSse2 5
  dot7 := Arith.dotSse2 7
  invNtt := Arith.nttInv

/-- The primitives, with the polynomial arithmetic of `B` and the sponge's
functions over the Keccak-f[1600] permutation `K`. -/
def primsWith (B : Arith.Backend) (K : Impl.Sha3.X86_64.Stream.Callee := .scalar) : Prims :=
  { prims with
    ntt := B.ntt
    rej8 := B.rej8
    rej7 := B.rej7
    rej3 := B.rej3
    streams := B.streams
    bitPack := B.bitPack
    rowPack := B.rowPack
    rejBounded := B.rejBounded
    dot4 := B.dot4
    dot5 := B.dot5
    dot7 := B.dot7
    invNtt := B.invNtt
    montgomery := B.montgomery
    sfx := B.sfx
    asfx := B.asfx
    nsfx := B.nsfx
    bsfx := B.bsfx
    absorb := Impl.Sha3.X86_64.Stream.absorbWith K
    pad := Impl.Sha3.X86_64.Stream.padWith K
    squeeze := Impl.Sha3.X86_64.Stream.squeezeWith K
    ksfx := K.suffix }

end VG.Impl.MlDsa.X86_64.KeyGen
