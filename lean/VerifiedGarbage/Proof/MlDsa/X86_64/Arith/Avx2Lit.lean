module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Montgomery
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Avx512
public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Avx512
public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.Avx512
public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.W1Z
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Sha3.RcLit
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.MlDsa.X86_64.CalleeLit
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Montgomery
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Avx512
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Avx512
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Round.Avx512
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Round.W1Z
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Sha3.RcLit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.MlDsa.X86_64.CalleeLit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# ML-DSA on x86-64: the AVX2 and AVX-512 arithmetic as literals

The code of the functions of `Backend.avx2Combined` and of the AVX-512 functions of `avx512Backend`, built by functions
(unrolled layers, `yconst`, …), as literals (`materialize_code`,
`Proof/Framework/Lit.lean`), for the checks that evaluate it
(`ArithImpl.avx2`, `ArithImpl.avx512Ntt`).
-/

@[expose] public section

namespace VG

open Impl.MlDsa.X86_64

materialize_code Arith.Shoup.ntt
materialize_code Arith.Shoup.nttInv
materialize_code Arith.Avx512.nttFrom
materialize_code Arith.Avx512.ntt
materialize_code Arith.Avx512.nttInv
materialize_code Arith.dot4Avx2 := Arith.dotAvx2 4
materialize_code Arith.dot5Avx2 := Arith.dotAvx2 5
materialize_code Arith.dot6Avx2 := Arith.dotAvx2 6
materialize_code Arith.dot7Avx2 := Arith.dotAvx2 7
materialize_code Arith.dot8Avx2 := Arith.dotAvx2 8
materialize_code Arith.dot4Avx512 := Arith.Avx512.dot 4
materialize_code Arith.dot5Avx512 := Arith.Avx512.dot 5
materialize_code Arith.dot6Avx512 := Arith.Avx512.dot 6
materialize_code Arith.dot7Avx512 := Arith.Avx512.dot 7
materialize_code Arith.dot8Avx512 := Arith.Avx512.dot 8
materialize_code Arith.Small.addWindowsAvx2 := Arith.Small.addWindows true
materialize_code Arith.Small.smallTable2Avx2 := Arith.Small.smallTableY 2
materialize_code Arith.Small.smallTable4Avx2 := Arith.Small.smallTableY 4
materialize_code Arith.Small.smallTable2Avx512 := Arith.Small.smallTableH 2
materialize_code Arith.Small.smallTable4Avx512 := Arith.Small.smallTableH 4
materialize_code Arith.WindowsZ.windows
materialize_code Arith.subAvx2
materialize_code Round.highPackAvx2 := Round.W1.highPack true
materialize_code Round.lowBitsAvx2
materialize_code Round.normLtAvx2
materialize_code Arith.T0.hintT0Avx2 := Arith.T0.hintT0 .avx2
materialize_code Round.useHintPackAvx2 := Round.W1.useHintPack true
materialize_code Round.Avx512.subZ
materialize_code Round.Avx512.lowBitsZ
materialize_code Round.Avx512.normLtZ
materialize_code Arith.T0.hintT0Avx512 := Arith.T0.hintT0 .avx512
materialize_code Pack.Avx512.bitUnpackZ
materialize_code Pack.Avx512.unpackT1Z
materialize_code Round.W1.highPackZ
materialize_code Round.W1.useHintPackZ
materialize_code Sample.Rej8.rej8Avx2 := Sample.Rej8.rej8 (some false)
materialize_code Sample.Rej8.rej8Avx512 := Sample.Rej8.rej8 (some true)
materialize_code Sample.Rej8.rej7Avx2 := Sample.Rej8.rejh (some false) .eight
materialize_code Sample.Rej8.rej7Avx512 := Sample.Rej8.rejh (some true) .eight
materialize_code Sample.Rej8.rej3Avx2 := Sample.Rej8.rejh (some false) .four
materialize_code Sample.Rej8.rej3Avx512 := Sample.Rej8.rejh (some true) .four
materialize_code Sample.Mask4.expandMask4Avx2False := Sample.Mask4.expandMask4Avx2 false Pack.unpackerAvx2
materialize_code Sample.Streams.streamsFalse := Sample.Streams.streams false
materialize_code Sample.Streams.streamsTrue := Sample.Streams.streams true

end VG
