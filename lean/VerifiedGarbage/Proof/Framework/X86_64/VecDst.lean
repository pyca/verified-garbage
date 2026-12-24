module

public import VerifiedGarbage.TCB.X86_64.Avx

/-!
# x86-64: the register an AVX operation writes

`VOp.dst?`, which the taint analysis (`Taint.vopT`) and the vector blocks' frames
(`ZFrameBlock.lean`) share; a module of its own, so that the analysis imports none of the
lane lemmas.
-/

@[expose] public section

namespace VG.X86_64

/-- The register a `VOp` writes, if it writes only one. -/
def VOp.dst? : VOp → Option XReg
  | .vbin _ _ d _ _ | .vpclmulqdq _ d _ _ _ | .vmovdqa _ d _ | .vshift _ _ d _ _ | .vpshufd _ d _ _
  | .vpalignr _ d _ _ _ | .vpblendd _ d _ _ _ | .vpblendw _ d _ _ _ | .vpblendvb _ d _ _ _ | .vvar _ _ d _ _ | .vpbroadcastb _ d _ | .vpbroadcastd _ d _ | .vpbroadcastq _ d _
  | .vpermq d _ _ | .vpermd d _ _ | .vperm2i128 d _ _ _ | .vinserti128 d _ _ _ | .vextracti128 d _ _
  | .vmovd d _ | .vmovq d _ | .vsha512rnds2 d _ _ | .vsha512msg1 d _ | .vsha512msg2 d _ => some d
  | _ => none

end VG.X86_64
