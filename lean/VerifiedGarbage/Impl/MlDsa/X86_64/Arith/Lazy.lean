module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Avx2

/-!
# ML-DSA on x86-64: the forward NTT on signed coefficients, with AVX2

Between the layers, a coefficient is a signed doubleword that is not reduced:
a butterfly adds a product in `(-q, q)` to it, or subtracts it, so after
eight layers it is in `(-9q, 9q)`. The butterfly of the last layer reduces its
results into `[0, q)`.

`vmontS` is `vmont` with the signed product `pmuldq`: for any signed `d` and
`0 ≤ z < q`, the product `P` is in `[-2³¹ q, 2³¹ q)`, and with `m` the signed
doubleword congruent to `P · (-q⁻¹)`, `P + m · q` is a multiple of `2³²` and
`(P + m · q) / 2³²` is in `(-q, q)`.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Arith
open VG.X86_64
open VG.Impl.MlKem.X86_64 (xb xmov toY yconst)

/-- The signed Montgomery reductions of the quadword products in `d`, with a
temporary `t`: each quadword becomes `P + m · q`. -/
def vredcS (d t : XReg) : List Instr :=
  [xmov t d, xb .pmuldq t .xmm14, xb .pmuldq t .xmm15, xb .paddq d t]

/-- `d ← d · z · 2⁻³² mod q`, in `(-q, q)`, for signed doublewords `d`, with
the odd doublewords of `z` in the even doublewords of `zo`, and temporaries
`t` and `u`. -/
def vmontS (d z zo t u : XReg) : List Instr :=
  ([.xop (.pshufd u d 0xF5), xb .pmuldq d z, xb .pmuldq u zo] : List Instr) ++ vredcS d t ++
    ([.xop (.shift .psrlq d 32)] : List Instr) ++ vredcS u t ++ [xb .por d u]

/-- The butterflies of Algorithm 41 on signed doublewords:
`xmm0 ← xmm0 + ζ · xmm1` and `xmm3 ← xmm0 - ζ · xmm1`. -/
def bflyS : List Instr :=
  vmontS .xmm1 .xmm13 .xmm12 .xmm2 .xmm4 ++ [xmov .xmm3 .xmm0, xb .psubd .xmm3 .xmm1, xb .paddd .xmm0 .xmm1]

/-- `d ← d mod q` for doublewords in `(-9q, 9q)`, with `9q` in those of
`xmm11` and temporaries `t` and `u`. For `x = d + 9q` and `k = ⌊x / 2²³⌋`,
`x - k · q` is in `[0, 2q)`. `k · q` is `2²³ k - 8191 k`, and `pmaddwd` by `q`,
whose low word is `-8191`, gives the second term. -/
def vreduceS (d t u : XReg) : List Instr :=
  [xb .paddd d .xmm11, xmov t d, .xop (.shift .psrld t 23), xmov u t, .xop (.shift .pslld u 23), xb .psubd d u,
    xb .pmaddwd t .xmm15, xb .psubd d t, xmov t d, xb .psubd t .xmm15, xb .pminud d t]

/-- The butterflies of the last layer, with results in `[0, q)`. -/
def bflyLast : List Instr := bflyS ++ vreduceS .xmm0 .xmm1 .xmm2 ++ vreduceS .xmm3 .xmm1 .xmm2

def lazyNtt : Prog isa :=
  .seq (.block ypro) (.seq (.block (yconst .xmm11 75423753))
    (.seq (ylay bflyS 128 1 4) (.seq (ylay bflyS 64 2 4) (.seq (ylay bflyS 32 4 4)
      (.seq (ylay bflyS 16 8 4) (.seq (ylay bflyS 8 16 4) (.seq (ylay4 bflyS 32 0x00 0x55 8)
        (.seq (ylay2 bflyS 64 0xA0 0xF5 16) (.seq (ylay1 bflyLast 128 yzeta8 32) (.block yepi))))))))))

end VG.Impl.MlDsa.X86_64.Arith
