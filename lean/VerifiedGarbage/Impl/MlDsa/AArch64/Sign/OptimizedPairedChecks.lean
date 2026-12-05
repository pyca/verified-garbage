module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedPairedHints
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Ntt
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedLow

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Sign.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call

/-- The checks `c a`, …, until one fails. -/
def seqOk (c : Nat → Prog isa) (a : Nat) : Nat → Prog isa
  | 0 => .block []
  | n+1 => .seq (c a) (ifOk (seqOk c (a+1) n))

/-- Stop at the first polynomial of `z` or of the low parts that fails, every
coefficient of which is checked. Only the hints need `ĉ`. -/
def pairedChecks (p : Params) : Prog isa :=
  .seq (.seq (.block (([.movz .x .x24 1 0] : List Instr)++setQ (sc oONES) 0))
    (.seq (.seq (callAt "proto_filter" (.block []) [(.x0,.ptr cP),(.x1,.ptr (yP p 0)),(.x2,.ptr (wP p 0)),
        (.x3,.ptr (.x25,0)),(.x4,.ptr (sc oKAP)),(.x5,.imm p.k)]) (.block and24))
      (ifOk (.seq (windowsAt cP) (seqOk (zR p) 0 p.ℓ)))))
    (ifOkElse
      (.seq (seqOk (r0R p) 0 p.k)
        (ifOkElse
          (.seq (callAt "vg_mldsa_ntt_positive" VG.Impl.MlDsa.AArch64.Optimized.Ntt.staticNtt [(.x0,.ptr cP)])
            (.seq (hintPairedVector p)
              (.seq (.block (onesOk p))
                (ifOkElse (.block (setQ (sc oCNT) 1)) (.block (kapAdd p))))))
          (.block (kapAdd p))))
      (.block (kapAdd p)))

end VG.Impl.MlDsa.AArch64.Sign.Optimized
