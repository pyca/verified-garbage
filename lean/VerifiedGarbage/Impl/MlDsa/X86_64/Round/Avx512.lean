module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.Avx2

/-!
# ML-DSA on x86-64: rounding with AVX-512

`vg_mldsa_low_bits_avx512`, `vg_mldsa_norm_lt_avx512` and
`vg_mldsa_make_hint_avx512` are the AVX2 functions (`Avx2.lean`) on sixteen
coefficients at a time, in the doublewords of `zmm` registers: in each of the
four 128-bit lanes, the EVEX.512 form (`toZ`) of the same SSE2 code on the
four doublewords of an `xmm` register, with `rcx` counting down the 16
vectors.

Each constant is set in a `ymm` register as the AVX2 code sets it, then copied
to the upper two lanes (`vshufi32x4 r, r, r, 0`, `zcopy`). `norm_lt` ANDs the
upper half of its accumulator into the lower half (`vshufi32x4` swapping the
halves, then `vpandq`) and ends as the AVX2 code does. `make_hint` adds the
hints of each doubleword into `zmm12`, and at the end adds the sixteen
doublewords of `zmm12` (two `vshufi32x4` and two `vpshufd`, each followed by
`vpaddd`) and moves the count to `rax`.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Round

open VG.X86_64
open VG.Impl.MlKem.X86_64 (xb xmov rcxLoop yconst at_)

/-! ## SSE2 code as AVX-512 code -/

/-- The EVEX.512 instruction that does to each lane what an SSE2 instruction
does, if there is one. -/
def zOf : XBinOp → Option ZBinOp
  | .paddd => some .vpaddd | .psubd => some .vpsubd | .pand => some .vpandq | .por => some .vporq
  | .pxor => some .vpxord | .pminud => some .vpminud
  | _ => none

/-- The EVEX.512 shift that does to each lane what an SSE2 shift does, if
there is one. -/
def zshOf : XShiftOp → Option ZShiftOp
  | .pslld => some .vpslld | .psrld => some .vpsrld | .psrad => some .vpsrad
  | .psllq => some .vpsllq | .psrlq => some .vpsrlq
  | _ => none

/-- A pending `movdqa d, a`, as AVX-512 code. -/
def flushZ : Option (XReg × XReg) → List Instr
  | none => []
  | some (d, a) => [.zop (.vmovdqa64 d a)]

/-- `op d, a, b` in EVEX.512 form (the SSE2 instruction on `d` if it has none). -/
def zbin (op : XBinOp) (d a b : XReg) : Instr :=
  match zOf op with
  | some z => .zop (.zbin z d a b)
  | none => .xop (.bin op d b)

/-- `op d, a, n` in EVEX.512 form (the SSE2 instruction on `d` if it has none). -/
def zshift (op : XShiftOp) (d a : XReg) (n : BitVec 8) : Instr :=
  match zshOf op with
  | some z => .zop (.vshift z d a n)
  | none => .xop (.shift op d n)

/-- One SSE2 instruction as AVX-512 code, after the pending move `p`, if
any: the new pending move and the code. As `toY` does, a move to a register
followed by an instruction on it is one three-operand instruction. -/
def stepZ (p : Option (XReg × XReg)) : Instr → Option (XReg × XReg) × List Instr
  | .xop (.bin .movdqa d a) => (some (d, a), flushZ p)
  | .xop (.bin op d b) =>
    match p with
    | some (d', a) => if (zOf op).isSome ∧ d' = d ∧ b ≠ d then (none, [zbin op d a b])
      else (none, flushZ p ++ [zbin op d d b])
    | none => (none, [zbin op d d b])
  | .xop (.shift op d n) =>
    match p with
    | some (d', a) => if (zshOf op).isSome ∧ d' = d then (none, [zshift op d a n])
      else (none, flushZ p ++ [zshift op d d n])
    | none => (none, [zshift op d d n])
  | i => (none, flushZ p ++ [i])

/-- `toZ` after the pending move `p`. -/
def toZAux : Option (XReg × XReg) → List Instr → List Instr
  | p, [] => flushZ p
  | p, i :: rest => (stepZ p i).2 ++ toZAux (stepZ p i).1 rest

/-- SSE2 code on `xmm` registers as AVX-512 code on each lane of `zmm` registers. -/
def toZ (is : List Instr) : List Instr := toZAux none is

/-- Lane 0 of `zmm r` in each of its lanes. -/
def zcopy (r : XReg) : Instr := .zop (.vshufi32x4 r r r 0)

/-! ## `vg_mldsa_low_bits_avx512` -/

/-- The constants of `hbX` and `lbX`, in each lane. -/
def zC (g : Nat) : List Instr := yC g ++ [.xmm8, .xmm9, .xmm10, .xmm15].map zcopy

/-- Sixteen coefficients of `r` (at `rdi`) to `out` (at `r10`), through `x`, the result left in `zmm d`. -/
def bitsBodyZ (x : List Instr) (d : XReg) : List Instr :=
  ([.vmovdqu32Load .xmm0 (at_ .rdi 0)] : List Instr) ++ toZ x ++
    ([.vmovdqu32Store (at_ .r10 0) d, .alu .add .rdi (.imm 64), .alu .add .r10 (.imm 64)] : List Instr)

/-- `γ₂` compared, the output pointer to `r10`, and the loop of `γ₂`, `x g` leaving its result in `zmm d`. -/
def bitsZ (x : Nat → List Instr) (d : XReg) : Prog isa :=
  .seq (.block (gammaCmp .rsi ++ ([.mov .r10 (.reg .rdx)] : List Instr)))
    (.seq (.ite .e (.seq (.block (zC g32)) (rcxLoop 16 (bitsBodyZ (x g32) d)))
      (.seq (.block (zC g88)) (rcxLoop 16 (bitsBodyZ (x g88) d)))) (.block [.vop .vzeroupper]))

def lowBitsAvx512 : Prog isa := bitsZ lbX .xmm3

/-! ## `vg_mldsa_norm_lt_avx512` -/

def nlBodyZ : List Instr := ([.vmovdqu32Load .xmm0 (at_ .rdi 0)] : List Instr) ++ toZ nlX ++ ([.alu .add .rdi (.imm 64)] : List Instr)

/-- `b`, `q - b` and all ones in each lane of `zmm8`, `zmm9` and `zmm10`. -/
def nlConstsZ : List Instr := nlConsts ++ [.xmm8, .xmm9, .xmm10].map zcopy

/-- The upper half of `zmm10` ANDed into its lower half (through `zmm1`). -/
def nlFold : List Instr := [.zop (.vshufi32x4 .xmm1 .xmm10 .xmm10 0x4E), .zop (.zbin .vpandq .xmm10 .xmm10 .xmm1)]

def normLtAvx512 : Prog isa :=
  .seq nlPro (.seq (.block nlConstsZ) (.seq (rcxLoop 16 nlBodyZ) (.block (nlFold ++ nlEnd))))

/-! ## `vg_mldsa_make_hint_avx512` -/

/-- `xmm0 ← the hints` of `r` in `xmm0` and `z` in `xmm5`, added to `xmm12`, with `63` in `xmm11`. -/
def mhXZ (g : Nat) : List Instr :=
  [xmov .xmm4 .xmm0] ++ hbX g ++ mhMid ++ hbX g ++
    [xb .pxor .xmm0 .xmm3, xb .paddd .xmm0 .xmm11, .xop (.shift .psrld .xmm0 6), xb .paddd .xmm12 .xmm0]

/-- Sixteen coefficients of `r` (at `rsi`) and `z` (at `rdi`) to the hints at `r10`, added to `zmm12`. -/
def mhBodyZ (g : Nat) : List Instr :=
  ([.vmovdqu32Load .xmm0 (at_ .rsi 0), .vmovdqu32Load .xmm5 (at_ .rdi 0)] : List Instr) ++ toZ (mhXZ g) ++
    ([.vmovdqu32Store (at_ .r10 0) .xmm0, .alu .add .rdi (.imm 64), .alu .add .rsi (.imm 64),
      .alu .add .r10 (.imm 64)] : List Instr)

/-- The constants, `zmm12 ← 0`, and the loop. -/
def mhZ (g : Nat) : Prog isa :=
  .seq (.block (zC g ++ yconst .xmm11 63 ++ ([zcopy .xmm11, .zop (.zbin .vpxord .xmm12 .xmm12 .xmm12)] : List Instr)))
    (rcxLoop 16 (mhBodyZ g))

/-- `rax ←` the sum of the doublewords of `zmm12` (through `zmm1`). -/
def mhSum : List Instr :=
  [.zop (.vshufi32x4 .xmm1 .xmm12 .xmm12 0x4E), .zop (.zbin .vpaddd .xmm12 .xmm12 .xmm1),
    .zop (.vshufi32x4 .xmm1 .xmm12 .xmm12 0xB1), .zop (.zbin .vpaddd .xmm12 .xmm12 .xmm1),
    .zop (.vpshufd .xmm1 .xmm12 0x4E), .zop (.zbin .vpaddd .xmm12 .xmm12 .xmm1),
    .zop (.vpshufd .xmm1 .xmm12 0xB1), .zop (.zbin .vpaddd .xmm12 .xmm12 .xmm1),
    .movqR .rax .xmm12, .mov32 .rax (.reg .rax)]

def makeHintAvx512 : Prog isa :=
  .seq (.block (gammaCmp .rdx ++ ([.mov .r10 (.reg .rcx)] : List Instr)))
    (.seq (.ite .e (mhZ g32) (mhZ g88)) (.block (mhSum ++ [.vop .vzeroupper])))

end VG.Impl.MlDsa.X86_64.Round
