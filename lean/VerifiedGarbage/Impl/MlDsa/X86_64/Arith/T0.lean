module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.WindowsZ

/-!
# ML-DSA on x86-64: the hints of signing, without the NTT

`hintT0` (`vg_mldsa_hint_t0(v = rdi, w = rsi, tau = rdx, gamma2 = rcx, low = r8,
u = r9)`) computes the products `c · t₀` of a challenge `c` and a polynomial
`t₀`, packed at `v`, as sums of windows (`Small`), and from them the hints.

The table (`table`), from byte `oE` of the memory at `w`, whose first 244 bytes
are the offsets of the windows, holds as halfwords the packed coefficients
`y = 4096 - t₀` in `[0, 8192)`, `8192 - y`, and `y` again. So the
coefficients of `∓Xⁱ · t₀`, each plus 4096, are 256 consecutive halfwords, and the
sum `x` of the `τ` windows is `4096 τ + c · t₀`. At most seven are added in
halfwords at a time, before the sums of the even and of the odd halfwords go to
doublewords. The even ones are kept with `65536` times the odd ones added, so that
nothing is masked (`fl`), until the end (`split`).

For `u = w - c s₂` and `low`, its `LowBits` as a residue modulo `q`, a coefficient's
hint is 1 when `low + c t₀` leaves `[-γ₂, γ₂]`, or is `-γ₂` and `HighBits u` is
not 0, that is, `u ≠ low`. `check` writes the hints over `low`, adds them up (`xmm15`),
and has the sign of a doubleword of `xmm14` say that a product is not in
`(-γ₂, γ₂)`. Every comparison is the sign of a difference.

`rax` is the number of hints that are 1, and in its upper half 1 if all products are in
`(-γ₂, γ₂)`, or 0.

The code is the same on the registers of SSE2, AVX2 and AVX-512 (`Vec`), but for the
instructions that move 128-bit lanes.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Arith.T0

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_ xb xmov toY)
open VG.Impl.MlDsa.X86_64.Arith.Small (rA rE rO zer cst stV)
open VG.Impl.MlDsa.X86_64.Arith.WindowsZ (zb)

/-- The vector registers of the code. -/
inductive Vec | sse | avx2 | avx512
  deriving DecidableEq

/-- The 128-bit lanes of a register. -/
def Vec.ln : Vec → Nat | .sse => 1 | .avx2 => 2 | .avx512 => 4
/-- The bytes of a register. -/
def Vec.wid (v : Vec) : Nat := 16 * v.ln

/-! ## Instructions -/

/-- `vshufi32x4 d, a, b, n`. -/
def zsh (d a b : XReg) (n : BitVec 8) : Instr := .zop (.vshufi32x4 d a b n)

/-- `op d, a` on `zmm` registers. -/
def zop : XBinOp → Option ZBinOp
  | .pxor => some .vpxord | .pand => some .vpandq | .por => some .vporq | .paddd => some .vpaddd | .psubd => some .vpsubd
  | .paddw => some .vpaddw | .psubw => some .vpsubw | .punpckldq => some .vpunpckldq | .punpckhdq => some .vpunpckhdq
  | _ => none
@[inherit_doc zop] def zsop : XShiftOp → Option ZShiftOp
  | .psrld => some .vpsrld | .pslld => some .vpslld | .psrad => some .vpsrad | _ => none

/-- One SSE2 instruction as AVX-512 code on each lane. -/
def toZ1 : Instr → Instr
  | .xop (.bin .movdqa d a) => .zop (.vmovdqa64 d a)
  | .xop (.bin op d a) => match zop op with
    | some o => .zop (.zbin o d d a)
    | none => .xop (.bin op d a)
  | .xop (.shift op d n) => match zsop op with
    | some o => .zop (.vshift o d d n)
    | none => .xop (.shift op d n)
  | i => i

/-- SSE2 code on registers as code on each lane. -/
def em (v : Vec) (is : List Instr) : List Instr := match v with
  | .sse => is
  | .avx2 => toY is
  | .avx512 => is.map toZ1

/-- `d ← [m]` -/
def ld (v : Vec) (d : XReg) (m : MemOp) : List Instr := match v with
  | .sse => [.movdquLoad d m]
  | .avx2 => [.vmovdquLoad .l256 d m]
  | .avx512 => [.vmovdqu32Load d m]

/-- `[m] ← r` -/
def st (v : Vec) (m : MemOp) (r : XReg) : List Instr := match v with
  | .sse => [.movdquStore m r]
  | .avx2 => [.vmovdquStore .l256 m r]
  | .avx512 => [.vmovdqu32Store m r]

/-- `eax` in every doubleword of `r`. -/
def bc (v : Vec) (r : XReg) : List Instr := match v with
  | .sse => [.xop (.movq r .rax), .xop (.pshufd r r 0)]
  | .avx2 => [.vop (.vmovq r .rax), .vop (.vpbroadcastd .l256 r r)]
  | .avx512 => [.vop (.vmovq r .rax), .zop (.vpbroadcastq r r), .zop (.vpshufd r r 0)]

/-! ## The table -/

/-- The offset of the table from the windows' offsets. -/
def oE : Nat := 1376
/-- The offset of constant `k`. -/
def oK (k : Nat) : Nat := oE + 1536 + 64 * k

/-- Four 13-bit fields from byte `o` in each quadword of `d`. -/
def ld8 (y : Bool) (d t : XReg) (o : Nat) : List Instr :=
  bif y then [.mov .rax (.mem (at_ .rdi o)), .vop (.vmovq d .rax), .mov .rax (.mem (at_ .rdi (o + 5))), .shift .shr .rax 12,
    .vop (.vmovq t .rax), .vop (.vbin .vpunpcklqdq .l128 d d t)]
  else [.mov .rax (.mem (at_ .rdi o)), .xop (.movq d .rax), .mov .rax (.mem (at_ .rdi (o + 5))), .shift .shr .rax 12,
    .xop (.movq t .rax), xb .punpcklqdq d t]

/-- The upper half of the fields of each part of `xmm0` moved up by `n`. -/
def spr (n : Nat) (m m' : XReg) : List Instr :=
  [xmov .xmm1 .xmm0, .xop (.shift .psllq .xmm1 (BitVec.ofNat 8 n)), xb .pand .xmm0 m, xb .pand .xmm1 m', xb .por .xmm0 .xmm1]

/-- `v` in every quadword of `r`. -/
def cq (y : Bool) (r : XReg) (v : BitVec 64) : List Instr :=
  [.movImm64 .rax v] ++ (bif y then [.vop (.vmovq r .rax), .vop (.vpbroadcastq .l256 r r)] else [.xop (.movq r .rax), .xop (.pshufd r r 0x44)])

/-- The table of the polynomial at `rdi`, eight coefficients in each lane at a time. -/
def table (y : Bool) : Prog isa :=
  .seq (.block (cq y .xmm4 0x03ffffff ++ cq y .xmm5 0x03ffffff00000000 ++ cq y .xmm6 0x00001fff00001fff ++ cq y .xmm7 0x1fff00001fff0000 ++
      cst y .xmm8 0x20002000 ++ [.lea .r11 (at_ .rsi oE), .mov32 .r10 (.imm (BitVec.ofNat 32 (512 / Small.wid y)))]))
    (.loop (.block (
      ld8 y .xmm0 .xmm1 0 ++ (bif y then ld8 y .xmm2 .xmm1 13 ++ ([.vop (.vinserti128 .xmm0 .xmm0 .xmm2 1)] : List Instr) else []) ++
      Small.em y (spr 6 .xmm4 .xmm5 ++ spr 3 .xmm6 .xmm7 ++ [xmov .xmm2 .xmm8, xb .psubw .xmm2 .xmm0]) ++
      stV y (at_ .r11 0) .xmm0 ++ stV y (at_ .r11 512) .xmm2 ++ stV y (at_ .r11 1024) .xmm0 ++
      ([.alu .add .rdi (.imm (BitVec.ofNat 32 (13 * Small.wid y / 16))), .alu .add .r11 (.imm (BitVec.ofNat 32 (Small.wid y))),
        .alu .sub .r10 (.imm 1)] : List Instr))) .ne)

/-! ## The sums -/

/-- A window added to the sums of halfwords. -/
def win (v : Vec) : Prog isa :=
  .seq (.block [.mov32 .rax (.mem (at_ .rsi 0)), .alu .add .rsi (.imm 4), .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rdx)])
    (.block ((List.range 4).flatMap (fun k => ld v .xmm13 (at_ .rax (v.wid * k)) ++ em v [xb .paddw (rA k) .xmm13]) ++
      ([.alu .sub .r11 (.imm 1)] : List Instr)))

/-- The sums of halfwords of `rA k` added to those of doublewords: `rO k` has the odd ones, and `rE k`
the even ones and `65536` times the odd ones. -/
def fl (k : Nat) : List Instr :=
  [xb .paddd (rE k) (rA k), .xop (.shift .psrld (rA k) 16), xb .paddd (rO k) (rA k)]

/-- `r11 = min 7 r10` windows next, of the `r10` left. -/
def count (v : Vec) : Prog isa :=
  .seq (.block (em v (zer [.xmm0, .xmm1, .xmm2, .xmm3]) ++ ([.mov32 .r11 (.imm 7), .alu .cmp .r10 (.imm 7)] : List Instr)))
    (.seq (.ite .b (.block [.mov .r11 (.reg .r10)]) (.block [])) (.block [.alu .sub .r10 (.reg .r11)]))

/-- At most seven windows of the `r10` left. -/
def group (v : Vec) : Prog isa :=
  .seq (count v) (.seq (.loop (win v) .ne)
    (.block ((List.range 4).flatMap (fun k => em v (fl k)) ++ ([.alu .test .r10 (.reg .r10)] : List Instr))))

/-! ## The hints -/

/-- The doublewords of the sums `k`, in order in each lane. -/
def spread (k : Nat) : List Instr :=
  [xmov .xmm1 (rO k), .xop (.shift .pslld .xmm1 16), xb .psubd (rE k) .xmm1, xmov .xmm0 (rE k), xb .punpckldq .xmm0 (rO k),
    xb .punpckhdq (rE k) (rO k)]

/-- The lanes put in order: consecutive sums in `rE k` and then `rO k`. -/
def order (v : Vec) (k : Nat) : List Instr := match v with
  | .sse => [xmov (rO k) (rE k), xmov (rE k) .xmm0]
  | .avx2 => [.vop (.vperm2i128 (rO k) .xmm0 (rE k) 0x31), .vop (.vperm2i128 (rE k) .xmm0 (rE k) 0x20)]
  | .avx512 => [zsh (rO k) .xmm0 (rE k) 0xEE, zsh (rE k) .xmm0 (rE k) 0x44, zsh (rO k) (rO k) (rO k) 0xD8, zsh (rE k) (rE k) (rE k) 0xD8]

/-- The register of the `j`th sums of the pass. -/
def rD (j : Nat) : XReg := if j % 2 = 0 then rE (j / 2) else rO (j / 2)

/-- `xmm0`, `low` as a signed number, plus the product, of the sum `d`, and 1 in `xmm1` where `u = low`. -/
def chk1 (d : XReg) : List Instr :=
  [xb .pxor .xmm1 .xmm0, xb .psubd .xmm1 .xmm12, .xop (.shift .psrld .xmm1 31),
    xb .psubd .xmm2 .xmm0, .xop (.shift .psrad .xmm2 31), xb .pand .xmm2 .xmm3, xb .psubd .xmm0 .xmm2, xb .paddd .xmm0 d]

/-- The hints, and added to `xmm15`. -/
def chk2 : List Instr :=
  [xb .psubd .xmm3 .xmm0, xb .paddd .xmm0 .xmm1, xb .psubd .xmm0 .xmm2, xb .por .xmm0 .xmm3, .xop (.shift .psrld .xmm0 31),
    xb .paddd .xmm15 .xmm0]

/-- Whether the product is not in `(-γ₂, γ₂)`, to the sign of `xmm14`. -/
def chk3 (d : XReg) : List Instr :=
  [xb .psubd .xmm1 d, xb .psubd d .xmm2, xb .por .xmm14 .xmm1, xb .por .xmm14 d]

/-- The hints of the `j`th sums of the pass, `d`. -/
def check (v : Vec) (d : XReg) (j : Nat) : List Instr :=
  let o := v.wid * j
  ld v .xmm0 (at_ .r8 o) ++ ld v .xmm1 (at_ .r9 o) ++ ld v .xmm2 (at_ .rsi (oK 3)) ++ ld v .xmm3 (at_ .rsi (oK 4)) ++ em v (chk1 d) ++
    ld v .xmm3 (at_ .rsi (oK 0)) ++ ld v .xmm2 (at_ .rsi (oK 1)) ++ em v chk2 ++
    ld v .xmm1 (at_ .rsi (oK 2)) ++ em v (chk3 d) ++ st v (at_ .r8 o) .xmm0

/-- `32 ln` coefficients. -/
def pass (v : Vec) : Prog isa :=
  .seq (.block (em v (zer [.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11]) ++ ([.mov .r10 (.reg .rdi)] : List Instr)))
    (.seq (.loop (group v) .ne) (.block (([.mov .rax (.reg .rdi), .shift .shl .rax 2, .alu .sub .rsi (.reg .rax)] : List Instr) ++
      ((List.range 4).flatMap (fun k => em v (spread k) ++ order v k) ++ ((List.range 8).flatMap (fun j => check v (rD j) j) ++
      ([.alu .add .r8 (.imm (BitVec.ofNat 32 (8 * v.wid))), .alu .add .r9 (.imm (BitVec.ofNat 32 (8 * v.wid))),
        .alu .add .rdx (.imm (BitVec.ofNat 32 (4 * v.wid))), .alu .sub .rcx (.imm 1)] : List Instr))))))

/-- `eax` in every doubleword of constant `k`. -/
def putK (v : Vec) (k : Nat) : List Instr := bc v .xmm0 ++ st v (at_ .rsi (oK k)) .xmm0

/-- The constants `4096 τ + γ₂`, `4096 τ + γ₂ - 1`, `4096 τ - γ₂ + 1`, `(q - 1) / 2` and `q`, 1 in `xmm12`, and no hints. -/
def consts (v : Vec) : List Instr :=
  ([.mov .rdi (.reg .rdx), .mov .r10 (.reg .rdi), .shift .shl .r10 12, .mov .rax (.reg .r10), .alu .add .rax (.reg .rcx)] : List Instr) ++ putK v 0 ++
    ([.alu .sub .rax (.imm 1)] : List Instr) ++ putK v 2 ++
    ([.mov .rax (.reg .r10), .alu .sub .rax (.reg .rcx), .alu .add .rax (.imm 1)] : List Instr) ++ putK v 1 ++
    ([.mov32 .rax (.imm 4190208)] : List Instr) ++ putK v 3 ++ ([.mov32 .rax (.imm 8380417)] : List Instr) ++ putK v 4 ++
    ([.mov32 .rax (.imm 1)] : List Instr) ++ bc v .xmm12 ++ em v (zer [.xmm14, .xmm15]) ++
    ([.lea .rdx (at_ .rsi oE), .mov32 .rcx (.imm (BitVec.ofNat 32 (128 / v.wid)))] : List Instr)

/-- The lanes of `xmm14` and of `xmm15` in one each. -/
def fold (v : Vec) : List Instr := match v with
  | .sse => []
  | .avx2 => fold2
  | .avx512 => [zsh .xmm0 .xmm14 .xmm14 0x4E, zb .vporq .xmm14 .xmm14 .xmm0, zsh .xmm0 .xmm15 .xmm15 0x4E, zb .vpaddd .xmm15 .xmm15 .xmm0] ++ fold2
where fold2 := [.vop (.vextracti128 .xmm0 .xmm14 1), .vop (.vbin .vpor .l128 .xmm14 .xmm14 .xmm0), .vop (.vextracti128 .xmm0 .xmm15 1),
    .vop (.vbin .vpaddd .l128 .xmm15 .xmm15 .xmm0), .vop .vzeroupper]

/-- The result. -/
def finish : List Instr :=
  [.xop (.pshufd .xmm0 .xmm14 0xEE), xb .por .xmm14 .xmm0, .xop (.pshufd .xmm0 .xmm15 0xEE), xb .paddd .xmm15 .xmm0,
    .movqR .rax .xmm15, .mov .rdx (.reg .rax), .shift .shr .rdx 32, .alu32 .add .rax (.reg .rdx),
    .movqR .rdx .xmm14, .mov .rcx (.reg .rdx), .shift .shr .rcx 32, .alu32 .or .rdx (.reg .rcx), .shift32 .shr .rdx 31,
    .alu32 .xor .rdx (.imm 1), .shift .shl .rdx 32, .alu .or .rax (.reg .rdx)]

/-- `vg_mldsa_hint_t0` -/
def hintT0 (v : Vec) : Prog isa :=
  .seq (table (v != .sse)) (.seq (.block (consts v)) (.seq (.loop (pass v) .ne) (.block (fold v ++ finish))))

end VG.Impl.MlDsa.X86_64.Arith.T0
