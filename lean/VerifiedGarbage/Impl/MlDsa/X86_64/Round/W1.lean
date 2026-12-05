module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.Round
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Small
public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Stream
public import VerifiedGarbage.Impl.Sha3.X86_64.X4

/-!
# ML-DSA on x86-64: the encoding of `w₁`

* `highPack` (`vg_mldsa_high_pack(r = rdi, gamma2 = esi, out = rdx, len = rcx)`)
  writes `SimpleBitPack` of the `HighBits` of the coefficients of `r`.
* `useHintPack` (`vg_mldsa_use_hint_pack(h = rdi, r = rsi, gamma2 = edx,
  out = rcx, len = r8)`) writes `SimpleBitPack` of their `UseHint` with the
  hints `h`, each 0 or 1.

Both take 32 coefficients at a time, in words (`half`, 8 from each 128-bit
lane). As `256` divides `γ₂`, `f = ⌊(a + γ₂ - 1)/(2γ₂)⌋` is `⌊c M / 2¹⁶⁺ˢ⌋` for
`c = ⌊(a + γ₂ + 255)/256⌋` (`packssdw` saturates it at `2¹⁵ - 1`, which changes
nothing), and `r₀ > 0` exactly when `f K + K/2 < c` for `K = γ₂/128`
(`hintX`). Then `pmaddwd` joins pairs of fields, and pairs of pairs (`body`):
each doubleword holds the fields of four consecutive coefficients. With AVX2
(`y`), each register has two lanes; with SSE2, the same code runs for each.
The doublewords of the first lane are the even groups of four, those of the
second the odd ones (`put4`, `put6`, `put6Y`).

There is no branch on data: the functions branch once on the public `γ₂`, and
every address depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Round.W1

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_ xb xmov)
open VG.Impl.MlDsa.X86_64.Arith.Small (em wid cst)
open VG.Impl.Sha3.X86_64.X4 (vb)

/-- The multiplier `M`. -/
def wM (g : Nat) : Nat := if g = g32 then 16400 else 22550

/-- The shift `s`. -/
def wS (g : Nat) : Nat := if g = g32 then 9 else 8

/-- The width of a field. -/
def wD (g : Nat) : Nat := if g = g32 then 4 else 6

/-- 15 or 44: a mask, or `m`. -/
def wC (g : Nat) : Nat := if g = g32 then 15 else 44

/-- `v` in both words of a doubleword. -/
def two (v : Nat) : BitVec 32 := BitVec.ofNat 32 (v * 65537)

/-- The constants: `γ₂ + 255` in each doubleword, the factors that join fields, and words. -/
def csts (y u : Bool) (g : Nat) : List Instr :=
  cst y .xmm8 (BitVec.ofNat 32 (g + 255)) ++ cst y .xmm9 (two (wM g)) ++ cst y .xmm10 (two (wC g)) ++
    cst y .xmm11 (BitVec.ofNat 32 (2 ^ wD g * 65536 + 1)) ++ cst y .xmm12 (BitVec.ofNat 32 (2 ^ (2 * wD g) * 65536 + 1)) ++
    (if u then cst y .xmm14 (two (g / 128)) ++ cst y .xmm15 (two (g / 256)) else [])

/-- `r ← [m]` -/
def ld (y : Bool) (r : XReg) (m : MemOp) : List Instr :=
  bif y then [.vmovdquLoad .l256 r m] else [.movdquLoad r m]

/-- `c` of the coefficients in `xmm0` and `xmm1`. -/
def cX : List Instr :=
  [xb .paddd .xmm0 .xmm8, xb .paddd .xmm1 .xmm8, .xop (.shift .psrld .xmm0 8), .xop (.shift .psrld .xmm1 8), xb .packssdw .xmm0 .xmm1]

/-- `f` of `c`. -/
def fX (g : Nat) : List Instr := [xb .pmulhw .xmm0 .xmm9, .xop (.shift .psrlw .xmm0 (BitVec.ofNat 8 (wS g)))]

/-- `f`, plus 1 if `r₀ > 0` and less 1 if not, where the hint in `xmm2` and `xmm3` is 1. -/
def hintX (g : Nat) : List Instr :=
  [xb .packssdw .xmm2 .xmm3, xmov .xmm1 .xmm0] ++ fX g ++
    [xmov .xmm3 .xmm0, xb .pmullw .xmm3 .xmm14, xb .paddw .xmm3 .xmm15, xb .psubw .xmm3 .xmm1, .xop (.shift .psraw .xmm3 15),
      xb .pand .xmm3 .xmm2, xb .paddw .xmm3 .xmm3, xb .psubw .xmm0 .xmm2, xb .paddw .xmm0 .xmm3]

/-- `x` modulo `m`, for `-1 ≤ x ≤ m`. -/
def modX (u : Bool) (g : Nat) : List Instr :=
  if g = g32 then [xb .pand .xmm0 .xmm10]
  else (if u then [xmov .xmm1 .xmm0, .xop (.shift .psraw .xmm1 15), xb .pand .xmm1 .xmm10, xb .paddw .xmm0 .xmm1] else []) ++
    [xmov .xmm1 .xmm0, xb .psubw .xmm1 .xmm10, .xop (.shift .psraw .xmm1 15), xb .pand .xmm0 .xmm1]

/-- Eight fields from each lane, in four doublewords. -/
def halfX (u : Bool) (g : Nat) : List Instr :=
  cX ++ (if u then hintX g else fX g) ++ modX u g ++ [xb .pmaddwd .xmm0 .xmm11]

/-- The fields of the coefficients at byte `o`, and 32 further. -/
def half (y u : Bool) (g o : Nat) : List Instr :=
  ld y .xmm0 (at_ .rsi o) ++ ld y .xmm1 (at_ .rsi (o + 32)) ++
    (if u then ld y .xmm2 (at_ .rdi o) ++ ld y .xmm3 (at_ .rdi (o + 32)) else []) ++ em y (halfX u g)

/-- Sixteen fields for each lane, to the doublewords of `xmm4`. -/
def body (y u : Bool) (g o : Nat) : List Instr :=
  half y u g o ++ em y [xmov .xmm4 .xmm0] ++ half y u g (o + 64) ++ em y [xb .packssdw .xmm4 .xmm0, xb .pmaddwd .xmm4 .xmm12]

/-! ## Writing the fields -/

/-- The bytes `vpshufb` takes from a lane, and the doublewords `vpermd` takes after that. -/
def w1Tab : List (BitVec 64) :=
  [0x05040a0908020100, 0xffffffff0e0d0c06, 0x05040a0908020100, 0xffffffff0e0d0c06,
    0x0000000100000000, 0x0000000400000002, 0x0000000600000005, 0]

/-- Its name. -/
def w1TabName : String := "VG_MLDSA_W1_TBL"

/-- The constants of `put6Y`. -/
def tabs : List Instr :=
  [.leaSym .rax w1TabName, .vmovdquTbl .xmm5 (at_ .rax 0) w1TabName w1Tab, .vmovdquTbl .xmm6 (at_ .rax 32) w1TabName w1Tab]

/-- The eight doublewords of `ymm4`, 24 bits each, in order, to `[r8]`. -/
def put6Y : List Instr :=
  [.vop (.vpermq .xmm4 .xmm4 0xD8), vb .vpshufb .xmm4 .xmm4 .xmm5, .vop (.vpermd .xmm4 .xmm6 .xmm4),
    .vmovdquStore .l128 (at_ .r8 0) .xmm4, .vop (.vextracti128 .xmm4 .xmm4 1), .movqR .rax .xmm4, .store (at_ .r8 16) .rax]

/-- The eight doublewords of `ymm4`, 16 bits each, in order, to `[r8]`. -/
def put4Y : List Instr :=
  [.vop (.vextracti128 .xmm0 .xmm4 1), .vop (.vshift .pslld .l128 .xmm0 .xmm0 16), .vop (.vbin .vpor .l128 .xmm4 .xmm4 .xmm0),
    .vmovdquStore .l128 (at_ .r8 0) .xmm4]

/-- The doublewords of `xmm5` and `xmm4`, 16 bits each, in order, to `[r8]`. -/
def put4 : List Instr := [.xop (.shift .pslld .xmm4 16), xb .por .xmm4 .xmm5, .movdquStore (at_ .r8 0) .xmm4]

/-- The 12 bytes of the quadwords of `r`, 48 bits each, to `[r8]`, and `r8 ← r8 + 12`. -/
def put12 (r : XReg) : List Instr :=
  ([.movqR .r10 r, xb .punpckhqdq r r, .movqR .rax r] : List Instr) ++ Pack.packJoin 12 ++ ([.alu .add .r8 (.imm 12)] : List Instr)

/-- The doublewords of `xmm5` and `xmm4`, 24 bits each, in order, to `[r8]`, and `r8 ← r8 + 24`. -/
def put6 : List Instr :=
  [.xop (.shift .pslld .xmm5 8), xmov .xmm0 .xmm5, xb .punpckldq .xmm0 .xmm4, xb .punpckhdq .xmm5 .xmm4,
    .xop (.shift .psrlq .xmm0 8), .xop (.shift .psrlq .xmm5 8)] ++ put12 .xmm0 ++ put12 .xmm5

/-- The fields of 32 coefficients to `[r8]`, and `r8` after them. -/
def put (y : Bool) (g : Nat) : List Instr :=
  if g = g32 then (bif y then put4Y else put4) ++ ([.alu .add .r8 (.imm 16)] : List Instr)
  else bif y then put6Y ++ ([.alu .add .r8 (.imm 24)] : List Instr) else put6

/-! ## The functions -/

/-- 32 coefficients. -/
def step (y u : Bool) (g : Nat) : List Instr :=
  body y u g 0 ++ ((bif y then [] else xmov .xmm5 .xmm4 :: body y u g 16) ++ (put y g ++
    ((if u then [.alu .add .rdi (.imm 128)] else []) ++ ([.alu .add .rsi (.imm 128), .alu .sub .rcx (.imm 1)] : List Instr))))

/-- All of them, for `γ₂ = g`. -/
def all (y u : Bool) (g : Nat) : Prog isa :=
  .seq (.block (csts y u g ++ ((if y && g != g32 then tabs else []) ++ ([.mov32 .rcx (.imm 8)] : List Instr))))
    (.loop (.block (step y u g)) .ne)

/-- `γ₂` compared, and the pointers: `rdi` at the hints, `rsi` at `r` and `r8` at the output. -/
def pro (u : Bool) : List Instr :=
  bif u then gammaCmp .rdx ++ ([.mov .r8 (.reg .rcx)] : List Instr)
  else gammaCmp .rsi ++ ([.mov .rsi (.reg .rdi), .mov .r8 (.reg .rdx)] : List Instr)

def w1 (y u : Bool) : Prog isa :=
  .seq (.block (pro u)) (.seq (.ite .e (all y u g32) (all y u g88)) (.block (bif y then [.vop .vzeroupper] else [])))

/-- `vg_mldsa_high_pack`, with AVX2 if `y`. -/
def highPack (y : Bool) : Prog isa := w1 y false

/-- `vg_mldsa_use_hint_pack`, with AVX2 if `y`. -/
def useHintPack (y : Bool) : Prog isa := w1 y true

end VG.Impl.MlDsa.X86_64.Round.W1
