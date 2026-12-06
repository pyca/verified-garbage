module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Arith

/-!
# ML-DSA on PPC64LE: rounding and hints

`vg_mldsa_power2round`, `vg_mldsa_high_bits`, `vg_mldsa_low_bits`,
`vg_mldsa_norm_lt`, `vg_mldsa_make_hint` and `vg_mldsa_use_hint`, as on x86
(`Impl/MlDsa/X86/Round/Round.lean`): each is one loop over the 256
coefficients, with a pointer register at coefficient `i` of each polynomial
and a count of the coefficients left. The arithmetic is on all 64 bits, where
the values never wrap around, and there is no branch on data: a value `u` in
`(-k, k)` is brought into `[0, k)` by `fixup` (`Impl/MlKem/PPC64LE/Poly.lean`),
which adds `k` (in a register) if `u` is negative.

`Decompose` divides by `2γ₂` with a multiplication and shifts (`hbRaw`):
`f = ⌊(⌊(a + 127)/2⁷⌋ · M + 2^(S-1)) / 2^S⌋` for `(M, S)` = `(1025, 22)` if
`γ₂ = (q - 1)/32` and `(11275, 24)` if `γ₂ = (q - 1)/88`, which is
`⌊(a + γ₂ - 1)/(2γ₂)⌋` for every `a < q` (`VG.Proof.MlDsa.Round.hbF_eq`);
then `r₁ = f mod m`, for `m = (q - 1)/(2γ₂)` (16 or 44), is one conditional
subtraction of `m`, as `f ≤ m` (`hb`). `M`, `2^(S-1)` and `m` are in `r10`,
`r11` and `r12` (`hbConsts`). `γ₂` is a public argument: the functions that
take it compare it with `(q - 1)/32` once (`gSel`), and branch to one loop
for each value.

* `power2Round(t = r3, t1 = r4, t0 = r5)`: `x = a + 4095`, `t1 = x >> 13`
  and `t0 = x - (t1 << 13) - 4095` (`(x mod 2¹³) - 4095`), plus `q` if
  negative.
* `highBits(r = r3, gamma2 = r4, out = r5)`: `r₁`, a row of four
  coefficients at a time in vector registers (below).
* `lowBits(r = r3, gamma2 = r4, out = r5)`: `a - r₁ · 2γ₂`, plus `q` if
  negative, likewise.
* `normLt(f = r3, bound = r4)`: whether every coefficient `a` has
  `min(a, q - a) < bound`, likewise.
* `makeHint(z = r3, r = r4, gamma2 = r5, h = r6)`: `r₁` of `r`, stored to
  `h[i]` and loaded back, and of `r + z mod q`, xored, is nonzero
  (`(x + 63) >> 6`, as `x < 64`) exactly when the hint is 1; `r0` counts
  the 1s.
* `useHint(h = r3, r = r4, gamma2 = r5, out = r6)`: `(f + m + δ) mod m`, for
  `δ` 0 if the hint is 0 and else `2s - 1`, with `s` 1 if `f · 2γ₂ < a`
  (`r₀ > 0`) and 0 otherwise: with `z` 1 if the hint is 0 (the sign of
  `h[i] - 1`), `f + δ = f + 2s - 2sz + z - 1` (no `addi` or `subi` of
  `r0`, which reads as 0). It is in `[-1, m + 1]`, so `fixup` and then a
  conditional subtraction of `m` reduce it.
-/

@[expose] public section

namespace VG.Impl.MlDsa.PPC64LE.Round

open VG.PPC64LE
open VG.Impl.MlKem.PPC64LE (fixup)
open VG.Impl.MlDsa.PPC64LE.Arith (loadImm loadQ splatC)

/-! ## `Decompose` -/

/-- The multiplier `M`. -/
def dMul (g : Nat) : Nat := if g = 261888 then 1025 else 11275

/-- The shift `S`. -/
def dShift (g : Nat) : Nat := if g = 261888 then 22 else 24

/-- `2^(S-1)`. -/
def dAdd (g : Nat) : Nat := if g = 261888 then 2 ^ 21 else 2 ^ 23

/-- `m = (q - 1)/(2γ₂)`. -/
def dMod (g : Nat) : Nat := if g = 261888 then 16 else 44

/-- The values of `γ₂`: `(q - 1)/32` and `(q - 1)/88`. -/
def g32 : Nat := 261888
def g88 : Nat := 95232

/-- `r10 = M`, `r11 = 2^(S-1)`, `r12 = m`. -/
def hbConsts (g : Nat) : List Instr := loadImm .r10 (dMul g) ++ loadImm .r11 (dAdd g) ++ [.li .r12 (dMod g)]

/-- `d ← f` for `a = d`. -/
def hbRaw (g : Nat) (d : Reg) : List Instr :=
  [.addi d d 127, .lsr .d d d 7, .mul d d .r10, .add d d .r11, .lsr .d d d (dShift g)]

/-- `d ← r₁ = f mod m` for `a = d`, with `t` a temporary. -/
def hb (g : Nat) (d t : Reg) : List Instr := hbRaw g d ++ [.subi d d (dMod g)] ++ fixup d t .r12

/-- `r0 ← γ₂ - (q - 1)/32` for `γ₂` in `r`, through `r7`. -/
def gSel (r : Reg) : List Instr := loadImm .r7 261888 ++ [.sub .r0 r .r7]

/-! ## `power2Round` -/

def p2rBody : List Instr :=
  [.load .w .r8 .r3 0, .addi .r8 .r8 4095, .lsr .d .r9 .r8 13, .store .w .r9 .r4 0, .lsl .r10 .r9 13,
    .sub .r8 .r8 .r10, .subi .r8 .r8 4095] ++ fixup .r8 .r9 .r7 ++
  [.store .w .r8 .r5 0, .addi .r3 .r3 4, .addi .r4 .r4 4, .addi .r5 .r5 4, .subi .r6 .r6 1]

def power2Round : Prog isa :=
  .seq (.block (.li .r6 256 :: loadQ .r7)) (.loop (.block p2rBody) (.nonzero .d .r6))

/-! ## `highBits`, `lowBits` and `normLt`, four coefficients at a time

A row of four coefficients in a vector register (`lxvd2x`, which swaps its
doublewords, as does `stxvd2x`: each word is computed on its own, so the
order does not matter), the offset of the row in `r6` and the rows left in
`r7`. There is no shift of words: `x >> k` is `x` rotated left by `32 - k`
(`vrlw`), then masked to its low `32 - k` bits. Every value is below `2³²`,
and a conditional subtraction of `k` from `x < 2k` is `min(x, x - k)`
(`vminuw`), as `x - k` wraps around when `x < k`. -/

/-- The constants of `Decompose` in `v1`–`v8`: `127`, the rotation `25`
(as `-7`), `2²⁵ - 1`, `M`, `2^(S-1)`, the rotation `32 - S`, `2^(32-S) - 1`
and `m`; then `rest`. -/
def vConsts (g : Nat) (rest : List Instr) : List Instr :=
  splatC .v1 127 ++ (.vop (.splatImm true .v2 (-7)) :: (splatC .v3 (2 ^ 25 - 1) ++ (splatC .v4 (dMul g) ++
    (splatC .v5 (dAdd g) ++ (.vop (.splatImm true .v6 ((32 - dShift g : Nat) : Int)) ::
    (splatC .v7 (2 ^ (32 - dShift g) - 1) ++ (splatC .v8 (dMod g) ++ rest)))))))

/-- `x ← r₁` of `a = x` in every word, with `t` a temporary. -/
def vhb (x t : VReg) : List Instr :=
  [.vop (.add false x x .v1), .vop (.rlw x x .v2), .vop (.logic .and x x .v3), .vop (.muluwm x x .v4),
    .vop (.add false x x .v5), .vop (.rlw x x .v6), .vop (.logic .and x x .v7), .vop (.sub true t x .v8),
    .vop (.minu true x x t)]

/-- The tail of an iteration: the row stored, the offset moved on and the
count taken down. -/
def vtail (x : VReg) : List Instr := [.stxvd2x x .r5 .r6, .addi .r6 .r6 16, .subi .r7 .r7 1]

def hbBody : List Instr := [.lxvd2x .v9 .r3 .r6] ++ vhb .v9 .v10 ++ vtail .v9

def hbLoop (g : Nat) : Prog isa :=
  .seq (.block (vConsts g [.li .r6 0, .li .r7 64])) (.loop (.block hbBody) (.nonzero .d .r7))

def highBits : Prog isa := .seq (.block (gSel .r4)) (.ite (.zero .w .r0) (hbLoop g32) (hbLoop g88))

/-- `a - r₁ · 2γ₂`, plus `q` if negative: `2γ₂` in `v12` and `q` in `v13`. -/
def lbBody : List Instr :=
  [.lxvd2x .v9 .r3 .r6, .lxvd2x .v11 .r3 .r6] ++ vhb .v9 .v10 ++
    ([.vop (.muluwm .v9 .v9 .v12), .vop (.sub true .v9 .v11 .v9), .vop (.add false .v10 .v9 .v13),
      .vop (.minu true .v9 .v9 .v10)] : List Instr) ++ vtail .v9

def lbLoop (g : Nat) : Prog isa :=
  .seq (.block (vConsts g (splatC .v12 (2 * g) ++ (splatC .v13 8380417 ++ [.li .r6 0, .li .r7 64]))))
    (.loop (.block lbBody) (.nonzero .d .r7))

def lowBits : Prog isa := .seq (.block (gSel .r4)) (.ite (.zero .w .r0) (lbLoop g32) (lbLoop g88))

/-- `q` in `v1`, `min(bound, 2²⁴) - 1` in `v2` (all ones for a bound of 0)
and the accumulator `v5` zero. -/
def nlHead : List Instr :=
  splatC .v1 8380417 ++ (.mtvsrd .v2 .r4 :: .vop (.splat true .v2 .v2 1) :: (splatC .v3 (2 ^ 24) ++
    [.vop (.minu true .v2 .v2 .v3), .vop (.splatImm true .v4 1), .vop (.sub true .v2 .v2 .v4),
      .vop (.splatImm true .v5 0), .li .r6 0, .li .r7 64]))

/-- `v5 ← v5 | (b - 1 - min(a, q - a))`, whose top bit is set exactly when
`a` is out of bounds. -/
def nlBody : List Instr :=
  [.lxvd2x .v6 .r3 .r6, .vop (.sub true .v7 .v1 .v6), .vop (.minu true .v6 .v6 .v7), .vop (.sub true .v6 .v2 .v6),
    .vop (.logic .or .v5 .v5 .v6), .addi .r6 .r6 16, .subi .r7 .r7 1]

/-- The top bits of the four words of `v5`, ored, then negated. -/
def nlTail : List Instr :=
  [.vop (.sldoi .v6 .v5 .v5 8), .vop (.logic .or .v5 .v5 .v6), .mfvsrd .r3 .v5, .lsl .r4 .r3 32,
    .logic .or .r3 .r3 .r4, .lsr .d .r3 .r3 63, .li .r4 1, .logic .xor .r3 .r3 .r4]

def normLt : Prog isa :=
  .seq (.block nlHead) (.seq (.loop (.block nlBody) (.nonzero .d .r7)) (.block nlTail))

/-! ## `makeHint` and `useHint` -/

/-- `MakeHint` of `[r3]` and `[r4]` stored to `[r6]`, and counted in `r0`. -/
def mhBody (g : Nat) : List Instr :=
  [.load .w .r8 .r4 0] ++ hb g .r8 .r9 ++
  [.store .w .r8 .r6 0, .load .w .r8 .r4 0, .load .w .r9 .r3 0, .add .r8 .r8 .r9, .sub .r8 .r8 .r5] ++
    fixup .r8 .r9 .r5 ++ hb g .r8 .r9 ++
  [.load .w .r9 .r6 0, .logic .xor .r8 .r8 .r9, .addi .r8 .r8 63, .lsr .d .r8 .r8 6, .store .w .r8 .r6 0,
    .add .r0 .r0 .r8, .addi .r3 .r3 4, .addi .r4 .r4 4, .addi .r6 .r6 4, .subi .r7 .r7 1]

def mhLoop (g : Nat) : Prog isa :=
  .seq (.block (hbConsts g ++ loadQ .r5 ++ [.li .r7 256, .li .r0 0]))
    (.seq (.loop (.block (mhBody g)) (.nonzero .d .r7)) (.block [.logic .or .r3 .r0 .r0]))

def makeHint : Prog isa := .seq (.block (gSel .r5)) (.ite (.zero .w .r0) (mhLoop g32) (mhLoop g88))

/-- `UseHint` of `[r3]` and `[r4]` stored to `[r6]`. -/
def uhBody (g : Nat) : List Instr :=
  [.load .w .r8 .r4 0, .load .w .r9 .r4 0] ++ hbRaw g .r9 ++
  [.mul .r0 .r9 .r5, .sub .r0 .r0 .r8, .lsr .d .r0 .r0 63, .lsl .r0 .r0 1,
    .load .w .r8 .r3 0, .subi .r8 .r8 1, .lsr .d .r8 .r8 63,
    .add .r9 .r9 .r0, .mul .r0 .r0 .r8, .sub .r9 .r9 .r0, .add .r9 .r9 .r8, .subi .r9 .r9 1] ++
    fixup .r9 .r8 .r12 ++
  [.subi .r9 .r9 (dMod g)] ++ fixup .r9 .r8 .r12 ++
  [.store .w .r9 .r6 0, .addi .r3 .r3 4, .addi .r4 .r4 4, .addi .r6 .r6 4, .subi .r7 .r7 1]

def uhLoop (g : Nat) : Prog isa :=
  .seq (.block (hbConsts g ++ loadImm .r5 (2 * g) ++ [.li .r7 256])) (.loop (.block (uhBody g)) (.nonzero .d .r7))

def useHint : Prog isa := .seq (.block (gSel .r5)) (.ite (.zero .w .r0) (uhLoop g32) (uhLoop g88))

end VG.Impl.MlDsa.PPC64LE.Round
