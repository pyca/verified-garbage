module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Mul8n

/-!
# P-384 on x86-64 with AVX512_IFMA: `[k]G` by the signed comb of four rounds

`[k]G` for a secret `k`, in vectors (`P384.lean`), from Hamburg's signed comb's
table (`VG_P384_HCOMB64`: 16 combs of 6 teeth 4 bits apart, 32 entries each,
plain) for `B = k + (2^384 - 1 - n) / 2`. The halves of the `zmm` registers
are two accumulators: the first adds the digits of round 2 and the second
those of round 3 (a pass), each is quadrupled, and they add those of rounds 0
and 1 (a second pass, by the same loop); the sum is the first and twice the
second.

The products are `mul8n`'s (`P384Mul8n.lean`), whose operands are not carried.
An addition is `Comb.lean`'s, but that the entry it adds is in slot `SN`,
where the next step's is written while it runs (`step`). A quadrupling is two
doublings of `a = -3`, `M = 3 (X - ZZ) (X + ZZ)`, in six levels of products
(`quad1`–`quad7`), with the products `ZZ x` and `ZZZ y` of the first addition
after it.

## The working space

The slots of the accumulators' elements are from `W4` (`SE`, `SA`, `SB`, `ST`
as in `Pts.lean`, then `SN` and the quadrupling's `TQ`); the bits of `B` at
`TB4`; the two entries selected at `EN4` and `EN24`, and their signs at `SG4`;
`K`'s rows at `r10 + KR` (`P384Mul8n.lean`); the pass at `PASS`; and the
element one at `ONE`.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384.HComb4

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.Comb
open VG.Impl.Fe48.X86_64.P384 (mul8nZ)

def W4 : Nat := 4096
def SN : Nat := 4
def TQ : Nat := 5
def TB4 : Nat := 2240
def EN24 : Nat := 3008
def EN4 : Nat := 3136
def SG4 : Nat := 3696
def PASS : Nat := 7936
def ONE : Nat := 8112

/-- A call of `mul8n`. -/
def mul8n : Prog isa := .call "vg_p384_mul8_ifma" (.block mul8nZ)

/-- The masks of the lanes 0, 1, 2, 3, and 2 and 3, in registers 31 down to 27. -/
def masks : List Instr := [ms true 31 1, ms true 30 2, ms true 29 4, ms true 28 8, ms true 27 12]

abbrev ldq (d f i : Nat) : Instr := ld true 8 W4 d f i
abbrev stq (f i r : Nat) : Instr := st true 8 W4 f i r
abbrev pmq (d a i0 i1 i2 i3 : Nat) : Instr := pm true d a i0 i1 i2 i3
abbrev bdq (d a m : Nat) : Instr := bd true d a m
abbrev adq (d a b : Nat) : Instr := ad true d a b
abbrev suq (d a b : Nat) : Instr := su true d a b
abbrev mvq (d a : Nat) : Instr := mv true d a

/-! ## The addition -/

/-- `Comb.madd1`, with the entry from slot `SN`. -/
def madd1N : List Instr := limbs 8 [ms true 29 12] fun i => let t := (16 + ·)
  [ldq i SA i, ldq (t 0) SB i, ldq (8 + i) SN i, bdq i (t 0) 29, bdq (8 + i) (t 0) 29]

/-- The first products into slot `SE`. -/
def stSE : List Instr := (List.range 8).map fun i => stq SE i i

/-- `Comb.madd2`, with the first products from slot `SE`. -/
def madd2L : List Instr := limbs 8 [ms true 31 1, ms true 30 8] fun i => let t := (16 + ·)
  [ldq i SE i, pmq (8 + i) i 3 3 3 3, ldq (t 0) SA i, pmq (t 0) (t 0) 0 0 3 0, ldq (t 1) SB i, bdq (t 0) (t 1) 30, bdq (t 0) i 31, mvq i (t 0)]

/-- The pair of entries selected, `(x, y)` from `EN4` and from `EN24`, as limbs into lanes 0 and 1 of slot `SN`'s halves (and `x` into lanes 2
and 3), each `y` negated where its sign at `SG4` (lanes 1 and 5) is all ones. -/
def pairLimb (i : Nat) : List Instr :=
  let o := if i = 7 then 40 else 6 * i
  [.evBroadcastLoad (v i) (at_ .rdi (EN4 + o)), .evBroadcastLoad (v 16) (at_ .rdi (EN24 + o)), .e5op (.vinserti64x4 (v i) (v i) (v 16) 1),
    .evBroadcastLoad (v 17) (at_ .rdi (EN4 + 48 + o)), .evBroadcastLoad (v 18) (at_ .rdi (EN24 + 48 + o)),
    .e5op (.vinserti64x4 (v 17) (v 17) (v 18) 1), bdq i 17 29] ++
  (if i = 7 then [.e5op (.shift .vpsrlq (v 7) (v 7) 16)] else [.zbcst .vpandq (xr i) (xr i) (at_ .r10 96)]) ++
  [.e5op (.bin .vpxorq (v i) (v i) (v 30)), .e5op (.bin .vpsubq (v i) (v i) (v 30)), stq SN i i]

def pairC : List Instr := [.e5Load (v 30) (at_ .rdi SG4), ms true 29 2] ++ (List.range 8).flatMap pairLimb

/-! ## The quadrupling

Of `[ZZ, ZZZ, Y, X]` in slot `SA`, and the entry `(x, y)` in lanes 0 and 1 of slot `SE`. The first doubling's `V = 4 Y²`,
`W = 2 Y V`, `S = X V`, `M = 3 (X² - ZZ²)`: `X₁ = M² - 2 S`, `Y₁ = M (S - X₁) - W Y`, `ZZ₁ = ZZ V`, `ZZZ₁ = ZZZ W`. -/

/-- `[4 Y², X² - ZZ², ZZ x, ZZZ y]`'s factors. -/
def quad1 : List Instr := limbs 8 (masks) fun i =>
  [ldq 16 SA i, adq 17 16 16, pmq 17 17 2 2 2 2, pmq 18 16 3 3 3 3, pmq 19 16 0 0 0 0, suq 20 18 19, adq 21 18 19, pmq i 16 0 0 0 1,
    bdq i 17 31, bdq i 20 30, ldq 22 SE i, pmq (8 + i) 22 0 0 0 1, bdq (8 + i) 17 31, bdq (8 + i) 21 30]

/-- The first products into slot `ST`. -/
def stST : List Instr := (List.range 8).map fun i => stq ST i i

/-- After `[V, X² - ZZ², ZZ x, ZZZ y]` in slot `ST`: `[W, S, ZZ₁, M²]`'s factors. -/
def quad2 : List Instr := limbs 8 (masks) fun i =>
  [ldq i ST i, pmq 16 i 1 1 1 1, adq 17 16 16, adq 16 17 16, pmq (8 + i) i 0 0 0 0, ldq 18 SA i, adq 19 18 18, pmq 19 19 2 2 2 2,
    pmq i 18 3 3 0 0, bdq i 19 31, bdq i 16 28, bdq (8 + i) 16 28]

/-- After `[W, S, ZZ₁, M²]`: `[ZZZ₁, W Y, M (S - X₁), X₁² - ZZ₁²]`'s factors, with `X₁` in slot `SE`. -/
def quad3 : List Instr := limbs 8 (masks) fun i =>
  [stq SB i i, pmq 16 i 1 1 1 1, pmq 17 i 3 3 3 3, adq 18 16 16, suq 18 17 18, suq 16 16 18, pmq 19 i 2 2 2 2, suq 20 18 19, adq 19 18 19,
    stq SE i 18, pmq i i 0 0 0 0, ldq 21 ST i, pmq 21 21 1 1 1 1, adq 22 21 21, adq 21 22 21, bdq i 21 29, bdq i 20 28, ldq 22 SA i,
    pmq (8 + i) 22 1 2 2 2, bdq (8 + i) 16 29, bdq (8 + i) 19 28]

/-- After `[ZZZ₁, W Y, M (S - X₁), X₁² - ZZ₁²]`, kept in slot `TQ`: the second doubling's `[V', M'², V ZZ x, W ZZZ y]`'s factors, with
`[_, _, 2 Y₁, M']` in slot `ST`. -/
def quad4 : List Instr := limbs 8 (masks) fun i =>
  [stq TQ i i, pmq 16 i 2 2 2 2, pmq 17 i 1 1 1 1, suq 16 16 17, adq 17 16 16, pmq 18 i 3 3 3 3, adq 19 18 18, adq 18 19 18, ldq 19 ST i,
    ldq 20 SB i, mvq i 17, bdq i 18 30, pmq 21 19 0 0 0 0, bdq i 21 29, pmq 21 20 0 0 0 0, bdq i 21 28, mvq (8 + i) 17, bdq (8 + i) 18 30,
    bdq (8 + i) 19 27, mvq 21 17, bdq 21 18 30, bdq 21 16 29, stq ST i 21]

/-- After `[V', M'², V ZZ x, W ZZZ y]`, kept in slot `SA`: `[W', S', ZZ₂, ZZ₂ x]`'s factors. -/
def quad5 : List Instr := limbs 8 (masks) fun i =>
  [stq SA i i, pmq (8 + i) i 0 0 0 0, ldq 16 SE i, ldq 17 ST i, pmq 17 17 0 0 0 0, ldq 18 SB i, pmq 18 18 2 2 2 2, pmq 19 i 2 2 2 2,
    mvq i 16, bdq i 17 31, bdq i 18 29, bdq i 19 28]

/-- After `[W', S', ZZ₂, ZZ₂ x]`: `[ZZZ₂, W' Y₁, M' (S' - X₂), ZZZ₂ y]`'s factors, with `X₂` in slot `SE`. -/
def quad6 : List Instr := limbs 8 (masks) fun i =>
  [stq SB i i, pmq 16 i 0 0 0 0, pmq 17 i 1 1 1 1, ldq 18 SA i, pmq 19 18 1 1 1 1, adq 20 17 17, suq 20 19 20, suq 17 17 20,
    stq SE i 20, ldq 21 ST i, mvq i 16, pmq 22 21 1 1 1 1, bdq i 22 29, ldq 22 TQ i, pmq (8 + i) 22 0 0 0 0, pmq 22 21 2 2 2 2,
    bdq (8 + i) 22 30, bdq (8 + i) 17 29, pmq 22 18 3 3 3 3, bdq (8 + i) 22 28]

/-- After `[ZZZ₂, W' Y₁, M' (S' - X₂), ZZZ₂ y]`: the accumulator `[ZZ₂, ZZZ₂, Y₂, X₂]` in slot `SA`, and `[_, _, R, P]` for the entry
in slot `SB`. -/
def quad7 : List Instr := limbs 8 (masks) fun i =>
  [pmq 16 i 2 2 2 2, pmq 17 i 1 1 1 1, suq 16 16 17, ldq 18 SB i, ldq 19 SE i, pmq 20 18 2 2 2 2, pmq 21 i 0 0 0 0, bdq 20 21 30,
    bdq 20 16 29, bdq 20 19 28, stq SA i 20, pmq 21 i 3 3 3 3, suq 21 21 16, pmq 22 18 3 3 3 3, suq 22 22 19, bdq 21 22 28, stq SB i 21]

/-- An addition to its first products, and their copy into slot `SE`. -/
def stepA : Prog isa := .seq (.block madd1N) (.seq mul8n (.block stSE))

/-- The rest of the addition. -/
def stepB : Prog isa := .seq (.block madd2L) <| .seq mul8n <| .seq (.block (madd3 8 W4 true)) <| .seq mul8n (.block (madd4 8 W4 true))

/-- The quadrupling to its first products, and their copy. -/
def quadA : Prog isa := .seq (.block quad1) (.seq mul8n (.block stST))

/-- The rest of the quadrupling. -/
def quadB : Prog isa :=
  .seq (.block quad2) <| .seq mul8n <| .seq (.block quad3) <| .seq mul8n <| .seq (.block quad4) <| .seq mul8n <| .seq (.block quad5) <|
  .seq mul8n <| .seq (.block quad6) <| .seq mul8n (.block quad7)

end VG.Impl.Fe48.X86_64.P384.HComb4
