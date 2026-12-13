module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Avx2

/-!
# P-384 on x86-64 with AVX2: products of four field elements of small limbs

`P384Avx2.lean`'s products for factors whose limbs are below `2^51` in size, which the signed comb's own
products are: `x`'s and `y`'s limbs are made positive by adding `NB`, the limbs of `16 p`, and split into
halves of 24 bits with no carries between them (the high half is then below `2^28`). Their columns are
added and reduced as `P384Avx2.lean`'s, and the result carried once, with `NB` for the bias, to limbs below
`2^48 + 2^14`.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384.Avx2

open VG VG.X86_64
open VG.Impl.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (vreg at_)

/-- Limb `i` of `16 p`, each `2^52 - 2^4` but for the first's `+ 2^36` and the third's `- 2^36 - 2^4`. -/
def nb (i : Nat) : Nat := if i = 0 then 2 ^ 52 - 2 ^ 4 + 2 ^ 36 else if i = 2 then 2 ^ 52 - 2 ^ 5 - 2 ^ 36 else 2 ^ 52 - 2 ^ 4

/-- The constants of `pool` and, from byte `256` on, `nb 0`, `nb 1` and `nb 2`. -/
def poolN : List K4 := pool ++ [K4.all 0, K4.all (nb 0), K4.all (nb 1), K4.all (nb 2)]

/-- Their words, and their number. -/
def kwN : List Nat := poolN.flatMap fun k => [k.w0, k.w1, k.w2, k.w3]
def knumN : Nat := kwN.foldr (fun w a => w + 2 ^ 64 * a) 0

def kNB (i : Nat) : MemOp := at_ .r10 (if i = 0 then 256 else if i = 2 then 320 else 288)

/-- `x`'s limbs plus `nb`, as halves: the low four limbs' into `ymm0`–`ymm7`, and the high four's into their slots. -/
def splitXN : List Instr :=
  (List.range 8).map (fun i => addM i i (kNB i)) ++
  (List.range 4).flatMap (fun j => let i := 7 - j; [and 12 i 15, shr 13 i 24, st (xh (2 * i - 8)) 12, st (xh (2 * i - 7)) 13]) ++
  (List.range 4).flatMap fun j => let i := 3 - j; [shr (2 * i + 1) i 24, and (2 * i) i 15]

/-- `y`'s limbs plus `nb`, as halves into their slots. -/
def splitYN : List Instr :=
  (List.range 8).flatMap fun i => [ld 10 (yh (8 + i)), addM 10 10 (kNB i), and 12 10 15, shr 13 10 24, st (yh (2 * i)) 12, st (yh (2 * i + 1)) 13]

/-- `x`'s limbs plus `nb`, as halves for a square: `x`'s high halves into their slots, and twice each half but the first. -/
def sqrSplitN : List Instr :=
  ld 15 kM24 :: (List.range 8).map (fun i => addM i i (kNB i)) ++
  (List.range 8).flatMap fun j =>
    let i := 7 - j
    let a := if i < 4 then 2 * i else 10
    let b := if i < 4 then 2 * i + 1 else 11
    [shr b i 24, and a i 15] ++
      ((if 4 ≤ i then [st (xh (2 * i - 8)) a] else []) ++ if i = 0 then [] else [shl 9 a 1, st (yh (2 * i)) 9]) ++
      ((if 4 ≤ i then [st (xh (2 * i - 7)) b] else []) ++ [shl 9 b 1, st (yh (2 * i + 1)) 9])

/-- The halves of `ymm0`–`ymm7` and of `y`. -/
def mulSplitN : List Instr := ld 15 kM24 :: splitXN ++ splitYN

/-- `ymm0`–`ymm7` carried, as `car` does, with `nb` for the bias. -/
def carN : List Instr :=
  (List.range 8).map (fun i => addM i i (kNB i)) ++ [shr 8 7 48, shl 9 8 32, add 0 0 8, sub 0 0 9, add 2 2 8, add 2 2 9, ld 15 kM48] ++
  ((List.range 7).flatMap fun j => [and (7 - j) (7 - j) 15, shr 10 (6 - j) 48, add (7 - j) (7 - j) 10]) ++ [and 0 0 15]

end VG.Impl.Fe48.X86_64.P384.Avx2

namespace VG.Impl.Fe48.X86_64.P384

open VG VG.X86_64

/-- `ymm0`–`ymm7` squared, for limbs below `2^51`. -/
def sqr4n : Prog isa := .call "vg_p384_sqr4n_avx2" (.seq (.block Avx2.sqrSplitN) (.seq Avx2.sqrT (.block Avx2.carN)))
/-- `ymm0`–`ymm7` by the second factors, for limbs below `2^51`. -/
def mul4n : Prog isa := .call "vg_p384_mul4n_avx2" (.seq (.block Avx2.mulSplitN) (.seq Avx2.mulT (.block Avx2.carN)))

end VG.Impl.Fe48.X86_64.P384
