module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Window
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Plane

/-!
# P-384 on x86-64 with AVX512_IFMA: the run-time comb's constants and entry

What the comb's vector phases find in the working space before they run, written by scalar code: the biases (`B`, each
limb in `[7U, 8U]`, at place 52; `B1`, each limb in `[U, 2U]`, at place 142; both zero modulo `p`), 1 in every lane of
place 150, `2^-384` and 1 in lanes 2 and 3 of the entry's place 68 (`cLo`, `cHi`), the point's Montgomery words as limbs
of 48 bits in lanes 0 and 1 of place 68 (`entryP`), and, for the chain's end, `3 b`, 3 and `2^384` modulo `p` in lanes
0 to 2 of place 160 (`cExit`). A place `q` from 32 on is the working space's 256 bytes from `32 (q - 32)`, limb `j` of
lane `k` the word at `32 j + 8 k` of them.

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384Ecdh

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64

/-- Limb `j` of 48 bits of `x`. -/
def limb48 (x j : Nat) : Nat := (x >>> (48 * j)) % 2 ^ 48

/-- The number whose word `i` is `f i`, for `i < n`. -/
def wordsNum (f : Nat → Nat) (n : Nat) : Nat := (List.range n).foldr (fun i a => f i + 2 ^ 64 * a) 0

/-- The second bias's limbs: `2^49` each, less what makes their number zero modulo `p`. -/
def biasW1 : List Nat := [2 ^ 49 + 2 ^ 33 - 2, 2 ^ 49 - 2, 2 ^ 49 - 2 ^ 33 - 4, 2 ^ 49 - 2, 2 ^ 49 - 2, 2 ^ 49 - 2, 2 ^ 49 - 2,
  2 ^ 49 - 2]

/-- `2^384` modulo `p`. -/
def rModP : Nat := 2 ^ 384 % Spec.P384.p

/-- `3 b` modulo `p`. -/
def b3 : Nat := 3 * Spec.P384.curve.b % Spec.P384.p

/-- The words from byte 640 to 1408: the bias in every lane of place 52, place 60 zero, and in place 68 `2^-384` in lane
2 and 1 in lane 3. -/
def loW (i : Nat) : Nat :=
  if i < 32 then P384Plane.biasW.getD (i / 4) 0
  else if i < 64 then 0
  else
    let r := (i - 64) / 4
    let k := (i - 64) % 4
    if k = 2 then limb48 P384.rInv r else if k = 3 ∧ r = 0 then 1 else 0

/-- The words from byte 3520 to 4032: the second bias in every lane of place 142, 1 in every lane of place 150. -/
def hiW (i : Nat) : Nat := if i < 32 then biasW1.getD (i / 4) 0 else if i < 36 then 1 else 0

/-- The words of place 160: `3 b`, 3 and `2^384` modulo `p` in lanes 0 to 2. -/
def exW (i : Nat) : Nat :=
  let r := i / 4
  let k := i % 4
  if k = 0 then limb48 b3 r else if k = 1 then (if r = 0 then 3 else 0) else if k = 2 then limb48 rModP r else 0

def cLo : List Instr := setConst 96 640 (wordsNum loW 96)

def cHi : List Instr := setConst 64 3520 (wordsNum hiW 64)

def cExit : List Instr := setConst 32 4096 (wordsNum exW 32)

/-- The point's words `x` at `a` and `y` at `a + 48` as limbs into lanes 0 and 1 of place 68 (`r9 = 2^48 - 1`). -/
def entryP (a : Nat) : List Instr :=
  [.mov .r9 (.imm (-1)), .shift .shr .r9 16] ++ P384.split3 a 1152 ++ P384.split3 (a + 24) 1280 ++
    P384.split3 (a + 48) 1160 ++ P384.split3 (a + 72) 1288

end VG.Impl.Fe48.X86_64.P384Ecdh
