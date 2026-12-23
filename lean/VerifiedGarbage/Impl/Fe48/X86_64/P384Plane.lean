module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Lanes

/-!
# P-384 on x86-64 with AVX512_IFMA: doublings in the slope plane

A point `R` is kept as four field elements `(s, η, t, H)`, one in each lane of a vector, from which
`2R`'s are two rounds of four products (crypto-notes' slope-plane doubling):

* `w = H - s`, `e = w - t`, then `e²`, `s e`, `w²` and `t²` (`G = s e`, `u = w²`);
* `F = G - u`, then `s' = e² G`, `η' = η F`, `t' = F²` and `H' = t² F`.

The products are `mulNI`'s, whose factors' limbs must not be negative: each difference has a bias added, an
element `B` that is zero modulo `p` and whose limbs are each about `2^51` (`biasW`), kept in all four lanes of a
slot of the working space. `lin1` builds the first round's factors from the point in `ymm0`–`ymm7` (and stores
it, for `η`), `lin2` the second round's from the first round's results (`Lanes.genLin`).

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384Plane

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Impl.Fe48.X86_64.P384N

/-- The bias's limbs: `2^51` each, less what makes their number zero modulo `p`. -/
def biasW : List Nat := [2 ^ 51 + 2 ^ 35 - 8, 2 ^ 51 - 8, 2 ^ 51 - 2 ^ 35 - 16, 2 ^ 51 - 8, 2 ^ 51 - 8, 2 ^ 51 - 8, 2 ^ 51 - 8,
  2 ^ 51 - 8]

/-- All the constants at `r10`: the products' (`kwordsN`), then the masks of lanes. -/
def kwordsP : List Nat := kwordsN ++ Lanes.maskWords

/-- The byte offset of the masks at `r10`. -/
def mb : Nat := 8 * kwordsN.length

open Lanes in
/-- The first round's factors, from the point `[s, η, t, H]` in `ymm0`–`ymm7` and the bias (in all lanes) at place
`pB`: `[e + B, s, w + B, t]` into `ymm0`–`ymm7`, `[e + B, e + B, w + B, t]` into `ymm8`–`ymm15`, and the point
copied to place `pS`. -/
def outs1 (pS pB : Nat) : List OutV :=
  let e : List LT := [⟨0, 3, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 1, false⟩]
  let w : List LT := [⟨0, 3, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨1, 2, 1, false⟩]
  [⟨0, [e, [⟨0, 0, 1, false⟩], w, [⟨0, 2, 1, false⟩]]⟩, ⟨8, [e, e, w, [⟨0, 2, 1, false⟩]]⟩,
    ⟨pS, (List.range 4).map fun k => [⟨0, k, 1, false⟩]⟩, ⟨pB, (List.range 4).map fun k => [⟨1, k, 1, false⟩]⟩]

open Lanes in
/-- The second round's factors, from the first round's results `[e², G, u, t²]` in `ymm0`–`ymm7`, the point's copy and
the bias: `[e², η, F + B, t²]` and `[G, F + B, F + B, F + B]`. -/
def outs2 (pB : Nat) : List OutV :=
  let f (k : Nat) : List LT := [⟨0, 1, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨2, k, 1, false⟩]
  [⟨0, [[⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩], f 2, [⟨0, 3, 1, false⟩]]⟩, ⟨8, [[⟨0, 1, 1, false⟩], f 1, f 2, f 3]⟩,
    ⟨pB, (List.range 4).map fun k => [⟨2, k, 1, false⟩]⟩]

def lin1 (pS pB : Nat) : List Instr := Lanes.genLin mb [0, pB] (outs1 pS pB)
def lin2 (pS pB : Nat) : List Instr := Lanes.genLin mb [0, pS, pB] (outs2 pB)

end VG.Impl.Fe48.X86_64.P384Plane
