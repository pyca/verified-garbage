module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Half
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HalfSel
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Comb8

/-!
# P-384 on x86-64 with AVX512_IFMA: `[k]G` by a comb of eight lanes

`[k]G` for a secret `k`, for `B = k + (2^384 - 1 - n) / 2`: eight lanes, lane `4 h + t` the sum of 8 entries (`P384HalfSel.lean`)
of the combs of half `h` in round `t`, each a tree of additions with one scale; then the lanes' sums added, the two halves'
of a round first (`ops`, in eleven slots; `Proof/Fe48/X86_64/P384HalfPts.lean` has the formulas).

The working space: `B` at `BOFF`, where the result goes in the end, and the slots from `P384Half.WIN` on with the products'
own after them, up to byte 6784. The constants are in the static `VG_P384_COMB_IFMA` (`cwords`), at `r10`: the products' and
the multiple of the prime, then the selection's (`HalfSel.SC`). The comb's result, `(x W, y W, W)`, is in half 0 of slot `RES`,
and `toR` converts it.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384Half

open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)

/-- The differences and the sums of the leaves' abscissas, by pairs. -/
def ph0 : List Op := (List.range 4).flatMap fun i => [.sel 0 (2 * i), .st (2 * i), .sel 0 (2 * i + 1), .pair (2 * i) (2 * i + 1)]

/-- The product `q` of the pairs' differences, each pair's product of the others, and the sums times `q²`. -/
def ph1 : List Op := [.mul 2 0 8, .mul 4 8 9, .mul 6 8 8, .mul 4 6 4, .mul 9 6 6, .mul 4 0 0, .mul 4 2 4, .sqr 6 2,
    .mul 1 2 1, .mul 3 2 3, .mul 5 2 5, .mul 7 2 7, .mul 2 6 2]

/-- The leaves' pairs added, at the scale `q`. -/
def ph2 : List Op := [.sel 1 6, .st 10, .sel 1 7, .rise 10 9, .chord 9 7 10 2, .sel 1 4, .st 9, .sel 1 5, .rise 9 8, .chord 8 5 9 2,
  .sel 1 2, .st 8, .sel 1 3, .rise 8 0, .chord 0 3 8 2, .sel 1 0, .st 0, .sel 1 1, .rise 0 4, .chord 4 1 0 2]

/-- The differences and the sums of the two pairs of sums. -/
def ph3 : List Op := [
    .lin [⟨3, true, [⟨1, 228, 15, 1, false⟩, ⟨3, 228, 15, 1, false⟩]⟩, ⟨1, true, [⟨3, 228, 15, 1, false⟩, ⟨1, 228, 15, -1, false⟩]⟩],
    .lin [⟨7, true, [⟨5, 228, 15, 1, false⟩, ⟨7, 228, 15, 1, false⟩]⟩, ⟨5, true, [⟨7, 228, 15, 1, false⟩, ⟨5, 228, 15, -1, false⟩]⟩],
    .lin [⟨8, false, [⟨0, 228, 15, 1, false⟩, ⟨8, 228, 15, 1, false⟩]⟩, ⟨0, true, [⟨8, 228, 15, 1, false⟩, ⟨0, 228, 15, -1, false⟩]⟩],
    .lin [⟨10, false, [⟨9, 228, 15, 1, false⟩, ⟨10, 228, 15, 1, false⟩]⟩, ⟨9, true, [⟨10, 228, 15, 1, false⟩, ⟨9, 228, 15, -1, false⟩]⟩]]

/-- The pairs of sums added. -/
def ph4 : List Op := [.mul 5 1 2, .mul 0 5 5, .mul 9 1 1, .lin [⟨9, false, [⟨2, 228, 15, 2, false⟩]⟩], .mul 6 9 6, .sqr 9 9, .mul 3 9 3,
    .mul 7 9 7, .mul 9 2 2, .chord 5 3 8 2, .chord 1 7 10 2]

/-- The differences and the sums of a lane's last two points, and the lane's factor. -/
def ph5 : List Op := [
    .lin [⟨7, true, [⟨3, 228, 15, 1, false⟩, ⟨7, 228, 15, 1, false⟩]⟩, ⟨3, true, [⟨7, 228, 15, 1, false⟩, ⟨3, 228, 15, -1, false⟩]⟩],
    .lin [⟨10, false, [⟨8, 228, 15, 1, false⟩, ⟨10, 228, 15, 1, false⟩]⟩, ⟨8, true, [⟨10, 228, 15, 1, false⟩, ⟨8, 228, 15, -1, false⟩]⟩],
    .mul 3 6 6]

/-- The product of the other seven lanes' factors, in each lane. -/
def ph6 : List Op := [.lin [⟨2, false, [⟨6, 177, 15, 1, false⟩]⟩], .mul 6 2 1, .lin [⟨5, false, [⟨1, 78, 15, 1, false⟩]⟩],
    .mul 1 5 1, .mul 2 5 2, .swap 1 1, .mul 2 1 1]

/-- A lane's last two points added, at a scale that every lane shares. -/
def ph7 : List Op := [.mul 6 1 6, .mul 3 1 3, .mul 8 1 1, .lin [⟨8, false, [⟨3, 228, 15, 2, false⟩]⟩], .sqr 8 8, .mul 7 8 7, .mul 8 3 3,
  .chord 1 7 10 3]

/-- The odd lanes joined to the other half's, and the differences and the sums of these and the even lanes. -/
def pa : List Op := [
    .swap 7 3, .swap 10 1,
    .lin [⟨3, true, [⟨3, 237, 3, 1, false⟩, ⟨1, 212, 12, 1, false⟩, ⟨7, 237, 3, -1, false⟩, ⟨10, 212, 12, -1, false⟩]⟩,
      ⟨8, true, [⟨7, 141, 15, 1, false⟩, ⟨3, 237, 3, 1, false⟩]⟩],
    .lin [⟨3, false, [⟨3, 56, 15, 1, false⟩]⟩, ⟨2, false, [⟨3, 5, 15, 1, false⟩]⟩], .mul 3 2 2,
    .lin [⟨6, false, [⟨2, 228, 15, 1, false⟩, ⟨2, 228, 1, 2, true⟩, ⟨6, 36, 8, 1, true⟩]⟩, ⟨3, false, [⟨2, 36, 15, 2,
      false⟩, ⟨2, 228, 2, 1, true⟩, ⟨2, 228, 4, 1, true⟩]⟩],
    .mul 6 3 3, .lin [⟨7, false, [⟨3, 0, 15, 1, false⟩]⟩], .mul 8 7 7,
    .lin [⟨2, false, [⟨2, 36, 15, 1, false⟩]⟩, ⟨8, true, [⟨3, 36, 1, 1, false⟩, ⟨3, 36, 8, 1, false⟩, ⟨3, 228, 2, 2,
      false⟩, ⟨3, 228, 4, 2, false⟩, ⟨7, 208, 2, -3, false⟩, ⟨7, 208, 4, -3, false⟩]⟩],
    .mul 2 8 8,
    .lin [⟨1, false, [⟨10, 141, 15, 1, false⟩, ⟨1, 237, 3, 1, false⟩]⟩, ⟨10, false, [⟨8, 224, 15, 1, false⟩, ⟨8, 4, 12,
      2, true⟩]⟩],
    .mul 1 10 10,
    .lin [⟨10, true, [⟨7, 238, 3, 1, false⟩, ⟨7, 228, 3, 1, false⟩, ⟨3, 233, 3, -1, false⟩, ⟨10, 228, 12, -1, false⟩, ⟨8,
      148, 12, -1, false⟩, ⟨10, 68, 12, -1, false⟩]⟩, ⟨8, true, [⟨7, 238, 3, 1, false⟩, ⟨3, 233, 3, 1, false⟩, ⟨8, 148,
        12, 1, false⟩, ⟨10, 68, 12, 1, false⟩, ⟨7, 228, 3, -1, false⟩, ⟨10, 228, 12, -1, false⟩]⟩]]

/-- Each even lane joined to the odd one, at a scale that both halves share. -/
def pb : List Op := [
    .lin [⟨10, false, [⟨10, 56, 15, 1, false⟩]⟩, ⟨7, false, [⟨10, 5, 15, 1, false⟩]⟩], .mul 10 7 7, .swap 7 10,
    .lin [⟨10, false, [⟨10, 0, 15, 1, false⟩]⟩], .mul 7 10 10,
    .lin [⟨3, false, [⟨10, 228, 15, 1, false⟩, ⟨10, 228, 1, 2, true⟩, ⟨3, 228, 8, 1, true⟩]⟩, ⟨7, false, [⟨10, 36, 15, 2,
      false⟩, ⟨10, 228, 2, 1, true⟩, ⟨10, 228, 4, 1, true⟩]⟩],
    .mul 3 7 7, .lin [⟨3, false, [⟨8, 228, 15, 1, false⟩, ⟨10, 4, 12, 1, true⟩]⟩, ⟨1, false, [⟨7, 0, 15, 1, false⟩]⟩],
    .mul 3 1 1,
    .lin [⟨10, false, [⟨8, 238, 15, 1, false⟩, ⟨10, 148, 12, 1, true⟩]⟩, ⟨8, true, [⟨1, 234, 3, 1, false⟩, ⟨7, 148, 12,
      2, false⟩, ⟨1, 68, 12, -3, false⟩]⟩],
    .mul 10 8 8,
    .lin [⟨8, false, [⟨7, 233, 15, 1, false⟩, ⟨8, 68, 12, 1, true⟩, ⟨8, 228, 12, 1, false⟩, ⟨1, 228, 3, -1, false⟩]⟩]]

/-- The even lanes joined to the other half's. -/
def pc : List Op := [
    .swap 8 1,
    .lin [⟨1, true, [⟨8, 228, 15, 1, false⟩, ⟨1, 228, 15, 1, false⟩]⟩, ⟨8, true, [⟨1, 228, 15, 1, false⟩, ⟨8, 228, 15,
      -1, false⟩]⟩],
    .lin [⟨8, false, [⟨8, 56, 15, 1, false⟩]⟩, ⟨10, false, [⟨8, 5, 15, 1, false⟩]⟩], .mul 8 10 10,
    .lin [⟨7, false, [⟨10, 228, 15, 1, false⟩, ⟨10, 228, 1, 2, true⟩, ⟨7, 228, 8, 1, true⟩]⟩, ⟨8, false, [⟨10, 36, 15, 2,
      false⟩, ⟨10, 228, 2, 1, true⟩, ⟨10, 228, 4, 1, true⟩]⟩],
    .mul 7 8 8,
    .lin [⟨7, false, [⟨1, 228, 15, 1, false⟩, ⟨10, 196, 4, 1, true⟩, ⟨8, 228, 8, 2, true⟩]⟩, ⟨3, false, [⟨8, 192, 15, 1,
      false⟩, ⟨8, 228, 8, 2, true⟩]⟩],
    .mul 7 3 3,
    .lin [⟨10, false, [⟨1, 238, 15, 1, false⟩, ⟨10, 148, 12, 1, true⟩]⟩, ⟨1, true, [⟨3, 234, 3, 1, false⟩, ⟨8, 148, 12,
      2, false⟩, ⟨3, 68, 12, -3, false⟩]⟩],
    .mul 10 1 1,
    .lin [⟨1, false, [⟨8, 233, 15, 1, false⟩, ⟨1, 68, 12, 1, true⟩, ⟨1, 228, 12, 1, false⟩, ⟨3, 228, 3, -1, false⟩]⟩]]

/-- The result, minus four times lane 2's point and lane 0's, in lanes 0 to 2. -/
def pd : List Op := [
    .lin [⟨8, true, [⟨1, 109, 8, 1, false⟩, ⟨1, 109, 3, 1, false⟩, ⟨3, 244, 4, 1, false⟩, ⟨3, 231, 1, -1, false⟩]⟩, ⟨10,
      true, [⟨1, 109, 8, 1, false⟩, ⟨1, 109, 3, 1, false⟩, ⟨3, 231, 1, 1, false⟩, ⟨3, 231, 8, 1, false⟩, ⟨8, 244, 4, 1,
        false⟩]⟩],
    .mul 8 10 10,
    .lin [⟨8, true, [⟨1, 52, 12, 1, false⟩, ⟨10, 228, 1, 3, false⟩, ⟨1, 228, 2, -1, false⟩]⟩, ⟨7, false, [⟨10, 84, 15, 1,
      false⟩, ⟨10, 228, 1, 3, true⟩]⟩],
    .mul 8 7 7,
    .lin [⟨8, true, [⟨10, 228, 1, 3, false⟩, ⟨10, 228, 2, 1, false⟩, ⟨7, 212, 4, 2, false⟩, ⟨7, 196, 4, 1, false⟩, ⟨7,
      164, 8, 1, false⟩, ⟨7, 244, 4, -1, false⟩]⟩, ⟨2, true, [⟨7, 229, 1, 3, false⟩, ⟨7, 228, 1, 1, false⟩, ⟨10, 228, 2,
        1, false⟩, ⟨7, 212, 4, 2, false⟩, ⟨7, 196, 4, 1, false⟩, ⟨1, 164, 8, 1, false⟩, ⟨7, 244, 4, -1, false⟩]⟩],
    .mul 8 2 2,
    .lin [⟨8, false, [⟨2, 224, 15, 2, false⟩, ⟨2, 229, 15, 1, false⟩, ⟨7, 84, 12, 2, true⟩, ⟨7, 4, 12, 1, false⟩, ⟨2,
      236, 2, 1, false⟩, ⟨7, 244, 4, -1, false⟩]⟩],
    .lin [⟨6, true, [⟨8, 229, 1, 1, false⟩, ⟨8, 229, 4, 1, false⟩, ⟨10, 228, 2, 1, false⟩, ⟨8, 228, 8, 2, false⟩, ⟨7,
      228, 8, 1, false⟩]⟩, ⟨5, false, [⟨8, 229, 15, 1, false⟩, ⟨3, 236, 2, 1, true⟩, ⟨8, 196, 4, 2, true⟩, ⟨2, 164, 8, 4,
        true⟩]⟩],
    .mul 6 5 5,
    .lin [⟨3, true, [⟨5, 128, 15, 1, false⟩, ⟨5, 255, 4, -1, false⟩, ⟨5, 255, 3, -1, false⟩]⟩, ⟨6, true, [⟨8, 229, 1, 1,
      false⟩, ⟨5, 224, 2, 1, false⟩, ⟨7, 228, 4, 1, false⟩, ⟨2, 164, 8, 4, false⟩, ⟨5, 236, 2, -1, false⟩]⟩],
    .mul 3 6 6,
    .lin [⟨2, false, [⟨8, 228, 15, 2, false⟩, ⟨7, 236, 2, 1, true⟩, ⟨6, 228, 4, 1, true⟩, ⟨5, 100, 8, 1, true⟩]⟩, ⟨3,
      false, [⟨6, 84, 15, 1, false⟩, ⟨6, 231, 1, 1, false⟩]⟩],
    .mul 2 3 3,
    .lin [⟨8, true, [⟨3, 164, 1, 1, false⟩, ⟨3, 164, 12, 1, false⟩, ⟨5, 232, 2, 1, false⟩, ⟨6, 229, 1, -1, false⟩]⟩, ⟨7,
      false, [⟨6, 224, 15, 2, false⟩, ⟨6, 239, 15, 1, false⟩, ⟨1, 228, 4, 1, true⟩, ⟨10, 164, 8, 1, true⟩]⟩],
    .mul 8 7 7,
    .lin [⟨1, false, [⟨3, 245, 15, 1, false⟩, ⟨7, 225, 1, 1, false⟩, ⟨7, 225, 2, 1, true⟩, ⟨7, 232, 2, 1, false⟩]⟩, ⟨6,
      false, [⟨7, 247, 15, 4, false⟩, ⟨3, 236, 2, 1, true⟩]⟩],
    .mul 1 6 6]

/-- The steps. -/
def ops : List Op :=
  ph0 ++ (ph1 ++ (ph2 ++ (ph3 ++ (ph4 ++ (ph5 ++ (ph6 ++ (ph7 ++ (pa ++ (pb ++ (pc ++ pd))))))))))

/-- The result's slot. -/
def RES : Nat := 6

def Op.prog : Op → Prog isa
  | .sel a i => P384.HalfSel.sel a i
  | .st o => (stF o).prog
  | .pair a u => (pairF a u).prog
  | .rise a l => (riseF a l).prog
  | .chord s w n q => (chordF s w n q).prog
  | .mul a b o => (mulF a b o).prog
  | .sqr a o => (sqrF a o).prog
  | .lin l => linC l
  | .swap a o => swapC a o

def opsC : List Op → Prog isa
  | [] => .block []
  | [p] => p.prog
  | p :: l => .seq p.prog (opsC l)

/-! ## The constants -/

/-- Four times the prime, each limb of 48 bits at least `3 (2^48 + 2^45)`. -/
def biasN (p : Nat) : List Nat := (List.range 8).map fun j =>
  (if j < 7 then 4 * p / 2 ^ (48 * j) % 2 ^ 48 + 4 * 2 ^ 48 else 4 * p / 2 ^ 336) - (if j = 0 then 0 else 4)

/-- The steps' constants: the products' constants, one of each four alike, their last row, and the multiple of the prime. -/
def words : List Nat := ((List.range 34).map fun i => P384N.kwordsN.getD (4 * i) 0) ++ (List.range 4).map (fun i => P384N.kwordsN.getD (136 + i) 0) ++
  biasN Spec.P384.p

/-- `VG_P384_COMB_IFMA`: the steps' constants, two words of zeros, so that the selection's row is aligned, and the
selection's. -/
def cwords : List (BitVec 64) := (words ++ [0, 0] ++ P384.HalfSel.consts Spec.P384.p).map (BitVec.ofNat 64)

/-- `B` from `k`, the constants' pointer `r10`, the tables' `r9`, and the masks. -/
def init : List Instr :=
  WinCfg.addConst 6 P384.Comb.KS P384.HalfSel.BOFF P384.HComb.c0 ++
    [.leaSym .r10 "VG_P384_COMB_IFMA", .leaSym .r9 "VG_P384_HCOMB64"] ++
    masks.flatMap fun p => [.mov32 .rax (.imm (BitVec.ofNat 32 (17 * p.2))), .kmovwK p.1 .rax]

/-- The result to `zmm0`-`zmm7`, and the constants where `toR` reads them. -/
def fin : List Instr :=
  ((List.range 8).map fun j => .evLoad (vreg j) (at_ .rdi (slot RES + 64 * j))) ++ setConst 30 P384.Comb.KC P384.knum ++
    [.lea .r10 (at_ .rdi P384.Comb.KC)]

/-- `[k]G` into `R`, in projective coordinates, for the `k` at `KS`, below the order and not zero. Nothing
before `toR` writes `rsi`, where the caller keeps `out` (`Fe48.X86_64.vzOut`). -/
def comb (M : Mod) : Prog isa := .seq (.block init) <| .seq (opsC ops) <| .seq (.block fin) (P384.Comb8.toR M)

end VG.Impl.Fe48.X86_64.P384Half
