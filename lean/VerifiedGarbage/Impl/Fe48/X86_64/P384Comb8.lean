module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Tree
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb
public import VerifiedGarbage.Impl.P384.HComb64Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords

/-!
# P-384 on x86-64 with AVX512_IFMA: `[k]G` by the comb of four lanes

`[k]G` for a secret `k`, by crypto-notes' comb (note 2, `P384Tree.lean`): four lanes, each the sum of 16 entries of
Hamburg's signed comb's tables (`VG_P384_HCOMB64`, by columns of words, which the other implementations of `[k]G` read
too), eight combs in two rounds, for `B = k + (2^384 - 1 - n) / 2`; lanes `k` and `k + 2` joined by a chord, and the two
sums by one quad-add step.

The working space: `B` at `BOFF`, the products' constants at `KI` (`r10`), the selection's at `KS8`
(`CombSel.consts`), and the program of items (`slotItems`), each input selected just before its first use, in the 23
slots of 256 bytes from `WIN` on, where `rdi` points while they run. Its result, slot `slotItems.2.2`, goes to
`zmm0`–`zmm7`, and `toR` converts it, with the constants written again at `Comb.KC`, where it reads them (`toR`).

No instruction writes `zmm10`.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384.Comb8

open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.SlotProg (ldV)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)

/-- Where `B` is (seven words), the products' constants (30 words), the selection's (17 words), and the slots. -/
def BOFF : Nat := 1696
def KI : Nat := 1760
def KS8 : Nat := 2000
def WIN : Nat := 2240

/-- The result's slot, from `WIN`: slot 10, `slotItems.2.2`, as the proof checks. -/
def RES : Nat := 256 * 10

/-- `VG_P384_HCOMB64`: the tables by columns of words. -/
def words : List (BitVec 64) := tcombWordsCols 6 Impl.P384.hcomb64

/-- `B` from `k`, the constants for the products and their pointer `r10`, the selection's, the tables' `r9`, `B`'s
`r11`, and `rdi` at the slots. -/
def init : List Instr :=
  WinCfg.addConst 6 Comb.KS BOFF HComb.c0 ++ setConst 30 KI knum ++ setConst 17 KS8 (CombSel.constsNum Spec.P384.p) ++
    [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KI)), .leaSym .r9 "VG_P384_HCOMB64",
      .mov .r11 (.reg .rdi), .alu .add .r11 (.imm (BitVec.ofNat 32 BOFF)), .alu .add .rdi (.imm (BitVec.ofNat 32 WIN))]

/-- The result to `zmm0`–`zmm7`, `rdi` back, and the constants where `toR` reads them. -/
def fin : List Instr :=
  [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 RES))] ++ ldV .rdx 0 8 ++
    [.alu .sub .rdi (.imm (BitVec.ofNat 32 WIN))] ++ setConst 30 Comb.KC knum ++
    [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 Comb.KC))]

/-- `R` from the result, `(x W, y W, W)`, each coordinate to Montgomery's form (`Comb.toR` converts only `Z`,
whose result has `1 / R` of it there). -/
def toR (M : Mod) : Prog isa :=
  .seq (.block (carI ++ save ST ++ vzOut ++ pack M 0 Comb.RX ++ pack M 1 Comb.RY ++
      pack M 2 Comb.RZ ++ setConst 6 Comb.DX (2 ^ 768 % Spec.P384.p)))
    (fprogB M [.mul Comb.RX Comb.RX Comb.DX, .mul Comb.RY Comb.RY Comb.DX, .mul Comb.RZ Comb.RZ Comb.DX])

/-- Two products at once, their factors loaded from and their results stored to the slots (`SlotProg.pairBody`), as
a function of its own. -/
def pair8 : Prog isa := .call "vg_p384_pair8_ifma" (.block (SlotProg.pairBody (car2Z ++ mulZ)))

/-- The selection of coordinate `a` of a leaf in half `h` of the quadwords (`CombSel.selBody`), as a function of its
own. -/
def sel8 (a h : Nat) : Prog isa := .call (CombSel.selName a h) (.block (CombSel.selBody a h))

/-- The sums the comb runs most often, each a function of its own: limb by limb, from `a` at `rbx` and `b` at `rdx`,
`b - a`, `a + b`, `2 b - a` and `2 a` (`SlotProg.Sum.body` of a sum of that many inputs, result register and
instructions). -/
def linFns : List (String × Nat × Nat × List Instr) :=
  let la := Instr.evLoad (vreg 16) (at_ .rbx 0)
  let lb := Instr.evLoad (vreg 17) (at_ .rdx 0)
  [("vg_p384_lin_sub_ifma", 2, 18, [la, lb, .eop (.vmovdqa64 (vreg 18) (vreg 17)), .eop (.bin .vpsubq (vreg 18) (vreg 18) (vreg 16))]),
    ("vg_p384_lin_add_ifma", 2, 18, [la, lb, .eop (.vmovdqa64 (vreg 18) (vreg 16)), .eop (.bin .vpaddq (vreg 18) (vreg 18) (vreg 17))]),
    ("vg_p384_lin_dsub_ifma", 2, 18, [la, lb, .eop (.shift .vpsllq (vreg 18) (vreg 17) 1), .eop (.bin .vpsubq (vreg 18) (vreg 18) (vreg 16))]),
    ("vg_p384_lin_dbl_ifma", 1, 17, [la, .eop (.shift .vpsllq (vreg 17) (vreg 16) 1)])]

/-- A sum's loop: a call of its function when it is one of `linFns`, else inline. -/
def sum8 (c : SlotProg.Sum) : Prog isa :=
  match linFns.find? (fun f => f.2.1 == c.ins.length && f.2.2.1 == c.r && f.2.2.2 == c.is) with
  | some f => .call f.1 c.body
  | none => c.body

/-- `[k]G` into `R`, in projective coordinates, for the `k` at `KS`, below the order and not zero. Nothing
before `toR` writes `rsi`, where the caller keeps `out` (`Fe48.X86_64.vzOut`). -/
def comb (M : Mod) : Prog isa :=
  .seq (.block init) <|
  .seq (P384Tree.itemsCodeP 0 32 sqr4 mul4 pair8 sel8 sum8 P384Tree.slotItems.1) <|
  .seq (.block fin) (toR M)

end VG.Impl.Fe48.X86_64.P384.Comb8
