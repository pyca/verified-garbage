module
public import VerifiedGarbage.Impl.Weierstrass.AArch64.PubNaf
public import VerifiedGarbage.Impl.Weierstrass.AArch64.FastNaf
@[expose] public section
namespace VG.Impl.Weierstrass.AArch64.PubNafWide
open VG.Impl.Mont.AArch64 (loads)
open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64 PubNaf
/-- Width-eight initialization: the digit's mask `255` and sign bit `128`. -/
def prepInit8 (K : WinCfg) (src : Nat) : List Instr :=
  loads (low K.M.n) src ++
  [.movz .x (top K.M.n) 0 0, .movz .x (cst K.M.n 0) 255 0, .movz .x (cst K.M.n 1) 128 0,
   .movz .x (cst K.M.n 2) 0 0, .movz .x (cst K.M.n 3) 1 0,
   .movz .x .x19 (BitVec.ofNat 16 (64 * K.M.n + 1)) 0, .addImm .x .x20 .x0 K.bits]
/-- A digit of width eight as a sixteen-bit word, in two bytes: the model has no halfword store. -/
def store8 : List Instr := FastNaf.store16 ++ ([.addImm .x .x20 .x20 2] : List Instr)
def prepStep8 (n : Nat) : Prog isa :=
  .seq (chooseDigit n) (.block (store8 ++ subtractShift n ++ [decCounter]))
/-- The `64 n + 1` signed digits of width eight of the scalar at `src`, as sixteen-bit words from
`K.bits`. -/
def prep8 (K : WinCfg) (src : Nat) : Prog isa :=
 .seq (.block (prepInit8 K src)) (.loop (prepStep8 K.M.n) (.nonzero .x .x19))
/-- A digit of width five beside one of width eight: its low seven bits above the lowest bit of that one's high byte, which is its
sign. -/
def storeP (n : Nat) : List Instr :=
  [.ldrb .x3 .x20 1, .logic .and .x .x3 .x3 (cst n 3), .lsl .x .x4 .x2 1, .logic .orr .x .x3 .x3 .x4, .strb .x3 .x20 1,
    .addImm .x .x20 .x20 2]
def prepStepP (n : Nat) : Prog isa :=
  .seq (chooseDigit n) (.block (storeP n ++ subtractShift n ++ [decCounter]))
/-- The digits of width five of the scalar at `src`, into the words of `prep8`. -/
def prepP (K : WinCfg) (src : Nat) : Prog isa :=
 .seq (.block (prepInit K src)) (.loop (prepStepP K.M.n) (.nonzero .x .x19))
end VG.Impl.Weierstrass.AArch64.PubNafWide
