module

public import VerifiedGarbage.Impl.X25519.X86_64.Ifma
public import VerifiedGarbage.Impl.X86_64Parts

/-!
# X25519 on x86-64, its inversion's divsteps called

The code as emitted: `vg_gf25519_r64_invert` (`invertFnC`) runs the first 14
divsteps of each chunk as a call of `vg_gf25519_divsteps14`, which Ed25519's
inversions share (the short Weierstrass curves' `vg_divsteps14` keeps a step's
bit in `rbp`, this one in `rsi`), where `invertFn`, which the proofs run, holds them in place. Inlined, the two
are the same code (`Proof/X25519/X86_64/InvCall.lean`).
-/

@[expose] public section

namespace VG.Impl.X25519.X86_64

open VG.X86_64

/-- `pkChunk`, its first 14 divsteps `vg_gf25519_divsteps14`. -/
def pkChunkParts (t n : Nat) (first last : Bool) : List Part :=
  [.code (pkSet t), .fn "vg_gf25519_divsteps14" (pkSteps 14),
    .code (((List.range n).drop 14).flatMap (fun j => pkStep j (pkReg j) (pkReg (j + 1))) ++
      (if n % 2 = 1 then [.mov .r13 (.reg .rax)] else []) ++ pkExt ++
      (if last then [] else pkLow n t) ++ (if first then pkFirst else pkComp (t + 16)))]

/-- `dsteps`, each chunk in parts (`pkChunkParts`). -/
def dstepsC : Prog isa :=
  callParts ([.code dstart] ++ pkChunkParts dsT 15 true false ++ pkChunkParts dsT 15 false false ++
    pkChunkParts dsT 15 false false ++ pkChunkParts dsT 14 false true ++
    [.code [.alu .xor .rbx (.imm (-1)), .store (sc dsD) .rbx, .store (sc dsU) .r9, .store (sc dsV) .r10,
      .store (sc dsQ) .r11, .store (sc dsR) .r12, .mov .rsi (.reg .r14)]])

/-- `dbatch`, its divsteps `dstepsC`. -/
def dbatchC : Prog isa :=
  .seq dstepsC (.block (fRow dsU dsV dsNF ++ fRow dsQ dsR dsG ++ copy4 dsF dsNF ++
    aRow dsU dsV dsNA ++ aRow dsQ dsR dsB ++ copy4 dsA dsNA ++ batchEnd))

/-- `invertDS F`, its batches `dbatchC`. -/
def invertDSC (F : Field) : Prog isa :=
  .seq (.block dinit) (.seq (.loop dbatchC .ne) (.block (dsel ++ F.mul T1 T1 dsK)))

/-- `vg_gf25519_r64_invert` as emitted: `invertFn`, its divsteps in parts. -/
def invertFnC : Prog isa := .seq (.block invSaves) (.seq (invertDSC baseline) (.block invRestores))

/-- `invertCall` as emitted. -/
def invertCallC : Prog isa := .call "vg_gf25519_r64_invert" invertFnC

/-- `x25519Of` as emitted, calling `invertFnC`. -/
def x25519OfC (F : Field) (lad : Prog isa) : Prog isa :=
  .seq (.block setup) <| .seq bits <| .seq (.block [.store (sc OUT) .r12]) <| .seq lad <|
    .seq (.block lastSwap) <| .seq (.block [.mov .rbx (.mem (sc OUT))]) <| .seq invertCallC (.block (finish F))

/-- `vg_x25519` as emitted. -/
def x25519C : Prog isa := x25519OfC baseline (ladder baseline)

/-- `vg_x25519_adx` as emitted. -/
def x25519AdxC : Prog isa := x25519OfC adx (ladder adx)

/-- `vg_x25519_ifma` as emitted. -/
def x25519IfmaC : Prog isa := x25519OfC adx Ifma.vladder

end VG.Impl.X25519.X86_64
