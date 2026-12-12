module

public import VerifiedGarbage.Impl.Weierstrass.X86.TCombH
public import VerifiedGarbage.Impl.Weierstrass.JacIP
public import VerifiedGarbage.Impl.Weierstrass.JacMul

/-!
# Hamburg's signed comb with one Jacobian accumulator, on x86 (32-bit)

The comb of `Impl/Weierstrass/X86/TCombH.lean` (its counter, entries and
complete addition), for `a = -3`, with incomplete additions where
`Proof/Weierstrass/HambSafe.lean` shows them exact.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86

open VG.X86 VG.Impl.Mont VG.Impl.Mont.X86 VG.Impl.Weierstrass

/-!
The rounds `s - 1` down to `0`, each round's combs from the first up, into
two Jacobian accumulators: `A`, for every comb but the top one of its round,
and `D`, for the top combs. Round `s - 1`'s comb `0` and its top comb are
copied; every other comb is added in place by the incomplete mixed addition
(`jmaddIP`), which `Proof/Weierstrass/HambSafe.lean` (`hamb_acc_ne`,
`hamb_top_ne`) shows exact. Between the rounds, both are doubled in place by
the `a = -3` Jacobian doubling (`dblJMulT`), exact on every point. At the
end both go to homogeneous coordinates in place (`jtohIP`), `E = D`, and
`A = A + E` by the complete addition (`addH`). -/

/-- `ZF` for `c = v`, from `esi = c + 2²² i`, through `eax`. -/
def hcIs (v : Nat) : List Instr :=
  [.mov .eax (.reg .esi), .alu .and .eax (.imm 255), .alu .cmp .eax (.imm (BitVec.ofNat 32 v))]

/-- `ZF` for `esi = c + 2²² i`. -/
def hIs (c i : Nat) : List Instr := [.alu .cmp .esi (.imm (BitVec.ofNat 32 (TCombCfg.hctr c i)))]

namespace TCombCfg

variable (K : TCombCfg)

/-- Comb `c` of round `i` (`esi = c + 2²² i`): its signed entry to `E`; the
top comb copied to `D` in round `s - 1`, else added to it; any other copied
to `A` for comb `0` of round `s - 1`, else added to it; then `esi += 1`, and
`ZF` for `c + 1 = nc`. -/
def stepB (s nc : Nat) : Prog isa :=
  .seq (K.hentry s) <| .seq (.block (hcIs (nc - 1))) <|
  .seq (.ite .e
    (.seq (.block (hIs (nc - 1) (s - 1))) (.ite .e (.block (copyPt K.M.n K.D K.E))
      (fprog K.F (jmaddIP K.S K.D K.E))))
    (.seq (.block (hIs 0 (s - 1))) (.ite .e (.block (copyPt K.M.n K.A K.E))
      (fprog K.F (jmaddIP K.S K.A K.E))))) <|
  .block ([.alu .add .esi (.imm 1)] ++ hcIs nc)

/-- `A = 2 A` and `D = 2 D`, in place. -/
def dblB : Prog isa := .seq (fprog K.F (dblJMulT K.S K.A)) (fprog K.F (dblJMulT K.S K.D))

/-- The start of round `i`, from `esi = 2²² (i + 1)`: `esi = 2²² i`, and `A`
and `D` doubled but before round `s - 1`. -/
def headB (s : Nat) : Prog isa :=
  .seq (.block (.alu .sub .esi (.imm (BitVec.ofNat 32 4194304)) :: hIs 0 (s - 1))) (.ite .e (.block []) K.dblB)

/-- The end of a round, from `esi = nc + 2²² i`: `esi = 2²² i`, and `ZF` for
round `0`. -/
def tailB (nc : Nat) : Prog isa := .block [.alu .sub .esi (.imm (BitVec.ofNat 32 nc)), testCounter]

/-- Round `i`: its start (`headB`), its combs (`stepB`), and its end. -/
def roundB (s nc : Nat) : Prog isa := .seq (K.headB s) (.seq (.loop (K.stepB s nc) .ne) (tailB nc))

/-- `A = A + D`: both to homogeneous coordinates in place, `E = D`, then the
complete addition of the form `f`. -/
def sumB (f : CombForm) : Prog isa :=
  .seq (fprog K.F (jtohIP K.S K.A)) <| .seq (fprog K.F (jtohIP K.S K.D)) <|
  .seq (.block (copyPt K.M.n K.E K.D)) (K.addH f false)

/-- Hamburg's signed comb with one Jacobian accumulator (`a = -3`): the
rounds `s - 1` down to `0` (`roundB`) from `esi = 2²² s`, then `A = A + D`. -/
def combB (s nc : Nat) (f : CombForm) : Prog isa :=
  .seq (.block [.mov .esi (.imm (BitVec.ofNat 32 (4194304 * s)))]) <|
  .seq (.loop (K.roundB s nc) .ne) (K.sumB f)

end TCombCfg

end VG.Impl.Weierstrass.X86
