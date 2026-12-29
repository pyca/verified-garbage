module

public import VerifiedGarbage.Spec.Ed25519
public import VerifiedGarbage.Impl.Ed25519.X86_64.Field

/-!
Recover a candidate x-coordinate from y, before checking its square and sign.

The square root's power `(u v⁷)^((p - 5) / 8)` of both points a verification decodes is
computed before either is decoded (`decodePowers`): the two exponentiations, each a long chain
of dependent multiplications, run side by side (`rootPower2`), so that each one's
multiplications overlap the other's. The candidate (`recoverCandidate`) then takes the power
from slot 15.
-/

@[expose] public section

namespace VG.Impl.Ed25519.X86_64

open VG.X86_64

/-- y is in slot 1: d into slot 16, `1` into slot 4, `u = y² - 1` into slot 6, `v = d y² + 1`
into slot 7 and `v³` into slot 9. -/
def recoverPrepOps : List FieldOp := [
  .const 16 Spec.Ed25519.d, .const 4 1, .sqr 5 1, .sub 6 5 4,
  .mul 7 16 1, .mul 7 7 1, .add 7 7 4,
  .sqr 8 7, .mul 9 8 7]

/-- `recoverPrepOps`, then the power's input `u v⁷` into slot `o`. -/
def rootInputOps (o : Slot) : List FieldOp := recoverPrepOps ++ [.sqr 10 9, .mul 10 10 7, .mul o 6 10]

def recoverFinishOps : List FieldOp := [
  .const 5 0, .sub 12 5 6, .mul 0 6 9, .mul 0 0 15, .mul 11 7 0, .mul 11 11 0]

/-- `ops`, which do not write slot 21, with `rbx` kept there, so that they can be calls that write it. -/
def fieldCodeSaved (fld : Arith) (ops : List FieldOp) : List Instr :=
  ([.store (Impl.X25519.X86_64.sc (offset 21)) .rbx] : List Instr) ++ (fieldCode fld ops ++
    ([.mov .rbx (.mem (Impl.X25519.X86_64.sc (offset 21)))] : List Instr))

/-- The candidate `u v³ (u v⁷)^((p - 5) / 8)` into slot 0, with the power in slot 15. -/
def recoverCandidate (fld : Arith) : Prog isa :=
  .block (fieldCodeSaved fld (recoverPrepOps ++ recoverFinishOps))

/-- Slots `o` and `o'` become slots `a` and `a'` squared `n` times, the two runs of squarings
interleaved (`rbx` counts them). -/
def sqn2 (fld : Arith) (o a o' a' : Slot) (n : Nat) : Prog isa :=
  .seq (.block (fieldCode fld [.sqr o a, .sqr o' a'] ++ [.mov32 .rbx (.imm (BitVec.ofNat 32 (n - 1)))]))
    (.loop (.block (fieldCode fld [.sqr o o, .sqr o' o'] ++ [.alu .sub .rbx (.imm 1)])) .ne)

/-- The steps of `rootPower`'s chain past `2^5 - 1`, each `W = W^(2^n) T`: its `n`, whether
`T` is the value saved (`S`, else `W` before the squarings), and whether the result is saved. -/
def rootSteps : List (Nat × Bool × Bool) :=
  [(5, false, true), (10, false, false), (20, false, false), (10, true, true), (50, false, false),
    (100, false, false), (50, true, false)]

/-- `rootSteps` packed nine bits a step, the first lowest: `n`, then the two flags. -/
def rootStepsWord : Nat :=
  rootSteps.foldr (fun st acc => st.1 + 128 * st.2.1.toNat + 256 * st.2.2.toNat + 512 * acc) 0

/-- One of `rootSteps`, read from the low bits of `rbx`, for `W` in slots 15 and 19, `T` in
16 and 20 and `S` in 17 and 21; then `rbx` shifted to the next step (ZF set past the last). Its
squarings count down the low seven bits of `rbx`, which hold `n`: the field code writes every
other register that could hold the steps. -/
def rootStep (fld : Arith) : Prog isa :=
  .seq (.block [.alu .test .rbx (.imm 128)]) <|
  .seq (.ite .ne (.block (fieldCode fld [.copy 16 17, .copy 20 21]))
    (.block (fieldCode fld [.copy 16 15, .copy 20 19]))) <|
  .seq (.loop (.block (fieldCode fld [.sqr 15 15, .sqr 19 19] ++
    [.alu .sub .rbx (.imm 1), .alu .test .rbx (.imm 127)])) .ne) <|
  .seq (.block (fieldCode fld [.mul 15 15 16, .mul 19 19 20] ++ [.alu .test .rbx (.imm 256)])) <|
  .seq (.ite .ne (.block (fieldCode fld [.copy 17 15, .copy 21 19])) (.block []))
    (.block [.shift .shr .rbx 9, .alu .test .rbx (.reg .rbx)])

/-- `rootPower`'s chain for slot 2 (into slot 15, through slots 14–17) and for slot 3 (into
slot 19, through slots 18–21) at once, each step beside its copy: `2^5 - 1`, then `rootSteps`
in a loop (`rootStep`, the steps in `rbx`), then the last two squarings and the product. -/
def rootPower2 (fld : Arith) : Prog isa :=
  .seq (.block (fieldCode fld [.sqr 14 2, .sqr 18 3])) <|
  .seq (.block (fieldCode fld [.sqr 15 14, .sqr 19 18, .sqr 15 15, .sqr 19 19])) <|
  .seq (.block (fieldCode fld [.mul 15 2 15, .mul 19 3 19, .mul 14 14 15, .mul 18 18 19,
    .sqr 16 14, .sqr 20 18, .mul 15 15 16, .mul 19 19 20])) <|
  .seq (.block [.movImm64 .rbx (BitVec.ofNat 64 rootStepsWord)]) <|
  .seq (.loop (rootStep fld) .ne) <|
  .seq (sqn2 fld 15 15 19 19 2) (.block (fieldCode fld [.mul 15 15 2, .mul 19 19 3]))

end VG.Impl.Ed25519.X86_64
