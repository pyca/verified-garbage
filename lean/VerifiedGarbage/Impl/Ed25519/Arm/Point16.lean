module

public import VerifiedGarbage.Impl.Ed25519.Arm.Field
public import VerifiedGarbage.Impl.Ed25519.Arm.FieldMemory
public import VerifiedGarbage.Spec.Ed25519

/-!
# Ed25519's point addition and doubling on ARMv7, as functions

`vg_ed25519_r16_point_add(ws)` and `vg_ed25519_r16_point_double(ws)`
(`Proof/Ed25519/Point16Contract.lean`; AAPCS: `ws` in `r0`) run the field code of the
formulas (`pointAddOps`, `pointDoubleOps`) on the points where the callers
keep them. With `umaal`, that code is between saving the callee-saved
registers it changes (`r4`–`r9`) at `SAVE` and restoring them (`asFn`);
without it, it only calls the functions of the field, which save the
registers they change there, and so saves its return address, in the word
that they leave (`linkFn`). So they need no stack. They never write `r0` or
`r10`.

Every address is `ws` plus a constant, and the only branches are the
products' row loops: only the pointer, which is public, may affect timing.
-/

@[expose] public section

namespace VG.Impl.Ed25519.Arm

open VG.Arm

/-- Where a function of point arithmetic saves each callee-saved register
it changes: `r4`–`r9`, and `r10` for the squaring loops' counter. -/
def regSlots (counter : Bool) : List (Reg × Nat) :=
  [(.r4, SAVE), (.r5, SAVE + 4), (.r6, SAVE + 8), (.r7, SAVE + 12), (.r8, SAVE + 16),
    (.r9, SAVE + 20)] ++ if counter then [(.r10, SAVE + 24)] else []

/-- `body` as a function: the registers saved, `body`, and the registers
restored. -/
def asFn (counter : Bool) (body : Prog isa) : Prog isa :=
  savedFn (regSlots counter) body

/-- Where a function that calls the field's saves its return address: the word after theirs. -/
def LINK : Nat := SAVE + 28

/-- `body`, which changes no callee-saved register but `lr`, as a function: `lr` saved, `body`, and
`lr` restored. -/
def linkFn (body : Prog isa) : Prog isa :=
  .seq (.block [.str .lr .r0 LINK]) (.seq body (.block [.ldr .lr .r0 LINK]))

/-- Field code as a function: `asFn` where it is inlined, and `linkFn` where it is calls. -/
def fieldFn (umaal : Bool) (ops : List FieldOp) : Prog isa :=
  if umaal then asFn false (fieldCode true ops) else linkFn (fieldCode false ops)

namespace Point16

/-- `vg_ed25519_r16_point_add` (with `umaal`, `vg_ed25519_r16_point_add_umaal`). -/
def addFn (umaal : Bool) : Prog isa := fieldFn umaal pointAddOps

/-- `vg_ed25519_r16_point_double` (with `umaal`, `vg_ed25519_r16_point_double_umaal`): the point's
`X : Y : Z` doubled, and what gives its `T` left in slots 11 and 14 (`pointDoubleOps`). -/
def doubleFn (umaal : Bool) : Prog isa := fieldFn umaal pointDoubleOps

/-- A call of `vg_ed25519_r16_point_add`. -/
def addCall (umaal : Bool) : Prog isa := .call ("vg_ed25519_r16_point_add" ++ suffix umaal) (addFn umaal)

/-- A call of `vg_ed25519_r16_point_double`. -/
def doubleCall (umaal : Bool) : Prog isa := .call ("vg_ed25519_r16_point_double" ++ suffix umaal) (doubleFn umaal)

/-- `vg_ed25519_r16_double_t` (with `umaal`, `vg_ed25519_r16_double_t_umaal`): the doubling's
`T` (`doubleTOps`), which does not write `r10`. -/
def doubleTFn (umaal : Bool) : Prog isa := fieldFn umaal doubleTOps

/-- A call of `vg_ed25519_r16_double_t`. -/
def doubleTCall (umaal : Bool) : Prog isa := .call ("vg_ed25519_r16_double_t" ++ suffix umaal) (doubleTFn umaal)

/-- `vg_ed25519_r16_copy_q`: the point in slots 0–3 copied to slots 4–7 (`copyPointToQ`), which
does not write `r10`. -/
def copyQFn : Prog isa := asFn false copyPointToQ

/-- A call of `vg_ed25519_r16_copy_q`. -/
def copyQCall : Prog isa := .call "vg_ed25519_r16_copy_q" copyQFn

end Point16

end VG.Impl.Ed25519.Arm
