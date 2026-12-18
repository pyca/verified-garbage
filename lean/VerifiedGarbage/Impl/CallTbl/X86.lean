module

public import VerifiedGarbage.TCB.X86.Isa

/-!
# A call that passes a table's address in `edx` (x86)

A function that loads constants from a table (`movdquTbl`) needs the
table's address, which only `symPush` can take, in a frame of four bytes
below `esp`. Taken by the function itself, those four bytes would be below
its return address, stack that every caller would have to leave it. So its
caller takes it, within the frame of the call's arguments, once they are
pushed: the frame's four bytes are those the call then fills with the
return address, so that the call uses no more stack than one without it.

`callT tbl name code` is the call of `code`, named `name`, in such a frame:
with `tbl = some t`, a `symPush` of `t`'s address into `edx` (and its pop
into `ecx`) first; with `none`, the call alone. `edx` and `ecx` are free
there, the arguments being on the stack.
-/

@[expose] public section

namespace VG.Impl.CallTbl.X86

open VG.X86

/-- The call of `code`, named `name`, with the address of the table `t` in
`edx` when `tbl = some t`. -/
def callT (tbl : Option String) (name : String) (code : Prog isa) : Prog isa :=
  match tbl with
  | none => .call name code
  | some t => .seq (.frame (.symPush .edx t) (.block []) (.pop .ecx 1)) (.call name code)

end VG.Impl.CallTbl.X86
