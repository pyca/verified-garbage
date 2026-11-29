module

public import VerifiedGarbage.Impl.Mont.X86_64.PtrFn

/-! # The functions of the code that a curve's inversions repeat, on x86-64

The code of a batch of an inversion by divsteps that does not depend on the
modulus: what `Code.outline` moves to functions, besides the products
(`ptrFn`). -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

/-- Fourteen divsteps of a chunk (`pstepsCode 14`), which name no address:
the chunks of every inversion start with them. -/
def divstepsFn : OutFn where
  name := "vg_divsteps14"
  starts i l := match i, l with
    | .mov .rax (.reg .r13), _ :: _ :: _ :: _ :: _ :: _ :: .shift .shl .rbp 63 :: _ => true
    | _, _ => false
  len := 209

/-- Whether the first word of memory that code puts in `rax` is at `[rdi + d]`. -/
def firstLoad (d : Nat) : List Instr → Bool
  | .mov .rax (.mem m) :: _ => m.disp == (d : Int)
  | _ :: l => firstLoad d l
  | [] => false

/-- A part of a batch of the inversions of the curve, the same modulo `p` and
`n`: it starts with the matrix's row in `r`, for the numbers at `x`. -/
def batchFn (curve part : String) (r : Reg) (x len : Nat) : OutFn where
  name := "vg_" ++ curve ++ "_inv_" ++ part
  starts i l := match i with
    | .mov .rax (.reg q) => q == r && firstLoad x l
    | _ => false
  len := len - 1

/-- The functions of a curve of `n` words whose inversions' working area is
at `tbl` (`InvCfg.tbl`): the divsteps, and the batch's updates of `f`, `g` and
the next row's products (`fg`), and of the last row's (`ab`). -/
def invFns (curve : String) (tbl n fg ab : Nat) : List OutFn :=
  [divstepsFn, batchFn curve "fg" .r9 tbl fg, batchFn curve "ab" .r11 (tbl + 16 * (n + 1)) ab]

end VG.Impl.Ecdsa.X86_64
