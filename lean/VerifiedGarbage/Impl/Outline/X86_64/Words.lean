module

public import VerifiedGarbage.Impl.Outline.X86_64

/-!
# Copies, masked selections and fixed code as shared functions, on x86-64

What `Code.outline` can share in the code of any curve: the copy of a value of
`n` words (`copy n`) and the masked selection between two (`sel n`), as
functions that take the offsets in registers, and code that is the same
wherever it stands (`fixed`).
-/

@[expose] public section

namespace VG.Impl.Outline.X86_64

open VG.X86_64

/-- `[rdi + r + d]`. -/
def ix (r : Reg) (d : Nat) : MemOp := { base := .rdi, index := some r, disp := d }

/-- `copy n` with the offsets `o` and `a` in the registers of those names. -/
def copyFn (o a : Reg) : Nat → Nat → List Instr
  | 0, _ => []
  | n + 1, d => [.mov .rax (.mem (ix a d)), .store (ix o d) .rax] ++ copyFn o a n (d + 8)

/-- `sel n` with the offsets `o`, `a` and `b` in the registers of those names. -/
def selFn (o a b : Reg) : Nat → Nat → List Instr
  | 0, _ => []
  | n + 1, d => [.mov .rax (.mem (ix a d)), .mov .rdx (.mem (ix b d)), .alu .xor .rdx (.reg .rax),
      .alu .and .rdx (.reg .rcx), .alu .xor .rax (.reg .rdx), .store (ix o d) .rax] ++ selFn o a b n (d + 8)

/-- `r = c`. -/
def arg (r : Reg) (c : Nat) : Instr := .mov32 r (.imm (BitVec.ofNat 32 c))

/-- Whether `l` begins with instructions of the constructors of `p`'s. -/
def beginsLike : List Instr → List Instr → Bool
  | [], _ => true
  | _ :: _, [] => false
  | i :: p, j :: l => bif Nat.beq i.ctorIdx j.ctorIdx then beginsLike p l else false

/-- `copy n` at the beginning of `l`, its offsets into `ro` and `ra`. -/
def copySite (ro ra : Reg) (n : Nat) (l : List Instr) : Option (Nat × List Instr) :=
  bif beginsLike (Weierstrass.X86_64.copy n 0 0) l then match l with
  | .mov .rax (.mem m) :: .store m' .rax :: _ =>
    let a := m.disp.toNat
    let o := m'.disp.toNat
    let p := Weierstrass.X86_64.copy n o a
    if o < 2 ^ 32 && a < 2 ^ 32 && startsWith p l then
      some (p.length, [arg ro o, arg ra a])
    else none
  | _ => none
  else none

/-- `sel n` at the beginning of `l`, its offsets into `ro`, `ra` and `rb`. -/
def selSite (ro ra rb : Reg) (n : Nat) (l : List Instr) : Option (Nat × List Instr) :=
  bif beginsLike (Weierstrass.X86_64.sel n 0 0 0) l then match l with
  | .mov .rax (.mem m) :: .mov .rdx (.mem m') :: _ :: _ :: _ :: .store m'' .rax :: _ =>
    let a := m.disp.toNat
    let b := m'.disp.toNat
    let o := m''.disp.toNat
    let p := Weierstrass.X86_64.sel n o a b
    if o < 2 ^ 32 && a < 2 ^ 32 && b < 2 ^ 32 && startsWith p l then
      some (p.length, [arg ro o, arg ra a, arg rb b])
    else none
  | _ => none
  else none

/-- The copy of `n` words as the function `name`, its arguments in `o` and `a`. -/
def copyShared (name : String) (o a : Reg) (n : Nat) : Shared :=
  { name, body := copyFn o a n 0, dirty := [o, a], heads := (Instr.mov .rax (.reg .rax)).headBit, site := copySite o a n }

/-- The selection between two values of `n` words as the function `name`, its arguments in `o`, `a` and `b`. -/
def selShared (name : String) (o a b : Reg) (n : Nat) : Shared :=
  { name, body := selFn o a b n 0, dirty := [o, a, b], heads := (Instr.mov .rax (.reg .rax)).headBit,
    site := selSite o a b n }

/-- `l`, which is the same wherever it stands. -/
def fixed (name : String) (l : List Instr) : Shared :=
  { name, body := l, dirty := [], heads := match l with | [] => 0 | i :: _ => i.headBit,
    site := fun c => if startsWith l c then some (l.length, []) else none }

end VG.Impl.Outline.X86_64
