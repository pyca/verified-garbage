module

public import VerifiedGarbage.Impl.Outline.X86_64

/-!
# The shared functions of P-521's field operations, on x86-64

P-521's nine-word sums, differences and doublings modulo `p`, copies and
masked selections (`addMer`, `subMer`, `dblMer`, `copy`, `sel`) take 100 to 300
bytes each, and the curve code has hundreds of them. `Code.shareP521` makes
them calls of the functions here (`Code.outline`), which take the operands'
offsets in registers. A sum's function moves `rdi` as `addMer` does, by the
differences of the offsets; a copy's reads and writes through an index register.
-/

@[expose] public section

namespace VG.Impl.P521.X86_64.Shared

open VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont

/-- `rdi += c`, for `c` an immediate. -/
def move (c : BitVec 32) : Instr := .alu .add .rdi (.imm c)

/-! ## Sums, differences and doublings -/

/-- The first operand's words into registers. -/
def load : List Instr := loadsC 0 (xWin 9) 0

/-- The second operand added, and one (`addMer`). -/
def addMid : List Instr := setCF ++ chainC 0 .adc .adc (xWin 9) 0

/-- The second operand subtracted, and `2⁵²¹` added (`subMer`). -/
def subMid : List Instr := chainC 0 .sub .sbb (xWin 9) 0 ++ ([.alu .add (xAcc 17) (.imm 512)] : List Instr)

/-- The registers doubled modulo `p` (`dblMer`). -/
def dblMid : List Instr := dblChain .add (xWin 9) ++
  ([.mov .rax (.reg (xAcc 17)), .shift .shr .rax 9, .alu .add (xAcc 9) (.reg .rax), .alu .and (xAcc 17) (.imm 511)] : List Instr)

/-- `addMer` or `subMer`, by the moves of `rdi`: `a`, `b - a`, `o - b` and `-o`. -/
def two (mid : List Instr) (a ab bo o : BitVec 32) : List Instr :=
  [move a] ++ (load ++ ([move ab] ++ (mid ++ ([move bo] ++ (xCanon 0 0 ++ [.alu .sub .rdi (.imm o)])))))

/-- `dblMer`, likewise: `a`, `o - a` and `-o`. -/
def one (a ao o : BitVec 32) : List Instr :=
  [move a] ++ ((load ++ dblMid) ++ ([move ao] ++ (storesC 0 (xWin 9) 0 ++ [.alu .sub .rdi (.imm o)])))

/-- `two` with `a`, `b` and `o` in `rax`, `rcx` and `rdx`. -/
def twoFn (mid : List Instr) : List Instr :=
  [.alu .sub .rdx (.reg .rcx), .alu .sub .rcx (.reg .rax), .alu .add .rdi (.reg .rax)] ++ (load ++
    ([.alu .add .rdi (.reg .rcx), .lea .rcx { base := .rcx, index := some .rdx },
      .lea .rcx { base := .rcx, index := some .rax }] ++ (mid ++ ([.alu .add .rdi (.reg .rdx)] ++
      (xCanon 0 0 ++ [.alu .sub .rdi (.reg .rcx)])))))

/-- `one` with `a` and `o` in `rax` and `rcx`. -/
def oneFn : List Instr :=
  [.mov .rdx (.reg .rcx), .alu .sub .rdx (.reg .rax), .alu .add .rdi (.reg .rax)] ++ ((load ++ dblMid) ++
    ([.alu .add .rdi (.reg .rdx)] ++ (storesC 0 (xWin 9) 0 ++ [.alu .sub .rdi (.reg .rcx)])))

/-- The immediate `l` moves `rdi` by, at instruction `k`. -/
def moveAt (l : List Instr) (k : Nat) : Option (BitVec 32) :=
  match l[k]? with
  | some (.alu .add .rdi (.imm c)) => some c
  | _ => none

/-- An offset is the same zero- and sign-extended. -/
def small (c : BitVec 32) : Bool := c.signExtend 64 == c.setWidth 64

/-- The move `d` is from `c` to `c'`. -/
def isMove (d c c' : BitVec 32) : Bool := d.signExtend 64 == c'.setWidth 64 - c.setWidth 64

/-- `two mid` at the beginning of `l`, `m` instructions in `mid`. -/
def twoSite (mid : List Instr) (l : List Instr) : Option (Nat × List Instr) :=
  match l with
  | .alu .add .rdi (.imm a) :: _ => (moveAt l 10).bind fun ab => (moveAt l (11 + mid.length)).bind fun bo =>
      let b := a + ab
      let o := b + bo
      if small a && small o && isMove ab a b && isMove bo b o && l.take (35 + mid.length) == two mid a ab bo o then
        some (35 + mid.length, [.mov32 .rax (.imm a), .mov32 .rcx (.imm b), .mov32 .rdx (.imm o)])
      else none
  | _ => none

/-- `one` at the beginning of `l`. -/
def oneSite (l : List Instr) : Option (Nat × List Instr) :=
  match l with
  | .alu .add .rdi (.imm a) :: _ => (moveAt l 23).bind fun ao =>
      let o := a + ao
      if small a && small o && isMove ao a o && l.take 34 == one a ao o then
        some (34, [.mov32 .rax (.imm a), .mov32 .rcx (.imm o)])
      else none
  | _ => none

/-! ## Copies and selections -/

/-- `[rdi + r + d]`. -/
def ix (r : Reg) (d : Nat) : MemOp := { base := .rdi, index := some r, disp := d }

/-- `copy n` with the offsets `o` and `a` in `rsi` and `rdx`. -/
def copyFn : Nat → Nat → List Instr
  | 0, _ => []
  | n + 1, d => [.mov .rax (.mem (ix .rdx d)), .store (ix .rsi d) .rax] ++ copyFn n (d + 8)

/-- `sel n` with the offsets `o`, `a` and `b` in `r9`, `rsi` and `r8`. -/
def selFn : Nat → Nat → List Instr
  | 0, _ => []
  | n + 1, d => [.mov .rax (.mem (ix .rsi d)), .mov .rdx (.mem (ix .r8 d)), .alu .xor .rdx (.reg .rax),
      .alu .and .rdx (.reg .rcx), .alu .xor .rax (.reg .rdx), .store (ix .r9 d) .rax] ++ selFn n (d + 8)

/-- `r = c`. -/
def arg (r : Reg) (c : Nat) : Instr := .mov32 r (.imm (BitVec.ofNat 32 c))

/-- `copy n` at the beginning of `l`. -/
def copySite (n : Nat) (l : List Instr) : Option (Nat × List Instr) :=
  match l with
  | .mov .rax (.mem m) :: .store m' .rax :: _ =>
    let a := m.disp.toNat
    let o := m'.disp.toNat
    if o < 2 ^ 32 && a < 2 ^ 32 && l.take (2 * n) == Weierstrass.X86_64.copy n o a then
      some (2 * n, [arg .rsi o, arg .rdx a])
    else none
  | _ => none

/-- `sel n` at the beginning of `l`. -/
def selSite (n : Nat) (l : List Instr) : Option (Nat × List Instr) :=
  match l with
  | .mov .rax (.mem m) :: .mov .rdx (.mem m') :: _ :: _ :: _ :: .store m'' .rax :: _ =>
    let a := m.disp.toNat
    let b := m'.disp.toNat
    let o := m''.disp.toNat
    if o < 2 ^ 32 && a < 2 ^ 32 && b < 2 ^ 32 && l.take (6 * n) == Weierstrass.X86_64.sel n o a b then
      some (6 * n, [arg .r9 o, arg .rsi a, arg .r8 b])
    else none
  | _ => none

/-- The functions but the selection. -/
def noSel : List X86_64.Shared := [
  { name := "vg_p521_add_mod_p", body := twoFn addMid, dirty := [.rcx, .rdx], site := twoSite addMid },
  { name := "vg_p521_sub_mod_p", body := twoFn subMid, dirty := [.rcx, .rdx], site := twoSite subMid },
  { name := "vg_p521_double_mod_p", body := oneFn, dirty := [.rcx, .rdx], site := oneSite },
  { name := "vg_p521_copy", body := copyFn 9 0, dirty := [.rsi, .rdx], site := copySite 9 }]

/-- The functions. -/
def fns : List X86_64.Shared := noSel ++ [
  { name := "vg_p521_select", body := selFn 9 0, dirty := [.r9, .rsi, .r8], site := selSite 9 }]

/-- Those that the function `n` calls: the check of the point keeps its two
selections, as the code that calls it may return with the registers of their
arguments as they are, and ECDH's doubling, which runs for every bit of the
scalar, all of its code. -/
def fnsOf (n : String) : List X86_64.Shared :=
  if n = "vg_p521_ecdh_double" then [] else
  if n = "vg_p521_check_point" ∨ n = "vg_p521_check_point_adx" then noSel else fns

end VG.Impl.P521.X86_64.Shared

/-- `c` with P-521's field sums, copies and selections (or `fs` of them) as calls of shared
functions, but in the sequences that `hot` is true of. -/
abbrev VG.Code.shareP521 (c : Prog VG.X86_64.isa) (hot : Prog VG.X86_64.isa → Bool := fun _ => false)
    (fs : List VG.X86_64.Shared := VG.Impl.P521.X86_64.Shared.fns) : Prog VG.X86_64.isa :=
  c.outline VG.Impl.P521.X86_64.Shared.fnsOf hot fs
