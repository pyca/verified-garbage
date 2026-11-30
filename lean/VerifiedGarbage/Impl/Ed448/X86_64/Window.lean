module

public import VerifiedGarbage.Impl.Ed448.X86_64.ScalarBase
public import VerifiedGarbage.Impl.Ed448.SignedWindow

/-! Signed five-bit double-scalar multiplication for Ed448 verification.
The table of public-key multiples is projective, avoiding table inversions.
Verification digits are public and index that table directly. -/

@[expose] public section

namespace VG.Impl.Ed448.X86_64.Window

open VG.X86_64 VG.Impl.Ed448
open VG.Impl.X448.X86_64 (slot BITS copyOut cswap Field W storesX)

/-- Seventeen projective points, each three 64-byte slots, within the existing scratch space. -/
def TAB : Nat := 4096

def tabOffset (i c : Nat) : Nat := TAB + 192 * i + 64 * c

/-- Move the addition's result to the accumulator. -/
def accept : List Instr :=
  copyOut (slot 0) (slot 3) ++ copyOut (slot 1) (slot 4) ++ copyOut (slot 2) (slot 5)

/-- The accumulator into the table's entry at `rdx`, `192` times its number. -/
def storeAt : List Instr :=
  Impl.X448.X86_64.loads (slot 0) W ++ storesX .rdx (tabOffset 0 0) W ++
  (Impl.X448.X86_64.loads (slot 1) W ++ storesX .rdx (tabOffset 0 1) W ++
  (Impl.X448.X86_64.loads (slot 2) W ++ storesX .rdx (tabOffset 0 2) W))

def store (i : Nat) : List Instr := .mov32 .rdx (.imm (BitVec.ofNat 32 (192 * i))) :: storeAt

/-- `accept`, as a function. -/
def acceptParts : List Part := [.fn "vg_ed448_r64_point_accept" accept]

/-- `store`, its code but for the entry's offset as a function. -/
def storeParts (i : Nat) : List Part :=
  [.code [.mov32 .rdx (.imm (BitVec.ofNat 32 (192 * i)))], .fn "vg_ed448_r64_table_store" storeAt]

/-- Entries 1 through `n`, formed by adding the same affine point each time. -/
def build (P : Point64.Ops) (cp : List Part → Prog isa) : Nat → Prog isa
  | 0 => .block []
  | n + 1 => .seq (build P cp n) (.seq P.add (cp (acceptParts ++ storeParts (n + 1))))

def table (P : Point64.Ops) (cp : List Part → Prog isa := blockParts) : Prog isa :=
  .seq (cp (.code (copyOut (slot 8) (slot 6) ++ copyOut (slot 9) (slot 7)) :: storeParts 0)) (build P cp 16)

def baseCoord (c : Nat) : List Instr :=
  scanCoord 17 (fun i => chooseConst (if c = 0 then (Impl.Ed448.SignedWindow.entry i).1
    else (Impl.Ed448.SignedWindow.entry i).2)) (slot (8 + c))

/-- The fixed-base lookup, as a function. -/
def baseParts : List Part := [.fn "vg_ed448_r64_base_select" (baseCoord 0 ++ baseCoord 1)]

/-- Public verification digit scaled to its 192-byte table entry. -/
def keyAddress : List Instr :=
  [.mov .rax (.reg .r15), .mov32 .rdx (.imm 192), .mul .rdx, .mov .r15 (.reg .rax)]

/-- Read only the selected public-key coordinate. -/
def directKeyCoord (c : Nat) : List Instr :=
  ((VG.Impl.X448.X86_64.W.zip (List.range 7)).map fun (r, i) =>
    .mov r (.mem { base := .rdi, index := some .r15, disp := ((TAB + 64 * c + 8 * i : Nat) : Int) })) ++
  VG.Impl.X448.X86_64.stores (slot (8 + c)) VG.Impl.X448.X86_64.W

/-- The projective formula differs from affine addition only in `A = Z₁Z₂`.
Form that product in the accumulator's Z slot, then reuse the affine formula's code.
The accumulator is replaced by the addition result immediately afterwards. -/
def add (F : Field) (P : Point64.Ops) (em : List Item → Prog isa := inPlace F) : Prog isa :=
  .seq (em [.ops [.mul 2 2 10]]) P.add

end VG.Impl.Ed448.X86_64.Window
