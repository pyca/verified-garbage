module

public import VerifiedGarbage.Impl.MlKem.X86_64.Avx512

/-!
# ML-KEM on x86-64: the transforms and products of K-PKE with AVX2

As with AVX-512 (`Avx512.lean`, whose constants and names these files share),
with 16 signed words in a register. A register holds an eighth of half a
polynomial, so that a transform is one layer with `len = 128` on the whole
polynomial, two registers at a time, and the six other layers on each half,
which is in eight registers. The code of the halves is one loop: `rax` is
the distance to the second half's zetas in the table.

* `len ≥ 16`: the words of each butterfly are at the same place of two registers.
* `len < 16`: a layer first exchanges words between each two registers, so
  that its butterflies are between words at the same place of both: their
  halves (`vperm2i128`), then quadwords (`vpunpck?qdq`), then doublewords
  (`exch`). `NTT` puts them back in order at the end, and `NTT⁻¹` makes these
  exchanges the other way around, and puts the doublewords in order in its
  last layer.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64.Y

open VG VG.X86_64
open Z (Cst Regs R ax r10Loop)

/-! ## The table -/

/-- Where byte `i` of 12 comes from, the first three of each doubleword (`put12`). -/
def shuf12 (i : Nat) : Nat := if i < 12 then i / 3 * 4 + i % 3 else 128

/-- A row of the table. -/
def rowOf (f : Nat → Cst) : List Cst := (List.range 16).map f

/-- 16 words `v`. -/
def rowC (v : Nat) : List Cst := rowOf fun _ => .w v

/-- 32 bytes. -/
def rowB (f : Nat → Nat) : List Cst := rowOf fun e => .w (f (2 * e) + 256 * f (2 * e + 1))

/-- 8 doublewords. -/
def rowD (f : Nat → Nat) : List Cst := rowOf fun e => .w (if e % 2 = 0 then f (e / 2) else 0)

/-- The two rows of the constants `f`. -/
def zrows (f : Nat → Nat) : List (List Cst) := [rowOf fun i => .z (f i), rowOf fun i => .zn (f i)]

/-- The zetas of `NTT` for half `h`, in the order of the layers with `len` of 64, 32, 16, 8, 4 and 2, and
what each register of `ĝ` is multiplied by for `(g₀, g₁ γ)`. -/
def fwdRows (h : Nat) : List (List Cst) :=
  zrows (fun _ => 2 + h) ++ (List.range 2).flatMap (fun j => zrows fun _ => 4 + 2 * h + j) ++
  (List.range 4).flatMap (fun j => zrows fun _ => 8 + 4 * h + j) ++
  (List.range 4).flatMap (fun j => zrows fun e => 16 + 8 * h + 2 * j + e / 8) ++
  (List.range 4).flatMap (fun j => zrows fun e => 32 + 16 * h + 4 * j + e / 4) ++
  (List.range 4).flatMap (fun j => zrows fun e => 64 + 32 * h + 8 * j + e / 2) ++
  (List.range 8).flatMap (fun b => zrows fun e => if e % 2 = 0 then 131 else 132 + 64 * h + 8 * b + e / 2)

/-- The places of the doublewords of a pair of registers in the first three layers of `NTT⁻¹`. -/
def pl2 (d : Nat) : Nat := 8 * (d % 2) + 2 * (d / 2)
def pl4 (d : Nat) : Nat := 8 * (d % 2) + d / 2 % 2 + 4 * (d / 4)
def pl8 (d : Nat) : Nat := 8 * (d % 2) + d / 2

/-- The zetas of `NTT⁻¹` for half `h`, in the order of the layers with `len` of 2, 4, 8, 16, 32 and 64. -/
def invRows (h : Nat) : List (List Cst) :=
  (List.range 4).flatMap (fun j => zrows fun e => 127 - (32 * h + 8 * j + pl2 (e / 2) / 2)) ++
  (List.range 4).flatMap (fun j => zrows fun e => 63 - (16 * h + 4 * j + pl4 (e / 2) / 4)) ++
  (List.range 4).flatMap (fun j => zrows fun e => 31 - (8 * h + 2 * j + pl8 (e / 2) / 8)) ++
  (List.range 4).flatMap (fun j => zrows fun _ => 15 - (4 * h + j)) ++
  (List.range 2).flatMap (fun j => zrows fun _ => 7 - (2 * h + j)) ++ zrows fun _ => 3 - h

/-- The rows of `Compress_d`: `1664 · 2⁻ᵈ`, `2ᵈ` times `2¹⁶` and that times `q⁻¹`, a mask, and 1 and `2ᵈ`. -/
def crows (d : Nat) : List (List Cst) :=
  let z := 2 ^ d * R % 3329
  [rowC (1664 * 1665 ^ d % 3329), rowC z, rowC (z * 62209 % 65536), rowC (2 ^ d - 1),
    rowOf fun e => .w (if e % 2 = 0 then 1 else 2 ^ d)]

/-- The bytes of a table in each half of a register. -/
def twice (l : List Nat) (i : Nat) : Nat := l.getD (i % 16) 128

/-- The first five bytes of each quadword. -/
def five : List Nat := [0, 1, 2, 3, 4, 8, 9, 10, 11, 12]

/-- The bytes with the 11 bits of each of 8 values, from the byte where the first starts. -/
def ix11 (i : Nat) : Nat :=
  [0, 1, 1, 2, 2, 3, 4, 5, 5, 6, 6, 7, 8, 9, 9, 10, 3, 4, 4, 5, 5, 6, 7, 8, 8, 9, 9, 10, 11, 12, 12, 13].getD i 0

/-- The rows of the table, 16 words each:
* 0: `q`; 1: the bytes of each two words exchanged; 2: the order of the doublewords after `NTT⁻¹`;
* 3: `2¹⁶`; 5: 1; 7: `128⁻¹`, and 9: times zeta 1; 11: zeta 1;
* 13 and 67: `fwdRows` of each half; 121 and 159: `invRows` of each half;
* 197: `q⁻¹ mod 2¹⁶`, and 198: `q` in doublewords;
* 199 and 200: 16 values of 12 bits, the bytes and a mask;
* 201: 1664; 202, 209, 216 and 223: `Compress_d` of 10, 11, 4 and 5 bits (`crows`), and what puts its values next
  to each other (`pack`);
* 230 to 234: the words of `m`, each with one bit, 1665, what moves the bit to the top, the places of the words, and 2;
* 235 and 238: values of 10 and 11 bits, moved up to bit 14 (`uFld`); 243 and 246: of 4 and 5 bits (`vFld`);
* 249 and 250: what `Compress₁` compares with; 251: 1 and `2¹²`, for pairs of coefficients, and 252: what puts these
  next to each other; 253: ones. -/
def rows : List (List Cst) :=
  [rowC 3329, rowB fun i => 2 * (i / 2 % 8 ^^^ 1) + i % 2, rowD fun d => 2 * (d % 4) + d / 4] ++
  zrows (fun _ => 131) ++ zrows (fun _ => 128) ++ zrows (fun _ => 129) ++ zrows (fun _ => 130) ++ zrows (fun _ => 1) ++
  fwdRows 0 ++ fwdRows 1 ++ invRows 0 ++ invRows 1 ++
  [rowC 62209, rowD fun _ => 3329, rowB fun i => i % 16 / 4 * 3 + [0, 1, 1, 2].getD (i % 4) 0 + 4 * (i / 16), rowC 4095,
    rowC 1664] ++
  crows 10 ++ [rowD fun d => if d % 2 = 0 then 12 else 0, rowB (twice five)] ++
  crows 11 ++ [rowD fun d => if d % 2 = 0 then 10 else 0, rowD fun d => if d % 4 = 2 then 20 else 0] ++
  crows 4 ++ [rowB fun i => i % 4 * 4 + i % 16 / 4, rowD fun d => d / 2 + 4 * (d % 2)] ++
  crows 5 ++ [rowD fun d => if d % 2 = 0 then 22 else 0,
    rowB fun i => if i < 16 then (if i < 6 then 128 else five.getD (i - 6) 128) else five.getD (i - 16) 128] ++
  [rowOf fun e => .w (2 ^ e), rowC 1665, rowOf fun e => .w (2 ^ (15 - e)), rowB (· % 2), rowC 514] ++
  [rowB fun i => (if i < 16 then 0 else 2) + [0, 1, 1, 2, 2, 3, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9].getD (i % 16) 0,
    rowOf fun e => .w (2 ^ (6 - 2 * (e % 4))), rowC 32736] ++
  [rowB ix11, rowD fun d => if d % 4 = 1 then 1 else 0, rowD fun d => if d % 4 = 2 then 2 else 0,
    rowOf fun e => .w ([32, 4, 1, 32, 8, 1, 32, 4].getD (e % 8) 0), rowC 32752] ++
  [rowB fun i => i / 4, rowOf fun e => .w (15 * 2 ^ (4 * (e % 2))), rowOf fun e => .w (2 ^ (11 - 4 * (e % 2)))] ++
  [rowB fun i => 5 * (i / 2) / 8 + i % 2, rowOf fun e => .w (31 * 2 ^ (5 * e % 8)), rowOf fun e => .w (2 ^ (10 - 5 * e % 8))] ++
  [rowC 832, rowC 2497, rowOf fun e => .w (if e % 2 = 0 then 1 else 4096), rowB fun i => shuf12 (i % 16), rowC 1]

/-- The table. -/
def yTab : List (BitVec 64) := rows.flatMap fun r => (List.range 4).map fun j =>
  BitVec.ofNat 64 ((r.getD (4 * j) default).val + 2 ^ 16 * (r.getD (4 * j + 1) default).val +
    2 ^ 32 * (r.getD (4 * j + 2) default).val + 2 ^ 48 * (r.getD (4 * j + 3) default).val)

/-- The name of the table. -/
def yTbl : String := "VG_MLKEM_ZETAS_AVX2"

/-! ## Instructions -/

def yb (op : VBinOp) (d a b : XReg) : Instr := .vop (.vbin op .l256 d a b)
def ysh (op : XShiftOp) (d a : XReg) (n : BitVec 8) : Instr := .vop (.vshift op .l256 d a n)
def yld (d : XReg) (m : MemOp) : Instr := .vmovdquLoad .l256 d m
def yst (m : MemOp) (r : XReg) : Instr := .vmovdquStore .l256 m r

/-- Row `k` of the table to `d`. -/
def yrow (d : XReg) (k : Nat) : Instr := .vmovdquTbl d { base := .r9, disp := 32 * k } yTbl yTab

/-- Exchanges between two registers. -/
inductive Sh
  /-- The low halves of both, and the high ones. -/
  | lo128 | hi128
  /-- The low quadwords of the halves of both, and the high ones. -/
  | loQ | hiQ
  /-- The low doublewords of the halves of both, alternately, and the high ones. -/
  | loD | hiD
  /-- The first one's quadwords moved up by a doubleword, and down; the second is not used. -/
  | up | down
  /-- The even doublewords of the first, and the odd ones of the second. -/
  | mix
  deriving DecidableEq

def Sh.code (d a b : XReg) : Sh → Instr
  | .lo128 => .vop (.vperm2i128 d a b 0x20)
  | .hi128 => .vop (.vperm2i128 d a b 0x31)
  | .loQ => yb .vpunpcklqdq d a b
  | .hiQ => yb .vpunpckhqdq d a b
  | .loD => yb .vpunpckldq d a b
  | .hiD => yb .vpunpckhdq d a b
  | .up => ysh .psllq d a 32
  | .down => ysh .psrlq d a 32
  | .mix => .vop (.vpblendd .l256 d a b 0xAA)

/-- An operation of the transforms. -/
inductive Op
  /-- Row `k` of the table, and row `k` from `rax` on. -/
  | row (d : XReg) (k : Nat) | rowH (d : XReg) (k : Nat)
  | mov (d a : XReg)
  | sh (s : Sh) (d a b : XReg)
  /-- The bytes, or the doublewords, of `a` at the places in `i`. -/
  | bytes (d a i : XReg) | dwords (d i a : XReg)
  | add (d a b : XReg) | sub (d a b : XReg)
  /-- `b ← b · ζ`, with `t` as a temporary: `Z.mt`. -/
  | mt (b t z zn : XReg)
  /-- A register to place `k`. -/
  | st (k : Nat) (r : XReg)

/-- `b ← b · ζ`, with `t` as a temporary, and `q` in `xmm15`. -/
def mt (b t z zn : XReg) : List Instr :=
  [yb .vpmullw t b zn, yb .vpmulhw b b z, yb .vpmulhw t t .xmm15, yb .vpsubw b b t]

/-- The code, with place `k` at `c k`. -/
def Op.code (c : Nat → MemOp) : Op → List Instr
  | .row d k => [yrow d k]
  | .rowH d k => [.vmovdquTbl d { base := .r9, index := some .rax, disp := 32 * k } yTbl yTab]
  | .mov d a => [.vop (.vmovdqa .l256 d a)]
  | .sh s d a b => [s.code d a b]
  | .bytes d a i => [yb .vpshufb d a i]
  | .dwords d i a => [.vop (.vpermd d i a)]
  | .add d a b => [yb .vpaddw d a b]
  | .sub d a b => [yb .vpsubw d a b]
  | .mt b t z zn => Y.mt b t z zn
  | .st k r => [yst (c k) r]

def codeOf (c : Nat → MemOp) (l : List Op) : List Instr := l.flatMap (Op.code c)

/-! ## Pieces of the transforms, which rename the registers -/

abbrev P := Regs → List Op × Regs

/-- The code of the pieces, one after the other, and the registers after them. -/
def run (m : Regs) : List P → List Op × Regs
  | [] => ([], m)
  | f :: fs => ((f m).1 ++ (run (f m).2 fs).1, (run (f m).2 fs).2)

/-- The registers of half a polynomial, and one that is free. -/
def regs0 : Regs := [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7, .xmm8]

/-- The zetas of row `k` of a half. -/
def zz (k : Nat) : P := fun m => ([.rowH .xmm13 k, .rowH .xmm14 (k + 1)], m)

/-- Butterflies of `NTT` of registers `i` and `j`: the difference is in the free one. -/
def bf (i j : Nat) : P := fun m =>
  ([.mt (m.at j) (m.at 8) .xmm13 .xmm14, .sub (m.at 8) (m.at i) (m.at j), .add (m.at i) (m.at i) (m.at j)],
    (m.set j (m.at 8)).set 8 (m.at j))

/-- Those of `NTT⁻¹`: the sum is in `i`. -/
def gs (i j : Nat) : P := fun m =>
  ([.sub (m.at 8) (m.at j) (m.at i), .add (m.at i) (m.at i) (m.at j), .mt (m.at 8) (m.at j) .xmm13 .xmm14],
    (m.set j (m.at 8)).set 8 (m.at j))

/-- Registers `i` and `j` exchange words: `x` of both to `i`, and `y` to `j`. -/
def xch (x y : Sh) (i j : Nat) : P := fun m =>
  ([.sh x (m.at 8) (m.at i) (m.at j), .sh y (m.at j) (m.at i) (m.at j)], (m.set i (m.at 8)).set 8 (m.at i))

/-- The odd doublewords of `i` are exchanged with the even ones of `j`. -/
def exch (i j : Nat) : P := fun m =>
  let t := m.at 8; let a := m.at i; let b := m.at j
  ([.sh .up t b b, .sh .mix t a t, .sh .down a a a, .sh .mix b a b], (m.set i t).set 8 a)

/-- Register `i` reduced, with 1 in `xmm11` and `xmm12`. -/
def red (i : Nat) : P := fun m => ([.mt (m.at i) (m.at 8) .xmm11 .xmm12], m)

/-- Four pairs of registers in a layer. -/
def layer (f : Nat → List P) : List P := (List.range 4).flatMap f

/-! ## Loops -/

/-- A loop of `n` iterations, with `rax` from 0 in steps of `w`. -/
def axLoop (w n : Nat) (body : List Instr) : Prog isa :=
  .seq (.block [.mov32 .rax (.imm 0)])
    (.loop (.block (body ++ [.alu .add .rax (.imm (BitVec.ofNat 32 w)), .alu .cmp .rax (.imm (BitVec.ofNat 32 (w * n)))])) .ne)

/-- Two registers that are half a polynomial apart. -/
def two (o : Reg) (k : Nat) : MemOp := ax o (256 * k)

/-- The eight registers of half a polynomial, and those of the second half of a factor. -/
def eight (o : Reg) (k : Nat) : MemOp := at_ o (if k < 8 then 32 * k else 256 + 32 * k)

def load8 (p : Reg) : List Instr := (List.range 8).map fun b => yld (regs0.at b) (eight p b)

/-! ## `NTT` -/

/-- The first layer, with zeta 1 in `xmm13` and `xmm14`. -/
def fwd1 : List Op := [.mt .xmm1 .xmm2 .xmm13 .xmm14, .sub .xmm3 .xmm0 .xmm1, .add .xmm0 .xmm0 .xmm1, .st 0 .xmm0, .st 1 .xmm3]

/-- The six others, of the eight registers of a half. -/
def nttL : List P :=
  [zz 13, bf 0 4, bf 1 5, bf 2 6, bf 3 7, zz 15, bf 0 2, bf 1 3, zz 17, bf 4 6, bf 5 7] ++
  layer (fun j => [zz (19 + 2 * j), bf (2 * j) (2 * j + 1)]) ++
  layer (fun j => [xch .lo128 .hi128 (2 * j) (2 * j + 1), zz (27 + 2 * j), bf (2 * j) (2 * j + 1)]) ++
  layer (fun j => [xch .loQ .hiQ (2 * j) (2 * j + 1), zz (35 + 2 * j), bf (2 * j) (2 * j + 1)]) ++
  layer (fun j => [exch (2 * j) (2 * j + 1), zz (43 + 2 * j), bf (2 * j) (2 * j + 1)]) ++
  layer (fun j => [xch .loD .hiD (2 * j) (2 * j + 1), xch .lo128 .hi128 (2 * j) (2 * j + 1)])

/-- Register `b` of a half of `ĝ`: `(g₀, g₁ γ)` and `(g₁, g₀)`, times `2¹⁶` (in `xmm11` and `xmm12`), with row 1 in `xmm10`. -/
def outG (b : Nat) : P := fun m =>
  let x := m.at b; let t := m.at 8
  ([.mov .xmm9 x, .rowH .xmm13 (51 + 2 * b), .rowH .xmm14 (52 + 2 * b), .mt .xmm9 t .xmm13 .xmm14, .st b .xmm9,
    .mt x t .xmm11 .xmm12, .bytes x x .xmm10, .st (8 + b) x], m)

/-- Register `b` of a half. -/
def outW (b : Nat) : P := fun m => ([.st b (m.at b)], m)

def fwdG : List Op := (run regs0 (nttL ++ (List.range 8).map outG)).1
def fwdW : List Op := (run regs0 (nttL ++ (List.range 8).map outW)).1

/-- The rows of a half's zetas of `NTT`, and of `NTT⁻¹`. -/
def sF : Nat := 54
def sI : Nat := 38

/-- `NTT` of the polynomial of words at `p` to `o`, with the code `l` of the halves; `o` is 512 more after it. -/
def ntt (l : List Op) (p o : Reg) : Prog isa :=
  .seq (.block [yrow .xmm13 11, yrow .xmm14 12]) <|
  .seq (axLoop 32 8 (yld .xmm0 (two p 0) :: yld .xmm1 (two p 1) :: codeOf (two o) fwd1)) <|
  axLoop (32 * sF) 2 (load8 o ++ codeOf (eight o) l ++ [.alu .add o (.imm 256)])

/-- The constants of `outG`. -/
def gRows : List Instr := [yrow .xmm10 1, yrow .xmm11 3, yrow .xmm12 4]

/-- A polynomial of words at `[rcx]` to its transform at `[r11]`, and the next ones. -/
def nttB (l : List Op) : Prog isa :=
  .seq (ntt l .rcx .r11) (.block [.alu .add .rcx (.imm 512), .alu .add .r11 (.imm 512)])

/-! ## `NTT⁻¹` -/

/-- The first six layers, of the eight registers of a half, with 1 in `xmm11` and `xmm12`. -/
def invL : List P :=
  layer (fun j => [exch (2 * j) (2 * j + 1), zz (121 + 2 * j), gs (2 * j) (2 * j + 1)]) ++
  layer (fun j => [xch .loQ .hiQ (2 * j) (2 * j + 1), zz (129 + 2 * j), gs (2 * j) (2 * j + 1)]) ++
  layer (fun j => [xch .lo128 .hi128 (2 * j) (2 * j + 1), zz (137 + 2 * j), gs (2 * j) (2 * j + 1), red (2 * j)]) ++
  layer (fun j => [exch (2 * j) (2 * j + 1), zz (145 + 2 * j), gs (2 * j) (2 * j + 1)]) ++
  [zz 153, gs 0 2, gs 1 3, zz 155, gs 4 6, gs 5 7, zz 157, gs 0 4, gs 1 5, gs 2 6, gs 3 7, red 0]

def inv6 : List Op := (run regs0 (invL ++ (List.range 8).map outW)).1

/-- The last layer, with the scaling by `128⁻¹` (in `xmm11` and `xmm12`, and times zeta 1 in `xmm13` and `xmm14`),
and the doublewords in order (row 2 in `xmm10`). -/
def inv1 : List Op :=
  [.sub .xmm2 .xmm1 .xmm0, .add .xmm0 .xmm0 .xmm1, .mt .xmm0 .xmm3 .xmm11 .xmm12, .mt .xmm2 .xmm3 .xmm13 .xmm14,
    .dwords .xmm0 .xmm10 .xmm0, .dwords .xmm2 .xmm10 .xmm2, .st 0 .xmm0, .st 1 .xmm2]

/-- `NTT⁻¹` of the polynomial of words at `rdi`, in place. -/
def nttInv : Prog isa :=
  .seq (.block [yrow .xmm11 5, yrow .xmm12 6]) <|
  .seq (axLoop (32 * sI) 2 (load8 .rdi ++ codeOf (eight .rdi) inv6 ++ [.alu .add .rdi (.imm 256)])) <|
  .seq (.block [.alu .sub .rdi (.imm 512), yrow .xmm10 2, yrow .xmm11 7, yrow .xmm12 8, yrow .xmm13 9, yrow .xmm14 10]) <|
  axLoop 32 8 (yld .xmm0 (two .rdi 0) :: yld .xmm1 (two .rdi 1) :: codeOf (two .rdi) inv1)

/-! ## Products -/

/-- A term of a row, the products of `xmm0` and the factor at `g`, added to the sums in `xmm3` and `xmm4`, or stored there. -/
def term (g : Reg) (o : Nat) (first : Bool) : List Instr :=
  if first then [.vbinLoad .vpmaddwd .l256 .xmm3 .xmm0 (ax g o), .vbinLoad .vpmaddwd .l256 .xmm4 .xmm0 (ax g (o + 512))]
  else [.vbinLoad .vpmaddwd .l256 .xmm1 .xmm0 (ax g o), .vbinLoad .vpmaddwd .l256 .xmm2 .xmm0 (ax g (o + 512)),
    yb .vpaddd .xmm3 .xmm3 .xmm1, yb .vpaddd .xmm4 .xmm4 .xmm2]

/-- The sums reduced, to `xmm0`. -/
def sums : List Instr :=
  [yb .vpmullw .xmm1 .xmm3 .xmm13, yb .vpmullw .xmm2 .xmm4 .xmm13, yb .vpmaddwd .xmm1 .xmm1 .xmm14,
    yb .vpmaddwd .xmm2 .xmm2 .xmm14, yb .vpsubd .xmm3 .xmm3 .xmm1, yb .vpsubd .xmm4 .xmm4 .xmm2,
    ysh .psrld .xmm3 .xmm3 16, .vop (.vpblendw .l256 .xmm0 .xmm3 .xmm4 0xAA)]

/-- The constants of `sums`. -/
def tRows : List Instr := [yrow .xmm13 197, yrow .xmm14 198]

/-- The terms of a row of `k` polynomials, of which `ld j` loads 16 coefficients of the first factor to `xmm0`. -/
def terms (ld : Nat → List Instr) (k : Nat) : List Instr :=
  (List.range k).flatMap fun j => ld j ++ term .r8 (1024 * j) (j == 0)

/-- The sum of the products of the `k` polynomials of words from `rsi`, and the factors from `r8`, to `[rdi]`. -/
def row (sa k : Nat) : Prog isa :=
  axLoop 32 16 (terms (fun j => [yld .xmm0 (ax .rsi (sa * j))]) k ++ sums ++ [yst (ax .rdi 0) .xmm0])

end VG.Impl.MlKem.X86_64.Y
