module

public import VerifiedGarbage.Impl.Fe48.X86_64.HalfC
public import VerifiedGarbage.Impl.Fe48.X86_64.P384NCode

/-!
# P-384 on x86-64 with AVX512_IFMA: the steps of the comb of eight lanes

The steps (`Op`) between slots of eight limbs of 64 bytes, slot `s` at `WIN + 512 s` of the working space: products, sums of
lanes' multiples, and chords. Each does the same in both 256-bit halves of the `zmm` registers (`HalfC.lean`); only a swap
moves a slot's halves. The products are those of `P384NCode.lean`. The masks of four lanes in use, `masks`, stay in
`k1`-`k6`. Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384Half

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Impl.Fe48.X86_64.HalfC

def WIN : Nat := 2240

/-- Slot `s`'s place. -/
def slot (s : Nat) : Nat := WIN + 512 * s

/-- A term of a sum: `c` times the slot `s`, its lane `p / 4 ^ k % 4` in lane `k`, added in the lanes `m`, or, for `rep`, in place of
what is there. -/
structure Tm8 where
  s : Nat
  p : Nat := 228
  m : Nat := 15
  c : Int := 1
  rep : Bool := false
  deriving DecidableEq

/-- A sum into the slot `d`, from the first term in every lane, or (`bias`) from the multiple of the prime. -/
structure Sum8 where
  d : Nat
  bias : Bool
  ts : List Tm8
  deriving DecidableEq

/-- A step. -/
inductive Op where
  | sel (a i : Nat)
  | st (o : Nat)
  /-- The entry `b` in the registers and `a` in the slot `a`: `b - a` there, and `a + b` to the slot `u`. -/
  | pair (a u : Nat)
  /-- The entry `b` in the registers and `a` in the slot `a`: `a + b` there, and `b - a` times the slot `l` there. -/
  | rise (a l : Nat)
  /-- `x = s² - w` to `w` and `s (2 s² - 3 w) + n q` to `n`. -/
  | chord (s w n q : Nat)
  | mul (a b o : Nat)
  | sqr (a o : Nat)
  | lin (l : List Sum8)
  | swap (a o : Nat)

/-! ## Products -/

def mulZ : List Instr := P384N.mulNI.flatMap wideI
def sqrZ : List Instr := P384N.sqrNI.flatMap wideI

/-- The products of what is in the registers. -/
def core (s : Bool) : Prog isa :=
  .call (if s then "vg_p384_sqr8_ifma" else "vg_p384_mul8_ifma") (.block (if s then sqrZ else mulZ))

/-- The slot at `r` to the registers from `b`, and back. -/
def ld (b : Nat) (r : Reg) : List Instr := (List.range 8).map fun j => .e5Load (vreg (b + j)) (at_ r (64 * j))
def st (r : Reg) : List Instr := (List.range 8).map fun j => .e5Store (at_ r (64 * j)) (vreg j)

/-- Limb `j` of the multiple of the prime. -/
def bcB (d j : Nat) : Instr := .emem .vpbroadcastq (vreg d) (at_ .r10 (304 + 8 * j))

def add (d a b : Nat) : Instr := .e5op (.bin .vpaddq (vreg d) (vreg a) (vreg b))
def sub (d a b : Nat) : Instr := .e5op (.bin .vpsubq (vreg d) (vreg a) (vreg b))
def dbl (d a : Nat) : Instr := .e5op (.shift .vpsllq (vreg d) (vreg a) 1)

/-- The parts of a step's code: straight-line code and products. -/
inductive Part where
  | code (is : List Instr)
  | core (s : Bool)

def Part.prog : Part → Prog isa
  | .code is => .block is
  | .core s => P384Half.core s

def parts : List Part → Prog isa
  | [] => .block []
  | [p] => p.prog
  | p :: l => .seq p.prog (parts l)

/-- A function's parts, whose pointers are the slots `ls`. -/
structure Fun8 where
  name : String
  ls : List (Reg × Nat)
  ps : List Part

def leas (l : List (Reg × Nat)) : List Instr := l.map fun p => .lea p.1 (at_ .rdi (slot p.2))

def Fun8.prog (f : Fun8) : Prog isa := .seq (.block (leas f.ls)) (.call f.name (parts f.ps))

def stF (o : Nat) : Fun8 := ⟨"vg_p384_store8_ifma", [(.r8, o)], [.code (st .r8)]⟩

def pairF (a u : Nat) : Fun8 := ⟨"vg_p384_pair8_ifma", [(.r8, a), (.rcx, u)], [.code ((List.range 8).flatMap fun j =>
  [.e5Load (vreg 8) (at_ .r8 (64 * j)), bcB 9 j, sub 9 9 8, add 9 9 j, add 8 8 j, .e5Store (at_ .r8 (64 * j)) (vreg 9),
    .e5Store (at_ .rcx (64 * j)) (vreg 8)])]⟩

def riseF (a l : Nat) : Fun8 := ⟨"vg_p384_rise8_ifma", [(.r8, a), (.rcx, l)], [.code (((List.range 8).flatMap fun j =>
  [.e5Load (vreg 16) (at_ .r8 (64 * j)), bcB 17 j, sub 17 17 16, add 16 16 j, add j 17 j, .e5Store (at_ .r8 (64 * j)) (vreg 16)]) ++
    ld 8 .rcx), .core false, .code (st .rcx)]⟩

def chordF (s w n q : Nat) : Fun8 := ⟨"vg_p384_chord8_ifma", [(.r8, s), (.rcx, w), (.rdx, n), (.rbx, q)],
  [.code (ld 0 .rdx ++ ld 8 .rbx), .core false, .code (st .rdx ++ ld 0 .r8), .core true,
    .code (((List.range 8).flatMap fun j => [.e5Load (vreg 16) (at_ .rcx (64 * j)), sub 17 j 16, .e5Store (at_ .rcx (64 * j)) (vreg 17),
      dbl 17 17, bcB 18 j, sub 18 18 16, add (8 + j) 17 18]) ++ ld 0 .r8),
    .core false,
    .code ((List.range 8).flatMap fun j => [.e5Load (vreg 16) (at_ .rdx (64 * j)), add 16 16 j, .e5Store (at_ .rdx (64 * j)) (vreg 16)])]⟩

def mulF (a b o : Nat) : Fun8 := ⟨"vg_p384_mul8_slot_ifma", [(.r8, a), (.rcx, b), (.rdx, o)],
  [.code (ld 0 .r8 ++ ld 8 .rcx), .core false, .code (st .rdx)]⟩

def sqrF (a o : Nat) : Fun8 := ⟨"vg_p384_sqr8_slot_ifma", [(.r8, a), (.rdx, o)], [.code (ld 0 .r8), .core true, .code (st .rdx)]⟩

/-! ## Sums -/

/-- The masks of four lanes, in `k1`-`k6`. -/
def masks : List (KReg × Nat) := [(.k1, 1), (.k2, 2), (.k3, 4), (.k4, 8), (.k5, 3), (.k6, 12)]

def kOf (m : Nat) : KReg := ((masks.find? fun p => p.2 == m).map Prod.fst).getD .k0

/-- A limb of the slot `s`, the pass's `rax` 8 more than its offset in a row of words. -/
def atL (s : Nat) : MemOp := { base := .rdi, index := some .rax, scale := 8, disp := (slot s : Int) - 64 }
def atB : MemOp := { base := .r10, index := some .rax, scale := 1, disp := 304 - 8 }

/-- The registers of what the sums read: the slots, their permutations, their multiples (from `zmm31` down). -/
def srcs (l : List Sum8) : List (Nat × Nat × Nat) :=
  let ts := l.flatMap Sum8.ts
  let a := (ts.map fun t => (t.s, 228, 1)).eraseDups
  let b := ((ts.filter fun t => t.p != 228).map fun t => (t.s, t.p, 1)).eraseDups
  let c := ((ts.filter fun t => t.c.natAbs != 1).map fun t => (t.s, t.p, t.c.natAbs)).eraseDups
  a ++ b ++ c

def regOf (S : List (Nat × Nat × Nat)) (s p c : Nat) : Nat := 31 - S.idxOf (s, p, c)

def srcI (S : List (Nat × Nat × Nat)) (e : Nat × Nat × Nat) : List Instr :=
  let d := regOf S e.1 e.2.1 e.2.2
  let r := regOf S e.1 e.2.1 1
  if e.2.2 = 3 then [dbl d r, add d d r] else if e.2.2 = 4 then [.e5op (.shift .vpsllq (vreg d) (vreg r) 2)] else
  if e.2.2 = 2 then [dbl d r] else if e.2.1 ≠ 228 then [.e5op (.vpermq (vreg d) (vreg (regOf S e.1 228 1)) (BitVec.ofNat 8 e.2.1))] else
  [.e5Load (vreg d) (atL e.1)]

/-- A term into `zmm d`, with `zmm z` zero. -/
def termI (S : List (Nat × Nat × Nat)) (d z : Nat) (t : Tm8) : Instr :=
  let r := regOf S t.s t.p t.c.natAbs
  let a := if t.rep then z else d
  let op := if t.c < 0 then EBinOp.vpsubq else .vpaddq
  if t.m = 15 then .e5op (.bin op (vreg d) (vreg a) (vreg r)) else .ekop (.bin op (vreg a) (vreg r)) (vreg d) (kOf t.m) false

/-- A sum, in `zmm d`, stored. -/
def sumI (S : List (Nat × Nat × Nat)) (d z : Nat) (o : Sum8) : List Instr :=
  let f := match o.bias, o.ts with
    | true, ts => (.emem .vpbroadcastq (vreg d) atB) :: ts.map (termI S d z)
    | false, t :: ts => .e5op (.vmovdqa64 (vreg d) (vreg (regOf S t.s t.p t.c.natAbs))) :: ts.map (termI S d z)
    | _, _ => []
  f ++ [.e5Store (atL o.d) (vreg d)]

/-- A limb of the sums: all are read before one is written. -/
def limbI (l : List Sum8) : List Instr :=
  let S := srcs l
  S.flatMap (srcI S) ++ (if l.any fun o => o.ts.any Tm8.rep then [.e5op (.bin .vpxorq (vreg 2) (vreg 2) (vreg 2))] else []) ++
    l.zipIdx.flatMap fun (o, i) => sumI S i 2 o

/-- The sums, limb by limb. -/
def linC (l : List Sum8) : Prog isa := .seq (.block [.mov32 .rax (.imm 64)]) (HalfC.limbs (limbI l))

/-! ## Swaps -/

/-- The slot at `r8` with its halves changed, to the one at `rdx`. -/
def swapB : List Instr := (List.range 8).flatMap fun j =>
  [.evLoad (vreg 0) (at_ .r8 (64 * j)), .evLoad (vreg 1) (at_ .r8 (64 * j + 32)),
    .evStore (at_ .rdx (64 * j)) (vreg 1), .evStore (at_ .rdx (64 * j + 32)) (vreg 0)]

def swapC (a o : Nat) : Prog isa :=
  .seq (.block [.lea .r8 (at_ .rdi (slot a)), .lea .rdx (at_ .rdi (slot o))]) (.call "vg_p384_swap8_ifma" (.block swapB))

end VG.Impl.Fe48.X86_64.P384Half
