module

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSCode
import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.ForsSCode
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, the blocks around the leaves

The straight-line blocks of the subtrees, the heights above them, the trees,
the indices and the public key (`Impl/SlhDsa/X86/Fors.lean`), split where a
register loaded from memory becomes an address (`treeSig` loads the
signature's pointer), and the taint analysis of each from the registers the
proof shows to be public in both runs, for each parameter set.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86 (Layout setField setFieldM copyWords scr mulN)
open VG.Impl.MlKem.X86 (at_ callWith)
open VG.Impl.SlhDsa.X86.Fors

variable (p : Params)

/-! ## The subtrees -/

/-- The leaves leave `edi` at the next subtree's first leaf; `u·2^s` to
variable 1. -/
def bH0 : List Instr := [.alu .sub .edi (.imm (BitVec.ofNat 32 (2 ^ s p.a))), .store (var 1) .edi]

/-- The subtree's parameters of `levels`. -/
def bH1 : List Instr :=
  [.mov .ecx (.reg .esi), .imul3 .ecx .ecx (BitVec.ofNat 32 (2 ^ p.a)), .alu .add .ecx (.reg .edi),
    .shift .shr .ecx 1] ++
  Impl.SlhDsa.X86.Tree.setParams (.mem (var 0)) (.reg .edi) (.reg .ecx) (.imm 3) (.mem aKp)

/-- The arguments of `levels`, after the tree's signature. -/
def bH2 : List Instr :=
  [.mov .edi (.reg .edx), .alu .add .edi (.imm (BitVec.ofNat 32 (LL p).n))] ++
    scr .eax Layout.oN ++ [.mov .ecx (.imm (BitVec.ofNat 32 (2 ^ s p.a))), .mov .edx (.imm 0)]

/-- The subtree's root to the subtree roots. -/
def bH3 : List Instr :=
  [.mov .edx (.reg .edi)] ++ (if s p.a = 0 then [] else [.shift .shr .edx (s p.a)]) ++ mulN (LL p).n .edx ++
    [.alu .add .edx (.reg .ebx)] ++ copyWords .edx Layout.oRoots .ebx Layout.oN ((LL p).n / 4)

/-- The next subtree. -/
def bSE : List Instr :=
  [.alu .add .edi (.imm (BitVec.ofNat 32 (2 ^ s p.a))), .alu .cmp .edi (.imm (BitVec.ofNat 32 (2 ^ p.a)))]

theorem subtreeHeights_eq (nm lv : String) (t4 : Prog isa) :
    subtreeHeights (LL p) p.a nm lv t4 =
      .seq (.block (bH0 p ++ (bH1 p ++ (treeSig (LL p) p.a ++ bH2 p))))
        (.seq (callWith [.edi, .edx, .ecx, .eax] lv (Impl.SlhDsa.X86.Tree.levels (LL p) nm t4))
          (.seq (.block [.mov .edi (.mem (var 1))]) (.block (bH3 p)))) := by
  simp only [subtreeHeights, bH0, bH1, bH2, bH3, List.append_assoc, List.cons_append, List.nil_append]

theorem subtreeBody_eq (nm lv : String) (t4 : Prog isa) :
    subtreeBody (LL p) p.a nm lv t4 =
      .seq (.loop (leafBody (LL p) p.a nm t4) .ne) (.seq (subtreeHeights (LL p) p.a nm lv t4) (.block (bSE p))) := rfl

/-! ## The heights above the subtrees -/

/-- The subtree roots to the nodes, and the parameters of `levels`. -/
def bT1 : List Instr :=
  copyWords .ebx Layout.oN .ebx Layout.oRoots (2 ^ (p.a - s p.a) * (LL p).n / 4) ++
    [.mov .eax (.mem (var 0)), .shift .shr .eax (s p.a), .mov .ecx (.reg .esi)] ++
    (if p.a - s p.a - 1 = 0 then [] else [.imul3 .ecx .ecx (BitVec.ofNat 32 (2 ^ (p.a - s p.a - 1)))]) ++
    Impl.SlhDsa.X86.Tree.setParams (.reg .eax) (.imm 0) (.reg .ecx) (.imm 3) (.mem aKp)

/-- The arguments of `levels`, after the tree's signature. -/
def bT2 : List Instr :=
  [.mov .edi (.reg .edx), .alu .add .edi (.imm (BitVec.ofNat 32 ((LL p).n + s p.a * (LL p).n)))] ++
    scr .eax Layout.oN ++
    [.mov .ecx (.imm (BitVec.ofNat 32 (2 ^ (p.a - s p.a)))), .mov .edx (.imm (BitVec.ofNat 32 (s p.a)))]

/-- The tree's root to lane 0 of the lanes `B`. -/
def bT3 : List Instr :=
  [.mov .edx (.reg .esi)] ++ mulN (LL p).n .edx ++ [.alu .add .edx (.reg .ebx)] ++
    copyWords .edx (Layout.laneB 0 + (LL p).msgOff) .ebx (rootOff p.a) ((LL p).n / 4)

theorem topHeights_lt (nm lv : String) (t4 : Prog isa) (h : s p.a < p.a) :
    topHeights (LL p) p.a nm lv t4 =
      .seq (.seq (.block (bT1 p ++ (treeSig (LL p) p.a ++ bT2 p)))
          (callWith [.edi, .edx, .ecx, .eax] lv (Impl.SlhDsa.X86.Tree.levels (LL p) nm t4)))
        (.block (bT3 p)) := by
  simp only [topHeights, ite_eq_left h, bT1, bT2, bT3, List.append_assoc, List.cons_append, List.nil_append]

theorem topHeights_ge (nm lv : String) (t4 : Prog isa) (h : ¬ s p.a < p.a) :
    topHeights (LL p) p.a nm lv t4 = .seq (.block []) (.block (bT3 p)) := by
  simp only [topHeights, ite_eq_right h, bT3, List.append_assoc, List.cons_append, List.nil_append]

/-! ## The trees -/

/-- The tree's index to variable 0. -/
def bR1 : List Instr :=
  [.mov .eax (.reg .esi), .imul3 .eax .eax 8, .alu .add .eax (.reg .ebx), .mov .eax (.mem (at_ .eax Layout.oFidx)),
    .store (var 0) .eax]

/-- The tree's signature zeroed, and subtree 0. -/
def bR2 : List Instr :=
  Impl.SlhDsa.X86.zeroWords .edx 0 ((p.a + 1) * (LL p).n / 4) ++ [.mov .edi (.imm 0)]

/-- The next tree. -/
def bRE : List Instr := [.alu .add .esi (.imm 1), .alu .cmp .esi (.imm (BitVec.ofNat 32 p.k))]

theorem treeBody_eq (nm lv : String) (t4 : Prog isa) :
    treeBody (LL p) p.a p.k nm lv t4 =
      .seq (.block (bR1 ++ (treeSig (LL p) p.a ++ bR2 p)))
        (.seq (.loop (subtreeBody (LL p) p.a nm lv t4) .ne) (.seq (topHeights (LL p) p.a nm lv t4) (.block (bRE p)))) := by
  simp only [treeBody, bR1, bR2, bRE, List.cons_append, List.nil_append]

/-! ## The public key -/

/-- The address of `T_k`. -/
def bP1 : List Instr :=
  setField .ebx (Layout.laneB 0 + (LL p).adrsOff + 16) 4 ++
    setFieldM .ebx (Layout.laneB 0 + (LL p).adrsOff + 20) .esp (20 + 4 * 1) ++
    setField .ebx (Layout.laneB 0 + (LL p).adrsOff + 24) 0 ++ setField .ebx (Layout.laneB 0 + (LL p).adrsOff + 28) 0

/-- The public key to `oMsg`. -/
def bP2 : List Instr := copyWords .ebx Layout.oMsg .ebx (Layout.laneB 0 + (LL p).msgOff) ((LL p).n / 4)

theorem pkFors_eq (nm : String) (t4 : Prog isa) :
    pkFors (LL p) p.k nm t4 =
      .seq (.block (bP1 p)) (.seq (Impl.SlhDsa.X86.thashCall nm t4 Layout.oB Layout.strideB (p.n + 32 + p.k * p.n))
        (.block (bP2 p))) := rfl

/-! ## Their taint analyses -/

section
variable {p}

theorem t_reload :
    (sseTaint.check (τr [.esp, .ebx, .esi]) (.block [.mov .edi (.mem (var 1))]) (.block [] 1024)).isSome = true := by
  rfl

theorem t_bH0 (hp : PSet p) :
    (sseTaint.check (τr [.esp, .ebx, .esi, .edi]) (.block (bH0 p)) (.block [] 1024)).isSome = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

theorem t_bH1 (hp : PSet p) :
    (sseTaint.check (τr [.esp, .ebx, .esi, .edi]) (.block (bH1 p)) (.block [] 1024)).isSome = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

theorem t_bH2 (hp : PSet p) :
    (sseTaint.check (τr [.esp, .ebx, .esi, .edx]) (.block (bH2 p)) (.block [] 1024)).isSome = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

theorem t_bH3 (hp : PSet p) :
    (sseTaint.check (τr [.esp, .ebx, .esi, .edi]) (.block (bH3 p)) (.block [] 1024)).isSome = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

theorem t_bSE (hp : PSet p) :
    (sseTaint.check (τr [.esp, .ebx, .esi, .edi]) (.block (bSE p)) (.block [] 1024)).isSome = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

theorem t_bT1 (hp : PSet p) :
    (sseTaint.check (τr [.esp, .ebx, .esi]) (.block (bT1 p)) (.block [] 1024)).isSome = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

theorem t_bT2 (hp : PSet p) :
    (sseTaint.check (τr [.esp, .ebx, .esi, .edx]) (.block (bT2 p)) (.block [] 1024)).isSome = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

theorem t_bT3 (hp : PSet p) :
    (sseTaint.check (τr [.esp, .ebx, .esi]) (.block (bT3 p)) (.block [] 1024)).isSome = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

theorem t_nil : (sseTaint.check (τr [.esp, .ebx, .esi]) (.block []) (.block [] 1024)).isSome = true := by
  rfl

theorem t_bR1 :
    (sseTaint.check (τr [.esp, .ebx, .esi]) (.block bR1) (.block [] 1024)).isSome = true := by
  rfl

theorem t_bR2 (hp : PSet p) :
    (sseTaint.check (τr [.esp, .ebx, .esi, .edx]) (.block (bR2 p)) (.block [] 1024)).isSome = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

theorem t_bRE (hp : PSet p) :
    (sseTaint.check (τr [.esp, .ebx, .esi]) (.block (bRE p)) (.block [] 1024)).isSome = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

theorem t_indices (hp : PSet p) :
    (sseTaint.check (τr [.esp, .ebx]) (.block (indices p.a p.k)) (.block [] 1024)).isSome = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

theorem t_bP1 (hp : PSet p) :
    (sseTaint.check (τr [.esp, .ebx]) (.block (bP1 p)) (.block [] 1024)).isSome = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

theorem t_bP2 (hp : PSet p) :
    (sseTaint.check (τr [.esp, .ebx]) (.block (bP2 p)) (.block [] 1024)).isSome = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

end

end VG.Proof.SlhDsa.X86.ForsS
