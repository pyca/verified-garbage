module

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSBase
public import VerifiedGarbage.Proof.Framework.X86.RelCT
import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.ForsSBase
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, its blocks

The straight-line blocks of `forsSign` (`Impl/SlhDsa/X86/Fors.lean`), split
where a register loaded from memory becomes an address (`treeSig` loads the
signature's pointer), and the taint analysis of each from the registers the
proof shows to be public in both runs, for each parameter set: the
immediates are symbolic, but the number of words a block copies is not.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86 (Layout setField copyWords scr)
open VG.Impl.SlhDsa.X86.Fors

variable (p : Params)

/-- The layout of `p`. -/
abbrev LL : Layout := Impl.SlhDsa.X86.Shake.layout p

/-! ## The blocks -/

/-- The leaves' first block: their indices, addresses and `SK.seed`. -/
def bL1 : List Instr :=
  leafIdx p.a ++ (List.range 4).flatMap (fun k' => leafAdrs (LL p) 6 k' ++
    copyWords .ebx (Layout.laneA k' + (LL p).msgOff) .ebx Layout.oSkSeed ((LL p).n / 4))

/-- The capture of the private key values and the type `FORS_TREE`. -/
def bL3 : List Instr :=
  (List.range 4).flatMap (captureSk (LL p)) ++
    (List.range 4).flatMap (fun k' => setField .ebx (Layout.laneA k' + (LL p).adrsOff + 16) 3)

/-- The leaves to the nodes, and the next group. -/
def bL5 : List Instr :=
  [.mov .edx (.reg .edi), .alu .and .edx (.imm (BitVec.ofNat 32 (2 ^ s p.a - 1)))] ++ Impl.SlhDsa.X86.mulN (LL p).n .edx ++
    [.alu .add .edx (.reg .ebx)] ++
    (List.range 4).flatMap (fun k' =>
      copyWords .edx (Layout.oN + (LL p).n * k') .ebx (Layout.laneA k' + (LL p).msgOff) ((LL p).n / 4)) ++
    [.alu .add .edi (.imm 4), .mov .eax (.reg .edi), .alu .and .eax (.imm (BitVec.ofNat 32 (2 ^ s p.a - 1))), .alu .cmp .eax (.imm 0)]

theorem leafBody_eq (nm : String) (t4 : Prog isa) :
    leafBody (LL p) p.a nm t4 =
      .seq (.block (bL1 p)) (.seq (Impl.SlhDsa.X86.thashCall nm t4 Layout.oA Layout.strideA (2 * p.n + 32))
        (.seq (.block (treeSig (LL p) p.a ++ bL3 p))
          (.seq (Impl.SlhDsa.X86.thashCall nm t4 Layout.oA Layout.strideA (2 * p.n + 32)) (.block (bL5 p))))) := by
  simp only [leafBody, bL1, bL3, bL5, List.append_assoc]; rfl

/-! ## Their taint analyses -/

section
variable {p}

theorem t_bL1 (hp : PSet p) :
    (sseTaint.check (τr [.esp, .ebx, .esi, .edi]) (.block (bL1 p)) (.block [] 1024)).isSome = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

theorem t_treeSig :
    (sseTaint.check (τr [.esp, .ebx, .esi]) (.block (treeSig (LL p) p.a)) (.block [] 1024)).isSome = true := by
  rfl

theorem t_bL3 (hp : PSet p) :
    (sseTaint.check (τr [.esp, .ebx, .edx]) (.block (bL3 p)) (.block [] 1024)).isSome = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

theorem t_bL5 (hp : PSet p) :
    (sseTaint.check (τr [.esp, .ebx, .edi]) (.block (bL5 p)) (.block [] 1024)).isSome = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

end

end VG.Proof.SlhDsa.X86.ForsS
