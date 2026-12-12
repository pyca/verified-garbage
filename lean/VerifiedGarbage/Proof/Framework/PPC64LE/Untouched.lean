module

public import VerifiedGarbage.Proof.Framework.PPC64LE.Inline
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint

/-!
# PPC64LE: code that writes none of a set of registers

`avoids rs i`: instruction `i` writes no register of the set `rs` (a
`RegSet`, which the kernel tests with `Nat` arithmetic). Checking it on every
instruction of code (`Code.allInstrs`) is several times faster for the
kernel than `rs.all fun r => !clobbers i r` with a list, which compares
each destination with each register (`nv_of_avoids`).
-/

@[expose] public section

namespace VG.PPC64LE

/-- Instruction `i` writes no register of `rs`. -/
def avoids (rs : RegSet Reg) (i : Instr) : Bool :=
  (dsts i).all fun d => !rs.mem d

theorem nv_of_avoids {c : Prog isa} {rs : List Reg}
    (h : c.allInstrs (avoids (RegSet.ofList rs)) = true) :
    ∀ r ∈ rs, ∀ i ∈ instrs c, clobbers i r = false := by
  rw [Code.allInstrs_eq] at h
  intro r hr i hi
  have hm : (RegSet.ofList rs).mem r = true := RegSet.mem_ofList.mpr hr
  exact clobbers_eq_false_of_all (List.all_eq_true.mp h i hi) (by simp [hm])

end VG.PPC64LE
