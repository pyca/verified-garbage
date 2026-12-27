module

public import VerifiedGarbage.Proof.RsaKeyGen.X86.Mod64Shift
public import VerifiedGarbage.Proof.Mont.X86.Words
import VerifiedGarbage.Proof.Mont.X86.WordOps
import VerifiedGarbage.Proof.Mont.X86.Instr

/-! # Native subtraction supplies the 64-bit borrow and combined selection mask -/

@[expose] public section
namespace VG.Proof.RsaKeyGen.X86.Mod64
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.RsaKeyGen.X86.Mod64

theorem sub_rel (a b : BitVec 32) :
    (a - b).toNat + b.toNat = a.toNat + 2 ^ 32 * (decide (a.toNat < b.toNat)).toNat := by
  have H := sbb_rel a b false
  simpa only [show (BitVec.ofBool false).setWidth 32 = 0#32 from rfl, BitVec.sub_zero,
    Bool.toNat_false, Nat.add_zero] using H

theorem subtract_ok {s : State} {base : Addr} {size exponent : Nat}
    (scratch : Scr s base size) (fit : exponent + 8 ≤ size) :
    WP isa (.block (subtract exponent)) s fun t =>
      (∃ borrow : Bool,
        t.gpr .edx = (s.gpr .edx + 0#32 + (BitVec.ofBool borrow).setWidth 32) - 1 ∧
        ∃ difference, difference < 2 ^ 64 ∧ difference + pair (s.mem.readW (off base exponent) 32)
          (s.mem.readW (off base (exponent + 4)) 32) =
          pair (s.gpr .ecx) (s.gpr .ebx) + 2 ^ 64 * borrow.toNat) ∧
      t.mem = s.mem ∧ Keeps [.eax, .edx] s t := by
  unfold subtract
  refine wp_movS rfl fun a A cfA => ?_
  have readLo := readSrc_sc (scratch.of_keeps A.keeps (by decide)) (d := exponent) (by omega_using [fit])
  rw [A.mem] at readLo
  refine wp_subS readLo fun c C cfC => wp_movS rfl fun b B cfB => ?_
  have Kb : Keeps [.eax] s b := ((A.keeps.mono (by decide)).widen C.keeps).widen B.keeps
  have readHi := readSrc_sc (scratch.of_keeps Kb (by decide)) (d := exponent + 4) (by omega_using [fit])
  rw [B.mem, C.mem, A.mem] at readHi
  refine wp_sbbS readHi (cfB.trans cfC) fun d D cfD => wp_adcS rfl cfD fun e E _ => wp_subS rfl fun t T _ =>
    WP.block_nil ?_
  let lowBorrow := decide ((a.gpr .eax).toNat < (s.mem.readW (off base exponent) 32).toNat)
  let highBorrow := decide ((b.gpr .eax).toNat <
    (s.mem.readW (off base (exponent + 4)) 32).toNat + lowBorrow.toNat)
  have lo : (c.gpr .eax).toNat + (s.mem.readW (off base exponent) 32).toNat =
      (a.gpr .eax).toNat + 2 ^ 32 * lowBorrow.toNat := by
    rw [C.gpr]
    exact sub_rel ..
  have hi : (d.gpr .eax).toNat + (s.mem.readW (off base (exponent + 4)) 32).toNat + lowBorrow.toNat =
      (b.gpr .eax).toNat + 2 ^ 32 * highBorrow.toNat := by
    rw [D.gpr]
    exact sbb_rel ..
  rw [A.gpr] at lo
  rw [B.gpr, C.other .ebx (by decide), A.other .ebx (by decide)] at hi
  refine ⟨⟨highBorrow, ?_, pair (c.gpr .eax) (d.gpr .eax), pair_lt .., ?_⟩,
    T.mem.trans (E.mem.trans (D.mem.trans (B.mem.trans (C.mem.trans A.mem)))),
    ((((Kb.widen D.keeps).mono (by decide)).widen E.keeps).widen T.keeps)⟩
  · rw [T.gpr, E.gpr, D.other .edx (by decide), B.other .edx (by decide), C.other .edx (by decide),
      A.other .edx (by decide)]
    rfl
  · unfold pair
    omega_using [lo, hi]

end VG.Proof.RsaKeyGen.X86.Mod64
