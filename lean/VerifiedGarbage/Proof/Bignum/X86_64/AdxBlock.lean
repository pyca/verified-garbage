module

public import VerifiedGarbage.Proof.Bignum.X86_64.AdxStep
public import VerifiedGarbage.Proof.Bignum.X86_64.Words
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Bignum.X86_64.Loop

/-!
# Multiword arithmetic on x86-64: a block of the BMI2/ADX multiplication

A block of the ADX multiplication (`Impl/Bignum/X86_64/Adx.lean`) adds `a_i` times
four words of `b` and `u` times four words of `m` to four words of the
window, with the carries `rcx` and `rbp` in and out (`block_ok`). Its first
half (`halfA_ok`) and its second each end their two chains in
their carry register, which their sums' bounds keep from overflowing, so the flags are clear after each.
-/

@[expose] public section

namespace VG.Proof.Bignum.X86_64

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Adx
open VG.Proof.MlKem.X86_64 (Keep WP.keep sx4)

/-! ## Addresses -/

theorem ea_ixk (s : State) {b i : Reg} {p : Addr} {e j : Nat} (hb : s.gpr b = off p e)
    (hi : s.gpr i = BitVec.ofNat 64 j) (k : Nat) :
    s.ea (ix b i (8 * (k : Int))) = off p (e + 8 * j + 8 * k) := by
  rw [show (8 * (k : Int)) = Int.ofNat (8 * k) by rw [Int.ofNat_eq_natCast, Int.natCast_mul]; rfl]
  exact ea_ix s hb hi _

/-- A word of the working space, read through a memory operand. -/
theorem readSrc_word {s : State} {B : Addr} {Z : Nat} (hs : Scr s B Z) {m : MemOp} {d : Nat}
    (he : s.ea m = off B d) (hd : d + 8 ≤ Z) : readSrc s (.mem m) = some (word s.mem B d) := by
  simp only [readSrc, State.load64, he, hs.ld hd, ite_true]

/-! ## The stores and the count -/

/-- `b + 8 i + 16`, `b + 8 i + 24`, as `xrun` leaves them. -/
theorem addrD {p : Addr} {e j : Nat} (d : Nat) :
    off p e + BitVec.ofNat 64 j * BitVec.ofNat 64 8 + BitVec.ofInt 64 (d : Int) = off p (e + 8 * j + d) := by
  rw [ofNat_mul8, BitVec.ofInt_natCast, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
    ← BitVec.ofNat_add, Nat.add_assoc]

theorem addrK0 {p : Addr} {e j : Nat} :
    off p e + BitVec.ofNat 64 j * BitVec.ofNat 64 8 + BitVec.ofInt 64 0 = off p (e + 8 * j + 8 * 0) := addrD 0
theorem addrK1 {p : Addr} {e j : Nat} :
    off p e + BitVec.ofNat 64 j * BitVec.ofNat 64 8 + BitVec.ofInt 64 8 = off p (e + 8 * j + 8 * 1) := addrD 8
theorem addrK2 {p : Addr} {e j : Nat} :
    off p e + BitVec.ofNat 64 j * BitVec.ofNat 64 8 + BitVec.ofInt 64 16 = off p (e + 8 * j + 8 * 2) := addrD 16
theorem addrK3 {p : Addr} {e j : Nat} :
    off p e + BitVec.ofNat 64 j * BitVec.ofNat 64 8 + BitVec.ofInt 64 24 = off p (e + 8 * j + 8 * 3) := addrD 24

theorem ofNat_add_four (j : Nat) : BitVec.ofNat 64 j + 4 = BitVec.ofNat 64 (j + 4) := by
  rw [BitVec.ofNat_add]; rfl

/-- The block's last six instructions. -/
def tail : List Instr :=
  [.store (ix .r8 .r14) .r11, .store (ix .r8 .r14 8) .r12, .store (ix .r8 .r14 16) .r13,
    .store (ix .r8 .r14 24) .r15, .alu .add .r14 (.imm 4), .alu .cmp .r14 (.reg .rbx)]

theorem tail_ok {s : State} {B : Addr} {Z e j w : Nat} (hs : Scr s B Z) (h8 : s.gpr .r8 = off B e)
    (h14 : s.gpr .r14 = BitVec.ofNat 64 j) (hbx : s.gpr .rbx = BitVec.ofNat 64 w) (hZ : e + 8 * j + 32 ≤ Z)
    (hjw : j + 4 < 2 ^ 64) (hw : w < 2 ^ 64) :
    WP isa (.block tail) s fun t =>
      t.mem = (((s.mem.writeW (off B (e + 8 * j + 8 * 0)) (s.gpr .r11)).writeW (off B (e + 8 * j + 8 * 1))
        (s.gpr .r12)).writeW (off B (e + 8 * j + 8 * 2)) (s.gpr .r13)).writeW (off B (e + 8 * j + 8 * 3))
        (s.gpr .r15) ∧
      t.gpr .r14 = BitVec.ofNat 64 (j + 4) ∧ t.zf = some (decide (j + 4 = w)) ∧ Keep [.r14] s t := by
  have hst : ∀ k, k < 4 → InRegions s.wr (off B (e + 8 * j + 8 * k)) 8 := fun k hk => hs.st (by omega_arith)
  refine WP.mono (WP.keep [.r14] (Q := fun t => t.mem = (((s.mem.writeW (off B (e + 8 * j + 8 * 0)) (s.gpr .r11)).writeW
      (off B (e + 8 * j + 8 * 1)) (s.gpr .r12)).writeW (off B (e + 8 * j + 8 * 2)) (s.gpr .r13)).writeW
      (off B (e + 8 * j + 8 * 3)) (s.gpr .r15) ∧
      t.gpr .r14 = BitVec.ofNat 64 (j + 4) ∧ t.zf = some (decide (j + 4 = w))) ?_ rfl)
    fun t ⟨h, k⟩ => ⟨h.1, h.2.1, h.2.2, k⟩
  unfold tail
  xrun [State.ea, ix, h8, h14, hbx, addrK0, addrK1, addrK2, addrK3, hst 0 (by decide), hst 1 (by decide), hst 2 (by decide), hst 3 (by decide), ofNat_add_four,
    ofNat_sub_beq hjw hw]

/-! ## The block -/

theorem Keeps.keep {rs : List Reg} {s t : State} (h : Keeps rs s t) : Keep rs s t := ⟨h.1, h.2.2.1, h.2.2.2⟩

end VG.Proof.Bignum.X86_64
