module

public import VerifiedGarbage.Impl.X448.AArch64
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.X448.AArch64.Mem
public import VerifiedGarbage.Proof.X448.Field
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.X448.Limbs
import Batteries.Logic
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd

/-! ### `X448.AArch64.Init`, which this module and modules that import it used -/

section

/-!
# X448 on AArch64: initializing coefficient arrays

Zeroing a bounded range of words preserves all other memory and the registers.
-/

@[expose] public section

namespace VG.Proof.X448.AArch64

open VG VG.AArch64 VG.Impl.X448.AArch64

theorem store_ok {s : State} {base : Addr} (hs : Scr s base) {d : Nat} (hd : d + 8 ≤ 8192) (hd8 : d % 8 = 0) (r : Reg) :
    WP isa (.block [st r d]) s fun t =>
      t.mem = s.mem.writeW (off base d) (s.gpr r) ∧ Keeps [] s t := by
  have enc : d % 8 = 0 ∧ d < 32768 := ⟨hd8, by omega_using [hd]⟩
  apply WP.of_runBlock
  simp only [st, runBlock_cons, runStep_some, runBlock_nil, exec, addr, Size.bytes,
    enc, and_self, hs.x3, State.store, State.read, BitVec.setWidth_eq,
    hs.write hd, ite_true, Option.bind_some, write8_eq, Option.some.injEq, exists_eq_left']
  exact ⟨trivial, fun _ _ => rfl, rfl, rfl⟩

end VG.Proof.X448.AArch64

end

end

/-!
# X448 on AArch64: field multiplication

The row loop, coefficient folds and carry passes together compute
multiplication modulo the field prime, with bounded output limbs. Either input
may also be the output.
-/

@[expose] public section

namespace VG.Proof.X448.AArch64

open VG VG.AArch64 VG.Impl.X448.AArch64

abbrev F (m : Mem) (base : Addr) (o : Nat) : Spec.X448.Fe := toFe (fe m base o)

def clob : List Reg := [.x4, .x6, .x5, .x9, .x10, .x11, .x7, .x8, .x13, .x14, .x15, .x16]

structure Op (base : Addr) (o : Nat) (s t : State) : Prop where
  keeps : Keeps clob s t
  mem : FieldMem base o s.mem t.mem

abbrev Slot (o : Nat) : Prop := o + 128 ≤ ACC

end VG.Proof.X448.AArch64
