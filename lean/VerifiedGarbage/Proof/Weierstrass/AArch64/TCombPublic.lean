module

import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombSelectV
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TComb
public import VerifiedGarbage.Proof.Mont.AArch64.Words
public import VerifiedGarbage.Proof.Weierstrass.Unch
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Mont.AArch64.Row
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Lit

/-! Direct table selection for public verification scalars. -/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.Weierstrass.AArch64
open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

/-- A scalar load from the selected entry. -/
theorem direct_load {s : State} {p : Addr} {o : Nat} {r : Reg}
    (hp : s.gpr r = p) (ho : o % 8 = 0 ∧ o < 32768)
    (hr : InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 o) 8) :
    WP isa (.block [.ldr .x .x4 r o]) s fun t =>
      t.gpr .x4 = word s.mem p o ∧ Keeps [.x4] s t ∧ t.c = s.c := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runBlock_nil, runStep_some, exec, addr, Size.bytes, ho,
    and_self, ite_true, State.load, hp, hr, Option.bind_some, Option.map_some,
    Option.some.injEq, exists_eq_left', RegUpd.gpr_write_self, BitVec.setWidth_eq]
  refine ⟨rfl, ⟨?_, rfl, rfl, rfl, rfl⟩, rfl⟩
  intro r hr
  exact RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr)

theorem wordsVal_addr (m : Mem) (p : Addr) (e o n : Nat) :
    wordsVal m (p + BitVec.ofNat 64 e) o n = wordsVal m p (e + o) n := by
  refine wordsVal_of_words₂ _ _ _ fun i hi => ?_
  simp only [word, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_assoc]

end VG.Proof.Weierstrass.AArch64
