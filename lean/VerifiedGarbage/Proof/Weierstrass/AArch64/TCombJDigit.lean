module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombJ
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombDigit
import VerifiedGarbage.Proof.Weierstrass.AArch64.Zero
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.AArch64.CombDigit
public import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Mont.AArch64.Ops
import VerifiedGarbage.Proof.Weierstrass.AArch64.Bits
import VerifiedGarbage.Proof.Mont.AArch64.Csub
import VerifiedGarbage.Proof.Mont.AArch64.Blocks
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64
open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

private theorem sbcMask3_ok (s : State) (hz : s.gpr .x7=0) :
    WP isa (.block [.sbc .x .x3 .x7 .x7]) s fun t =>
      t.gpr .x3=mask ((!s.c)=true) ∧ Keeps [.x3] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons,runStep_some,runBlock_nil,exec,read_x,RegUpd.gpr_write_self,
    BitVec.setWidth_eq,hz,Option.some.injEq,exists_eq_left']
  refine ⟨by cases s.c <;> decide,fun r hr => ?_,rfl,rfl,rfl,rfl⟩
  exact RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr)

private theorem isNonzero_ok (s : State) (hz : s.gpr .x7=0) :
    WP isa (.block [.subs .x .x16 .x7 .x1,.sbc .x .x3 .x7 .x7]) s fun t =>
      t.gpr .x3=mask (s.gpr .x1≠0) ∧ Keeps [.x3,.x16] s t := by
  rw [←List.singleton_append,WP.block_append_iff]
  refine WP.mono (subc_ok s .x16 .x7 .x1 true (c:=true) rfl) fun a ⟨_,ac,ka⟩ => ?_
  refine WP.mono (sbcMask3_ok a (by rw [ka.gpr _ (by decide),hz])) fun t ⟨ht,kt⟩ =>
    ⟨?_,(ka.mono (by sub_regs)).trans (kt.mono (by sub_regs))⟩
  rw [ht,ac,not_carryOut,hz]
  simp only [Bool.not_true,Bool.toNat_false,Nat.add_zero,decide_eq_true_eq,mask]
  congr 1
  apply propext
  change 0<(s.gpr .x1).toNat ↔ s.gpr .x1≠0
  rw [Nat.pos_iff_ne_zero]
  exact not_congr ⟨fun h => BitVec.eq_of_toNat_eq h,fun h => by rw [h]; rfl⟩

/-- The full-word nonzero mask, without a branch or secret address. -/
theorem nzMask_full_ok {s : State} {base : Addr} {size n z : Nat} (hs : Scr s base size)
    (hn : 0<n) (hz : z+8*n≤size) (hz8 : z%8=0) :
    WP isa (.block (nzMask n z)) s fun t =>
      t.gpr .x3=mask (wordsVal s.mem base z n≠0) ∧ Keeps [.x1,.x2,.x3,.x7,.x16] s t ∧ t.gpr .x7=0 := by
  rw [nzMask,List.append_assoc,WP.block_append_iff,←List.singleton_append,WP.block_append_iff]
  refine WP.mono (zero7_ok s) fun a ⟨a7,ka⟩ => ?_
  refine WP.mono (ld_ok (hs.of_keeps ka (by decide)) (d:=z) (by omega_using [hn, hz]) hz8 .x1) fun b ⟨b1,kb,_⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (ors_ok ((hs.of_keeps ka (by decide)).of_keeps kb (by decide)) hz8 (n-1) (by omega_using [hn, hz]))
    fun c ⟨ce,kc⟩ => ?_
  rw [b1,kb.mem,ka.mem] at ce
  have eqz : c.gpr .x1=0 ↔ wordsVal s.mem base z n=0 := by
    rw [ce,wordsVal_eq_zero_iff]
    constructor
    · intro ⟨h0,h⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j => exact h j (by omega_using [hj])
    · intro h
      exact ⟨by simpa using h 0 hn,fun j hj => h (j+1) (by omega_using [hj])⟩
  refine WP.mono (isNonzero_ok c (by rw [kc.gpr _ (by decide),kb.gpr _ (by decide),a7]))
    fun t ⟨ht,kt⟩ => ⟨?_,?_,?_⟩
  · simpa only [mask,ne_eq,eqz] using ht
  · exact (((ka.mono (by sub_regs)).trans (kb.mono (by sub_regs))).trans
      (kc.mono (by sub_regs))).trans (kt.mono (by sub_regs))
  · rw [kt.gpr _ (by decide),kc.gpr _ (by decide),kb.gpr _ (by decide),a7]

theorem nzMask_ok {s : State} {base : Addr} {size n z : Nat} (hs : Scr s base size)
    (hn : 0<n) (hz : z+8*n≤size) (hz8 : z%8=0) :
    WP isa (.block (nzMask n z)) s fun t =>
      t.gpr .x3=mask (wordsVal s.mem base z n≠0) ∧ Keeps [.x1,.x2,.x3,.x7,.x16] s t :=
  WP.mono (nzMask_full_ok hs hn hz hz8) fun _ h => ⟨h.1,h.2.1⟩

theorem booth_eqMask_ok (s : State) :
    WP isa (.block [zero7,.movz .x .x5 1 0,.subs .x .x16 .x2 .x5,.sbc .x .x3 .x7 .x7]) s fun t =>
      t.gpr .x3=mask (s.gpr .x2=0) ∧ Keeps [.x3,.x5,.x7,.x16] s t := by
  rw [←List.singleton_append,WP.block_append_iff]
  refine WP.mono (zero7_ok s) fun a ⟨a7,ka⟩ => ?_
  rw [←List.singleton_append,WP.block_append_iff]
  refine WP.mono (movz_ok a .x5 1) fun b ⟨b5,kb⟩ => ?_
  rw [←List.singleton_append,WP.block_append_iff]
  refine WP.mono (subc_ok b .x16 .x2 .x5 true (c:=true) rfl) fun c ⟨_,cc,kc⟩ => ?_
  refine WP.mono (sbcMask3_ok c (by rw [kc.gpr _ (by decide),kb.gpr _ (by decide),a7]))
    fun t ⟨ht,kt⟩ => ⟨?_,(((ka.mono (by sub_regs)).trans (kb.mono (by sub_regs))).trans
      (kc.mono (by sub_regs))).trans (kt.mono (by sub_regs))⟩
  rw [ht,cc,not_carryOut,b5,kb.gpr .x2 (by decide),ka.gpr .x2 (by decide)]
  simp only [show ((1 : BitVec 16).setWidth 64).toNat=1 from rfl,Bool.not_true,
    Bool.toNat_false,Nat.add_zero,Nat.lt_one_iff,decide_eq_true_eq,mask]
  congr 1
  exact propext ⟨fun h => BitVec.eq_of_toNat_eq h,fun h => by rw [h]; rfl⟩

end VG.Proof.Weierstrass.AArch64
