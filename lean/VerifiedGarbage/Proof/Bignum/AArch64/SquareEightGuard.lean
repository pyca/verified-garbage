module

public import VerifiedGarbage.Proof.Bignum.AArch64.BlockedRedcMont
public import VerifiedGarbage.Impl.Bignum.AArch64.SquareEightRaw
public import VerifiedGarbage.Impl.Bignum.AArch64.SquareEightDispatch
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Bignum.AArch64.SquareLayout
meta import VerifiedGarbage.Proof.Bignum.AArch64.BlockedRedcMont
meta import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Bignum.AArch64.SquareEightCorrect
meta import VerifiedGarbage.Proof.Bignum.AArch64.SquareEightCorrect

@[expose] public section

namespace VG.Proof.Bignum.AArch64.SquareEightDispatch
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Public VG.Proof.Bignum
open VG.Proof.Bignum.AArch64
open VG.Proof.MlKem.AArch64 (Keep eval_nonzero ne_zero_iff eval_zero eq_zero_iff)
open VG.Proof.Bignum.AArch64.BlockedRedc

/-- The one test's preparation: `x3` cleared where the width is not whole blocks. -/
theorem oneTest_ok {u : State} {w : Nat} (h3 : u.gpr .x3 = BitVec.ofNat 64 (w / 16))
    (h4 : u.gpr .x4 = BitVec.ofNat 64 (w % 8)) :
    WP isa VG.Impl.Bignum.AArch64.SquareEightDispatch.oneTest u fun t =>
      t.mem = u.mem ∧ t.gpr .x3 = BitVec.ofNat 64 (if w % 8 = 0 then w / 16 else 0) ∧
        t.gpr .x4 = u.gpr .x4 ∧ Keep [.x3] u t := by
  unfold VG.Impl.Bignum.AArch64.SquareEightDispatch.oneTest
  by_cases hd : w % 8 = 0
  · exact WP.ite true (by rw [eval_zero,h4,hd]; rfl)
      (fun _ => WP.block_nil ⟨rfl, by rw [ite_eq_left hd]; exact h3, rfl, Keep.refl _ _⟩) (by simp)
  · refine WP.ite false (by rw [eval_zero,h4,eq_zero_iff,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show w%8 < 2^64 by omega_using []),decide_eq_false hd]) (by simp) (fun _ => ?_)
    have e : exec (VG.Impl.Bignum.AArch64.movi .x3 0) u = some (u.write .x .x3 0) := by
      simp only [VG.Impl.Bignum.AArch64.movi, reduceExec]
      rfl
    refine WP.block_cons_iff.mpr ⟨_, e, WP.block_nil ⟨rfl, ?_, ?_, ?_⟩⟩
    · rw [RegUpd.gpr_write_self, ite_eq_right hd]; rfl
    · exact RegUpd.gpr_write_of_ne _ _ _ (by decide)
    · exact ⟨fun r hr => RegUpd.gpr_write_of_ne _ _ _ fun e => hr (by rw [e]; exact List.mem_singleton_self _),
        rfl, rfl, rfl, fun _ _ => rfl⟩

/-- After the one test's preparation: `x3` is the width in blocks of 16 where it is whole blocks of 8. -/
structure GuardOne (L : Ws) (s : State) : Prop where
  good : GoodW L s
  one : s.gpr .x3 = BitVec.ofNat 64 (if L.w % 8 = 0 then L.w / 16 else 0)

theorem oneTest_ctx (L : Ws) (s : State) (h : GuardCtx L s) :
    WP isa VG.Impl.Bignum.AArch64.SquareEightDispatch.oneTest s (GuardOne L) := by
  obtain ⟨⟨mi, hg, hz⟩, h3, h4⟩ := h
  refine WP.mono (oneTest_ok h3 h4) fun t ⟨hm, h3', _, kt⟩ => ?_
  exact ⟨⟨mi, ⟨hg.scr.congr kt.wr, (kt.gpr .x0 (by decide)).trans hg.x0, hm ▸ hg.hdr⟩, hz⟩, h3'⟩

theorem guard_one {L : Ws} {s : State} (h : GuardOne L s)
    (ht : isa.eval (.nonzero .x .x3) s = some true) : 16 ≤ L.w ∧ L.w % 8 = 0 := by
  have hw := VG.Proof.Bignum.AArch64.Square.goodW_width h.good
  by_cases hd : L.w % 8 = 0
  · rw [eval_nonzero, h.one, ite_eq_left hd, ne_zero_iff, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show L.w / 16 < 2 ^ 64 by omega_using [hw])] at ht
    have hn := of_decide_eq_true (Option.some.inj ht)
    exact ⟨by omega_using [hn], hd⟩
  · rw [eval_nonzero, h.one, ite_eq_right hd] at ht
    exact absurd (Option.some.inj ht) (by decide)

theorem guarded_ok {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64}
    (hg : Good s B Z w minv) (hZ : slot w 8 ≤ Z) (hw1 : 2 ≤ w) (hw : w < 2 ^ 31)
    {o a : Nat} (ho : o < 8) (ha : a < 8) (ho1 : o ≠ aAcc) (ho2 : o ≠ aTmp)
    (hoN : o ≠ aN) (ha1 : a ≠ aAcc) (ha2 : a ≠ aTmp)
    (hinv : ((word s.mem B (slot w aN)).toNat * minv.toNat + 1) % 2 ^ 64 = 0)
    (hB : wv s.mem B (slot w a) w < wv s.mem B (slot w aN) w) :
    WP isa (.seq (.block guard)
      (.seq VG.Impl.Bignum.AArch64.SquareEightDispatch.oneTest (.ite (.nonzero .x .x3)
        (VG.Impl.Bignum.AArch64.SquareEightRaw.square o a)
        (VG.Impl.Bignum.AArch64.BlockedRedc.mm o a a)))) s fun t =>
      Good t B Z w minv ∧ wv t.mem B (slot w o) w < wv s.mem B (slot w aN) w ∧
      wv t.mem B (slot w o) w * 2 ^ (64 * w) % wv s.mem B (slot w aN) w =
        wv s.mem B (slot w a) w * wv s.mem B (slot w a) w % wv s.mem B (slot w aN) w ∧
      Arrays B w [aAcc, aTmp, o] s.mem t.mem ∧ Keep mmRegs s t := by
  refine WP.seq (WP.mono (guard_ok hg.scr hg.x0 hg.hdr hZ (by omega_using [hw]))
    fun u₀ ⟨⟨hm₀, h3₀, h4₀⟩, ku₀⟩ => ?_)
  refine WP.seq (WP.mono (oneTest_ok h3₀ h4₀) fun u ⟨hm₁, h3, _, ku₁⟩ => ?_)
  have hm : u.mem = s.mem := hm₁.trans hm₀
  have ku : Keep [.x12, .x3, .x4] s u := (ku₀.trans ku₁).mono (by decide)
  have hgu : Good u B Z w minv :=
    ⟨hg.scr.congr ku.wr, (ku.gpr .x0 (by decide)).trans hg.x0, hm ▸ hg.hdr⟩
  have invu : ((word u.mem B (slot w aN)).toNat * minv.toNat + 1) % 2 ^ 64 = 0 := by
    rw [hm]; exact hinv
  have au : wv u.mem B (slot w a) w < wv u.mem B (slot w aN) w := by rw [hm]; exact hB
  have hSlow := WP.mono (Mont.blocked.ok hgu hZ hw1 hw ho ha ha ho1 ho2 ha1 ha2 ha1 ha2 invu au)
    fun t ⟨hgt, ht, hv, hf, kt⟩ =>
      (show Good t B Z w minv ∧ wv t.mem B (slot w o) w < wv s.mem B (slot w aN) w ∧
        wv t.mem B (slot w o) w * 2 ^ (64 * w) % wv s.mem B (slot w aN) w =
          wv s.mem B (slot w a) w * wv s.mem B (slot w a) w % wv s.mem B (slot w aN) w ∧
        Arrays B w [aAcc, aTmp, o] s.mem t.mem ∧ Keep mmRegs s t from by
        rw [hm] at ht hv hf
        exact ⟨hgt, ht, hv, hf, (ku.trans kt).mono (by decide)⟩)
  have hdiv : w / 16 < 2 ^ 64 := by omega_using [hw]
  by_cases hfast : 16 ≤ w ∧ w % 8 = 0
  · refine WP.ite true (by rw [eval_nonzero, h3, ite_eq_left hfast.2, ne_zero_iff, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hdiv, decide_eq_true (show w / 16 ≠ 0 by omega_using [hfast.1])]) (fun _ => ?_) (by simp)
    refine WP.mono (SquareEightMont.square_ok hgu.scr hgu.x0 hgu.hdr hZ hfast.1 hw hfast.2
      ho ha ho1 ho2 hoN ha1 ha2 invu au) fun t ⟨ht, hv, hf, kt⟩ => ?_
    rw [hm] at ht hv hf
    exact ⟨⟨hg.scr.congr (kt.wr.trans ku.wr), ((ku.trans kt).gpr .x0 (by decide)).trans hg.x0,
      hf.hdr hg.hdr⟩, ht, hv, hf, (ku.trans kt).mono (by decide)⟩
  · have z : (if w % 8 = 0 then w / 16 else 0) = 0 := by
      by_cases hd : w % 8 = 0
      · rw [ite_eq_left hd]; omega_using [hfast, hd]
      · rw [ite_eq_right hd]
    exact WP.ite false (by rw [eval_nonzero, h3, z]; rfl) (by simp) (fun _ => hSlow)

end VG.Proof.Bignum.AArch64.SquareEightDispatch
