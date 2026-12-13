module

public import VerifiedGarbage.Impl.Rsa.AArch64.Folded
public import VerifiedGarbage.Proof.Bignum.AArch64.MontCore
public import VerifiedGarbage.Proof.Bignum.AArch64.PubSetup
import VerifiedGarbage.Proof.Bignum.AArch64.PubValid
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Contract


/-! ## Bignum.AArch64.FoldedTest -/

@[expose] public section
namespace VG.Proof.Bignum.AArch64.FoldedPublic
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Public
open VG.Impl.Rsa.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64
open VG.Proof.MlKem.AArch64 (Keep eval_zero read_one)

def byteWord (b : Byte) : BitVec 64 := (b.setWidth 32).setWidth 64

theorem test_zero (a b c : Byte) :
    ((byteWord a - 1#64) ||| byteWord b ||| (byteWord c - 1#64) = 0#64) ↔
      Spec.Rsa.os2ip [a,b,c] = 65537 := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  simp only [BitVec.or_eq_zero_iff, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
  simp only [← BitVec.toNat_inj, byteWord, byte_toNat, BitVec.toNat_ofNat]
  simp only [Spec.Rsa.os2ip, List.foldl_cons, List.foldl_nil]
  omega_using []

theorem lengthTest_ok {s : State} {B : Addr} {Z w n : Nat} {mi : BitVec 64}
    (hg : Good s B Z w mi) (hZ : slot w 8 ≤ Z) (hn : n < 2^31)
    (hc : word s.mem B (8*sElen) = BitVec.ofNat 64 n) :
    WP isa (.block Folded.lengthTest) s fun t =>
      isa.eval (.zero .x .x3) t = some (decide (n = 3)) ∧ t.mem = s.mem ∧ Keep [.x3] s t := by
  have bound : 8*sElen+8 ≤ Z := by have := hdr_lt_slot w 8 (show sElen < 32 by decide); omega_using [hZ, this]
  refine WP.mono (WP.keep [.x3] (Q := fun t =>
    t.gpr .x3 = BitVec.ofNat 64 n - 3#64 ∧ t.mem = s.mem) ?_ rfl rfl rfl)
    fun t ⟨⟨hr,hm⟩,hk⟩ => ?_
  · unfold Folded.lengthTest
    brun [hg.x0, hdr_enc (show sElen < 32 by decide), hg.scr.ld bound, hc]
  refine ⟨?_,hm,hk⟩
  rw [eval_zero, hr]
  congr 1
  apply decide_eq_decide.mpr
  change (BitVec.ofNat 64 n - 3#64 = 0#64) ↔ n = 3
  rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add, ← BitVec.toNat_inj,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hn])]
  rfl

theorem bytesTest_ok {s : State} {B ep : Addr} {Z w : Nat} {mi : BitVec 64}
    (hg : Good s B Z w mi) (hZ : slot w 8 ≤ Z)
    (he : word s.mem B (8*sE) = ep) (a b c : Byte)
    (hread : ∀ i < 3, InRegions (s.rd ++ s.wr) (ep + BitVec.ofNat 64 i) 1)
    (ha : s.mem ep = a) (hb : s.mem (ep+1#64) = b) (hc : s.mem (ep+2#64) = c) :
    WP isa (.block Folded.bytesTest) s fun t =>
      isa.eval (.zero .x .x3) t = some (decide (Spec.Rsa.os2ip [a,b,c] = 65537)) ∧
      t.mem = s.mem ∧ Keep [.x3,.x4,.x8] s t := by
  have bound : 8*sE+8 ≤ Z := by have := hdr_lt_slot w 8 (show sE < 32 by decide); omega_using [hZ, this]
  refine WP.mono (WP.keep [.x3,.x4,.x8] (Q := fun t =>
    t.gpr .x3 = ((byteWord a - 1#64) ||| byteWord b ||| (byteWord c - 1#64)) ∧ t.mem = s.mem)
    ?_ rfl rfl rfl) fun t ⟨⟨hr,hm⟩,hk⟩ => ?_
  · unfold Folded.bytesTest
    have h0 := hread 0 (by decide)
    change InRegions (s.rd ++ s.wr) (ep + 0#64) 1 at h0
    rw [BitVec.add_zero] at h0
    brun [hg.x0, hdr_enc (show sE < 32 by decide), hg.scr.ld bound, he, h0,
      hread 1 (by decide), hread 2 (by decide), read_one, ha, hb, hc, byteWord]
  refine ⟨?_,hm,hk⟩
  rw [eval_zero, hr]
  exact congrArg some (decide_eq_decide.mpr (test_zero a b c))

end VG.Proof.Bignum.AArch64.FoldedPublic

end

@[expose] public section
namespace VG.Proof.Bignum.AArch64.FoldedPublic
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Public
open VG.Impl.Rsa.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64
open VG.Proof.MlKem.AArch64 (Keep)

/-- Exact three-byte 65537 takes the shortcut. Other encodings, including
leading-zero encodings of 65537, retain the existing general exponent loop. -/
theorem fastLoop_dispatch (M : Mont) {s : State} {B ep : Addr} {Z w L : Nat} {mi : BitVec 64}
    {eb : List Byte} {Q : State → Prop}
    (hg : Good s B Z w mi) (hZ : slot w 8 ≤ Z) (hL : L < 2^31)
    (he : word s.mem B (8*sE) = ep) (hlen : word s.mem B (8*sElen) = BitVec.ofNat 64 L)
    (hs : Src s B Z ep eb) (hel : eb.length = L)
    (fast : ∀ t, t.mem = s.mem → Keep [.x3,.x4,.x8] s t →
      L = 3 → Spec.Rsa.os2ip eb = 65537 → WP isa (Folded.fixedLoop M.mm) t Q)
    (slow : ∀ t, t.mem = s.mem → Keep [.x3,.x4,.x8] s t →
      ¬ (L = 3 ∧ Spec.Rsa.os2ip eb = 65537) → WP isa (Precomputed.expLoop M.mm) t Q) :
    WP isa (Folded.fastLoop M.mm) s Q := by
  unfold Folded.fastLoop
  refine WP.seq (WP.mono (lengthTest_ok hg hZ hL hlen) fun t ⟨ht, hm, kt⟩ => ?_)
  refine WP.ite (decide (L = 3)) ht (fun h3 => ?_) (fun hn => slow t hm (kt.mono (by decide)) (by
      intro hc
      have hnFalse : L ≠ 3 := by simpa using hn
      exact hnFalse hc.1))
  have heq : L = 3 := by simpa only [decide_eq_true_eq] using h3
  have hel3 : eb.length = 3 := hel.trans heq
  let a := eb[0]'(by omega_using [hel3])
  let b := eb[1]'(by omega_using [hel3])
  let c := eb[2]'(by omega_using [hel3])
  have heb : eb = [a,b,c] := List.eq_getElem_of_length_eq_three eb hel3
  have hg' : Good t B Z w mi :=
    ⟨hg.scr.congr kt.wr, (kt.gpr .x0 (by decide)).trans hg.x0, hm ▸ hg.hdr⟩
  have htRead (i : Nat) (hi : i < 3) : InRegions (t.rd ++ t.wr) (ep + BitVec.ofNat 64 i) 1 := by
    rw [kt.rd, kt.wr]
    exact hs.rd i (by omega_using [hel3, hi])
  have ha : t.mem ep = a := by
    rw [hm]
    simpa only [BitVec.add_zero] using hs.val 0 (by omega_using [hel3])
  have hb : t.mem (ep+1#64) = b := by rw [hm]; exact hs.val 1 (by omega_using [hel3])
  have hc : t.mem (ep+2#64) = c := by rw [hm]; exact hs.val 2 (by omega_using [hel3])
  refine WP.seq (WP.mono (bytesTest_ok hg' hZ (by rw [hm]; exact he) a b c htRead ha hb hc)
    fun u ⟨hu, hum, ku⟩ => ?_)
  refine WP.ite (decide (Spec.Rsa.os2ip [a,b,c] = 65537)) hu
    (fun h65 => fast u (hum.trans hm) ((kt.trans ku).mono (by decide)) heq ?_)
    (fun hn => slow u (hum.trans hm) ((kt.trans ku).mono (by decide)) (by
      intro hc
      have hnFalse : Spec.Rsa.os2ip eb ≠ 65537 := by simpa [heb] using hn
      exact hnFalse hc.2))
  rw [heb]
  simpa only [decide_eq_true_eq] using h65

end VG.Proof.Bignum.AArch64.FoldedPublic
