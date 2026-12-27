module

import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Bignum.X86_64.AdxSquareWideRow
import VerifiedGarbage.Proof.Bignum.X86_64.AdxBlock
import VerifiedGarbage.Proof.Bignum.X86_64.AdxRow
import VerifiedGarbage.Proof.Bignum.X86_64.Row
public import VerifiedGarbage.Impl.Bignum.X86_64.AdxSquare
public import VerifiedGarbage.Proof.Bignum.Layout
public import VerifiedGarbage.Proof.Bignum.X86_64.Words
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Bignum.X86_64.MontMul
import VerifiedGarbage.Proof.Bignum.X86_64.MulAdd

/-! ### `Bignum.X86_64.AdxSquareRedcStep`, which this module and modules that import it used -/

section

/-! The carry and cancellation steps for reducing the unreduced square. -/

@[expose] public section

namespace VG.Proof.Bignum.X86_64.AdxSquare

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Proof.Bignum.X86_64
open VG.Proof.MlKem.X86_64 (Keep WP.keep)

def redcU (x inv : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (x.toNat * inv.toNat)

/-- A top-word addition with an explicit high carry. -/
theorem redcTail_ok {s : State} {B : Addr} {Z e w : Nat} (hs : Scr s B Z)
    (h8 : s.gpr .r8 = off B e) (h14 : s.gpr .r14 = BitVec.ofNat 64 w)
    (hZ : e + 8 * w + 8 ≤ Z) :
    WP isa (.block AdxSquare.redcTail) s fun t => ∃ lo : BitVec 64,
      t.mem = s.mem.writeW (off B (e + 8 * w)) lo ∧
      lo.toNat + 2 ^ 64 * (t.gpr .r10).toNat =
        (word s.mem B (e + 8 * w)).toNat + (s.gpr .rcx).toNat + (s.gpr .r10).toNat ∧
      ((s.gpr .r10).toNat ≤ 1 → (t.gpr .r10).toNat ≤ 1) ∧
      t.gpr .r8 = off B (e + 8) ∧ Keep [.rax, .rsi, .r10, .r8] s t := by
  generalize hTw : word s.mem B (e + 8 * w) = Tw
  generalize hc : s.gpr .rcx = c
  generalize hp : s.gpr .r10 = p
  let hi1 := (0 : BitVec 64) + 0 + (BitVec.ofBool (decide (2 ^ 64 ≤ Tw.toNat + c.toNat))).setWidth 64
  let hi2 := hi1 + 0 + (BitVec.ofBool (decide (2 ^ 64 ≤ (Tw + c).toNat + p.toNat))).setWidth 64
  have hz : (0 : BitVec 64).toNat = 0 := rfl
  have eq1 : (Tw + c).toNat + 2 ^ 64 * hi1.toNat = Tw.toNat + c.toNat := by
    have he := addc_toNat Tw (0 : BitVec 64) c (by
      rw [hz]; have := Tw.isLt; have := c.isLt; omega_using [])
    simpa only [hi1, hz, Nat.mul_zero, Nat.add_zero] using he
  have eq2 : (Tw + c + p).toNat + 2 ^ 64 * hi2.toNat =
      (Tw + c).toNat + p.toNat + 2 ^ 64 * hi1.toNat :=
    addc_toNat (Tw + c) hi1 p (by have := Tw.isLt; have := c.isLt; have := p.isLt; omega_using [eq1])
  have val : (Tw + c + p).toNat + 2 ^ 64 * hi2.toNat = Tw.toNat + c.toNat + p.toNat := by
    omega_using [eq1, eq2]
  refine WP.mono (WP.keep [.rax, .rsi, .r10, .r8] (Q := fun t =>
      t.mem = s.mem.writeW (off B (e + 8 * w)) (Tw + c + p) ∧
      t.gpr .r10 = hi2 ∧ t.gpr .r8 = off B (e + 8)) ?_ rfl)
    fun t ⟨⟨hm, h10, h8'⟩, k⟩ => ⟨_, hm, by rw [h10]; exact val, ?_, h8', k⟩
  · unfold AdxSquare.redcTail
    xrun [State.ea, ix, addr0 h8 h14, hs.ld hZ, hs.st hZ, hTw, hc, hp, sx0, hi1, hi2,
      show s.gpr .r8 + 8 = off B (e + 8) by rw [h8, off_add8]]
    rfl
  · intro h
    rw [h10]
    have := Tw.isLt; have := c.isLt
    omega_using [eq1, eq2, h]

end VG.Proof.Bignum.X86_64.AdxSquare

end

end

/-! A complete row of Montgomery reduction, retaining its pending carry. -/

@[expose] public section

namespace VG.Proof.Bignum.X86_64.AdxSquare

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Proof.Bignum.X86_64
open VG.Proof.MlKem.X86_64 (Keep WP.keep)

theorem wv_mod_word (m : Mem) (B : Addr) (e : Nat) {w : Nat} (hw : 1 ≤ w) :
    wv m B e w % 2 ^ 64 = (word m B e).toNat := by
  rw [show w = (w - 1) + 1 by omega_arith, wv_low]
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero,
    Nat.mod_eq_of_lt (word m B e).isLt]

/-- A number split just before and just after its word `w`. -/
theorem wv_at_word (m : Mem) (B : Addr) (e w n : Nat) (hw : w < n) :
    wv m B e n = wv m B e w + 2 ^ (64 * w) *
      ((word m B (e + 8 * w)).toNat + 2 ^ 64 * wv m B (e + 8 * w + 8) (n - (w + 1))) := by
  have hn : n = w + ((n - (w + 1)) + 1) := by omega_arith
  have h := wv_add m B e w ((n - (w + 1)) + 1)
  rw [← hn, wv_low] at h
  exact h

/-- The multiply-add cancels its low word. -/
theorem redc_low {s t : State} {B : Addr} {e eN w C : Nat} {minv : BitVec 64} (hw : 1 ≤ w)
    (hinv : ((word s.mem B eN).toNat * minv.toNat + 1) % 2 ^ 64 = 0)
    (hv : wv t.mem B e w + 2 ^ (64 * w) * C = wv s.mem B e w +
      (redcU (word s.mem B e) minv).toNat * wv s.mem B eN w) : word t.mem B e = 0 := by
  have hR : 2 ^ (64 * w) % 2 ^ 64 = 0 := by
    rw [show 64 * w = 64 + 64 * (w - 1) by omega_arith, Nat.pow_add]
    simp only [Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
  apply BitVec.eq_of_toNat_eq
  change (word t.mem B e).toNat = 0
  rw [← wv_mod_word _ _ _ hw]
  calc
    wv t.mem B e w % 2 ^ 64 = (wv t.mem B e w + 2 ^ (64 * w) * C) % 2 ^ 64 := by
      simp only [Nat.add_mod, Nat.mul_mod, hR, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    _ = (wv s.mem B e w + (redcU (word s.mem B e) minv).toNat * wv s.mem B eN w) % 2 ^ 64 := congrArg (· % 2 ^ 64) hv
    _ = ((word s.mem B e).toNat + (redcU (word s.mem B e) minv).toNat * (word s.mem B eN).toNat) % 2 ^ 64 := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, wv_mod_word _ _ _ hw,
        Nat.mod_eq_of_lt (word s.mem B e).isLt, Nat.mod_eq_of_lt (word s.mem B eN).isLt]
    _ = 0 := by
      rw [Nat.add_comm]
      exact mont_low _ _ _ hinv

/-- A new radix digit extends the accumulated cancellation multiplier. -/
theorem digit_bound {q P u : Nat} (hq : q < P) (hu : u < 2 ^ 64) : q + P * u < P * 2 ^ 64 := by
  have h := Nat.mul_le_mul_left P (show u ≤ 2 ^ 64 - 1 by omega_using [hu])
  rw [Nat.mul_sub, Nat.mul_one] at h
  omega_using [hq, h]

/-- The pending carry stored above the reduced words, and a zero word above it. -/
theorem redcFinish_ok {len : Src} {s : State} {B : Addr} {Z e w : Nat} (hs : Scr s B Z)
    (h8 : s.gpr .r8 = off B e) (hl : readSrc s len = some (BitVec.ofNat 64 w)) (hZ : e + 8 * (w + 2) ≤ Z) :
    WP isa (.block (AdxSquare.redcFinish len)) s fun t =>
      wv t.mem B e (w + 2) = wv s.mem B e w + 2 ^ (64 * w) * (s.gpr .r10).toNat ∧
      Outside B (e + 8 * w) 16 s.mem t.mem ∧ Keep [.rax, .rsi] s t := by
  have hn := hs.nowrap
  refine WP.mono (WP.keep [.rax, .rsi] (Q := fun t =>
      t.mem = (s.mem.writeW (off B (e + 8 * w)) (s.gpr .r10)).writeW (off B (e + 8 * w + 8)) (0 : BitVec 64)) ?_ rfl)
    fun t ⟨hm, kt⟩ => ?_
  · unfold AdxSquare.redcFinish
    refine WP.movLen hl ?_
    xrun [State.ea, ix, h8, addr0 (p := B) (e := e) (j := w) rfl rfl,
      addr8 (p := B) (e := e) (j := w) rfl rfl,
      hs.st (show e + 8 * w + 8 ≤ Z by omega_using [hZ]), hs.st (show e + 8 * w + 8 + 8 ≤ Z by omega_using [hZ])]
    rfl
  · obtain ⟨hv, ho⟩ := write2 s.mem B (e + 8 * w) (s.gpr .r10) 0 (by omega_using [hZ, hn])
    rw [← hm] at hv ho
    refine ⟨?_, ho, kt⟩
    rw [wv_add, hv, ho.wv (by omega_using []) (by omega_using [hZ, hn])]
    simp

/-- `redcFinish` with `w` from the header. -/
theorem redcFinish_hdr_ok {s : State} {B : Addr} {Z e w : Nat} (hs : Scr s B Z)
    (h8 : s.gpr .r8 = off B e) (hdi : s.gpr .rdi = B) (hw : word s.mem B (8 * sW) = BitVec.ofNat 64 w)
    (hd : 8 * sW + 8 ≤ Z) (hZ : e + 8 * (w + 2) ≤ Z) :
    WP isa (.block (AdxSquare.redcFinish (.mem (hdr sW)))) s fun t =>
      wv t.mem B e (w + 2) = wv s.mem B e w + 2 ^ (64 * w) * (s.gpr .r10).toNat ∧
      Outside B (e + 8 * w) 16 s.mem t.mem ∧ Keep [.rax, .rsi] s t :=
  redcFinish_ok hs h8 (by
    rw [readSrc_word hs (by simp only [State.ea, hdr, hdi]; exact hdrOff B sW) hd]; exact congrArg some hw) hZ

end VG.Proof.Bignum.X86_64.AdxSquare
