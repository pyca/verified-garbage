module

import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Bignum.X86_64.AdxRow
public import VerifiedGarbage.Proof.Bignum.X86_64.OpAt
public import VerifiedGarbage.Proof.Bignum.X86_64.MontMul
public import VerifiedGarbage.Impl.Bignum.X86_64.Adx
import VerifiedGarbage.Proof.Bignum.X86_64.Csub
import VerifiedGarbage.Proof.Bignum.X86_64.Row
import VerifiedGarbage.Proof.Bignum.X86_64.Loop
import VerifiedGarbage.Proof.Bignum.Math

/-!
# Multiword arithmetic on x86-64: the BMI2/ADX Montgomery multiplication

`zeroWin` clears the `2 w + 2` words from the first window (`zeroWin_ok`);
the rows (`rows_ok`) keep the window `T < 2m` and
`2^(64 i) T ≡ (a mod 2^(64 i)) b (mod m)`, as the baseline's rounds do, the
window moving up a word a row.
-/

@[expose] public section

namespace VG.Proof.Bignum.X86_64

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public VG.Impl.Bignum.X86_64.Adx
open VG.Proof.MlKem.X86_64 (Keep WP.keep)

/-! ## Clearing the windows -/

theorem wv_zero {m : Mem} {B : Addr} {d n : Nat} (h : ∀ k < n, word m B (d + 8 * k) = 0) : wv m B d n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wv, ih fun k hk => h k (by omega_using [hk]), h n (by omega_using [])]; rfl

structure ZwInv (s₀ : State) (B : Addr) (Z A : Nat) (j : Nat) (t : State) : Prop where
  scr : Scr t B Z
  keep : Keep [.r14] s₀ t
  r14 : t.gpr .r14 = BitVec.ofNat 64 j
  out : Outside B A (8 * j) s₀.mem t.mem
  val : ∀ k < j, word t.mem B (A + 8 * k) = 0

/-- `zeroWin`: the `2 w + 2` words from `r8` cleared. -/
theorem zeroWin_ok {s : State} {B : Addr} {Z w A : Nat} (hs : Scr s B Z) (h8 : s.gpr .r8 = off B A)
    (hbx : s.gpr .rbx = BitVec.ofNat 64 w) (_hw : w < 2 ^ 60) (hA : A + 8 * (2 * w + 2) ≤ Z) :
    WP isa zeroWin s fun t => (∀ k < 2 * w + 2, word t.mem B (A + 8 * k) = 0) ∧
      Outside B A (8 * (2 * w + 2)) s.mem t.mem ∧ Keep [.rax, .rcx, .r14] s t := by
  have hn := hs.nowrap
  unfold zeroWin
  refine WP.seq (WP.mono (WP.keep [.rax, .rcx, .r14] (Q := fun t => t.gpr .rax = 0 ∧
      t.gpr .rcx = BitVec.ofNat 64 (2 * w + 2) ∧ t.gpr .r14 = BitVec.ofNat 64 0 ∧ t.mem = s.mem) ?_ rfl)
    fun s₁ ⟨⟨hax, hcx, h14, hm₁⟩, k₁⟩ => ?_)
  · have : BitVec.ofNat 64 w + BitVec.ofNat 64 w + 2 = BitVec.ofNat 64 (2 * w + 2) := by
      rw [← BitVec.ofNat_add, show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
      congr 1; omega_using []
    xrun [hbx, this]
  obtain hs₁ := hs.congr k₁.2.2
  refine WP.mono (wp_upto (a := 0) (N := 2 * w + 2) (by omega_using []) (ZwInv s₁ B Z A) ?_ (fun _ h => h)
    ⟨hs₁, Keep.refl _ _, h14, Outside.refl _ _ _ _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩)
    fun t hI => ⟨hI.val, hm₁ ▸ hI.out, (k₁.trans hI.keep).mono (by decide)⟩
  intro j _ hj t hI
  obtain t8 : t.gpr .r8 = off B A := (hI.keep.gpr (by decide)).trans ((k₁.gpr (by decide)).trans h8)
  obtain tax : t.gpr .rax = 0 := (hI.keep.gpr (by decide)).trans hax
  obtain tcx : t.gpr .rcx = BitVec.ofNat 64 (2 * w + 2) := (hI.keep.gpr (by decide)).trans hcx
  refine WP.mono (WP.keep [.r14] (Q := fun t' => t'.mem = t.mem.writeW (off B (A + 8 * j)) (0 : BitVec 64) ∧
      t'.gpr .r14 = BitVec.ofNat 64 (j + 1) ∧ t'.zf = some (decide (j + 1 = 2 * w + 2)))
    (by xrun [State.ea, ix, addr0 t8 hI.r14, hI.scr.st (show A + 8 * j + 8 ≤ Z by omega_using [hA, hj]), tax, tcx,
      show t.gpr .r14 + 1 = BitVec.ofNat 64 (j + 1) by rw [hI.r14, ofNat_add_one],
      ofNat_sub_beq (show j + 1 < 2 ^ 64 by omega_using [hA, hn, hj]) (show 2 * w + 2 < 2 ^ 64 by omega_using [hA, hn])]) rfl)
    fun t' ⟨⟨hm, h14', hz⟩, k'⟩ => ⟨hz, ?_⟩
  obtain o' := writeW_outside t.mem B (0 : BitVec 64) (d := A + 8 * j) (by omega_using [hA, hn, hj])
  refine ⟨hI.scr.congr k'.2.2, (hI.keep.trans k').mono (by decide), h14', ?_, fun k hk => ?_⟩
  · rw [hm]
    exact (hI.out.mono (o' := A) (n' := 8 * (j + 1)) (Nat.le_refl _) (by omega_using [])).trans
      (o'.mono (o' := A) (n' := 8 * (j + 1)) (by omega_using []) (by omega_using []))
  · rw [hm]
    by_cases hkj : k = j
    · subst hkj; exact word_writeW_self _ _ _ _
    · rw [o'.word (by omega_using [hkj]) (by omega_using [hA, hn, hj, hk])]; exact hI.val k (by omega_using [hk, hkj])

/-! ## The multiplication -/

/-- `setup cb`: `b`, `m`, the first window and `w` from the header, for the
slot `sArr cb` holding the base of `b`. -/
theorem adxSetupV_ok {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} (hs : Scr s B Z) (hdi : s.gpr .rdi = B)
    (hH : Hdr s.mem B w minv) (hZ : slot w 8 ≤ Z) {cb b : Nat} (pb : OpAt s.mem B w cb b) (qb : cb < 11) :
    WP isa (.block (setup cb)) s fun t => t.gpr .r9 = off B (slot w b) ∧
      t.gpr .r10 = off B (slot w aN) ∧ t.gpr .r8 = off B (slot w aAcc + 16) ∧ t.gpr .rbx = BitVec.ofNat 64 w ∧
      t.mem = s.mem ∧ Keep [.r9, .r10, .r8, .rbx] s t := by
  have hn := hs.nowrap
  obtain hl : ∀ i < 32, InRegions (s.rd ++ s.wr) (off B (8 * i)) 8 := fun i hi =>
    hs.ld (by have := hdr_lt_slot w 8 hi; omega_using [hZ, this])
  refine WP.mono (WP.keep [.r9, .r10, .r8, .rbx] (Q := fun t => t.gpr .r9 = off B (slot w b) ∧
      t.gpr .r10 = off B (slot w aN) ∧ t.gpr .r8 = off B (slot w aAcc + 16) ∧ t.gpr .rbx = BitVec.ofNat 64 w ∧
      t.mem = s.mem) ?_ rfl) fun t ⟨h, k⟩ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, k⟩
  unfold setup
  xrun [State.ea, hdr, hdi, hdrOff, hl (sArr cb) (by unfold sArr; omega_using [qb]), hl (sArr aN) (by decide),
    hl (sArr aAcc) (by decide), hl sW (by decide), show word s.mem B (8 * sArr cb) = _ from pb,
    hH.harr aN (by decide), hH.harr aAcc (by decide), hH.hw, off_add16]

/-- `setup b`: `b`, `m`, the first window and `w` from the header. -/
theorem adxSetup_ok {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} (hs : Scr s B Z) (hdi : s.gpr .rdi = B)
    (hH : Hdr s.mem B w minv) (hZ : slot w 8 ≤ Z) {b : Nat} (hb : b < 8) :
    WP isa (.block (setup b)) s fun t => t.gpr .r9 = off B (slot w b) ∧
      t.gpr .r10 = off B (slot w aN) ∧ t.gpr .r8 = off B (slot w aAcc + 16) ∧ t.gpr .rbx = BitVec.ofNat 64 w ∧
      t.mem = s.mem ∧ Keep [.r9, .r10, .r8, .rbx] s t :=
  adxSetupV_ok hs hdi hH hZ (hH.opAt hb) (by omega_arith)

/-- `finishBases co`: `w`, the result `aTmp`, `aAcc` and `o` from the header,
for the slot `sArr co` holding the base of `o`. -/
theorem finishBasesV_ok {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} (hs : Scr s B Z)
    (hdi : s.gpr .rdi = B) (hH : Hdr s.mem B w minv) (hZ : slot w 8 ≤ Z) {co o : Nat} (po : OpAt s.mem B w co o)
    (qo : co < 11) :
    WP isa (.block (finishBases co)) s fun t => t.gpr .r12 = BitVec.ofNat 64 w ∧
      t.gpr .r8 = off B (slot w aTmp) ∧ t.gpr .rsi = off B (slot w aAcc) ∧ t.gpr .rbx = off B (slot w o) ∧
      t.mem = s.mem ∧ Keep [.r12, .r8, .rsi, .rbx] s t := by
  have hn := hs.nowrap
  obtain hl : ∀ i < 32, InRegions (s.rd ++ s.wr) (off B (8 * i)) 8 := fun i hi =>
    hs.ld (by have := hdr_lt_slot w 8 hi; omega_using [hZ, this])
  refine WP.mono (WP.keep [.r12, .r8, .rsi, .rbx] (Q := fun t => t.gpr .r12 = BitVec.ofNat 64 w ∧
      t.gpr .r8 = off B (slot w aTmp) ∧ t.gpr .rsi = off B (slot w aAcc) ∧ t.gpr .rbx = off B (slot w o) ∧
      t.mem = s.mem) ?_ rfl) fun t ⟨h, k⟩ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, k⟩
  unfold finishBases
  xrun [State.ea, hdr, hdi, hdrOff, hl sW (by decide), hl (sArr aTmp) (by decide), hl (sArr aAcc) (by decide),
    hl (sArr co) (by unfold sArr; omega_using [qo]), hH.hw, hH.harr aTmp (by decide), hH.harr aAcc (by decide),
    show word s.mem B (8 * sArr co) = _ from po]

/-- `finishBases o`: `w`, the result `aTmp`, `aAcc` and `o` from the header. -/
theorem finishBases_ok {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} (hs : Scr s B Z)
    (hdi : s.gpr .rdi = B) (hH : Hdr s.mem B w minv) (hZ : slot w 8 ≤ Z) {o : Nat} (ho : o < 8) :
    WP isa (.block (finishBases o)) s fun t => t.gpr .r12 = BitVec.ofNat 64 w ∧
      t.gpr .r8 = off B (slot w aTmp) ∧ t.gpr .rsi = off B (slot w aAcc) ∧ t.gpr .rbx = off B (slot w o) ∧
      t.mem = s.mem ∧ Keep [.r12, .r8, .rsi, .rbx] s t :=
  finishBasesV_ok hs hdi hH hZ (hH.opAt ho) (by omega_using [ho])

/-- What `sizeTest` tests. -/
def SizeOk (w : Nat) : Prop := w % 4 = 0 ∧ 4 ≤ w ∧ w < 2 ^ 30 + 4

instance (w : Nat) : Decidable (SizeOk w) := inferInstanceAs (Decidable (_ ∧ _))

end VG.Proof.Bignum.X86_64
