module

public import VerifiedGarbage.Impl.Bignum.RISCV64.PublicChecked
public import VerifiedGarbage.Proof.Bignum.RISCV64.PreR2
public meta import VerifiedGarbage.Proof.Bignum.RISCV64.Run
import VerifiedGarbage.Proof.Bignum.RISCV64.PubMont
import VerifiedGarbage.Proof.Bignum.RISCV64.Double64
import VerifiedGarbage.Proof.Bignum.RISCV64.MontFios
import VerifiedGarbage.Proof.Bignum.RISCV64.MontRounds
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Mont.Words32
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# `R² mod n` on RISC-V with its squares by calls

`r2C_ok`: `Precompute.r2`'s steps (`r2HiDbl`, `minv`), then its six
Montgomery squares by calls of `vg_bignum_mont_tail` (`PublicChecked.r2C`),
which write `ra`. Shared by the prime search and FFDH.
-/

@[expose] public section

namespace VG.Proof.Bignum.RISCV64

open VG VG.RISCV64 VG.RISCV64.RegUpd VG.Proof.Mont VG.Impl.Bignum VG.Impl.Bignum.RISCV64
open VG.Impl.Bignum.RISCV64.PublicChecked (r2SqC r2SquaresC r2C)
open VG.Proof.Bignum (slot Arrays)

/-! ## Squares by calls -/

/-- `r2SqC`: `x := x² R⁻¹ mod n`, `x` in array 1, by a call of `tail`. -/
theorem r2SqC_ok {s : State} {B : Addr} {Z w : Nat} (hs : Scr s B Z) (hw2 : 2 ≤ w) (hw' : w < 2 ^ 31)
    (hZ : slot w 8 ≤ Z) (h2 : s.gpr .a2 = off B (slot w 1)) (h5 : s.gpr .a5 = off B (slot w 2))
    (h6 : s.gpr .a6 = off B (slot w 3)) (h7 : s.gpr .a7 = off B (slot w 0))
    (ht0 : s.gpr .t0 = BitVec.ofNat 64 w)
    (hinv : ((Mont.word s.mem B (slot w 0)).toNat * (s.gpr .t1).toNat + 1) % 2 ^ 64 = 0)
    (hB : wordsVal s.mem B (slot w 1) w < wordsVal s.mem B (slot w 0) w) :
    WP isa r2SqC s fun t =>
      (wordsVal t.mem B (slot w 1) w < wordsVal s.mem B (slot w 0) w ∧
        wordsVal t.mem B (slot w 1) w * 2 ^ (64 * w) % wordsVal s.mem B (slot w 0) w =
          wordsVal s.mem B (slot w 1) w * wordsVal s.mem B (slot w 1) w % wordsVal s.mem B (slot w 0) w ∧
        Arrays B w [2, 3, 1] s.mem t.mem) ∧
      Keep (.ra :: VG.Proof.Bignum.RISCV64.sqRegs) s t := by
  unfold r2SqC
  refine WP.seq (WP.mono (WP.keep [.a3, .a4] (Q := fun t => t.gpr .a3 = off B (slot w 1) ∧
    t.gpr .a4 = off B (slot w 1) ∧ t.mem = s.mem) (by brun [h2, BitVec.add_zero]) (by rfl) (by rfl))
    fun t₀ ⟨⟨a3, a4, m0⟩, k0⟩ => ?_)
  rw [← m0] at hinv hB ⊢
  refine WP.mono (Pub.tailCallN_ok (hs.congr k0.2.2) (n := 8) (o := 1) (a := 1) (b := 1) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hw2 hw' hZ
    ((k0.gpr (by decide)).trans h2) a3 a4
    ((k0.gpr (by decide)).trans h5) ((k0.gpr (by decide)).trans h6) ((k0.gpr (by decide)).trans h7)
    ((k0.gpr (by decide)).trans ht0) (by rw [k0.gpr (by decide)]; exact hinv) hB)
    fun t ⟨h, k⟩ => ⟨h, (k0.trans k).mono (by decide)⟩

private theorem sqC_step {s t : State} {B : Addr} {Z w N e : Nat} (hw2 : 2 ≤ w) (hw' : w < 2 ^ 31)
    (hZ : slot w 8 ≤ Z) (hodd : N % 2 = 1) (h : SqFrame [.s8, .ra] s B Z w N e t) :
    WP isa r2SqC t fun u => SqFrame [.s8, .ra] s B Z w N (2 * e) u ∧ u.gpr .s8 = t.gpr .s8 := by
  have hnw := h.scr.nowrap
  have e : ∀ j, slot w j = hdrBytes + j * (8 * (w + 2)) := fun _ => rfl
  have e0 := e 0; have e1 := e 1; have e8 := e 8
  have hh : hdrBytes = 256 := rfl
  have hR := VG.Proof.Bignum.coprime_pow2 hodd (64 * w)
  refine WP.mono (r2SqC_ok h.scr hw2 hw' hZ h.a2 h.a5 h.a6 h.a7 h.t0 h.inv (by rw [h.n]; exact h.lt))
    fun u ⟨⟨ul, ue, uo⟩, k⟩ => ?_
  rw [h.n] at ul ue
  have uo' := arrays_outside uo
  have n0 : wordsVal u.mem B (slot w 0) w = N := by
    rw [Outside.wordsVal uo' (by omega_using [e0, e1]) (by omega_using [hw', e0, hh]), h.n]
  have w0 : Mont.word u.mem B (slot w 0) = Mont.word t.mem B (slot w 0) :=
    Outside.word uo' (by omega_using [e0, e1]) (by omega_using [e0, hh])
  have g : ∀ r ∈ [Reg.a2, .a5, .a6, .a7, .t0, .t1, .s8], u.gpr r = t.gpr r := fun r hr =>
    k.gpr (by revert r hr; decide)
  exact ⟨⟨h.scr.congr k.2.2, (g .a2 (by decide)).trans h.a2, (g .a5 (by decide)).trans h.a5,
    (g .a6 (by decide)).trans h.a6, (g .a7 (by decide)).trans h.a7, (g .t0 (by decide)).trans h.t0,
    by rw [g .t1 (by decide), w0]; exact h.inv, n0, ul, sq_step hR h.x ue, Outside.trans h.out uo',
    Keep.trans' h.keep (k.mono (by decide))⟩, g .s8 (by decide)⟩

/-- A square by a call (`r2SqC`) in `SqFrame [.ra]`, with the registers the
call keeps. -/
theorem sqCR_step {s t : State} {B : Addr} {Z w N e : Nat} (hw2 : 2 ≤ w) (hw' : w < 2 ^ 31)
    (hZ : slot w 8 ≤ Z) (hodd : N % 2 = 1) (h : SqFrame [.ra] s B Z w N e t) :
    WP isa r2SqC t fun u => SqFrame [.ra] s B Z w N (2 * e) u ∧ Keep (.ra :: VG.Proof.Bignum.RISCV64.sqRegs) t u := by
  have hnw := h.scr.nowrap
  have e : ∀ j, slot w j = hdrBytes + j * (8 * (w + 2)) := fun _ => rfl
  have e0 := e 0; have e1 := e 1; have e8 := e 8
  have hh : hdrBytes = 256 := rfl
  have hR := VG.Proof.Bignum.coprime_pow2 hodd (64 * w)
  refine WP.mono (r2SqC_ok h.scr hw2 hw' hZ h.a2 h.a5 h.a6 h.a7 h.t0 h.inv (by rw [h.n]; exact h.lt))
    fun u ⟨⟨ul, ue, uo⟩, k⟩ => ?_
  rw [h.n] at ul ue
  have uo' := arrays_outside uo
  have n0 : wordsVal u.mem B (slot w 0) w = N := by
    rw [Outside.wordsVal uo' (by omega_using [e0, e1]) (by omega_using [hw', e0, hh]), h.n]
  have w0 : Mont.word u.mem B (slot w 0) = Mont.word t.mem B (slot w 0) :=
    Outside.word uo' (by omega_using [e0, e1]) (by omega_using [e0, hh])
  have g : ∀ r ∈ [Reg.a2, .a5, .a6, .a7, .t0, .t1], u.gpr r = t.gpr r := fun r hr =>
    k.gpr (by revert r hr; decide)
  exact ⟨⟨h.scr.congr k.2.2, (g .a2 (by decide)).trans h.a2, (g .a5 (by decide)).trans h.a5,
    (g .a6 (by decide)).trans h.a6, (g .a7 (by decide)).trans h.a7, (g .t0 (by decide)).trans h.t0,
    by rw [g .t1 (by decide), w0]; exact h.inv, n0, ul, sq_step hR h.x ue, Outside.trans h.out uo',
    Keep.trans' h.keep (k.mono (by decide))⟩, k⟩

private theorem sqC_of_keep {s t u : State} {B : Addr} {Z w N e : Nat} (h : SqFrame [.s8, .ra] s B Z w N e t)
    (k : Keep [.s8] t u) (hm : u.mem = t.mem) : SqFrame [.s8, .ra] s B Z w N e u :=
  ⟨h.scr.congr k.2.2, (k.gpr (by decide)).trans h.a2, (k.gpr (by decide)).trans h.a5,
    (k.gpr (by decide)).trans h.a6, (k.gpr (by decide)).trans h.a7, (k.gpr (by decide)).trans h.t0,
    by rw [k.gpr (r := .t1) (by decide), hm]; exact h.inv,
    by rw [hm]; exact h.n, by rw [hm]; exact h.lt, by rw [hm]; exact h.x, by rw [hm]; exact h.out,
    Keep.trans' h.keep (k.mono (by decide))⟩

private theorem exec_li_six {s : State} {d : Reg} :
    exec (.li d 6) s = some (s.write d (BitVec.ofNat 64 6)) := by
  rw [exec_li (by decide)]; rfl

/-- `r2SquaresC`, with an odd `N` in array 0, `-N⁻¹ mod 2⁶⁴` in `t1` and `x ≡
2^w R (mod N)` below `N` in array 1: `x := 2^(128 w) mod N`, changing only
arrays 1–3. -/
theorem r2SquaresC_ok {s : State} {B : Addr} {Z w N : Nat} (hs : Scr s B Z) (hw2 : 2 ≤ w) (hw' : w < 2 ^ 31)
    (hZ : slot w 8 ≤ Z) (h2 : s.gpr .a2 = off B (slot w 1)) (h5 : s.gpr .a5 = off B (slot w 2))
    (h6 : s.gpr .a6 = off B (slot w 3)) (h7 : s.gpr .a7 = off B (slot w 0))
    (ht0 : s.gpr .t0 = BitVec.ofNat 64 w)
    (hinv : ((Mont.word s.mem B (slot w 0)).toNat * (s.gpr .t1).toNat + 1) % 2 ^ 64 = 0)
    (hN : wordsVal s.mem B (slot w 0) w = N) (hodd : N % 2 = 1)
    (hlt : wordsVal s.mem B (slot w 1) w < N)
    (hx : wordsVal s.mem B (slot w 1) w % N = 2 ^ w * 2 ^ (64 * w) % N) :
    WP isa r2SquaresC s fun t =>
      wordsVal t.mem B (slot w 1) w = 2 ^ (128 * w) % N ∧
      Outside B (slot w 1) (24 * (w + 2)) s.mem t.mem ∧ Keep (.s8 :: .ra :: VG.Proof.Bignum.RISCV64.sqRegs) s t := by
  have I0 : SqFrame [.s8, .ra] s B Z w N w s :=
    ⟨hs, h2, h5, h6, h7, ht0, hinv, hN, hlt, hx, Outside.refl _ _ _ _, Keep.refl _ _⟩
  unfold r2SquaresC
  refine WP.seq (WP.mono (WP.keep [.s8] (Q := fun u =>
    u.gpr .s8 = BitVec.ofNat 64 6 ∧ u.mem = s.mem)
    (by brun [exec_li_six]) (by rfl) (by rfl)) fun u ⟨⟨hc, hm⟩, k⟩ => ?_)
  let Inv : Nat → State → Prop := fun j u => SqFrame [.s8, .ra] s B Z w N (w * 2 ^ j) u
  refine WP.mono (wp_countdown (cnt := .s8) (N := 6) (by decide) (by decide) Inv
    (fun j _ t I _ => ?_) (by simp only [Inv, Nat.pow_zero, Nat.mul_one]; exact sqC_of_keep I0 k hm) hc)
    fun t I6 => ?_
  · refine WP.seq (WP.mono (sqC_step hw2 hw' hZ hodd I) fun u₁ ⟨I1, g⟩ => ?_)
    refine WP.mono (dec_ok u₁ .s8) fun u₂ e2 => ?_
    subst e2
    have he : w * 2 ^ (j + 1) = 2 * (w * 2 ^ j) := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    refine ⟨?_, ?_⟩
    · show SqFrame [.s8, .ra] s B Z w N (w * 2 ^ (j + 1)) _
      rw [he]
      exact sqC_of_keep I1 (Keep.write _ _ _) (mem_write _ _ _)
    · gsimp; rw [g]
  · refine ⟨?_, I6.out, I6.keep⟩
    have h6 : w * 2 ^ 6 = 64 * w := by rw [show (2 : Nat) ^ 6 = 64 from rfl, Nat.mul_comm]
    rw [← Nat.mod_eq_of_lt I6.lt, I6.x, h6, ← Nat.pow_add, show 64 * w + 64 * w = 128 * w by omega_using []]

/-- `r2C`, with `−N⁻¹` in `t1`: `Precompute.r2`'s steps, with the squares by
calls, which keep the inverse `minv` leaves. -/
theorem r2C_ok {s : State} {B : Addr} {Z w : Nat} (hs : Scr s B Z)
    (h2 : s.gpr .a2 = off B (slot w 1)) (h5 : s.gpr .a5 = off B (slot w 2)) (h6 : s.gpr .a6 = off B (slot w 3))
    (h7 : s.gpr .a7 = off B (slot w 0)) (ht0 : s.gpr .t0 = BitVec.ofNat 64 w)
    (hw : 2 ≤ w) (hw' : w < 2 ^ 31) (hZ : slot w 8 ≤ Z)
    (hN : 2 ^ (64 * (w - 1)) ≤ wordsVal s.mem B (slot w 0) w) (hodd : wordsVal s.mem B (slot w 0) w % 2 = 1) :
    WP isa r2C s fun t =>
      (wordsVal t.mem B (slot w 1) w = 2 ^ (128 * w) % wordsVal s.mem B (slot w 0) w ∧
        ((Mont.word s.mem B (slot w 0)).toNat * (t.gpr .t1).toNat + 1) % 2 ^ 64 = 0) ∧
      Outside B (slot w 1) (24 * (w + 2)) s.mem t.mem ∧ Keep (.ra :: .s8 :: r2Regs) s t := by
  have hnw := hs.nowrap
  obtain e : ∀ j, slot w j = hdrBytes + j * (8 * (w + 2)) := fun _ => rfl
  obtain e0 := e 0; have e1 := e 1; have e4 := e 4; have e8 := e 8
  have hh : hdrBytes = 256 := rfl
  obtain hlow : (Mont.word s.mem B (slot w 0)).toNat % 2 = 1 := by
    rw [fios_wordsVal_pred _ _ _ (show 1 ≤ w by omega)] at hodd
    omega
  generalize hNd : wordsVal s.mem B (slot w 0) w = N at hN hodd ⊢
  replace hN : 2 ^ (64 * (w - 1)) < N := Nat.lt_of_le_of_ne hN fun h => by
    rw [← h, show 64 * (w - 1) = (64 * (w - 1) - 1) + 1 by omega, Nat.pow_succ, Nat.mul_mod_left] at hodd
    exact absurd hodd (by decide)
  obtain hN0 : 0 < N := by omega
  unfold r2C
  refine WP.seq (WP.mono (r2HiDbl_ok hs h5 h6 h7 h2 ht0 hw hw' (by omega) hNd hN) fun s₃ ⟨x3, o3, k3⟩ => ?_)
  obtain n3 : wordsVal s₃.mem B (slot w 0) w = N := by rw [Outside.wordsVal o3 (by omega) (by omega), hNd]
  obtain w3 : Mont.word s₃.mem B (slot w 0) = Mont.word s.mem B (slot w 0) := Outside.word o3 (by omega) (by omega)
  refine WP.seq (WP.mono (minv_ok (hs.congr k3.2.2) ((k3.gpr (by decide)).trans h7) (slot_al8 w 0) (by omega)
    (by rw [w3]; exact hlow)) fun s₄ ⟨⟨i4, m4⟩, k4⟩ => ?_)
  obtain k34 := k3.trans k4
  obtain i4' : ((Mont.word s.mem B (slot w 0)).toNat * (s₄.gpr .t1).toNat + 1) % 2 ^ 64 = 0 := by rw [← w3]; exact i4
  rw [← m4] at x3 n3 w3
  refine WP.mono (r2SquaresC_ok (N := N) (hs.congr k34.2.2) hw hw' hZ ((k34.gpr (by decide)).trans h2)
    ((k34.gpr (by decide)).trans h5) ((k34.gpr (by decide)).trans h6) ((k34.gpr (by decide)).trans h7)
    ((k34.gpr (by decide)).trans ht0) (by rw [m4]; exact i4) n3 hodd
    (by rw [x3]; exact Nat.mod_lt _ hN0) (by rw [x3, Nat.mod_mod, Nat.pow_add]))
    fun t ⟨tx, to, tk⟩ => ⟨⟨tx, by rw [tk.gpr (by decide)]; exact i4'⟩, Outside.trans (by rw [m4]; exact o3) to,
      (k34.trans tk).mono (by decide)⟩

end VG.Proof.Bignum.RISCV64
