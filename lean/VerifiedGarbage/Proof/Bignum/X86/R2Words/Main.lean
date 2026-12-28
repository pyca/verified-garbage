module

public import VerifiedGarbage.Proof.Bignum.X86.PrecomputeRt.In
public import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Load
public import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Power
public import VerifiedGarbage.Proof.Bignum.X86.R2Words.Loop
public import VerifiedGarbage.Proof.Bignum.X86.R2Words.Norm
public import VerifiedGarbage.Proof.Bignum.X86.R2Words.Recip
import VerifiedGarbage.Proof.Bignum.WordStep32
import VerifiedGarbage.Proof.Bignum.WordTop32
import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Loops
import VerifiedGarbage.Proof.Framework.Omega


/-! # Doublings modulo the modulus, in the precomputation at a run-time width

`PublicRt`'s `double`, `reduce 4` and `select x d 4` (which set `edi` back
from argument 4, the working space) from `PcIn`: `doubleStep 4` doubles
number 4 modulo `M` (number 0) (`doubleStep_ok`), as `PublicRt`'s lemmas of
the same names.
-/

@[expose] public section

namespace VG.Proof.Bignum.X86.PrecomputeRt

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.PublicRt VG.Proof.Mont
open VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt VG.Proof.Bignum.X86
open VG.Proof.Bignum.X86.PublicRt

theorem double_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PcIn base bytes len args s) :
    WP isa double s fun u => Outside base (numAt len 5) (wb len + 4) s.mem u.mem ∧
      (∃ c : Bool, w32 u.mem base (numAt len 5 + wb len) = c.toNat ∧
        val32 u.mem base (numAt len 5) (nw len) + 2 ^ (32 * nw len) * c.toNat =
          val32 s.mem base (numAt len 4) (nw len) + val32 s.mem base (numAt len 4) (nw len)) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .esi] s u := by
  have f5 := (h.fits (j := 5) (by decide)).2
  have f4 := (h.fits (j := 4) (by decide)).1
  have dims := h.dimensions
  have wbe := wb_eq len
  have wbl := wb_le h.upper
  have nw' := h.scratch.nowrap
  have sep := numAt_apart len (x := 4) (d := 5) (by decide)
  unfold double
  refine WP.seq (slotPtr_ok (r := .esi) (t := .edx) (j := 5) (by decide) (by decide) h.edi h.width h.upper
    (by decide) fun u K m p _ => ?_)
  have hu := h.keep K (by decide) (by decide) (by rw [m]; exact Outside.refl _ _ _ _)
  refine slotPtr_ok (r := .ebx) (t := .edx) (j := 4) (by decide) (by decide) hu.edi hu.width h.upper (by decide)
    fun v Kv mv pv cv => wp_movS rfl fun w uw _ => WP.block_nil ?_
  have Kw : Keeps [.ebx, .ecx, .edx, .esi] s w :=
    ((K.mono (by decide)).trans (Kv.mono (by decide))).trans (uw.keeps.mono (by decide))
  have mw : w.mem = s.mem := by rw [uw.mem, mv, m]
  have hw := h.ws.of_keeps Kw
  refine WP.seq (WP.mono (doubleLoopS_ok hw (x := numAt len 4) (a := numAt len 5) (N := nw len)
    (by simp only [nw]; omega_using [dims]) (by omega_using [f4, wbe]) (by omega_using [f5, wbe]) (by omega_using [wbe, sep])
    (by rw [PtrAt, uw.other _ (by decide)]; exact pv)
    (by rw [PtrAt, uw.other _ (by decide), Kv.1 _ (by decide)]; exact p)
    (by rw [uw.other _ (by decide), cv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [wbl])]; exact wbe)
    uw.gpr) fun t ⟨O, ebp, ⟨c, ec, V⟩, Kt⟩ => ?_)
  have ht := hw.of_keeps Kt
  refine wp_movS rfl fun t₁ e₁ _ => wp_subS rfl fun t₂ e₂ _ => ?_
  have K₂ : Keeps [.eax] t t₂ := e₁.keeps.trans e₂.keeps
  have ebp₂ : PtrAt t₂ base .esi (numAt len 5 + 4 * nw len) := by rw [PtrAt, K₂.1 _ (by decide)]; exact ebp
  refine wp_storeS (ea_ptr (ht.of_keeps K₂) ebp₂ (d := 0) (by omega_using [f5, wbe]))
    (ws_write (ht.of_keeps K₂) (y := numAt len 5 + 4 * nw len + 0) (n := 4) (by omega_using [f5, wbe])) fun t₃ m₃ => WP.block_nil ?_
  have eax : (t₂.gpr .eax).toNat = c.toNat := by
    rw [e₂.gpr, e₁.gpr, e₁.other _ (by decide), ec]; cases c <;> rfl
  have mt₂ : t₂.mem = t.mem := by rw [e₂.mem, e₁.mem]
  refine ⟨?_, ⟨c, ?_, ?_⟩, (Kw.mono (by decide)).trans ((Kt.trans (K₂.mono (by decide))).trans (m₃.keeps _))⟩
  · rw [m₃.mem, mt₂, Nat.add_zero, ← mw]
    have O' : Outside base (numAt len 5) (wb len + 4) w.mem t.mem := O.mono (Nat.le_refl _) (by omega_using [wbe])
    exact O'.trans ((writeW32_outside _ _ _ (by omega_using [f5, wbe, nw'])).mono (by omega_using []) (by omega_using [wbe]))
  · rw [m₃.mem, mt₂, Nat.add_zero, ← wbe, w32_write_self, eax]
  · rw [m₃.mem, mt₂, Nat.add_zero, ← mw,
      (writeW32_outside t.mem base (t₂.gpr .eax) (by omega_using [f5, wbe, nw'])).val32 (by omega_using []) (by omega_using [f5, wbe, nw'])]
    exact V

theorem reduce_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PcIn base bytes len args s) :
    WP isa (reduce 4) s fun u => Outside base (numAt len 4) (wb len) s.mem u.mem ∧
      (∃ c : Bool, val32 u.mem base (numAt len 4) (nw len) + val32 s.mem base (numAt len 0) (nw len) =
          val32 s.mem base (numAt len 5) (nw len) + 2 ^ (32 * nw len) * c.toNat ∧
        u.gpr .ecx = cmask (decide (w32 s.mem base (numAt len 5 + wb len) < c.toNat))) ∧
      u.gpr .edi = s.gpr .edi ∧ Keeps [.eax, .ebx, .ecx, .edx, .esi, .edi] s u := by
  have f5 := (h.fits (j := 5) (by decide)).2
  have f4 := (h.fits (j := 4) (by decide)).1
  have f0 := (h.fits (j := 0) (by decide)).1
  have dims := h.dimensions
  have wbe := wb_eq len
  have wbl := wb_le h.upper
  have nw' := h.scratch.nowrap
  have s45 := numAt_apart len (x := 5) (d := 4) (by decide)
  have s40 := numAt_apart len (x := 0) (d := 4) (by decide)
  have e45 : numAt len 5 = numAt len 4 + wb len := numAt_succ len 4
  unfold reduce
  refine WP.seq (slotPtr_ok (r := .eax) (t := .edx) (j := 4) (by decide) (by decide) h.edi h.width h.upper
    (by decide) fun u K m p _ => ?_)
  have hu := h.keep K (by decide) (by decide) (by rw [m]; exact Outside.refl _ _ _ _)
  refine slotPtr_ok (r := .esi) (t := .edx) (j := 5) (by decide) (by decide) hu.edi hu.width h.upper (by decide)
    fun v Kv mv pv _ => ?_
  have hv := hu.keep Kv (by decide) (by decide) (by rw [mv]; exact Outside.refl _ _ _ _)
  refine slotPtr_ok (r := .ebx) (t := .edx) (j := 0) (by decide) (by decide) hv.edi hv.width h.upper (by decide)
    fun w Kw' mw' pw cw => wp_movS rfl fun w₁ e₁ _ => wp_movS rfl fun w₂ e₂ _ => WP.block_nil ?_
  have Kw : Keeps [.eax, .ebx, .ecx, .edx, .esi, .edi] s w₂ :=
    ((((K.mono (by decide)).trans (Kv.mono (by decide))).trans (Kw'.mono (by decide))).trans
      (e₁.keeps.mono (by decide))).trans (e₂.keeps.mono (by decide))
  have mw : w₂.mem = s.mem := by rw [e₂.mem, e₁.mem, mw', mv, m]
  have hw := h.ws.of_keeps Kw
  refine WP.seq (WP.mono (reduceLoopS_ok hw (a := numAt len 5) (m := numAt len 0) (d := numAt len 4)
    (N := nw len) (by simp only [nw]; omega_using [dims]) (by omega_using [f5, wbe]) (by omega_using [f0, wbe]) (by omega_using [f4, wbe]) (by omega_using [e45]) (by omega_using [wbe, s40])
    (by rw [PtrAt, e₂.other _ (by decide), e₁.other _ (by decide), Kw'.1 _ (by decide)]; exact pv)
    (by rw [PtrAt, e₂.other _ (by decide), e₁.other _ (by decide)]; exact pw)
    (by rw [PtrAt, e₂.other _ (by decide), e₁.gpr, Kw'.1 _ (by decide), Kv.1 _ (by decide)]; exact p)
    (by rw [e₂.other _ (by decide), e₁.other _ (by decide), cw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [wbl])]
        exact wbe)
    e₂.gpr) fun t ⟨O, ebp, ⟨c, ec, V⟩, Kt⟩ => ?_)
  have ht := hw.of_keeps Kt
  have top : w32 t.mem base (numAt len 5 + wb len) = w32 s.mem base (numAt len 5 + wb len) := by
    rw [O.w32 (d := numAt len 5 + wb len) (by omega_using [e45, wbe]) (by omega_using [f5, nw', e45, wbe]), mw]
  -- The mask: the top word less the borrow.
  refine wp_movS (readSrc_ptr ht ebp (d := 0) (by omega_using [f5, wbe])) fun t₁ u₁ _ => ?_
  refine wp_carry (by rw [u₁.other _ (by decide), ec]) fun t₂ u₂ c₂ => ?_
  refine wp_sbbS rfl c₂ fun t₃ u₃ c₃ => ?_
  refine wp_sbb_self c₃ fun t₄ u₄ => wp_movS rfl fun t₅ u₅ _ => ?_
  have K₅ : Keeps [.eax, .ecx] t t₅ :=
    ((((u₁.keeps.mono (by decide)).widen u₂.keeps).widen u₃.keeps).widen u₄.keeps).widen u₅.keeps
  have ht₅ := ht.of_keeps K₅
  have Kall : Keeps [.eax, .ebx, .ecx, .edx, .esi, .edi] s t₅ := Kw.trans (Kt.trans (K₅.mono (by decide)))
  have m₅ : t₅.mem = t.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have Oall : Outside base 0 bytes s.mem t₅.mem := by
    rw [m₅, ← mw]; exact O.mono (Nat.zero_le _) (by omega_using [f4, wbe])
  refine wp_movS ((h.stack 4 (by decide)).keep Kall (by decide) Oall).readSrc fun t₆ u₆ _ => WP.block_nil ?_
  refine ⟨by rw [u₆.mem, m₅, ← mw, wbe]; exact O, ⟨c, by rw [u₆.mem, m₅, ← mw]; exact V, ?_⟩, ?_, ?_⟩
  · rw [u₆.other _ (by decide), u₅.gpr, u₄.gpr, ← top]
    have eax₂ : (t₂.gpr .eax).toNat = w32 t.mem base (numAt len 5 + 4 * nw len) := by
      rw [u₂.other _ (by decide), u₁.gpr, Nat.add_zero]
    rw [wbe, ← eax₂, show (0 : BitVec 32).toNat = 0 from rfl, Nat.zero_add] at *
  · rw [u₆.gpr]; exact h.edi_eq
  · exact Kall.trans (u₆.keeps.mono (by decide))

theorem select_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PcIn base bytes len args s) {x d : Nat} (hx : x ≤ 7)
    (hd : d ≤ 7) (hxd : x ≠ d) {k : Bool} (hk : s.gpr .ecx = cmask k) :
    WP isa (select x d 4) s fun u => Outside base (numAt len d) (wb len) s.mem u.mem ∧
      val32 u.mem base (numAt len d) (nw len) =
        (if k then val32 s.mem base (numAt len x) (nw len) else val32 s.mem base (numAt len d) (nw len)) ∧
      u.gpr .edi = s.gpr .edi ∧ Keeps [.eax, .ebx, .edx, .esi, .edi] s u := by
  have fx := (h.fits hx).1
  have fd := (h.fits hd).1
  have dims := h.dimensions
  have wbe := wb_eq len
  have wbl := wb_le h.upper
  have sep := numAt_apart len hxd
  unfold select
  simp only [List.append_assoc]
  refine WP.seq (slotPtr_ok (r := .esi) (t := .edx) (j := x) (by decide) (by decide) h.edi h.width h.upper
    (by omega_using [hx]) fun u K m p _ => ?_)
  have hu := h.keep K (by decide) (by decide) (by rw [m]; exact Outside.refl _ _ _ _)
  refine slotPtr_ok (r := .ebx) (t := .edx) (j := d) (by decide) (by decide) hu.edi hu.width h.upper (by omega_using [hd])
    fun v Kv mv pv cv => wp_movS rfl fun w uw _ => WP.block_nil ?_
  have Kw : Keeps [.ebx, .edx, .esi, .edi] s w :=
    ((K.mono (by decide)).trans (Kv.mono (by decide))).trans (uw.keeps.mono (by decide))
  have mw : w.mem = s.mem := by rw [uw.mem, mv, m]
  have hw := h.ws.of_keeps Kw
  refine WP.seq (WP.mono (selectLoopS_ok hw (x := numAt len x) (d := numAt len d) (N := nw len) k
    (by simp only [nw]; omega_using [dims]) (by omega_using [fx, wbe]) (by omega_using [fd, wbe]) (by omega_using [wbe, sep])
    (by rw [PtrAt, uw.other _ (by decide), Kv.1 _ (by decide)]; exact p)
    (by rw [PtrAt, uw.other _ (by decide)]; exact pv)
    (by rw [uw.gpr, cv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [wbl])]; exact wbe)
    (by rw [uw.other _ (by decide), Kv.1 _ (by decide), K.1 _ (by decide)]; exact hk))
    fun t ⟨O, V, _, Kt⟩ => ?_)
  have Kall : Keeps [.eax, .ebx, .edx, .esi, .edi] s t := (Kw.mono (by decide)).trans Kt
  have Oall : Outside base 0 bytes s.mem t.mem := by rw [← mw]; exact O.mono (Nat.zero_le _) (by omega_using [fd, wbe])
  refine wp_movS ((h.stack 4 (by decide)).keep Kall (by decide) Oall).readSrc fun t₁ u₁ _ => WP.block_nil ?_
  refine ⟨by rw [u₁.mem, ← mw, wbe]; exact O, by rw [u₁.mem, V, mw], by rw [u₁.gpr]; exact h.edi_eq,
    Kall.trans (u₁.keeps.mono (by decide))⟩

theorem doubleStep_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PcIn base bytes len args s)
    (hT : val32 s.mem base (numAt len 4) (nw len) < val32 s.mem base (numAt len 0) (nw len)) :
    WP isa (doubleStep 4) s fun u =>
      Outside base (numAt len 4) (2 * wb len + 4) s.mem u.mem ∧
      val32 u.mem base (numAt len 4) (nw len) =
        (val32 s.mem base (numAt len 4) (nw len) + val32 s.mem base (numAt len 4) (nw len)) %
          val32 s.mem base (numAt len 0) (nw len) ∧
      u.gpr .edi = s.gpr .edi ∧ Keeps [.eax, .ebx, .ecx, .edx, .esi, .edi] s u := by
  have f5 := (h.fits (j := 5) (by decide)).2
  have wbe := wb_eq len
  have e45 : numAt len 5 = numAt len 4 + wb len := numAt_succ len 4
  have e04 : numAt len 4 = numAt len 0 + 4 * wb len := by simp only [numAt]; omega_using []
  have nw' := h.scratch.nowrap
  unfold doubleStep
  refine WP.seq (WP.mono (double_ok h) fun u₁ ⟨O₁, ⟨c, top₁, V₁⟩, K₁⟩ => ?_)
  have O₁' : Outside base 0 bytes s.mem u₁.mem := O₁.mono (Nat.zero_le _) (by omega_using [f5])
  have h₁ := h.keep K₁ (by decide) (by decide) O₁'
  have M₁ : val32 u₁.mem base (numAt len 0) (nw len) = val32 s.mem base (numAt len 0) (nw len) :=
    O₁.val32 (by omega_using [e45, e04, wbe]) (by omega_using [f5, nw', e45, e04, wbe])
  refine WP.seq (WP.mono (reduce_ok h₁) fun u₂ ⟨O₂, ⟨b, V₂, ec₂⟩, edi₂, K₂⟩ => ?_)
  have O₂' : Outside base 0 bytes u₁.mem u₂.mem := O₂.mono (Nat.zero_le _) (by omega_using [f5, e45])
  have h₂ := h₁.keep (Keeps.drop_edi (rs := [.eax, .ebx, .ecx, .edx, .esi]) K₂ edi₂) (by decide) (by decide) O₂'
  have S₂ : val32 u₂.mem base (numAt len 5) (nw len) = val32 u₁.mem base (numAt len 5) (nw len) :=
    O₂.val32 (by omega_using [e45, wbe]) (by omega_using [f5, nw', e45, wbe])
  refine WP.mono (select_ok h₂ (x := 5) (d := 4) (by decide) (by decide) (by decide) ec₂)
    fun u₃ ⟨O₃, V₃, edi₃, K₃⟩ => ⟨?_, ?_, ?_, ?_⟩
  · exact ((O₁.mono (by omega_using [e45]) (by omega_using [e45])).trans (O₂.mono (Nat.le_refl _) (by omega_using []))).trans
      (O₃.mono (Nat.le_refl _) (by omega_using []))
  · have key := select_mod' (X := 2 ^ (32 * nw len)) (Tl := val32 u₁.mem base (numAt len 5) (nw len))
      (D := val32 u₂.mem base (numAt len 4) (nw len)) (top := c.toNat) (c := b)
      (M := val32 s.mem base (numAt len 0) (nw len)) (val32_lt _ _ _ _) (val32_lt _ _ _ _)
      (by rw [V₁]; omega_using [hT]) (by rw [← M₁, V₂])
    rw [V₃, S₂, top₁, key, V₁]
  · rw [edi₃, edi₂, K₁.1 _ (by decide)]
  · exact ((K₁.mono (by decide)).trans (K₂.mono (by decide))).trans (K₃.mono (by decide))

end VG.Proof.Bignum.X86.PrecomputeRt

end

/-!
# `R2Words` on x86: `2^(10 B) mod M`

`seedX` sets number 4 to `2^(32 (W' - 1))` (`seedX_ok`), and `tail` doubles
it `10 B mod 32` times modulo `M` (`tail_ok`); with `norm`, `recip` and the
steps between them, `run` leaves `2^(10 B) mod M` (`run_ok`).
-/

@[expose] public section

namespace VG.Proof.Bignum.X86.R2Words

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86.PublicRt VG.Proof.Mont VG.Proof.Mont.X86
open VG.Proof.Mont.X86.Rt VG.Proof.Bignum.X86.PublicRt VG.Impl.Bignum.X86.R2Words VG.Proof.Bignum.X86.PrecomputeRt
open VG.Proof.Bignum.NormMask32 VG.Proof.Bignum.WordTop32

/-- A word of a number that is zero. -/
theorem w32_of_val32_zero {m : Mem} {base : Addr} {d n i : Nat} (h : val32 m base d n = 0) (hi : i < n) :
    w32 m base (d + 4 * i) = 0 := by
  rw [show n = i + (n - i - 1 + 1) by omega_using [hi], val32_append, Nat.add_comm (n - i - 1), val32_append, val32,
    val32] at h
  obtain h2 := Nat.two_pow_pos (32 * i)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.add_eq_zero_iff, Nat.mul_eq_zero, Nat.pos_iff_ne_zero.mp h2,
    false_or] at h
  exact h.2.1

/-- `seedX`: number 4 `2^(32 (W' - 1))` over `W'` words, and zero above. -/
theorem seedX_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PcIn base bytes len args s) :
    WP isa seedX s fun t => val32 t.mem base (numAt len 4) (wp len) = 2 ^ (32 * (wp len - 1)) ∧
      (∀ o, numAt len 4 + 4 * wp len ≤ o → o + 4 ≤ numAt len 5 → (o - numAt len 4) % 4 = 0 →
        w32 t.mem base o = 0) ∧
      Outside base (numAt len 4) (wb len) s.mem t.mem ∧ Keeps [.eax, .ecx, .edx, .ebp] s t := by
  have nw' := h.scratch.nowrap
  have dims := h.dimensions
  obtain f4 := (h.fits (j := 4) (by decide)).1
  obtain hwp := wp_le_nw (len := len)
  have hl := h.lower
  obtain hwp16 : 16 ≤ wp len := by simp only [wp]; omega_using [hl]
  obtain wbe := wb_eq len
  obtain e45 : numAt len 5 = numAt len 4 + wb len := numAt_succ len 4
  unfold seedX
  refine WP.seq (WP.mono (zero_ok h (j := 4) (by decide)) fun u ⟨O, Z, K⟩ => ?_)
  obtain hu := h.keep K (by decide) (by decide) (O.mono (Nat.zero_le _) (by omega_using [f4]))
  refine topPtr_ok hu (r := .eax) (t := .ecx) (j := 4) (i := 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega_using [hwp16]) fun v Kv mv pv _ => ?_
  refine wp_movS rfl fun v₁ V₁ _ => ?_
  obtain pv₁ : PtrAt v₁ base .eax (numAt len 4 + 4 * wp len - 4 * 1) := by rw [PtrAt, V₁.other _ (by decide)]; exact pv
  obtain ws₁ : Ws v₁ base bytes := hu.ws.of_wr (V₁.wr.trans Kv.2.2)
  refine wp_storeS (ea_ptr ws₁ pv₁ (d := 0) (by omega_using [f4, hwp, hwp16])) (ws_write ws₁ (by omega_using [f4, hwp, hwp16])) fun t M => WP.block_nil ?_
  obtain mt : t.mem = u.mem.writeW (off base (numAt len 4 + 4 * (wp len - 1))) (BitVec.ofNat 32 1) := by
    rw [M.mem, V₁.mem, mv, V₁.gpr, show numAt len 4 + 4 * wp len - 4 * 1 + 0 = numAt len 4 + 4 * (wp len - 1) by omega_using [hwp16]]
    rfl
  obtain Ot := writeW32_outside u.mem base (d := numAt len 4 + 4 * (wp len - 1)) (BitVec.ofNat 32 1) (by omega_using [nw', f4, hwp])
  rw [← mt] at Ot
  refine ⟨?_, fun o h1 h2 h3 => ?_, O.trans (Ot.mono (by omega_using []) (by omega_using [hwp, hwp16])),
    (K.mono (by decide)).trans ((Kv.mono (by decide)).trans ((V₁.keeps.mono (by decide)).trans (M.keeps _)))⟩
  · have Zw : val32 u.mem base (numAt len 4) (wp len - 1) = 0 := by
      have := Z
      rw [show nw len = (wp len - 1) + (nw len - (wp len - 1)) by omega_using [hwp, wbe], val32_append] at this
      omega_using [this]
    rw [show wp len = wp len - 1 + 1 by omega_using [hwp16], val32_succ, Ot.val32 (.inl (by omega_using [])) (by omega_using [nw', f4, hwp]), Zw,
      show wp len - 1 + 1 - 1 = wp len - 1 by omega_using [], mt, w32_write_self]
    simp
  · rw [Ot.w32 (.inr (by omega_using [hwp16, h1])) (by omega_using [nw', f4, e45, h2]), show o = numAt len 4 + 4 * ((o - numAt len 4) / 4) by omega_using [h1, h3]]
    exact w32_of_val32_zero Z (by omega_using [hwp, hwp16, wbe, e45, h2])

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `add d, src`, and ZF. -/
theorem wp_addZ {d : Reg} {src : Src} {v : BitVec 32} (h : readSrc s src = some v)
    (k : ∀ t, Upd s t d (s.gpr d + v) → t.zf = some (s.gpr d + v == 0) → WP isa (.block is) t Q) :
    WP isa (.block (.alu .add d src :: is)) s Q :=
  cons (by simp only [exec, execAlu, h, Option.bind_some]; rfl) (k _ (Upd.flags _ _ _ _ _ _) rfl)

end

/-- After `j` of `tail`'s doublings from `s`. -/
structure TailI (s : State) (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (j : Nat) (v : State) : Prop where
  pi : PcIn base bytes len args v
  x : val32 v.mem base (numAt len 4) (nw len) = val32 s.mem base (numAt len 4) (nw len) * 2 ^ j %
    val32 s.mem base (numAt len 0) (nw len)
  m : val32 v.mem base (numAt len 0) (nw len) = val32 s.mem base (numAt len 0) (nw len)
  cnt : w32 v.mem base oSteps = 16 - j
  out : Outside base oSteps (numAt len 4 + 2 * wb len + 4 - oSteps) s.mem v.mem
  keep : Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s v

/-- What `tail` gives. -/
def TailPost (s : State) (base : Addr) (len : Nat) (t : State) : Prop :=
  val32 t.mem base (numAt len 4) (nw len) =
      val32 s.mem base (numAt len 4) (nw len) * 2 ^ (16 * (Spec.Rsa.modulusWords len % 2)) %
        val32 s.mem base (numAt len 0) (nw len) ∧
    val32 t.mem base (numAt len 0) (nw len) = val32 s.mem base (numAt len 0) (nw len) ∧
    Outside base oSteps (numAt len 4 + 2 * wb len + 4 - oSteps) s.mem t.mem ∧
    Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t

/-- `tail`'s count: none of its doublings done, `ZF` set when there are none to do. -/
theorem tailHead_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PcIn base bytes len args s)
    (hT : val32 s.mem base (numAt len 4) (nw len) < val32 s.mem base (numAt len 0) (nw len)) :
    WP isa (.block tailHead) s fun u => PcIn base bytes len args u ∧ Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s u ∧
      (Spec.Rsa.modulusWords len % 2 = 1 → TailI s base bytes len args 0 u) ∧
      (Spec.Rsa.modulusWords len % 2 = 0 → TailPost s base len u) ∧
      u.zf = some (decide (Spec.Rsa.modulusWords len % 2 = 0)) := by
  have nw' := h.scratch.nowrap
  obtain f5 := (h.fits (j := 5) (by decide)).2
  obtain wbe := wb_eq len
  obtain hb := wb_le h.upper
  obtain e45 : numAt len 5 = numAt len 4 + wb len := numAt_succ len 4
  obtain e04 : numAt len 4 = numAt len 0 + 4 * wb len := by simp only [numAt]; omega_using []
  obtain e0 : numAt len 0 = 256 := by simp [numAt, numOff]
  unfold tailHead
  refine widthB_ok h.width h.upper fun u₁ K₁ m₁ e₁ => ?_
  refine wp_shr (by decide) fun u₂ U₂ => wp_logicS (Or.inl rfl) rfl fun u₃ U₃ => ?_
  refine wp_addS rfl fun u₄ U₄ _ => wp_addS rfl fun u₅ U₅ _ => wp_addS rfl fun u₆ U₆ _ =>
    wp_addZ rfl fun u₇ U z => ?_
  obtain K₇ : Keeps [.esi] s u₇ := K₁.trans ((((U₂.keeps.trans U₃.keeps).trans U₄.keeps).trans U₅.keeps).trans
    (U₆.keeps.trans U.keeps))
  obtain m₇ : u₇.mem = s.mem := by rw [U.mem, U₆.mem, U₅.mem, U₄.mem, U₃.mem, U₂.mem, m₁]
  obtain ws₇ : Ws u₇ base bytes := h.ws.of_wr K₇.2.2
  obtain di₇ : PtrAt u₇ base .edi 0 := by
    rw [PtrAt, K₇.1 _ (by decide), Nat.add_zero, Nat.mod_eq_of_lt (by omega_using [nw', f5])]; exact h.edi
  refine wp_storeS (ea_ptr ws₇ di₇ (d := oSteps) (by simp only [oSteps]; omega_using [f5, e45, e04, e0]))
    (ws_write ws₇ (by simp only [oSteps]; omega_using [f5, e45, e04, e0])) fun u M₇ => WP.block_nil ?_
  obtain K : Keeps [.esi] s u := K₇.trans (M₇.keeps _)
  obtain mu : u.mem = s.mem.writeW (off base oSteps) (u₇.gpr .esi) := by rw [M₇.mem, m₇, Nat.zero_add]
  obtain Ou := writeW32_outside s.mem base (d := oSteps) (u₇.gpr .esi) (by simp only [oSteps]; omega_using [])
  rw [← mu] at Ou
  obtain Ou' : Outside base oSteps (numAt len 4 + 2 * wb len + 4 - oSteps) s.mem u.mem :=
    Ou.mono (Nat.le_refl _) (by simp only [oSteps]; omega_using [e04, e0])
  obtain hu := h.keep K (by decide) (by decide) (Ou.mono (Nat.zero_le _) (by simp only [oSteps]; omega_using [f5, e45, e04, e0]))
  obtain X₀ : val32 u.mem base (numAt len 4) (nw len) = val32 s.mem base (numAt len 4) (nw len) :=
    Ou.val32 (.inr (by simp only [oSteps]; omega_using [e04, e0])) (by omega_using [nw', f5, e45, wbe])
  obtain M₀ : val32 u.mem base (numAt len 0) (nw len) = val32 s.mem base (numAt len 0) (nw len) :=
    Ou.val32 (.inr (by simp only [oSteps]; omega_using [e0])) (by omega_using [nw', f5, e45, e04, wbe])
  have hw : wb len = 8 * Spec.Rsa.modulusWords len := rfl
  obtain a₃ : (u₃.gpr .esi).toNat = Spec.Rsa.modulusWords len % 2 := by
    rw [U₃.gpr, ite_eq_left rfl, BitVec.toNat_and, U₂.gpr, BitVec.toNat_ushiftRight, e₁, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_using [hb]), Nat.shiftRight_eq_div_pow, show (1 : BitVec 32).toNat = 1 from rfl,
      Nat.and_one_is_mod, hw]
    omega_using []
  obtain hm2 : Spec.Rsa.modulusWords len % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain a₆ : (u₆.gpr .esi).toNat = 8 * (Spec.Rsa.modulusWords len % 2) := by
    rw [U₆.gpr, BitVec.toNat_add, U₅.gpr, BitVec.toNat_add, U₄.gpr, BitVec.toNat_add, a₃]; omega_using []
  obtain au : (u₇.gpr .esi).toNat = 16 * (Spec.Rsa.modulusWords len % 2) := by
    rw [U.gpr, BitVec.toNat_add, a₆]; omega_using []
  refine ⟨hu, K.mono (by decide), fun e1 => ⟨hu, ?_, M₀, ?_, Ou', K.mono (by decide)⟩, fun e => ⟨?_, M₀, Ou', K.mono (by decide)⟩, ?_⟩
  · rw [X₀, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hT]
  · rw [mu, w32_write_self, au, e1]
  · rw [X₀, e, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hT]
  · obtain ue : u₇.gpr .esi = BitVec.ofNat 32 (16 * (Spec.Rsa.modulusWords len % 2)) :=
      BitVec.eq_of_toNat_eq (by rw [au, BitVec.toNat_ofNat]; omega_using [])
    rw [M₇.zf, z, ← U.gpr, ue]
    rcases (show Spec.Rsa.modulusWords len % 2 = 0 ∨ Spec.Rsa.modulusWords len % 2 = 1 by omega_using []) with e | e <;>
      rw [e] <;> rfl

/-- One of `tail`'s doublings. -/
theorem tailIter_ok {s v : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32} {j : Nat}
    (h : PcIn base bytes len args s)
    (hT : val32 s.mem base (numAt len 4) (nw len) < val32 s.mem base (numAt len 0) (nw len))
    (hj : j < 16) (I : TailI s base bytes len args j v) :
    WP isa tailBody v fun w => TailI s base bytes len args (j + 1) w ∧ w.zf = some (decide (j + 1 = 16)) := by
  have nw' := h.scratch.nowrap
  obtain f5 := (h.fits (j := 5) (by decide)).2
  obtain wbe := wb_eq len
  obtain e45 : numAt len 5 = numAt len 4 + wb len := numAt_succ len 4
  obtain e04 : numAt len 4 = numAt len 0 + 4 * wb len := by simp only [numAt]; omega_using []
  obtain e0 : numAt len 0 = 256 := by simp [numAt, numOff]
  obtain ⟨hv, V, Mv, Cv, Ov, Kv⟩ := I
  unfold tailBody
  refine WP.seq (WP.mono (doubleStep_ok hv (by rw [V, Mv]; exact Nat.mod_lt _ (by omega_using [hT])))
    fun w ⟨Ow, Vw, dw, Kw⟩ => ?_)
  obtain Kw' := Keeps.drop_edi (rs := [.eax, .ebx, .ecx, .edx, .esi]) Kw dw
  obtain hw' := hv.keep Kw' (by decide) (by decide) (Ow.mono (by omega_using []) (by omega_using [f5, e45]))
  obtain ws : Ws w base bytes := hw'.ws
  obtain di : PtrAt w base .edi 0 := by rw [PtrAt, Nat.add_zero, Nat.mod_eq_of_lt (by omega_using [nw', f5])]; exact hw'.edi
  obtain rd := readSrc_ptr ws di (d := oSteps) (by simp only [oSteps]; omega_using [f5, e45, e04, e0])
  rw [Nat.zero_add] at rd
  refine wp_movS rd fun w₁ W₁ _ => wp_subZ rfl fun w₂ W₂ z₂ => ?_
  obtain K₂ : Keeps [.eax] w w₂ := (W₁.keeps.mono (by decide)).trans (W₂.keeps.mono (by decide))
  obtain ws₂ : Ws w₂ base bytes := ws.of_wr K₂.2.2
  obtain di₂ : PtrAt w₂ base .edi 0 := by rw [PtrAt, K₂.1 _ (by decide)]; exact di
  refine wp_storeS (ea_ptr ws₂ di₂ (d := oSteps) (by simp only [oSteps]; omega_using [f5, e45, e04, e0]))
    (ws_write ws₂ (by simp only [oSteps]; omega_using [f5, e45, e04, e0])) fun t M => WP.block_nil ?_
  obtain cw : w32 w.mem base oSteps = 16 - j := by
    rw [Ow.w32 (.inl (by simp only [oSteps]; omega_using [e04, e0])) (by simp only [oSteps]; omega_using [nw', f5, e45, e04, e0])]
    exact Cv
  obtain ⟨c₁, c₂⟩ := VG.Proof.Bignum.X86.PublicRt.count1_zf (N := 16) (x := w₁.gpr .eax) (by rw [W₁.gpr]; exact cw) hj
  obtain mt : t.mem = w.mem.writeW (off base oSteps) (w₁.gpr .eax - 1) := by
    rw [M.mem, W₂.mem, W₁.mem, Nat.zero_add, W₂.gpr]
  obtain Ot := writeW32_outside w.mem base (d := oSteps) (w₁.gpr .eax - 1) (by simp only [oSteps]; omega_using [])
  rw [← mt] at Ot
  obtain Mw : val32 w.mem base (numAt len 0) (nw len) = val32 s.mem base (numAt len 0) (nw len) := by
    rw [Ow.val32 (.inl (by omega_using [wbe, e04])) (by omega), Mv]
  refine ⟨⟨hw'.keep (K₂.trans (M.keeps _)) (by decide) (by decide)
      (Ot.mono (Nat.zero_le _) (by simp only [oSteps]; omega_using [f5, e45, e04, e0])), ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Ot.val32 (.inr (by simp only [oSteps]; omega_using [e04, e0])) (by omega_using [nw', f5, e45, wbe]), Vw, V, Mv,
      ← Nat.two_mul, Nat.mul_mod_mod, Nat.pow_succ]
    congr 1; rw [Nat.mul_comm 2, Nat.mul_assoc]
  · rw [Ot.val32 (.inr (by simp only [oSteps]; omega_using [e0])) (by omega_using [nw', f5, e45, e04, wbe]), Mw]
  · rw [mt, w32_write_self, c₁]
  · exact (Ov.trans (Ow.mono (by simp only [oSteps]; omega_using [e04, e0]) (by simp only [oSteps]; omega_using [e04, e0]))).trans
      (Ot.mono (Nat.le_refl _) (by simp only [oSteps]; omega_using [e04, e0]))
  · exact Kv.trans ((Kw'.mono (by decide)).trans ((K₂.trans (M.keeps _)).mono (by decide)))
  · rw [M.zf, z₂, c₂]

theorem TailI.post {s v : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (I : TailI s base bytes len args 16 v) (e : Spec.Rsa.modulusWords len % 2 = 1) : TailPost s base len v :=
  ⟨by rw [I.x, e], I.m, I.out, I.keep⟩

/-- `tail`: number 4 times `2^(10 B mod 32) = 2^(16 (B / 8 mod 2))` modulo `M`, the doublings counted at
176. -/
theorem tail_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PcIn base bytes len args s)
    (hT : val32 s.mem base (numAt len 4) (nw len) < val32 s.mem base (numAt len 0) (nw len)) :
    WP isa tail s (TailPost s base len) := by
  unfold tail
  refine WP.seq (WP.mono (tailHead_ok h hT) fun u ⟨_, _, odd, even, zu⟩ => ?_)
  refine WP.ite _ zu (fun e => WP.block_nil (even (by simpa using e))) (fun e => ?_)
  obtain e1 : Spec.Rsa.modulusWords len % 2 = 1 := by simp only [decide_eq_false_iff_not] at e; omega_using [e]
  exact WP.mono (countLoop (N := 16) (by decide) (fun j v => TailI s base bytes len args j v)
    (fun j v hj I => tailIter_ok h hT hj I) (odd e1)) fun t I => I.post e1

/-- A number of zero words. -/
theorem val32_eq_zero {m : Mem} {base : Addr} {d : Nat} :
    ∀ {k : Nat}, (∀ j < k, w32 m base (d + 4 * j) = 0) → val32 m base d k = 0
  | 0, _ => rfl
  | k + 1, h => by rw [val32_succ, val32_eq_zero fun j hj => h j (by omega_using [hj]), h k (by omega_using [])]; rfl

/-- `x = a + G b` with `a, x < G`: `b = 0`. -/
theorem hi_zero {x a G b : Nat} (hx : x = a + G * b) (hxG : x < G) : b = 0 := by
  by_contra hb
  have := Nat.mul_le_mul_left G (show 1 ≤ b by omega_using [hb])
  omega_using [hx, hxG, this]

/-- What the modulus gives: `M` in number 0 of `n_len` bytes, odd, with its
first byte not zero. -/
structure ModIn (s : State) (base : Addr) (len M : Nat) : Prop where
  val : val32 s.mem base (numAt len 0) (nw len) = M
  lo : 2 ^ (8 * (len - 1)) ≤ M
  hi : M < 2 ^ (8 * len)
  odd : M % 2 = 1

/-- `prep`: what the steps need (`LoopPre`) in the state `s₃` before `count`,
and none of them yet. -/
theorem prep_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32} {M : Nat}
    (h : PcIn base bytes len args s) (hmod : ModIn s base len M) :
    WP isa prep s fun u => ∃ s₃ z, LoopPre s₃ base bytes len args M z ∧ StI s₃ base bytes len args M 0 u ∧
      (∀ o, numAt len 0 ≤ o → o + 4 ≤ numAt len 4 → w32 s₃.mem base o = w32 s.mem base o) ∧
      (∀ o, numAt len 4 + 4 * wp len ≤ o → o + 4 ≤ numAt len 5 → (o - numAt len 4) % 4 = 0 →
        w32 s₃.mem base o = 0) ∧
      Outside base oP (numAt len 4 + wb len - oP) s.mem s₃.mem ∧ Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s s₃ := by
  obtain ⟨hM, hlo, hhi, hodd⟩ := hmod
  have nw' := h.scratch.nowrap
  have dims := h.dimensions
  obtain f5 := (h.fits (j := 5) (by decide)).2
  obtain hwp := wp_le_nw (len := len)
  have hl := h.lower
  have hu := h.upper
  obtain hwp16 : 16 ≤ wp len := by simp only [wp]; omega_using [hl]
  obtain hwl : len ≤ 4 * wp len ∧ 4 * wp len ≤ len + 3 := by simp only [wp]; omega_using []
  obtain wbe := wb_eq len
  obtain e0 : numAt len 0 = 256 := by simp [numAt, numOff]
  obtain e4 : numAt len 4 = 256 + 4 * wb len := by simp [numAt, numOff]
  obtain e5 : numAt len 5 = 256 + 5 * wb len := by simp [numAt, numOff]
  -- `M` over `W'` words, its top two words `T ≠ 0` and `U`.
  obtain hMW : M < 2 ^ (32 * wp len) := Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega_using [hwl]))
  obtain hsplit := val32_append s.mem base (numAt len 0) (wp len) (nw len - wp len)
  rw [Nat.add_sub_cancel' (by omega_using [hwp, wbe]), hM] at hsplit
  obtain hhi0 := hi_zero hsplit hMW
  obtain hMv : val32 s.mem base (numAt len 0) (wp len) = M := by rw [hsplit, hhi0, Nat.mul_zero, Nat.add_zero]
  obtain hupM : ∀ j < nw len - wp len, w32 s.mem base (numAt len 0 + 4 * wp len + 4 * j) = 0 := fun j hj =>
    w32_of_val32_zero hhi0 hj
  obtain ⟨k, hk⟩ : ∃ k, wp len = k + 2 := ⟨wp len - 2, by omega_using [hwp16]⟩
  obtain h2 := val32_top2 s.mem base (numAt len 0) k
  rw [← hk, hMv] at h2
  obtain ⟨T, hT⟩ : ∃ T, T = w32 s.mem base (numAt len 0 + 4 * (k + 1)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = w32 s.mem base (numAt len 0 + 4 * k) := ⟨_, rfl⟩
  rw [← hT, ← hU] at h2
  obtain hT' : T < 2 ^ 32 := hT ▸ (s.mem.readW _ 32).isLt
  obtain hU' : U < 2 ^ 32 := hU ▸ (s.mem.readW _ 32).isLt
  generalize hL : val32 s.mem base (numAt len 0) k = L at h2
  obtain hLk : L < 2 ^ (32 * k) := hL ▸ val32_lt _ _ _ _
  obtain hK := Nat.two_pow_pos (32 * k)
  generalize hKd : 2 ^ (32 * k) = K at h2 hLk hK
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc] at h2
  obtain hKW : K * 2 ^ 32 = 2 ^ (32 * (wp len - 1)) := by
    rw [← hKd, ← Nat.pow_add, show 32 * k + 32 = 32 * (wp len - 1) by omega_using [hk]]
  obtain hKW' : K * 2 ^ 32 * 2 ^ 32 = 2 ^ (32 * wp len) := by
    rw [hKW, ← Nat.pow_add, show 32 * (wp len - 1) + 32 = 32 * wp len by omega_using [hwp16]]
  obtain hMK : M < K * 2 ^ 32 * (T + 1) := by
    have : K * U + K ≤ K * 2 ^ 32 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left K hU'
    rw [Nat.mul_add, Nat.mul_one]; omega_using [hlo, hhi, hodd, hMW, hsplit, hT, hT', h2, hLk, hK, hKW, hKW', this]
  obtain hlo' : 2 ^ (32 * (wp len - 1)) ≤ M := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega_using [hwl])) hlo
  obtain hT0 : 0 < T := by
    by_contra e
    rw [show T = 0 by omega_using [e], Nat.zero_add, Nat.mul_one, hKW] at hMK
    omega_using [hM, hlo, hhi, hodd, nw', dims, f5, hwp, hl, hu, hwp16, hwl, wbe, e0, e4, e5, hMW, hsplit, hhi0, hMv, hk, hT, hU, hT', hU', hL, hKd, h2, hLk, hK, hKW, hKW', hMK, hlo', e]
  -- `p = 2^z`, `d`.
  obtain ⟨z, hz⟩ : ∃ z, z = lz T := ⟨_, rfl⟩
  obtain hz31 : z ≤ 31 := by rw [hz]; unfold lz; omega_using []
  obtain ⟨sb1, sb2⟩ := shifted_bounds hT0 hT' (Nat.le_refl (lz T))
  rw [← hz] at sb1 sb2
  rw [ite_eq_left rfl] at sb2
  obtain hTz : (T + 1) * 2 ^ z ≤ 2 ^ 32 := by
    obtain e : 2 ^ 32 = 2 ^ (32 - z) * 2 ^ z := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega_using [hz31])]
    obtain hlt : T < 2 ^ (32 - z) := by rw [e] at sb1; exact Nat.lt_of_mul_lt_mul_right sb1
    rw [e]; exact Nat.mul_le_mul_right _ hlt
  obtain hdeq : T * 2 ^ z + U * 2 ^ z / 2 ^ 32 = M * 2 ^ z / 2 ^ (32 * (wp len - 1)) := by
    rw [h2, ← hKW, VG.Proof.Bignum.WordStep32.shl_div (by omega_using [hz31]) hLk]
  obtain hd1 : 2 ^ 31 ≤ M * 2 ^ z / 2 ^ (32 * (wp len - 1)) := by
    rw [← hdeq]; have := Nat.div_mul_le_self (T * 2 ^ z) (2 ^ 31); omega_using [sb2]
  obtain hMw : M * 2 ^ z < 2 ^ (32 * wp len) := by
    rw [← hKW']
    calc M * 2 ^ z < K * 2 ^ 32 * (T + 1) * 2 ^ z := Nat.mul_lt_mul_of_pos_right hMK (Nat.two_pow_pos z)
      _ = K * 2 ^ 32 * ((T + 1) * 2 ^ z) := by rw [Nat.mul_assoc]
      _ ≤ K * 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_left _ hTz
  obtain hd2 : M * 2 ^ z / 2 ^ (32 * (wp len - 1)) < 2 ^ 32 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hKW, Nat.mul_comm (2 ^ 32), hKW']; exact hMw
  obtain hxm : 2 ^ (32 * (wp len - 1)) < M := by
    rcases Nat.lt_or_eq_of_le hlo' with e | e
    · exact e
    · exfalso; rw [← e, show 32 * (wp len - 1) = 32 * (wp len - 1) - 1 + 1 by omega_using [hwp16], Nat.pow_succ] at hodd; omega_using [hM, hlo, hhi, hodd, nw', dims, f5, hwp, hl, hu, hwp16, hwl, wbe, e0, e4, e5, hMW, hsplit, hhi0, hMv, hk, hT, hU, hT', hU', hL, hKd, h2, hLk, hK, hKW, hKW', hMK, hlo', hT0, hz, hz31, sb1, sb2, hTz, hdeq, hd1, hMw, hd2, e]
  -- `d₁`, from `M`'s third word `V`.
  obtain ⟨V, hV⟩ : ∃ V, V = w32 s.mem base (numAt len 0 + 4 * (k - 1)) := ⟨_, rfl⟩
  obtain hd1eq : U * 2 ^ z % 2 ^ 32 + V * 2 ^ z / 2 ^ 32 = M * 2 ^ z / 2 ^ (32 * (wp len - 2)) % 2 ^ 32 := by
    obtain hV' : V < 2 ^ 32 := hV ▸ (s.mem.readW _ 32).isLt
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain h3 := val32_top3 s.mem base (numAt len 0) k'
    rw [show k' + 1 + 1 = k' + 2 from rfl] at hT
    rw [show k' + 1 - 1 = k' by omega_using []] at hV
    rw [show k' + 3 = wp len by omega_using [hk], hMv, ← hT, ← hU, ← hV] at h3
    rw [h3, show 32 * (wp len - 2) = 32 * k' + 32 by omega_using [hk], Nat.pow_add,
      VG.Proof.Bignum.WordStep32.shl_div (by omega_using [hz31]) (val32_lt _ _ _ _)]
    obtain hlo := VG.Proof.Bignum.WordStep32.lohi_lt (a := V) (b := U) (z := z) (by omega_using [hz31]) hV'
    rw [Nat.add_mul, Nat.mul_assoc]
    generalize V * 2 ^ z / 2 ^ 32 = hv at hlo ⊢
    generalize U * 2 ^ z = A at hlo ⊢
    generalize T * 2 ^ z = B
    omega_using [hlo]
  -- `p`, `d` and `d₁`, then `v`.
  unfold prep
  simp only [seqs]
  refine WP.seq (WP.mono (norm_ok h (T := T) (U := U) (V := V)
    (by rw [hT]; congr 1; omega_using [hk]) (by rw [hU]; congr 1; omega_using [hk]) (by rw [hV]; congr 1; omega_using [hwp16, hk]) hT0)
    fun u₁ ⟨P₁, D₁, D1₁, O₁, K₁⟩ => ?_)
  rw [← hz] at P₁ D₁ D1₁
  rw [hdeq] at D₁
  rw [hd1eq] at D1₁
  obtain h₁ := h.keep K₁ (by decide) (by decide) (O₁.mono (by omega_using []) (by simp only [oP]; omega_using [f5, e5]))
  refine WP.seq (WP.mono (recip_ok h₁ D₁ hd1 hd2) fun u₂ ⟨V₂, O₂, K₂⟩ => ?_)
  obtain h₂ := h₁.keep K₂ (by decide) (by decide) (O₂.mono (by omega_using []) (by simp only [oV]; omega_using [f5, e5]))
  -- `x = 2^(32 (W' - 1))`.
  refine WP.seq (WP.mono (seedX_ok h₂) fun u₃ ⟨X₃, Z₃, O₃, K₃⟩ => ?_)
  obtain h₃ := h₂.keep K₃ (by decide) (by decide) (O₃.mono (by omega_using []) (by omega_using [f5, e4, e5]))
  obtain hdr₃ : ∀ o, o + 4 ≤ numAt len 4 → w32 u₃.mem base o = w32 u₂.mem base o := fun o ho =>
    O₃.w32 (.inl ho) (by omega_using [nw', dims, f5, hwp, hl, hu, hwp16, hwl, wbe, e4, e5, hk, ho])
  -- Number 0 as in `s` up to `u₃`.
  obtain N₃ : ∀ o, numAt len 0 ≤ o → o + 4 ≤ numAt len 4 → w32 u₃.mem base o = w32 s.mem base o := fun o h1 h2 => by
    rw [hdr₃ o h2, O₂.w32 (.inr (by simp only [oV]; omega_using [e0, h1])) (by omega_using [nw', dims, f5, hwp, hl, hu, hwp16, hwl, wbe, e0, e4, e5, hk, h1, h2]), O₁.w32 (.inr (by simp only [oP]; omega_using [e0, h1])) (by omega_using [nw', dims, f5, hwp, hl, hu, hwp16, hwl, wbe, e0, e4, e5, hk, h1, h2])]
  obtain M₃ : val32 u₃.mem base (numAt len 0) (wp len) = M := by
    rw [← hMv]; exact val32_congr fun j hj => N₃ _ (by omega_using []) (by omega_using [hwp, e0, e4, hj])
  obtain P₃ : w32 u₃.mem base oP = 2 ^ z := by
    rw [hdr₃ _ (by simp only [oP]; omega_using [e4]), O₂.w32 (.inl (by decide)) (by decide)]; exact P₁
  obtain L : LoopPre u₃ base bytes len args M z := ⟨h₃, hz31, P₃, hMw,
    by rw [hdr₃ _ (by simp only [oD]; omega_using [e4]), O₂.w32 (.inl (by decide)) (by decide)]; exact D₁, hd1,
    by rw [hdr₃ _ (by simp only [oD1]; omega_using [e4]), O₂.w32 (.inr (by decide)) (by decide)]; exact D1₁,
    by rw [hdr₃ _ (by simp only [oV]; omega_using [e4])]; exact V₂, M₃, X₃, hxm⟩
  refine WP.mono (count_start L) fun u I₀ => ⟨u₃, z, L, I₀, N₃, Z₃, ?_, ?_⟩
  · exact ((O₁.mono (by omega_using []) (by simp only [oP]; omega_using [e4])).trans (O₂.mono (by simp only [oP, oV]; omega_using [])
      (by simp only [oP, oV]; omega_using [e4]))).trans (O₃.mono (by simp only [oP]; omega_using [e4]) (by simp only [oP]; omega_using []))
  · exact (K₁.mono (by decide)).trans ((K₂.mono (by decide)).trans (K₃.mono (by decide)))

/-- `tail` after the steps: `2^(10 B) mod M`. -/
theorem fin_parts {s₃ u₄ : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32} {M z : Nat}
    (L : LoopPre s₃ base bytes len args M z) (I₄ : StI s₃ base bytes len args M (nSteps len) u₄)
    (hM₃ : val32 s₃.mem base (numAt len 0) (nw len) = M)
    (Z₃ : ∀ o, numAt len 4 + 4 * wp len ≤ o → o + 4 ≤ numAt len 5 → (o - numAt len 4) % 4 = 0 →
      w32 s₃.mem base o = 0) :
    val32 u₄.mem base (numAt len 4) (nw len) < val32 u₄.mem base (numAt len 0) (nw len) ∧
    ∀ t, TailPost u₄ base len t →
      val32 t.mem base (numAt len 4) (nw len) = 2 ^ (80 * Spec.Rsa.modulusWords len) % M ∧
      val32 t.mem base (numAt len 0) (nw len) = M ∧ Outside base oMask (bytes - oMask) s₃.mem t.mem ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s₃ t := by
  have h := L.pi
  have nw' := h.scratch.nowrap
  have dims := h.dimensions
  obtain f5 := (h.fits (j := 5) (by decide)).2
  obtain hwp := wp_le_nw (len := len)
  have hl := h.lower
  have hxm := L.hxm
  obtain wbe := wb_eq len
  obtain e0 : numAt len 0 = 256 := by simp [numAt, numOff]
  obtain e4 : numAt len 4 = 256 + 4 * wb len := by simp [numAt, numOff]
  obtain e5 : numAt len 5 = 256 + 5 * wb len := by simp [numAt, numOff]
  -- `x` and `M` over all their words.
  obtain M₄ : val32 u₄.mem base (numAt len 0) (nw len) = M := by
    rw [← hM₃]; exact val32_congr fun j hj => I₄.mid _ (by simp only [oU2]; omega_using [e0]) (by omega_using [wbe, e0, e4, hj])
  obtain X₄ : val32 u₄.mem base (numAt len 4) (nw len) = val32 u₄.mem base (numAt len 4) (wp len) := by
    rw [show nw len = wp len + (nw len - wp len) by omega_using [hwp, wbe], val32_append,
      val32_eq_zero (d := numAt len 4 + 4 * wp len) (k := nw len - wp len) (fun j hj => by
        rw [I₄.up _ (by omega_using []) (by omega_using [wbe, e4, e5, hj])]; exact Z₃ _ (by omega_using []) (by omega_using [wbe, e4, e5, hj]) (by omega_using [])),
      Nat.mul_zero, Nat.add_zero]
  obtain hx₄ : val32 u₄.mem base (numAt len 4) (nw len) < val32 u₄.mem base (numAt len 0) (nw len) := by
    rw [X₄, I₄.x, M₄]; exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hxm)
  refine ⟨hx₄, fun t ⟨V₅, M₅, O₅, K₅⟩ => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [V₅, X₄, I₄.x, M₄, Nat.mod_mul_mod, ← Nat.pow_add]
    congr 2
    simp only [nSteps, wb, Spec.Rsa.modulusWords, wp] at *
    omega_using [dims]
  · rw [M₅, M₄]
  · exact (I₄.out.mono (by omega_using []) (by simp only [oMask]; omega_using [f5, hwp])).trans
      (O₅.mono (by simp only [oMask, oSteps]; omega_using []) (by simp only [oMask, oSteps]; omega_using [f5, e4, e5]))
  · exact (I₄.keep.mono (by decide)).trans K₅

theorem fin_ok {s₃ u₄ : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32} {M z : Nat}
    (L : LoopPre s₃ base bytes len args M z) (I₄ : StI s₃ base bytes len args M (nSteps len) u₄)
    (hM₃ : val32 s₃.mem base (numAt len 0) (nw len) = M)
    (Z₃ : ∀ o, numAt len 4 + 4 * wp len ≤ o → o + 4 ≤ numAt len 5 → (o - numAt len 4) % 4 = 0 →
      w32 s₃.mem base o = 0) :
    WP isa tail u₄ fun t =>
      val32 t.mem base (numAt len 4) (nw len) = 2 ^ (80 * Spec.Rsa.modulusWords len) % M ∧
      val32 t.mem base (numAt len 0) (nw len) = M ∧ Outside base oMask (bytes - oMask) s₃.mem t.mem ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s₃ t := by
  obtain ⟨hx, P⟩ := fin_parts L I₄ hM₃ Z₃
  exact WP.mono (tail_ok I₄.pi hx) P

/-- `run`: number 4 set to `2^(10 B) mod M`. -/
theorem run_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32} {M : Nat}
    (h : PcIn base bytes len args s) (hmod : ModIn s base len M) :
    WP isa run s fun t => val32 t.mem base (numAt len 4) (nw len) = 2 ^ (80 * Spec.Rsa.modulusWords len) % M ∧
      val32 t.mem base (numAt len 0) (nw len) = M ∧ Outside base oP (bytes - oP) s.mem t.mem ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  have nw' := h.scratch.nowrap
  obtain f4 := (h.fits (j := 4) (by decide)).1
  obtain e4 : numAt len 4 = 256 + 4 * wb len := by simp [numAt, numOff]
  unfold run
  have dims := h.dimensions
  obtain wbe := wb_eq len
  refine WP.seq (WP.mono (prep_ok h hmod) fun u ⟨s₃, z, L, I₀, N₃, Z₃, O₃, K₃⟩ => ?_)
  obtain hM₃ : val32 s₃.mem base (numAt len 0) (nw len) = M := by
    rw [← hmod.val]; exact val32_congr fun j hj => N₃ _ (by omega_using []) (by simp [numAt, numOff] at *; omega_using [wbe, hj])
  refine WP.seq (WP.mono (stepLoop_ok L I₀) fun u₄ I₄ => ?_)
  refine WP.mono (fin_ok L I₄ hM₃ Z₃) fun t ⟨V, Mt, O, K⟩ => ⟨V, Mt, ?_, K₃.trans K⟩
  exact (O₃.mono (by omega_using []) (by simp only [oP]; omega_using [f4])).trans
    (O.mono (by simp only [oP, oMask]; omega_using []) (by simp only [oP, oMask]; omega_using [f4, e4]))

end VG.Proof.Bignum.X86.R2Words
