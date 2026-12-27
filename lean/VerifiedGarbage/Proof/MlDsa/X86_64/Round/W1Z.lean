module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.W1
public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.W1Z
public import VerifiedGarbage.Proof.Framework.X86_64.ZLaneSse
import VerifiedGarbage.Proof.MlKem.X86_64.Cbd
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.StraightY
import VerifiedGarbage.Proof.MlKem.X86_64.VLanes
import VerifiedGarbage.Proof.MlKem.X86_64.VPack
import VerifiedGarbage.Proof.MlKem.X86_64.Avx512
import VerifiedGarbage.Proof.MlKem.X86_64.CompressEncodeAvx2
import VerifiedGarbage.Proof.Framework.X86_64.Steps
import VerifiedGarbage.Proof.MlKem.X86_64.Encode12Avx2
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Avx512
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Avx512
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Round.W1Z
meta import VerifiedGarbage.Proof.Framework.X86_64.ZLaneSse
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Contracts
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly

/-!
# ML-DSA on x86-64: `vg_mldsa_high_pack_avx512` and `vg_mldsa_use_hint_pack_avx512`

Untrusted: everything here is checked by Lean. Each 128-bit lane of the
`zmm` registers runs an SSE block (`halfZS`) that differs from `halfX` only
in its logical shifts (`hintZS`, `modZS`), which give the same words
(`hWZ_eq`, `mWZ_eq`); so each lane computes the fields of `W1.lean`.
-/

-- separate module: the AVX-512 proofs and the framework of lanes they import, which `W1.lean`'s other importers do not need

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Round.W1

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Round.W1
open VG.Impl.MlDsa.X86_64.Round (g32 g88)
open VG.Proof.MlDsa.Round (hbF hbM)
open VG.Spec.MlDsa (q)
open VG.Impl.MlKem.X86_64 (xb xmov at_)
open VG.Proof.MlKem.X86_64 (XOnly)
open VG.Impl.MlDsa.X86_64.Arith.Avx512 (zb)

/-! ## A word -/

theorem ushr15 (x : BitVec 16) : x >>> 15 = if 2 ^ 15 ≤ x.toNat then 1#16 else 0#16 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  split
  · rename_i h; rw [show (1#16).toNat = 1 from rfl]; omega_arith
  · rename_i h; rw [show (0#16).toNat = 0 from rfl]; omega_arith

private theorem setWidth_signExtend16' (a : BitVec 16) : (a.signExtend 32).setWidth 16 = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  have := a.isLt
  split <;> omega_using []

theorem lo_mul16 (a b : BitVec 16) : (mulWordsSigned a b).extractLsb' 0 16 = a * b := by
  rw [mulWordsSigned, ← BitVec.setWidth_eq_extractLsb' (by decide), BitVec.setWidth_mul _ _ (by decide),
    setWidth_signExtend16', setWidth_signExtend16']

/-- What `hintZS` makes of `f`. -/
def hWZ (g : Nat) (c f h : BitVec 16) : BitVec 16 :=
  let p := ((f * BitVec.ofNat 16 (g / 128)) + BitVec.ofNat 16 (g / 256) - c) >>> 15
  f - h + ((p &&& h) + (p &&& h))

theorem hWZ_eq (g : Nat) (c f : BitVec 16) {h : BitVec 16} (hh : h.toNat ≤ 1) : hWZ g c f h = hW g c f h := by
  have e : ∀ x : BitVec 16, (x >>> 15 &&& h) = (x.sshiftRight 15 &&& h) := fun x => by
    rw [ushr15, sar15]
    rcases (by omega_using [hh] : h.toNat = 0 ∨ h.toNat = 1) with h0 | h0
    · obtain rfl : h = 0#16 := BitVec.eq_of_toNat_eq h0
      rw [BitVec.and_zero, BitVec.and_zero]
    · obtain rfl : h = 1#16 := BitVec.eq_of_toNat_eq h0
      split <;> decide
  simp only [hWZ, hW, pW, lo_mul16, e]

/-- What `modZS` makes of a word. -/
def mWZ (u : Bool) (g : Nat) (x : BitVec 16) : BitVec 16 :=
  if g = g32 then x &&& BitVec.ofNat 16 (wC g)
  else let y := if u then x + (x >>> 15) * BitVec.ofNat 16 (wC g) else x
    y * ((y - BitVec.ofNat 16 (wC g)) >>> 15)

theorem mWZ_eq (u : Bool) (g : Nat) (x : BitVec 16) : mWZ u g x = mW u g x := by
  have e1 : ∀ y : BitVec 16, (y >>> 15) * BitVec.ofNat 16 (wC g) = y.sshiftRight 15 &&& BitVec.ofNat 16 (wC g) := fun y => by
    rw [ushr15, sar15]; split
    · rw [BitVec.one_mul, BitVec.allOnes_and]
    · apply BitVec.eq_of_toNat_eq; simp
  have e2 : ∀ y z : BitVec 16, y * (z >>> 15) = y &&& z.sshiftRight 15 := fun y z => by
    rw [ushr15, sar15]; split
    · rw [BitVec.mul_one, BitVec.and_allOnes]
    · apply BitVec.eq_of_toNat_eq; simp
  simp only [mWZ, mW, e1, e2]

/-! ## A lane -/

/-- `d ← a op b`, on one lane. -/
def zs (op : XBinOp) (d a b : XReg) : List Instr := if a = d then [xb op d b] else [xmov d a, xb op d b]

/-- What `hintZ` does to a lane. -/
def hintZS (g : Nat) : List Instr :=
  [xb .packssdw .xmm2 .xmm3, xmov .xmm1 .xmm0, xb .pmulhw .xmm1 .xmm9, .xop (.shift .psrlw .xmm1 (BitVec.ofNat 8 (wS g))),
    xmov .xmm3 .xmm1, xb .pmullw .xmm3 .xmm14, xb .paddw .xmm3 .xmm15, xb .psubw .xmm3 .xmm0, .xop (.shift .psrlw .xmm3 15),
    xb .pand .xmm3 .xmm2, xb .paddw .xmm3 .xmm3, xmov .xmm0 .xmm1, xb .psubw .xmm0 .xmm2, xb .paddw .xmm0 .xmm3]

/-- What `modZ` does to a lane. -/
def modZS (u : Bool) (g : Nat) : List Instr :=
  if g = g32 then [xb .pand .xmm0 .xmm10]
  else (if u then [xmov .xmm1 .xmm0, .xop (.shift .psrlw .xmm1 15), xb .pmullw .xmm1 .xmm10, xb .paddw .xmm0 .xmm1] else []) ++
    [xmov .xmm1 .xmm0, xb .psubw .xmm1 .xmm10, .xop (.shift .psrlw .xmm1 15), xb .pmullw .xmm0 .xmm1]

/-- What `halfZX` does to a lane. -/
def halfZS (u : Bool) (g : Nat) (d : XReg) : List Instr :=
  cX ++ (if u then hintZS g else fX g) ++ modZS u g ++ zs .pmaddwd d .xmm0 .xmm11

theorem zlane_half : ∀ u, ∀ g ∈ [g32, g88], ∀ d ∈ [XReg.xmm0, .xmm4],
    zlaneSseBlock (halfZX u g d) = some (halfZS u g d) := by
  decide +kernel

section
variable {u : Bool} {g : Nat} (hg : g ∈ [g32, g88]) {t : State} (hc : Lc u g t)
include hg hc

theorem hintZS_ok (hu : u = true) {C : Nat → BitVec 16} (h : ∀ i < 8, word (t.xmm .xmm0) i = C i) :
    WP isa (.block (hintZS g)) t fun t' =>
      (∀ i < 8, word (t'.xmm .xmm0) i = hWZ g (C i) (fW g (C i)) (satSignedWord (two8 (t.xmm .xmm2) (t.xmm .xmm3) i))) ∧
      XOnly [.xmm0, .xmm1, .xmm2, .xmm3] t t' := by
  obtain ⟨c14, c15⟩ := hc.c14 hu
  have hs : (BitVec.ofNat 8 (wS g)).toNat = wS g ∧ wS g ≤ 15 :=
    (by decide +kernel : ∀ g ∈ [g32, g88], (BitVec.ofNat 8 (wS g)).toNat = wS g ∧ wS g ≤ 15) g hg
  simp only [hintZS, xb, xmov]
  vrun [eval_movdqa]
  refine ⟨fun i hi => ?_, by xonly⟩
  simp only [word_paddw _ _ hi, word_psubw _ _ hi, word_pand, word_pmullw _ _ hi, word_pmulhw _ _ hi,
    VG.Proof.MlKem.X86_64.Cbd.word_psrlw _ _ (by rw [hs.1]; exact hs.2) hi,
    VG.Proof.MlKem.X86_64.Cbd.word_psrlw _ (15 : BitVec 8) (by decide) hi, hc.c9, c14, c15,
    (word_two g hg i hi).1, (word_two g hg i hi).2.2.1, (word_two g hg i hi).2.2.2, h i hi, word_pack _ _ hi, hs.1, lo_mul16]
  rfl

theorem modZS_ok {C : Nat → BitVec 16} (h : ∀ i < 8, word (t.xmm .xmm0) i = C i) :
    WP isa (.block (modZS u g)) t fun t' => (∀ i < 8, word (t'.xmm .xmm0) i = mWZ u g (C i)) ∧ XOnly [.xmm0, .xmm1] t t' := by
  have c10 := hc.c10
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · simp only [modZS, ite_true, xb]
    vrun [eval_movdqa]
    refine ⟨fun i hi => ?_, by xonly⟩
    rw [word_pand, c10, (word_two g32 (by decide) i hi).2.1, h i hi]; rfl
  · cases u <;> simp only [modZS, show ¬ g88 = g32 by decide, ite_false, ite_true, Bool.false_eq_true, xb, xmov,
      List.cons_append, List.nil_append]
    all_goals
      vrun [eval_movdqa]
      refine ⟨fun i hi => ?_, by xonly⟩
      simp only [word_paddw _ _ hi, word_psubw _ _ hi, word_pmullw _ _ hi, lo_mul16,
        VG.Proof.MlKem.X86_64.Cbd.word_psrlw _ (15 : BitVec 8) (by decide) hi, c10, (word_two g88 (by decide) i hi).2.1, h i hi]
      rfl

omit hc in
theorem halfZS_ok {d : XReg} (hd : d = .xmm0 ∨ d = .xmm4) (hc : Lc u g t)
    (ha : ∀ i < 8, (two8 (t.xmm .xmm0) (t.xmm .xmm1) i).toNat < q) (hh : ∀ i < 8, hv u t i ≤ 1) :
    WP isa (.block (halfZS u g d)) t fun t' => (∀ i < 4, (dword (t'.xmm d) i).toNat =
      fld g (two8 (t.xmm .xmm0) (t.xmm .xmm1) (2 * i)).toNat (hv u t (2 * i)) +
        2 ^ wD g * fld g (two8 (t.xmm .xmm0) (t.xmm .xmm1) (2 * i + 1)).toNat (hv u t (2 * i + 1))) ∧
      XOnly [.xmm0, .xmm1, .xmm2, .xmm3, d] t t' := by
  have hg' : g = g32 ∨ g = g88 := by simpa using hg
  rw [halfZS, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (cX_ok hc) fun s1 ⟨h1, k1⟩ => ?_
  rw [WP.block_append_iff]
  have hc1 : Lc u g s1 := hc.keep fun r hr => k1.xmm r (by revert r; decide)
  have m : WP isa (.block (if u then hintZS g else fX g)) s1 fun s2 => (∀ i < 8, (mW u g (word (s2.xmm .xmm0) i)).toNat =
      fld g (two8 (t.xmm .xmm0) (t.xmm .xmm1) i).toNat (hv u t i)) ∧ XOnly [.xmm0, .xmm1, .xmm2, .xmm3] s1 s2 := by
    cases u
    · refine WP.mono (fX_ok hg hc1 h1) fun s2 ⟨h2, k2⟩ => ⟨fun i hi => ?_, k2.mono (by decide)⟩
      rw [h2 i hi]; exact high_toNat hg' false (ha i hi)
    · refine WP.mono (hintZS_ok hg hc1 rfl h1) fun s2 ⟨h2, k2⟩ => ⟨fun i hi => ?_, k2⟩
      have e := hh i hi
      simp only [hv, ite_true] at e ⊢
      have e' : (satSignedWord (two8 (t.xmm .xmm2) (t.xmm .xmm3) i)).toNat = (two8 (t.xmm .xmm2) (t.xmm .xmm3) i).toNat := by
        rw [VG.Proof.MlKem.X86_64.satSignedWord_small (by omega_using [e]), BitVec.toNat_setWidth]; omega_using [e]
      rw [h2 i hi, k1.xmm _ (by decide), k1.xmm _ (by decide), hWZ_eq _ _ _ (by rw [e']; exact e), ← e']
      exact hint_toNat hg' (ha i hi) (by rw [e']; exact e)
  refine WP.mono m fun s2 ⟨h2, k2⟩ => ?_
  rw [WP.block_append_iff]
  have hc2 : Lc u g s2 := hc1.keep fun r hr => k2.xmm r (by revert r; decide)
  refine WP.mono (modZS_ok hg hc2 fun i _ => rfl) fun s3 ⟨h3, k3⟩ => ?_
  have e11 : s3.xmm .xmm11 = _ := (k3.xmm _ (by decide)).trans hc2.c11
  have b0 : ∀ j < 8, (word (s3.xmm .xmm0) j).toNat = fld g (two8 (t.xmm .xmm0) (t.xmm .xmm1) j).toNat (hv u t j) :=
    fun j hj => by rw [h3 j hj, mWZ_eq]; exact h2 j hj
  have hdg : wD g ≤ 12 := by rcases hg' with rfl | rfl <;> decide
  have P : ∀ i < 4, (dword (XBinOp.eval .pmaddwd (s3.xmm .xmm0) (s3.xmm .xmm11)) i).toNat =
      fld g (two8 (t.xmm .xmm0) (t.xmm .xmm1) (2 * i)).toNat (hv u t (2 * i)) +
        2 ^ wD g * fld g (two8 (t.xmm .xmm0) (t.xmm .xmm1) (2 * i + 1)).toNat (hv u t (2 * i + 1)) := fun i hi => by
    have w := word_pair g hg i hi
    rw [VG.Proof.MlDsa.X86_64.Pack.PackY.pmadd_pair (Nat.le_succ_of_le hdg) (by rw [e11]; exact w.1) (by rw [e11]; exact w.2.1) hi
      (by rw [b0 _ (by omega_using [hi])]; exact fld_lt hg' _ _) (by rw [b0 _ (by omega_using [hi])]; exact fld_lt hg' _ _),
      b0 _ (by omega_using [hi]), b0 _ (by omega_using [hi])]
  have k13 := ((k1.trans k2).trans k3)
  rcases hd with rfl | rfl
  · simp only [zs, ite_true, xb]
    vrun [eval_movdqa]
    exact ⟨P, XOnly.setXmm (by simp) (k13.mono (by decide)) _⟩
  · simp only [zs, show XReg.xmm0 ≠ .xmm4 by decide, ite_false, xb, xmov]
    vrun [eval_movdqa]
    exact ⟨P, XOnly.setXmm (by simp) (XOnly.setXmm (by simp) (k13.mono (by decide)) _) _⟩

end

/-! ## Sixteen coefficients of each lane -/

open VG.Proof.MlDsa.Arith (coeffAddr coeffAddr_add)
open VG.Proof.MlDsa (coeffAt)
open VG.Proof.MlDsa.X86_64.Arith.Avx512 (DUpd zload_ok)

/-- The constants, in each lane. -/
def ZCs (u : Bool) (g : Nat) (s : State) : Prop := ∀ l < 4, Lc u g (s.zproj l)

/-- What a block leaves: all but the lanes of `rs` and the flags. -/
structure ZOnly (rs : List XReg) (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  lane : ∀ r ∉ rs, ∀ l < 4, s'.zlane r l = s.zlane r l

theorem ZOnly.refl (rs : List XReg) (s : State) : ZOnly rs s s := ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩

theorem ZOnly.trans {rs rs' : List XReg} {s₁ s₂ s₃ : State} (h₁ : ZOnly rs s₁ s₂) (h₂ : ZOnly rs' s₂ s₃) : ZOnly (rs ++ rs') s₁ s₃ :=
  ⟨h₂.gpr.trans h₁.gpr, h₂.mem.trans h₁.mem, h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr, fun r hr l hl => by
    rw [List.mem_append, not_or] at hr; rw [h₂.lane r hr.2 l hl, h₁.lane r hr.1 l hl]⟩

theorem ZOnly.mono {rs rs' : List XReg} {s s' : State} (h : ZOnly rs s s') (hs : ∀ r ∈ rs, r ∈ rs') : ZOnly rs' s s' :=
  { h with lane := fun r hr => h.lane r fun h => hr (hs r h) }

theorem ZCs.keep {u : Bool} {g : Nat} {rs : List XReg} {s s' : State} (h : ZCs u g s) (o : ZOnly rs s s')
    (hr : ∀ r ∈ [XReg.xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm14, .xmm15], r ∉ rs) : ZCs u g s' := fun l hl =>
  (h l hl).keep fun r hm => o.lane r (hr r hm) l hl

theorem dupd_zonly {s s' : State} {d : XReg} {v : Nat → BitVec 32} (h : DUpd s s' d v) : ZOnly [d] s s' :=
  ⟨h.gpr, h.mem, h.rd, h.wr, fun r hr l hl => by
    have e : ∀ i < 4, dword (s'.zlane r l) i = dword (s.zlane r l) i := fun i hi => by
      have e := h.other r (by simpa using hr) (4 * l + i) (by omega_using [hl, hi])
      simp only [State.zdword, show (4 * l + i) / 4 = l by omega_using [hi], show (4 * l + i) % 4 = i by omega_using [hi]] at e
      exact e
    exact ext_dword (e 0 (by decide)) (e 1 (by decide)) (e 2 (by decide)) (e 3 (by decide))⟩

theorem dupd_lane {s s' : State} {d : XReg} {v : Nat → BitVec 32} (h : DUpd s s' d v) {l i : Nat} (hl : l < 4) (hi : i < 4) :
    dword (s'.zlane d l) i = v (4 * l + i) := by
  have e := h.val (4 * l + i) (by omega_using [hl, hi])
  simp only [State.zdword, show (4 * l + i) / 4 = l by omega_using [hi], show (4 * l + i) % 4 = i by omega_using [hi]] at e
  exact e

/-- A load of sixteen coefficients. -/
theorem zld16_ok {d : XReg} {m : MemOp} {p : Addr} {j : Nat} (hj : j < 16) {s : State} (hm : s.ea m = coeffAddr p (16 * j))
    (hw : Arith.pR p ∈ s.rd ++ s.wr) :
    WP isa (.block [.vmovdqu32Load d m]) s fun s' => (∀ l < 4, ∀ i < 4, dword (s'.zlane d l) i = coeffAt s.mem p (16 * j + 4 * l + i)) ∧
      ZOnly [d] s s' :=
  WP.mono (zload_ok hj hm hw) fun _ u => ⟨fun l hl i hi => (dupd_lane u hl hi).trans (congrArg _ (by omega_using [])), dupd_zonly u⟩

/-- Pair `i` of lane `l` of what `halfZ` computes. -/
def ixZ (l i : Nat) : Nat := 4 * l + i + (if i < 4 then 0 else 12)

theorem zlanes_zonly {vs ss : List Instr} (h : zlaneSseBlock vs = some ss) {rs : List XReg} {s : State} {P : Nat → State → Prop}
    (hq : ∀ l < 4, WP isa (.block ss) (s.zproj l) fun t => P l t ∧ XOnly rs (s.zproj l) t) :
    WP isa (.block vs) s fun s' => (∀ l < 4, P l (s'.zproj l)) ∧ ZOnly rs s s' :=
  WP.mono (WP.zlanes h hq) fun s' ⟨k, q⟩ => ⟨fun l hl => (q l hl).1, ⟨k.gpr, k.mem, k.rd, k.wr, fun r hr l hl => by
    have := (q l hl).2.xmm r hr
    simpa using this⟩⟩

theorem zhalf_ok {u : Bool} {g : Nat} (hg : g ∈ [g32, g88]) {m : Mem} {h r : Addr} {o j : Nat} (hj : j < 15) {d : XReg}
    (hd : d = .xmm0 ∨ d = .xmm4) {s : State} (hc : ZCs u g s) (hi : InP false u m h r s)
    (hr : s.gpr .rsi + BitVec.ofNat 64 o = coeffAddr r (16 * j)) (hh : u = true → s.gpr .rdi + BitVec.ofNat 64 o = coeffAddr h (16 * j)) :
    WP isa (.block (halfZ u g o d)) s fun s' => (∀ l < 4, ∀ i < 4, (dword (s'.zlane d l) i).toNat =
      fv u g m h r (16 * j + ixZ l (2 * i)) + 2 ^ wD g * fv u g m h r (16 * j + ixZ l (2 * i + 1))) ∧
      ZOnly [.xmm0, .xmm1, .xmm2, .xmm3, d] s s' := by
  have add64 : ∀ {p : Reg} {f : Addr}, s.gpr p + BitVec.ofNat 64 o = coeffAddr f (16 * j) →
      s.gpr p + BitVec.ofNat 64 (o + 64) = coeffAddr f (16 * (j + 1)) :=
    fun e => by rw [BitVec.ofNat_add, ← BitVec.add_assoc, e, show 16 * (j + 1) = 16 * j + 16 by omega_using [], ← coeffAddr_add]
  have ea : ∀ (t : State) (p : Reg) (o' : Nat), t.ea (at_ p o') = t.gpr p + BitVec.ofNat 64 o' := fun t p o' => VG.Proof.MlKem.X86_64.ea_at ..
  rw [halfZ, List.append_assoc, List.cons_append, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (zld16_ok (j := j) (by omega_using [hj]) (by rw [ea]; exact hr) hi.pr) fun s1 ⟨v1, o1⟩ => ?_
  rw [List.cons_append, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (zld16_ok (j := j + 1) (p := r) (by omega_using [hj]) (by rw [ea, o1.gpr]; exact add64 hr) (by rw [o1.rd, o1.wr]; exact hi.pr))
    fun s2 ⟨v2, o2⟩ => ?_
  rw [List.nil_append, WP.block_append_iff]
  have m3 : WP isa (.block (if u then [.vmovdqu32Load .xmm2 (at_ .rdi o), .vmovdqu32Load .xmm3 (at_ .rdi (o + 64))] else [])) s2
      fun s3 => (u = true → ∀ l < 4, ∀ i < 4, dword (s3.zlane .xmm2 l) i = coeffAt m h (16 * j + 4 * l + i) ∧
        dword (s3.zlane .xmm3 l) i = coeffAt m h (16 * (j + 1) + 4 * l + i)) ∧ ZOnly [.xmm2, .xmm3] s2 s3 := by
    cases u
    · exact WP.block_nil ⟨fun e => (Bool.false_ne_true e).elim, ZOnly.refl _ _⟩
    · rw [ite_eq_left rfl, ← List.singleton_append, WP.block_append_iff]
      have hh := hh rfl; have hih := hi.ph rfl
      refine WP.mono (zld16_ok (j := j) (p := h) (by omega_using [hj]) (by rw [ea, o2.gpr, o1.gpr]; exact hh)
        (by rw [o2.rd, o2.wr, o1.rd, o1.wr]; exact hih)) fun s3 ⟨v3, o3⟩ => ?_
      refine WP.mono (zld16_ok (j := j + 1) (p := h) (by omega_using [hj]) (by rw [ea, o3.gpr, o2.gpr, o1.gpr]; exact add64 hh)
        (by rw [o3.rd, o3.wr, o2.rd, o2.wr, o1.rd, o1.wr]; exact hih)) fun s4 ⟨v4, o4⟩ =>
        ⟨fun _ l hl i h4 => ⟨?_, ?_⟩, (o3.trans o4).mono (by decide)⟩
      · rw [o4.lane _ (by decide) l hl, v3 l hl i h4, o2.mem, o1.mem, hi.mem]
      · rw [v4 l hl i h4, o3.mem, o2.mem, o1.mem, hi.mem]
  refine WP.mono m3 fun s3 ⟨v3, o3⟩ => ?_
  have o13 := (o1.trans o2).trans o3
  have hc3 : ZCs u g s3 := hc.keep o13 (by decide)
  have r0 : ∀ l < 4, ∀ i < 4, dword (s3.zlane .xmm0 l) i = coeffAt m r (16 * j + 4 * l + i) := fun l hl i h4 => by
    rw [o3.lane _ (by decide) l hl, o2.lane _ (by decide) l hl, v1 l hl i h4, hi.mem]
  have r1 : ∀ l < 4, ∀ i < 4, dword (s3.zlane .xmm1 l) i = coeffAt m r (16 * (j + 1) + 4 * l + i) := fun l hl i h4 => by
    rw [o3.lane _ (by decide) l hl, v2 l hl i h4, o1.mem, hi.mem]
  have T : ∀ {p : Addr} {a b : BitVec 128} {l : Nat}, (∀ i < 4, dword a i = coeffAt m p (16 * j + 4 * l + i)) →
      (∀ i < 4, dword b i = coeffAt m p (16 * (j + 1) + 4 * l + i)) → ∀ i < 8, two8 a b i = coeffAt m p (16 * j + ixZ l i) := by
    intro p a b l ha hb i hi8
    unfold two8 ixZ
    split
    · rename_i h; rw [ha i h]; exact congrArg _ (by omega_using [])
    · rename_i h; rw [hb (i - 4) (by omega_using [hi8])]; exact congrArg _ (by omega_using [h])
  have B : ∀ {l i : Nat}, l < 4 → i < 8 → 16 * j + ixZ l i < 256 := fun hl h8 => by
    unfold ixZ; split <;> omega_arith
  have ef : ∀ l < 4, ∀ i < 8, (two8 ((s3.zproj l).xmm .xmm0) ((s3.zproj l).xmm .xmm1) i).toNat = (coeffAt m r (16 * j + ixZ l i)).toNat ∧
      hv u (s3.zproj l) i = (if u then (coeffAt m h (16 * j + ixZ l i)).toNat else 0) := fun l hl i h8 => by
    refine ⟨congrArg _ (T (r0 l hl) (r1 l hl) i h8), ?_⟩
    cases u
    · rfl
    · exact congrArg BitVec.toNat (T (fun i h4 => (v3 rfl l hl i h4).1) (fun i h4 => (v3 rfl l hl i h4).2) i h8)
  have P : ∀ l < 4, WP isa (.block (halfZS u g d)) (s3.zproj l) fun t' => (∀ i < 4, (dword (t'.xmm d) i).toNat =
      fv u g m h r (16 * j + ixZ l (2 * i)) + 2 ^ wD g * fv u g m h r (16 * j + ixZ l (2 * i + 1))) ∧
      XOnly [.xmm0, .xmm1, .xmm2, .xmm3, d] (s3.zproj l) t' := fun l hl => by
    refine WP.mono (halfZS_ok hg hd (hc3 l hl) (fun i h8 => ?_) fun i h8 => ?_) fun t' ⟨v, o⟩ => ⟨fun i h4 => ?_, o⟩
    · rw [(ef l hl i h8).1]; exact hi.ra _ (B hl h8)
    · rw [(ef l hl i h8).2]
      cases u
      · exact Nat.zero_le _
      · exact hi.ha rfl _ (B hl h8)
    · rw [v i h4, (ef l hl _ (by omega_using [h4])).1, (ef l hl _ (by omega_using [h4])).2, (ef l hl _ (by omega_using [h4])).1,
        (ef l hl _ (by omega_using [h4])).2]
      rfl
  have hz := zlane_half u g hg d (by rcases hd with rfl | rfl <;> simp)
  exact WP.mono (zlanes_zonly hz P) fun s4 ⟨v4, o4⟩ => ⟨fun l hl i h4 => by simpa using v4 l hl i h4, (o13.trans o4).mono (by rcases hd with rfl | rfl <;> decide)⟩

theorem zlane_join : zlaneSseBlock [zb .vpackssdw .xmm4 .xmm4 .xmm0, zb .vpmaddwd .xmm4 .xmm4 .xmm12] =
    some [xb .packssdw .xmm4 .xmm0, xb .pmaddwd .xmm4 .xmm12] := by decide +kernel

local macro "ixa" : tactic => `(tactic| (simp only [ixZ, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ite_true, ite_false]; omega_using []))

theorem zbody_ok {u : Bool} {g : Nat} (hg : g ∈ [g32, g88]) {m : Mem} {h r : Addr} {j : Nat} (hj : j < 13) {s : State}
    (hc : ZCs u g s) (hi : InP false u m h r s) (hr : s.gpr .rsi = coeffAddr r (16 * j))
    (hh : u = true → s.gpr .rdi = coeffAddr h (16 * j)) :
    WP isa (.block (bodyZ u g)) s fun s' => (∀ l < 4, ∀ k < 4, (dword (s'.zlane .xmm4 l) k).toNat =
      four (wD g) (fv u g m h r) (16 * j + 16 * k + 4 * l)) ∧ ZOnly [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4] s s' := by
  have hg' : g = g32 ∨ g = g88 := by simpa using hg
  have add128 : ∀ {p : Reg} {f : Addr}, s.gpr p = coeffAddr f (16 * j) → s.gpr p + BitVec.ofNat 64 128 = coeffAddr f (16 * (j + 2)) :=
    fun e => by rw [e, show 16 * (j + 2) = 16 * j + 32 by omega_using [], ← coeffAddr_add]
  rw [bodyZ, List.append_assoc, WP.block_append_iff]
  refine WP.mono (zhalf_ok hg (o := 0) (j := j) (by omega_using [hj]) (.inr rfl) hc hi (by rw [MlKem.X86_64.add_ofNat_zero]; exact hr)
    fun e => by rw [MlKem.X86_64.add_ofNat_zero]; exact hh e) fun s1 ⟨v1, o1⟩ => ?_
  rw [WP.block_append_iff]
  have hc1 := hc.keep o1 (by decide)
  refine WP.mono (zhalf_ok hg (o := 128) (j := j + 2) (by omega_using [hj]) (.inl rfl) hc1
    ⟨o1.mem.trans hi.mem, by rw [o1.rd, o1.wr]; exact hi.pr, by rw [o1.rd, o1.wr]; exact hi.ph, hi.ra, hi.ha⟩
    (by rw [o1.gpr]; exact add128 hr) fun e => by rw [o1.gpr]; exact add128 (hh e)) fun s2 ⟨v2, o2⟩ => ?_
  have hc2 := hc1.keep o2 (by decide)
  have fl : ∀ c, fv u g m h r c < 2 ^ wD g := fun c => fld_lt hg' _ _
  have P : ∀ l < 4, WP isa (.block [xb .packssdw .xmm4 .xmm0, xb .pmaddwd .xmm4 .xmm12]) (s2.zproj l) fun t' =>
      (∀ k < 4, (dword (t'.xmm .xmm4) k).toNat = four (wD g) (fv u g m h r) (16 * j + 16 * k + 4 * l)) ∧
        XOnly [.xmm4] (s2.zproj l) t' := fun l hl => by
    have e4 : s2.zlane .xmm4 l = s1.zlane .xmm4 l := o2.lane _ (by decide) l hl
    refine WP.mono (joinX_ok hg (hc2 l hl)
      (A := fun i => fv u g m h r (16 * j + ixZ l (2 * i)) + 2 ^ wD g * fv u g m h r (16 * j + ixZ l (2 * i + 1)))
      (B := fun i => fv u g m h r (16 * (j + 2) + ixZ l (2 * i)) + 2 ^ wD g * fv u g m h r (16 * (j + 2) + ixZ l (2 * i + 1)))
      (fun _ _ => pair_lt (fl _) (fl _)) (fun _ _ => pair_lt (fl _) (fl _))
      (fun i h4 => by simp only [State.zproj_xmm]; rw [e4]; exact v1 l hl i h4) (fun i h4 => by simp only [State.zproj_xmm]; exact v2 l hl i h4))
      fun t' ⟨a, b, c, d, o⟩ => ⟨fun k hk => ?_, o⟩
    have K : ∀ {c0 c1 c2 c3 c : Nat}, c0 = c → c1 = c + 1 → c2 = c + 2 → c3 = c + 3 → fv u g m h r c0 + 2 ^ wD g * fv u g m h r c1 +
        2 ^ (2 * wD g) * (fv u g m h r c2 + 2 ^ wD g * fv u g m h r c3) = four (wD g) (fv u g m h r) c := by
      rintro _ _ _ _ _ rfl rfl rfl rfl; rfl
    rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · rw [a]; exact K (by ixa) (by ixa) (by ixa) (by ixa)
    · rw [b]; exact K (by ixa) (by ixa) (by ixa) (by ixa)
    · rw [c]; exact K (by ixa) (by ixa) (by ixa) (by ixa)
    · rw [d]; exact K (by ixa) (by ixa) (by ixa) (by ixa)
  exact WP.mono (zlanes_zonly zlane_join P) fun s3 ⟨v3, o3⟩ => ⟨fun l hl k hk => by simpa using v3 l hl k hk,
    ((o1.trans o2).trans o3).mono (by decide)⟩

/-! ## The output -/

open VG.Proof.MlKem.X86_64.Z (WUpd upd_permw zdword_word zdword_toNat)
open VG.Proof.MlKem.X86_64 (Written)
open VG.Proof.MlKem.X86_64.CEY (toNat_eq_dwords toNat_app)
open VG.Proof.MlDsa.X86_64.Pack (bytesOf written_writeW)

/-- Quadwords `2 l` and `2 l + 1` of row `k` of the table. -/
abbrev zl (k l : Nat) : BitVec 128 := w1ZTab.getD (8 * k + (2 * l + 1)) 0 ++ w1ZTab.getD (8 * k + 2 * l) 0

theorem zl0 : ∀ e < 16, (word (zl 0 (e / 8)) (e % 8)).toNat % 32 = 2 * zsrc e := by decide
theorem zl1 : ∀ e < 32, (word (zl 1 (e / 8)) (e % 8)).toNat % 32 = 2 * zsrc6 (e / 2) + e % 2 := by decide
theorem zl2 : ∀ l < 4, zl 2 l = (0xffffffff0e0d0c06 : BitVec 64) ++ (0x05040a0908020100 : BitVec 64) := by decide
theorem zl3 : ∀ e < 12, (dword (zl 3 (e / 4)) (e % 4)).toNat % 32 = 4 * (e / 3) + e % 3 := by decide
theorem zsrc_ok : ∀ e < 16, zsrc e < 16 ∧ 4 * (zsrc e % 4) + zsrc e / 4 = e := by decide
theorem zsrc6_ok : ∀ e < 16, zsrc6 e < 16 ∧ 4 * (zsrc6 e % 4) + zsrc6 e / 4 = 4 * (e / 4) + [0, 2, 1, 3].getD (e % 4) 0 := by decide

/-- The rows `putZ` reads. -/
structure TbZ (g : Nat) (s : State) : Prop where
  c5 : ∀ l < 4, s.zlane .xmm5 l = zl (if g = g32 then 0 else 1) l
  c6 : g ≠ g32 → ∀ l < 4, s.zlane .xmm6 l = zl 2 l
  c7 : g ≠ g32 → ∀ l < 4, s.zlane .xmm7 l = zl 3 l

/-- The fields of 64 coefficients: `F 0, …, F 15`, of `B` bits each. -/
def nZ (B : Nat) (F : Nat → Nat) : Nat := nE B F + 2 ^ (8 * B) * nE B fun c => F (8 + c)

/-- `n` bytes written at `r8`. -/
structure PutZ (n N : Nat) (s s' : State) : Prop where
  wr : Written s.mem s'.mem (s.gpr .r8) n (bytesOf N)
  r8 : s'.gpr .r8 = s.gpr .r8 + BitVec.ofNat 64 n
  gpr : ∀ r, r ≠ .r8 → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wrs : s'.wr = s.wr
  lane : ∀ r ∉ [XReg.xmm0, .xmm4], ∀ l < 4, s'.zlane r l = s.zlane r l

theorem dword_zlane (s : State) (r : XReg) (l k : Nat) (hk : k < 4) : dword (s.zlane r l) k = s.zdword r (4 * l + k) := by
  simp only [State.zdword, show (4 * l + k) / 4 = l by omega_using [hk], show (4 * l + k) % 4 = k by omega_using [hk]]

theorem toNat_zlane (s : State) (r : XReg) (l : Nat) : (s.zlane r l).toNat = (s.zdword r (4 * l)).toNat +
    2 ^ 32 * (s.zdword r (4 * l + 1)).toNat + 2 ^ 64 * (s.zdword r (4 * l + 2)).toNat + 2 ^ 96 * (s.zdword r (4 * l + 3)).toNat := by
  rw [toNat_eq_dwords, dword_zlane _ _ _ 0 (by decide), dword_zlane _ _ _ 1 (by decide), dword_zlane _ _ _ 2 (by decide),
    dword_zlane _ _ _ 3 (by decide), Nat.add_zero]

theorem toNat_ymm (s : State) (r : XReg) : (s.ymm r).toNat = (s.zlane r 0).toNat + 2 ^ 128 * (s.zlane r 1).toNat := by
  rw [State.ymm_eq, ← State.zlane_lt2 _ _ (show 1 < 2 by decide), ← State.zlane_lt2 _ _ (show 0 < 2 by decide), toNat_app, Nat.add_comm]

private theorem wupd_lane {s s' : State} {d : XReg} {v : Nat → BitVec 16} (h : WUpd s s' d v) {r : XReg} (hr : r ≠ d) {l : Nat} (hl : l < 4) :
    s'.zlane r l = s.zlane r l :=
  ext_word fun i hi => by
    have e := h.other r hr (8 * l + i) (by omega_using [hl, hi])
    simp only [State.zword, show (8 * l + i) / 8 = l by omega_using [hi], show (8 * l + i) % 8 = i by omega_using [hi]] at e
    exact e

section
variable {is : List Instr} {s : State} {Q : State → Prop}

private theorem wp_addiZ {d : Reg} {v : BitVec 32}
    (k : ∀ s', VG.X86_64.Steps.Upd s s' d (s.gpr d + v.signExtend 64) → (∀ r l, s'.zlane r l = s.zlane r l) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .add d (.imm v) :: is)) s Q :=
  VG.X86_64.Steps.WP.cons rfl (k _ (VG.X86_64.Steps.Upd.flags _ _ _ _ _ _) fun _ _ => rfl)

theorem wp_zst256 {m : MemOp} {r : XReg} {a : Addr} (ha : s.ea m = a) (hout : InRegions s.wr a 32)
    (k : ∀ s', s'.gpr = s.gpr → (∀ x l, s'.zlane x l = s.zlane x l) → s'.mem = s.mem.writeW a (s.ymm r) →
      s'.rd = s.rd → s'.wr = s.wr → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovdquStore .l256 m r :: is)) s Q := by
  refine VG.X86_64.Steps.WP.cons (s' := { s with mem := s.mem.writeW a (s.ymm r) }) ?_ (k _ rfl (fun _ _ => rfl) rfl rfl rfl)
  simp [exec, State.store256, ha, hout]

theorem wp_zst128 {m : MemOp} {r : XReg} {a : Addr} (ha : s.ea m = a) (hout : InRegions s.wr a 16)
    (k : ∀ s', s'.gpr = s.gpr → (∀ x l, s'.zlane x l = s.zlane x l) → s'.mem = s.mem.writeW a (s.xmm r) →
      s'.rd = s.rd → s'.wr = s.wr → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovdquStore .l128 m r :: is)) s Q := by
  refine VG.X86_64.Steps.WP.cons (s' := { s with mem := s.mem.writeW a (s.xmm r) }) ?_ (k _ rfl (fun _ _ => rfl) rfl rfl rfl)
  simp [exec, State.store128, ha, hout]

end

/-- The words of `vpermw` from a row: the doubleword `e` of `zmm4` is `F (4 (e % 4) + e / 4)`. -/
private theorem permw_word {s s1 : State} {k : Nat} (h5 : ∀ l < 4, s.zlane .xmm5 l = zl k l)
    (u1 : WUpd s s1 .xmm4 fun e => s.zword .xmm4 ((s.zword .xmm5 e).toNat % 32)) {e : Nat} (he : e < 32) :
    s1.zword .xmm4 e = s.zword .xmm4 ((word (zl k (e / 8)) (e % 8)).toNat % 32) := by
  rw [u1.val e he, show s.zword .xmm5 e = word (s.zlane .xmm5 (e / 8)) (e % 8) from rfl, h5 _ (by omega_using [he])]

theorem putZ32_ok {F : Nat → Nat} (hF : ∀ c < 16, F c < 2 ^ 16) {s : State} (ht : TbZ g32 s)
    (h4 : ∀ e < 16, (s.zdword .xmm4 e).toNat = F (4 * (e % 4) + e / 4)) (hw : InRegions s.wr (s.gpr .r8) 32) :
    WP isa (.block (putZ g32)) s (PutZ 32 (nZ 16 F) s) := by
  simp only [putZ, ite_true]
  refine MlKem.X86_64.Z.wp_zop (upd_permw s .xmm4 .xmm5 .xmm4) fun s1 u1 => wp_zst256 (a := s.gpr .r8)
    (by rw [MlKem.X86_64.ea_at, u1.gpr, MlKem.X86_64.add_ofNat_zero]) (by rw [u1.wr]; exact hw)
    fun s2 g2 l2 m2 r2 w2 => wp_addiZ fun s3 u3 l3 => WP.block_nil ⟨?_, ?_, fun r hr => ?_, ?_, ?_, fun r hr l hl => ?_⟩
  · have c5 : ∀ l < 4, s.zlane .xmm5 l = zl 0 l := ht.c5
    have w : ∀ e < 16, (s1.zword .xmm4 e).toNat = F e := fun e he => by
      obtain ⟨z1, z2⟩ := zsrc_ok e he
      rw [permw_word c5 u1 (by omega_using [he]), zl0 e he, zdword_word, show 2 * zsrc e / 2 = zsrc e by omega_using [],
        show 2 * zsrc e % 2 = 0 by omega_using []]
      have := h4 _ z1
      rw [z2] at this
      rw [BitVec.extractLsb'_toNat, Nat.mul_zero, Nat.shiftRight_zero, this]
      exact Nat.mod_eq_of_lt (hF e he)
    have d : ∀ j < 8, (s1.zdword .xmm4 j).toNat = F (2 * j) + 2 ^ 16 * F (2 * j + 1) := fun j hj => by
      rw [zdword_toNat, w _ (by omega_using [hj]), w _ (by omega_using [hj])]
    rw [u3.mem, m2, u1.mem]
    refine (written_writeW _ _ (by decide) _).congr fun j _ => congrArg (fun N => bytesOf N j) ?_
    rw [toNat_ymm, toNat_zlane, toNat_zlane, d 0 (by decide), d 1 (by decide), d 2 (by decide), d 3 (by decide),
      d 4 (by decide), d 5 (by decide), d 6 (by decide), d 7 (by decide)]
    simp only [nZ, nE, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow]
    omega_using []
  · rw [u3.gpr, g2, u1.gpr]; rfl
  · rw [u3.other r hr, g2, u1.gpr]
  · rw [u3.rd, r2, u1.rd]
  · rw [u3.wr, w2, u1.wr]
  · rw [l3, l2, wupd_lane u1 (fun e => hr (by simp [e])) hl]

open VG.Proof.MlDsa.X86_64.Arith.Avx512 (upd_bin upd_perm perm_get) in
theorem putZ88_ok {F : Nat → Nat} (hF : ∀ c < 16, F c < 2 ^ 24) {s : State} (ht : TbZ g88 s)
    (h4 : ∀ e < 16, (s.zdword .xmm4 e).toNat = F (4 * (e % 4) + e / 4))
    (hw : ∀ u k, u + k ≤ 48 → InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 u) k) :
    WP isa (.block (putZ g88)) s (PutZ 48 (nZ 24 F) s) := by
  have hn : g88 ≠ g32 := by decide
  simp only [putZ, ite_false, hn, zb]
  refine MlKem.X86_64.Z.wp_zop (upd_permw s .xmm4 .xmm5 .xmm4) fun s1 u1 =>
    VG.Proof.MlDsa.X86_64.Arith.Avx512.wp_zop (upd_bin .vpshufb s1 .xmm4 .xmm4 .xmm6) fun s2 u2 =>
    VG.Proof.MlDsa.X86_64.Arith.Avx512.wp_zop (upd_perm s2 .xmm4 .xmm7 .xmm4) fun s3 u3 => wp_zst256 (a := s.gpr .r8)
    (by rw [MlKem.X86_64.ea_at, u3.gpr, u2.gpr, u1.gpr, MlKem.X86_64.add_ofNat_zero])
    (by rw [u3.wr, u2.wr, u1.wr, ← MlKem.X86_64.add_ofNat_zero (s.gpr .r8)]; exact hw 0 32 (by decide))
    fun s4 g4 l4 m4 r4 w4 => VG.Proof.MlDsa.X86_64.Arith.Avx512.wp_zop (VG.Proof.MlDsa.X86_64.Arith.Avx512.DUpd.setZ s4 .xmm0
      fun l => if l = 0 then s4.zlane .xmm4 2 else 0) fun s5 u5 => wp_zst128 (a := s.gpr .r8 + BitVec.ofNat 64 32)
    (by rw [MlKem.X86_64.ea_at, u5.gpr, g4, u3.gpr, u2.gpr, u1.gpr])
    (by rw [u5.wr, w4, u3.wr, u2.wr, u1.wr]; exact hw 32 16 (by decide))
    fun s6 g6 l6 m6 r6 w6 => wp_addiZ fun s7 u7 l7 => WP.block_nil ⟨?_, ?_, fun r hr => ?_, ?_, ?_, fun r hr l hl => ?_⟩
  · have c5 : ∀ l < 4, s.zlane .xmm5 l = zl 1 l := ht.c5
    -- `vpermw`: lane `L`, doubleword `k` is `F (4 L + [0, 2, 1, 3][k])`
    have w : ∀ e < 32, s1.zword .xmm4 e = s.zword .xmm4 (2 * zsrc6 (e / 2) + e % 2) := fun e he => by
      rw [permw_word c5 u1 he, zl1 e he]
    have d1 : ∀ j < 16, (s1.zdword .xmm4 j).toNat = F (4 * (j / 4) + [0, 2, 1, 3].getD (j % 4) 0) := fun j hj => by
      obtain ⟨z1, z2⟩ := zsrc6_ok j hj
      rw [zdword_toNat, w _ (by omega_using [hj]), w _ (by omega_using [hj]), show 2 * j / 2 = j by omega_using [],
        show (2 * j + 1) / 2 = j by omega_using [], show 2 * j % 2 = 0 by omega_using [], show (2 * j + 1) % 2 = 1 by omega_using [],
        Nat.add_zero, ← zdword_toNat, h4 _ z1, z2]
    -- `vpshufb`: lane `L` is the four fields `F (4 L)`, …, `F (4 L + 3)`, 24 bits each
    have x6 : ∀ l < 4, s1.zlane .xmm6 l = zl 2 l := fun l hl => by rw [wupd_lane u1 (by decide) hl]; exact ht.c6 hn l hl
    have lt : ∀ k < 4, [0, 2, 1, 3].getD k 0 < 4 := by decide
    have V : ∀ L < 4, (s2.zlane .xmm4 L).toNat = F (4 * L) + 2 ^ 24 * F (4 * L + 1) + 2 ^ 48 * F (4 * L + 2) + 2 ^ 72 * F (4 * L + 3) := by
      intro L hL
      have e : s2.zlane .xmm4 L = XBinOp.eval .pshufb (s1.zlane .xmm4 L) (s1.zlane .xmm6 L) := by
        refine ext_dword ?_ ?_ ?_ ?_ <;> rw [dupd_lane u2 hL (by decide)] <;> simp only [show (4 * L + 0) / 4 = L by omega_using [],
          show (4 * L + 1) / 4 = L by omega_using [], show (4 * L + 2) / 4 = L by omega_using [], show (4 * L + 3) / 4 = L by omega_using [],
          show (4 * L + 0) % 4 = 0 by omega_using [], show (4 * L + 1) % 4 = 1 by omega_using [], show (4 * L + 2) % 4 = 2 by omega_using [],
          show (4 * L + 3) % 4 = 3 by omega_using []] <;> rfl
      have dl : ∀ k < 4, (dword (s1.zlane .xmm4 L) k).toNat = F (4 * L + [0, 2, 1, 3].getD k 0) := fun k hk => by
        rw [dword_zlane _ _ _ _ hk, d1 _ (by omega_using [hL, hk]), show (4 * L + k) / 4 = L by omega_using [hk],
          show (4 * L + k) % 4 = k by omega_using [hk]]
      rw [e, shuf_num (x6 L hL ▸ zl2 L hL) fun k hk => by
        rw [dl k hk]; exact hF _ (by have := lt k hk; omega_using [this, hL]), dl 0 (by decide), dl 1 (by decide), dl 2 (by decide),
        dl 3 (by decide)]
      rfl
    have B : ∀ L < 4, (s2.zlane .xmm4 L).toNat < 2 ^ 96 := fun L hL => by
      rw [V L hL]
      have a0 := hF (4 * L) (by omega_using [hL]); have a1 := hF (4 * L + 1) (by omega_using [hL])
      have a2 := hF (4 * L + 2) (by omega_using [hL]); have a3 := hF (4 * L + 3) (by omega_using [hL])
      omega_using [a0, a1, a2, a3]
    have Z : ∀ L < 4, (s2.zdword .xmm4 (4 * L + 3)).toNat = 0 := fun L hL => by
      rw [← dword_zlane _ _ _ _ (by decide)]; exact MlKem.X86_64.E12Y.dword3_zero (B L hL)
    have VD : ∀ L < 4, (s2.zdword .xmm4 (4 * L)).toNat + 2 ^ 32 * (s2.zdword .xmm4 (4 * L + 1)).toNat +
        2 ^ 64 * (s2.zdword .xmm4 (4 * L + 2)).toNat = F (4 * L) + 2 ^ 24 * F (4 * L + 1) + 2 ^ 48 * F (4 * L + 2) + 2 ^ 72 * F (4 * L + 3) :=
      fun L hL => by rw [← V L hL, toNat_zlane, Z L hL]; omega_using []
    -- `vpermt2d`: doubleword `j < 12` is doubleword `4 (j / 3) + j % 3` of `vpshufb`'s
    have x7 : ∀ l < 4, s2.zlane .xmm7 l = zl 3 l := fun l hl => by
      rw [(dupd_zonly u2).lane _ (by decide) l hl, wupd_lane u1 (by decide) hl]; exact ht.c7 hn l hl
    have d3 : ∀ j < 12, s3.zdword .xmm4 j = s2.zdword .xmm4 (4 * (j / 3) + j % 3) := fun j hj => by
      rw [u3.val j (by omega_using [hj]), perm_get (k := 4 * (j / 3) + j % 3) (by
        rw [State.zdword, x7 _ (by omega_using [hj])]; exact zl3 j hj), VG.Proof.MlKem.X86_64.ifp (by omega_using [hj])]
    have D : ∀ j < 12, (s3.zdword .xmm4 j).toNat = (s2.zdword .xmm4 (4 * (j / 3) + j % 3)).toNat := fun j hj => by rw [d3 j hj]
    have X0 : s5.xmm .xmm0 = s3.zlane .xmm4 2 := by
      have e : ∀ i < 4, dword (s5.zlane .xmm0 0) i = dword (s3.zlane .xmm4 2) i := fun i hi => by
        rw [dupd_lane u5 (by decide) hi, show (4 * 0 + i) / 4 = 0 by omega_using [hi], ite_eq_left rfl,
          show (4 * 0 + i) % 4 = i by omega_using [hi], l4]
      rw [show s5.xmm .xmm0 = s5.zlane .xmm0 0 from rfl]
      exact ext_dword (e 0 (by decide)) (e 1 (by decide)) (e 2 (by decide)) (e 3 (by decide))
    have W := written_app (written_writeW s.mem (s.gpr .r8) (n := 32) (by decide) (s3.ymm .xmm4))
      (written_writeW _ (s.gpr .r8 + BitVec.ofNat 64 32) (n := 16) (by decide) (s5.xmm .xmm0)) (BitVec.isLt _) (by decide)
    have M : s7.mem = (s.mem.writeW (s.gpr .r8) (s3.ymm .xmm4)).writeW (s.gpr .r8 + BitVec.ofNat 64 32) (s5.xmm .xmm0) := by
      rw [u7.mem, m6, u5.mem, m4, u3.mem, u2.mem, u1.mem]
    rw [← M] at W
    refine W.congr fun j _ => congrArg (fun N => bytesOf N j) ?_
    rw [X0, toNat_ymm, toNat_zlane, toNat_zlane, toNat_zlane]
    simp only [Nat.reduceMul, Nat.reduceAdd]
    rw [D 0 (by decide), D 1 (by decide), D 2 (by decide), D 3 (by decide), D 4 (by decide), D 5 (by decide), D 6 (by decide),
      D 7 (by decide), D 8 (by decide), D 9 (by decide), D 10 (by decide), D 11 (by decide)]
    have v0 := VD 0 (by decide); have v1 := VD 1 (by decide); have v2 := VD 2 (by decide); have v3 := VD 3 (by decide)
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod] at v0 v1 v2 v3 ⊢
    simp only [nZ, nE, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at v0 v1 v2 v3 ⊢
    omega_using [v0, v1, v2, v3]
  · rw [u7.gpr, g6, u5.gpr, g4, u3.gpr, u2.gpr, u1.gpr]; rfl
  · rw [u7.other r hr, g6, u5.gpr, g4, u3.gpr, u2.gpr, u1.gpr]
  · rw [u7.rd, r6, u5.rd, r4, u3.rd, u2.rd, u1.rd]
  · rw [u7.wr, w6, u5.wr, w4, u3.wr, u2.wr, u1.wr]
  · have h0 : r ≠ .xmm0 := fun e => hr (by simp [e])
    have h4 : r ≠ .xmm4 := fun e => hr (by simp [e])
    rw [l7, l6, (dupd_zonly u5).lane _ (by simpa using h0) l hl, l4, (dupd_zonly u3).lane _ (by simpa using h4) l hl,
      (dupd_zonly u2).lane _ (by simpa using h4) l hl, wupd_lane u1 h4 hl]

theorem putZ_ok {g : Nat} (hg : g ∈ [g32, g88]) {F : Nat → Nat} (hF : ∀ c < 16, F c < 2 ^ (4 * wD g)) {s : State} (ht : TbZ g s)
    (h4 : ∀ e < 16, (s.zdword .xmm4 e).toNat = F (4 * (e % 4) + e / 4))
    (hw : ∀ u k, u + k ≤ 8 * wD g → InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 u) k) :
    WP isa (.block (putZ g)) s (PutZ (8 * wD g) (nZ (4 * wD g) F) s) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact putZ32_ok hF ht h4 (by rw [← MlKem.X86_64.add_ofNat_zero (s.gpr .r8)]; exact hw 0 32 (by decide))
  · exact putZ88_ok hF ht h4 hw

/-- The bytes of `A`, then those of `B`. -/
theorem bytesOf_app {a A B j : Nat} (hA : A < 2 ^ (8 * a)) :
    bytesOf (A + 2 ^ (8 * a) * B) j = if j < a then bytesOf A j else bytesOf B (j - a) := by
  apply BitVec.eq_of_toNat_eq
  split
  · rename_i h
    show (BitVec.ofNat 8 _).toNat = (BitVec.ofNat 8 _).toNat
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 2 ^ (8 * a) * B = 2 ^ (8 * j) * (2 ^ 8 * (2 ^ (8 * a - 8 * j - 8) * B)) by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega_using [h],
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
  · rename_i h
    show (BitVec.ofNat 8 _).toNat = (BitVec.ofNat 8 _).toNat
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 8 * j = 8 * a + 8 * (j - a) by omega_using [h], Nat.pow_add,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hA, Nat.zero_add]

theorem nE_lt {B : Nat} {E : Nat → Nat} (hE : ∀ c < 8, E c < 2 ^ B) : nE B E < 2 ^ (8 * B) := by
  have p : ∀ {n a b : Nat}, a < 2 ^ B → b < 2 ^ (B * n) → a + 2 ^ B * b < 2 ^ (B * (n + 1)) := by
    intro n a b ha hb
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (B * n))]
    have := Nat.mul_le_mul_left (2 ^ B) (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ] at this
    omega_using [this, ha]
  have e7 : E 7 < 2 ^ (B * 1) := by rw [Nat.mul_one]; exact hE 7 (by decide)
  rw [nE, show 8 * B = B * (7 + 1) by omega_using []]
  exact p (hE 0 (by decide)) (p (hE 1 (by decide)) (p (hE 2 (by decide)) (p (hE 3 (by decide)) (p (hE 4 (by decide))
    (p (hE 5 (by decide)) (p (hE 6 (by decide)) e7))))))

/-! ## 64 coefficients -/

/-- The pointers and the count. -/
theorem tailZ_ok (u : Bool) (s : State) :
    WP isa (.block ((if u then [.alu .add .rdi (.imm 256)] else []) ++ ([.alu .add .rsi (.imm 256), .alu .sub .rcx (.imm 1)] : List Instr))) s
      fun s' => (u = true → s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 256) ∧ s'.gpr .rsi = s.gpr .rsi + BitVec.ofNat 64 256 ∧
        s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) ∧ s'.gpr .r8 = s.gpr .r8 ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
        s'.wr = s.wr ∧ ∀ r l, s'.zlane r l = s.zlane r l := by
  cases u
  · simp only [Bool.false_eq_true, ite_false, List.nil_append]
    vrund [MlKem.X86_64.sx32]
    exact ⟨fun e => e.elim, rfl, fun _ _ => rfl⟩
  · simp only [ite_true, List.cons_append, List.nil_append]
    vrund [MlKem.X86_64.sx32]
    exact ⟨fun _ => rfl, rfl, fun _ _ => rfl⟩

/-- After `i` groups of 64 coefficients. -/
structure JZ (u : Bool) (g : Nat) (m : Mem) (h r out : Addr) (rd wr : List Region) (i : Nat) (s : State) : Prop where
  rsi : s.gpr .rsi = coeffAddr r (64 * i)
  rdi : u = true → s.gpr .rdi = coeffAddr h (64 * i)
  r8 : s.gpr .r8 = out + BitVec.ofNat 64 (8 * wD g * i)
  rd : s.rd = rd
  wr : s.wr = wr
  cs : ZCs u g s
  tb : TbZ g s
  fr : Frame [⟨out, 32 * wD g⟩] m s.mem
  bs : ∀ k < 8 * wD g * i, s.mem (out + BitVec.ofNat 64 k) = outB u g m h r k

theorem TbZ.keep {g : Nat} {s s' : State} (h : TbZ g s) (hk : ∀ r ∈ [XReg.xmm5, .xmm6, .xmm7], ∀ l < 4, s'.zlane r l = s.zlane r l) :
    TbZ g s' :=
  ⟨fun l hl => (hk _ (by simp) l hl).trans (h.c5 l hl), fun e l hl => (hk _ (by simp) l hl).trans (h.c6 e l hl),
    fun e l hl => (hk _ (by simp) l hl).trans (h.c7 e l hl)⟩

theorem ZCs.keep' {u : Bool} {g : Nat} {s s' : State} (h : ZCs u g s)
    (hk : ∀ r ∈ [XReg.xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm14, .xmm15], ∀ l < 4, s'.zlane r l = s.zlane r l) : ZCs u g s' :=
  fun l hl => (h l hl).keep fun r hm => by simp only [State.zproj_xmm]; exact hk r hm l hl

theorem stepZ_ok {u : Bool} {g : Nat} (hg : g ∈ [g32, g88]) {m : Mem} {h r out : Addr} {rd wr : List Region}
    (E : Env u m h r out (32 * wD g) rd wr) {i : Nat} (hi : i < 4) {s : State} (hI : JZ u g m h r out rd wr i s) :
    WP isa (.block (stepZ u g)) s fun s' => JZ u g m h r out rd wr (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧
      s'.zf = some (s.gpr .rcx - 1 == 0) := by
  have hd : wD g = 4 ∨ wD g = 6 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> decide
  have hg' : g = g32 ∨ g = g88 := by simpa using hg
  have er : ∀ c < 256, coeffAt s.mem r c = coeffAt m r c := fun c hc => VG.Proof.MlDsa.Round.coeffAt_frame hI.fr (by simpa using E.dr) hc
  have eh : u = true → ∀ c < 256, coeffAt s.mem h c = coeffAt m h c := fun e c hc => VG.Proof.MlDsa.Round.coeffAt_frame hI.fr
    (by simpa using E.dh e) hc
  have ef : ∀ c < 256, fv u g s.mem h r c = fv u g m h r c := fun c hc => by
    unfold fv; rw [er c hc]; cases u
    · rfl
    · rw [ite_eq_left rfl, ite_eq_left rfl, eh rfl c hc]
  have inp : InP false u s.mem h r s := ⟨rfl, by rw [hI.rd]; exact List.mem_append_left _ E.rr,
    fun e => by rw [hI.rd]; exact List.mem_append_left _ (E.rh e), fun c hc => by rw [er c hc]; exact E.ra c hc,
    fun e c hc => by rw [eh e c hc]; exact E.ha e c hc⟩
  rw [stepZ, WP.block_append_iff]
  refine WP.mono (zbody_ok hg (j := 4 * i) (by omega_using [hi]) hI.cs inp (by rw [hI.rsi]; exact congrArg _ (by omega_using []))
    fun e => by rw [hI.rdi e]; exact congrArg _ (by omega_using [])) fun s1 ⟨v1, o1⟩ => ?_
  have c1 := hI.cs.keep o1 (by decide)
  have t1 := hI.tb.keep fun r hr l hl => o1.lane r (by revert hr; revert r; decide) l hl
  rw [WP.block_append_iff]
  let F : Nat → Nat := fun G => four (wD g) (fv u g s.mem h r) (64 * i + 4 * G)
  refine WP.mono (putZ_ok hg (F := F) (fun c _ => four_lt (fun c => fld_lt hg' _ _) _) t1 (fun e he => ?_) fun a k hk => ?_)
    fun s2 p2 => ?_
  · rw [State.zdword, v1 _ (by omega_using [he]) _ (Nat.mod_lt _ (by decide))]
    exact congrArg _ (by omega_using [])
  · rw [o1.gpr, o1.wr, hI.r8, hI.wr, Offset.add_add]
    exact ⟨_, E.ro, VG.Offset.contains_base out (by rcases hd with e | e <;> rw [e] at hk ⊢ <;> omega_using [hk, hi])
      (by rcases hd with e | e <;> rw [e] at hk ⊢ <;> omega_using [hk, hi])⟩
  refine WP.mono (tailZ_ok u s2) fun s3 ⟨a3, b3, c3, z3, d3, m3, r3, w3, l3⟩ => ?_
  have st := VG.Proof.MlKem.X86_64.Written.step (len := 32 * wD g) (val := outB u g m h r) hI.fr hI.bs (c := 8 * wD g) (m' := s2.mem) ?_
    (by rcases hd with e | e <;> rw [e] <;> omega_using [hi]) (by rcases hd with e | e <;> rw [e] <;> decide)
  · refine ⟨⟨?_, fun e => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [b3, p2.gpr _ (by decide), o1.gpr, hI.rsi]; exact coeffAddr_add r (64 * i) 64
    · rw [a3 e, p2.gpr _ (by decide), o1.gpr, hI.rdi e]; exact coeffAddr_add h (64 * i) 64
    · rw [d3, p2.r8, o1.gpr, hI.r8]; exact MlKem.X86_64.ptr_step _ _ _
    · rw [r3, p2.rd, o1.rd, hI.rd]
    · rw [w3, p2.wrs, o1.wr, hI.wr]
    · exact c1.keep' fun r hr l hl => by rw [l3, p2.lane r (by revert hr; revert r; decide) l hl]
    · exact t1.keep fun r hr l hl => by rw [l3, p2.lane r (by revert hr; revert r; decide) l hl]
    · rw [m3]; exact st.1
    · rw [m3]; exact st.2
    · rw [c3, p2.gpr _ (by decide), o1.gpr]
    · rw [z3, p2.gpr _ (by decide), o1.gpr]
  · have w := p2.wr
    rw [o1.mem, o1.gpr, hI.r8] at w
    have p4 : 0 < 4 * wD g := by rcases hd with e | e <;> rw [e] <;> decide
    refine w.congr fun j hj => ?_
    have l1 : nE (4 * wD g) F < 2 ^ (8 * (4 * wD g)) := nE_lt fun c _ => four_lt (fun c => fld_lt hg' _ _) _
    rw [nZ, bytesOf_app l1]
    unfold outB
    have q : 8 * wD g * i = 4 * wD g * (2 * i) := by rcases hd with e | e <;> rw [e] <;> omega_using []
    split
    · rename_i hj4
      rw [q, Nat.mul_add_div p4, Nat.div_eq_of_lt hj4, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj4]
      refine congrArg (fun N => bytesOf N j) (nE_congr fun c hc => ?_)
      show four (wD g) (fv u g s.mem h r) (64 * i + 4 * c) = four (wD g) (fv u g m h r) (32 * (2 * i) + 4 * c)
      rw [show 32 * (2 * i) + 4 * c = 64 * i + 4 * c by omega_using []]
      exact four_congr fun k hk => ef _ (by omega_using [hi, hc, hk])
    · rename_i hj4
      have e1 : 8 * wD g * i + j = 4 * wD g * (2 * i + 1) + (j - 4 * wD g) := by
        rcases hd with e | e <;> rw [e] at hj4 ⊢ <;> omega_using [hj4]
      have e2 : j - 4 * wD g < 4 * wD g := by omega_using [hj]
      rw [e1, Nat.mul_add_div p4, Nat.div_eq_of_lt e2, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt e2]
      refine congrArg (fun N => bytesOf N (j - 4 * wD g)) (nE_congr fun c hc => ?_)
      show four (wD g) (fv u g s.mem h r) (64 * i + 4 * (8 + c)) = _
      rw [show 64 * i + 4 * (8 + c) = 32 * (2 * i + 1) + 4 * c by omega_using []]
      exact four_congr fun k hk => ef _ (by omega_using [hi, hc, hk])

/-! ## The rows and the constants -/

open VG.Proof.MlKem.X86_64 (Keep)
open VG.Proof.MlDsa.X86_64.Arith.Avx512 (One one_of)

theorem zlane_ext {x : BitVec 128} {s : State} {r : XReg} {l : Nat} (h : ∀ i < 4, s.zdword r (4 * l + i) = dword x i) : s.zlane r l = x :=
  ext_dword (by rw [dword_zlane _ _ _ _ (by decide), h 0 (by decide)]) (by rw [dword_zlane _ _ _ _ (by decide), h 1 (by decide)])
    (by rw [dword_zlane _ _ _ _ (by decide), h 2 (by decide)]) (by rw [dword_zlane _ _ _ _ (by decide), h 3 (by decide)])

theorem zlane_keep {s s' : State} {r : XReg} (h : ∀ e < 16, s'.zdword r e = s.zdword r e) {l : Nat} (hl : l < 4) :
    s'.zlane r l = s.zlane r l :=
  zlane_ext fun i hi => by rw [h _ (by omega_using [hl, hi]), ← dword_zlane _ _ _ _ hi]

theorem zrow_ok {s : State} {r : XReg} {k : Nat} (hk : k < 4) (hb : s.gpr .rax = s.syms w1ZTabName) :
    WP isa (.block [zrow r k]) s fun s' => (∀ l < 4, s'.zlane r l = zl k l) ∧ ZOnly [r] s s' ∧ s'.syms = s.syms := by
  have hn : (s.ea (at_ .rax (64 * k)) - s.gpr (at_ .rax (64 * k)).base).toNat = 64 * k := by
    rw [VG.Proof.MlKem.X86_64.ea_at, show (at_ .rax (64 * k)).base = .rax from rfl, BitVec.add_comm, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_using [hk])
  have u := VG.Proof.MlDsa.X86_64.Arith.Avx512.DUpd.setZ s r fun l => w1ZTab.getD (64 * k / 8 + (2 * l + 1)) 0 ++ w1ZTab.getD (64 * k / 8 + 2 * l) 0
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [zrow, exec, hn]
    rw [VG.Proof.MlKem.X86_64.ifp ⟨hb, by omega_using [], by rw [show w1ZTab.length = 32 from by decide]; omega_using [hk]⟩],
    WP.block_nil ⟨fun l hl => ?_, dupd_zonly u, u.syms⟩⟩
  rw [State.zlane_setZ _ _ _ _ _ _ _ hl, VG.Proof.MlKem.X86_64.ifp rfl, show 64 * k / 8 = 8 * k by omega_using []]
  rcases (by omega_using [hl] : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem tabsZ_ok (g : Nat) (s : State) : WP isa (.block (tabsZ g)) s fun s' => TbZ g s' ∧ Keep [.rax] s s' ∧ s'.mem = s.mem ∧
    ∀ r ∉ [XReg.xmm5, .xmm6, .xmm7], ∀ l < 4, s'.zlane r l = s.zlane r l := by
  refine VG.X86_64.Steps.WP.cons (s' := s.setReg .rax (s.syms w1ZTabName)) rfl ?_
  have o1 := one_of s .rax (s.syms w1ZTabName)
  generalize s.setReg .rax (s.syms w1ZTabName) = s1 at o1
  have hb1 : s1.gpr .rax = s1.syms w1ZTabName := by rw [o1.val, o1.syms]
  have z1 : ∀ r l, l < 4 → s1.zlane r l = s.zlane r l := fun r l hl => zlane_keep (fun e _ => o1.zd r e) hl
  by_cases hg : g = g32
  · subst hg
    simp only [ite_true]
    refine WP.mono (zrow_ok (r := .xmm5) (k := 0) (by decide) hb1) fun s2 ⟨v2, o2, _⟩ =>
      ⟨⟨fun l hl => by rw [v2 l hl]; rfl, fun e => (e rfl).elim, fun e => (e rfl).elim⟩, ?_, by rw [o2.mem, o1.mem], fun r hr l hl => ?_⟩
    · exact ⟨fun r hr => by rw [o2.gpr]; exact o1.keep.1 r hr, by rw [o2.rd]; exact o1.keep.2.1, by rw [o2.wr]; exact o1.keep.2.2⟩
    · rw [o2.lane r (by simp at hr ⊢; exact hr.1) l hl, z1 r l hl]
  · simp only [hg, ite_false]
    rw [← List.singleton_append, WP.block_append_iff]
    refine WP.mono (zrow_ok (r := .xmm5) (k := 1) (by decide) hb1) fun s2 ⟨v2, o2, y2⟩ => ?_
    rw [← List.singleton_append, WP.block_append_iff]
    refine WP.mono (zrow_ok (r := .xmm6) (k := 2) (by decide) (by rw [o2.gpr, y2]; exact hb1)) fun s3 ⟨v3, o3, y3⟩ => ?_
    refine WP.mono (zrow_ok (r := .xmm7) (k := 3) (by decide) (by rw [o3.gpr, y3, o2.gpr, y2]; exact hb1)) fun s4 ⟨v4, o4, y4⟩ =>
      ⟨⟨fun l hl => ?_, fun _ l hl => ?_, fun _ l hl => v4 l hl⟩, ?_, by rw [o4.mem, o3.mem, o2.mem, o1.mem], fun r hr l hl => ?_⟩
    · rw [o4.lane _ (by decide) l hl, o3.lane _ (by decide) l hl, v2 l hl, ite_eq_right hg]
    · rw [o4.lane _ (by decide) l hl, v3 l hl]
    · exact ⟨fun r hr => by rw [o4.gpr, o3.gpr, o2.gpr]; exact o1.keep.1 r hr, by rw [o4.rd, o3.rd, o2.rd]; exact o1.keep.2.1,
        by rw [o4.wr, o3.wr, o2.wr]; exact o1.keep.2.2⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [o4.lane r (by simpa using hr.2.2) l hl, o3.lane r (by simpa using hr.2.1) l hl, o2.lane r (by simpa using hr.1) l hl, z1 r l hl]

open VG.Impl.MlDsa.X86_64.Round.Avx512 (zconst) in
/-- A constant, after others. -/
theorem zcst_then {r : XReg} {v : BitVec 32} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s' : State, (∀ l < 4, s'.zlane r l = dd v) → Keep [.rax] s s' → s'.mem = s.mem →
      (∀ r' ≠ r, ∀ l < 4, s'.zlane r' l = s.zlane r' l) → WP isa (.block is) s' Q) : WP isa (.block (zconst r v ++ is)) s Q := by
  rw [WP.block_append_iff]
  exact WP.mono (VG.Proof.MlDsa.X86_64.Round.Avx512.zconst_ok r v s) fun s' ⟨a, b, c, d⟩ =>
    k s' (fun l hl => zlane_ext fun i hi => by rw [a _ (by omega_using [hl, hi]), dword_dd v hi]) c d
      fun r' hr l hl => zlane_keep (b r' hr) hl

theorem cstsZ_ok (u : Bool) (g : Nat) (s : State) :
    WP isa (.block (cstsZ u g)) s fun s' => ZCs u g s' ∧ Keep [.rax] s s' ∧ s'.mem = s.mem ∧
      ∀ r ∉ [XReg.xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm14, .xmm15], ∀ l < 4, s'.zlane r l = s.zlane r l := by
  simp only [cstsZ, List.append_assoc]
  refine zcst_then fun s1 v1 k1 m1 o1 => zcst_then fun s2 v2 k2 m2 o2 => zcst_then fun s3 v3 k3 m3 o3 => zcst_then fun s4 v4 k4 m4 o4 =>
    zcst_then fun s5 v5 k5 m5 o5 => ?_
  have k := ((((k1.trans k2).trans k3).trans k4).trans k5)
  have m : s5.mem = s.mem := by rw [m5, m4, m3, m2, m1]
  have b : ∀ l < 4, s5.zlane .xmm8 l = dd (BitVec.ofNat 32 (g + 255)) ∧ s5.zlane .xmm9 l = dd (two (wM g)) ∧
      s5.zlane .xmm10 l = dd (two (wC g)) ∧ s5.zlane .xmm11 l = dd (BitVec.ofNat 32 (2 ^ wD g * 65536 + 1)) ∧
      s5.zlane .xmm12 l = dd (BitVec.ofNat 32 (2 ^ (2 * wD g) * 65536 + 1)) :=
    fun l hl => ⟨by rw [o5 _ (by decide) l hl, o4 _ (by decide) l hl, o3 _ (by decide) l hl, o2 _ (by decide) l hl, v1 l hl],
      by rw [o5 _ (by decide) l hl, o4 _ (by decide) l hl, o3 _ (by decide) l hl, v2 l hl],
      by rw [o5 _ (by decide) l hl, o4 _ (by decide) l hl, v3 l hl], by rw [o5 _ (by decide) l hl, v4 l hl], v5 l hl⟩
  have o : ∀ r ∉ [XReg.xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm14, .xmm15], ∀ l < 4, s5.zlane r l = s.zlane r l := fun r hr l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [o5 _ hr.2.2.2.2.1 l hl, o4 _ hr.2.2.2.1 l hl, o3 _ hr.2.2.1 l hl, o2 _ hr.2.1 l hl, o1 _ hr.1 l hl]
  cases u
  · exact WP.block_nil ⟨fun l hl => ⟨by simp only [State.zproj_xmm]; exact (b l hl).1, by simp only [State.zproj_xmm]; exact (b l hl).2.1,
      by simp only [State.zproj_xmm]; exact (b l hl).2.2.1, by simp only [State.zproj_xmm]; exact (b l hl).2.2.2.1,
      by simp only [State.zproj_xmm]; exact (b l hl).2.2.2.2, fun e => by cases e⟩, k.mono (by decide), m, o⟩
  · rw [ite_eq_left rfl, ← List.append_nil (VG.Impl.MlDsa.X86_64.Round.Avx512.zconst .xmm15 _)]
    refine zcst_then fun s6 v6 k6 m6 o6 => zcst_then fun s7 v7 k7 m7 o7 => WP.block_nil
      ⟨fun l hl => ?_, ((k.trans k6).trans k7).mono (by decide), by rw [m7, m6, m], fun r hr l hl => ?_⟩
    · have o' : ∀ r, r ≠ .xmm14 → r ≠ .xmm15 → s7.zlane r l = s5.zlane r l := fun r h h' => by rw [o7 _ h' l hl, o6 _ h l hl]
      have z : ∀ r, (s7.zproj l).xmm r = s7.zlane r l := fun r => by simp only [State.zproj_xmm]
      exact ⟨(z _).trans ((o' _ (by decide) (by decide)).trans (b l hl).1), (z _).trans ((o' _ (by decide) (by decide)).trans (b l hl).2.1),
        (z _).trans ((o' _ (by decide) (by decide)).trans (b l hl).2.2.1), (z _).trans ((o' _ (by decide) (by decide)).trans (b l hl).2.2.2.1),
        (z _).trans ((o' _ (by decide) (by decide)).trans (b l hl).2.2.2.2),
        fun _ => ⟨(z _).trans ((o7 _ (by decide) l hl).trans (v6 l hl)), (z _).trans (v7 l hl)⟩⟩
    · have h14 : r ≠ .xmm14 := fun e => hr (by simp [e])
      have h15 : r ≠ .xmm15 := fun e => hr (by simp [e])
      rw [o7 _ h15 l hl, o6 _ h14 l hl, o r hr l hl]

theorem allZ_ok {u : Bool} {g : Nat} (hg : g ∈ [g32, g88]) {m : Mem} {h r out : Addr} {rd wr : List Region}
    (E : Env u m h r out (32 * wD g) rd wr) {s : State} (h1 : s.gpr .rsi = r) (h2 : u = true → s.gpr .rdi = h) (h3 : s.gpr .r8 = out)
    (h4 : s.rd = rd) (h5 : s.wr = wr) (h6 : s.mem = m) :
    WP isa (allZ u g) s fun s' => Frame [⟨out, 32 * wD g⟩] m s'.mem ∧ ∀ k < 32 * wD g, s'.mem (out + BitVec.ofNat 64 k) = outB u g m h r k := by
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (tabsZ_ok g s) fun s1 ⟨t1, k1, m1, l1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (cstsZ_ok u g s1) fun s2 ⟨c2, k2, m2, l2⟩ => ?_
  have t2 : TbZ g s2 := t1.keep fun r hr l hl => l2 r (by revert hr; revert r; decide) l hl
  refine VG.X86_64.Steps.WP.cons (s' := s2.setReg .rcx (BitVec.ofNat 64 4)) rfl (WP.block_nil ?_)
  have k12 := k1.trans k2
  refine MlKem.X86_64.wp_countdown (N := 4) (by decide) (by decide) (JZ u g m h r out rd wr) (fun i hi s hI _ => stepZ_ok hg E hi hI)
    (fun s hI => ⟨hI.fr, fun k hk => hI.bs k (by omega_using [hk])⟩) ⟨?_, fun e => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk => ?_⟩ rfl
  · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), k12.gpr (by decide), h1]; exact (MlKem.X86_64.add_ofNat_zero r).symm
  · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), k12.gpr (by decide), h2 e]; exact (MlKem.X86_64.add_ofNat_zero h).symm
  · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), k12.gpr (by decide), h3]; exact (MlKem.X86_64.add_ofNat_zero out).symm
  · exact k12.2.1.trans h4
  · exact k12.2.2.trans h5
  · exact c2.keep' fun _ _ _ _ => rfl
  · exact t2.keep fun _ _ _ _ => rfl
  · rw [show (s2.setReg .rcx (BitVec.ofNat 64 4)).mem = m from (m2.trans m1).trans h6]; exact Frame.refl _ _
  · exact absurd hk (Nat.not_lt_zero _)

/-! ## The functions -/

open VG.Spec.MlDsa (n bitlen simpleBitPack highBits useHint)
open VG.Proof.MlDsa (polyAt hintAt gamma2s w1HighContract w1HighSig w1HintContract w1HintSig)
open VG.Proof.MlDsa.X86_64.Round (arg32)

theorem w1Z_ok {u : Bool} {s₀ : State} (hg : arg32 s₀ (gReg u) ∈ gamma2s) {h r out : Addr} (hh : u = true → s₀.gpr .rdi = h)
    (hr : s₀.gpr (bif u then .rsi else .rdi) = r) (ho : s₀.gpr (bif u then .rcx else .rdx) = out)
    (E : Env u s₀.mem h r out (32 * wD (arg32 s₀ (gReg u))) s₀.rd s₀.wr) :
    WP isa (w1Z u) s₀ fun s' => Frame [⟨out, 32 * wD (arg32 s₀ (gReg u))⟩] s₀.mem s'.mem ∧
      ∀ k < 32 * wD (arg32 s₀ (gReg u)), s'.mem (out + BitVec.ofNat 64 k) = outB u (arg32 s₀ (gReg u)) s₀.mem h r k := by
  refine WP.seq (WP.mono (pro_ok u s₀) fun s1 ⟨z, a1, a2, a3, m1, r1, w1'⟩ => ?_)
  have go : WP isa (.ite .e (allZ u g32) (allZ u g88)) s1 fun s' => Frame [⟨out, 32 * wD (arg32 s₀ (gReg u))⟩] s₀.mem s'.mem ∧
      ∀ k < 32 * wD (arg32 s₀ (gReg u)), s'.mem (out + BitVec.ofNat 64 k) = outB u (arg32 s₀ (gReg u)) s₀.mem h r k := by
    refine WP.ite (M := isa) _ (show isa.eval .e s1 = _ from z) (fun e => ?_) (fun e => ?_)
    · rw [VG.Proof.MlDsa.X86_64.Round.sub_beq_zero32, decide_eq_true_eq] at e
      have g := (VG.Proof.MlDsa.X86_64.Round.gamma_cases hg).1 e
      rw [g] at E ⊢
      exact allZ_ok (by simp) E (a2.trans hr) (fun e => (a1 e).trans (hh e)) (a3.trans ho) r1 w1' m1
    · rw [VG.Proof.MlDsa.X86_64.Round.sub_beq_zero32, decide_eq_false_iff_not] at e
      have g := (VG.Proof.MlDsa.X86_64.Round.gamma_cases hg).2 e
      rw [g] at E ⊢
      exact allZ_ok (by simp) E (a2.trans hr) (fun e => (a1 e).trans (hh e)) (a3.trans ho) r1 w1' m1
  exact WP.seq (WP.mono go fun s2 p => VG.X86_64.Steps.WP.cons rfl (WP.block_nil p))

theorem highZ_correct (s : State) (hs : highK.pre s) :
    ∃ t s', Exec isa highPackZ s t s' ∧ abiPreserved s s' ∧ highK.post s s' := by
  obtain ⟨h1, h2, h3, h4, h5, hg, hl, hr⟩ := hs
  have e := (width _ (gammas hg)).1
  rw [hl, e] at h2 h3 h5
  obtain ⟨t, s', he, ⟨hf, hb⟩, hk⟩ := VG.Proof.MlKem.X86_64.WP.keep (c := highPackZ) [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r10, .r11]
    (w1Z_ok (u := false) (h := 0) hg (fun e => (Bool.false_ne_true e).elim) rfl rfl
      ⟨by rw [h1]; exact List.mem_singleton_self _, fun e => (Bool.false_ne_true e).elim,
      by rw [h2]; exact List.mem_singleton_self _, h3, fun e => (Bool.false_ne_true e).elim, hr, fun e => (Bool.false_ne_true e).elim⟩)
    (Proof.MlKem.X86_64.writesOnly_of (by decide +kernel))
  refine ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he
    (MlKem.X86_64.gprPreserved_of hk (by decide) hf fun r hr => by rw [List.mem_singleton.mp hr]; exact h5), ?_⟩
  show Spec.Sha3.bytesAt _ _ _ = _
  rw [hl, e]
  refine packed (gammas hg) (fun c hc => ?_) hb
  rw [VG.Proof.MlDsa.Round.map_get _ _ hc, VG.Proof.MlDsa.Round.highBits_eq hg, VG.Proof.MlDsa.Round.polyAt_val hr hc, Int.toNat_natCast]
  exact (Nat.add_mod_right _ _).symm

theorem hintZ_correct (s : State) (hs : hintK.pre s) :
    ∃ t s', Exec isa useHintPackZ s t s' ∧ abiPreserved s s' ∧ hintK.post s s' := by
  obtain ⟨h1, h2, h3, h3', h4, h4', h5, hg, hl, hr, hh⟩ := hs
  have e := (width _ (gammas hg)).1
  rw [hl, e] at h2 h3 h3' h5
  obtain ⟨t, s', he, ⟨hf, hb⟩, hk⟩ := VG.Proof.MlKem.X86_64.WP.keep (c := useHintPackZ) [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r10, .r11]
    (w1Z_ok (u := true) hg (fun _ => rfl) rfl rfl ⟨by rw [h1]; simp, fun _ => by rw [h1]; simp,
      by rw [h2]; exact List.mem_singleton_self _, h3', fun _ => h3, hr, fun _ => hh⟩)
    (Proof.MlKem.X86_64.writesOnly_of (by decide +kernel))
  refine ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he
    (MlKem.X86_64.gprPreserved_of hk (by decide) hf fun r hr => by rw [List.mem_singleton.mp hr]; exact h5), ?_⟩
  show Spec.Sha3.bytesAt _ _ _ = _
  rw [hl, e]
  refine packed (gammas hg) (fun c hc => ?_) hb
  rw [VG.Proof.MlDsa.Round.zipWith_get _ _ _ hc, VG.Proof.MlDsa.Round.hintAt_get _ _ hc, VG.Proof.MlDsa.Round.useHint_eq hg,
    VG.Proof.MlDsa.Round.polyAt_val hr hc, Int.toNat_natCast]
  have z : (coeffAt s.mem (s.gpr .rdi) c).toNat = 0 ↔ coeffAt s.mem (s.gpr .rdi) c = 0 := by
    rw [← BitVec.toNat_inj]; rfl
  simp only [fv, fld, ite_true, z, decide_eq_true_eq, ne_eq]
  by_cases h0 : coeffAt s.mem (s.gpr .rdi) c = 0
  · simp only [h0, not_true_eq_false, ite_true, ite_false]; rfl
  · simp only [h0, not_false_eq_true, ite_true, ite_false]; rfl

/-! ## Constant time -/

theorem highZ_ct : ConstantTime isa highK.pre highK.pub highPackZ := by
  have agree : ∀ s₁ s₂, highK.pre s₁ → highK.pre s₂ → highK.pub s₁ s₂ → taint.Agree (regsLo [.rdi, .rdx, .rcx, .rsp] [.rsi]) s₁ s₂ :=
    fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1])
      fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hp.2.2.2.2
  exact VG.Taint.constantTime (A := taint) _ agree (by taint_decide)

theorem hintZ_ct : ConstantTime isa hintK.pre hintK.pub useHintPackZ := by
  have agree : ∀ s₁ s₂, hintK.pre s₁ → hintK.pre s₂ → hintK.pub s₁ s₂ → taint.Agree (regsLo [.rdi, .rsi, .rcx, .r8, .rsp] [.rdx]) s₁ s₂ :=
    fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1])
      fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hp.2.2.2.2.2
  exact VG.Taint.constantTime (A := taint) _ agree (by taint_decide)

/-! ## The contracts -/

theorem highZ_verified : Verified X86_64.target highPackZ (w1HighContract X86_64.abi) :=
  Verified.of_correct highZ_correct highZ_ct {
    pre := by sig_implies_pre [w1HighContract, w1HighSig, highK, X86_64.abi, X86_64.argRegs]
    post := by sig_implies_post [w1HighContract, w1HighSig, highK, X86_64.abi, X86_64.argRegs]
    pub := by sig_implies_pub [w1HighContract, w1HighSig, highK, X86_64.abi, X86_64.argRegs]
    sat := by
      refine ⟨highSat, ?_⟩
      sig_pre [w1HighContract, w1HighSig, X86_64.abi, X86_64.argRegs]
      and_intros
      all_goals first
        | rfl
        | exact Region.disjoint_of_sep (by decide)
        | exact fun i _ => by rw [Pack.coeffAt_zero]; decide
        | decide }

theorem hintZ_verified : Verified X86_64.target useHintPackZ (w1HintContract X86_64.abi) :=
  Verified.of_correct hintZ_correct hintZ_ct {
    pre := by sig_implies_pre [w1HintContract, w1HintSig, hintK, X86_64.abi, X86_64.argRegs]
    post := by sig_implies_post [w1HintContract, w1HintSig, hintK, X86_64.abi, X86_64.argRegs]
    pub := by sig_implies_pub [w1HintContract, w1HintSig, hintK, X86_64.abi, X86_64.argRegs]
    sat := by
      refine ⟨hintSat, ?_⟩
      sig_pre [w1HintContract, w1HintSig, X86_64.abi, X86_64.argRegs]
      and_intros
      all_goals first
        | rfl
        | exact Region.disjoint_of_sep (by decide)
        | exact fun i _ => by rw [Pack.coeffAt_zero]; decide
        | decide }

end VG.Proof.MlDsa.X86_64.Round.W1
