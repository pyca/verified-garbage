module

public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombHC
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombAI
public import VerifiedGarbage.Proof.Weierstrass.HambCheckS
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Weierstrass.Arm.Const
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Weierstrass.Arm.Loop
import VerifiedGarbage.Proof.Weierstrass.Arm.Copy
import VerifiedGarbage.Proof.Weierstrass.Arm.Saves

/-!
# Hamburg's signed comb with the top combs undoubled, on 32-bit ARM

`combC` and `combCI` (`Impl/Weierstrass/Arm/TCombHC.lean`): `TCombA.lean`'s
`combB` and `TCombAI.lean`'s `combBI`, but the tops' accumulator `T` is never
doubled. Round `i`'s top entry, `2^i` times comb `J - 1`'s, is read from
row `J - 1 + i` of the table `tbl ++ S`, whose rows past the combs' are the
scaled rows `S` (`HambS`), through the row in `r6` (`hentryR_ok`,
`hentryFR_ok`); `T` holds `[2^i (2 hAccT (i + 1))]P` before round `i`'s top
comb, which the doublings of `combB` make `[2 hAccT (i + 1)]P`, and both end
with `[hAccT 0]P`. The incomplete additions into `T` are exact as `combB`'s
are, scaled by `2^i` (`hamb_topC_ne`, `Proof/Weierstrass/HambSafe.lean`).
-/

-- separate module: the entries from the row in `r6` (`hentryR_ok`, `hentryFR_ok`), which the combs of
-- `TCombSS.lean` and `TCombUI.lean` take from here.

@[expose] public section

namespace VG.Proof.Weierstrass.Arm.TCombC

open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.Weierstrass.Arm.Point VG.Impl.Mont.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.X25519.Arm
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Impl.Weierstrass.Arm.Mont (own)
open VG.Proof.Weierstrass.Arm.Point VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH
open VG.Proof.Weierstrass.Arm.TCombHI VG.Proof.Weierstrass.Arm.TCombA VG.Proof.Weierstrass.Arm.TCombAI
open Spec.Weierstrass

/-! ## The selection of the row in `r6` -/

theorem selectSetupR_ok (K : TCombCfg) {s : State} {j : Nat}
    (gj : BitVec.ofNat 32 (16 * K.L.M.n * K.H) * s.gpr .r6 = BitVec.ofNat 32 (16 * K.L.M.n * K.H * j))
    (enc : encodable (BitVec.ofNat 32 (16 * K.L.M.n * K.H)) = true) :
    WP isa (.block K.selectSetupR) s fun t =>
      t.gpr .r8 = s.syms K.tsym + BitVec.ofNat 32 (16 * K.L.M.n * K.H * j) ∧
      Rest [.r4, .r8] s t ∧ t.mem = s.mem := by
  unfold TCombCfg.selectSetupR
  refine WP.cons (s' := s.setReg .r8 (s.syms K.tsym)) rfl ?_
  let s₁ := s.setReg .r8 (s.syms K.tsym)
  obtain u₁ : Upd s s₁ .r8 (s.syms K.tsym) := Upd.setReg _ _ _
  refine wp_mov (op2_imm enc) fun s₂ u₂ => wp_mul fun s₃ u₃ =>
    wp_dp (op2_reg _ _) fun s₄ u₄ => WP.block_nil ⟨?_, ?_, by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]⟩
  · rw [u₄.gpr, dpVal, u₃.other .r8 (by decide), u₂.other .r8 (by decide), u₁.gpr,
      u₃.gpr, u₂.gpr, u₂.other .r6 (by decide), u₁.other .r6 (by decide), gj]
  · exact ((u₁.rest (by simp)).trans (u₂.rest (by simp))).trans ((u₃.rest (by simp)).trans (u₄.rest (by simp)))

theorem selectRowR_ok (K : TCombCfg) {s : State} {base X : Addr} {size a j : Nat}
    (hs : Scr s base size) (hq : K.Q.x + 24 * K.L.M.n ≤ size)
    (hzle : K.zero + 8 * K.L.M.n ≤ size)
    (hza : K.zero + 8 * K.L.M.n ≤ K.Q.x ∨ K.Q.x + 24 * K.L.M.n ≤ K.zero)
    (hone : K.one < 2 ^ (64 * K.L.M.n)) (hz : wordsVal s.mem base K.zero K.L.M.n = 0)
    (hn : 1 ≤ K.L.M.n) (hH : K.H + 1 < 2 ^ 31) (ha : a ≤ K.H)
    (ga : s.gpr .r9 = BitVec.ofNat 32 a)
    (gj : BitVec.ofNat 32 (16 * K.L.M.n * K.H) * s.gpr .r6 = BitVec.ofNat 32 (16 * K.L.M.n * K.H * j))
    (hX : State.addr (s.syms K.tsym + BitVec.ofNat 32 (16 * K.L.M.n * K.H * j)) = X)
    (fit : X.toNat + 16 * K.L.M.n * K.H ≤ 2 ^ 32)
    (hr : InRegions (s.rd ++ s.wr) X (16 * K.L.M.n * K.H))
    (hd : Region.Disjoint ⟨X, 16 * K.L.M.n * K.H⟩ ⟨base, size⟩)
    (er : encodable (BitVec.ofNat 32 (16 * K.L.M.n * K.H)) = true)
    (es : encodable (BitVec.ofNat 32 (16 * K.L.M.n)) = true)
    (eh : encodable (BitVec.ofNat 32 (K.H + 1)) = true) :
    WP isa K.selectR s fun t =>
      wordsVal t.mem base K.Q.x K.L.M.n =
        (if a = 0 then 0 else wordsVal s.mem X (16 * K.L.M.n * (a - 1)) K.L.M.n) ∧
      wordsVal t.mem base K.Q.y K.L.M.n =
        (if a = 0 then K.one else wordsVal s.mem X (16 * K.L.M.n * (a - 1) + 8 * K.L.M.n) K.L.M.n) ∧
      wordsVal t.mem base K.Q.z K.L.M.n = (if a = 0 then 0 else K.one) ∧
      Rest [.r0, .r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r10] s t ∧ Outside base K.Q.x (24 * K.L.M.n) s.mem t.mem := by
  unfold TCombCfg.selectR
  rw [WP.seq_iff]
  refine WP.mono (selectSetupR_ok K gj er) fun s₁ ⟨p₁, k₁, m₁⟩ => ?_
  refine WP.mono (scanTail_ok K (hs.of_rest k₁ (by decide)) (by rw [p₁]; exact hX) hq hzle hza hone
    (by rw [m₁]; exact hz) hn hH ha (by rw [k₁.gpr .r9 (by decide), ga]) fit (by rw [k₁.rd, k₁.wr]; exact hr) hd er es eh)
    fun t ⟨x, y, z, k, O⟩ => ⟨by rw [x, m₁], by rw [y, m₁], z, (k₁.mono (by simp)).trans k, by rw [← m₁]; exact O⟩

/-- `selectTable_ok` for row `j` of a table of `J` rows, from the row in `r6`. -/
theorem selectTableR_ok (K : TCombCfg) {s : State} {base T : Addr} {size a j R p J : Nat}
    {tbl : List (List (Nat × Nat))}
    (hs : Scr s base size) (hq : K.Q.x + 24 * K.L.M.n ≤ size)
    (hzle : K.zero + 8 * K.L.M.n ≤ size)
    (hza : K.zero + 8 * K.L.M.n ≤ K.Q.x ∨ K.Q.x + 24 * K.L.M.n ≤ K.zero)
    (hone : K.one < 2 ^ (64 * K.L.M.n)) (hz : wordsVal s.mem base K.zero K.L.M.n = 0)
    (hn : 1 ≤ K.L.M.n) (hH : K.H + 1 < 2 ^ 31) (ha : a ≤ K.H)
    (ga : s.gpr .r9 = BitVec.ofNat 32 a)
    (gj : BitVec.ofNat 32 (16 * K.L.M.n * K.H) * s.gpr .r6 = BitVec.ofNat 32 (16 * K.L.M.n * K.H * j))
    (hT : TableMem s T (tcombWords K.L.M.n R p tbl)) (sym : State.addr (s.syms K.tsym) = T)
    (hJ : tbl.length = J) (hRows : ∀ j < J, (tbl.getD j []).length = K.H) (hj : j < J)
    (hp : 0 < p) (hpfit : p ≤ 2 ^ (64 * K.L.M.n))
    (hd : Region.Disjoint ⟨T, 8 * (tcombWords K.L.M.n R p tbl).length⟩ ⟨base, size⟩)
    (er : encodable (BitVec.ofNat 32 (16 * K.L.M.n * K.H)) = true)
    (es : encodable (BitVec.ofNat 32 (16 * K.L.M.n)) = true)
    (eh : encodable (BitVec.ofNat 32 (K.H + 1)) = true) :
    WP isa K.selectR s fun t =>
      wordsVal t.mem base K.Q.x K.L.M.n =
        (if a = 0 then 0 else (combAt tbl j (a - 1)).1 * R % p) ∧
      wordsVal t.mem base K.Q.y K.L.M.n =
        (if a = 0 then K.one else (combAt tbl j (a - 1)).2 * R % p) ∧
      wordsVal t.mem base K.Q.z K.L.M.n = (if a = 0 then 0 else K.one) ∧
      Rest [.r0, .r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r10] s t ∧ Outside base K.Q.x (24 * K.L.M.n) s.mem t.mem := by
  obtain total := table_bytes (n := K.L.M.n) (R := R) (p := p) hJ hRows
  let X := off T (16 * K.L.M.n * K.H * j)
  obtain row := hT.row total hj hd
  change X.toNat + 16 * K.L.M.n * K.H ≤ 2 ^ 32 ∧
    InRegions (s.rd ++ s.wr) X (16 * K.L.M.n * K.H) ∧
    Region.Disjoint ⟨X, 16 * K.L.M.n * K.H⟩ ⟨base, size⟩ at row
  obtain hHp : 1 ≤ K.H := Nat.two_pow_pos _
  obtain span : 16 * K.L.M.n * K.H * j + 16 * K.L.M.n * K.H ≤ 8 * (tcombWords K.L.M.n R p tbl).length := by
    rw [total, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hj
  obtain pos : 0 < 16 * K.L.M.n * K.H := Nat.mul_pos (by omega_using [hn]) hHp
  obtain ptr : State.addr (s.syms K.tsym + BitVec.ofNat 32 (16 * K.L.M.n * K.H * j)) = X := by
    have fit := hT.fit
    obtain sn : (s.syms K.tsym).toNat = T.toNat := by rw [← sym, addr_toNat]
    rw [VG.Arm.addr_add (by rw [sn]; omega_using [span, pos, fit, sn]), sym]
  obtain entry := hT.entry hJ hRows hj (show a - 1 < K.H by omega_using [ha, hHp])
    (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hpfit) (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hpfit)
  rw [Nat.mul_comm j (16 * K.L.M.n * K.H)] at entry
  change wordsVal s.mem X (16 * K.L.M.n * (a - 1)) K.L.M.n = (combAt tbl j (a - 1)).1 * R % p ∧
    wordsVal s.mem X (16 * K.L.M.n * (a - 1) + 8 * K.L.M.n) K.L.M.n = (combAt tbl j (a - 1)).2 * R % p at entry
  refine WP.mono (selectRowR_ok K hs hq hzle hza hone hz hn hH ha ga gj ptr
    row.1 row.2.1 row.2.2 er es eh) fun t ⟨x, y, z, keep, unch⟩ => ?_
  exact ⟨by rw [x, entry.1], by rw [y, entry.2], z, keep, unch⟩

/-! ## The signed entry of the row in `r6` -/

/-- `hentry_ok` for the entry of row `j` of a table `F` (the row in `r6`), whose
signed point is `[D]P` (`hE`). -/
theorem hentryR_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl F : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfigR K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr} {B i c j J' : Nat}
    (inp : HCurveInputs K C tbl base T B hb st s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (htF : TableMem s T (tableWords K C F)) (hFl : F.length = J') (hFr : ∀ j < J', (F.getD j []).length = K.H)
    (hj : j < J') (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C F).length⟩ ⟨base, 4096⟩)
    (gj : BitVec.ofNat 32 (16 * K.L.M.n * K.H) * s.gpr .r6 = BitVec.ofNat 32 (16 * K.L.M.n * K.H * j))
    {D : Int} (hE : zmul D P = if hTop B K.w st c i then ptN C (combAt F j (hIdx B K.w st c i))
      else negPt (ptN C (combAt F j (hIdx B K.w st c i)))) :
    WP isa (K.hentryR hb st) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul D P) ∧ tmv C K.L.M.n base t K.Q.z = 1 ∧
      (∀ x ∈ [K.P.x, K.P.y, K.P.z, K.O.x, K.O.y, K.O.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) := by
  unfold TCombCfg.hentryR
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain hfit : C.p ≤ 2 ^ (64 * K.L.M.n) := Nat.le_of_lt h.modulus.m_lt
  have lo := h.layout.low
  obtain hl := lay_nums h.layout.n3 h.layout.n6
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨rx, ry, rz, zlo, nlo⟩ := lo
  obtain qx : K.Q.x = Impl.Weierstrass.Point.qAt K.L.M.n := by simp only [TCombCfg.Q, ptAt, h.qBase]
  have hbE := h.bitsEnd
  obtain hc8 : c < 256 := by have := h.J8; omega_using [hc, this]
  obtain hi10 : i < 1024 := by have := h.st10; omega_using [hi, this]
  refine WP.seq (WP.mono_syms (hdigit_ok K inp.scr h.w2 h.w9 h.encWs hi hc hbE hc8 hi10 gc inp.bits)
    fun u ⟨gu, ku⟩ syu => ?_)
  obtain iu : HCurveInputs K C tbl base T B hb st u :=
    h.keep inp hd ku.keep (by decide) (by rw [ku.mem]; exact Unch.refl _ _ _) syu
  obtain hidx := hIdx_lt B K.w st c i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  refine WP.seq (WP.mono_syms (selectTableR_ok K (a := hIdx B K.w st c i + 1) iu.scr
    (by simp only [TCombCfg.Q, ptAt, h.qBase]; omega_using [hl]) (by omega_using [hl, zlo])
    (.inl (by rw [qx]; exact Nat.le_trans zlo (oAt_le_qAt _))) (Nat.lt_of_lt_of_le h.one_lt hfit) iu.zero
    (by have := h.layout.n3; omega_using [this]) h.halfBound (by omega_using [hidx, hHd]) gu
    (by rw [ku.keep.gpr .r6 (by decide)]; exact gj)
    ⟨htF.fit, by rw [ku.keep.rd, ku.keep.wr]; exact htF.readable, by rw [ku.mem]; exact htF.words⟩ iu.symbol
    hFl hFr hj hp hfit hdF
    h.encRow h.encEntry h.encH) fun v ⟨xv, yv, zv, kv, ov⟩ syv => ?_)
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at xv yv zv
  obtain ouv := ov.unch.cover (h.layout.q_cover h.qBase)
  obtain iv : HCurveInputs K C tbl base T B hb st v := h.keep iu hd kv (by decide) ouv syv
  obtain ylt : wordsVal v.mem base K.Q.y K.L.M.n < C.p := by rw [yv]; exact Nat.mod_lt _ hp
  obtain oldR : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z],
      wordsVal v.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    obtain lowx := h.layout.low x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp)
    rw [ov.wordsVal (.inl (by rw [qx]; exact Nat.le_trans lowx (oAt_le_qAt _)))
      (by have := inp.scr.nowrap; omega_using [hl, lowx]), ku.mem]
  obtain hbL := h.loopApart
  obtain mask : ∀ a, Rest VG.Proof.Weierstrass.Arm.Mont.callClob v a →
      Unch base [(K.neg, 8 * K.L.M.n), (VG.Impl.Weierstrass.Arm.Mont.own K.L.M.n, 64 * K.L.M.n)] v.mem a.mem →
      WP isa (.block (K.hsignMask hb st)) a fun b =>
        b.gpr .r10 = (if hTop B K.w st c i = true then 0 else BitVec.allOnes 32) ∧ RegOnly [.r4, .r10] a b := by
    intro a keep mem
    refine hsignMask_ok K (iv.scr.of_rest keep (by decide)) (by have := h.w2; omega_using [this]) h.encWs hi hc
      hbE hc8 hi10 (by rw [keep.gpr .r11 (by decide), kv.gpr .r11 (by decide), ku.keep.gpr .r11 (by decide), gc])
      fun q hq => ?_
    obtain mem' := mem.cover h.layout.sub_cover
    obtain ap : ∀ w ∈ loopWrites K, hb + q + 1 ≤ w.1 ∨ w.1 + w.2 ≤ hb + q := fun w hw =>
      (hbL w hw).elim (fun e => .inl (by omega_using [e, hq])) (fun e => .inr (by omega_using [e]))
    rw [mem'.byte ap (by omega_using [hbE, hq]), iv.bits q hq]
  refine WP.mono (negate_ok K (hTop B K.w st c i = true) h.layout h.qBase iv.scr iv.far
    h.fieldM h.fieldK h.modulus iv.zero ylt mask) fun t ⟨kt, ot, rt, xt, yt, zt, pt⟩ => ?_
  obtain ku' : Rest VG.Proof.Weierstrass.Arm.Mont.callClob s u := ku.keep.mono (by
    simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob])
  obtain kv' : Rest VG.Proof.Weierstrass.Arm.Mont.callClob u v := kv.mono (by
    simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob])
  refine ⟨ku'.trans (kv'.trans kt), ?_, fun x hx => (rt x hx).trans (oldR x hx), ?_, ?_, ?_, ?_⟩
  · have ou : Unch base (loopWrites K) s.mem u.mem := by rw [ku.mem]; exact Unch.refl _ _ _
    exact (ou.trans (ouv.trans ot)).cover fun w hw => ⟨w, by
      simpa only [List.mem_append, or_self] using hw, Nat.le_refl _, Nat.le_refl _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [xt, yt, zt, xv, zv]
    refine ⟨Nat.mod_lt _ hp, ?_, h.one_lt⟩
    split
    · exact ylt
    · exact Nat.mod_lt _ hp
  · obtain hR : Rep C (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.x K.L.M.n))
        (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.y K.L.M.n))
        (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.z K.L.M.n))
        (ptN C (combAt F j (hIdx B K.w st c i))) := by
      rw [xv, yv, zv, toM_mont h.unit, toM_mont h.unit, h.one]
      exact rep_affine' hC _ _
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [xt, yt, zt, hE]
    cases ht : hTop B K.w st c i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [toM_negY ylt]
      exact Rep.negY hR
    · simp only [↓reduceIte]
      exact hR
  · show toM _ _ _ = 1
    rw [zt, zv, h.one]
  · intro x hx
    obtain px : x + 8 * K.L.M.n ≤ K.Q.x := by
      rw [qx]
      simp only [TCombCfg.P, TCombCfg.O, ptAt, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [Impl.Weierstrass.Point.elemBytes] at hl
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp only [Impl.Weierstrass.Point.elemBytes]) <;>
        omega_using [hl]
    rw [pt x hx, ov.wordsVal (.inl px) (by have := inp.scr.nowrap; omega_using [hl, px, qx]), ku.mem]

/-- `hentryF_ok` for the entry of row `j` of a table `F` (the row in `r6`), whose
signed point is `[D]P` (`hE`). -/
theorem hentryFR_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl F : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : HConfigI K C P tbl st hb bAt) (hC : Law C) {s : State} {base T : Addr} {B i c j J' : Nat}
    (inp : HCurveInputsI K C tbl base T B hb st bAt s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (htF : TableMem s T (tableWords K C F)) (hFl : F.length = J') (hFr : ∀ j < J', (F.getD j []).length = K.H)
    (hj : j < J') (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C F).length⟩ ⟨base, 4096⟩)
    (gj : BitVec.ofNat 32 (16 * K.L.M.n * K.H) * s.gpr .r6 = BitVec.ofNat 32 (16 * K.L.M.n * K.H * j))
    {D : Int} (hE : zmul D P = if hTop B K.w st c i then ptN C (combAt F j (hIdx B K.w st c i))
      else negPt (ptN C (combAt F j (hIdx B K.w st c i)))) :
    WP isa (K.hentryFR hb st) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (ladWx K.L (own K.L.M.n)) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul D P) ∧ tmv C K.L.M.n base t K.Q.z = 1 := by
  unfold TCombCfg.hentryFR
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain hfit : C.p ≤ 2 ^ (64 * K.L.M.n) := Nat.le_of_lt h.modulus.m_lt
  obtain ⟨lo, hqy, hqz, qap, -, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo qap
  obtain ⟨rx, ry, rz, qx, qy, qz, ng, zr, -, -⟩ := lo
  obtain ⟨qrx, qry, qrz, qzr, -⟩ := qap
  have hown := h.layout.wk.le
  have nowrap := inp.scr.nowrap
  have hlo := h.bitsLow
  have hbE := h.bitsEnd
  obtain hc8 : c < 256 := by have := h.J8; omega_using [hc, this]
  obtain hi10 : i < 1024 := by have := h.st10; omega_using [hi, this]
  refine WP.seq (WP.mono_syms (hdigitF_ok K inp.scr inp.far h.w2 h.w9 h.encWs hi hc hlo hbE hc8 hi10 gc
    inp.bits) fun u ⟨gu, ku⟩ syu => ?_)
  obtain iu : HCurveInputsI K C tbl base T B hb st bAt u :=
    h.keep inp hd ku.keep (by decide) (by rw [ku.mem]; exact Unch.refl _ _ _) syu
  obtain hidx := hIdx_lt B K.w st c i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  refine WP.seq (WP.mono_syms (selectTableR_ok K (a := hIdx B K.w st c i + 1) iu.scr
    (by omega_using [hqz, qz, hown]) (by omega_using [zr, hown]) qzr
    (Nat.lt_of_lt_of_le h.one_lt hfit) iu.zero
    (by have := h.modulus.n3; omega_using [this]) h.halfBound (by omega_using [hidx, hHd]) gu
    (by rw [ku.keep.gpr .r6 (by decide)]; exact gj)
    ⟨htF.fit, by rw [ku.keep.rd, ku.keep.wr]; exact htF.readable, by rw [ku.mem]; exact htF.words⟩ iu.symbol
    hFl hFr hj hp hfit hdF h.encRow h.encEntry h.encH) fun v ⟨xv, yv, zv, kv, ov⟩ syv => ?_)
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at xv yv zv
  obtain ouv : Unch base (ladWx K.L (own K.L.M.n)) u.mem v.mem :=
    (unch_three ov.unch).cover fun w hw => h.layout.entry_cover w (List.mem_append_right _ hw)
  obtain iv : HCurveInputsI K C tbl base T B hb st bAt v := h.keep iu hd kv (by decide) ouv syv
  obtain ylt : wordsVal v.mem base K.Q.y K.L.M.n < C.p := by rw [yv]; exact Nat.mod_lt _ hp
  obtain oldR : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z],
      wordsVal v.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain lowx : x + 8 * K.L.M.n ≤ own K.L.M.n := by rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    obtain qx' : x + 8 * K.L.M.n ≤ K.Q.x ∨ K.Q.x + 24 * K.L.M.n ≤ x := by
      rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    rw [ov.wordsVal qx' (by omega_using [lowx, hown]), ku.mem]
  obtain mask : ∀ a, Rest VG.Proof.Weierstrass.Arm.Mont.callClob v a →
      Unch base [(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] v.mem a.mem →
      WP isa (.block (K.hsignMaskF hb st)) a fun b =>
        b.gpr .r10 = (if hTop B K.w st c i = true then 0 else BitVec.allOnes 32) ∧ RegOnly [.r4, .r10] a b := by
    intro a keep mem
    refine hsignMaskF_ok K (iv.scr.of_rest keep (by decide)) (iv.far.of_rest keep)
      (by have := h.w2; omega_using [this]) h.encWs hi hc hlo hbE hc8 hi10
      (by rw [keep.gpr .r11 (by decide), kv.gpr .r11 (by decide), ku.keep.gpr .r11 (by decide), gc])
      fun q hq => ?_
    rw [mem.byte (fun w hw => .inr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> (dsimp only; omega_using [ng, hown, hlo])))
      (by omega_using [hq, hbE]), iv.bits q hq]
  refine WP.mono (negateI_ok K (hTop B K.w st c i = true) h.layout iv.scr iv.far
    h.fieldM h.fieldK h.modulus iv.zero ylt mask) fun t ⟨kt, ot, rt, xt, yt, zt⟩ => ?_
  obtain ku' : Rest VG.Proof.Weierstrass.Arm.Mont.callClob s u := ku.keep.mono (by
    simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob])
  obtain kv' : Rest VG.Proof.Weierstrass.Arm.Mont.callClob u v := kv.mono (by
    simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob])
  refine ⟨ku'.trans (kv'.trans kt), ?_, fun x hx => (rt x hx).trans (oldR x hx), ?_, ?_, ?_⟩
  · have ou : Unch base (ladWx K.L (own K.L.M.n)) s.mem u.mem := by rw [ku.mem]; exact Unch.refl _ _ _
    exact (ou.trans (ouv.trans (ot.cover fun w hw => h.layout.entry_cover w
      (List.mem_append_left _ hw)))).cover fun w hw => ⟨w, by
        simpa only [List.mem_append, or_self] using hw, Nat.le_refl _, Nat.le_refl _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [xt, yt, zt, xv, zv]
    refine ⟨Nat.mod_lt _ hp, ?_, h.one_lt⟩
    split
    · exact ylt
    · exact Nat.mod_lt _ hp
  · obtain hR : Rep C (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.x K.L.M.n))
        (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.y K.L.M.n))
        (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.z K.L.M.n))
        (ptN C (combAt F j (hIdx B K.w st c i))) := by
      rw [xv, yv, zv, toM_mont h.unit, toM_mont h.unit, h.one]
      exact rep_affine' hC _ _
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [xt, yt, zt, hE]
    cases ht : hTop B K.w st c i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [toM_negY ylt]
      exact Rep.negY hR
    · simp only [↓reduceIte]
      exact hR
  · show toM _ _ _ = _
    rw [zt, zv]
    exact h.one

/-! ## The row -/

/-- The row's offset in a table of rows of `m` bytes. -/
theorem row_mul (m j : Nat) : BitVec.ofNat 32 m * BitVec.ofNat 32 j = BitVec.ofNat 32 (m * j) := by
  rw [← BitVec.ofNat_mul]

end VG.Proof.Weierstrass.Arm.TCombC
