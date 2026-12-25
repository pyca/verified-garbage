module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52W9.Pass
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52W9.Start
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Code
public import VerifiedGarbage.Proof.X448.X86_64.Basic
public import VerifiedGarbage.Impl.X448.X86_64
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.X448.X86_64.Chain
import Mathlib.Data.Int.ModEq
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# The P-521 IFMA inversion on x86-64: the finish

The last update, its limbs to the staging area, `d`'s limbs to nine words, negated if `f = -1`,
`32 m` added, one reduction by `2^19`, the conditional subtraction, and the registers restored.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52W9

open VG VG.X86_64
open VG.Impl.Weierstrass.X86_64.Inv52 (Cfg fr wsm BIASC X0 K60 CSAVE)
open VG.Impl.Weierstrass.X86_64.Inv52W9 (FRAME STG SAV WD xr updStart updLimb dl W9 w RR rr stg wdc ngA ngB
  rdA rows shl9 csS csB csC endc finish)
open VG.Proof.Weierstrass.X86_64.Inv52 (UIn PIn div19 FrameOk sl ea_fr sl_write sl_write_self sl_write_self256 GKeep VOut
  restM restM_setReg restM_setFlags restM_arithFlags restM_setMem restM_wr or_disj or_disj' shl_toNat shr_toNat
  cbit cbit_toNat xor_toNat mrow_ok of_setReg' of_setFlags' of_arithFlags' imul_low ofNat_lo wrs lv wrs_outside
  wrs_val qword_sl wsa wd ea_wsm sx_fb rrow val6)
open VG.Proof.Bignum.X86_64.Ifma (qv)

/-! ## The frame -/

theorem store64_fw {s : State} (h : FrameW s) {o : Nat} (hk : o + 8 ≤ FRAME) (v : BitVec 64) :
    s.store64 (s.ea (fr o)) v = some { s with mem := s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 o) v } := by
  rw [ea_fr]; simp only [State.store64, fw_wr h hk, ite_true]

theorem store256_fw {s : State} (h : FrameW s) {o : Nat} (hk : o + 32 ≤ FRAME) (v : BitVec 256) :
    s.store256 (s.ea (fr o)) v = some { s with mem := s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 o) v } := by
  rw [ea_fr]; simp only [State.store256, fw_wr h hk, ite_true]

theorem VOut.frameW {s t : State} (h : VOut s t) (hF : FrameW s) : FrameW t := by
  unfold FrameW; rw [h.2.2.2.1, h.1]; exact hF

theorem WS.of {C : Cfg} {s t : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hg : t.gpr .rdi = s.gpr .rdi)
    (hw : t.wr = s.wr) : WS C t base Z := ⟨hg ▸ hs.rdi, hw ▸ hs.wr, hs.nowrap, hs.fbZ⟩

/-- A store to the frame writes only the working area. -/
theorem frame_wr (sp : Addr) {o : Nat} (ho : o + 8 ≤ FRAME) (m : Mem) (v : BitVec 64) :
    Frame [(⟨sp, FRAME⟩ : Region)] m (m.writeW (sp + BitVec.ofNat 64 o) v) :=
  fun _ hx => fr_byte hx v (by simp only [FRAME] at ho ⊢; omega) m

/-! ## The last update and its limbs stored -/

theorem FrameW.covers {s : State} (h : FrameW s) : Covers [areaW s] s.wr := by
  obtain ⟨r, hr, hc, -⟩ := h
  exact Covers.one ⟨r, hr, hc⟩

theorem fupd_eq : updStart ++ (List.range 11).flatMap updLimb =
    (List.range 11).flatMap fun k => if k = 0 then updStart ++ updLimb 0 else updLimb k := by
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons]
  simp only [List.flatMap_map, ↓reduceIte, Nat.succ_ne_zero, List.append_assoc]

theorem VOut.rfl' (s : State) : VOut s s := ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩

theorem vpiece_eq {k : Nat} (hk : k < 11) : vpiece k = if k = 0 then updStart ++ updLimb 0 else updLimb k := by
  rcases k with _ | j
  · rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero j)), vpiece, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_map, List.getElem?_range (by omega : j < 10)]
    rfl

/-- The last update: its limbs in the lanes' registers. -/
theorem fupd_ok (U : UIn) {s : State} (hF : FrameW s) (hB : Base U s) (hP : Prog U 0 s) :
    WP isa (.block (updStart ++ (List.range 11).flatMap updLimb)) s fun s' =>
      Base U s' ∧ Prog U 11 s' ∧ VOut s s' := by
  rw [fupd_eq]
  have H := wp_range_flatMap (M := isa) (f := fun k => if k = 0 then updStart ++ updLimb 0 else updLimb k)
    (N := 11) (fun k t => Base U t ∧ Prog U k t ∧ VOut s t) ?_ 11 (Nat.le_refl _) s ⟨hB, hP, VOut.rfl' s⟩
  · exact H
  intro k t hk h
  obtain ⟨b, p, v⟩ := h
  rw [← vpiece_eq hk]
  exact (piece_ok U hk (VOut.frameW v hF).ok b p).mono fun t' ⟨b', p', v'⟩ => ⟨b', p', v.trans v'⟩

theorem stg_ok {s : State} (hF : FrameW s) : ∀ n, n ≤ 11 →
    WP isa (.block ((List.range n).map fun j => .evStore (fr (STG + 32 * j)) (xr j))) s fun t =>
      t.gpr = s.gpr ∧ t.kreg = s.kreg ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ (∀ r, t.vy r = s.vy r) ∧
      (∀ j, j < n → sl t.mem (t.gpr .rdi) (STG + 32 * j) 256 = s.vy (xr j)) ∧
      ∀ o m, m % 8 = 0 → o + m / 8 < 2 ^ 62 → (o + m / 8 ≤ STG ∨ STG + 32 * n ≤ o) →
        sl t.mem (t.gpr .rdi) o m = sl s.mem (s.gpr .rdi) o m
  | 0, _ => WP.block_nil ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ => rfl⟩
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine (stg_ok hF n (by omega)).mono fun t ⟨g, k, r, wr, v, hs, ho⟩ => ?_
    have hFt : FrameW t := by unfold FrameW; rw [wr, g]; exact hF
    have e := store256_fw hFt (o := STG + 32 * n) (by simp only [STG, FRAME]; omega) (t.vy (xr n))
    refine VG.X86_64.Steps.WP.cons e (WP.block_nil ?_)
    refine ⟨g, k, r, wr, v, fun j hj => ?_, fun o m hm hl hlo => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · show sl (t.mem.writeW _ _) (t.gpr .rdi) _ 256 = _
        rw [sl_write _ _ _ (by decide) (by simp only [STG]; omega) (by simp only [STG]; omega) (Or.inl (by omega))]
        exact hs j h
      · show sl (t.mem.writeW _ _) (t.gpr .rdi) _ 256 = _
        rw [sl_write_self256, v]
    · show sl (t.mem.writeW _ _) (t.gpr .rdi) _ _ = _
      rw [sl_write _ _ _ hm (by omega) (by simp only [STG]; omega) (by omega)]
      exact ho o m hm hl (by omega)

/-- The last update and its limbs stored, writing only the working area. -/
theorem fs_ok (U : UIn) {s : State} (hF : FrameW s) (hB : Base U s) (hP : Prog U 0 s) :
    WP isa (.block ((updStart ++ (List.range 11).flatMap updLimb) ++ stg)) s fun t =>
      t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ Frame [areaW s] s.mem t.mem ∧
      (∀ j, j < 11 → ∀ k, k < 4 → sl t.mem (s.gpr .rdi) (STG + 32 * j + 8 * k) 64 = U.outW11 j k) ∧
      ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (o + n / 8 ≤ X0 ∨ X0 + 96 ≤ o) → (o + n / 8 ≤ STG ∨ STG + 352 ≤ o) →
        sl t.mem (s.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n := by
  have hF' : FrameW (s.withRegions (s.rd ++ s.wr) [areaW s]) :=
    ⟨areaW s, List.mem_singleton_self _, by simp only [Region.Contains, State.withRegions_gpr, areaW,
      BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, Nat.le_refl], by simp only [areaW, FRAME]; omega⟩
  have hB' : Base U (s.withRegions (s.rd ++ s.wr) [areaW s]) := hB.of (fun _ => rfl) rfl rfl fun _ _ _ => rfl
  have hP' : Prog U 0 (s.withRegions (s.rd ++ s.wr) [areaW s]) := hP.of (fun _ => rfl) fun _ _ _ => rfl
  have inner : WP isa (.block ((updStart ++ (List.range 11).flatMap updLimb) ++ stg))
      (s.withRegions (s.rd ++ s.wr) [areaW s]) fun t =>
      t.gpr = s.gpr ∧ (∀ j, j < 11 → ∀ k, k < 4 → sl t.mem (s.gpr .rdi) (STG + 32 * j + 8 * k) 64 = U.outW11 j k) ∧
      ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (o + n / 8 ≤ X0 ∨ X0 + 96 ≤ o) →
        (o + n / 8 ≤ STG ∨ STG + 352 ≤ o) → sl t.mem (s.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n := by
    rw [WP.block_append_iff]
    refine (fupd_ok U hF' hB' hP').mono fun t1 ⟨_, p1, v1⟩ => ?_
    refine (stg_ok (VOut.frameW v1 hF') 11 (by decide)).mono fun t ⟨g, _, _, _, hv, hs, hm⟩ => ?_
    have gt : t.gpr = s.gpr := by rw [g, v1.1]; rfl
    refine ⟨gt, fun j hj k hk => ?_, fun o n a b c d => ?_⟩
    · have e := hs j hj
      rw [gt] at e
      rw [← qword_sl _ _ _ hk, e, ← (p1 k hk).2.2.2.1 j hj]
      rfl
    · have e := hm o n a b (by simp only [STG] at d ⊢; omega)
      rw [gt, v1.1] at e
      rw [e]
      have e2 := v1.2.2.2.2 o n a b c
      rw [v1.1] at e2
      exact e2
  refine regionModel.wp_narrow (r := s.rd ++ s.wr) (w := [areaW s]) inner
    (Covers.append_left (Covers.refl _) (Covers.right hF.covers)) hF.covers rfl (.inl rfl)
    fun t s' _ hr hw hf ⟨hg, hj, hm⟩ => ⟨hg, hr, hw, hf, hj, hm⟩

/-! ## `d`'s limbs to nine words -/

/-- `d`'s nine words from its limbs, the top limb less its bias. -/
def WV9 (L : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => L 0 ||| L 1 <<< 52
  | 1 => L 1 >>> 12 ||| L 2 <<< 40
  | 2 => L 2 >>> 24 ||| L 3 <<< 28
  | 3 => L 3 >>> 36 ||| L 4 <<< 16
  | 4 => (L 4 >>> 48 ||| L 5 <<< 4) ||| L 6 <<< 56
  | 5 => L 6 >>> 8 ||| L 7 <<< 44
  | 6 => L 7 >>> 20 ||| L 8 <<< 32
  | 7 => L 8 >>> 32 ||| L 9 <<< 20
  | _ => L 9 >>> 44 ||| (L 10 - 0x8000000000000) <<< 8

theorem wdc_ok {s : State} (hF : FrameW s) {L : Nat → BitVec 64}
    (hL : ∀ j, j < 11 → sl s.mem (s.gpr .rdi) (STG + 32 * j + 16) 64 = L j)
    (hb : sl s.mem (s.gpr .rdi) BIASC 64 = 0x8000000000000) :
    WP isa (.block wdc) s fun t => (∀ i, i < 9 → t.gpr (w i) = WV9 L i) ∧
      GKeep [.rax, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15, .rbx] s t ∧ restM t = restM s ∧
      t.mem = s.mem := by
  have q0 := fw_rw hF (o := STG + 32 * 0 + 16) (k := 8) (by decide)
  have q1 := fw_rw hF (o := STG + 32 * 1 + 16) (k := 8) (by decide)
  have q2 := fw_rw hF (o := STG + 32 * 2 + 16) (k := 8) (by decide)
  have q3 := fw_rw hF (o := STG + 32 * 3 + 16) (k := 8) (by decide)
  have q4 := fw_rw hF (o := STG + 32 * 4 + 16) (k := 8) (by decide)
  have q5 := fw_rw hF (o := STG + 32 * 5 + 16) (k := 8) (by decide)
  have q6 := fw_rw hF (o := STG + 32 * 6 + 16) (k := 8) (by decide)
  have q7 := fw_rw hF (o := STG + 32 * 7 + 16) (k := 8) (by decide)
  have q8 := fw_rw hF (o := STG + 32 * 8 + 16) (k := 8) (by decide)
  have q9 := fw_rw hF (o := STG + 32 * 9 + 16) (k := 8) (by decide)
  have q10 := fw_rw hF (o := STG + 32 * 10 + 16) (k := 8) (by decide)
  have qb := fw_rw hF (o := BIASC) (k := 8) (by decide)
  have e0 := hL 0 (by decide)
  have e1 := hL 1 (by decide)
  have e2 := hL 2 (by decide)
  have e3 := hL 3 (by decide)
  have e4 := hL 4 (by decide)
  have e5 := hL 5 (by decide)
  have e6 := hL 6 (by decide)
  have e7 := hL 7 (by decide)
  have e8 := hL 8 (by decide)
  have e9 := hL 9 (by decide)
  have e10 := hL 10 (by decide)
  simp only [sl] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 hb
  irun [wdc, dl, State.load64, ea_fr, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, qb, e0, e1, e2, e3, e4, e5, e6, e7,
    e8, e9, e10, hb]
  refine ⟨fun i hi => ?_, fun r hr => ?_, ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · set_option linter.unusedSimpArgs false in
      simp only [w, W9, List.getD_cons_zero, List.getD_cons_succ, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
        RegUpd.gpr_setFlags, reduceCtorEq, ↓reduceIte, WV9]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, h0, h1, h2, h3, h4, h5, h6, h7, h8,
      h9, h10, ↓reduceIte]
  · simp only [restM_setReg, restM_arithFlags, restM_setFlags]

/-- A word of two limbs: `a >>> k ||| b <<< (52 - k)`. -/
theorem w2_toNat (a b : BitVec 64) (k : Nat) (hk : k < 52) (ha : a.toNat < 2 ^ 52) :
    (a >>> k ||| b <<< (52 - k)).toNat = a.toNat / 2 ^ k + b.toNat * 2 ^ (52 - k) % 2 ^ 64 := by
  have h1 : (a >>> k).toNat < 2 ^ (52 - k) := by
    rw [shr_toNat]; exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]; exact ha)
  rw [or_disj' _ _ (52 - k) h1 (by
    rw [shl_toNat]
    exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (by omega))).mpr (Dvd.intro_left _ rfl)), shl_toNat, shr_toNat]
  omega

theorem WV9_val (L : Nat → BitVec 64) (hL : ∀ j, j < 11 → (L j).toNat < 2 ^ 52) :
    (val9 fun i => (WV9 L i).toNat : Int) % (2 ^ 64) ^ 9 = V11 L % (2 ^ 64) ^ 9 := by
  have l0 := hL 0 (by decide); have l1 := hL 1 (by decide); have l2 := hL 2 (by decide)
  have l3 := hL 3 (by decide); have l4 := hL 4 (by decide); have l5 := hL 5 (by decide)
  have l6 := hL 6 (by decide); have l7 := hL 7 (by decide); have l8 := hL 8 (by decide)
  have l9 := hL 9 (by decide); have l10 := hL 10 (by decide)
  have w0 : (WV9 L 0).toNat = (L 0).toNat + (L 1).toNat * 2 ^ 52 % 2 ^ 64 := by
    show (L 0 ||| L 1 <<< 52).toNat = _
    rw [or_disj' _ _ 52 l0 (by rw [shl_toNat]; exact ⟨(L 1).toNat % 2 ^ 12, by omega⟩), shl_toNat]
    omega
  have w1 : (WV9 L 1).toNat = (L 1).toNat / 2 ^ 12 + (L 2).toNat * 2 ^ 40 % 2 ^ 64 :=
    w2_toNat (L 1) (L 2) 12 (by decide) l1
  have w2 : (WV9 L 2).toNat = (L 2).toNat / 2 ^ 24 + (L 3).toNat * 2 ^ 28 % 2 ^ 64 :=
    w2_toNat (L 2) (L 3) 24 (by decide) l2
  have w3 : (WV9 L 3).toNat = (L 3).toNat / 2 ^ 36 + (L 4).toNat * 2 ^ 16 % 2 ^ 64 :=
    w2_toNat (L 3) (L 4) 36 (by decide) l3
  have w4 : (WV9 L 4).toNat = (L 4).toNat / 2 ^ 48 + (L 5).toNat * 2 ^ 4 + (L 6).toNat * 2 ^ 56 % 2 ^ 64 := by
    show ((L 4 >>> 48 ||| L 5 <<< 4) ||| L 6 <<< 56).toNat = _
    have i : (L 4 >>> 48 ||| L 5 <<< 4).toNat = (L 4).toNat / 2 ^ 48 + (L 5).toNat * 2 ^ 4 := by
      rw [w2_toNat (L 4) (L 5) 48 (by decide) l4]; omega
    rw [or_disj' _ _ 56 (by rw [i]; omega) (by rw [shl_toNat]; exact ⟨(L 6).toNat % 2 ^ 8, by omega⟩), i, shl_toNat]
    omega
  have w5 : (WV9 L 5).toNat = (L 6).toNat / 2 ^ 8 + (L 7).toNat * 2 ^ 44 % 2 ^ 64 :=
    w2_toNat (L 6) (L 7) 8 (by decide) l6
  have w6 : (WV9 L 6).toNat = (L 7).toNat / 2 ^ 20 + (L 8).toNat * 2 ^ 32 % 2 ^ 64 :=
    w2_toNat (L 7) (L 8) 20 (by decide) l7
  have w7 : (WV9 L 7).toNat = (L 8).toNat / 2 ^ 32 + (L 9).toNat * 2 ^ 20 % 2 ^ 64 :=
    w2_toNat (L 8) (L 9) 32 (by decide) l8
  have t10 : (L 10 - 0x8000000000000).toNat = ((L 10).toNat + 2 ^ 64 - 2 ^ 51) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, show (0x8000000000000 : BitVec 64).toNat = 2 ^ 51 from rfl]; omega
  have w8 : (WV9 L 8).toNat = (L 9).toNat / 2 ^ 44 + (L 10 - 0x8000000000000).toNat * 2 ^ 8 % 2 ^ 64 :=
    w2_toNat (L 9) (L 10 - 0x8000000000000) 44 (by decide) l9
  rw [t10] at w8
  unfold val9 V11 val11
  push_cast
  rw [w0, w1, w2, w3, w4, w5, w6, w7, w8]
  push_cast
  omega

/-! ## Negated if `f = -1` -/

theorem ngA_eq : ngA =
    [.mov .rcx (.mem (fr STG)), .shift32 .shr .rcx 1, .alu32 .and .rcx (.imm 1), .mov .rdx (.reg .rcx), .neg .rdx,
      .alu .xor .r8 (.reg .rdx), .alu .xor .r9 (.reg .rdx), .alu .xor .r10 (.reg .rdx), .alu .xor .r11 (.reg .rdx),
      .alu .xor .r12 (.reg .rdx), .alu .xor .r13 (.reg .rdx), .alu .xor .r14 (.reg .rdx), .alu .xor .r15 (.reg .rdx),
      .alu .xor .rbx (.reg .rdx)] := rfl

theorem ngA_ok {s : State} (hF : FrameW s) {F0 : BitVec 64} (hf : sl s.mem (s.gpr .rdi) STG 64 = F0) :
    WP isa (.block ngA) s fun t => t.gpr .rcx = cbit F0 ∧ (∀ i, i < 9 → t.gpr (w i) = s.gpr (w i) ^^^ (0 - cbit F0)) ∧
      GKeep [.rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15, .rbx] s t ∧ restM t = restM s ∧
      t.mem = s.mem := by
  have q := fw_rw hF (o := STG) (k := 8) (by decide)
  simp only [sl] at hf
  rw [ngA_eq]
  irun [State.load64, ea_fr, q, hf, execShift32, execAlu32, execNeg, readSrc32]
  refine ⟨rfl, fun i hi => ?_, fun r hr => ?_, ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · set_option linter.unusedSimpArgs false in
      simp only [w, W9, List.getD_cons_zero, List.getD_cons_succ, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
        RegUpd.gpr_setFlags, reduceCtorEq, ↓reduceIte, cbit]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hr
    set_option linter.unusedSimpArgs false in
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, State.setReg32, h0, h1, h2, h3, h4,
      h5, h6, h7, h8, h9, h10, ↓reduceIte]
  · set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags, State.setReg32]

/-- The nine words of `r8`–`r15`, `rbx`. -/
def W9v (s : State) : Nat := val9 fun i => (s.gpr (w i)).toNat

theorem rv_W9 (s : State) : VG.Proof.X448.X86_64.rv s W9 = W9v s := by
  simp only [VG.Proof.X448.X86_64.rv, W9v, val9, w, W9, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero,
    Nat.add_zero]

theorem W9v_lt (s : State) : W9v s < (2 ^ 64) ^ 9 := by
  have := (s.gpr .r8).isLt; have := (s.gpr .r9).isLt; have := (s.gpr .r10).isLt; have := (s.gpr .r11).isLt
  have := (s.gpr .r12).isLt; have := (s.gpr .r13).isLt; have := (s.gpr .r14).isLt; have := (s.gpr .r15).isLt
  have := (s.gpr .rbx).isLt
  simp only [W9v, val9, w, W9, List.getD_cons_zero, List.getD_cons_succ]
  omega

theorem stable_imm0 (X : List Reg) (s : State) : VG.Proof.X448.X86_64.Stable X s (.imm 0) 0 :=
  fun _ _ _ _ _ => rfl

theorem ngB_eq : ngB = VG.Impl.X448.X86_64.chain .add .adc W9
    [.reg .rcx, .imm 0, .imm 0, .imm 0, .imm 0, .imm 0, .imm 0, .imm 0, .imm 0] := rfl

theorem ngB_ok {s : State} {c : BitVec 64} (hc : s.gpr .rcx = c) :
    WP isa (.block ngB) s fun t => (W9v t : Int) % (2 ^ 64) ^ 9 = (W9v s + c.toNat) % (2 ^ 64) ^ 9 ∧
      GKeep W9 s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have A : WP isa (.block ngB) s fun t => restM t = restM s := by
    rw [show ngB = [.alu .add .r8 (.reg .rcx), .alu .adc .r9 (.imm 0), .alu .adc .r10 (.imm 0),
      .alu .adc .r11 (.imm 0), .alu .adc .r12 (.imm 0), .alu .adc .r13 (.imm 0), .alu .adc .r14 (.imm 0),
      .alu .adc .r15 (.imm 0), .alu .adc .rbx (.imm 0)] from rfl]
    irun [RegUpd.cf_setReg, RegUpd.cf_arithFlags]
    set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags]
  rw [ngB_eq] at A ⊢
  refine (WP.and (VG.Proof.X448.X86_64.add_chain_ok W9 s .r8
    [.r9, .r10, .r11, .r12, .r13, .r14, .r15, .rbx] (.reg .rcx) [.imm 0, .imm 0, .imm 0, .imm 0, .imm 0, .imm 0, .imm 0,
      .imm 0] c [0, 0, 0, 0, 0, 0, 0, 0] (fun _ h => h) (by decide) rfl
    (fun t hg _ _ _ => by simp only [readSrc]; rw [hg .rcx (by decide), hc])
    (.cons (stable_imm0 _ _) (.cons (stable_imm0 _ _) (.cons (stable_imm0 _ _) (.cons (stable_imm0 _ _)
      (.cons (stable_imm0 _ _) (.cons (stable_imm0 _ _) (.cons (stable_imm0 _ _) (.cons (stable_imm0 _ _)
        .nil))))))))) A).mono fun t ⟨⟨c', _, hv, hk⟩, hr⟩ => ?_
  rw [show (Reg.r8 :: [Reg.r9, .r10, .r11, .r12, .r13, .r14, .r15, .rbx]) = W9 from rfl, rv_W9, rv_W9,
    Nat.pow_mul, show W9.length = 9 from rfl] at hv
  refine ⟨?_, hk.1, hr, hk.2.1⟩
  simp only [VG.Proof.X448.X86_64.wv, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hv
  have hv' : (W9v t : Int) + (2 ^ 64) ^ 9 * c'.toNat = W9v s + c.toNat := by exact_mod_cast hv
  rw [← hv', Int.add_mul_emod_self_left]

/-- The words negated modulo `2^576` if `f = -1` (bit 1 of `f`'s low limb). -/
theorem ngc_ok {s : State} (hF : FrameW s) {F0 : BitVec 64} (hf : sl s.mem (s.gpr .rdi) STG 64 = F0) :
    WP isa (.block (ngA ++ ngB)) s fun t =>
      (W9v t : Int) % (2 ^ 64) ^ 9 = (if F0.toNat / 2 % 2 = 1 then -(W9v s : Int) else W9v s) % (2 ^ 64) ^ 9 ∧
      GKeep [.rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15, .rbx] s t ∧ restM t = restM s ∧
      t.mem = s.mem := by
  rw [WP.block_append_iff]
  refine (ngA_ok hF hf).mono fun t1 ⟨c1, x1, g1, r1, m1⟩ => ?_
  refine (ngB_ok c1).mono fun t ⟨v, g, r, m⟩ => ⟨?_, fun x hx => ?_, r.trans r1, m.trans m1⟩
  · rw [v]
    have hc := cbit_toNat F0
    have hlt : (cbit F0).toNat < 2 := by omega
    have e : ∀ i, i < 9 → (t1.gpr (w i)).toNat =
        if (cbit F0).toNat = 1 then 2 ^ 64 - 1 - (s.gpr (w i)).toNat else (s.gpr (w i)).toNat := fun i hi => by
      rw [x1 i hi, xor_toNat _ _ hlt]
    have b0 := (s.gpr (w 0)).isLt; have b1 := (s.gpr (w 1)).isLt; have b2 := (s.gpr (w 2)).isLt
    have b3 := (s.gpr (w 3)).isLt; have b4 := (s.gpr (w 4)).isLt; have b5 := (s.gpr (w 5)).isLt
    have b6 := (s.gpr (w 6)).isLt; have b7 := (s.gpr (w 7)).isLt; have b8 := (s.gpr (w 8)).isLt
    simp only [W9v, val9]
    rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide),
      e 6 (by decide), e 7 (by decide), e 8 (by decide), hc]
    by_cases h : F0.toNat / 2 % 2 = 1 <;> simp only [h, ↓reduceIte] <;> push_cast <;> omega
  · rw [g x fun h => hx (by
        simp only [W9, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), g1 x hx]

/-! ## The reduction's multiplier -/

theorem ld_wsm {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) {o : Nat} (ho : o + 8 ≤ Z) :
    s.load64 (s.ea (wsm C o)) = some (wd s.mem base o) := by
  rw [ea_wsm]; simp only [State.load64, ws_rw hs ho, ite_true, wsv hs]

theorem rdA_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hmo : C.mo + 8 ≤ Z)
    (hmi : C.minv + 8 ≤ Z) :
    WP isa (.block (rdA C)) s fun t =>
      (t.gpr .rdx).toNat = (wd s.mem base C.mo <<< 5 + s.gpr .r8).toNat * (wd s.mem base C.minv).toNat % 2 ^ 19 + 32 ∧
      t.cf = some false ∧ t.of = some false ∧ GKeep [.rax, .rdx] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have l0 := ws_rw hs (o := C.mo) hmo
  have l1 := ws_rw hs (o := C.minv) hmi
  have v := wsv hs s.mem
  irun [rdA, State.load64, ea_wsm, l0, l1, v, execImul, execAlu32, readSrc32, RegUpd.cf_setReg, RegUpd.cf_arithFlags,
    of_setReg', of_arithFlags', of_setFlags']
  refine ⟨?_, fun r hr => ?_, ?_⟩
  · set_option linter.unusedSimpArgs false in
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_and, show (0x7ffff : BitVec 32).toNat = 2 ^ 19 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (32 : BitVec 64).toNat = 32 from rfl, State.setReg32]
    have := imul_low (wd s.mem base C.mo <<< 5 + s.gpr .r8) (wd s.mem base C.minv)
    rw [BitVec.toNat_add] at this
    have h32 : (BitVec.signExtend 64 (32 : BitVec 32)).toNat = 32 := by decide
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    set_option linter.unusedSimpArgs false in
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, State.setReg32, hr.1, hr.2, ↓reduceIte]
  · set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags, State.setReg32]

/-! ## `(32 + q) m` added, modulo `2^576` -/

theorem rows_eq (C : Cfg) : rows C = rrow C 0 .r8 .r9 ++ (rrow C 1 .r9 .r10 ++ (rrow C 2 .r10 .r11 ++
    (rrow C 3 .r11 .r12 ++ (rrow C 4 .r12 .r13 ++ (rrow C 5 .r13 .r14 ++ (rrow C 6 .r14 .r15 ++
      (rrow C 7 .r15 .rbx ++ [.mulx .rcx .rax (.mem (wsm C (C.mo + 8 * 8))), .adcx .rbx (.reg .rax)]))))))) := rfl

/-- The last row's half: `q m_8`'s low word added to `rbx` (by `CF`), its high word dropped. -/
theorem mlast_ok {s : State} {mo : MemOp} {v : BitVec 64} (hv : s.load64 (s.ea mo) = some v) {c : Bool}
    (hc : s.cf = some c) :
    WP isa (.block [.mulx .rcx .rax (.mem mo), .adcx .rbx (.reg .rax)]) s fun t =>
      ∃ c' : Bool, (t.gpr .rbx).toNat + 2 ^ 64 * c'.toNat = (s.gpr .rbx).toNat + (s.gpr .rdx).toNat * v.toNat % 2 ^ 64 +
        c.toNat ∧ GKeep [.rax, .rcx, .rbx] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  irun [execMulx, execAdcx, hv, hc, RegUpd.cf_setReg, RegUpd.cf_setFlags]
  refine ⟨decide (2 ^ 64 ≤ (s.gpr .rbx).toNat + (BitVec.ofNat 64 ((s.gpr .rdx).toNat * v.toNat)).toNat + c.toNat),
    ?_, fun r hr => ?_, ?_⟩
  · have h := VG.Proof.X448.X86_64.adc_carry (s.gpr .rbx) (BitVec.ofNat 64 ((s.gpr .rdx).toNat * v.toNat)) c
    rw [ofNat_lo] at h
    simp only [ofNat_lo]
    exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    set_option linter.unusedSimpArgs false in
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr.1, hr.2.1, hr.2.2, ↓reduceIte]
  · set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_setFlags]

/-- The rows' carries, summed: `q m` added modulo `2^576`. -/
theorem rows_arith {s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 a3 a4 a5 a6 a7 a8 u1 u2 u3 u4 u5 u6 u7 u8 P0 P1 P2 P3 P4 P5 P6
    P7 P8 c1 c2 c3 c4 c5 c6 c7 c8 c9 o1 o2 o3 o4 o5 o6 o7 o8 : Nat}
    (e1a : a0 + 2 ^ 64 * c1 = s0 + P0 % 2 ^ 64) (e1b : u1 + 2 ^ 64 * o1 = s1 + P0 / 2 ^ 64)
    (e2a : a1 + 2 ^ 64 * c2 = u1 + P1 % 2 ^ 64 + c1) (e2b : u2 + 2 ^ 64 * o2 = s2 + P1 / 2 ^ 64 + o1)
    (e3a : a2 + 2 ^ 64 * c3 = u2 + P2 % 2 ^ 64 + c2) (e3b : u3 + 2 ^ 64 * o3 = s3 + P2 / 2 ^ 64 + o2)
    (e4a : a3 + 2 ^ 64 * c4 = u3 + P3 % 2 ^ 64 + c3) (e4b : u4 + 2 ^ 64 * o4 = s4 + P3 / 2 ^ 64 + o3)
    (e5a : a4 + 2 ^ 64 * c5 = u4 + P4 % 2 ^ 64 + c4) (e5b : u5 + 2 ^ 64 * o5 = s5 + P4 / 2 ^ 64 + o4)
    (e6a : a5 + 2 ^ 64 * c6 = u5 + P5 % 2 ^ 64 + c5) (e6b : u6 + 2 ^ 64 * o6 = s6 + P5 / 2 ^ 64 + o5)
    (e7a : a6 + 2 ^ 64 * c7 = u6 + P6 % 2 ^ 64 + c6) (e7b : u7 + 2 ^ 64 * o7 = s7 + P6 / 2 ^ 64 + o6)
    (e8a : a7 + 2 ^ 64 * c8 = u7 + P7 % 2 ^ 64 + c7) (e8b : u8 + 2 ^ 64 * o8 = s8 + P7 / 2 ^ 64 + o7)
    (e9 : a8 + 2 ^ 64 * c9 = u8 + P8 % 2 ^ 64 + c8) :
    (a0 + 2 ^ 64 * (a1 + 2 ^ 64 * (a2 + 2 ^ 64 * (a3 + 2 ^ 64 * (a4 + 2 ^ 64 * (a5 + 2 ^ 64 * (a6 + 2 ^ 64 * (a7 +
      2 ^ 64 * a8)))))))) % (2 ^ 64) ^ 9 =
    ((s0 + 2 ^ 64 * (s1 + 2 ^ 64 * (s2 + 2 ^ 64 * (s3 + 2 ^ 64 * (s4 + 2 ^ 64 * (s5 + 2 ^ 64 * (s6 + 2 ^ 64 * (s7 +
      2 ^ 64 * s8)))))))) + (P0 + 2 ^ 64 * (P1 + 2 ^ 64 * (P2 + 2 ^ 64 * (P3 + 2 ^ 64 * (P4 + 2 ^ 64 * (P5 +
      2 ^ 64 * (P6 + 2 ^ 64 * (P7 + 2 ^ 64 * P8))))))))) % (2 ^ 64) ^ 9 := by
  omega

/-- The rows: `q m` added to the nine words modulo `2^576`. -/
theorem rows_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hmo : C.mo + 72 ≤ Z)
    (hcf : s.cf = some false) (hof : s.of = some false) :
    WP isa (.block (rows C)) s fun t =>
      W9v t % (2 ^ 64) ^ 9 = (W9v s + (s.gpr .rdx).toNat * val9 (fun i => (Wb s.mem base C.mo i).toNat)) % (2 ^ 64) ^ 9 ∧
      GKeep [.rax, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15, .rbx] s t ∧ restM t = restM s ∧
      t.mem = s.mem := by
  rw [rows_eq, WP.block_append_iff]
  refine (mrow_ok (a := .r8) (b := .r9) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs (by omega)) hcf hof).mono fun t1 ⟨c1, o1, f1, g1, e1a, e1b, k1, r1, m1⟩ => ?_
  have hs1 := hs.of (k1 .rdi (by decide)) (restM_wr r1)
  rw [WP.block_append_iff]
  refine (mrow_ok (a := .r9) (b := .r10) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs1 (o := C.mo + 8 * 1) (by omega)) f1 g1).mono fun t2 ⟨c2, o2, f2, g2, e2a, e2b, k2, r2, m2⟩ => ?_
  have hs2 := hs1.of (k2 .rdi (by decide)) (restM_wr r2)
  rw [WP.block_append_iff]
  refine (mrow_ok (a := .r10) (b := .r11) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs2 (o := C.mo + 8 * 2) (by omega)) f2 g2).mono fun t3 ⟨c3, o3, f3, g3, e3a, e3b, k3, r3, m3⟩ => ?_
  have hs3 := hs2.of (k3 .rdi (by decide)) (restM_wr r3)
  rw [WP.block_append_iff]
  refine (mrow_ok (a := .r11) (b := .r12) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs3 (o := C.mo + 8 * 3) (by omega)) f3 g3).mono fun t4 ⟨c4, o4, f4, g4, e4a, e4b, k4, r4, m4⟩ => ?_
  have hs4 := hs3.of (k4 .rdi (by decide)) (restM_wr r4)
  rw [WP.block_append_iff]
  refine (mrow_ok (a := .r12) (b := .r13) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs4 (o := C.mo + 8 * 4) (by omega)) f4 g4).mono fun t5 ⟨c5, o5, f5, g5, e5a, e5b, k5, r5, m5⟩ => ?_
  have hs5 := hs4.of (k5 .rdi (by decide)) (restM_wr r5)
  rw [WP.block_append_iff]
  refine (mrow_ok (a := .r13) (b := .r14) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs5 (o := C.mo + 8 * 5) (by omega)) f5 g5).mono fun t6 ⟨c6, o6, f6, g6, e6a, e6b, k6, r6, m6⟩ => ?_
  have hs6 := hs5.of (k6 .rdi (by decide)) (restM_wr r6)
  rw [WP.block_append_iff]
  refine (mrow_ok (a := .r14) (b := .r15) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs6 (o := C.mo + 8 * 6) (by omega)) f6 g6).mono fun t7 ⟨c7, o7, f7, g7, e7a, e7b, k7, r7, m7⟩ => ?_
  have hs7 := hs6.of (k7 .rdi (by decide)) (restM_wr r7)
  rw [WP.block_append_iff]
  refine (mrow_ok (a := .r15) (b := .rbx) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ld_wsm hs7 (o := C.mo + 8 * 7) (by omega)) f7 g7).mono fun t8 ⟨c8, o8, f8, g8, e8a, e8b, k8, r8, m8⟩ => ?_
  have hs8 := hs7.of (k8 .rdi (by decide)) (restM_wr r8)
  refine (mlast_ok (ld_wsm hs8 (o := C.mo + 8 * 8) (by omega)) f8).mono fun t ⟨c9, e9, k9, r9, m9⟩ => ?_
  refine ⟨?_, fun r hr => ?_, r9.trans (r8.trans (r7.trans (r6.trans (r5.trans (r4.trans (r3.trans (r2.trans r1))))))),
    m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1)))))))⟩
  · -- `rdx` and the memory along the rows
    have q1 : t1.gpr .rdx = s.gpr .rdx := k1 .rdx (by decide)
    have q2 : t2.gpr .rdx = s.gpr .rdx := by rw [k2 .rdx (by decide), q1]
    have q3 : t3.gpr .rdx = s.gpr .rdx := by rw [k3 .rdx (by decide), q2]
    have q4 : t4.gpr .rdx = s.gpr .rdx := by rw [k4 .rdx (by decide), q3]
    have q5 : t5.gpr .rdx = s.gpr .rdx := by rw [k5 .rdx (by decide), q4]
    have q6 : t6.gpr .rdx = s.gpr .rdx := by rw [k6 .rdx (by decide), q5]
    have q7 : t7.gpr .rdx = s.gpr .rdx := by rw [k7 .rdx (by decide), q6]
    have q8 : t8.gpr .rdx = s.gpr .rdx := by rw [k8 .rdx (by decide), q7]
    rw [q1, m1] at e2a e2b
    rw [q2, m2, m1] at e3a e3b
    rw [q3, m3, m2, m1] at e4a e4b
    rw [q4, m4, m3, m2, m1] at e5a e5b
    rw [q5, m5, m4, m3, m2, m1] at e6a e6b
    rw [q6, m6, m5, m4, m3, m2, m1] at e7a e7b
    rw [q7, m7, m6, m5, m4, m3, m2, m1] at e8a e8b
    rw [q8, m8, m7, m6, m5, m4, m3, m2, m1] at e9
    -- the registers each row leaves
    have x8 : t.gpr .r8 = t1.gpr .r8 := by
      rw [k9 .r8 (by decide), k8 .r8 (by decide), k7 .r8 (by decide), k6 .r8 (by decide), k5 .r8 (by decide),
        k4 .r8 (by decide), k3 .r8 (by decide), k2 .r8 (by decide)]
    have x9 : t.gpr .r9 = t2.gpr .r9 := by
      rw [k9 .r9 (by decide), k8 .r9 (by decide), k7 .r9 (by decide), k6 .r9 (by decide), k5 .r9 (by decide),
        k4 .r9 (by decide), k3 .r9 (by decide)]
    have x10 : t.gpr .r10 = t3.gpr .r10 := by
      rw [k9 .r10 (by decide), k8 .r10 (by decide), k7 .r10 (by decide), k6 .r10 (by decide), k5 .r10 (by decide),
        k4 .r10 (by decide)]
    have x11 : t.gpr .r11 = t4.gpr .r11 := by
      rw [k9 .r11 (by decide), k8 .r11 (by decide), k7 .r11 (by decide), k6 .r11 (by decide), k5 .r11 (by decide)]
    have x12 : t.gpr .r12 = t5.gpr .r12 := by
      rw [k9 .r12 (by decide), k8 .r12 (by decide), k7 .r12 (by decide), k6 .r12 (by decide)]
    have x13 : t.gpr .r13 = t6.gpr .r13 := by rw [k9 .r13 (by decide), k8 .r13 (by decide), k7 .r13 (by decide)]
    have x14 : t.gpr .r14 = t7.gpr .r14 := by rw [k9 .r14 (by decide), k8 .r14 (by decide)]
    have x15 : t.gpr .r15 = t8.gpr .r15 := k9 .r15 (by decide)
    have z10 : t1.gpr .r10 = s.gpr .r10 := k1 .r10 (by decide)
    have z11 : t2.gpr .r11 = s.gpr .r11 := by rw [k2 .r11 (by decide), k1 .r11 (by decide)]
    have z12 : t3.gpr .r12 = s.gpr .r12 := by rw [k3 .r12 (by decide), k2 .r12 (by decide), k1 .r12 (by decide)]
    have z13 : t4.gpr .r13 = s.gpr .r13 := by
      rw [k4 .r13 (by decide), k3 .r13 (by decide), k2 .r13 (by decide), k1 .r13 (by decide)]
    have z14 : t5.gpr .r14 = s.gpr .r14 := by
      rw [k5 .r14 (by decide), k4 .r14 (by decide), k3 .r14 (by decide), k2 .r14 (by decide), k1 .r14 (by decide)]
    have z15 : t6.gpr .r15 = s.gpr .r15 := by
      rw [k6 .r15 (by decide), k5 .r15 (by decide), k4 .r15 (by decide), k3 .r15 (by decide), k2 .r15 (by decide),
        k1 .r15 (by decide)]
    have zbx : t7.gpr .rbx = s.gpr .rbx := by
      rw [k7 .rbx (by decide), k6 .rbx (by decide), k5 .rbx (by decide), k4 .rbx (by decide), k3 .rbx (by decide),
        k2 .rbx (by decide), k1 .rbx (by decide)]
    rw [z10] at e2b
    rw [z11] at e3b
    rw [z12] at e4b
    rw [z13] at e5b
    rw [z14] at e6b
    rw [z15] at e7b
    rw [zbx] at e8b
    have hq : (s.gpr .rdx).toNat * val9 (fun i => (Wb s.mem base C.mo i).toNat) =
        (s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 0)).toNat +
        2 ^ 64 * ((s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 1)).toNat +
        2 ^ 64 * ((s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 2)).toNat +
        2 ^ 64 * ((s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 3)).toNat +
        2 ^ 64 * ((s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 4)).toNat +
        2 ^ 64 * ((s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 5)).toNat +
        2 ^ 64 * ((s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 6)).toNat +
        2 ^ 64 * ((s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 7)).toNat +
        2 ^ 64 * ((s.gpr .rdx).toNat * (wd s.mem base (C.mo + 8 * 8)).toNat)))))))) := by
      simp only [val9, Wb, Nat.mul_add, Nat.mul_left_comm (s.gpr .rdx).toNat (2 ^ 64)]
    rw [hq]
    simp only [W9v, val9, w, W9, List.getD_cons_zero, List.getD_cons_succ, x8, x9, x10, x11, x12, x13, x14, x15]
    simp only [Bool.toNat_false, Nat.add_zero] at e1a e1b
    exact rows_arith e1a e1b e2a e2b e3a e3b e4a e4b e5a e5b e6a e6b e7a e7b e8a e8b e9
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hr
    rw [k9 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h10⟩),
      k8 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h9, h10⟩),
      k7 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h8, h9⟩),
      k6 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h7, h8⟩),
      k5 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h6, h7⟩),
      k4 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h5, h6⟩),
      k3 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h4, h5⟩),
      k2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h3, h4⟩),
      k1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, h1, h2, h3⟩)]

/-! ## The shift by `2^19` -/

theorem shl9_eq : shl9 = [.mov .rsi (.reg .rbx), .shift .shr .rsi 19, .shld .rbx .r15 45, .shld .r15 .r14 45,
    .shld .r14 .r13 45, .shld .r13 .r12 45, .shld .r12 .r11 45, .shld .r11 .r10 45, .shld .r10 .r9 45,
    .shld .r9 .r8 45] := rfl

/-- The nine words of `RR`. -/
def R9v (s : State) : Nat := val9 fun i => (s.gpr (rr i)).toNat

theorem shl9_ok (s : State) :
    WP isa (.block shl9) s fun t => R9v t = W9v s / 2 ^ 19 ∧
      GKeep [.rsi, .r9, .r10, .r11, .r12, .r13, .r14, .r15, .rbx] s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  rw [shl9_eq]
  irun [execShld]
  refine ⟨?_, fun r hr => ?_, ?_⟩
  · have e : ∀ a b : BitVec 64, (a <<< 45 ||| b >>> (64 - 45)).toNat = a.toNat * 2 ^ 45 % 2 ^ 64 + b.toNat / 2 ^ 19 :=
      fun a b => by
        have := b.isLt
        rw [or_disj _ _ 45 (by rw [shr_toNat]; omega) (by rw [shl_toNat]; exact ⟨a.toNat % 2 ^ 19, by omega⟩),
          shl_toNat, shr_toNat]
    set_option linter.unusedSimpArgs false in
    simp only [R9v, W9v, val9, rr, RR, w, W9, List.getD_cons_zero, List.getD_cons_succ, RegUpd.gpr_setReg,
      RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, reduceCtorEq, ↓reduceIte, Nat.reduceAdd, e, shr_toNat]
    have := (s.gpr .r8).isLt; have := (s.gpr .r9).isLt; have := (s.gpr .r10).isLt; have := (s.gpr .r11).isLt
    have := (s.gpr .r12).isLt; have := (s.gpr .r13).isLt; have := (s.gpr .r14).isLt; have := (s.gpr .r15).isLt
    have := (s.gpr .rbx).isLt
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr
    set_option linter.unusedSimpArgs false in
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, h0, h1, h2, h3, h4, h5, h6, h7, h8,
      ↓reduceIte]
  · set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_setFlags, restM_arithFlags]

/-! ## The result copied to the working area -/

theorem csS_ok {s : State} (hF : FrameW s) : ∀ n, n ≤ 9 →
    WP isa (.block ((List.range n).map fun i => .store (VG.Impl.Weierstrass.X86_64.Inv52W9.wd i) (rr i))) s
      fun t => t.gpr = s.gpr ∧ restM t = restM s ∧ Frame [areaW s] s.mem t.mem ∧
        (∀ i, i < n → sl t.mem (s.gpr .rdi) (WD + 8 * i) 64 = s.gpr (rr i)) ∧
        ∀ o m, m % 8 = 0 → o + m / 8 < 2 ^ 62 → (o + m / 8 ≤ WD ∨ WD + 8 * n ≤ o) →
          sl t.mem (s.gpr .rdi) o m = sl s.mem (s.gpr .rdi) o m
  | 0, _ => WP.block_nil ⟨rfl, rfl, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine (csS_ok hF n (by omega)).mono fun t ⟨g, r, fr, hs, ho⟩ => ?_
    have hFt : FrameW t := by unfold FrameW; rw [restM_wr r, g]; exact hF
    have e := store64_fw hFt (o := WD + 8 * n) (by simp only [WD, FRAME]; omega) (t.gpr (rr n))
    refine VG.X86_64.Steps.WP.cons e (WP.block_nil ?_)
    have gr : t.gpr .rdi = s.gpr .rdi := by rw [g]
    refine ⟨g, r, ?_, fun i hi => ?_, fun o m hm hl hlo => ?_⟩
    · show Frame _ _ (t.mem.writeW _ _)
      rw [gr]
      exact fr.trans (frame_wr _ (by simp only [WD, FRAME]; omega) _ _)
    · show sl (t.mem.writeW _ _) _ _ 64 = _
      rw [gr]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · rw [sl_write _ _ _ (by decide) (by simp only [WD]; omega) (by simp only [WD]; omega) (Or.inl (by omega))]
        exact hs i h
      · rw [sl_write_self, g]
    · show sl (t.mem.writeW _ _) _ _ _ = _
      rw [gr, sl_write _ _ _ hm (by omega) (by simp only [WD]; omega) (by omega)]
      exact ho o m hm hl (by omega)

/-! ## `r - m` in place -/

theorem ws_wr {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) {o : Nat}
    (ho : o + 8 ≤ Z) : InRegions s.wr (s.gpr .rdi + BitVec.ofInt 64 ((o : Int) - (C.fb : Int))) 8 := by
  rw [hs.rdi, wsa]
  exact ⟨_, hs.wr, Offset.contains_base base ho (by have := hs.nowrap; omega)⟩

theorem ea_ws {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (o : Nat) :
    s.gpr .rdi + BitVec.ofInt 64 ((o : Int) - (C.fb : Int)) = VG.Proof.Mont.off base o := by
  rw [hs.rdi, wsa]

theorem stable_ws (C : Cfg) {X : List Reg} (hX : Reg.rdi ∉ X) {s : State} {base : Addr} {Z : Nat}
    (hs : WS C s base Z) {o : Nat} (ho : o + 8 ≤ Z) :
    VG.Proof.X448.X86_64.Stable X s (.mem (wsm C o)) (wd s.mem base o) :=
  fun t hg hm _ hw => by
    have ht := hs.of (hg .rdi hX) hw
    simp only [readSrc]
    rw [ld_wsm ht ho, hm]

theorem rv_R9 (s : State) : VG.Proof.X448.X86_64.rv s RR = R9v s := by
  simp only [VG.Proof.X448.X86_64.rv, R9v, val9, rr, RR, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero,
    Nat.add_zero]

theorem csB_eq (C : Cfg) : csB C = VG.Impl.X448.X86_64.chain .sub .sbb RR
    [.mem (wsm C C.mo), .mem (wsm C (C.mo + 8 * 1)), .mem (wsm C (C.mo + 8 * 2)), .mem (wsm C (C.mo + 8 * 3)),
      .mem (wsm C (C.mo + 8 * 4)), .mem (wsm C (C.mo + 8 * 5)), .mem (wsm C (C.mo + 8 * 6)),
      .mem (wsm C (C.mo + 8 * 7)), .mem (wsm C (C.mo + 8 * 8))] := rfl

theorem csB_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hmo : C.mo + 72 ≤ Z) :
    WP isa (.block (csB C)) s fun t => ∃ c : Bool, t.cf = some c ∧
      R9v t + val9 (fun i => (Wb s.mem base C.mo i).toNat) = R9v s + (2 ^ 64) ^ 9 * c.toNat ∧
      GKeep RR s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have A : WP isa (.block (csB C)) s fun t => restM t = restM s := by
    have l0 := ws_rw hs (o := C.mo) (by omega)
    have l1 := ws_rw hs (o := C.mo + 8 * 1) (by omega)
    have l2 := ws_rw hs (o := C.mo + 8 * 2) (by omega)
    have l3 := ws_rw hs (o := C.mo + 8 * 3) (by omega)
    have l4 := ws_rw hs (o := C.mo + 8 * 4) (by omega)
    have l5 := ws_rw hs (o := C.mo + 8 * 5) (by omega)
    have l6 := ws_rw hs (o := C.mo + 8 * 6) (by omega)
    have l7 := ws_rw hs (o := C.mo + 8 * 7) (by omega)
    have l8 := ws_rw hs (o := C.mo + 8 * 8) (by omega)
    rw [show csB C = [.alu .sub .r9 (.mem (wsm C C.mo)), .alu .sbb .r10 (.mem (wsm C (C.mo + 8 * 1))),
      .alu .sbb .r11 (.mem (wsm C (C.mo + 8 * 2))), .alu .sbb .r12 (.mem (wsm C (C.mo + 8 * 3))),
      .alu .sbb .r13 (.mem (wsm C (C.mo + 8 * 4))), .alu .sbb .r14 (.mem (wsm C (C.mo + 8 * 5))),
      .alu .sbb .r15 (.mem (wsm C (C.mo + 8 * 6))), .alu .sbb .rbx (.mem (wsm C (C.mo + 8 * 7))),
      .alu .sbb .rsi (.mem (wsm C (C.mo + 8 * 8)))] from rfl]
    irun [State.load64, ea_wsm, l0, l1, l2, l3, l4, l5, l6, l7, l8, RegUpd.cf_setReg, RegUpd.cf_arithFlags]
    set_option linter.unusedSimpArgs false in
    simp only [restM_setReg, restM_arithFlags, restM_setFlags]
  rw [csB_eq] at A ⊢
  have hX : Reg.rdi ∉ RR := by decide
  refine (WP.and (VG.Proof.X448.X86_64.sub_chain_ok RR s .r9 [.r10, .r11, .r12, .r13, .r14, .r15, .rbx, .rsi]
    (.mem (wsm C C.mo)) [.mem (wsm C (C.mo + 8 * 1)), .mem (wsm C (C.mo + 8 * 2)), .mem (wsm C (C.mo + 8 * 3)),
      .mem (wsm C (C.mo + 8 * 4)), .mem (wsm C (C.mo + 8 * 5)), .mem (wsm C (C.mo + 8 * 6)),
      .mem (wsm C (C.mo + 8 * 7)), .mem (wsm C (C.mo + 8 * 8))]
    (wd s.mem base C.mo) [wd s.mem base (C.mo + 8 * 1), wd s.mem base (C.mo + 8 * 2), wd s.mem base (C.mo + 8 * 3),
      wd s.mem base (C.mo + 8 * 4), wd s.mem base (C.mo + 8 * 5), wd s.mem base (C.mo + 8 * 6),
      wd s.mem base (C.mo + 8 * 7), wd s.mem base (C.mo + 8 * 8)]
    (fun _ h => h) (by decide) rfl (stable_ws C hX hs (by omega))
    (.cons (stable_ws C hX hs (by omega)) (.cons (stable_ws C hX hs (by omega)) (.cons (stable_ws C hX hs (by omega))
      (.cons (stable_ws C hX hs (by omega)) (.cons (stable_ws C hX hs (by omega)) (.cons (stable_ws C hX hs (by omega))
        (.cons (stable_ws C hX hs (by omega)) (.cons (stable_ws C hX hs (by omega)) .nil))))))))) A).mono
    fun t ⟨⟨c', hc, hv, hk⟩, hr⟩ => ?_
  rw [show (Reg.r9 :: [Reg.r10, .r11, .r12, .r13, .r14, .r15, .rbx, .rsi]) = RR from rfl, rv_R9, rv_R9, Nat.pow_mul,
    show RR.length = 9 from rfl] at hv
  refine ⟨c', hc, ?_, hk.1, hr, hk.2.1⟩
  simp only [VG.Proof.X448.X86_64.wv, Nat.mul_zero, Nat.add_zero] at hv
  simp only [val9, Wb, Nat.mul_zero, Nat.add_zero]
  omega

/-! ## The choice and the result's stores -/

theorem ld_fw {s : State} (hF : FrameW s) {o : Nat} (ho : o + 8 ≤ FRAME) :
    s.load64 (s.ea (fr o)) = some (sl s.mem (s.gpr .rdi) o 64) := by
  rw [ea_fr]; simp only [State.load64, fw_rw hF ho, ite_true, sl]

theorem load64_setReg (s : State) (r : Reg) (v : BitVec 64) (a : Addr) : (s.setReg r v).load64 a = s.load64 a := rfl

/-- The nine words chosen: the copy if `CF` (the subtraction borrowed), else `r - m`. -/
def sel9 (s : State) (c : Bool) : List (BitVec 64) :=
  (List.range 9).map fun i => if c then sl s.mem (s.gpr .rdi) (WD + 8 * i) 64 else s.gpr (rr i)

theorem csC_eq (C : Cfg) : csC C =
    [.cmov .b .r9 (.mem (fr (WD + 8 * 0))), .cmov .b .r10 (.mem (fr (WD + 8 * 1))),
      .cmov .b .r11 (.mem (fr (WD + 8 * 2))), .cmov .b .r12 (.mem (fr (WD + 8 * 3))),
      .cmov .b .r13 (.mem (fr (WD + 8 * 4))), .cmov .b .r14 (.mem (fr (WD + 8 * 5))),
      .cmov .b .r15 (.mem (fr (WD + 8 * 6))), .cmov .b .rbx (.mem (fr (WD + 8 * 7))),
      .cmov .b .rsi (.mem (fr (WD + 8 * 8)))] ++
    [.store (wsm C (C.out + 8 * 0)) .r9, .store (wsm C (C.out + 8 * 1)) .r10, .store (wsm C (C.out + 8 * 2)) .r11,
      .store (wsm C (C.out + 8 * 3)) .r12, .store (wsm C (C.out + 8 * 4)) .r13, .store (wsm C (C.out + 8 * 5)) .r14,
      .store (wsm C (C.out + 8 * 6)) .r15, .store (wsm C (C.out + 8 * 7)) .rbx, .store (wsm C (C.out + 8 * 8)) .rsi] :=
  rfl

theorem cmov_ok {s : State} (hF : FrameW s) {c : Bool} (hc : s.cf = some c) :
    WP isa (.block [.cmov .b .r9 (.mem (fr (WD + 8 * 0))), .cmov .b .r10 (.mem (fr (WD + 8 * 1))),
      .cmov .b .r11 (.mem (fr (WD + 8 * 2))), .cmov .b .r12 (.mem (fr (WD + 8 * 3))),
      .cmov .b .r13 (.mem (fr (WD + 8 * 4))), .cmov .b .r14 (.mem (fr (WD + 8 * 5))),
      .cmov .b .r15 (.mem (fr (WD + 8 * 6))), .cmov .b .rbx (.mem (fr (WD + 8 * 7))),
      .cmov .b .rsi (.mem (fr (WD + 8 * 8)))]) s fun t =>
      (∀ i, i < 9 → t.gpr (rr i) = (sel9 s c).getD i 0) ∧ GKeep RR s t ∧ restM t = restM s ∧ t.mem = s.mem := by
  have L : ∀ i, i < 9 → s.load64 (s.gpr .rdi + BitVec.ofNat 64 (WD + 8 * i)) = some (sl s.mem (s.gpr .rdi) (WD + 8 * i) 64) :=
    fun i hi => by rw [← ea_fr]; exact ld_fw hF (by simp only [WD, FRAME]; omega)
  have l0 := L 0 (by decide)
  have l1 := L 1 (by decide)
  have l2 := L 2 (by decide)
  have l3 := L 3 (by decide)
  have l4 := L 4 (by decide)
  have l5 := L 5 (by decide)
  have l6 := L 6 (by decide)
  have l7 := L 7 (by decide)
  have l8 := L 8 (by decide)
  cases c
  · irun [execCmov, eval, readSrc, hc, ea_fr, l0, l1, l2, l3, l4, l5, l6, l7, l8]
    refine ⟨fun i hi => ?_, fun _ _ => rfl⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · irun [execCmov, eval, readSrc, hc, ea_fr, load64_setReg, RegUpd.gpr_setReg, l0, l1, l2, l3, l4, l5, l6, l7, l8,
      RegUpd.cf_setReg]
    refine ⟨fun i hi => ?_, fun r hr => ?_, ?_⟩
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · set_option linter.unusedSimpArgs false in
        simp only [rr, RR, sel9, List.getD_cons_zero, List.getD_cons_succ, RegUpd.gpr_setReg, reduceCtorEq,
          ↓reduceIte, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.nil_append, List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
    · simp only [RR, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr
      simp only [RegUpd.gpr_setReg, h0, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]
    · set_option linter.unusedSimpArgs false in
      simp only [restM_setReg]

theorem sto_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hout : C.out + 72 ≤ Z) :
    WP isa (.block [.store (wsm C (C.out + 8 * 0)) .r9, .store (wsm C (C.out + 8 * 1)) .r10,
      .store (wsm C (C.out + 8 * 2)) .r11, .store (wsm C (C.out + 8 * 3)) .r12, .store (wsm C (C.out + 8 * 4)) .r13,
      .store (wsm C (C.out + 8 * 5)) .r14, .store (wsm C (C.out + 8 * 6)) .r15, .store (wsm C (C.out + 8 * 7)) .rbx,
      .store (wsm C (C.out + 8 * 8)) .rsi]) s fun t =>
      t.mem = wrs s.mem base C.out ((List.range 9).map fun i => s.gpr (rr i)) ∧ t.gpr = s.gpr ∧
        restM t = restM s := by
  have h0 := ws_wr hs (o := C.out + 8 * 0) (by omega)
  have h1 := ws_wr hs (o := C.out + 8 * 1) (by omega)
  have h2 := ws_wr hs (o := C.out + 8 * 2) (by omega)
  have h3 := ws_wr hs (o := C.out + 8 * 3) (by omega)
  have h4 := ws_wr hs (o := C.out + 8 * 4) (by omega)
  have h5 := ws_wr hs (o := C.out + 8 * 5) (by omega)
  have h6 := ws_wr hs (o := C.out + 8 * 6) (by omega)
  have h7 := ws_wr hs (o := C.out + 8 * 7) (by omega)
  have h8 := ws_wr hs (o := C.out + 8 * 8) (by omega)
  irun [State.store64, ea_wsm, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  refine ⟨?_, rfl⟩
  set_option linter.unusedSimpArgs false in
  simp only [ea_ws hs, wrs, rr, RR, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
  rw [show C.out + 8 * 0 = C.out by omega, show C.out + 8 * 1 = C.out + 8 by omega,
    show C.out + 8 * 2 = C.out + 8 + 8 by omega, show C.out + 8 * 3 = C.out + 8 + 8 + 8 by omega,
    show C.out + 8 * 4 = C.out + 8 + 8 + 8 + 8 by omega, show C.out + 8 * 5 = C.out + 8 + 8 + 8 + 8 + 8 by omega,
    show C.out + 8 * 6 = C.out + 8 + 8 + 8 + 8 + 8 + 8 by omega,
    show C.out + 8 * 7 = C.out + 8 + 8 + 8 + 8 + 8 + 8 + 8 by omega,
    show C.out + 8 * 8 = C.out + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 by omega]

/-! ## The end: the registers restored, `rdi` back at the working space -/

theorem endc_ok (C : Cfg) {s : State} (hF : FrameW s) (hfb : C.fb < 2 ^ 31) :
    WP isa (.block (endc C)) s fun t =>
      t.gpr .rbx = sl s.mem (s.gpr .rdi) SAV 64 ∧
      t.gpr .r12 = sl s.mem (s.gpr .rdi) (SAV + 8) 64 ∧ t.gpr .r13 = sl s.mem (s.gpr .rdi) (SAV + 16) 64 ∧
      t.gpr .r15 = sl s.mem (s.gpr .rdi) (SAV + 24) 64 ∧ t.gpr .rdi = s.gpr .rdi - BitVec.ofNat 64 C.fb ∧
      GKeep [.rbx, .r12, .r13, .r15, .rdi, .rax] s t ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have q1 := fw_rw hF (o := SAV) (k := 8) (by decide)
  have q2 := fw_rw hF (o := SAV + 8) (k := 8) (by decide)
  have q3 := fw_rw hF (o := SAV + 16) (k := 8) (by decide)
  have q4 := fw_rw hF (o := SAV + 24) (k := 8) (by decide)
  irun [endc, State.load64, ea_fr, q1, q2, q3, q4, VOp.exec, State.setK]
  refine ⟨rfl, rfl, rfl, rfl, by rw [sx_fb hfb], fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, h1, h2, h3, h4, h5, h6, ↓reduceIte]

/-! ## The conditional subtraction, whole -/

theorem lv9 (f : Nat → BitVec 64) : lv ((List.range 9).map f) = val9 fun i => (f i).toNat := by
  set_option linter.unusedSimpArgs false in
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, lv, val9, Nat.mul_zero, Nat.add_zero]

theorem R9v_lt (s : State) : R9v s < (2 ^ 64) ^ 9 := by
  have := (s.gpr .r9).isLt; have := (s.gpr .r10).isLt; have := (s.gpr .r11).isLt; have := (s.gpr .r12).isLt
  have := (s.gpr .r13).isLt; have := (s.gpr .r14).isLt; have := (s.gpr .r15).isLt; have := (s.gpr .rbx).isLt
  have := (s.gpr .rsi).isLt
  simp only [R9v, val9, rr, RR, List.getD_cons_zero, List.getD_cons_succ]
  omega

theorem val9_congr {m m' : Mem} {base : Addr} {o : Nat} (h : ∀ i, i < 9 → Wb m' base o i = Wb m base o i) :
    val9 (fun i => (Wb m' base o i).toNat) = val9 (fun i => (Wb m base o i).toNat) := by
  simp only [val9, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide)]

theorem getD_sel9 (s : State) (c : Bool) {i : Nat} (hi : i < 9) :
    (sel9 s c).getD i 0 = if c then sl s.mem (s.gpr .rdi) (WD + 8 * i) 64 else s.gpr (rr i) := by
  rw [sel9, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- The conditional subtraction: `r mod m` to `[out]`, for `r < 2 m`, through the copy in the working area. -/
theorem csc_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hmo : C.mo + 72 ≤ Z)
    (hout : C.out + 72 ≤ Z) (amo : C.mo + 72 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo)
    (hW : R9v s < 2 * val9 (fun i => (Wb s.mem base C.mo i).toNat)) :
    WP isa (.block (csS ++ (csB C ++ csC C))) s fun t =>
      VG.Proof.Mont.wordsVal t.mem base C.out 9 = R9v s % val9 (fun i => (Wb s.mem base C.mo i).toNat) ∧
      (∃ m1 : Mem, Frame [areaW s] s.mem m1 ∧ VG.Proof.Mont.Outside base C.out 72 m1 t.mem ∧
        ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (o + n / 8 ≤ WD ∨ WD + 72 ≤ o) →
          sl m1 (s.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n) ∧
      GKeep RR s t ∧ restM t = restM s := by
  have hz : C.out + 72 ≤ 2 ^ 64 := by have := hs.nowrap; omega
  have hF := hs.frame
  rw [WP.block_append_iff]
  refine (csS_ok hF 9 (by decide)).mono fun t1 ⟨g1, r1, f1, sv1, so1⟩ => ?_
  have hs1 := hs.of (by rw [g1]) (restM_wr r1)
  rw [WP.block_append_iff]
  refine (csB_ok C hs1 hmo).mono fun t2 ⟨c, hc, d2, g2, r2, m2⟩ => ?_
  have hs2 := hs1.of (g2 .rdi (by decide)) (restM_wr r2)
  rw [csC_eq, WP.block_append_iff]
  refine (cmov_ok hs2.frame hc).mono fun t3 ⟨v3, g3, r3, m3⟩ => ?_
  have hs3 := hs2.of (g3 .rdi (by decide)) (restM_wr r3)
  refine (sto_ok C hs3 hout).mono fun t ⟨m4, g4, r4⟩ => ⟨?_, ⟨t1.mem, f1, ?_, so1⟩, fun r hr => ?_,
    r4.trans (r3.trans (r2.trans r1))⟩
  · -- the words stored are those chosen
    have hsel : ((List.range 9).map fun i => t3.gpr (rr i)) = sel9 t2 c := by
      rw [sel9]
      refine List.map_congr_left fun i hi => ?_
      have hi' := List.mem_range.mp hi
      rw [v3 i hi', getD_sel9 _ _ hi']
    have hl : C.out + 8 * (sel9 t2 c).length ≤ 2 ^ 64 := by simp only [sel9, List.length_map, List.length_range]; omega
    rw [m4, hsel, show (9 : Nat) = (sel9 t2 c).length by simp only [sel9, List.length_map, List.length_range],
      wrs_val base _ _ _ hl]
    -- the modulus, read after the copy
    have eM : val9 (fun i => (Wb t1.mem base C.mo i).toNat) = val9 (fun i => (Wb s.mem base C.mo i).toNat) :=
      val9_congr fun i hi => wd_frameA f1 (dj_of hs (by omega) (by omega))
    rw [eM] at d2
    have hr2 : t2.gpr .rdi = s.gpr .rdi := by rw [g2 .rdi (by decide), g1]
    have hsel1 : lv (sel9 t2 true) = R9v s := by
      rw [sel9, lv9]
      simp only [↓reduceIte, m2, hr2]
      simp only [R9v, val9]
      rw [sv1 0 (by decide), sv1 1 (by decide), sv1 2 (by decide), sv1 3 (by decide), sv1 4 (by decide),
        sv1 5 (by decide), sv1 6 (by decide), sv1 7 (by decide), sv1 8 (by decide)]
    have hsel0 : lv (sel9 t2 false) = R9v t2 := by
      rw [sel9, lv9]
      simp only [Bool.false_eq_true, ↓reduceIte, R9v]
    have hR1 : R9v t1 = R9v s := by simp only [R9v, g1]
    rw [hR1] at d2
    have l2 := R9v_lt t2
    generalize val9 (fun i => (Wb s.mem base C.mo i).toNat) = M at *
    cases c
    · rw [hsel0]
      simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at d2
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [hsel1]
      simp only [Bool.toNat_true] at d2
      rw [Nat.mod_eq_of_lt (by omega)]
  · rw [m4, m3, m2]
    have hl : C.out + 8 * ((List.range 9).map fun i => t3.gpr (rr i)).length ≤ 2 ^ 64 := by
      simp only [List.length_map, List.length_range]; omega
    exact (wrs_outside base _ _ _ hl).mono (by omega) (by simp only [List.length_map, List.length_range]; omega)
  · rw [g4, g3 r hr, g2 r hr, g1]

/-! ## Integer facts of the finish -/

/-- The sign of `f = ±1` is bit 1 of its low limb. -/
theorem rep_bit11 {l : Nat → BitVec 64} {f : Int} (h : Rep11 l f) (hf : f = 1 ∨ f = -1) :
    ((l 0).toNat / 2 % 2 = 1 ↔ f = -1) := by
  obtain ⟨hl, hv⟩ := h
  have h0 := hl 0 (by decide)
  simp only [V11, val11] at hv
  generalize ((l 1).toNat : Int) + 2 ^ 52 * (((l 2).toNat : Int) + 2 ^ 52 * (((l 3).toNat : Int) +
      2 ^ 52 * (((l 4).toNat : Int) + 2 ^ 52 * (((l 5).toNat : Int) + 2 ^ 52 * (((l 6).toNat : Int) +
      2 ^ 52 * (((l 7).toNat : Int) + 2 ^ 52 * (((l 8).toNat : Int) + 2 ^ 52 * (((l 9).toNat : Int) +
      2 ^ 52 * ((l 10).toNat : Int))))))))) = K at hv
  generalize hT : ((2 : Int) ^ 52) ^ 10 * 2 ^ 51 = T at hv
  have hT4 : T % 4 = 0 := by rw [← hT]; decide
  omega

/-- The finish's value: `W = ±D + (32 + q) m` (modulo `2^576`), divisible by `2^19`, its shift `R = W / 2^19`
below `2 m`, and `R mod m` is `±D / 2^19` modulo `m`, `0` when `m ∣ D`. -/
theorem fin_int9 {M : Nat} {D : Int} (hM0 : 0 < M) (hMo : M % 2 = 1) (hM : M < 2 ^ 521) (hD : |D| < 31 * M)
    (b : Prop) [Decidable b] {W q : Nat} (hWl : W < (2 ^ 64) ^ 9) (hq : q < 2 ^ 19)
    (hW : (W : Int) % (2 ^ 64) ^ 9 = ((if b then -D else D) + (q + 32) * M) % (2 ^ 64) ^ 9)
    (hdiv : ((if b then -D else D) + 32 * M + q * M) % 2 ^ 19 = 0) :
    W / 2 ^ 19 < 2 * M ∧ (M : Int) ∣ ((W / 2 ^ 19 % M : Nat) : Int) * 2 ^ 19 - (if b then -D else D) ∧
      ((M : Int) ∣ D → W / 2 ^ 19 % M = 0) := by
  generalize hS : (if b then -D else D) = S at hW hdiv ⊢
  have hSD : |S| = |D| := by rw [← hS]; split <;> simp
  have hS1 := (abs_lt.mp (hSD ▸ hD : |S| < 31 * (M : Int)))
  have hqM : q * M ≤ (2 ^ 19 - 1) * M := Nat.mul_le_mul_right _ (by omega)
  have hqM' : ((q * M : Nat) : Int) = (q : Int) * M := by push_cast; rfl
  have hF : (W : Int) = S + 32 * M + q * M := by
    have e : ((q + 32) * M : Int) = 32 * M + q * M := by ring
    rw [e, ← add_assoc] at hW
    rw [← hqM'] at hW ⊢
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hWl), Int.emod_eq_of_lt (by omega) (by omega)] at hW
    exact hW
  rw [← hqM'] at hdiv hF
  have hR : W % 2 ^ 19 = 0 := by omega
  have hR' := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hR)
  generalize W / 2 ^ 19 = R at hR' ⊢
  have hRi : (R : Int) * 2 ^ 19 = S + 32 * M + q * M := by
    rw [← hqM', ← hF]; exact_mod_cast hR'
  refine ⟨?_, ?_, fun hd => ?_⟩
  · rw [← hqM'] at hRi
    omega
  · have e := Nat.mod_add_div R M
    have e' : ((R % M : Nat) : Int) = R - M * (R / M : Nat) := by
      have : ((R % M : Nat) : Int) + M * (R / M : Nat) = R := by exact_mod_cast e
      linarith
    rw [e']
    exact ⟨32 + q - (R / M : Nat) * 2 ^ 19, by linear_combination hRi⟩
  · have hdS : (M : Int) ∣ S := by
      rw [← hS]; split
      · exact (Int.dvd_neg).mpr hd
      · exact hd
    have h2 : (M : Int) ∣ 2 ^ 19 * R := by
      rw [mul_comm, hRi]
      exact Int.dvd_add (Int.dvd_add hdS (Dvd.intro_left _ rfl)) (Dvd.intro_left _ rfl)
    have h3 := VG.Proof.Divstep52.odd_dvd_of_dvd_pow_mul (by exact_mod_cast hMo) 19 h2
    exact Nat.mod_eq_zero_of_dvd (by exact_mod_cast h3)

/-! ## The finish, whole -/

theorem val9_frame {s : State} {m m' : Mem} (h : Frame [areaW s] m m') {base : Addr} {C : Cfg} {Z : Nat}
    (hs : WS C s base Z) (hmo : C.mo + 72 ≤ Z) (amo : C.mo + 72 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) :
    val9 (fun i => (Wb m' base C.mo i).toNat) = val9 (fun i => (Wb m base C.mo i).toNat) :=
  val9_congr fun _ _ => wd_frameA h (dj_of hs (by omega) (by omega))

theorem finish_eq' (C : Cfg) : finish C = ((updStart ++ (List.range 11).flatMap updLimb) ++ stg) ++
    (wdc ++ ((ngA ++ ngB) ++ (rdA C ++ (rows C ++ (shl9 ++ ((csS ++ (csB C ++ csC C)) ++ endc C)))))) := by
  simp only [finish, List.append_assoc]

theorem W9v_keep {s t : State} {l : List Reg} (h : GKeep l s t) (hl : ∀ i, i < 9 → w i ∉ l) : W9v t = W9v s := by
  simp only [W9v, val9, h _ (hl 0 (by decide)), h _ (hl 1 (by decide)), h _ (hl 2 (by decide)),
    h _ (hl 3 (by decide)), h _ (hl 4 (by decide)), h _ (hl 5 (by decide)), h _ (hl 6 (by decide)),
    h _ (hl 7 (by decide)), h _ (hl 8 (by decide))]

private theorem natCast_modEq {a b N : Nat} (h : a % N = b % N) : Int.ModEq N a b := by
  show (a : Int) % N = (b : Int) % N
  rw [← Int.natCast_emod, ← Int.natCast_emod, h]

/-- The finish: from the last pass's lanes, `±d / 2^19 mod m` to `[out]`. -/
theorem fin_ok (C : Cfg) {P : PIn} {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hP : PassPre P s)
    (hb : sl s.mem (s.gpr .rdi) BIASC 64 = 0x8000000000000) {f D : Int} (hf : Rep11 (fun j => P.U.outW11 j 0) f)
    (hD : Rep11 (fun j => P.U.outW11 j 2) D) {M : Nat} (hMv : val9 (fun i => (Wb s.mem base C.mo i).toNat) = M)
    (hDb : |D| < 31 * M) (hM0 : 0 < M) (hMo : M % 2 = 1) (hM : M < 2 ^ 521)
    (hmi : (wd s.mem base C.minv).toNat * (wd s.mem base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1)
    (hfb : C.fb < 2 ^ 31) (hmo : C.mo + 72 ≤ Z) (hmi8 : C.minv + 8 ≤ Z) (hout : C.out + 72 ≤ Z)
    (amo : C.mo + 72 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (ami : C.minv + 8 ≤ C.fb ∨ C.fb + FRAME ≤ C.minv)
    (aout : C.out + 72 ≤ C.fb ∨ C.fb + FRAME ≤ C.out) :
    WP isa (.block (finish C)) s fun t =>
      t.gpr .rbp = s.gpr .rbp ∧ t.gpr .rbx = sl s.mem (s.gpr .rdi) SAV 64 ∧
      t.gpr .r12 = sl s.mem (s.gpr .rdi) (SAV + 8) 64 ∧ t.gpr .r13 = sl s.mem (s.gpr .rdi) (SAV + 16) 64 ∧
      t.gpr .r15 = sl s.mem (s.gpr .rdi) (SAV + 24) 64 ∧ t.gpr .rdi = s.gpr .rdi - BitVec.ofNat 64 C.fb ∧
      t.gpr .rsp = s.gpr .rsp ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ x, (∀ r ∈ [areaW s], ¬ r.Contains x 1) →
        (VG.Proof.Mont.ofs base x < C.out ∨ C.out + 72 ≤ VG.Proof.Mont.ofs base x) → t.mem x = s.mem x) ∧
      VG.Proof.Mont.wordsVal t.mem base C.out 9 < M ∧
      ((f = 1 ∨ f = -1) → (M : Int) ∣ (VG.Proof.Mont.wordsVal t.mem base C.out 9 : Int) * 2 ^ 19 - f * D) ∧
      ((M : Int) ∣ D → VG.Proof.Mont.wordsVal t.mem base C.out 9 = 0) := by
  have hF : FrameW s := hs.frame
  rw [finish_eq', WP.block_append_iff]
  refine (fs_ok P.U hF hP.2.1 hP.2.2.1).mono fun t1 ⟨g1, rd1, wr1, fr1, sj1, so1⟩ => ?_
  have hs1 := hs.of (by rw [g1]) wr1
  have hF1 := hs1.frame
  have di1 : t1.gpr .rdi = s.gpr .rdi := by rw [g1]
  rw [WP.block_append_iff]
  refine (wdc_ok hF1 (L := fun j => P.U.outW11 j 2) (fun j hj => by rw [di1]; exact sj1 j hj 2 (by decide))
    (by rw [di1, so1 BIASC 64 (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))]; exact hb)).mono
    fun t2 ⟨w2, g2, r2, m2⟩ => ?_
  have di2 : t2.gpr .rdi = s.gpr .rdi := by rw [g2 .rdi (by decide), di1]
  have hs2 := hs1.of (g2 .rdi (by decide)) (restM_wr r2)
  have hF2 := hs2.frame
  rw [WP.block_append_iff]
  refine (ngc_ok hF2 (F0 := P.U.outW11 0 0) (by
    rw [m2, di2, show STG = STG + 32 * 0 + 8 * 0 from rfl]; exact sj1 0 (by decide) 0 (by decide))).mono
    fun t3 ⟨v3, g3, r3, m3⟩ => ?_
  have hs3 := hs2.of (g3 .rdi (by decide)) (restM_wr r3)
  rw [WP.block_append_iff]
  refine (rdA_ok C hs3 (by omega) hmi8).mono fun t4 ⟨v4, cf4, of4, g4, r4, m4⟩ => ?_
  have hs4 := hs3.of (g4 .rdi (by decide)) (restM_wr r4)
  rw [WP.block_append_iff]
  refine (rows_ok C hs4 hmo cf4 of4).mono fun t5 ⟨v5, g5, r5, m5⟩ => ?_
  have hs5 := hs4.of (g5 .rdi (by decide)) (restM_wr r5)
  rw [WP.block_append_iff]
  refine (shl9_ok t5).mono fun t6 ⟨v6, g6, r6, m6⟩ => ?_
  have hs6 := hs5.of (g6 .rdi (by decide)) (restM_wr r6)
  -- the memory read: as at `t1`, `m` and `m'` as at `s`
  have e41 : t4.mem = t1.mem := by rw [m4, m3, m2]
  have e61 : t6.mem = t1.mem := by rw [m6, m5, e41]
  have eM4 : val9 (fun i => (Wb t4.mem base C.mo i).toNat) = M := by
    rw [e41, val9_frame fr1 hs hmo amo, hMv]
  have eM6 : val9 (fun i => (Wb t6.mem base C.mo i).toNat) = M := by
    rw [e61, val9_frame fr1 hs hmo amo, hMv]
  have eMi : wd t3.mem base C.minv = wd s.mem base C.minv := by
    rw [m3, m2]; exact wd_frameA fr1 (dj_of hs hmi8 ami)
  have eM0 : wd t3.mem base C.mo = wd s.mem base C.mo := by
    rw [m3, m2]; exact wd_frameA fr1 (dj_of hs (by omega) (by omega))
  rw [eMi, eM0] at v4
  rw [eM4] at v5
  -- the value
  have hW2 : Int.ModEq ((2 ^ 64) ^ 9) (W9v t2) D := by
    have e : W9v t2 = val9 fun i => (WV9 (fun j => P.U.outW11 j 2) i).toNat := by
      simp only [W9v, val9, w2 0 (by decide), w2 1 (by decide), w2 2 (by decide), w2 3 (by decide),
        w2 4 (by decide), w2 5 (by decide), w2 6 (by decide), w2 7 (by decide), w2 8 (by decide)]
    show (W9v t2 : Int) % _ = D % _
    rw [e, WV9_val _ hD.1, hD.2]
  have hW3 : Int.ModEq ((2 ^ 64) ^ 9) (W9v t3)
      (if (P.U.outW11 0 0).toNat / 2 % 2 = 1 then -D else D) := by
    split_ifs with hc
    · simp only [hc, ↓reduceIte] at v3; exact (v3 : Int.ModEq _ _ _).trans hW2.neg
    · simp only [hc, ↓reduceIte] at v3; exact (v3 : Int.ModEq _ _ _).trans hW2
  have e43 : W9v t4 = W9v t3 := W9v_keep g4 (by decide)
  generalize hq : (wd s.mem base C.mo <<< 5 + t3.gpr .r8).toNat * (wd s.mem base C.minv).toNat % 2 ^ 19 = q at v4
  have hq19 : q < 2 ^ 19 := by rw [← hq]; exact Nat.mod_lt _ (by decide)
  rw [v4, e43] at v5
  have hW5 : Int.ModEq ((2 ^ 64) ^ 9) (W9v t5)
      ((if (P.U.outW11 0 0).toNat / 2 % 2 = 1 then -D else D) + (q + 32) * M) := by
    have h := natCast_modEq v5
    push_cast at h
    exact h.trans (hW3.add_right _)
  -- the reduction divides exactly
  have hr8 : W9v t3 % 2 ^ 64 = (t3.gpr .r8).toNat := by
    have := (t3.gpr .r8).isLt
    simp only [W9v, val9, w, W9, List.getD_cons_zero, List.getD_cons_succ]
    omega
  have hm0 : M % 2 ^ 64 = (wd s.mem base C.mo).toNat := by
    rw [← hMv]
    have := (wd s.mem base C.mo).isLt
    simp only [val9, Wb, Nat.mul_zero, Nat.add_zero]
    omega
  have hw0 : (W9v t3 + 32 * M) % 2 ^ 64 = (wd s.mem base C.mo <<< 5 + t3.gpr .r8).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hdiv0 := div19 hw0 hm0 hmi
  rw [Nat.mul_comm (wd s.mem base C.minv).toNat, hq] at hdiv0
  have hdiv : ((if (P.U.outW11 0 0).toNat / 2 % 2 = 1 then -D else D) + 32 * M + q * M) % 2 ^ 19 = 0 := by
    have hd : (2 : Int) ^ 19 ∣ (2 ^ 64) ^ 9 :=
      (pow_dvd_pow 2 (show 19 ≤ 64 by decide)).trans (dvd_pow_self _ (by decide))
    have h3 : (W9v t3 : Int) % 2 ^ 19 = (if (P.U.outW11 0 0).toNat / 2 % 2 = 1 then -D else D) % 2 ^ 19 := by
      have := congrArg (· % (2 ^ 19 : Int)) (show (W9v t3 : Int) % _ = _ % _ from hW3)
      simp only [Int.emod_emod_of_dvd _ hd] at this
      exact this
    have hc : ((q * M : Nat) : Int) = (q : Int) * M := by push_cast; rfl
    rw [← hc]
    generalize q * M = QM at hdiv0 ⊢
    generalize (if (P.U.outW11 0 0).toNat / 2 % 2 = 1 then -D else D) = S at h3 ⊢
    omega
  obtain ⟨hR, hRv, hR0⟩ := fin_int9 hM0 hMo hM hDb ((P.U.outW11 0 0).toNat / 2 % 2 = 1) (W9v_lt t5) hq19 hW5 hdiv
  rw [← v6] at hR hRv hR0
  rw [WP.block_append_iff]
  refine (csc_ok C hs6 hmo hout amo (by rw [eM6]; exact hR)).mono fun t7 ⟨v7, ⟨m1, f7, o7, so7⟩, g7, r7⟩ => ?_
  rw [eM6] at v7
  have hs7 := hs6.of (g7 .rdi (by decide)) (restM_wr r7)
  refine (endc_ok C hs7.frame hfb).mono fun t ⟨b2, b3, b4, b5, b7, g8, m8, rd8, wr8⟩ => ?_
  have rr : ∀ {a b : State}, restM a = restM b → a.rd = b.rd := fun h => congrArg (fun x => x.2.2.2.2.2.2.2.1) h
  have di6 : t6.gpr .rdi = s.gpr .rdi := by
    rw [g6 .rdi (by decide), g5 .rdi (by decide), g4 .rdi (by decide), g3 .rdi (by decide), di2]
  have di7 : t7.gpr .rdi = s.gpr .rdi := by rw [g7 .rdi (by decide), di6]
  have hz := hs.nowrap
  have hfZ := hs.fbZ
  have aout' : C.out + 72 ≤ C.fb ∨ C.fb + FRAME ≤ C.out := aout
  have hA : areaW t6 = areaW s := by simp only [areaW, di6]
  rw [hA] at f7
  have slk : ∀ o, (o + 8 ≤ X0 ∨ STG + 352 ≤ o) ∧ o + 8 ≤ FRAME →
      sl t7.mem (t7.gpr .rdi) o 64 = sl s.mem (s.gpr .rdi) o 64 := fun o ho => by
    have ew : ∀ m : Mem, sl m (s.gpr .rdi) o 64 = VG.Proof.Mont.word m base (C.fb + o) := fun m => by
      rw [sl, hs.rdi, Offset.add_add]
    simp only [X0, STG, FRAME] at ho
    rw [di7, ew, o7.word (d := C.fb + o) (by simp only [FRAME] at aout' ⊢; omega)
      (by simp only [FRAME] at hfZ ⊢; omega), ← ew, ← di6,
      so7 o 64 (by decide) (by omega) (by simp only [WD]; omega), e61, di6,
      so1 o 64 (by decide) (by omega) (by simp only [X0]; omega) (by simp only [STG]; omega)]
  refine ⟨by rw [g8 .rbp (by decide), g7 .rbp (by decide), g6 .rbp (by decide), g5 .rbp (by decide),
      g4 .rbp (by decide), g3 .rbp (by decide), g2 .rbp (by decide), g1], by rw [b2, slk SAV (by decide)],
    by rw [b3, slk (SAV + 8) (by decide)], by rw [b4, slk (SAV + 16) (by decide)],
    by rw [b5, slk (SAV + 24) (by decide)], by rw [b7, di7], ?_, ?_, ?_, fun x hx ho => ?_, ?_, fun h1 => ?_,
    fun hd => ?_⟩
  · rw [g8 .rsp (by decide), g7 .rsp (by decide), g6 .rsp (by decide), g5 .rsp (by decide), g4 .rsp (by decide),
      g3 .rsp (by decide), g2 .rsp (by decide), g1]
  · rw [rd8, rr r7, rr r6, rr r5, rr r4, rr r3, rr r2, rd1]
  · rw [wr8, restM_wr r7, restM_wr r6, restM_wr r5, restM_wr r4, restM_wr r3, restM_wr r2, wr1]
  · rw [m8, o7 x ho, f7 x hx, e61]
    exact fr1 x hx
  · rw [m8, v7]; exact Nat.mod_lt _ hM0
  · rw [m8, v7]
    have hb' := rep_bit11 hf h1
    rcases h1 with rfl | rfl
    · have : ¬ (P.U.outW11 0 0).toNat / 2 % 2 = 1 := fun h => by have := hb'.mp h; omega
      simp only [this, ↓reduceIte] at hRv
      simpa using hRv
    · have : (P.U.outW11 0 0).toNat / 2 % 2 = 1 := hb'.mpr rfl
      simp only [this, ↓reduceIte] at hRv
      simpa using hRv
  · rw [m8, v7]; exact hR0 hd

end VG.Proof.Weierstrass.X86_64.Inv52W9
