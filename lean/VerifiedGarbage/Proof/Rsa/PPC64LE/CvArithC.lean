module

public import VerifiedGarbage.Proof.Rsa.PPC64LE.CvArithA
public import VerifiedGarbage.Proof.Rsa.PPC64LE.KcMath
import VerifiedGarbage.Proof.Rsa.PPC64LE.KeyDiv
import VerifiedGarbage.Proof.Rsa.PPC64LE.KeyBits
import VerifiedGarbage.Proof.Rsa.PPC64LE.MontKey
import VerifiedGarbage.Proof.Rsa.PPC64LE.IbOps
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Rsa.PPC64LE.DivN
public import VerifiedGarbage.Proof.Rsa.PPC64LE.CvTail
public import VerifiedGarbage.Proof.Rsa.PPC64LE.InvCall
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Mem

/-!
# `vg_rsa_crt_values` on PPC64LE: the arithmetic, `d` divided by `p - 1` and `q - 1`

`divD_ok`: `d` divided by a copy of `[a]` (`p` or `q`) with its low bit
cleared, the remainder in `[r]`. `partC_ok`: both, and the inverse's tail.
-/

@[expose] public section

namespace VG.Proof.Rsa.PPC64LE.CrtValues

open VG VG.PPC64LE VG.Proof.Mont VG.Proof.Bignum.PPC64LE VG.Proof.Rsa.PPC64LE.Keys
open VG.Impl.Rsa.PPC64LE.Keys (seqs copy clrLow aNM)
open VG.Impl.Rsa.PPC64LE.CrtValues (aQ aP aDQ aDD aDT aDR2 aDR3 aD aDR nArr divB divBy divW divsW shape tail saveR24 loadR24)
open VG.Proof.Rsa.KeyWorkspace (arr S num slot)

/-- `divB len a r`: `d` divided by `[a]` with its low bit cleared, bit-serial, into `[r]`. -/
theorem divD_ok {s : State} {B : Addr} {Z w a r : Nat} (h : Ws s B Z w nArr)
    (ha : a = aP ∨ a = aQ) (hr : r = aDR2 ∨ r = aDR3)
    (top : w32 s.mem B (arr w aDD + 4 * w) = 0) {len : Reg} (hlen : len = .r20 ∨ len = .r22) {L : Nat}
    (hl : s.gpr len = BitVec.ofNat 64 L) (hL1 : 1 ≤ L) (hL : L < 2 ^ 32) (hlt : num s.mem B w a < 2 ^ (8 * L)) :
    WP isa (seqs (divB len a r)) s fun t => Ws t B Z w nArr ∧
      KeyWorkspace.Keep B w [aDQ, aDD, r, aDT, aDR, aDR3] [] s.mem t.mem ∧
      (0 < 2 * (num s.mem B w a / 2) →
        num t.mem B w r = num s.mem B w aD % (2 * (num s.mem B w a / 2))) ∧
      w32 t.mem B (arr w aDD + 4 * w) = 0 ∧ Keep (.r11 :: .r12 :: stepRegs) s t := by
  have hS : S w = 4 * (w + 2) := rfl
  have nw := h.nowrap
  obtain fit : ∀ j < nArr, arr w j + S w ≤ 2 ^ 64 := fun j hj => h.fit64 hj
  obtain ha' : a < nArr ∧ a ≠ aDQ ∧ a ≠ aDD ∧ a ≠ aDT ∧ a ≠ aD := by
    rcases ha with rfl | rfl <;> decide
  obtain hr' : r < nArr ∧ r ≠ aDQ ∧ r ≠ aDD ∧ r ≠ aDT ∧ r ≠ aD ∧ r ≠ a := by
    rcases hr with rfl | rfl <;> rcases ha with rfl | rfl <;> decide
  obtain ⟨a1, a2, a3, a4, a5⟩ := ha'
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr'
  unfold divB
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono (copy_ok h (by decide) (by decide) (by decide) (by decide)) fun t1 ⟨h1, k1, v1, x1, _⟩ => ?_
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono (copy_ok h1 (by decide) a1 (by decide) (Ne.symm a3)) fun t2 ⟨h2, k2, v2, x2, top2⟩ => ?_
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  refine clrLow_ok h2 (by decide) (by decide) fun t30 h30 k30 v30 x30 top30 => ?_
  obtain hl0 : len ≠ .r0 := by rcases hlen with rfl | rfl <;> decide
  obtain l30 : t30.gpr len = BitVec.ofNat 64 L := by
    rcases hlen with rfl | rfl <;>
      rw [x30.gpr _ (by decide), x2.gpr _ (by decide), x1.gpr _ (by decide), hl]
  refine WP.mono (WP.keep [.r12] (Q := fun x => x.gpr .r12 = BitVec.ofNat 64 L ∧ x.mem = t30.mem)
    (by prun [l30, exec_addi hl0 (show 0 < 2 ^ 15 by decide), BitVec.add_zero]) (by cases len <;> decide))
    fun t3 ⟨⟨t12, tm⟩, k12⟩ => ?_
  obtain h3 : Ws t3 B Z w nArr := h30.of_keep k12
  have k3 := k30
  rw [← tm] at k3
  obtain v3 : num t3.mem B w aDD = 2 * (num t2.mem B w aDD / 2) := by rw [tm]; exact v30
  obtain x3 := x30.trans k12
  obtain topd : w32 t3.mem B (arr w aDD + 4 * w) = 0 := by
    rw [tm, top30, top2, KeyWorkspace.Keep.word k1 (i := w) (by omega_arith) (by decide) (by simp)
      (fit _ (by decide)), top]
  obtain a1'' : num t1.mem B w a = num s.mem B w a := k1.num (by simp; exact Ne.symm a2) (by simp) (fit _ a1)
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono (divPCall_ok h3 (j := aDQ) (L := aDR3) (by decide) (by decide) (by decide) (by decide)
    (by exact topd) t12 hL1 hL (by rw [show aDQ + 2 = aDD from rfl, v3, v2, a1'']; omega_arith))
    fun t4 ⟨h4, k4, x4, v4⟩ => ?_
  simp only [show aDQ + 2 = aDD from rfl, show aDQ + 1 = aDR from rfl, show aDQ + 3 = aDT from rfl] at k4 v4
  rw [show ∀ x : Prog isa, seqs [x] = x from fun _ => rfl]
  refine WP.mono (copy_ok h4 r1 (by decide) (by decide) (by rcases hr with rfl | rfl <;> decide))
    fun t ⟨h5, k5, v5, x5, top5⟩ => ?_
  obtain a1' : num t1.mem B w a = num s.mem B w a := k1.num (by simp; exact Ne.symm a2) (by simp) (fit _ a1)
  obtain dd3 : num t3.mem B w aDD = 2 * (num s.mem B w a / 2) := by rw [v3, v2, a1']
  obtain dq3 : num t3.mem B w aDQ = num s.mem B w aD := by
    rw [k3.num (by decide) (by simp) (fit _ (by decide)), k2.num (by decide) (by simp) (fit _ (by decide)), v1]
  refine ⟨h5, ?_, fun hP => ?_, ?_, ((((x1.trans x2).trans x3).trans x4).trans x5).mono (by decide)⟩
  · exact k1.mono.trans (k2.mono.trans (k3.mono.trans (k4.mono.trans k5.mono)))
  · obtain ⟨-, vr⟩ := v4 (by rw [dd3]; exact hP)
    rw [dd3, dq3] at vr
    obtain hlt : num1 t4.mem B w aDR < 2 ^ (32 * w) := by
      rw [vr]
      obtain h1 : num s.mem B w a < 2 ^ (32 * w) := val32_lt _ _ _ _
      obtain h2 := Nat.mod_lt (num s.mem B w aD) hP
      omega_arith
    rw [v5, num_of_num1 hlt, vr]
  · rw [KeyWorkspace.Keep.word k5 (i := w) (by omega_arith) (by simp; exact r3) (by simp) (fit _ (by decide)),
      KeyWorkspace.Keep.word k4 (i := w) (by omega_arith) (by simp; decide) (by simp) (fit _ (by decide)), topd]

/-- `d` divided by `[a]` with its low bit cleared, by words, into `[r]`, for
`w = 4 wd`: exact when the divisor's top word (of `wd`) is not zero. -/
theorem divWD_ok {s : State} {B : Addr} {Z w a r : Nat} (h : Ws s B Z w nArr)
    (ha : a = aP ∨ a = aQ) (hr : r = aDR2 ∨ r = aDR3)
    (hw : w = 4 * (w / 4)) (hw16 : 16 ≤ w) (hlt : num s.mem B w a < 2 ^ (64 * (w / 4))) :
    WP isa (seqs (divW a r)) s fun t => Ws t B Z w nArr ∧
      KeyWorkspace.Keep B w [aDD, r, aDR, aDT, aDQ] [] s.mem t.mem ∧
      (2 ^ (64 * (w / 4 - 1)) ≤ 2 * (num s.mem B w a / 2) →
        num t.mem B w r = num s.mem B w aD % (2 * (num s.mem B w a / 2))) ∧ Keep tailRegs s t :=
  WP.mono (divBy_ok (g := fun n => 2 * (n / 2)) h (fun t ht => by
      rw [← List.append_nil (clrLow aDD)]
      exact clrLow_ok ht (by decide) (by decide) fun u hu ku vu xu _ => WP.block_nil ⟨hu, ku, vu, xu⟩)
    (by rcases ha with rfl | rfl <;> decide) (by rcases ha with rfl | rfl <;> decide)
    (by rcases hr with rfl | rfl <;> decide) (by rcases hr with rfl | rfl <;> decide) hw (by omega_using [hw16]))
    fun _ ⟨ht, k, v, x⟩ => ⟨ht, k, v (by omega_using [hlt]), x⟩

/-- `r24` in `aNM`'s first doubleword. -/
theorem saveR24_ok {s : State} {B : Addr} {Z w : Nat} (h : Ws s B Z w nArr) :
    WP isa saveR24 s fun t => Ws t B Z w nArr ∧ KeyWorkspace.Keep B w [aNM] [] s.mem t.mem ∧
      t.mem.readW (lrAt B w) 64 = s.gpr .r24 ∧ Keep [.r5] s t := by
  have fit : arr w aNM + S w ≤ 2 ^ 64 := h.fit64 (by decide)
  have hS : 8 ≤ S w := by simp only [S]; omega_using []
  have hZ : arr w aNM + 8 ≤ Z := Nat.le_trans (Nat.add_le_add_left hS _) (h.arr_fit (j := aNM) (by decide))
  refine ptr_ok h (by decide) (by decide) (by decide) (by decide) ?_
  have hst : InRegions (s.write .r5 (off B (arr w aNM))).wr
      ((s.write .r5 (off B (arr w aNM))).gpr .r5 + BitVec.ofNat 64 0) 8 := by
    simp only [gpr_write, ite_true, wr_write, BitVec.add_zero]
    exact h.scr.st (d := arr w aNM) hZ
  refine WP.mono (Q := fun t : State => t.mem = s.mem.writeW (lrAt B w) (s.gpr .r24) ∧ Keep [.r5] s t) ?_ fun t ⟨m, k⟩ => ?_
  · prun [exec_store_d (show Reg.r5 ≠ .r0 by decide) (by decide) hst]
    refine ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    simp only [List.mem_singleton] at hr
    simp [gpr_write, hr]
  · refine ⟨h.of_keep k, ?_, by rw [m, Mem.readW_writeW_self64], k⟩
    rw [m]
    refine KeyWorkspace.Keep.of_arr (o := aNM) (d := 0) (n := 8) ?_ hS List.mem_cons_self
    rw [Nat.add_zero]; exact writeW_outside _ _ _ (by omega_using [fit, hS])

/-- `r24` back. -/
theorem loadR24_ok {s : State} {B : Addr} {Z w : Nat} (h : Ws s B Z w nArr) :
    WP isa loadR24 s fun t => t.gpr .r24 = s.mem.readW (lrAt B w) 64 ∧ t.mem = s.mem ∧ Keep [.r5, .r24] s t := by
  have hS : 8 ≤ S w := by simp only [S]; omega_using []
  have hZ : arr w aNM + 8 ≤ Z := Nat.le_trans (Nat.add_le_add_left hS _) (h.arr_fit (j := aNM) (by decide))
  refine ptr_ok h (by decide) (by decide) (by decide) (by decide) ?_
  have hrd : InRegions ((s.write .r5 (off B (arr w aNM))).rd ++ (s.write .r5 (off B (arr w aNM))).wr)
      ((s.write .r5 (off B (arr w aNM))).gpr .r5 + BitVec.ofNat 64 0) 8 := by
    simp only [gpr_write, ite_true, rd_write, wr_write, BitVec.add_zero]
    exact h.scr.ld (d := arr w aNM) hZ
  refine WP.cons (exec_load_d (show Reg.r5 ≠ .r0 by decide) (by decide) hrd) (WP.block_nil ⟨?_, rfl, ?_⟩)
  · simp only [gpr_write, ite_true, BitVec.add_zero]; rfl
  · refine ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [gpr_write, hr.1, hr.2]

/-- The divisions of `arith`: `shape`, then both by words or both bit-serial. -/
def partC : List (Prog isa) :=
  [.block shape, .ite (.zero .d .r0) divsW
    (seqs (divB .r20 aP aDR2 ++ divB .r22 aQ aDR3))]

/-- `partC`: `d mod (p - 1)` in `aDR2` and `d mod (q - 1)` in `aDR3`, exact but by
words for a balanced key, where the divisor's top word must not be zero. -/
theorem partC_ok {s : State} {B : Addr} {Z w pL qL : Nat} (h : Ws s B Z w nArr)
    (top : w32 s.mem B (arr w aDD + 4 * w) = 0) (h20 : s.gpr .r20 = BitVec.ofNat 64 pL)
    (h22 : s.gpr .r22 = BitVec.ofNat 64 qL) (hpL : 1 ≤ pL) (hqL : 1 ≤ qL) (hpw : pL < 2 ^ 32) (hqw : qL < 2 ^ 32)
    (hP : num s.mem B w aP < 2 ^ (8 * pL)) (hQ : num s.mem B w aQ < 2 ^ (8 * qL)) :
    WP isa (seqs partC) s fun t => Ws t B Z w nArr ∧
      KeyWorkspace.Keep B w [aDQ, aDD, aDR2, aDT, aDR3, aDR, aNM, aD, 3] [] s.mem t.mem ∧
      (KeyCheck.Shape w pL qL → num s.mem B w 3 < num s.mem B w 8 → num s.mem B w 8 < 2 ^ (64 * (w / 4)) →
        2 ^ (64 * (w / 4 - 1)) ≤ num s.mem B w 8 →
        num t.mem B w 3 = num s.mem B w 3 * 2 ^ (5 * (3 * (w / 4) + 2)) % num s.mem B w 8) ∧
      (¬ KeyCheck.Shape w pL qL → num t.mem B w 3 = num s.mem B w 3) ∧
      (0 < 2 * (num s.mem B w aP / 2) → (KeyCheck.Shape w pL qL → 2 ^ (64 * (w / 4 - 1)) ≤ 2 * (num s.mem B w aP / 2)) →
        num t.mem B w aDR2 = num s.mem B w aD % (2 * (num s.mem B w aP / 2))) ∧
      (0 < 2 * (num s.mem B w aQ / 2) → (KeyCheck.Shape w pL qL → 2 ^ (64 * (w / 4 - 1)) ≤ 2 * (num s.mem B w aQ / 2)) →
        num t.mem B w aDR3 = num s.mem B w aD % (2 * (num s.mem B w aQ / 2))) ∧
      Keep [.r0, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12] s t := by
  have := h.wle
  obtain fit : ∀ j < nArr, arr w j + S w ≤ 2 ^ 64 := fun j hj => h.fit64 hj
  unfold partC
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono (shape_ok h.r29 h20 h22 (by omega_using [this]) hpw hqw) fun s1 ⟨z1, m1, k1⟩ => ?_
  obtain h1 := h.of_keep k1
  obtain g1 : ∀ x ∈ [Reg.r20, .r22], s1.gpr x = s.gpr x := fun x hx => k1.gpr x (by revert x hx; decide)
  rw [show ∀ x : Prog isa, seqs [x] = x from fun _ => rfl]
  refine WP.ite (s1.gpr .r0 == 0) (eval_zero s1 .r0) (fun hz => ?_) (fun hz => ?_)
  · -- By words: the divisions, then the inverse's tail.
    obtain ⟨p8, hpw2, hpq, p32⟩ := z1.1 (by simpa using hz)
    obtain hw : w = 4 * (w / 4) := by omega_using [p8, hpw2]
    obtain hw16 : 16 ≤ w := by omega_using [hpw2, p32]
    obtain hs : KeyCheck.Shape w pL qL := ⟨p8, hpw2, hpq, p32⟩
    unfold divsW
    rw [wp_seqs_cons (by simp [divW, divBy])]
    refine WP.mono (saveR24_ok h1) fun t0 ⟨h0, K0, l0, x0⟩ => ?_
    rw [m1] at K0
    obtain n0 : ∀ j < nArr, j ≠ aNM → num t0.mem B w j = num s.mem B w j := fun j hj hn =>
      K0.num (by simp; exact Ne.symm hn) (by simp) (fit _ hj)
    rw [wp_seqs_append (by simp [divW, divBy]) (by simp [divW, divBy])]
    refine WP.mono (divWD_ok h0 (.inl rfl) (.inl rfl) hw hw16
      (by rw [n0 aP (by decide) (by decide), show 64 * (w / 4) = 8 * pL by omega_using [p8, hpw2]]; exact hP))
      fun t2 ⟨h2, k2, v2, x2⟩ => ?_
    obtain n2 : ∀ j < nArr, j ≠ aNM → j ∉ [aDD, aDR2, aDR, aDT, aDQ] → num t2.mem B w j = num s.mem B w j :=
      fun j hj hn hm => (k2.num (fun k hk (e : k = j) => hm (e ▸ hk)) (by simp) (fit _ hj)).trans (n0 j hj hn)
    rw [wp_seqs_append (by simp [divW, divBy]) (by simp)]
    refine WP.mono (divWD_ok h2 (.inr rfl) (.inr rfl) hw hw16
      (by rw [n2 aQ (by decide) (by decide) (by decide), show 64 * (w / 4) = 8 * qL by omega_using [p8, hpw2, hpq]]
          exact hQ)) fun t3 ⟨h3, k3, v3, x3⟩ => ?_
    obtain n3 : ∀ j < nArr, j ≠ aNM → j ∉ [aDD, aDR2, aDR, aDT, aDQ] → j ∉ [aDD, aDR3, aDR, aDT, aDQ] →
        num t3.mem B w j = num s.mem B w j :=
      fun j hj hn hm hm' => (k3.num (fun k hk (e : k = j) => hm' (e ▸ hk)) (by simp) (fit _ hj)).trans (n2 j hj hn hm)
    rw [wp_seqs_cons (List.cons_ne_nil _ _)]
    refine WP.mono (tail_ok h3 hw (by omega_using [hw16])) fun t4 ⟨h4, k4, v4, x4⟩ => ?_
    simp only [show VG.Impl.Rsa.PPC64LE.InvBatch.aY = 3 from rfl, show VG.Impl.Rsa.PPC64LE.InvBatch.aMin = 8 from rfl] at v4
    rw [n3 3 (by decide) (by decide) (by decide) (by decide), n3 8 (by decide) (by decide) (by decide) (by decide)] at v4
    refine WP.mono (loadR24_ok h4) fun t ⟨r5, m5, x5⟩ => ?_
    obtain l4 : t.gpr .r24 = s.gpr .r24 := by
      rw [r5, keep_lrAt k4 (by decide) (fit _ (by decide)), keep_lrAt k3 (by decide) (fit _ (by decide)),
        keep_lrAt k2 (by decide) (fit _ (by decide)), l0, k1.gpr _ (by decide)]
    obtain X : Keep tailRegs s t := (((((k1.trans x0).trans x2).trans x3).trans x4).trans x5).mono (by decide)
    refine ⟨h4.of_keep x5, ?_, fun _ a b c => by rw [m5]; exact v4 a b c, fun hn => absurd hs hn, fun _ hb => ?_,
      fun _ hb => ?_, ⟨fun r hr => ?_, X.rd, X.wr, X.sp, X.lr⟩⟩
    · rw [m5]
      exact (K0.mono (by decide)).trans ((k2.mono (by decide)).trans ((k3.mono (by decide)).trans (k4.mono (by decide))))
    · rw [m5, k4.num (by decide) (by simp) (fit _ (by decide)), k3.num (by decide) (by simp) (fit _ (by decide)),
        v2 (by rw [n0 aP (by decide) (by decide)]; exact hb hs), n0 aP (by decide) (by decide),
        n0 aD (by decide) (by decide)]
    · rw [m5, k4.num (by decide) (by simp) (fit _ (by decide)),
        v3 (by rw [n2 aQ (by decide) (by decide) (by decide)]; exact hb hs), n2 aQ (by decide) (by decide) (by decide),
        n2 aD (by decide) (by decide) (by decide)]
    · by_cases e : r = .r24
      · rw [e, l4]
      · exact X.gpr r fun h' => hr (by
          rcases List.mem_cons.mp h' with h' | h'
          exacts [absurd h' e, h'])
  · -- Bit-serial.
    rw [wp_seqs_append (by simp [divB]) (by simp [divB])]
    refine WP.mono (divD_ok h1 (.inl rfl) (.inl rfl) (by rw [m1]; exact top) (len := .r20) (.inl rfl)
      ((g1 .r20 (by decide)).trans h20) hpL hpw (by rw [m1]; exact hP)) fun t2 ⟨h2, k2, v2, top2, x2⟩ => ?_
    obtain q2 : num t2.mem B w aQ = num s.mem B w aQ := by
      rw [k2.num (by decide) (by simp) (fit _ (by decide)), m1]
    refine WP.mono (divD_ok h2 (.inr rfl) (.inr rfl) top2 (len := .r22) (.inr rfl)
      (by rw [x2.gpr _ (by decide), g1 .r22 (by decide), h22]) hqL hqw (by rw [q2]; exact hQ))
      fun t ⟨h3, k3, v3, _, x3⟩ => ?_
    obtain d2 : num t2.mem B w aD = num s.mem B w aD := by
      rw [k2.num (by decide) (by simp) (fit _ (by decide)), m1]
    obtain hs : ¬ KeyCheck.Shape w pL qL := fun hs => by simp [z1.2 hs] at hz
    refine ⟨h3, ?_, fun h' => absurd h' hs, fun _ => ?_, fun h0 _ => ?_, fun h0 _ => ?_,
      ((k1.trans x2).trans x3).mono (by decide)⟩
    · rw [← m1]; exact (k2.mono (by decide) (by simp)).trans (k3.mono (by decide) (by simp))
    · rw [k3.num (by decide) (by simp) (fit _ (by decide)), k2.num (by decide) (by simp) (fit _ (by decide)), m1]
    · rw [k3.num (by decide) (by simp) (fit _ (by decide)), v2 (by rw [m1]; exact h0), m1]
    · rw [v3 (by rw [q2]; exact h0), d2, q2]

end VG.Proof.Rsa.PPC64LE.CrtValues
