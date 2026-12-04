module

public import VerifiedGarbage.Proof.MlKem.X86_64.ZNtt
public import VerifiedGarbage.Proof.MlKem.X86_64.EncMul
public import VerifiedGarbage.Proof.MlKem.X86_64.RowY
import VerifiedGarbage.Proof.MlKem.X86_64.VLay
import VerifiedGarbage.Proof.MlKem.X86_64.AccY
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.MlKem.X86_64.AddSub
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.Offset

@[expose] public section

namespace VG.Proof.MlKem.X86_64.Z

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Z
open VG.Spec.MlKem (Zq Poly multiplyNTTs)
open VG.Proof.MlKem (gamma)

/-! ## A product and its reduction -/

theorem zc_pair : ∀ t < 128, zc (132 + t) * 169 % 3329 = 2285 * gammas.getD t 0 % 3329 := by decide +kernel

theorem κ_pair {t : Nat} (ht : t < 128) : κ (132 + t) = κ 131 * gamma t := by
  apply Fin.ext
  rw [val_mul, ← gammas_getD ht]
  exact zc_pair t ht

theorem κ_R : (κ 131).val = 2285 := by decide

/-- `vpmaddwd` of two canonical words and two factors. -/
theorem madd_rep {f0 f1 a0 a1 : BitVec 16} {x0 x1 y0 y1 : Zq} (h0 : f0.toNat = x0.val) (h1 : f1.toNat = x1.val)
    (g0 : Rep 1 a0 y0) (g1 : Rep 1 a1 y1) :
    RepD 2 (mulWordsSigned f0 a0 + mulWordsSigned f1 a1) (x0 * y0 + x1 * y1) := by
  obtain ⟨F0, F0l, F0h⟩ := W.toInt_lt_q h0
  obtain ⟨F1, F1l, F1h⟩ := W.toInt_lt_q h1
  obtain ⟨A0l, A0h, A0⟩ := g0
  obtain ⟨A1l, A1h, A1⟩ := g1
  have p0 := mul_qq (a := a0.toInt) (b := f0.toInt) (by omega_using [A0l]) (by omega_using [A0h]) F0l F0h
  have p1 := mul_qq (a := a1.toInt) (b := f1.toInt) (by omega_using [A1l]) (by omega_using [A1h]) F1l F1h
  rw [Int.mul_comm] at p0 p1
  have S := toInt_add32 (a := mulWordsSigned f0 a0) (b := mulWordsSigned f1 a1)
    (by rw [W.toInt_mulWordsSigned, W.toInt_mulWordsSigned]; omega_using [p0, p1])
    (by rw [W.toInt_mulWordsSigned, W.toInt_mulWordsSigned]; omega_using [p0, p1])
  rw [W.toInt_mulWordsSigned, W.toInt_mulWordsSigned] at S
  refine ⟨by rw [S]; omega_using [p0, p1], by rw [S]; omega_using [p0, p1], ?_⟩
  have v1 : ((x0 * y0 + x1 * y1).val : Int) = ((x0.val : Int) * y0.val + x1.val * y1.val) % 3329 := by
    rw [val_add', val_mul, val_mul, ← Nat.add_mod]; exact Int.natCast_emod _ _
  obtain ⟨k0, e0⟩ : ∃ k, a0.toInt = y0.val + 3329 * k := ⟨(a0.toInt - y0.val) / 3329, by omega_using [A0]⟩
  obtain ⟨k1, e1⟩ : ∃ k, a1.toInt = y1.val + 3329 * k := ⟨(a1.toInt - y1.val) / 3329, by omega_using [A1]⟩
  rw [S, v1, F0, F1, e0, e1, show (x0.val : Int) * (y0.val + 3329 * k0) + x1.val * (y1.val + 3329 * k1) =
    (x0.val * y0.val + x1.val * y1.val) + 3329 * (x0.val * k0 + x1.val * k1) by grind]
  generalize (x0.val : Int) * y0.val + x1.val * y1.val = X
  generalize (x0.val : Int) * k0 + x1.val * k1 = K
  omega_using []

/-- What `sumOut` leaves in a doubleword. -/
def sumD (x : BitVec 32) : BitVec 32 :=
  x - mulWordsSigned ((mulWordsSigned (x.extractLsb' 0 16) W.qinvW).extractLsb' 0 16) W.qW

theorem sumD_lo (x : BitVec 32) : (sumD x).extractLsb' 0 16 = 0#16 := by
  have h : ∀ a b : BitVec 32, (a - b).extractLsb' 0 16 = a.extractLsb' 0 16 - b.extractLsb' 0 16 := fun a b => by
    apply BitVec.eq_of_toNat_eq
    have := a.isLt; have := b.isLt
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_sub, Nat.shiftRight_zero, Nat.reducePow]
    omega_arith
  rw [sumD, h, NttR.lo_mul, NttR.lo_mul, BitVec.mul_assoc, show W.qinvW * W.qW = 1#16 by decide, BitVec.mul_one,
    BitVec.sub_self]

theorem sat_hi (y : BitVec 32) : satSignedWord (y.sshiftRight 16) = y.extractLsb' 16 16 := by
  have h := y.isLt
  have hy := W.toInt32 y
  have e : (y.sshiftRight 16).toInt = y.toInt / 65536 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, show ((2 ^ 16 : Nat) : Int) = 65536 from rfl]
  rw [satSignedWord, ifn (by rw [e, hy]; split <;> omega_arith), ifn (by rw [e, hy]; split <;> omega_arith)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_sshiftRight]
  simp only [hi, decide_true, Bool.true_and, show 16 + i < 32 by omega_using [hi], show ¬ 32 ≤ i by omega_using [hi],
    decide_false, Bool.not_false, ite_true]

theorem redD_eq (x : BitVec 32) : redD x = (sumD x).sshiftRight 16 := by rw [redD, sumD]

theorem unR {w : BitVec 16} {u v : Zq} {b : Nat} (r : RepR b w u) (hv : u.val = 2285 * v.val % 3329) : Rep b w v := by
  obtain ⟨r1, r2, r3⟩ := r
  refine ⟨r1, r2, ?_⟩
  omega_using [r3, hv]

theorem κR_mul (v : Zq) : (κ 131 * v).val = 2285 * v.val % 3329 := by rw [val_mul, κ_R]

theorem sumD_rep {b : Nat} {x : BitVec 32} {v : Zq} (h : RepD b x (κ 131 * v)) (hb : b ≤ 8) :
    Rep 1 ((sumD x).extractLsb' 16 16) v := by
  have r := redD_rep h hb
  rw [redD_eq, sat_hi] at r
  exact unR r (κR_mul v)

/-! ## The doublewords -/

theorem Same.zd {ds : List XReg} {s s' : State} (h : Same ds s s') {r : XReg} (hr : r ∉ ds) {j : Nat} (hj : j < 16) :
    s'.zdword r j = s.zdword r j :=
  BitVec.eq_of_toNat_eq (by rw [zdword_toNat, zdword_toNat, h.other r hr _ (by omega_using [hj]), h.other r hr _ (by omega_using [hj])])

/-- `s'` is `s` with the doublewords of `d` set to `v 0` to `v 15`. -/
structure DUpd (s s' : State) (d : XReg) (v : Nat → BitVec 32) : Prop where
  val : ∀ j < 16, s'.zdword d j = v j
  same : Same [d] s s'

theorem wp_dop {o : ZOp} {is : List Instr} {s : State} {Q : State → Prop} {d : XReg} {v : Nat → BitVec 32}
    (h : DUpd s (o.exec s) d v) (k : ∀ s', DUpd s s' d v → WP isa (.block is) s' Q) : WP isa (.block (.zop o :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [exec], k _ h⟩

theorem dupd_bin (op : ZBinOp) {v : Nat → BitVec 32} (s : State) (d a b : XReg)
    (hf : ∀ j < 16, dword (op.sse.eval (s.zlane a (j / 4)) (s.zlane b (j / 4))) (j % 4) = v j) :
    DUpd s ((ZOp.zbin op d a b).exec s) d v :=
  ⟨fun j hj => by rw [State.zdword, zlane_zbin _ _ _ _ _ _ (by omega_using [hj]), ifp rfl, hf j hj],
    (WUpd.setZ s d fun l => op.sse.eval (s.zlane a l) (s.zlane b l)).same⟩

theorem dupd_add (s : State) (d a b : XReg) :
    DUpd s ((ZOp.zbin .vpaddd d a b).exec s) d fun j => s.zdword a j + s.zdword b j :=
  dupd_bin .vpaddd s d a b fun _ _ => dword_paddd _ _ (Nat.mod_lt _ (by decide))

theorem dupd_sub (s : State) (d a b : XReg) :
    DUpd s ((ZOp.zbin .vpsubd d a b).exec s) d fun j => s.zdword a j - s.zdword b j :=
  dupd_bin .vpsubd s d a b fun _ _ => dword_psubd _ _ (Nat.mod_lt _ (by decide))

theorem dupd_madd (s : State) (d a b : XReg) : DUpd s ((ZOp.zbin .vpmaddwd d a b).exec s) d fun j =>
    mulWordsSigned (s.zword a (2 * j)) (s.zword b (2 * j)) + mulWordsSigned (s.zword a (2 * j + 1)) (s.zword b (2 * j + 1)) :=
  dupd_bin .vpmaddwd s d a b fun j _ => by
    simp only [State.zword, show 2 * j / 8 = j / 4 by omega_using [], show (2 * j + 1) / 8 = j / 4 by omega_using [],
      show 2 * j % 8 = 2 * (j % 4) by omega_using [], show (2 * j + 1) % 8 = 2 * (j % 4) + 1 by omega_using []]
    exact dword_pmaddwd _ _ (Nat.mod_lt _ (by decide))

/-! ## A term -/

/-- The sums in `xmm3` and `xmm4`. -/
def Sums (b : Nat) (s : State) (u v : Nat → Zq) : Prop :=
  ∀ d < 16, RepD b (s.zdword .xmm3 d) (κ 131 * u d) ∧ RepD b (s.zdword .xmm4 d) (κ 131 * v d)

theorem lin2 (k a b c d : Zq) : a * (k * b) + c * (k * d) = k * (a * b + c * d) := by grind
theorem lin1 (k a b : Zq) : k * a + k * b = k * (a + b) := by grind

theorem term_ok {g : Reg} {o b : Nat} {first : Bool} {s : State} {x0 x1 y0 y1 z1 u v : Nat → Zq}
    (hA : InRegions (s.rd ++ s.wr) (s.ea (ax g o)) 64) (hB : InRegions (s.rd ++ s.wr) (s.ea (ax g (o + 512))) 64)
    (hx : ∀ d < 16, (s.zword .xmm0 (2 * d)).toNat = (x0 d).val ∧ (s.zword .xmm0 (2 * d + 1)).toNat = (x1 d).val)
    (ha : ∀ d < 16, Rep 1 (wordAt s.mem (s.ea (ax g o)) (2 * d)) (κ 131 * y0 d) ∧
      Rep 1 (wordAt s.mem (s.ea (ax g o)) (2 * d + 1)) (κ 131 * z1 d))
    (hb : ∀ d < 16, Rep 1 (wordAt s.mem (s.ea (ax g (o + 512))) (2 * d)) (κ 131 * y1 d) ∧
      Rep 1 (wordAt s.mem (s.ea (ax g (o + 512))) (2 * d + 1)) (κ 131 * y0 d))
    (hb6 : b ≤ 6) (hs : bif first then b = 0 ∧ ∀ d < 16, u d = 0 ∧ v d = 0 else Sums b s u v) :
    WP isa (.block (term g o first)) s fun s' => Same [.xmm1, .xmm2, .xmm3, .xmm4] s s' ∧
      Sums (b + 2) s' (fun d => u d + (x0 d * y0 d + x1 d * z1 d)) fun d => v d + (x0 d * y1 d + x1 d * y0 d) := by
  rw [term, WP.block_append_iff]
  refine (WP.block_append_iff (M := isa) (l₁ := ([.vmovdqu32Load .xmm1 (ax g o)] : List Instr))
    (l₂ := ([.vmovdqu32Load .xmm2 (ax g (o + 512))] : List Instr))).mpr (WP.mono (zload_ok hA) fun s1 u1 => ?_)
  have e1 : s1.ea (ax g (o + 512)) = s.ea (ax g (o + 512)) := by simp only [State.ea, ax, u1.gpr]
  refine WP.mono (zload_ok (by rw [e1, u1.rd, u1.wr]; exact hB)) fun s2 u2 => ?_
  have hp : ∀ d < 16, RepD 2 (mulWordsSigned (s2.zword .xmm0 (2 * d)) (s2.zword .xmm1 (2 * d)) +
        mulWordsSigned (s2.zword .xmm0 (2 * d + 1)) (s2.zword .xmm1 (2 * d + 1))) (κ 131 * (x0 d * y0 d + x1 d * z1 d)) ∧
      RepD 2 (mulWordsSigned (s2.zword .xmm0 (2 * d)) (s2.zword .xmm2 (2 * d)) +
        mulWordsSigned (s2.zword .xmm0 (2 * d + 1)) (s2.zword .xmm2 (2 * d + 1))) (κ 131 * (x0 d * y1 d + x1 d * y0 d)) := fun d hd => by
    have h0 : 2 * d < 32 := by omega_using [hd]
    have h1 : 2 * d + 1 < 32 := by omega_using [hd]
    rw [u2.other .xmm0 (by decide) _ h0, u2.other .xmm0 (by decide) _ h1, u1.other .xmm0 (by decide) _ h0, u1.other .xmm0 (by decide) _ h1,
      u2.other .xmm1 (by decide) _ h0, u2.other .xmm1 (by decide) _ h1, u1.val _ h0, u1.val _ h1, u2.val _ h0, u2.val _ h1, e1, u1.mem,
      ← lin2, ← lin2]
    exact ⟨madd_rep (hx d hd).1 (hx d hd).2 (ha d hd).1 (ha d hd).2, madd_rep (hx d hd).1 (hx d hd).2 (hb d hd).1 (hb d hd).2⟩
  have h12 := u1.same.trans u2.same
  cases first with
  | true =>
    refine wp_dop (dupd_madd s2 .xmm3 .xmm0 .xmm1) fun s3 u3 => wp_dop (dupd_madd s3 .xmm4 .xmm0 .xmm2) fun s4 u4 => WP.block_nil ?_
    refine ⟨((h12.trans u3.same).trans u4.same).mono (by simp), fun d hd => ?_⟩
    obtain ⟨rfl, hs⟩ := hs
    have h0 : 2 * d < 32 := by omega_using [hd]
    have h1 : 2 * d + 1 < 32 := by omega_using [hd]
    rw [u4.same.zd (by decide) hd, u3.val d hd, u4.val d hd, u3.same.other _ (by decide) _ h0, u3.same.other _ (by decide) _ h1,
      u3.same.other _ (by decide) _ h0, u3.same.other _ (by decide) _ h1]
    simp only [(hs d hd).1, (hs d hd).2, Fin.zero_add]
    exact hp d hd
  | false =>
    refine wp_dop (dupd_madd s2 .xmm1 .xmm0 .xmm1) fun s3 u3 => wp_dop (dupd_madd s3 .xmm2 .xmm0 .xmm2) fun s4 u4 =>
      wp_dop (dupd_add s4 .xmm3 .xmm3 .xmm1) fun s5 u5 => wp_dop (dupd_add s5 .xmm4 .xmm4 .xmm2) fun s6 u6 => WP.block_nil ?_
    refine ⟨((((h12.trans u3.same).trans u4.same).trans u5.same).trans u6.same).mono (by simp), fun d hd => ?_⟩
    have h0 : 2 * d < 32 := by omega_using [hd]
    have h1 : 2 * d + 1 < 32 := by omega_using [hd]
    rw [u6.same.zd (by decide) hd, u5.val d hd, u6.val d hd, u5.same.zd (by decide) hd, u5.same.zd (by decide) hd,
      u4.same.zd (r := .xmm3) (by decide) hd, u4.same.zd (r := .xmm1) (by decide) hd, u4.same.zd (r := .xmm4) (by decide) hd,
      u3.same.zd (r := .xmm3) (by decide) hd, u3.same.zd (r := .xmm4) (by decide) hd,
      u3.val d hd, u4.val d hd, u3.same.other _ (by decide) _ h0, u3.same.other _ (by decide) _ h1,
      u3.same.other _ (by decide) _ h0, u3.same.other _ (by decide) _ h1, h12.zd (by decide) hd, h12.zd (by decide) hd, ← lin1 _ (u d), ← lin1 _ (v d)]
    exact ⟨(hs d hd).1.add (hp d hd).1 (by omega_using [hb6]), (hs d hd).2.add (hp d hd).2 (by omega_using [hb6])⟩

theorem upd_or (s : State) (d a b : XReg) : WUpd s ((ZOp.zbin .vporq d a b).exec s) d fun e => s.zword a e ||| s.zword b e :=
  upd_bin .vporq (f := (· ||| ·)) (fun a b i _ => by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [ZBinOp.sse, XBinOp.eval, word, hj]) s d a b

/-- The constants of `sumOut`. -/
structure SumC (s : State) : Prop where
  c13 : ∀ e < 32, s.zword .xmm13 e = W.qinvW
  c14 : ∀ d < 16, s.zword .xmm14 (2 * d) = W.qW ∧ s.zword .xmm14 (2 * d + 1) = 0

theorem sumOut_ok {p : Reg} {b : Nat} {s : State} {u v : Nat → Zq} (hc : SumC s) (hb : b ≤ 8) (hs : Sums b s u v)
    (hw : InRegions s.wr (s.ea (ax p 0)) 64) :
    WP isa (.block (sumOut p)) s fun s' => ∃ s1 : State, ∃ x : BitVec 512, Same [.xmm1, .xmm2, .xmm3, .xmm4] s s1 ∧
      s' = { s1 with mem := s.mem.writeW (s.ea (ax p 0)) x } ∧
      ∀ d < 16, Rep 1 (x.extractLsb' (8 * (2 * (2 * d))) (8 * 2)) (u d) ∧ Rep 1 (x.extractLsb' (8 * (2 * (2 * d + 1))) (8 * 2)) (v d) := by
  refine wp_zop (upd_mullw s .xmm1 .xmm3 .xmm13) fun s1 u1 => wp_zop (upd_mullw s1 .xmm2 .xmm4 .xmm13) fun s2 u2 =>
    wp_dop (dupd_madd s2 .xmm1 .xmm1 .xmm14) fun s3 u3 => wp_dop (dupd_madd s3 .xmm2 .xmm2 .xmm14) fun s4 u4 =>
    wp_dop (dupd_sub s4 .xmm3 .xmm3 .xmm1) fun s5 u5 => wp_dop (dupd_sub s5 .xmm4 .xmm4 .xmm2) fun s6 u6 =>
    wp_zop (upd_rol s6 .xmm3 .xmm3) fun s7 u7 => wp_zop (upd_or s7 .xmm3 .xmm3 .xmm4) fun s8 u8 => ?_
  have h8 : Same [.xmm1, .xmm2, .xmm3, .xmm4] s s8 := (((((((u1.same.trans u2.same).trans u3.same).trans u4.same).trans u5.same).trans
    u6.same).trans u7.same).trans u8.same).mono (by simp)
  have ha : s8.ea (ax p 0) = s.ea (ax p 0) := by simp only [State.ea, ax, h8.gpr]
  refine WP.mono (zstore_ok (by rw [ha, h8.wr]; exact hw)) fun s' h => ⟨s8, s8.zmm .xmm3, h8, by rw [h, ha, h8.mem], fun d hd => ?_⟩
  have h0 : 2 * d < 32 := by omega_using [hd]
  have h1 : 2 * d + 1 < 32 := by omega_using [hd]
  have w : ∀ r, (s.zdword r d).extractLsb' 0 16 = s.zword r (2 * d) := fun r => by
    rw [zdword_word, show 2 * d / 2 = d by omega_using [], show 2 * d % 2 = 0 by omega_using []]
  have d3 : s6.zdword .xmm3 d = sumD (s.zdword .xmm3 d) := by
    rw [u6.same.zd (by decide) hd, u5.val d hd, u4.same.zd (by decide) hd, u3.same.zd (by decide) hd, u2.same.zd (by decide) hd,
      u1.same.zd (by decide) hd, u4.same.zd (by decide) hd, u3.val d hd, u2.other _ (by decide) _ h0, u2.other _ (by decide) _ h0,
      u2.other _ (by decide) _ h1, u2.other _ (by decide) _ h1, u1.other .xmm14 (by decide) _ h0, u1.other .xmm14 (by decide) _ h1,
      (hc.c14 d hd).1, (hc.c14 d hd).2, mulWordsSigned_zero, u1.val _ h0, hc.c13 _ h0, sumD, w]
    exact congrArg _ (BitVec.add_zero _)
  have d4 : s6.zdword .xmm4 d = sumD (s.zdword .xmm4 d) := by
    rw [u6.val d hd, u5.same.zd (by decide) hd, u5.same.zd (by decide) hd, u4.same.zd (by decide) hd, u3.same.zd (by decide) hd,
      u2.same.zd (by decide) hd, u1.same.zd (by decide) hd, u4.val d hd, u3.same.other _ (by decide) _ h0, u3.same.other _ (by decide) _ h0,
      u3.same.other _ (by decide) _ h1, u3.same.other _ (by decide) _ h1, u2.other .xmm14 (by decide) _ h0, u2.other .xmm14 (by decide) _ h1,
      u1.other .xmm14 (by decide) _ h0, u1.other .xmm14 (by decide) _ h1, (hc.c14 d hd).1, (hc.c14 d hd).2, mulWordsSigned_zero,
      u2.val _ h0, u1.other .xmm4 (by decide) _ h0, u1.other .xmm13 (by decide) _ h0, hc.c13 _ h0, sumD, w]
    exact congrArg _ (BitVec.add_zero _)
  rw [zmm_word _ _ h0, zmm_word _ _ h1, u8.val _ h0, u8.val _ h1, u7.val _ h0, u7.val _ h1, u7.other .xmm4 (by decide) _ h0,
    u7.other .xmm4 (by decide) _ h1, show 2 * d + 1 - 2 * (2 * d % 2) = 2 * d + 1 by omega_using [],
    show 2 * d + 1 + 1 - 2 * ((2 * d + 1) % 2) = 2 * d by omega_using []]
  simp only [zdword_word, show 2 * d / 2 = d by omega_using [], show (2 * d + 1) / 2 = d by omega_using [],
    show 2 * d % 2 = 0 by omega_using [], show (2 * d + 1) % 2 = 1 by omega_using [], d3, d4, Nat.mul_zero, Nat.mul_one, sumD_lo,
    BitVec.or_zero, BitVec.zero_or]
  exact ⟨sumD_rep (hs d hd).1 hb, sumD_rep (hs d hd).2 hb⟩

/-! ## The terms of a row -/

theorem ea_ax {s : State} {b : Nat} (hr : s.gpr .rax = BitVec.ofNat 64 (64 * b)) (g : Reg) (o : Nat) :
    s.ea (ax g o) = s.gpr g + BitVec.ofNat 64 (o + 64 * b) := by
  simp only [State.ea, ax, hr]
  rw [show BitVec.ofInt 64 (o : Int) = BitVec.ofNat 64 o from BitVec.ofInt_natCast .., show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.mul_one,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]

theorem wordAt_off (m : Mem) (p : Addr) (o i : Nat) : wordAt m (p + BitVec.ofNat 64 (2 * o)) i = wordAt m p (o + i) := by
  rw [wordAt, wordAt, wAddr, wAddr, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

/-- The partial sums of a row. -/
structure Acc (f g acc : Nat → Poly) (k : Nat) : Prop where
  zero : acc 0 = Spec.MlKem.zero
  succ : ∀ j < k, acc (j + 1) = Spec.MlKem.add (acc j) (multiplyNTTs (f j) (g j))

theorem Acc.get {f g acc : Nat → Poly} {k n b d : Nat} (hA : Acc f g acc k) (hn : n < k) (hb : b < 8) (hd : d < 16) :
    (acc (n + 1))[32 * b + 2 * d]! = (acc n)[32 * b + 2 * d]! + ((f n)[32 * b + 2 * d]! * (g n)[32 * b + 2 * d]! +
      (f n)[32 * b + 2 * d + 1]! * (gamma (16 * b + d) * (g n)[32 * b + 2 * d + 1]!)) ∧
    (acc (n + 1))[32 * b + 2 * d + 1]! = (acc n)[32 * b + 2 * d + 1]! + ((f n)[32 * b + 2 * d]! * (g n)[32 * b + 2 * d + 1]! +
      (f n)[32 * b + 2 * d + 1]! * (g n)[32 * b + 2 * d]!) := by
  have hi : 16 * b + d < 128 := by omega_using [hb, hd]
  have m0 := multiplyNTTs_even (f n) (g n) hi
  have m1 := multiplyNTTs_odd (f n) (g n) hi
  rw [show 2 * (16 * b + d) = 32 * b + 2 * d by omega_using []] at m0 m1
  rw [hA.succ n hn, add_get _ _ (by rw [n_eq]; omega_using [hi]), add_get _ _ (by rw [n_eq]; omega_using [hi]), m0, m1]
  refine ⟨?_, rfl⟩
  generalize (f n)[32 * b + 2 * d]! = a, (f n)[32 * b + 2 * d + 1]! = c, (g n)[32 * b + 2 * d]! = e, (g n)[32 * b + 2 * d + 1]! = h
  grind

abbrev tmps : List XReg := [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4]

/-- `ld` puts register `b` of `f` in `xmm0`. -/
def LdOk (ld : List Instr) (f : Poly) (b : Nat) (s : State) : Prop := ∀ s1, Same tmps s s1 →
  WP isa (.block ld) s1 fun s2 => Same [.xmm0, .xmm1, .xmm2] s1 s2 ∧ ∀ e < 32, (s2.zword .xmm0 e).toNat = (f[32 * b + e]!).val

/-- A doubleword of the factor's first half. -/
theorem fac_a {m : Mem} {p : Addr} {G : Poly} (hG : Fac m p G) {b d : Nat} (hb : b < 8) (hd : d < 16) :
    Rep 1 (wordAt m p (32 * b + 2 * d)) (κ 131 * G[32 * b + 2 * d]!) ∧
    Rep 1 (wordAt m p (32 * b + (2 * d + 1))) (κ 131 * (gamma (16 * b + d) * G[32 * b + 2 * d + 1]!)) := by
  have g0 := (hG (32 * b + 2 * d) (by omega_using [hb, hd])).1
  have g1 := (hG (32 * b + 2 * d + 1) (by omega_using [hb, hd])).1
  rw [show (32 * b + 2 * d) % 2 = 0 by omega_using [], show Nat.beq 0 0 = true from rfl, Bool.cond_true] at g0
  rw [show (32 * b + 2 * d + 1) % 2 = 1 by omega_using [], show (32 * b + 2 * d + 1) / 2 = 16 * b + d by omega_using [],
    show Nat.beq 1 0 = false from rfl, Bool.cond_false, κ_pair (by omega_using [hb, hd]), zq_mul_assoc] at g1
  exact ⟨g0, g1⟩

/-- One of its second half. -/
theorem fac_b {m : Mem} {p : Addr} {G : Poly} (hG : Fac m p G) {b d : Nat} (hb : b < 8) (hd : d < 16) :
    Rep 1 (wordAt m p (256 + 32 * b + 2 * d)) (κ 131 * G[32 * b + 2 * d + 1]!) ∧
    Rep 1 (wordAt m p (256 + 32 * b + (2 * d + 1))) (κ 131 * G[32 * b + 2 * d]!) := by
  have g0 := (hG (32 * b + 2 * d) (by omega_using [hb, hd])).2
  have g1 := (hG (32 * b + 2 * d + 1) (by omega_using [hb, hd])).2
  rw [show 32 * b + 2 * d + 1 - 2 * ((32 * b + 2 * d) % 2) = 32 * b + 2 * d + 1 by omega_using [], ← Nat.add_assoc] at g0
  rw [show 32 * b + 2 * d + 1 + 1 - 2 * ((32 * b + 2 * d + 1) % 2) = 32 * b + 2 * d by omega_using [],
    show 256 + (32 * b + 2 * d + 1) = 256 + 32 * b + (2 * d + 1) by omega_using []] at g1
  exact ⟨g0, g1⟩

theorem terms_ok {ld : Nat → List Instr} {f g acc : Nat → Poly} {k b : Nat} (hk : k ≤ 4) (hb : b < 8) (hA : Acc f g acc k) {s : State}
    (hr : s.gpr .rax = BitVec.ofNat 64 (64 * b)) (hg : ∀ j < k, Fac s.mem (s.gpr .r8 + BitVec.ofNat 64 (1024 * j)) (g j))
    (hc : Covers [⟨s.gpr .r8, 1024 * k⟩] (s.rd ++ s.wr)) (hl : ∀ j < k, LdOk (ld j) (f j) b s) : ∀ {n : Nat}, n ≤ k →
    WP isa (.block ((List.range n).flatMap fun j => ld j ++ term .r8 (1024 * j) (j == 0))) s fun s' => Same tmps s s' ∧
      (n ≠ 0 → Sums (2 * n) s' (fun d => (acc n)[32 * b + 2 * d]!) fun d => (acc n)[32 * b + 2 * d + 1]!)
  | 0, _ => WP.block_nil ⟨⟨fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (terms_ok hk hb hA hr hg hc hl (Nat.le_of_succ_le hn)) fun s1 ⟨h1, v1⟩ => ?_
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (hl n hn s1 h1) fun s2 ⟨h2, v2⟩ => ?_
    have h12 : Same tmps s s2 := (h1.trans h2).mono (by decide)
    have hr2 : s2.gpr .rax = BitVec.ofNat 64 (64 * b) := by rw [h12.gpr]; exact hr
    have eA : s2.ea (ax .r8 (1024 * n)) = s.gpr .r8 + BitVec.ofNat 64 (1024 * n) + BitVec.ofNat 64 (2 * (32 * b)) := by
      rw [ea_ax hr2, h12.gpr, BitVec.add_assoc, ← BitVec.ofNat_add, show 2 * (32 * b) = 64 * b by omega_using []]
    have eB : s2.ea (ax .r8 (1024 * n + 512)) = s.gpr .r8 + BitVec.ofNat 64 (1024 * n) + BitVec.ofNat 64 (2 * (256 + 32 * b)) := by
      rw [ea_ax hr2, h12.gpr, BitVec.add_assoc, ← BitVec.ofNat_add, show 1024 * n + 512 + 64 * b = 1024 * n + 2 * (256 + 32 * b) by omega_using []]
    have hin : ∀ o, o ≤ 480 → InRegions (s2.rd ++ s2.wr) (s.gpr .r8 + BitVec.ofNat 64 (1024 * n) + BitVec.ofNat 64 (2 * o)) 64 := fun o ho => by
      rw [h12.rd, h12.wr, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hc _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega_using [hn, ho]) (by omega_using [hn, hk, ho])⟩
    have hG := hg n hn
    refine WP.mono (term_ok (b := 2 * n) (u := fun d => (acc n)[32 * b + 2 * d]!) (v := fun d => (acc n)[32 * b + 2 * d + 1]!)
      (x0 := fun d => (f n)[32 * b + 2 * d]!) (x1 := fun d => (f n)[32 * b + 2 * d + 1]!)
      (y0 := fun d => (g n)[32 * b + 2 * d]!) (y1 := fun d => (g n)[32 * b + 2 * d + 1]!)
      (z1 := fun d => gamma (16 * b + d) * (g n)[32 * b + 2 * d + 1]!)
      (by rw [eA]; exact hin _ (by omega_using [hb])) (by rw [eB]; exact hin _ (by omega_using [hb]))
      (fun d hd => ⟨v2 _ (by omega_using [hd]), v2 _ (by omega_using [hd])⟩) (fun d hd => ?_) (fun d hd => ?_) (by omega_using [hn, hk]) ?_)
      fun s3 ⟨h3, v3⟩ => ⟨(h12.trans h3).mono (by decide), fun _ d hd => ?_⟩
    · rw [eA, h12.mem, wordAt_off, wordAt_off]; exact fac_a hG hb hd
    · rw [eB, h12.mem, wordAt_off, wordAt_off]; exact fac_b hG hb hd
    · by_cases h0 : n = 0
      · subst h0
        refine ⟨rfl, fun d hd => ?_⟩
        rw [hA.zero]
        exact ⟨zero_get (by rw [n_eq]; omega_using [hb, hd]), zero_get (by rw [n_eq]; omega_using [hb, hd])⟩
      · rw [beq_false_of_ne h0]
        intro d hd
        rw [h2.zd (by decide) hd, h2.zd (by decide) hd]
        exact v1 h0 d hd
    · have a0 := hA.get hn hb hd
      change RepD _ _ (κ 131 * (acc (n + 1))[32 * b + 2 * d]!) ∧ RepD _ _ (κ 131 * (acc (n + 1))[32 * b + 2 * d + 1]!)
      rw [a0.1, a0.2]
      exact v3 d hd

/-! ## General registers -/

/-- `s'` is `s` with `v` in `r`, and other flags. -/
structure One (r : Reg) (v : BitVec 64) (s s' : State) : Prop where
  val : s'.gpr r = v
  keep : Keep [r] s s'
  mem : s'.mem = s.mem
  zw : ∀ r e, s'.zword r e = s.zword r e
  syms : s'.syms = s.syms

theorem add_ok (s : State) (r : Reg) {c : Nat} (hc : c < 2 ^ 31) :
    WP isa (.block [.alu .add r (.imm (BitVec.ofNat 32 c))]) s (One r (s.gpr r + BitVec.ofNat 64 c) s) := by
  rw [← sx_ofNat hc]
  vrunm
  exact ⟨by simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true], ⟨fun r' hr => by
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ifn (by simpa using hr)], rfl, rfl⟩, rfl, fun _ _ => rfl, rfl⟩

theorem sub_ok (s : State) (r : Reg) {c : Nat} (hc : c < 2 ^ 31) :
    WP isa (.block [.alu .sub r (.imm (BitVec.ofNat 32 c))]) s (One r (s.gpr r - BitVec.ofNat 64 c) s) := by
  rw [← sx_ofNat hc]
  vrunm
  exact ⟨by simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true], ⟨fun r' hr => by
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ifn (by simpa using hr)], rfl, rfl⟩, rfl, fun _ _ => rfl, rfl⟩

theorem dec_ok (s : State) (r : Reg) : WP isa (.block [.alu .sub r (.imm 1)]) s fun s' =>
    One r (s.gpr r - 1) s s' ∧ s'.zf = some (s.gpr r - 1 == 0) := by
  vrunm
  exact ⟨by simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true], ⟨fun r' hr => by
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ifn (by simpa using hr)], rfl, rfl⟩, rfl, fun _ _ => rfl, rfl⟩

theorem one_of (s : State) (r : Reg) (v : BitVec 64) : One r v s (s.setReg r v) :=
  ⟨by rw [RegUpd.gpr_setReg, ifp rfl], ⟨fun r' hr => by rw [RegUpd.gpr_setReg, ifn (by simpa using hr)], rfl, rfl⟩, rfl, fun _ _ => rfl, rfl⟩

theorem cnt_ok (s : State) (r : Reg) {n : Nat} (hn : n < 256) :
    WP isa (.block [.mov32 r (.imm (BitVec.ofNat 32 n))]) s (One r (BitVec.ofNat 64 n) s) := by
  have h : (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega_using [hn]
  rw [← h]
  exact WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (one_of ..)⟩

/-- A counted loop. -/
theorem count_ok {cnt : Reg} {n : Nat} (hn : 1 ≤ n) (hn' : n < 256) {c : Prog isa} (I : Nat → State → Prop)
    (hI : ∀ i v s s', One cnt v s s' → I i s → I i s')
    (hc : ∀ i < n, ∀ s, I i s → ∀ {Q}, (∀ s1 s', I (i + 1) s1 → s1.gpr cnt = s.gpr cnt → One cnt (s1.gpr cnt - 1) s1 s' →
      s'.zf = some (s1.gpr cnt - 1 == 0) → Q s') → WP isa c s Q) {s : State} (h0 : I 0 s) :
    WP isa (.seq (.block [.mov32 cnt (.imm (BitVec.ofNat 32 n))]) (.loop c .ne)) s (I n) := by
  refine WP.seq (WP.mono (cnt_ok s cnt hn') fun s1 o => ?_)
  refine wp_countdown (N := n) (by omega_using [hn']) hn I (fun i hi s2 h2 _ => hc i hi s2 h2 fun s3 s' h3 e3 o3 z3 => ?_) (fun _ h => h)
    (hI _ _ _ _ o h0) o.val
  rw [← e3]
  exact ⟨hI _ _ _ _ o3 h3, o3.val, z3⟩

theorem rcxLoop_ok {n : Nat} (hn : 1 ≤ n) (hn' : n < 256) {body : List Instr} (I : Nat → State → Prop)
    (hI : ∀ i v s s', One .rcx v s s' → I i s → I i s')
    (hc : ∀ i < n, ∀ s, I i s → WP isa (.block body) s fun s' => I (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx) {s : State} (h0 : I 0 s) :
    WP isa (rcxLoop n body) s (I n) :=
  count_ok hn hn' I hI (fun i hi s hs _ hQ => WP.block_append_iff.mpr (WP.mono (hc i hi s hs) fun s1 ⟨h1, e1⟩ =>
    WP.mono (dec_ok s1 .rcx) fun s2 ⟨o, z⟩ => hQ s1 s2 h1 e1 o z)) h0

theorem r10Loop_ok {n : Nat} (hn : 1 ≤ n) (hn' : n < 256) {c : Prog isa} (I : Nat → State → Prop)
    (hI : ∀ i v s s', One .r10 v s s' → I i s → I i s')
    (hc : ∀ i < n, ∀ s, I i s → WP isa c s fun s' => I (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10) {s : State} (h0 : I 0 s) :
    WP isa (r10Loop n c) s (I n) :=
  count_ok hn hn' I hI (fun i hi s hs _ hQ => WP.seq (WP.mono (hc i hi s hs) fun s1 ⟨h1, e1⟩ =>
    WP.mono (dec_ok s1 .r10) fun s2 ⟨o, z⟩ => hQ s1 s2 h1 e1 o z)) h0

/-! ## A row -/

theorem Fac.frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr} (hd : ∀ r ∈ rs, (pR p).Disjoint r) {G : Poly}
    (h : Fac m p G) : Fac m' p G := fun i hi => by
  rw [wordAt_frame hf hd (by omega_using [hi]), wordAt_frame hf hd (by omega_using [hi])]; exact h i hi

/-- After `i` registers of the row `S` at `rdi`, from `s₀`; `rdx` is `D i`. -/
structure RInv (s₀ : State) (D : Nat → Addr) (S : Poly) (i : Nat) (s : State) : Prop where
  keep : Keep [.rax, .rcx, .rdx] s₀ s
  syms : s.syms = s₀.syms
  rax : s.gpr .rax = BitVec.ofNat 64 (64 * i)
  rdx : s.gpr .rdx = D i
  vec : ∀ r, r ∉ tmps → ∀ e < 32, s.zword r e = s₀.zword r e
  frame : Frame [pR (s₀.gpr .rdi)] s₀.mem s.mem
  done : ∀ j < 32 * i, Rep 1 (wordAt s.mem (s₀.gpr .rdi) j) S[j]!

theorem RInv.one {s₀ : State} {D : Nat → Addr} {S : Poly} {i i' : Nat} {s s' : State} {r : Reg} {v : BitVec 64} (h : RInv s₀ D S i s)
    (o : One r v s s') (hr : r ∈ [Reg.rax, .rcx, .rdx]) (ha : s'.gpr .rax = BitVec.ofNat 64 (64 * i')) (hd : s'.gpr .rdx = D i')
    (hi : i' ≤ i) : RInv s₀ D S i' s' where
  keep := (h.keep.trans o.keep).mono (by
    intro r' hr'; rcases List.mem_append.mp hr' with h | h
    · exact h
    · rw [List.mem_singleton.mp h]; exact hr)
  syms := o.syms.trans h.syms
  rax := ha
  rdx := hd
  vec r hr e he := by rw [o.zw]; exact h.vec r hr e he
  frame := by rw [o.mem]; exact h.frame
  done j hj := by rw [o.mem]; exact h.done j (by omega_using [hj, hi])

theorem rowLoop_ok {ld : Nat → List Instr} {ex : List Instr} {f g acc : Nat → Poly} {D : Nat → Addr} {k : Nat} (hk : k ≤ 4) (hk0 : k ≠ 0)
    (hA : Acc f g acc k) {s₀ : State} (hD : s₀.gpr .rdx = D 0) (hc : SumC s₀)
    (hg : ∀ j < k, Fac s₀.mem (s₀.gpr .r8 + BitVec.ofNat 64 (1024 * j)) (g j))
    (hgd : ∀ j < k, (pR (s₀.gpr .r8 + BitVec.ofNat 64 (1024 * j))).Disjoint (pR (s₀.gpr .rdi)))
    (hgc : Covers [⟨s₀.gpr .r8, 1024 * k⟩] (s₀.rd ++ s₀.wr)) (hw : Covers [pR (s₀.gpr .rdi)] s₀.wr)
    (hl : ∀ i < 8, ∀ s, RInv s₀ D (acc k) i s → ∀ j < k, LdOk (ld j) (f j) i s)
    (hex : ∀ i < 8, ∀ s, s.gpr .rdx = D i → WP isa (.block ex) s fun s' => One .rdx (D (i + 1)) s s') :
    WP isa (rowLoop ((List.range k).flatMap (fun j => ld j ++ term .r8 (1024 * j) (j == 0)) ++ sumOut .rdi ++ ex)) s₀ fun s =>
      RInv s₀ D (acc k) 8 s := by
  refine WP.seq (WP.mono (cnt_ok s₀ .rax (n := 0) (by decide)) fun s1 o => ?_)
  have h0 : RInv s₀ D (acc k) 0 s1 := {
    keep := o.keep.mono (by simp), syms := o.syms, rax := o.val, rdx := by rw [o.keep.gpr (by decide)]; exact hD,
    vec := fun r _ e _ => o.zw r e, frame := by rw [o.mem]; exact Frame.refl _ _, done := fun j hj => absurd hj (Nat.not_lt_zero _) }
  refine rcxLoop_ok (by decide) (by decide) (RInv s₀ D (acc k)) (fun i v s s' o h => h.one o (by decide) (by
    rw [o.keep.gpr (by decide)]; exact h.rax) (by rw [o.keep.gpr (by decide)]; exact h.rdx) (Nat.le_refl _)) (fun i hi s h => ?_) h0
  have g8 : s.gpr .r8 = s₀.gpr .r8 := h.keep.gpr (by decide)
  have gdi : s.gpr .rdi = s₀.gpr .rdi := h.keep.gpr (by decide)
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (terms_ok hk hi hA h.rax (fun j hj => by
    rw [g8]; exact (hg j hj).frame h.frame fun r hr => by rw [List.mem_singleton.mp hr]; exact hgd j hj)
    (by rw [g8, h.keep.2.1, h.keep.2.2]; exact hgc) (hl i hi s h) (Nat.le_refl k)) fun s1 ⟨h1, v1⟩ => ?_
  have ea1 : s1.ea (ax .rdi 0) = s₀.gpr .rdi + BitVec.ofNat 64 (64 * i) := by
    rw [ea_ax (by rw [h1.gpr]; exact h.rax), h1.gpr, gdi, Nat.zero_add]
  have hin : (pR (s₀.gpr .rdi)).Contains (s₀.gpr .rdi + BitVec.ofNat 64 (64 * i)) 64 :=
    Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])
  refine WP.mono (sumOut_ok (s := s1) (b := 2 * k) ?_ (by omega_using [hk]) (v1 hk0) ?_) fun s2 ⟨s3, x, h3, e2, hx⟩ => ?_
  · refine ⟨fun e he => ?_, fun d hd => ⟨?_, ?_⟩⟩
    · rw [h1.other _ (by decide) e he, h.vec _ (by decide) e he]; exact hc.c13 e he
    · rw [h1.other _ (by decide) _ (by omega_using [hd]), h.vec _ (by decide) _ (by omega_using [hd])]; exact (hc.c14 d hd).1
    · rw [h1.other _ (by decide) _ (by omega_using [hd]), h.vec _ (by decide) _ (by omega_using [hd])]; exact (hc.c14 d hd).2
  · rw [ea1, h1.wr, h.keep.2.2]; exact hw _ _ ⟨_, List.mem_singleton_self _, hin⟩
  rw [ea1, h1.mem] at e2
  have h13 : Same tmps s s3 := (h1.trans h3).mono (by decide)
  have z2 : ∀ r e, s2.zword r e = s3.zword r e := fun r e => by rw [e2]; rfl
  have g2 : s2.gpr = s.gpr := by rw [e2]; exact h13.gpr
  have m2 : s2.mem = s.mem.writeW (s₀.gpr .rdi + BitVec.ofNat 64 (64 * i)) x := by rw [e2]
  have k2 : s2.rd = s.rd ∧ s2.wr = s.wr ∧ s2.syms = s.syms := by rw [e2]; exact ⟨h13.rd, h13.wr, h13.syms⟩
  clear e2
  refine WP.mono (hex i hi s2 (by rw [g2]; exact h.rdx)) fun s4 o4 => ?_
  refine WP.mono (add_ok s4 .rax (c := 64) (by decide)) fun s5 o5 => ⟨?_, by
    rw [o5.keep.gpr (by decide), o4.keep.gpr (by decide), g2]⟩
  refine {
    keep := ((((h.keep.trans (show Keep [] s s2 from ⟨fun r _ => by rw [g2], k2.1, k2.2.1⟩)).trans o4.keep).trans o5.keep)).mono (by decide)
    syms := by rw [o5.syms, o4.syms, k2.2.2, h.syms]
    rax := by
      rw [o5.val, o4.keep.gpr (by decide), g2, h.rax, ← BitVec.ofNat_add, Nat.mul_succ]
    rdx := by rw [o5.keep.gpr (by decide), o4.val]
    vec := fun r hr e he => by rw [o5.zw, o4.zw, z2, h13.other r hr e he, h.vec r hr e he]
    frame := by
      rw [o5.mem, o4.mem, m2]; exact h.frame.writeW (List.mem_singleton_self _) x hin
    done := fun j hj => ?_ }
  rw [o5.mem, o4.mem, m2, wordAt_write512 _ _ (by omega_using [hi]) _ (by omega_using [hi, hj])]
  split
  · rename_i hji
    have w := hx (j % 32 / 2) (by omega_using [])
    rcases (by omega_using [] : j % 2 = 0 ∨ j % 2 = 1) with h' | h'
    · have w := w.1
      rw [show 2 * (j % 32 / 2) = j % 32 by omega_using [h'], show 32 * i + j % 32 = j by omega_using [hji]] at w
      exact w
    · have w := w.2
      rw [show 2 * (j % 32 / 2) + 1 = j % 32 by omega_using [h'], show 32 * i + 2 * (j % 32 / 2) + 1 = j by omega_using [hji, h']] at w
      exact w
  · rename_i hji
    exact h.done j (by omega_using [hj, hji])

/-! ## The first factors -/

theorem ld16_ok {s : State} {i o : Nat} {P : Addr} {f : Poly} {r : Reg} (hi : i < 8) (hr : s.gpr .rax = BitVec.ofNat 64 (64 * i))
    (hP : s.gpr r + BitVec.ofNat 64 o = P) (hc : Covers [⟨P, 512⟩] (s.rd ++ s.wr)) (hf : ∀ e < 256, (wordAt s.mem P e).toNat = (f[e]!).val) :
    LdOk [.vmovdqu32Load .xmm0 (ax r o)] f i s := fun s1 h1 => by
  have ea1 : s1.ea (ax r o) = P + BitVec.ofNat 64 (2 * (32 * i)) := by
    rw [ea_ax (by rw [h1.gpr]; exact hr), h1.gpr, BitVec.ofNat_add, ← BitVec.add_assoc, hP, show 2 * (32 * i) = 64 * i by omega_using []]
  refine WP.mono (zload_ok (by
    rw [ea1, h1.rd, h1.wr]
    exact hc _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩)) fun s2 u2 =>
      ⟨u2.same.mono (by decide), fun e he => ?_⟩
  rw [u2.val e he, ea1, h1.mem, wordAt_off]
  exact hf _ (by omega_using [hi, he])

/-- The indices of `pack`. -/
structure PackC (s : State) : Prop where
  c11 : ∀ d < 16, s.zword .xmm11 (2 * d) = BitVec.ofNat 16 (2 * d) ∧ s.zword .xmm11 (2 * d + 1) = 0
  c12 : ∀ d < 16, s.zword .xmm12 (2 * d) = BitVec.ofNat 16 (2 * d + 1) ∧ s.zword .xmm12 (2 * d + 1) = 0

theorem pack_ok {s : State} {i o : Nat} {T P : Addr} {f : Poly} (hi : i < 8) (hp : PackC s) (hr : s.gpr .rax = BitVec.ofNat 64 (64 * i))
    (hT : s.gpr .rdx = T + BitVec.ofNat 64 (64 * i)) (hP : T + BitVec.ofNat 64 o = P) (hc : Covers [pR P] (s.rd ++ s.wr)) (hf : PolyIs s.mem P f) :
    LdOk (pack o) f i s := fun s1 h1 => by
  have hr1 : s1.gpr .rax = BitVec.ofNat 64 (64 * i) := by rw [h1.gpr]; exact hr
  have ea1 : s1.ea (ax .rdx o) = P + BitVec.ofNat 64 (2 * (64 * i)) := by
    rw [ea_ax hr1, h1.gpr, hT, ← hP, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      show 64 * i + (o + 64 * i) = o + 2 * (64 * i) by omega_using []]
  have ea2 : s1.ea (ax .rdx (o + 64)) = P + BitVec.ofNat 64 (2 * (64 * i + 32)) := by
    rw [ea_ax hr1, h1.gpr, hT, ← hP, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      show 64 * i + (o + 64 + 64 * i) = o + 2 * (64 * i + 32) by omega_using []]
  have hin : ∀ j, j ≤ 480 → InRegions (s1.rd ++ s1.wr) (P + BitVec.ofNat 64 (2 * j)) 64 := fun j hj => by
    rw [h1.rd, h1.wr]
    exact hc _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])⟩
  refine (WP.block_append_iff (M := isa) (l₁ := ([.vmovdqu32Load .xmm0 (ax .rdx o)] : List Instr))
    (l₂ := ([.vmovdqu32Load .xmm2 (ax .rdx (o + 64)), zmov .xmm1 .xmm0, .zop (.vpermt2d .xmm1 .xmm12 .xmm2),
      .zop (.vpermt2d .xmm0 .xmm11 .xmm2), .zop (.vprold .xmm1 .xmm1 16), zb .vporq .xmm0 .xmm0 .xmm1] : List Instr))).mpr
    (WP.mono (zload_ok (by rw [ea1]; exact hin _ (by omega_using [hi]))) fun s2 u2 => ?_)
  have ea2' : s2.ea (ax .rdx (o + 64)) = s1.ea (ax .rdx (o + 64)) := by simp only [State.ea, ax, u2.gpr]
  refine (WP.block_append_iff (M := isa) (l₁ := ([.vmovdqu32Load .xmm2 (ax .rdx (o + 64))] : List Instr))
    (l₂ := ([zmov .xmm1 .xmm0, .zop (.vpermt2d .xmm1 .xmm12 .xmm2),
      .zop (.vpermt2d .xmm0 .xmm11 .xmm2), .zop (.vprold .xmm1 .xmm1 16), zb .vporq .xmm0 .xmm0 .xmm1] : List Instr))).mpr
    (WP.mono (zload_ok (by rw [ea2', ea2, u2.rd, u2.wr]; exact hin _ (by omega_using [hi]))) fun s3 u3 => ?_)
  refine wp_zop (upd_mov s3 .xmm1 .xmm0) fun s4 u4 => wp_zop (upd_perm s4 .xmm1 .xmm12 .xmm2) fun s5 u5 =>
    wp_zop (upd_perm s5 .xmm0 .xmm11 .xmm2) fun s6 u6 => wp_zop (upd_rol s6 .xmm1 .xmm1) fun s7 u7 =>
    wp_zop (upd_or s7 .xmm0 .xmm0 .xmm1) fun s8 u8 => WP.block_nil
      ⟨((((((u2.same.trans u3.same).trans u4.same).trans u5.same).trans u6.same).trans u7.same).trans u8.same).mono (by decide), fun e he => ?_⟩
  have w0 : ∀ t < 32, s3.zword .xmm0 t = wordAt s.mem P (64 * i + t) := fun t ht => by
    rw [u3.other _ (by decide) t ht, u2.val t ht, ea1, wordAt_off, h1.mem]
  have w2 : ∀ t < 32, s3.zword .xmm2 t = wordAt s.mem P (64 * i + (32 + t)) := fun t ht => by
    rw [u3.val t ht, ea2', ea2, wordAt_off, u2.mem, h1.mem, Nat.add_assoc]
  have c : ∀ r ∈ [XReg.xmm11, .xmm12], ∀ e < 32, s3.zword r e = s.zword r e := fun r hr e he => by
    rw [u3.other r (by rintro rfl; revert hr; decide) e he, u2.other r (by rintro rfl; revert hr; decide) e he,
      h1.other r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide) e he]
  have pw : ∀ n < 32, (wordAt s.mem P (64 * i + 2 * n)).toNat = (f[32 * i + n]!).val ∧ wordAt s.mem P (64 * i + (2 * n + 1)) = 0 := fun n hn => by
    have h := coeffAt_words s.mem P (32 * i + n)
    have hv : (f[32 * i + n]!).val < 3329 := (f[32 * i + n]!).isLt
    rw [polyIs_toNat hf (by rw [n_eq]; omega_using [hi, hn]), show 2 * (32 * i + n) = 64 * i + 2 * n by omega_using []] at h
    refine ⟨by omega_using [h, hv], BitVec.eq_of_toNat_eq ?_⟩
    rw [← Nat.add_assoc]
    change (wordAt s.mem P (64 * i + 2 * n + 1)).toNat = 0
    omega_using [h, hv]
  have x1 : ∀ e < 32, s5.zword .xmm1 e = wordAt s.mem P (64 * i + (2 * (2 * (e / 2) + 1) + e % 2)) := fun e he => by
    have h := hp.c12 (e / 2) (by omega_using [he])
    rw [← c _ (by decide) _ (by omega_using [he]), ← c _ (by decide) _ (by omega_using [he])] at h
    rw [u5.val e he, perm_word (k := 2 * (e / 2) + 1) (by rw [u4.other _ (by decide) _ (by omega_using [he]), show e - e % 2 = 2 * (e / 2) by omega_using []]; exact h.1)
      (by rw [u4.other _ (by decide) _ (by omega_using [he]), show e - e % 2 = 2 * (e / 2) by omega_using []]; exact h.2) (by omega_using [he])]
    split
    · rename_i h'; rw [u4.val _ (by omega_using [h']), w0 _ (by omega_using [h'])]
    · rename_i h'
      rw [u4.other _ (by decide) _ (by omega_using [he]), w2 _ (by omega_using [he]),
        show 32 + (2 * (2 * (e / 2) + 1 - 16) + e % 2) = 2 * (2 * (e / 2) + 1) + e % 2 by omega_using [h']]
  have x0 : ∀ e < 32, s6.zword .xmm0 e = wordAt s.mem P (64 * i + (2 * (2 * (e / 2)) + e % 2)) := fun e he => by
    have h := hp.c11 (e / 2) (by omega_using [he])
    rw [← c _ (by decide) _ (by omega_using [he]), ← c _ (by decide) _ (by omega_using [he])] at h
    rw [u6.val e he, perm_word (k := 2 * (e / 2)) (by
        rw [u5.other _ (by decide) _ (by omega_using [he]), u4.other _ (by decide) _ (by omega_using [he]), show e - e % 2 = 2 * (e / 2) by omega_using []]; exact h.1)
      (by rw [u5.other _ (by decide) _ (by omega_using [he]), u4.other _ (by decide) _ (by omega_using [he]), show e - e % 2 = 2 * (e / 2) by omega_using []]; exact h.2)
      (by omega_using [he])]
    split
    · rename_i h'
      rw [u5.other _ (by decide) _ (by omega_using [h']), u4.other _ (by decide) _ (by omega_using [h']), w0 _ (by omega_using [h'])]
    · rename_i h'
      rw [u5.other _ (by decide) _ (by omega_using [he]), u4.other _ (by decide) _ (by omega_using [he]), w2 _ (by omega_using [he]),
        show 32 + (2 * (2 * (e / 2) - 16) + e % 2) = 2 * (2 * (e / 2)) + e % 2 by omega_using [h']]
  rw [u8.val e he, u7.other .xmm0 (by decide) e he, u7.val e he, x0 e he, u6.other .xmm1 (by decide) _ (by omega_using [he]), x1 _ (by omega_using [he])]
  rcases (by omega_using [] : e % 2 = 0 ∨ e % 2 = 1) with h | h
  · rw [show 64 * i + (2 * (2 * (e / 2)) + e % 2) = 64 * i + 2 * e by omega_using [h],
      show 64 * i + (2 * (2 * ((e + 1 - 2 * (e % 2)) / 2) + 1) + (e + 1 - 2 * (e % 2)) % 2) = 64 * i + (2 * (e + 1) + 1) by omega_using [h],
      (pw (e + 1) (by omega_using [he, h])).2]
    exact (congrArg BitVec.toNat (BitVec.or_zero ..)).trans (pw e he).1
  · rw [show 64 * i + (2 * (2 * (e / 2)) + e % 2) = 64 * i + (2 * (e - 1) + 1) by omega_using [h],
      show 64 * i + (2 * (2 * ((e + 1 - 2 * (e % 2)) / 2) + 1) + (e + 1 - 2 * (e % 2)) % 2) = 64 * i + 2 * e by omega_using [h],
      (pw (e - 1) (by omega_using [he, h])).2]
    exact (congrArg BitVec.toNat (BitVec.zero_or ..)).trans (pw e he).1

end VG.Proof.MlKem.X86_64.Z
