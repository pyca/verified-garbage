module

public import VerifiedGarbage.Proof.MlKem.X86_64.ZNtt
public import VerifiedGarbage.Proof.MlKem.X86_64.EncMul
public import VerifiedGarbage.Proof.MlKem.X86_64.RowY
public import VerifiedGarbage.Proof.MlKem.X86_64.KgMul16
import VerifiedGarbage.Proof.MlKem.X86_64.VLay
import VerifiedGarbage.Proof.MlKem.PolyW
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

theorem mov_ok (s : State) (r r' : Reg) : WP isa (.block [.mov r (.reg r')]) s (One r (s.gpr r') s) :=
  WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (one_of ..)⟩

theorem cnt_ok (s : State) (r : Reg) {n : Nat} (hn : n < 256) :
    WP isa (.block [.mov32 r (.imm (BitVec.ofNat 32 n))]) s (One r (BitVec.ofNat 64 n) s) := by
  have h : (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega_using [hn]
  rw [← h]
  exact WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (one_of ..)⟩

theorem add2_ok (s : State) (r r' : Reg) {c c' : Nat} (hc : c < 2 ^ 31) (hc' : c' < 2 ^ 31) :
    WP isa (.block [.alu .add r (.imm (BitVec.ofNat 32 c)), .alu .add r' (.imm (BitVec.ofNat 32 c'))]) s fun s' =>
      ∃ s1, One r (s.gpr r + BitVec.ofNat 64 c) s s1 ∧ One r' (s1.gpr r' + BitVec.ofNat 64 c') s1 s' :=
  (WP.block_append_iff (M := isa) (l₁ := ([.alu .add r (.imm (BitVec.ofNat 32 c))] : List Instr))).mpr
    (WP.mono (add_ok s r hc) fun s1 o1 => WP.mono (add_ok s1 r' hc') fun _ o2 => ⟨s1, o1, o2⟩)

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

/-! ## `encrypt_mul` -/

section
open DecMul (cov_one sub_v)
open EncMul (uP aP tP yP cP tv dUC dTC dUU in_vec t_frame rU rC)
open EncMulY (yv16 colW colW_length colW_get a16_addr a16_frame y16_frame vecAtW16_map_get mmtv_length mmtv_getD)

/-- The registers `encryptMul` writes. -/
abbrev emRegs : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r9, .r10, .r11]

/-- What holds throughout. -/
structure EB (k : Nat) (s₀ s : State) : Prop where
  keep : Keep emRegs s₀ s
  frame : Frame [vR (uP s₀) (k + 1), cR (cP s₀)] s₀.mem s.mem
  r9 : s.gpr .r9 = s.syms zTbl
  q : ∀ e < 32, s.zword .xmm15 e = 3329#16

theorem EB.one {k : Nat} {s₀ s s' : State} (h : EB k s₀ s) {r : Reg} {v : BitVec 64} (o : One r v s s') (hr : r ∈ emRegs) (h9 : r ≠ .r9) :
    EB k s₀ s' where
  keep := (h.keep.trans o.keep).mono fun r' hr' => (List.mem_append.mp hr').elim id fun h => by rw [List.mem_singleton.mp h]; exact hr
  frame := by rw [o.mem]; exact h.frame
  r9 := by rw [o.keep.gpr (by simpa using Ne.symm h9), o.syms]; exact h.r9
  q e he := by rw [o.zw]; exact h.q e he

theorem EB.kept {k : Nat} {s₀ s s' : State} (h : EB k s₀ s) {o : Addr} (K : Kept o s s')
    (ho : Region.Sub (pR o) (vR (uP s₀) (k + 1)) ∨ Region.Sub (pR o) (cR (cP s₀))) : EB k s₀ s' where
  keep := (h.keep.trans (show Keep [] s s' from ⟨fun r _ => by rw [K.gpr], K.rd, K.wr⟩)).mono (by simp)
  frame := h.frame.trans (K.frame.sub fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ho.elim (fun h => ⟨_, by simp, h⟩) fun h => ⟨_, by simp, h⟩)
  r9 := by rw [K.gpr, K.syms]; exact h.r9
  q := K.q

/-- The first factors of row `i`. -/
abbrev rowL (k : Nat) (s₀ : State) (i : Nat) : List Poly := if i < k then colW s₀.mem (aP s₀) k i else tv k s₀

/-- Sum `i`. -/
abbrev rowS (k : Nat) (s₀ : State) (i : Nat) : Poly := dotP (rowL k s₀ i) (yv16 k s₀) k

theorem rowL_length (k : Nat) (s₀ : State) (i : Nat) : (rowL k s₀ i).length = k := by
  rw [rowL]; split
  · exact colW_length ..
  · exact vecAt_length ..

theorem yv16_length (k : Nat) (s₀ : State) : (yv16 k s₀).length = k := by rw [yv16, List.length_map, vecAtW_length]

theorem row_acc (k : Nat) (s₀ : State) (i : Nat) :
    Acc (fun j => (rowL k s₀ i)[j]!) (fun j => (yv16 k s₀)[j]!) (dotP (rowL k s₀ i) (yv16 k s₀)) k :=
  ⟨dotP_zero _ _, fun j hj => dotP_succ (by rw [rowL_length]; exact hj) (by rw [yv16_length]; exact hj)⟩

/-- After `j` transforms. -/
structure NI (k : Nat) (s₀ : State) (j : Nat) (s : State) : Prop extends EB k s₀ s where
  rdi : s.gpr .rdi = uP s₀
  rsi : s.gpr .rsi = aP s₀
  rdx : s.gpr .rdx = tP s₀
  rcx : s.gpr .rcx = yP s₀ + BitVec.ofNat 64 (512 * j)
  r11 : s.gpr .r11 = cP s₀ + BitVec.ofNat 64 (1024 * j)
  fac : ∀ j' < j, Fac s.mem (cP s₀ + BitVec.ofNat 64 (1024 * j')) (yv16 k s₀)[j']!

/-- After `i` rows. -/
structure RI (k : Nat) (s₀ : State) (i : Nat) (s : State) : Prop extends EB k s₀ s where
  rdi : s.gpr .rdi = uP s₀ + BitVec.ofNat 64 (1024 * i)
  rsi : s.gpr .rsi = aP s₀ + BitVec.ofNat 64 (512 * i)
  rdx : s.gpr .rdx = tP s₀
  fac : ∀ j < k, Fac s.mem (cP s₀ + BitVec.ofNat 64 (1024 * j)) (yv16 k s₀)[j]!
  sumC : SumC s
  done : ∀ i' < i, ∀ e < 256, Rep 1 (wordAt s.mem (uP s₀ + BitVec.ofNat 64 (1024 * i')) e) (rowS k s₀ i')[e]!

/-- After `i` inverse transforms. -/
structure VI (k : Nat) (s₀ : State) (i : Nat) (s : State) : Prop extends EB k s₀ s where
  rdi : s.gpr .rdi = uP s₀ + BitVec.ofNat 64 (1024 * i)
  done : ∀ i' < i, PolyIs s.mem (uP s₀ + BitVec.ofNat 64 (1024 * i')) (VG.Spec.MlKem.nttInv (rowS k s₀ i'))
  rest : ∀ i', i ≤ i' → i' < k + 1 → ∀ e < 256, Rep 1 (wordAt s.mem (uP s₀ + BitVec.ofNat 64 (1024 * i')) e) (rowS k s₀ i')[e]!

theorem NI.r10 {k : Nat} {s₀ : State} {j : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : NI k s₀ j s) : NI k s₀ j s' where
  toEB := h.toEB.one o (by decide) (by decide)
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  rsi := by rw [o.keep.gpr (by decide)]; exact h.rsi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  rcx := by rw [o.keep.gpr (by decide)]; exact h.rcx
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  fac := by rw [o.mem]; exact h.fac

theorem SumC.one {r : Reg} {v : BitVec 64} {s s' : State} (o : One r v s s') (h : SumC s) : SumC s' :=
  ⟨fun e he => by rw [o.zw]; exact h.c13 e he, fun d hd => by rw [o.zw, o.zw]; exact h.c14 d hd⟩

theorem RI.r10 {k : Nat} {s₀ : State} {j : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : RI k s₀ j s) : RI k s₀ j s' where
  toEB := h.toEB.one o (by decide) (by decide)
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  rsi := by rw [o.keep.gpr (by decide)]; exact h.rsi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  fac := by rw [o.mem]; exact h.fac
  sumC := h.sumC.one o
  done := by rw [o.mem]; exact h.done

theorem VI.r10 {k : Nat} {s₀ : State} {j : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : VI k s₀ j s) : VI k s₀ j s' where
  toEB := h.toEB.one o (by decide) (by decide)
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  done := by rw [o.mem]; exact h.done
  rest := by rw [o.mem]; exact h.rest

theorem words_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr} (hd : ∀ r ∈ rs, (pR p).Disjoint r) {f : Poly}
    (h : ∀ e < 256, Rep 1 (wordAt m p e) f[e]!) : ∀ e < 256, Rep 1 (wordAt m' p e) f[e]! := fun e he => by
  rw [wordAt_frame hf hd (by omega_using [he])]; exact h e he

theorem sub_c1 {k j : Nat} (hk : k ≤ 4) (hj : j < k) (p : Addr) : Region.Sub (pR (p + BitVec.ofNat 64 (1024 * j))) (cR p) :=
  Offset.sub_base p (by omega_using [hk, hj])

theorem const_rows :
    (∀ e < 32, BitVec.ofNat 16 ((rows.getD 0 []).getD e default).val = 3329#16 ∧
      BitVec.ofNat 16 ((rows.getD 83 []).getD e default).val = W.qinvW) ∧
    ∀ d < 16, (BitVec.ofNat 16 ((rows.getD 84 []).getD (2 * d) default).val = W.qW ∧
        BitVec.ofNat 16 ((rows.getD 84 []).getD (2 * d + 1) default).val = 0) ∧
      (BitVec.ofNat 16 ((rows.getD 7 []).getD (2 * d) default).val = BitVec.ofNat 16 (2 * d) ∧
        BitVec.ofNat 16 ((rows.getD 7 []).getD (2 * d + 1) default).val = 0) ∧
      BitVec.ofNat 16 ((rows.getD 8 []).getD (2 * d) default).val = BitVec.ofNat 16 (2 * d + 1) ∧
        BitVec.ofNat 16 ((rows.getD 8 []).getD (2 * d + 1) default).val = 0 := by decide +kernel

/-- Two rows of the table. -/
theorem zrow2_ok {s : State} {a b : XReg} (hab : a ≠ b) {m n : Nat} (hm : m < 85) (hn : n < 85) (h9 : s.gpr .r9 = s.syms zTbl) :
    WP isa (.block [zrow a m, zrow b n]) s fun s' => Same [a, b] s s' ∧ ∀ e < 32,
      s'.zword a e = BitVec.ofNat 16 ((rows.getD m []).getD e default).val ∧
      s'.zword b e = BitVec.ofNat 16 ((rows.getD n []).getD e default).val := by
  refine (WP.block_append_iff (M := isa) (l₁ := ([zrow a m] : List Instr))).mpr (WP.mono (ztbl_ok hm h9) fun s1 u1 =>
    WP.mono (ztbl_ok hn (by rw [u1.gpr, u1.syms]; exact h9)) fun s2 u2 => ⟨u1.same.trans u2.same, fun e he => ⟨?_, u2.val e he⟩⟩)
  rw [u2.other a hab e he, u1.val e he]

theorem EB.same {k : Nat} {s₀ s s' : State} (h : EB k s₀ s) {ds : List XReg} (u : Same ds s s') (hd : .xmm15 ∉ ds) : EB k s₀ s' where
  keep := (h.keep.trans (show Keep [] s s' from ⟨fun r _ => by rw [u.gpr], u.rd, u.wr⟩)).mono (by simp)
  frame := by rw [u.mem]; exact h.frame
  r9 := by rw [u.gpr, u.syms]; exact h.r9
  q e he := by rw [u.other _ hd e he]; exact h.q e he

section
variable {k : Nat} {s₀ : State} (hp : (encMulK16 k).pre s₀) (hk : k ≤ 4)
include hp hk

theorem ntt_step {j : Nat} (hj : j < k) {s : State} (h : NI k s₀ j s) :
    WP isa (.block (nttG .rcx .r11 ++ ([.alu .add .rcx (.imm 512), .alu .add .r11 (.imm 1024)] : List Instr))) s fun s' =>
      NI k s₀ (j + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have hY := y16_frame hp h.frame hj
  have hrd : s.rd = _ := h.keep.2.1.trans hp.1
  have hwr : s.wr = _ := h.keep.2.2.trans hp.2.1
  rw [WP.block_append_iff]
  refine WP.mono (nttG_ok (F := polyAtW 16 s₀.mem (yP s₀ + BitVec.ofNat 64 (512 * j))) h.r9 h.q (by
    rw [h.rcx, hrd]
    exact (cov_one (R := ⟨yP s₀, 512 * k⟩) (by simp) (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hk, hj])))) (by
    rw [h.r11, hwr]
    exact cov_one (R := cR (cP s₀)) (by simp) (Offset.contains_base _ (by omega_using [hk, hj]) (by omega_using [hk, hj]))) (by
    rw [h.rcx]
    exact fun i hi => Rep.of_can (polyIsW_toNat hY hi))) fun s1 ⟨F, K⟩ => ?_
  rw [h.r11] at F K
  have b1 := h.toEB.kept K (.inr (sub_c1 hk hj _))
  refine WP.mono (add2_ok s1 .rcx .r11 (c := 512) (c' := 1024) (by decide) (by decide)) fun s3 ⟨s2, o2, o3⟩ => ⟨?_, by
    rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]⟩
  exact {
    toEB := (b1.one o2 (by decide) (by decide)).one o3 (by decide) (by decide)
    rdi := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]; exact h.rdi
    rsi := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]; exact h.rsi
    rdx := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]; exact h.rdx
    rcx := by rw [o3.keep.gpr (by decide), o2.val, K.gpr, h.rcx]; exact ptr_step ..
    r11 := by rw [o3.val, o2.keep.gpr (by decide), K.gpr, h.r11]; exact ptr_step ..
    fac := fun j' hj' => by
      rw [o3.mem, o2.mem]
      by_cases e : j' = j
      · subst e; rw [vecAtW16_map_get _ _ hj]; exact F
      · exact (h.fac j' (by omega_using [hj', e])).frame K.frame fun r hr => by
          rw [List.mem_singleton.mp hr]
          exact Offset.disjoint _ (by omega_using [hj', e]) (by omega_using [hk, hj', hj]) (by omega_using [hk, hj]) }

/-- Row `i`, from `rowLoop_ok` for it. -/
theorem row_end {i : Nat} (hi : i < k + 1) {D : Nat → Addr} {s s1 : State} (h : RI k s₀ i s) (r : RInv s D (rowS k s₀ i) 8 s1) :
    EB k s₀ s1 ∧ (∀ j < k, Fac s1.mem (cP s₀ + BitVec.ofNat 64 (1024 * j)) (yv16 k s₀)[j]!) ∧ SumC s1 ∧
      ∀ i' < i + 1, ∀ e < 256, Rep 1 (wordAt s1.mem (uP s₀ + BitVec.ofNat 64 (1024 * i')) e) (rowS k s₀ i')[e]! := by
  have hf := r.frame
  have hd := r.done
  rw [h.rdi] at hf hd
  refine ⟨{ keep := (h.keep.trans r.keep).mono (by decide), frame := h.frame.trans (hf.sub fun r hr => ?_), r9 := ?_, q := ?_ },
    fun j hj => (h.fac j hj).frame hf fun r hr => ?_, ⟨fun e he => ?_, fun d hd => ⟨?_, ?_⟩⟩, fun i' hi' => ?_⟩
  · rw [List.mem_singleton.mp hr]; exact ⟨_, by simp, sub_v _ hi⟩
  · rw [r.keep.gpr (by decide), r.syms]; exact h.r9
  · intro e he; rw [r.vec _ (by decide) e he]; exact h.q e he
  · rw [List.mem_singleton.mp hr]; exact (((dUC hp).sub_left (sub_v _ hi)).sub_right (sub_c1 hk hj _)).symm
  · rw [r.vec _ (by decide) e he]; exact h.sumC.c13 e he
  · rw [r.vec _ (by decide) _ (by omega_using [hd])]; exact (h.sumC.c14 d hd).1
  · rw [r.vec _ (by decide) _ (by omega_using [hd])]; exact (h.sumC.c14 d hd).2
  · by_cases e : i' = i
    · subst e; exact hd
    · exact words_frame hf (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact dUU hk (by omega_using [hi, hi', e]) hi e) (h.done i' (by omega_using [hi', e]))


/-- The hypotheses of `rowLoop_ok` about memory. -/
theorem row_mem {i : Nat} (hi : i < k + 1) {s : State} (h : RI k s₀ i s) :
    (∀ j < k, Fac s.mem (s.gpr .r8 + BitVec.ofNat 64 (1024 * j)) (yv16 k s₀)[j]!) ∧
    (∀ j < k, (pR (s.gpr .r8 + BitVec.ofNat 64 (1024 * j))).Disjoint (pR (s.gpr .rdi))) ∧
    Covers [⟨s.gpr .r8, 1024 * k⟩] (s.rd ++ s.wr) ∧ Covers [pR (s.gpr .rdi)] s.wr := by
  have h8 : s.gpr .r8 = cP s₀ := h.keep.gpr (by decide)
  have hwr : s.wr = _ := h.keep.2.2.trans hp.2.1
  rw [h8, h.rdi, hwr]
  refine ⟨h.fac, fun j hj => (((dUC hp).sub_left (sub_v _ hi)).sub_right (sub_c1 hk hj _)).symm, Covers.right ?_, ?_⟩
  · have := Offset.contains_base (cP s₀) (n := 1024 * k) (d := 0) (k := 4096) (by omega_using [hk]) (by omega_using [])
    rw [add_ofNat_zero] at this
    exact cov_one (by simp) this
  · exact cov_one (by simp) (in_vec _ (by omega_using [hk]) hi)

theorem row_step (hk0 : k ≠ 0) {i : Nat} (hi : i < k) {s : State} (h : RI k s₀ i s) :
    WP isa (.seq (row (512 * k) k) (.block [.alu .add .rsi (.imm 512), .alu .add .rdi (.imm 1024)])) s fun s' =>
      RI k s₀ (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  obtain ⟨m1, m2, m3, m4⟩ := row_mem hp hk (by omega_using [hi]) h
  have hrd : s.rd = _ := h.keep.2.1.trans hp.1
  have hL : ∀ j < k, (rowL k s₀ i)[j]! = polyAtW 16 s₀.mem (aP s₀ + BitVec.ofNat 64 (512 * (k * j + i))) := fun j hj => by
    rw [rowL, ite_eq_left hi, colW_get _ _ hi hj]
  have hkk : ∀ j < k, k * j + i < k * k := fun j hj =>
    Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; omega_using [hi]) (Nat.mul_le_mul_left k (Nat.succ_le_of_lt hj))
  rw [row, ← List.append_nil (_ ++ sumOut .rdi)]
  refine WP.seq (WP.mono (rowLoop_ok (ld := fun j => [.vmovdqu32Load .xmm0 (ax .rsi (512 * k * j))]) (ex := []) (D := fun _ => tP s₀) hk hk0
    (row_acc k s₀ i) h.rdx h.sumC m1 m2 m3 m4 (fun b hb u r j hj => ?_) (fun _ _ u hu => WP.block_nil ?_)) fun s1 r => ?_)
  · change LdOk _ ((rowL k s₀ i)[j]!) b u
    have hsi : u.gpr .rsi = aP s₀ + BitVec.ofNat 64 (512 * i) := (r.keep.gpr (by decide)).trans h.rsi
    have hf := h.frame.trans (r.frame.sub (rs' := [vR (uP s₀) (k + 1), cR (cP s₀)]) fun r hr => by
      rw [List.mem_singleton.mp hr, h.rdi]; exact ⟨_, List.mem_cons_self .., sub_v _ (by omega_using [hi])⟩)
    rw [hL j hj]
    refine ld16_ok hb r.rax (by rw [hsi, a16_addr]) ?_ fun e he => polyIsW_toNat (a16_frame hp hf (hkk j hj)) he
    rw [r.keep.2.1, hrd]
    have h1 := hkk j hj
    have h2 : k * k ≤ 16 := Nat.mul_le_mul hk hk
    exact cov_one (R := ⟨aP s₀, 512 * (k * k)⟩) (by simp) (Offset.contains_base _ (by omega_using [h1]) (by omega_using [h1, h2]))
  · exact ⟨hu, Keep.refl _ _, rfl, fun _ _ => rfl, rfl⟩
  obtain ⟨b1, f1, c1, d1⟩ := row_end hp hk (by omega_using [hi]) h r
  refine WP.mono (add2_ok s1 .rsi .rdi (c := 512) (c' := 1024) (by decide) (by decide)) fun s3 ⟨s2, o2, o3⟩ => ⟨?_, by
    rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), r.keep.gpr (by decide)]⟩
  exact {
    toEB := (b1.one o2 (by decide) (by decide)).one o3 (by decide) (by decide)
    rdi := by rw [o3.val, o2.keep.gpr (by decide), r.keep.gpr (by decide), h.rdi]; exact ptr_step ..
    rsi := by rw [o3.keep.gpr (by decide), o2.val, r.keep.gpr (by decide), h.rsi]; exact ptr_step ..
    rdx := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide)]; exact r.rdx
    fac := by rw [o3.mem, o2.mem]; exact f1
    sumC := (c1.one o2).one o3
    done := by rw [o3.mem, o2.mem]; exact d1 }

theorem row32_step (hk0 : k ≠ 0) {s : State} (h : RI k s₀ k s) (hP : PackC s) :
    WP isa (row32 k) s fun s' => EB k s₀ s' ∧ s'.gpr .rdi = s.gpr .rdi ∧
      ∀ i' < k + 1, ∀ e < 256, Rep 1 (wordAt s'.mem (uP s₀ + BitVec.ofNat 64 (1024 * i')) e) (rowS k s₀ i')[e]! := by
  obtain ⟨m1, m2, m3, m4⟩ := row_mem hp hk (by omega_using []) h
  have hrd : s.rd = _ := h.keep.2.1.trans hp.1
  refine WP.mono (rowLoop_ok (ld := fun j => pack (1024 * j)) (ex := [.alu .add .rdx (.imm 64)]) (D := fun b => tP s₀ + BitVec.ofNat 64 (64 * b)) hk hk0
    (row_acc k s₀ k) (by rw [h.rdx, Nat.mul_zero, add_ofNat_zero]) h.sumC m1 m2 m3 m4 (fun b hb u r j hj => ?_) (fun b _ u hu => ?_)) fun s1 r => ?_
  · change LdOk _ ((rowL k s₀ k)[j]!) b u
    have hf := h.frame.trans (r.frame.sub (rs' := [vR (uP s₀) (k + 1), cR (cP s₀)]) fun r hr => by
      rw [List.mem_singleton.mp hr, h.rdi]; exact ⟨_, List.mem_cons_self .., sub_v _ (by omega_using [])⟩)
    rw [rowL, ite_eq_right (Nat.lt_irrefl k), vecAt_get _ _ hj]
    refine pack_ok hb ⟨fun d hd => ?_, fun d hd => ?_⟩ r.rax r.rdx rfl ?_ (t_frame hp hf hj)
    · rw [r.vec _ (by decide) _ (by omega_using [hd]), r.vec _ (by decide) _ (by omega_using [hd])]; exact hP.c11 d hd
    · rw [r.vec _ (by decide) _ (by omega_using [hd]), r.vec _ (by decide) _ (by omega_using [hd])]; exact hP.c12 d hd
    · rw [r.keep.2.1, hrd]
      exact (cov_one (R := vR (tP s₀) k) (by simp) (in_vec _ (by omega_using [hk]) hj)).left
  · have := add_ok u .rdx (c := 64) (by decide)
    rw [hu, ptr_step] at this
    exact this
  · obtain ⟨b1, _, _, d1⟩ := row_end hp hk (by omega_using []) h r
    exact ⟨b1, r.keep.gpr (by decide), d1⟩

theorem inv_step {i : Nat} (hi : i < k + 1) {s : State} (h : VI k s₀ i s) :
    WP isa (.block (nttInv .rdi ++ ([.alu .add .rdi (.imm 1024)] : List Instr))) s fun s' => VI k s₀ (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  rw [WP.block_append_iff]
  refine WP.mono (nttInv_ok (F := rowS k s₀ i) h.r9 h.q (by
    rw [h.rdi, show s.wr = _ from h.keep.2.2.trans hp.2.1]
    exact cov_one (by simp) (in_vec _ (by omega_using [hk]) hi)) (by rw [h.rdi]; exact h.rest i (Nat.le_refl _) hi)) fun s1 ⟨F, K⟩ => ?_
  rw [h.rdi] at F K
  refine WP.mono (add_ok s1 .rdi (c := 1024) (by decide)) fun s2 o => ⟨?_, by rw [o.keep.gpr (by decide), K.gpr]⟩
  have hd : ∀ i' < k + 1, i' ≠ i → ∀ r ∈ [pR (uP s₀ + BitVec.ofNat 64 (1024 * i))], (pR (uP s₀ + BitVec.ofNat 64 (1024 * i'))).Disjoint r :=
    fun i' hi' e r hr => by rw [List.mem_singleton.mp hr]; exact dUU hk hi' hi e
  exact {
    toEB := (h.toEB.kept K (.inl (sub_v _ hi))).one o (by decide) (by decide)
    rdi := by rw [o.val, K.gpr, h.rdi]; exact ptr_step ..
    done := fun i' hi' => by
      rw [o.mem]
      by_cases e : i' = i
      · subst e; exact F
      · exact polyIs_frame K.frame (hd i' (by omega_using [hi, hi']) e) (h.done i' (by omega_using [hi', e]))
    rest := fun i' h1 h2 => by
      rw [o.mem]; exact words_frame K.frame (hd i' h2 (by omega_using [h1])) (h.rest i' (by omega_using [h1]) h2) }

omit hp hk in
theorem start_ok : WP isa (.block (pro ++ ([.mov .r11 (.reg .r8)] : List Instr))) s₀ (NI k s₀ 0) := by
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  have o1 : One .r9 (s₀.syms zTbl) s₀ (s₀.setReg .r9 (s₀.syms zTbl)) := one_of ..
  generalize s₀.setReg .r9 (s₀.syms zTbl) = s1 at o1
  refine (WP.block_append_iff (M := isa) (l₁ := ([zrow .xmm15 0] : List Instr))).mpr
    (WP.mono (ztbl_ok (by decide) (by rw [o1.val, o1.syms])) fun s2 u2 => WP.mono (mov_ok s2 .r11 .r8) fun s3 o3 => ?_)
  have g : ∀ r, r ≠ .r9 → r ≠ .r11 → s3.gpr r = s₀.gpr r := fun r h9 h11 => by
    rw [o3.keep.gpr (by simpa using h11), u2.gpr, o1.keep.gpr (by simpa using h9)]
  exact {
    keep := ⟨fun r hr => g r (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide)), by
      rw [o3.keep.2.1, u2.rd, o1.keep.2.1], by rw [o3.keep.2.2, u2.wr, o1.keep.2.2]⟩
    frame := by rw [o3.mem, u2.mem, o1.mem]; exact Frame.refl _ _
    r9 := by rw [o3.keep.gpr (by decide), u2.gpr, o1.val, o3.syms, u2.syms, o1.syms]
    q := fun e he => by rw [o3.zw, u2.val e he]; exact (const_rows.1 e he).1
    rdi := g _ (by decide) (by decide)
    rsi := g _ (by decide) (by decide)
    rdx := g _ (by decide) (by decide)
    rcx := by rw [g _ (by decide) (by decide), Nat.mul_zero, add_ofNat_zero]
    r11 := by rw [o3.val, u2.gpr, o1.keep.gpr (by decide), Nat.mul_zero, add_ofNat_zero]
    fac := fun _ h => absurd h (Nat.not_lt_zero _) }

theorem wp_enc (hk0 : k ≠ 0) : WP isa (encryptMul k) s₀ fun s' => gprPreserved s₀ s' ∧ (encMulK16 k).post s₀ s' := by
  refine WP.seq (WP.mono (start_ok (k := k) (s₀ := s₀)) fun s1 h1 => ?_)
  refine WP.seq (WP.mono (r10Loop_ok (by omega_using [hk0]) (by omega_using [hk]) (NI k s₀) (fun _ _ _ _ o h => h.r10 o)
    (fun j hj s h => ntt_step hp hk hj h) h1) fun s2 h2 => ?_)
  refine WP.seq (WP.mono (zrow2_ok (by decide) (by decide) (by decide) h2.r9) fun s3 ⟨u3, v3⟩ => ?_)
  have h3 : RI k s₀ 0 s3 := {
    toEB := h2.toEB.same u3 (by decide)
    rdi := by rw [u3.gpr, h2.rdi, Nat.mul_zero, add_ofNat_zero]
    rsi := by rw [u3.gpr, h2.rsi, Nat.mul_zero, add_ofNat_zero]
    rdx := by rw [u3.gpr]; exact h2.rdx
    fac := by rw [u3.mem]; exact h2.fac
    sumC := ⟨fun e he => by rw [(v3 e he).1]; exact (const_rows.1 e he).2, fun d hd => by
      rw [(v3 _ (by omega_using [hd])).2, (v3 _ (by omega_using [hd])).2]; exact (const_rows.2 d hd).1⟩
    done := fun _ h => absurd h (Nat.not_lt_zero _) }
  refine WP.seq (WP.mono (r10Loop_ok (by omega_using [hk0]) (by omega_using [hk]) (RI k s₀) (fun _ _ _ _ o h => h.r10 o)
    (fun i hi s h => row_step hp hk hk0 hi h) h3) fun s4 h4 => ?_)
  refine WP.seq (WP.mono (zrow2_ok (by decide) (by decide) (by decide) h4.r9) fun s5 ⟨u5, v5⟩ => ?_)
  have h5 : RI k s₀ k s5 := {
    toEB := h4.toEB.same u5 (by decide)
    rdi := by rw [u5.gpr]; exact h4.rdi
    rsi := by rw [u5.gpr]; exact h4.rsi
    rdx := by rw [u5.gpr]; exact h4.rdx
    fac := by rw [u5.mem]; exact h4.fac
    sumC := ⟨fun e he => by rw [u5.other _ (by decide) e he]; exact h4.sumC.c13 e he, fun d hd => by
      rw [u5.other _ (by decide) _ (by omega_using [hd]), u5.other _ (by decide) _ (by omega_using [hd])]; exact h4.sumC.c14 d hd⟩
    done := by rw [u5.mem]; exact h4.done }
  refine WP.seq (WP.mono (row32_step hp hk hk0 h5 ⟨fun d hd => ?_, fun d hd => ?_⟩) fun s6 ⟨b6, g6, d6⟩ => ?_)
  · rw [(v5 _ (by omega_using [hd])).1, (v5 _ (by omega_using [hd])).1]; exact (const_rows.2 d hd).2.1
  · rw [(v5 _ (by omega_using [hd])).2, (v5 _ (by omega_using [hd])).2]; exact (const_rows.2 d hd).2.2
  refine WP.seq (WP.mono (sub_ok s6 .rdi (c := 1024 * k) (by omega_using [hk])) fun s7 o7 => ?_)
  have h7 : VI k s₀ 0 s7 := {
    toEB := b6.one o7 (by decide) (by decide)
    rdi := by rw [o7.val, g6, h5.rdi, Nat.mul_zero, add_ofNat_zero]; exact BitVec.add_sub_cancel ..
    done := fun _ h => absurd h (Nat.not_lt_zero _)
    rest := fun i' _ h => by rw [o7.mem]; exact d6 i' h }
  refine WP.seq (WP.mono (r10Loop_ok (by omega_using []) (by omega_using [hk]) (VI k s₀) (fun _ _ _ _ o h => h.r10 o)
    (fun i hi s h => inv_step hp hk hi h) h7) fun s8 h8 => ?_)
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨⟨fun r hr => h8.keep.gpr ?_, ?_⟩, ?_⟩⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine h8.frame.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [rU hp, rC hp]
  · refine ⟨by rw [List.length_append, mmtv_length]; rfl, fun i hi => ?_⟩
    have := h8.done i hi
    rw [rowS, dotP_full (rowL_length ..) (yv16_length ..), rowL] at this
    by_cases h : i < k
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [mmtv_length]; exact h), ← List.getD_eq_getElem?_getD, mmtv_getD _ _ h]
      rw [ite_eq_left h] at this
      exact this
    · obtain rfl : i = k := by omega_using [hi, h]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [mmtv_length]), mmtv_length, Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some]
      rw [ite_eq_right h] at this
      exact this

end
end

end VG.Proof.MlKem.X86_64.Z
