module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52W9.Lane
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.VecRun
import VerifiedGarbage.Proof.Framework.Block

/-!
# The P-521 IFMA inversion on x86-64: the update in place, piece by piece

`Inv52`'s update (`Inv52.Prog`) with eleven limbs updated in place: limb `j` out replaces limb `j`
in `X[j]` once limb `j + 1`'s low products have read its neighbour, so `Prog U i s` holds the
limbs out below `i` and the limbs in from `i` on (`limb_piece`, `top_piece`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52W9

open VG VG.X86_64
open VG.Impl.Weierstrass.X86_64.Inv52 (SUM CAR DIAG ACR UNB TT VO VON ZERO MASKV BIASV MINVV DEV ND NC X0
  ebin madd fr)
open VG.Impl.Weierstrass.X86_64.Inv52W9 (xr X MV updStart updLimb)
open VG.Proof.Weierstrass.X86_64.Inv52 (UIn MASK52 oR VSet VKeep wp_vs wp_ex ea_eq hiPart loPart limbCode topCode
  vs_xor_self ex_kAddSub vs_madd ex_evMadd52Load vs_perm vs_add vs_sraq vs_and vs_sub vs_srlq ex_evLoad
  FrameOk fr_rw ea_fr sl readW_sl' sel177 VOut VOut.of_keep store256_fr sl_write sl_write_self256)
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Proof.X25519.X86_64.Ifma (mad52)
open VG.Proof.Poly1305.X86_64.Avx2 (sel4)

/-! ## A limb in place -/

theorem limb_okI (s : State) {X Y o on : VReg} {m1 m2 : MemOp}
    (hd : [X, Y, o, ZERO, DIAG, ACR, TT, MASKV, on, CAR, SUM].Nodup)
    (hz : ∀ k, k < 4 → qv s ZERO k = 0)
    (h1 : InRegions (s.rd ++ s.wr) (s.ea m1) 32) (h2 : InRegions (s.rd ++ s.wr) (s.ea m2) 32) :
    WP isa (.block (limbCode X Y o on X m1 m2)) s fun s' => VKeep s s' ∧ ∀ k, k < 4 →
      let sum := loPart (hiPart ((s.kreg .k1).getLsbD k) ((s.kreg .k2).getLsbD k) (qv s X k) (qv s o k)
        (qv s DIAG k) (qv s ACR k) (qv s TT k) (qword256 (s.mem.readW (s.ea m1) 256) k))
        (qv s DIAG k) (qv s ACR k) (qv s TT k) (qv s Y k) (qv s Y (sel4 177 k))
        (qword256 (s.mem.readW (s.ea m2) 256) k) (qv s CAR k)
      qv s' X k = sum &&& qv s MASKV k ∧ qv s' CAR k = sum.sshiftRight 52 ∧
        qv s' on k = qv s Y (sel4 177 k) ∧
        ∀ r, r ≠ X → r ≠ CAR → r ≠ on → r ≠ SUM → qv s' r k = qv s r k := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    at hd
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, ⟨b2, b3, b4, b5, b6, b7, b8, b9, b10⟩,
    ⟨c3, c4, c5, c6, c7, c8, c9, c10⟩, ⟨d4, d5, d6, d7, d8, d9, d10⟩,
    ⟨e5, e6, e7, e8, e9, e10⟩, ⟨f6, f7, f8, f9, f10⟩, ⟨g7, g8, g9, g10⟩,
    ⟨h8, h9, h10⟩, ⟨i9, i10⟩, j10, -⟩ := hd
  have s1 : ¬ SUM = on := fun h => i10 h.symm
  have s2 : ¬ SUM = X := fun h => a10 h.symm
  have s3 : ¬ SUM = CAR := fun h => j10 h.symm
  have s4 : ¬ CAR = X := fun h => a9 h.symm
  have s5 : ¬ CAR = on := fun h => i9 h.symm
  have s6 : ¬ X = on := a8
  have s7 : ¬ on = X := fun h => a8 h.symm
  unfold limbCode ebin madd
  refine wp_vs (vs_xor_self s SUM SUM) fun t1 v1 => ?_
  refine wp_ex (ex_kAddSub t1 true SUM .k1 (by decide) ZERO X) fun t2 v2 => ?_
  refine wp_ex (ex_kAddSub t2 true SUM .k2 (by decide) SUM o) fun t3 v3 => ?_
  refine wp_vs (vs_madd t3 true SUM DIAG X) fun t4 v4 => ?_
  refine wp_vs (vs_madd t4 true SUM ACR o) fun t5 v5 => ?_
  have k5 := v1.keep.trans (v2.keep.trans (v3.keep.trans (v4.keep.trans v5.keep)))
  refine wp_ex (ex_evMadd52Load t5 true SUM TT m1 (by rw [k5.rd, k5.wr, ea_eq k5.gpr]; exact h1))
    fun t6 v6 => ?_
  refine wp_vs (vs_perm t6 on Y 0xb1) fun t7 v7 => ?_
  refine wp_vs (vs_madd t7 false SUM DIAG Y) fun t8 v8 => ?_
  refine wp_vs (vs_madd t8 false SUM ACR on) fun t9 v9 => ?_
  have k9 := k5.trans (v6.keep.trans (v7.keep.trans (v8.keep.trans v9.keep)))
  refine wp_ex (ex_evMadd52Load t9 false SUM TT m2 (by rw [k9.rd, k9.wr, ea_eq k9.gpr]; exact h2))
    fun t10 v10 => ?_
  refine wp_vs (vs_add t10 SUM SUM CAR) fun t11 v11 => ?_
  refine wp_vs (vs_sraq t11 CAR SUM (n := 52) (by decide)) fun t12 v12 => ?_
  refine wp_vs (vs_and t12 X SUM MASKV) fun t13 v13 => ?_
  have k13 := k9.trans (v10.keep.trans (v11.keep.trans (v12.keep.trans v13.keep)))
  refine WP.block_nil_iff.mpr ⟨k13, fun k hk => ?_⟩
  have m5 : t5.mem.readW (t5.ea m1) 256 = s.mem.readW (s.ea m1) 256 := by rw [k5.mem, ea_eq k5.gpr]
  have m9 : t9.mem.readW (t9.ea m2) 256 = s.mem.readW (s.ea m2) 256 := by rw [k9.mem, ea_eq k9.gpr]
  have q1 : t1.kreg = s.kreg := v1.keep.kreg
  have q2 : t2.kreg = s.kreg := v2.keep.kreg.trans q1
  have e177 : (0xb1 : BitVec 8).toNat = 177 := rfl
  have e52 : (52 : BitVec 8).toNat = 52 := rfl
  have hs : ∀ j, j < 4 → sel4 177 j < 4 := fun j _ => VG.Proof.Poly1305.X86_64.Avx2.sel4_lt _ _
  set_option linter.unusedSimpArgs false in
  simp only [v13.qv_eq _ hk, v12.qv_eq _ hk, v11.qv_eq _ hk, v10.qv_eq _ hk, v9.qv_eq _ hk, v8.qv_eq _ hk,
    v7.qv_eq _ hk, v6.qv_eq _ hk, v5.qv_eq _ hk, v4.qv_eq _ hk, v3.qv_eq _ hk, v2.qv_eq _ hk, v1.qv_eq _ hk,
    v6.qv_eq _ (hs k hk), v5.qv_eq _ (hs k hk), v4.qv_eq _ (hs k hk), v3.qv_eq _ (hs k hk),
    v2.qv_eq _ (hs k hk), v1.qv_eq _ (hs k hk),
    m5, m9, q1, q2, e177, e52, ↓reduceIte, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, b2, b3, b4, b5, b6, b7,
    b8, b9, b10, c3, c4, c5, c6, c7, c8, c9, c10, d4, d5, d6, d7, d8, d9, d10, e5, e6, e7, e8,
    e9, e10, f6, f7, f8, f9, f10, g7, g8, g9, g10, h8, h9, h10, i9, i10, j10, s1, s2, s3, s4, s5, s6, s7,
    hiPart, loPart, true_and, hz k hk]
  intro r q1 q2 q3 q4
  simp only [q1, q2, q3, q4, ↓reduceIte]

theorem top_okI (s : State) {X o : VReg} {m1 : MemOp}
    (hd : [X, o, ZERO, DIAG, ACR, TT, UNB, CAR, SUM].Nodup)
    (hz : ∀ k, k < 4 → qv s ZERO k = 0) (h1 : InRegions (s.rd ++ s.wr) (s.ea m1) 32) :
    WP isa (.block (topCode X o X m1)) s fun s' => VKeep s s' ∧ ∀ k, k < 4 →
      qv s' X k = hiPart ((s.kreg .k1).getLsbD k) ((s.kreg .k2).getLsbD k) (qv s X k) (qv s o k)
        (qv s DIAG k) (qv s ACR k) (qv s TT k) (qword256 (s.mem.readW (s.ea m1) 256) k) - qv s UNB k +
        qv s CAR k ∧
        ∀ r, r ≠ X → r ≠ SUM → qv s' r k = qv s r k := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    at hd
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨b2, b3, b4, b5, b6, b7, b8⟩,
    ⟨c3, c4, c5, c6, c7, c8⟩, ⟨d4, d5, d6, d7, d8⟩, ⟨e5, e6, e7, e8⟩, ⟨f6, f7, f8⟩,
    ⟨g7, g8⟩, h8, -⟩ := hd
  have s1 : ¬ SUM = X := fun h => a8 h.symm
  unfold topCode ebin madd
  refine wp_vs (vs_xor_self s SUM SUM) fun t1 v1 => ?_
  refine wp_ex (ex_kAddSub t1 true SUM .k1 (by decide) ZERO X) fun t2 v2 => ?_
  refine wp_ex (ex_kAddSub t2 true SUM .k2 (by decide) SUM o) fun t3 v3 => ?_
  refine wp_vs (vs_madd t3 true SUM DIAG X) fun t4 v4 => ?_
  refine wp_vs (vs_madd t4 true SUM ACR o) fun t5 v5 => ?_
  have k5 := v1.keep.trans (v2.keep.trans (v3.keep.trans (v4.keep.trans v5.keep)))
  refine wp_ex (ex_evMadd52Load t5 true SUM TT m1 (by rw [k5.rd, k5.wr, ea_eq k5.gpr]; exact h1))
    fun t6 v6 => ?_
  refine wp_vs (vs_sub t6 SUM SUM UNB) fun t7 v7 => ?_
  refine wp_vs (vs_add t7 X SUM CAR) fun t8 v8 => ?_
  have k8 := k5.trans (v6.keep.trans (v7.keep.trans v8.keep))
  refine WP.block_nil_iff.mpr ⟨k8, fun k hk => ?_⟩
  have m5 : t5.mem.readW (t5.ea m1) 256 = s.mem.readW (s.ea m1) 256 := by rw [k5.mem, ea_eq k5.gpr]
  have q1 : t1.kreg = s.kreg := v1.keep.kreg
  have q2 : t2.kreg = s.kreg := v2.keep.kreg.trans q1
  set_option linter.unusedSimpArgs false in
  simp only [v8.qv_eq _ hk, v7.qv_eq _ hk, v6.qv_eq _ hk, v5.qv_eq _ hk, v4.qv_eq _ hk, v3.qv_eq _ hk,
    v2.qv_eq _ hk, v1.qv_eq _ hk, m5, q1, q2, ↓reduceIte, a1, a2, a3, a4, a5, a6, a7, a8, b2, b3, b4, b5,
    b6, b7, b8, c3, c4, c5, c6, c7, c8, d4, d5, d6, d7, d8, e5, e6, e7, e8, f6, f7, f8,
    g7, g8, h8, s1, hiPart, true_and, hz k hk]
  intro r q1 q2
  simp only [q1, q2, ↓reduceIte]

/-- The start of the update, from `X[0]`. -/
theorem start_ok (s : State) (hd : ND ≠ NC)
    (hn : InRegions (s.rd ++ s.wr) (s.ea (fr ND)) 32) (hc : InRegions (s.rd ++ s.wr) (s.ea (fr NC)) 32)
    (hm : InRegions (s.rd ++ s.wr) (s.ea (fr MV)) 32) :
    WP isa (.block updStart) s fun s' => VKeep s s' ∧ ∀ k, k < 4 →
      let nd := qword256 (s.mem.readW (s.ea (fr ND)) 256) k
      let nc := qword256 (s.mem.readW (s.ea (fr NC)) 256) k
      let d := nd &&& qv s MASKV k
      let a := nc &&& qv s MASKV k
      let low := mad52 false (mad52 false 0 d (qv s (xr 0) k)) a (qv s (xr 0) (sel4 177 k))
      let t := mad52 false 0 (low &&& qv s MASKV k) (qv s MINVV k) &&& qv s DEV k
      let sum := mad52 false low t (qword256 (s.mem.readW (s.ea (fr MV)) 256) k)
      qv s' DIAG k = d ∧ qv s' ACR k = a ∧ qv s' UNB k = (nd + nc).sshiftRight 1 - qv s BIASV k ∧
        qv s' VO k = qv s (xr 0) (sel4 177 k) ∧ qv s' TT k = t ∧ qv s' CAR k = sum >>> 52 ∧
        ∀ r, r ≠ DIAG → r ≠ ACR → r ≠ UNB → r ≠ VO → r ≠ TT → r ≠ CAR → r ≠ SUM → qv s' r k = qv s r k := by
  have _ := hd
  unfold updStart ebin madd
  refine wp_ex (ex_evLoad s DIAG (fr ND) hn) fun t1 v1 => ?_
  refine wp_ex (ex_evLoad t1 ACR (fr NC) (by rw [v1.keep.rd, v1.keep.wr, ea_eq v1.keep.gpr]; exact hc))
    fun t2 v2 => ?_
  refine wp_vs (vs_add t2 UNB DIAG ACR) fun t3 v3 => ?_
  refine wp_vs (vs_sraq t3 UNB UNB (n := 1) (by decide)) fun t4 v4 => ?_
  refine wp_vs (vs_sub t4 UNB UNB BIASV) fun t5 v5 => ?_
  refine wp_vs (vs_and t5 DIAG DIAG MASKV) fun t6 v6 => ?_
  refine wp_vs (vs_and t6 ACR ACR MASKV) fun t7 v7 => ?_
  refine wp_vs (vs_perm t7 VO (xr 0) 0xb1) fun t8 v8 => ?_
  refine wp_vs (vs_xor_self t8 SUM SUM) fun t9 v9 => ?_
  refine wp_vs (vs_madd t9 false SUM DIAG (xr 0)) fun t10 v10 => ?_
  refine wp_vs (vs_madd t10 false SUM ACR VO) fun t11 v11 => ?_
  refine wp_vs (vs_and t11 CAR SUM MASKV) fun t12 v12 => ?_
  refine wp_vs (vs_xor_self t12 TT TT) fun t13 v13 => ?_
  refine wp_vs (vs_madd t13 false TT CAR MINVV) fun t14 v14 => ?_
  refine wp_vs (vs_and t14 TT TT DEV) fun t15 v15 => ?_
  have k15 := v1.keep.trans (v2.keep.trans (v3.keep.trans (v4.keep.trans (v5.keep.trans (v6.keep.trans
    (v7.keep.trans (v8.keep.trans (v9.keep.trans (v10.keep.trans (v11.keep.trans (v12.keep.trans
    (v13.keep.trans (v14.keep.trans v15.keep)))))))))))))
  refine wp_ex (ex_evMadd52Load t15 false SUM TT (fr MV) (by rw [k15.rd, k15.wr, ea_eq k15.gpr]; exact hm))
    fun t16 v16 => ?_
  refine wp_vs (vs_srlq t16 CAR SUM (n := 52) (by decide)) fun t17 v17 => ?_
  have k17 := k15.trans (v16.keep.trans v17.keep)
  refine WP.block_nil_iff.mpr ⟨k17, fun k hk => ?_⟩
  have m1 : t1.mem.readW (t1.ea (fr NC)) 256 = s.mem.readW (s.ea (fr NC)) 256 := by
    rw [v1.keep.mem, ea_eq v1.keep.gpr]
  have m15 : t15.mem.readW (t15.ea (fr MV)) 256 = s.mem.readW (s.ea (fr MV)) 256 := by
    rw [k15.mem, ea_eq k15.gpr]
  have e177 : (0xb1 : BitVec 8).toNat = 177 := rfl
  have e52 : (52 : BitVec 8).toNat = 52 := rfl
  have e1 : (1 : BitVec 8).toNat = 1 := rfl
  have hs : sel4 177 k < 4 := VG.Proof.Poly1305.X86_64.Avx2.sel4_lt _ _
  set_option linter.unusedSimpArgs false in
  simp only [v17.qv_eq _ hk, v16.qv_eq _ hk, v15.qv_eq _ hk, v14.qv_eq _ hk, v13.qv_eq _ hk, v12.qv_eq _ hk,
    v11.qv_eq _ hk, v10.qv_eq _ hk, v9.qv_eq _ hk, v8.qv_eq _ hk, v7.qv_eq _ hk, v6.qv_eq _ hk, v5.qv_eq _ hk,
    v4.qv_eq _ hk, v3.qv_eq _ hk, v2.qv_eq _ hk, v1.qv_eq _ hk, v7.qv_eq _ hs, v6.qv_eq _ hs,
    v5.qv_eq _ hs, v4.qv_eq _ hs, v3.qv_eq _ hs, v2.qv_eq _ hs, v1.qv_eq _ hs,
    m1, m15, e177, e52, e1, ↓reduceIte, true_and, reduceCtorEq, SUM, CAR, DIAG, ACR, UNB, VO, TT, MASKV, BIASV,
    MINVV, DEV, VG.Impl.Weierstrass.X86_64.Inv52.vr, xr, X, List.getD, List.getElem?_cons_zero, Option.getD_some,
    VReg.hi.injEq, VReg.lo.injEq]
  intro r q1 q2 q3 q4 q5 q6 q7
  simp only [q1, q2, q3, q4, q5, q6, q7, ↓reduceIte]

/-! ## The update's state -/

/-- The update's constants in place. -/
def Base (U : UIn) (s : State) : Prop :=
  ∀ k, k < 4 → qv s MASKV k = MASK52 ∧ qv s ZERO k = 0 ∧ qv s MINVV k = U.minv k ∧ qv s DEV k = U.dev k ∧
    qv s BIASV k = U.bias k ∧ (s.kreg .k1).getLsbD k = U.b1 k ∧ (s.kreg .k2).getLsbD k = U.b2 k ∧
    qword256 (sl s.mem (s.gpr .rdi) ND 256) k = U.nd k ∧ qword256 (sl s.mem (s.gpr .rdi) NC 256) k = U.nc k ∧
    ∀ j, j < 11 → qword256 (sl s.mem (s.gpr .rdi) (MV + 32 * j) 256) k = U.m j k

/-- The first `i` pieces of the update done: the limbs out below `i`, the limbs in from `i` on. -/
def Prog (U : UIn) (i : Nat) (s : State) : Prop :=
  ∀ k, k < 4 →
    (∀ j, i ≤ j → j < 11 → qv s (xr j) k = U.x j k) ∧
    (0 < i → qv s DIAG k = U.d k ∧ qv s ACR k = U.a k ∧ qv s TT k = U.t k ∧ qv s UNB k = U.unb k) ∧
    (0 < i → i < 11 → qv s CAR k = U.carW i k ∧ qv s (oR i) k = U.y i k) ∧
    (∀ j, j < i → qv s (xr j) k = U.outW11 j k) ∧
    (∀ j, j < i → j < 3 → qword256 (sl s.mem (s.gpr .rdi) (X0 + 32 * j) 256) k = U.outW11 j k)

/-! ## Registers apart -/

theorem limb_nodup : ∀ j, j < 10 →
    [xr j, xr (j + 1), oR j, ZERO, DIAG, ACR, TT, MASKV, oR (j + 1), CAR, SUM].Nodup := by decide
theorem top_nodup : [xr 10, oR 10, ZERO, DIAG, ACR, TT, UNB, CAR, SUM].Nodup := by decide

theorem xr_apart : ∀ j, j < 11 → xr j ≠ MASKV ∧ xr j ≠ ZERO ∧ xr j ≠ MINVV ∧ xr j ≠ DEV ∧ xr j ≠ BIASV ∧
    xr j ≠ DIAG ∧ xr j ≠ ACR ∧ xr j ≠ TT ∧ xr j ≠ UNB ∧ xr j ≠ CAR ∧ xr j ≠ SUM ∧ xr j ≠ VO ∧ xr j ≠ VON ∧
    ∀ j', j' < 11 → j' ≠ j → xr j ≠ xr j' := by decide
theorem oR_apart : ∀ i, i < 12 → oR i ≠ MASKV ∧ oR i ≠ ZERO ∧ oR i ≠ MINVV ∧ oR i ≠ DEV ∧ oR i ≠ BIASV ∧
    oR i ≠ DIAG ∧ oR i ≠ ACR ∧ oR i ≠ TT ∧ oR i ≠ UNB ∧ oR i ≠ CAR ∧ oR i ≠ SUM ∧
    ∀ j', j' < 11 → oR i ≠ xr j' := by decide

/-! ## A limb below the top -/

theorem updLimb_eq : ∀ j, j < 10 → updLimb j =
    limbCode (xr j) (xr (j + 1)) (oR j) (oR (j + 1)) (xr j) (fr (MV + 32 * j)) (fr (MV + 32 * (j + 1))) ++
      (if j < 3 then [.evStore (fr (X0 + 32 * j)) (xr j)] else []) := by decide

/-- The dump of limb `j` (or none): a write of the frame at `X0 + 32 j`. -/
theorem dump_ok {s : State} (hF : FrameOk s) (j : Nat) :
    WP isa (.block (if j < 3 then [.evStore (fr (X0 + 32 * j)) (xr j)] else [])) s fun s' =>
      s'.gpr = s.gpr ∧ s'.kreg = s.kreg ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ (∀ r k, qv s' r k = qv s r k) ∧
      (∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (j < 3 → o + n / 8 ≤ X0 + 32 * j ∨ X0 + 32 * j + 32 ≤ o) →
        sl s'.mem (s'.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n) ∧
      (j < 3 → sl s'.mem (s'.gpr .rdi) (X0 + 32 * j) 256 = s.vy (xr j)) := by
  by_cases hj : j < 3
  · simp only [hj, ↓reduceIte]
    have e := store256_fr hF (o := X0 + 32 * j)
      (by simp only [X0, VG.Impl.Weierstrass.X86_64.Inv52.FRAME]; omega) (s.vy (xr j))
    refine VG.X86_64.Steps.WP.cons e (WP.block_nil ?_)
    refine ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun o n hn hlt ho => ?_, fun _ => sl_write_self256 _ _ _ _⟩
    exact sl_write _ _ _ hn (by omega) (by simp only [X0]; omega) (ho trivial)
  · simp only [hj, ↓reduceIte]
    exact WP.block_nil ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun h => h.elim⟩

theorem limb_piece (U : UIn) {j : Nat} (hj : j < 10) {s : State} (hF : FrameOk s) (hB : Base U s)
    (hP : Prog U j s)
    (hM : ∀ k, k < 4 → qv s DIAG k = U.d k ∧ qv s ACR k = U.a k ∧ qv s TT k = U.t k ∧ qv s UNB k = U.unb k ∧
      qv s CAR k = U.carW j k ∧ qv s (oR j) k = U.y j k) :
    WP isa (.block (updLimb j)) s fun s' => Base U s' ∧ Prog U (j + 1) s' ∧ VOut s s' := by
  have hz : ∀ k, k < 4 → qv s ZERO k = 0 := fun k hk => (hB k hk).2.1
  have hm1 := fr_rw hF (o := MV + 32 * j) (k := 32) (by simp only [MV, VG.Impl.Weierstrass.X86_64.Inv52.FRAME]; omega)
  have hm2 := fr_rw hF (o := MV + 32 * (j + 1)) (k := 32)
    (by simp only [MV, VG.Impl.Weierstrass.X86_64.Inv52.FRAME]; omega)
  rw [← ea_fr] at hm1 hm2
  rw [updLimb_eq j hj, WP.block_append_iff]
  refine (limb_okI s (limb_nodup j hj) hz hm1 hm2).mono fun s1 ⟨hk1, hl⟩ => ?_
  have hF1 : FrameOk s1 := by unfold FrameOk; rw [hk1.wr, hk1.gpr]; exact hF
  refine (dump_ok hF1 j).mono fun s2 ⟨g2, k2, r2, w2, q2, ma, mb⟩ => ?_
  have gs : s2.gpr = s.gpr := g2.trans hk1.gpr
  have ms : ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (j < 3 → o + n / 8 ≤ X0 + 32 * j ∨ X0 + 32 * j + 32 ≤ o) →
      sl s2.mem (s2.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n := fun o n hn hl ho => by
    rw [ma o n hn hl ho, hk1.mem, hk1.gpr]
  have key : ∀ k, k < 4 → qv s2 (xr j) k = U.outW11 j k ∧ qv s2 CAR k = U.carW (j + 1) k ∧
      qv s2 (oR (j + 1)) k = U.y (j + 1) k ∧
      ∀ r, r ≠ xr j → r ≠ CAR → r ≠ oR (j + 1) → r ≠ SUM → qv s2 r k = qv s r k := by
    intro k hk
    obtain ⟨bM, -, -, -, -, bk1, bk2, -, -, bm⟩ := hB k hk
    have px := (hP k hk).1
    have px' := (hP _ (sel177 k hk)).1
    obtain ⟨mD, mA, mT, -, mC, mO⟩ := hM k hk
    have h := hl k hk
    simp only [ea_fr, readW_sl', bk1, bk2, px j (le_refl j) (by omega), bm j (by omega),
      px (j + 1) (by omega) (by omega), bm (j + 1) (by omega), px' (j + 1) (by omega) (by omega), mD, mA, mT, mC,
      mO, bM] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_, ?_, fun r a b c d => by rw [q2, h4 r a b c d]⟩
    · rw [q2, h1]; simp only [UIn.outW11, UIn.sumW, UIn.sumOf, UIn.hiW, UIn.y, hj, ↓reduceIte]
    · rw [q2, h2]; simp only [UIn.carW, UIn.sumOf, UIn.hiW, UIn.y]
    · rw [q2, h3]; rfl
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -, -, -, -, nx⟩ := xr_apart j (by omega)
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, -, -, ox⟩ := oR_apart (j + 1) (by omega)
  refine ⟨fun k hk => ?_, fun k hk => ?_, ⟨gs, k2.trans hk1.kreg, r2.trans hk1.rd, w2.trans hk1.wr,
    fun o n hn hl ho => ms o n hn hl fun _ => by omega⟩⟩
  · have K := (key k hk).2.2.2
    obtain ⟨bM, bZ, bMi, bD, bB, bk1, bk2, bnd, bnc, bm⟩ := hB k hk
    refine ⟨by rw [K _ (Ne.symm n1) (by decide) (Ne.symm o1) (by decide)]; exact bM,
      by rw [K _ (Ne.symm n2) (by decide) (Ne.symm o2) (by decide)]; exact bZ,
      by rw [K _ (Ne.symm n3) (by decide) (Ne.symm o3) (by decide)]; exact bMi,
      by rw [K _ (Ne.symm n4) (by decide) (Ne.symm o4) (by decide)]; exact bD,
      by rw [K _ (Ne.symm n5) (by decide) (Ne.symm o5) (by decide)]; exact bB,
      by rw [k2, hk1.kreg]; exact bk1, by rw [k2, hk1.kreg]; exact bk2,
      by rw [ms ND 256 (by decide) (by simp only [ND]; omega) fun _ => by simp only [ND, X0]; omega]; exact bnd,
      by rw [ms NC 256 (by decide) (by simp only [NC]; omega) fun _ => by simp only [NC, X0]; omega]; exact bnc,
      fun j' hj' => ?_⟩
    rw [ms _ 256 (by decide) (by simp only [MV]; omega) fun h3 => by simp only [MV, X0]; omega]
    exact bm j' hj'
  · have K := (key k hk).2.2.2
    obtain ⟨px, -, -, pN, pX⟩ := hP k hk
    obtain ⟨mD, mA, mT, mU, -, -⟩ := hM k hk
    refine ⟨fun j' h1 h2 => ?_, fun _ => ⟨?_, ?_, ?_, ?_⟩, fun _ _ => ⟨(key k hk).2.1, (key k hk).2.2.1⟩,
      fun j' hj' => ?_, fun j' hj' h3 => ?_⟩
    · have a := xr_apart j' h2
      rw [K _ ((xr_apart j' h2).2.2.2.2.2.2.2.2.2.2.2.2.2 j (by omega) (by omega)) a.2.2.2.2.2.2.2.2.2.1
        (Ne.symm ((oR_apart (j + 1) (by omega)).2.2.2.2.2.2.2.2.2.2.2 j' h2)) a.2.2.2.2.2.2.2.2.2.2.1]
      exact px j' (by omega) h2
    · rw [K _ (Ne.symm n6) (by decide) (Ne.symm o6) (by decide)]; exact mD
    · rw [K _ (Ne.symm n7) (by decide) (Ne.symm o7) (by decide)]; exact mA
    · rw [K _ (Ne.symm n8) (by decide) (Ne.symm o8) (by decide)]; exact mT
    · rw [K _ (Ne.symm n9) (by decide) (Ne.symm o9) (by decide)]; exact mU
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | rfl
      · have a := xr_apart j' (by omega)
        rw [K _ (a.2.2.2.2.2.2.2.2.2.2.2.2.2 j (by omega) (by omega)) a.2.2.2.2.2.2.2.2.2.1
          (Ne.symm (ox j' (by omega))) a.2.2.2.2.2.2.2.2.2.2.1]
        exact pN j' h
      · exact (key k hk).1
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | rfl
      · rw [ms _ 256 (by decide) (by simp only [X0]; omega) fun _ => by simp only [X0]; omega]
        exact pX j' h h3
      · rw [mb h3]
        show qv s1 (xr j') k = _
        rw [← q2]; exact (key k hk).1

/-! ## The first piece: the start and limb 0 -/

theorem start_piece (U : UIn) {s : State} (hF : FrameOk s) (hB : Base U s) (hP : Prog U 0 s) :
    WP isa (.block (updStart ++ updLimb 0)) s fun s' => Base U s' ∧ Prog U 1 s' ∧ VOut s s' := by
  have hn := fr_rw hF (o := ND) (k := 32) (by decide)
  have hc := fr_rw hF (o := NC) (k := 32) (by decide)
  have hm := fr_rw hF (o := MV) (k := 32) (by decide)
  rw [← ea_fr] at hn hc hm
  rw [WP.block_append_iff]
  refine (start_ok s (by decide) hn hc hm).mono fun s1 ⟨hk1, hl⟩ => ?_
  have hF1 : FrameOk s1 := by unfold FrameOk; rw [hk1.wr, hk1.gpr]; exact hF
  have key : ∀ k, k < 4 → qv s1 DIAG k = U.d k ∧ qv s1 ACR k = U.a k ∧ qv s1 UNB k = U.unb k ∧
      qv s1 VO k = U.y 0 k ∧ qv s1 TT k = U.t k ∧ qv s1 CAR k = U.carW 0 k ∧
      ∀ r, r ≠ DIAG → r ≠ ACR → r ≠ UNB → r ≠ VO → r ≠ TT → r ≠ CAR → r ≠ SUM → qv s1 r k = qv s r k := by
    intro k hk
    obtain ⟨bM, -, bMi, bD, bB, -, -, bnd, bnc, bm⟩ := hB k hk
    have px := (hP k hk).1
    have px' := (hP _ (sel177 k hk)).1
    have h := hl k hk
    have e0 : MV = MV + 32 * 0 := rfl
    rw [e0] at h
    simp only [ea_fr, readW_sl', bM, bnd, bnc, px 0 (le_refl 0) (by decide), bm 0 (by decide),
      px' 0 (le_refl 0) (by decide), bMi, bD, bB] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hB1 : Base U s1 := by
    intro k hk
    have K := (key k hk).2.2.2.2.2.2
    obtain ⟨bM, bZ, bMi, bD, bB, bk1, bk2, bnd, bnc, bm⟩ := hB k hk
    exact ⟨by rw [K _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact bM,
      by rw [K _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact bZ,
      by rw [K _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact bMi,
      by rw [K _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact bD,
      by rw [K _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact bB,
      by rw [hk1.kreg]; exact bk1, by rw [hk1.kreg]; exact bk2, by rw [hk1.mem, hk1.gpr]; exact bnd,
      by rw [hk1.mem, hk1.gpr]; exact bnc, fun j hj => by rw [hk1.mem, hk1.gpr]; exact bm j hj⟩
  have hP0 : Prog U 0 s1 := fun k hk => by
    refine ⟨fun j _ hj => ?_, fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (Nat.lt_irrefl 0),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    obtain ⟨-, -, -, -, -, a6, a7, a8, a9, a10, a11, a12, -⟩ := xr_apart j hj
    rw [(key k hk).2.2.2.2.2.2 _ (Ne.symm (Ne.symm a6)) a7 a9 a12 a8 a10 a11]
    exact (hP k hk).1 j (Nat.zero_le _) hj
  have hM0 : ∀ k, k < 4 → qv s1 DIAG k = U.d k ∧ qv s1 ACR k = U.a k ∧ qv s1 TT k = U.t k ∧
      qv s1 UNB k = U.unb k ∧ qv s1 CAR k = U.carW 0 k ∧ qv s1 (oR 0) k = U.y 0 k := fun k hk =>
    let h := key k hk
    ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.1⟩
  exact (limb_piece U (j := 0) (by decide) hF1 hB1 hP0 hM0).mono fun s2 ⟨b, p, v⟩ =>
    ⟨b, p, (VOut.of_keep hk1).trans v⟩

/-! ## The last piece: the top limb -/

theorem updLimb10 : updLimb 10 = topCode (xr 10) (oR 10) (xr 10) (fr (MV + 32 * 10)) := by decide

theorem top_piece (U : UIn) {s : State} (hF : FrameOk s) (hB : Base U s) (hP : Prog U 10 s) :
    WP isa (.block (updLimb 10)) s fun s' => Base U s' ∧ Prog U 11 s' ∧ VOut s s' := by
  have hm := fr_rw hF (o := MV + 32 * 10) (k := 32) (by decide)
  rw [← ea_fr] at hm
  have hz : ∀ k, k < 4 → qv s ZERO k = 0 := fun k hk => (hB k hk).2.1
  rw [updLimb10]
  refine (top_okI s top_nodup hz hm).mono fun s1 ⟨hk1, hl⟩ => ?_
  refine ⟨fun k hk => ?_, fun k hk => ?_, VOut.of_keep hk1⟩
  · have K := fun r a b => (hl k hk).2 r a b
    obtain ⟨bM, bZ, bMi, bD, bB, bk1, bk2, bnd, bnc, bm⟩ := hB k hk
    exact ⟨by rw [K _ (by decide) (by decide)]; exact bM, by rw [K _ (by decide) (by decide)]; exact bZ,
      by rw [K _ (by decide) (by decide)]; exact bMi, by rw [K _ (by decide) (by decide)]; exact bD,
      by rw [K _ (by decide) (by decide)]; exact bB,
      by rw [hk1.kreg]; exact bk1, by rw [hk1.kreg]; exact bk2, by rw [hk1.mem, hk1.gpr]; exact bnd,
      by rw [hk1.mem, hk1.gpr]; exact bnc, fun j hj => by rw [hk1.mem, hk1.gpr]; exact bm j hj⟩
  · have K := fun r a b => (hl k hk).2 r a b
    obtain ⟨px, hP1, hP2, mN, mX⟩ := hP k hk
    obtain ⟨mD, mA, mT, mU⟩ := hP1 (by decide)
    obtain ⟨mC, mO⟩ := hP2 (by decide) (by decide)
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -, -, -, -, nx⟩ := xr_apart 10 (by decide)
    refine ⟨fun j h1 h2 => absurd h2 (by omega), fun _ => ⟨?_, ?_, ?_, ?_⟩, fun _ h => absurd h (by decide),
      fun j hj => ?_, fun j hj h3 => ?_⟩
    · rw [K _ (Ne.symm n6) (by decide)]; exact mD
    · rw [K _ (Ne.symm n7) (by decide)]; exact mA
    · rw [K _ (Ne.symm n8) (by decide)]; exact mT
    · rw [K _ (Ne.symm n9) (by decide)]; exact mU
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · rw [K _ (Ne.symm (nx j (by omega) (by omega))) (xr_apart j (by omega)).2.2.2.2.2.2.2.2.2.2.1]
        exact mN j h
      · obtain ⟨bM, -, -, -, -, bk1, bk2, -, -, bm⟩ := hB k hk
        have h := (hl k hk).1
        simp only [ea_fr, readW_sl', bk1, bk2, px 10 (le_refl _) (by decide), bm 10 (by decide), mD, mA, mT, mC,
          mO, mU] at h
        rw [h]; simp only [UIn.outW11, UIn.hiW, Nat.lt_irrefl, ↓reduceIte]
    · rw [hk1.mem, hk1.gpr]; exact mX j (by omega) h3

end VG.Proof.Weierstrass.X86_64.Inv52W9
