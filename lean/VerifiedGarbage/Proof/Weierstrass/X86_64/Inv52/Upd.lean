module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Lanes
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv52

/-!
# The P-384 IFMA inversion on x86-64: the update of the lanes, quadword by quadword

What each piece of the update (`updStart`, `updLimb`) leaves in each
quadword of the registers it writes, as words of the quadwords before it
(`limb_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Proof.X25519.X86_64.Ifma (mad52)
open VG.Proof.Poly1305.X86_64.Avx2 (sel4)

theorem wp_vs {o : EOp} {is : List Instr} {s : State} {Q : State → Prop} {d : VReg} {f : Nat → BitVec 64}
    (hv : VSet s (o.exec s) d f) (k : ∀ s', VSet s s' d f → WP isa (.block is) s' Q) :
    WP isa (.block (.eop o :: is)) s Q := VG.X86_64.Steps.WP.cons rfl (k _ hv)

theorem wp_ex {i : Instr} {is : List Instr} {s : State} {Q : State → Prop} {P : State → Prop}
    (h : ∃ s', exec i s = some s' ∧ P s') (k : ∀ s', P s' → WP isa (.block is) s' Q) :
    WP isa (.block (i :: is)) s Q := by
  obtain ⟨s', e, p⟩ := h
  exact VG.X86_64.Steps.WP.cons e (k _ p)

theorem ea_eq {s s' : State} (h : s'.gpr = s.gpr) (m : MemOp) : s'.ea m = s.ea m := by
  unfold State.ea; rw [h]

/-- The first half of a limb's sum: the signs' corrections and the high products. -/
def hiPart (b1 b2 : Bool) (x o d a t m : BitVec 64) : BitVec 64 :=
  let h0 := if b1 then 0 - x else 0
  let h1 := if b2 then h0 - o else h0
  mad52 true (mad52 true (mad52 true h1 d x) a o) t m

/-- The second half: the next limb's low products and the carry. -/
def loPart (acc d a t y yo m c : BitVec 64) : BitVec 64 :=
  mad52 false (mad52 false (mad52 false acc d y) a yo) t m + c

/-- A limb below the top, as registers: `X`, `Y` the limbs, `o` the first swapped, `on` the second's
swap, `Z` the result. -/
def limbCode (X Y o on Z : VReg) (m1 m2 : MemOp) : List Instr :=
  [ebin .vpxorq SUM SUM SUM, .kAddSub true SUM .k1 ZERO X, .kAddSub true SUM .k2 SUM o,
    madd true SUM DIAG X, madd true SUM ACR o, .evMadd52Load true SUM TT m1,
    .eop (.vpermq on Y 0xb1), madd false SUM DIAG Y, madd false SUM ACR on,
    .evMadd52Load false SUM TT m2, ebin .vpaddq SUM SUM CAR,
    .eop (.vpsraq CAR SUM 52), ebin .vpandq Z SUM MASKV]

theorem limb_ok (s : State) {X Y o on Z : VReg} {m1 m2 : MemOp}
    (hd : [X, Y, o, ZERO, DIAG, ACR, TT, MASKV, on, Z, CAR, SUM].Nodup)
    (hz : ∀ k, k < 4 → qv s ZERO k = 0)
    (h1 : InRegions (s.rd ++ s.wr) (s.ea m1) 32) (h2 : InRegions (s.rd ++ s.wr) (s.ea m2) 32) :
    WP isa (.block (limbCode X Y o on Z m1 m2)) s fun s' => VKeep s s' ∧ ∀ k, k < 4 →
      let sum := loPart (hiPart ((s.kreg .k1).getLsbD k) ((s.kreg .k2).getLsbD k) (qv s X k) (qv s o k)
        (qv s DIAG k) (qv s ACR k) (qv s TT k) (qword256 (s.mem.readW (s.ea m1) 256) k))
        (qv s DIAG k) (qv s ACR k) (qv s TT k) (qv s Y k) (qv s Y (sel4 177 k))
        (qword256 (s.mem.readW (s.ea m2) 256) k) (qv s CAR k)
      qv s' Z k = sum &&& qv s MASKV k ∧ qv s' CAR k = sum.sshiftRight 52 ∧
        qv s' on k = qv s Y (sel4 177 k) ∧
        ∀ r, r ≠ Z → r ≠ CAR → r ≠ on → r ≠ SUM → qv s' r k = qv s r k := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    at hd
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩, ⟨b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩,
    ⟨c3, c4, c5, c6, c7, c8, c9, c10, c11⟩, ⟨d4, d5, d6, d7, d8, d9, d10, d11⟩,
    ⟨e5, e6, e7, e8, e9, e10, e11⟩, ⟨f6, f7, f8, f9, f10, f11⟩, ⟨g7, g8, g9, g10, g11⟩,
    ⟨h8, h9, h10, h11⟩, ⟨i9, i10, i11⟩, ⟨j10, j11⟩, k11, -⟩ := hd
  have s1 : ¬ SUM = on := fun h => i11 h.symm
  have s2 : ¬ SUM = Z := fun h => j11 h.symm
  have s3 : ¬ SUM = CAR := fun h => k11 h.symm
  have s4 : ¬ CAR = Z := fun h => j10 h.symm
  have s5 : ¬ CAR = on := fun h => i10 h.symm
  have s6 : ¬ Z = on := fun h => i9 h.symm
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
  refine wp_vs (vs_and t12 Z SUM MASKV) fun t13 v13 => ?_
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
    m5, m9, q1, q2, e177, e52, ↓reduceIte, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, b2, b3, b4, b5, b6, b7,
    b8, b9, b10, b11, c3, c4, c5, c6, c7, c8, c9, c10, c11, d4, d5, d6, d7, d8, d9, d10, d11, e5, e6, e7, e8,
    e9, e10, e11, f6, f7, f8, f9, f10, f11, g7, g8, g9, g10, g11, h8, h9, h10, h11, i9, i10, i11, j10, j11,
    k11, s1, s2, s3, s4, s5, s6, hiPart, loPart, true_and, hz k hk]
  intro r q1 q2 q3 q4
  simp only [q1, q2, q3, q4, ↓reduceIte]

/-- The top limb. -/
def topCode (X o Z : VReg) (m1 : MemOp) : List Instr :=
  [ebin .vpxorq SUM SUM SUM, .kAddSub true SUM .k1 ZERO X, .kAddSub true SUM .k2 SUM o,
    madd true SUM DIAG X, madd true SUM ACR o, .evMadd52Load true SUM TT m1,
    ebin .vpsubq SUM SUM UNB, ebin .vpaddq Z SUM CAR]

theorem top_ok (s : State) {X o Z : VReg} {m1 : MemOp}
    (hd : [X, o, ZERO, DIAG, ACR, TT, UNB, CAR, Z, SUM].Nodup)
    (hz : ∀ k, k < 4 → qv s ZERO k = 0) (h1 : InRegions (s.rd ++ s.wr) (s.ea m1) 32) :
    WP isa (.block (topCode X o Z m1)) s fun s' => VKeep s s' ∧ ∀ k, k < 4 →
      qv s' Z k = hiPart ((s.kreg .k1).getLsbD k) ((s.kreg .k2).getLsbD k) (qv s X k) (qv s o k)
        (qv s DIAG k) (qv s ACR k) (qv s TT k) (qword256 (s.mem.readW (s.ea m1) 256) k) - qv s UNB k +
        qv s CAR k ∧
        ∀ r, r ≠ Z → r ≠ SUM → qv s' r k = qv s r k := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    at hd
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨b2, b3, b4, b5, b6, b7, b8, b9⟩,
    ⟨c3, c4, c5, c6, c7, c8, c9⟩, ⟨d4, d5, d6, d7, d8, d9⟩, ⟨e5, e6, e7, e8, e9⟩, ⟨f6, f7, f8, f9⟩,
    ⟨g7, g8, g9⟩, ⟨h8, h9⟩, i9, -⟩ := hd
  have s1 : ¬ SUM = Z := fun h => i9 h.symm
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
  refine wp_vs (vs_add t7 Z SUM CAR) fun t8 v8 => ?_
  have k8 := k5.trans (v6.keep.trans (v7.keep.trans v8.keep))
  refine WP.block_nil_iff.mpr ⟨k8, fun k hk => ?_⟩
  have m5 : t5.mem.readW (t5.ea m1) 256 = s.mem.readW (s.ea m1) 256 := by rw [k5.mem, ea_eq k5.gpr]
  have q1 : t1.kreg = s.kreg := v1.keep.kreg
  have q2 : t2.kreg = s.kreg := v2.keep.kreg.trans q1
  set_option linter.unusedSimpArgs false in
  simp only [v8.qv_eq _ hk, v7.qv_eq _ hk, v6.qv_eq _ hk, v5.qv_eq _ hk, v4.qv_eq _ hk, v3.qv_eq _ hk,
    v2.qv_eq _ hk, v1.qv_eq _ hk, m5, q1, q2, ↓reduceIte, a1, a2, a3, a4, a5, a6, a7, a8, a9, b2, b3, b4, b5,
    b6, b7, b8, b9, c3, c4, c5, c6, c7, c8, c9, d4, d5, d6, d7, d8, d9, e5, e6, e7, e8, e9, f6, f7, f8, f9,
    g7, g8, g9, h8, h9, i9, s1, hiPart, true_and, hz k hk]
  intro r q1 q2
  simp only [q1, q2, ↓reduceIte]

/-- The start of the update. -/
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
    MINVV, DEV, xr, X, vr, List.getD, List.getElem?_cons_zero, Option.getD_some, VReg.hi.injEq, VReg.lo.injEq]
  intro r q1 q2 q3 q4 q5 q6 q7
  simp only [q1, q2, q3, q4, q5, q6, q7, ↓reduceIte]

end VG.Proof.Weierstrass.X86_64.Inv52
