module

public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeBodiesY
meta import VerifiedGarbage.Proof.MlKem.X86_64.KpkeBodiesY
import VerifiedGarbage.Proof.MlKem.X86_64.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
meta import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
meta import VerifiedGarbage.Proof.MlKem.X86_64.Lit
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.MlKem.X86_64.DecMulV
meta import VerifiedGarbage.Proof.MlKem.X86_64.DecMulV
import VerifiedGarbage.Impl.MlKem.X86_64.Frag
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegSetOrder
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Masked
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.MlKem.PolyW
import VerifiedGarbage.Proof.MlKem.X86_64.FinY
import VerifiedGarbage.Proof.MlKem.X86_64.EncMulV
import VerifiedGarbage.Proof.MlKem.X86_64.KpkeAcc
import VerifiedGarbage.Proof.MlKem.X86_64.RowY
import VerifiedGarbage.Proof.MlKem.X86_64.VLay42
import VerifiedGarbage.Proof.MlKem.X86_64.VMxcsr
import VerifiedGarbage.Proof.MlKem.X86_64.VPack
import VerifiedGarbage.Proof.MlKem.X86_64.YNttPack
meta import VerifiedGarbage.Impl.MlKem.X86_64.Frag
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegSetOrder
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.WriteBytes
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Masked
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86_64.Sse
meta import VerifiedGarbage.Proof.Framework.X86_64.Words
meta import VerifiedGarbage.Proof.MlKem.PolyW
meta import VerifiedGarbage.Proof.MlKem.X86_64.FinY
meta import VerifiedGarbage.Proof.MlKem.X86_64.EncMulV
meta import VerifiedGarbage.Proof.MlKem.X86_64.KpkeAcc
meta import VerifiedGarbage.Proof.MlKem.X86_64.VLay42
meta import VerifiedGarbage.Proof.MlKem.X86_64.VMxcsr
meta import VerifiedGarbage.Proof.MlKem.X86_64.VPack
meta import VerifiedGarbage.Proof.MlKem.X86_64.YNttPack

/-!
# ML-KEM on x86-64: `vg_mlkem_keygen_mul`, verified

Its loops run from the steps of `KpkeBodiesY.lean` (`wp_allS`), for each backend and rank,
and its constant time (one check: the rank is in `r9`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem

namespace KgMul

open EncMul (r14v r14v_shr r14v_sub1 r14v_test r14v_add r14v_sub256 r14v_cmp k_shl10 r14v_init loop_until sx255
  sx256 hiR hi_dis_c hi_dis_c0 hi_dis_tab sub_hi in_vec)
open DecMul (sub_c sub_c0 sub_v in_c in_c0 in_v dis_cc cov_one sx1024 sx2048)

/-- After the products `0, …, j - 1` of row `i` of `vg_mlkem_keygen_mul`, accumulated, with `r13` and
`r12` at `Â[i, j]` and `ŝ[j]`. -/
structure PInvL (k : Nat) (s₀ : State) (R : AccRep) (T : TabRep) (i j : Nat) (s : State) : Prop
    extends Base k s₀ s where
  r14 : s.gpr .r14 = r14v k (k - i) (k - j)
  rbp : s.gpr .rbp = cP s₀ + BitVec.ofNat 64 1024
  r12 : s.gpr .r12 = sP s₀ + BitVec.ofNat 64 (1024 * j)
  r13 : s.gpr .r13 = aP s₀ + BitVec.ofNat 64 (1024 * (k * i + j))
  r15 : s.gpr .r15 = tP s₀ + BitVec.ofNat 64 (1024 * i)
  tab : T.is s.mem (cP s₀)
  shat : ∀ j < k, PolyIs s.mem (sP s₀ + BitVec.ofNat 64 (1024 * j)) ((sv k s₀)[j]!)
  tdone : ∀ i' < i, PolyIs s.mem (tP s₀ + BitVec.ofNat 64 (1024 * i')) (tgt k s₀ i')
  trest : ∀ i', i ≤ i' → i' < k → PolyIs s.mem (tP s₀ + BitVec.ofNat 64 (1024 * i')) ((ev k s₀)[i']!)
  acc : R.is s.mem (cP s₀ + BitVec.ofNat 64 1024) (dotP (rowA k s₀ i) (sv k s₀) j)

theorem sx0 : BitVec.signExtend 64 (0#32) = 0#64 := by decide

theorem NInv.setFlags {k : Nat} {s₀ : State} {Ev : List Poly} {se j : Nat} {s : State}
    (h : NInv k s₀ Ev se j s) (a b c d : Option Bool) : NInv k s₀ Ev se j (s.setFlags a b c d) :=
  ⟨⟨h.rbx, h.rsp, h.rd, h.wr, h.frame, h.saved⟩, h.r12, h.r15, h.rbp, h.r13, h.sdone, h.srest, h.tdone⟩

section
variable {k : Nat} {s₀ : State} (hp : (kgMulK k).pre s₀) (hk : k ≤ 4) {B : Bodies} {R : AccRep} {T : TabRep}
  (hB : BodiesOk B R T)
include hp hk hB

set_option linter.unusedSimpArgs false in
/-- A run of the first loop of `vg_mlkem_keygen_mul`: `nttStep_ok`, the low byte of `r14` counting. -/
theorem nttStepS_ok {j : Nat} (hj : j < k) {s : State} (hI : NInv k s₀ (ev k s₀) 1024 j s)
    (h14 : s.gpr .r14 = r14v k k (k - j)) :
    WP isa (KpkeMul.nttKS B) s fun s' => (NInv k s₀ (ev k s₀) 1024 (j + 1) s' ∧
      s'.gpr .r14 = r14v k k (k - (j + 1))) ∧ s'.zf = some (decide (j + 1 = k)) := by
  unfold KpkeMul.nttKS
  refine WP.seq (WP.mono (nttStep_ok hp hk hB hj hI) fun s1 ⟨hN, h14', _⟩ => ?_)
  obtain e14 : s1.gpr .r14 = r14v k k (k - (j + 1)) := by
    rw [h14', h14, r14v_sub1 hk (by omega_using [hk]) (by omega_using [hk]) (by omega_using [hj]), Nat.sub_sub]
  vrunm [e14, sx255]
  refine ⟨hN.setFlags _ _ _ _, ?_⟩
  rw [show BitVec.ofNat 64 255 = 255 from rfl, r14v_test hk (by omega_using [hk]) (by omega_using [hk])]
  exact decide_eq_decide.mpr ⟨fun h => by omega_using [h, hj], fun h => by omega_using [h]⟩

set_option linter.unusedSimpArgs false in
/-- Between the loops of `vg_mlkem_keygen_mul`: `ŝ` and `t` again, the accumulator's address, the table. -/
theorem midS_ok {s : State} (hI : NInv k s₀ (ev k s₀) 1024 k s) (h14 : s.gpr .r14 = r14v k k 0) :
    WP isa (.block (KpkeMul.midKS B)) s fun s' => RInv k s₀ R T 0 s' ∧ s'.gpr .r14 = r14v k (k - 0) 0 := by
  obtain hsw : s.wr = [vR (tP s₀) k, vR (sP s₀) k, cR (cP s₀)] := by rw [hI.wr, hp.2.1]
  unfold KpkeMul.midKS
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun (s1 : State) => s1.gpr .r12 = sP s₀ ∧ s1.gpr .r15 = tP s₀ ∧
      s1.gpr .rbp = cP s₀ + BitVec.ofNat 64 1024 ∧ s1.gpr .rcx = cP s₀ ∧ s1.mem = s.mem ∧
      Keep [.rax, .r12, .r15, .rbp, .rcx] s s1) (by
        vrunm [KpkeMul.kOf, execShift, h14, r14v_shr hk (by omega_using [hk] : k < 256) (by decide : 0 < 256),
          k_shl10 hk, hI.r12, hI.rbp, hI.rbx, sx1024]
        refine ⟨BitVec.add_sub_cancel _ _, BitVec.add_sub_cancel _ _, fun r hr => ?_, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]) fun s1 ⟨h112, h115, h1bp, h1cx, hm1, k1⟩ => ?_
  obtain hin : InRegions s1.wr (s1.gpr .rcx + BitVec.ofNat 64 3328) 256 := by
    rw [k1.2.2, hsw, h1cx]; exact ⟨cR (cP s₀), by simp, in_c (by decide)⟩
  refine WP.mono (hB.tab s1 hin) fun s2 ⟨hT2, hf2, k2⟩ => ?_
  rw [h1cx] at hT2 hf2
  rw [hm1] at hf2
  obtain k12 := k1.trans k2
  obtain hb2 : Base k s₀ s2 := ⟨by rw [k12.gpr (by decide), hI.rbx], by rw [k12.gpr (by decide), hI.rsp],
    by rw [k12.2.1, hI.rd], by rw [k12.2.2, hI.wr],
    hI.frame.trans (hf2.sub fun r hr => ⟨cR (cP s₀), by simp, by
      simp only [List.mem_singleton] at hr; subst hr; exact sub_c (by decide)⟩),
    hI.saved.frame hf2 fun p hp' r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (hi_dis_tab _).sub_left (sub_hi (DecMul.slots_bound p hp').1 (by
        have := (DecMul.slots_bound p hp').2; omega_arith))⟩
  obtain ftab : ∀ {p : Addr} {n i : Nat}, (vR p n).Disjoint (cR (cP s₀)) → i < n →
      ∀ r ∈ [tabR (cP s₀)], (pR (p + BitVec.ofNat 64 (1024 * i))).Disjoint r := fun h hi r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact vc_dis h hi (by decide)
  refine ⟨⟨hb2, by rw [k2.gpr (by decide), h1bp], by rw [k2.gpr (by decide), h112],
    by rw [k12.gpr (by decide), hI.r13, Nat.mul_zero, Nat.mul_zero, add_ofNat_zero],
    by rw [k2.gpr (by decide), h115, Nat.mul_zero, add_ofNat_zero], hT2,
    fun j hj => polyIs_frame hf2 (ftab (dSC hp :) hj) (hI.sdone j hj), fun i' hi' => absurd hi' (Nat.not_lt_zero _),
    fun i' _ h2 => polyIs_frame hf2 (ftab (dTC hp :) h2) (hI.tdone i' h2)⟩, ?_⟩
  rw [k12.gpr (by decide), h14, Nat.sub_zero]

set_option linter.unusedSimpArgs false in
/-- A run of the loop of a row: term `j` of row `i`, then the next `j`. -/
theorem innerStepK_ok {i j : Nat} (hi : i < k) (hj : j < k) {s : State} (hI : PInvL k s₀ R T i j s) :
    WP isa (KpkeMul.innerStepK B) s fun s' => PInvL k s₀ R T i (j + 1) s' ∧ s'.zf = some (decide (j + 1 = k)) := by
  obtain e : k * i + j < k * k := by
    have := Nat.mul_le_mul_left k (show i + 1 ≤ k by omega_arith); rw [Nat.mul_succ] at this; omega_arith
  obtain hkk : k * k ≤ 64 := Nat.le_trans (Nat.mul_le_mul hk hk) (by decide)
  obtain hsr : s.rd = [vR (aP s₀) (k * k), vR (eP s₀) k] := by rw [hI.rd, hp.1]
  obtain hsw : s.wr = [vR (tP s₀) k, vR (sP s₀) k, cR (cP s₀)] := by rw [hI.wr, hp.2.1]
  obtain cs : ∀ {rs : List Reg}, (∀ r ∈ calleeSaved, r ∉ rs) → ∀ {a b : State}, Keep rs a b → ∀ r ∈ calleeSaved,
      b.gpr r = a.gpr r := fun h _ _ kk r hr => kk.gpr (h r hr)
  obtain hA := a_frame hp hI.frame e
  obtain hS := hI.shat j hj
  obtain pd := DecMul.prod_dis (cP s₀)
  unfold KpkeMul.innerStepK
  refine WP.seq (WP.mono (Q := fun (s2 : State) => Base k s₀ s2 ∧ (∀ r ∈ calleeSaved, s2.gpr r = s.gpr r) ∧
      T.is s2.mem (cP s₀) ∧ (∀ j < k, PolyIs s2.mem (sP s₀ + BitVec.ofNat 64 (1024 * j)) ((sv k s₀)[j]!)) ∧
      (∀ i' < i, PolyIs s2.mem (tP s₀ + BitVec.ofNat 64 (1024 * i')) (tgt k s₀ i')) ∧
      (∀ i', i ≤ i' → i' < k → PolyIs s2.mem (tP s₀ + BitVec.ofNat 64 (1024 * i')) ((ev k s₀)[i']!)) ∧
      R.is s2.mem (cP s₀ + BitVec.ofNat 64 1024) (dotP (rowA k s₀ i) (sv k s₀) (j + 1))) ?_ fun s2 h2 => ?_)
  · unfold KpkeMul.prodK
    refine WP.seq (WP.mono (Q := fun (s1 : State) => s1.gpr .rdi = cP s₀ + BitVec.ofNat 64 1024 ∧
        s1.gpr .rsi = aP s₀ + BitVec.ofNat 64 (1024 * (k * i + j)) ∧
        s1.gpr .rdx = sP s₀ + BitVec.ofNat 64 (1024 * j) ∧ s1.gpr .rcx = cP s₀ ∧ s1.mem = s.mem ∧
        Keep [.rdi, .rsi, .rdx, .rcx] s s1) (by
          vrunm [hI.rbp, hI.r13, hI.r12, hI.rbx, Nat.mul_zero, sx0, BitVec.add_zero]
          refine ⟨fun r hr => ?_, rfl, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]) fun s1 ⟨h1di, h1si, h1dx, h1cx, hm1, k1⟩ => ?_)
    obtain hsp1 : s1.gpr .rsp = s₀.gpr .rsp := by rw [k1.gpr (by decide), hI.rsp]
    obtain hbx1 : s1.gpr .rbx = cP s₀ := by rw [k1.gpr (by decide), hI.rbx]
    obtain hbp1 : s1.gpr .rbp = cP s₀ + BitVec.ofNat 64 1024 := by rw [k1.gpr (by decide), hI.rbp]
    refine WP.inline (k := mulAccK R T 0) (hB.mulAcc 0 (by decide))
      (rd := [pR (aP s₀ + BitVec.ofNat 64 (1024 * (k * i + j))), pR (sP s₀ + BitVec.ofNat 64 (1024 * j)), tabR (cP s₀)])
      (wr := wrP (cP s₀)) ?_ ?_ ?_ (fun s2 hrd2 hwr2 habi2 hf2 _ hpost2 => ?_) (hB.nc.2.2.2 0)
    · simp only [mulAccK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem,
        h1di, h1si, h1dx, h1cx, hsp1, hbx1, hbp1, hm1, retR]
      exact ⟨trivial, trivial, (vc_dis (dAC hp :) e (by decide)).symm, (vc_dis (dSC hp :) hj (by decide)).symm,
        pd.1, pd.2.1, Offset.disjoint _ (.inl (by decide)) (by decide) (by decide),
        vc0_dis (dAC hp :) e, vc_dis (dAC hp :) e (by decide), vc0_dis (dSC hp :) hj, vc_dis (dSC hp :) hj (by decide),
        pd.2.2.1, pd.2.2.2.1, pd.2.2.2.2, (rC hp :).sub_right (sub_c (by decide)), (rA hp :).sub_right (sub_v _ e),
        (rS hp :).sub_right (sub_v _ hj), (rC hp :).sub_right (sub_c0 _), (rC hp :).sub_right (sub_c (by decide)),
        (rC hp :).sub_right (sub_c (by decide)), trivial, by rw [Nat.mul_zero, add_ofNat_zero], hA.1, hS.1, hI.tab,
        ⟨_, hI.acc⟩⟩
    · rw [k1.2.1, k1.2.2, hsr, hsw]
      exact (cov_one (by simp) (in_vec _ hkk e)).cons ((cov_one (by simp) (in_vec _ (by omega_arith) hj)).cons
        ((cov_one (by simp) (in_c (by decide))).cons ((cov_one (by simp) (in_c (by decide))).cons
        ((cov_one (by simp) (in_c0 _)).cons ((cov_one (by simp) (in_c (by decide))).cons Covers.nil)))))
    · rw [k1.2.2, hsw]
      exact (cov_one (by simp) (in_c (by decide))).cons ((cov_one (by simp) (in_c0 _)).cons
        ((cov_one (by simp) (in_c (by decide))).cons Covers.nil))
    simp only [mulAccK, State.withRegions_gpr, State.withRegions_mem, h1di, h1si, h1dx, hm1] at hpost2
    rw [hm1] at hf2
    obtain hP := hpost2 _ hI.acc
    rw [hA.2, hS.2, ← rowA_get _ _ hj, ← dotP_succ (by rw [vecAt_length]; exact hj)
      (by rw [List.length_map, vecAt_length]; exact hj)] at hP
    obtain g2 : ∀ r ∈ calleeSaved, s2.gpr r = s.gpr r := fun r hr => by rw [habi2.1 r hr, cs (by decide) k1 r hr]
    exact ⟨hI.toBase.step hf2 wrP_sub (wrP_hi _) (by rw [hrd2, k1.2.1]) (by rw [hwr2, k1.2.2]) g2, g2,
      T.frame hf2 (wrP_tab _) hI.tab, fun j hj => polyIs_frame hf2 (wrP_dis (dSC hp :) hj) (hI.shat j hj),
      fun i' hi' => polyIs_frame hf2 (wrP_dis (dTC hp :) (by omega_arith)) (hI.tdone i' hi'),
      fun i' h1 h2 => polyIs_frame hf2 (wrP_dis (dTC hp :) h2) (hI.trest i' h1 h2), hP⟩
  -- the next term
  obtain ⟨hb2, g2, ht2, hs2, htd2, htr2, hP2⟩ := h2
  vrunm [g2 .r13 (by decide), g2 .r12 (by decide), g2 .r14 (by decide), hI.r13, hI.r12, hI.r14, sx1024, sx255]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]; exact hb2.rbx
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]; exact hb2.rsp
  · simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags]; exact hb2.rd
  · simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags]; exact hb2.wr
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hb2.frame
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hb2.saved
  · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [r14v_sub1 hk (by omega_using [hk]) (by omega_using [hk]) (by omega_using [hj]), Nat.sub_sub]
  · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]
    rw [g2 .rbp (by decide), hI.rbp]
  · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]
    rw [g2 .r15 (by decide), hI.r15]
  · try simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    exact ht2
  · try simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    exact hs2
  · try simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    exact htd2
  · try simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    exact htr2
  · try simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    exact hP2
  · try simp only [RegUpd.zf_arithFlags]
    rw [r14v_sub1 hk (by omega_using [hk]) (by omega_using [hk]) (by omega_using [hj]), Nat.sub_sub,
      show BitVec.ofNat 64 255 = 255 from rfl, r14v_test hk (by omega_using [hk]) (by omega_using [hk])]
    exact decide_eq_decide.mpr ⟨fun h => by omega_using [h, hj], fun h => by omega_using [h]⟩

set_option linter.unusedSimpArgs false in
/-- Row `i` of `vg_mlkem_keygen_mul`: its sum of products, added to `t[i] = NTT(e[i])`; then the next row. -/
theorem rowStepS_ok (hk2 : 2 ≤ k) {i : Nat} (hi : i < k) {s : State} (hI : RInv k s₀ R T i s)
    (h14 : s.gpr .r14 = r14v k (k - i) 0) :
    WP isa (KpkeMul.rowKS B) s fun s' => (RInv k s₀ R T (i + 1) s' ∧ s'.gpr .r14 = r14v k (k - (i + 1)) 0) ∧
      s'.zf = some (decide (i + 1 = k)) := by
  obtain cs : ∀ {rs : List Reg}, (∀ r ∈ calleeSaved, r ∉ rs) → ∀ {a b : State}, Keep rs a b → ∀ r ∈ calleeSaved,
      b.gpr r = a.gpr r := fun h _ _ kk r hr => kk.gpr (h r hr)
  obtain hki : k - i < 256 := by omega_using [hk]
  unfold KpkeMul.rowKS
  -- the first term
  refine WP.seq (WP.mono (setStep_ok hp hk hB hi hI) fun s2 hz => ?_)
  -- the count of the others, and their first
  refine WP.seq (WP.mono (Q := PInvL k s₀ R T i 1) (by
      vrunm [KpkeMul.kOf, execShift, hz.r14, h14, r14v_shr hk hki (by decide : 0 < 256), hz.r13, hz.r12, sx1024]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]; exact hz.rbx
      · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]; exact hz.rsp
      · simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags]; exact hz.rd
      · simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags]; exact hz.wr
      · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hz.frame
      · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hz.saved
      · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
        rw [ofNat64_pred (by omega_using [hk2]) (by omega_using [hk]), r14v_add, Nat.zero_add]
      · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]
        exact hz.rbp
      · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
        try rw [Nat.mul_one]
      · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
      · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]
        exact hz.r15
      · try simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
        exact hz.tab
      · try simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
        exact hz.shat
      · try simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
        exact hz.tdone
      · try simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
        exact hz.trest
      · try simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
        exact hz.acc) fun s3 h3 => ?_)
  -- the loop of the others
  refine WP.seq (WP.mono (loop_until (Q := PInvL k s₀ R T i k) (N := k - 1) (by omega_using [hk2])
    (fun m s => PInvL k s₀ R T i (m + 1) s)
    (fun m hm u hL => WP.mono (innerStepK_ok hp hk hB hi (by omega_using [hm]) hL) fun u' ⟨hL', hz'⟩ =>
      ⟨hL', by rw [hz']; congr 1; exact decide_eq_decide.mpr ⟨fun h => by omega_using [h], fun h => by omega_using [h, hk2]⟩⟩)
    (fun u hL => by rwa [Nat.sub_add_cancel (by omega_using [hk2] : 1 ≤ k)] at hL) h3) fun u hL => ?_)
  -- `ŝ` back at `r12`
  refine WP.seq (WP.mono (Q := fun (u2 : State) => u2.gpr .r12 = sP s₀ ∧ u2.mem = u.mem ∧ Keep [.rax, .r12] u u2) (by
      vrunm [KpkeMul.kOf, execShift, hL.r14, Nat.sub_self, r14v_shr hk hki (by decide : 0 < 256), k_shl10 hk, hL.r12]
      refine ⟨BitVec.add_sub_cancel _ _, fun r hr => ?_, rfl, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]) fun u2 ⟨h212, hm2, k2⟩ => ?_)
  obtain e2 : ∀ r, r ≠ .rax → r ≠ .r12 → u2.gpr r = u.gpr r := fun r h1 h2 => k2.gpr (by simp [h1, h2])
  -- added to `t[i]`
  obtain hT := hL.trest i (Nat.le_refl _) hi
  obtain hF : WP isa (.seq (.block [.mov .rdi (.reg .r15), .mov .rsi (.reg .rbp)]) B.fin) u2 fun s4 =>
      Base k s₀ s4 ∧ (∀ r ∈ calleeSaved, s4.gpr r = u2.gpr r) ∧
        PolyIs s4.mem (tP s₀ + BitVec.ofNat 64 (1024 * i)) (tgt k s₀ i) ∧
        Frame [pR (tP s₀ + BitVec.ofNat 64 (1024 * i))] u.mem s4.mem := by
    refine WP.seq (WP.mono (Q := fun (s3 : State) => s3.gpr .rdi = tP s₀ + BitVec.ofNat 64 (1024 * i) ∧
        s3.gpr .rsi = cP s₀ + BitVec.ofNat 64 1024 ∧ s3.mem = u.mem ∧ Keep [.rdi, .rsi] u2 s3) (by
          vrunm [e2 .r15 (by decide) (by decide), e2 .rbp (by decide) (by decide), hL.r15, hL.rbp, hm2]
          refine ⟨fun r hr => ?_, rfl, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp only [RegUpd.gpr_setReg, hr, ite_false]) fun s3 ⟨h3di, h3si, hm3, k3⟩ => ?_)
    obtain hsp3 : s3.gpr .rsp = s₀.gpr .rsp := by
      rw [k3.gpr (by decide), e2 .rsp (by decide) (by decide), hL.rsp]
    obtain usw : s3.wr = [vR (tP s₀) k, vR (sP s₀) k, cR (cP s₀)] := by rw [k3.2.2, k2.2.2, hL.wr, hp.2.1]
    refine WP.inline (k := finK R) hB.fin (rd := [pR (cP s₀ + BitVec.ofNat 64 1024)])
      (wr := [pR (tP s₀ + BitVec.ofNat 64 (1024 * i))]) ?_ ?_ ?_
      (fun s4 hrd4 hwr4 habi4 hf4 _ hpost4 => ?_) hB.ncFin
    · simp only [finK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem,
        h3di, h3si, hsp3, hm3, retR]
      exact ⟨trivial, trivial, vc_dis (dTC hp :) hi (by decide), (rT hp :).sub_right (sub_v _ hi),
        (rC hp :).sub_right (sub_c (by decide)), hT.1, ⟨_, hL.acc⟩⟩
    · rw [usw]
      exact (cov_one (by simp) (in_c (by decide))).cons ((cov_one (by simp) (in_vec _ (by omega_arith) hi)).cons
        Covers.nil)
    · rw [usw]
      exact (cov_one (by simp) (in_vec _ (by omega_arith) hi)).cons Covers.nil
    simp only [finK, State.withRegions_gpr, State.withRegions_mem, h3di, h3si, hm3] at hpost4
    obtain hR := hpost4 _ hL.acc
    rw [hT.2, dotP_full (vecAt_length _ _ _) (by rw [List.length_map, vecAt_length]), add_comm_poly] at hR
    rw [hm3] at hf4
    obtain hb3 : Base k s₀ s3 := ⟨by rw [k3.gpr (by decide), e2 .rbx (by decide) (by decide), hL.rbx],
      hsp3, by rw [k3.2.1, k2.2.1, hL.rd], by rw [k3.2.2, k2.2.2, hL.wr], by rw [hm3]; exact hL.frame,
      by rw [hm3]; exact hL.saved⟩
    exact ⟨hb3.step (hm3 ▸ hf4 : Frame [pR (tP s₀ + BitVec.ofNat 64 (1024 * i))] s3.mem s4.mem) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact .inl (sub_v _ hi))
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact dChi (dTC hp :) hi)
      hrd4 hwr4 (fun r hr => by rw [habi4.1 r hr]),
      fun r hr => by rw [habi4.1 r hr, cs (by decide) k3 r hr], hR, hf4⟩
  refine WP.seq (WP.mono hF fun s4 h4 => ?_)
  -- the next row
  obtain ⟨hb4, g4, hR4, hf4⟩ := h4
  obtain fo : ∀ r ∈ [pR (tP s₀ + BitVec.ofNat 64 (1024 * i))], (tabR (cP s₀)).Disjoint r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact (vc_dis (dTC hp :) hi (by decide)).symm
  obtain hki0 : 0 < k - i := by omega_using [hi]
  vrunm [KpkeMul.kOf, execShift, g4 .r15 (by decide), g4 .r14 (by decide), e2 .r15 (by decide) (by decide),
    e2 .r14 (by decide) (by decide), hL.r15, hL.r14, Nat.sub_self, sx1024, sx256, r14v_sub256 hk hki hki0,
    r14v_shr hk (by omega_using [hki] : k - i - 1 < 256) (by decide : 0 < 256)]
  refine ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun i' hi' => ?_, fun i' h1 h2 => ?_⟩, ?_⟩, ?_⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]; exact hb4.rbx
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]; exact hb4.rsp
  · simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags]; exact hb4.rd
  · simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags]; exact hb4.wr
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hb4.frame
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hb4.saved
  · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]
    rw [g4 .rbp (by decide), e2 .rbp (by decide) (by decide), hL.rbp]
  · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]
    rw [g4 .r12 (by decide), h212]
  · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]
    rw [g4 .r13 (by decide), e2 .r13 (by decide) (by decide), hL.r13, ← Nat.mul_succ]
  · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  · try simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    exact T.frame hf4 fo hL.tab
  · try simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    exact polyIs_frame hf4 (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact vr_dis (dTS hp :).symm hj hi) (hL.shat j hj)
  · try simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    by_cases h : i' = i
    · subst h; exact hR4
    · exact polyIs_frame hf4 (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact vv_dis _ (by omega_arith) (by omega_arith) hi h)
        (hL.tdone i' (by omega_arith))
  · try simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    exact polyIs_frame hf4 (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact vv_dis _ (by omega_arith) h2 hi (by omega_arith))
      (hL.trest i' (by omega_arith) h2)
  · try simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [Nat.sub_sub]
  · try simp only [RegUpd.zf_arithFlags]
    rw [r14v_cmp hk (by omega_using [hki])]
    exact decide_eq_decide.mpr ⟨fun h => by omega_using [h, hi], fun h => by omega_using [h, hi]⟩

set_option linter.unusedSimpArgs false in
theorem wp_allS (hk0 : 2 ≤ k) (h9 : s₀.gpr .r9 = BitVec.ofNat 64 k) :
    WP isa (keygenMulS B) s₀ fun s' => gprPreserved s₀ s' ∧ (kgMulK k).post s₀ s' := by
  obtain hEl : (vecAt s₀.mem (eP s₀) k).length = k := vecAt_length _ _ _
  obtain hM : (matAt s₀.mem (aP s₀) k).length = k := by simp [matAt]
  obtain hrA : ∀ i < k, (matAt s₀.mem (aP s₀) k).getD i [] = rowA k s₀ i := fun i hi => by
    simp [matAt, List.getD_eq_getElem?_getD, List.getElem?_range hi]
  obtain hcw : cR (cP s₀) ∈ s₀.wr := by rw [hp.2.1]; simp
  unfold keygenMulS
  refine WP.seq ?_
  rw [EncMul.saveE_eq]
  refine Spill.save_then .r8 KpkeMul.slots (fun p hp' => ⟨_, hcw, in_c (by
    have := DecMul.slots_bound p hp'; omega_arith)⟩) ?_
  refine WP.mono (Q := fun (s1 : State) => s1.gpr .rbx = cP s₀ ∧ s1.gpr .rbp = tP s₀ ∧ s1.gpr .r12 = sP s₀ ∧
      s1.gpr .r13 = aP s₀ ∧ s1.gpr .r15 = eP s₀ ∧ s1.gpr .r14 = r14v k k (k - 0) ∧ s1.gpr .rsp = s₀.gpr .rsp ∧
      s1.rd = s₀.rd ∧ s1.wr = s₀.wr ∧ s1.mem = Spill.saveMem s₀.mem (cP s₀) s₀.gpr KpkeMul.slots) (by
        vrunm [execShift, h9, r14v_init hk, r14v_add, Nat.zero_add, Nat.sub_zero]) fun s1 ⟨h1bx, h1bp, h112, h113, h115, h114, h1sp, h1rd, h1wr, hm1⟩ => ?_
  obtain hsv : Spill.Saved s1.mem (cP s₀) s₀.gpr KpkeMul.slots := by
    rw [hm1]; exact Spill.saveMem_saved _ _ _ _ (by decide)
  obtain hfC : Frame [cR (cP s₀)] s₀.mem s1.mem := by
    rw [hm1]
    exact Spill.saveMem_frame_base s₀.mem (cP s₀) s₀.gpr KpkeMul.slots (L := 4096)
      (fun p hp' => by have := DecMul.slots_bound p hp'; omega_arith) (by decide)
  obtain hmx : ∀ r ∈ [mxR (cP s₀)], (hiR (cP s₀)).Disjoint r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint _ (.inr (by decide)) (by decide) (by decide)
  obtain hmxv : ∀ {p : Addr} {n i : Nat}, (vR p n).Disjoint (cR (cP s₀)) → i < n →
      ∀ r ∈ [mxR (cP s₀)], (pR (p + BitVec.ofNat 64 (1024 * i))).Disjoint r := fun h hi r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact vc_dis h hi (by decide)
  refine WP.seq (WP.mono (noMx_ok (sP := cP s₀)
    (Q := fun s' => Base k s₀ s' ∧ (∀ j < k, PolyIs s'.mem (sP s₀ + BitVec.ofNat 64 (1024 * j)) ((sv k s₀)[j]!)) ∧
      ∀ i < k, PolyIs s'.mem (tP s₀ + BitVec.ofNat 64 (1024 * i)) (tgt k s₀ i))
    (fun s2 k2 f2 => ?_)) fun s5 ⟨s4, ⟨hb4, hs4, ht4⟩, hf5, k5⟩ => ?_)
  · -- the loops
    obtain hfC2 : Frame [cR (cP s₀)] s₀.mem s2.mem :=
      hfC.trans (f2.sub fun r hr => ⟨cR (cP s₀), by simp, by
        simp only [List.mem_singleton] at hr; subst hr; exact sub_c (by decide)⟩)
    obtain hb2 : Base k s₀ s2 := ⟨by rw [k2.gpr (by decide), h1bx], by rw [k2.gpr (by decide), h1sp],
      by rw [k2.2.1, h1rd], by rw [k2.2.2, h1wr],
      hfC2.sub fun r hr => ⟨r, by simp at hr ⊢; exact .inr (.inr hr), fun _ h => h⟩,
      hsv.frame f2 fun p hp' r hr => (hmx r hr).sub_left (sub_hi (DecMul.slots_bound p hp').1
        (by have := (DecMul.slots_bound p hp').2; omega_arith))⟩
    refine WP.seq (WP.mono (loop_until (Q := fun s => NInv k s₀ (ev k s₀) 1024 k s ∧ s.gpr .r14 = r14v k k (k - k))
      (by omega_using [hk0]) (fun j s => NInv k s₀ (ev k s₀) 1024 j s ∧ s.gpr .r14 = r14v k k (k - j))
      (fun j hj u hI => nttStepS_ok hp hk hB hj hI.1 hI.2) (fun _ h => h)
      ⟨⟨hb2, by rw [k2.gpr (by decide), h112, Nat.mul_zero, add_ofNat_zero],
        by rw [k2.gpr (by decide), h115, Nat.mul_zero, add_ofNat_zero],
        by rw [k2.gpr (by decide), h1bp, Nat.mul_zero, add_ofNat_zero], by rw [k2.gpr (by decide), h113],
        fun _ h => absurd h (Nat.not_lt_zero _),
        fun j' _ hj' => polyIs_frame hfC2 (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr; exact (dSC hp :).sub_left (sub_v _ hj'))
          ⟨redS hp j' hj', rfl⟩,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩, by rw [k2.gpr (by decide), h114]⟩) fun u ⟨hN, hu14⟩ => ?_)
    rw [Nat.sub_self] at hu14
    refine WP.seq (WP.mono (midS_ok hp hk hB (R := R) (T := T) hN hu14) fun u2 ⟨hR0, h14⟩ => ?_)
    exact loop_until (by omega_using [hk0])
      (fun i s => RInv k s₀ R T i s ∧ s.gpr .r14 = r14v k (k - i) 0)
      (fun i hi u hR => rowStepS_ok hp hk hB hk0 hi hR.1 hR.2) (fun u hR => ⟨hR.1.toBase, hR.1.shat, hR.1.tdone⟩)
      ⟨hR0, h14⟩
  · -- the epilogue
    obtain h5bx : s5.gpr .rbx = cP s₀ := by rw [k5.gpr (by decide), hb4.rbx]
    obtain hf : Frame [vR (tP s₀) k, vR (sP s₀) k, cR (cP s₀)] s₀.mem s5.mem :=
      hb4.frame.trans (hf5.sub fun r hr => ⟨cR (cP s₀), by simp, by
        simp only [List.mem_singleton] at hr; subst hr; exact sub_c (by decide)⟩)
    obtain hs5 : Spill.Saved s5.mem (s5.gpr .rbx) s₀.gpr KpkeMul.slots := by
      rw [h5bx]
      exact hb4.saved.frame hf5 fun p hp' r hr => (hmx r hr).sub_left (sub_hi (DecMul.slots_bound p hp').1
        (by have := (DecMul.slots_bound p hp').2; omega_arith))
    rw [DecMul.restore_eq]
    refine WP.mono (Spill.restore_ok .rbx KpkeMul.slots s₀.gpr s5 (by decide) (fun p hp' => ?_) hs5)
      fun s' ⟨g1, g2, hm', _, _⟩ => ⟨⟨Spill.calleeSaved_ok g1 g2 (by decide) (by rw [k5.gpr (by decide), hb4.rsp]), ?_⟩,
        ⟨by rw [List.length_map, vecAt_length], fun j hj => ?_⟩, ⟨?_, fun i hi => ?_⟩⟩
    · rw [h5bx, k5.2.1, k5.2.2, hb4.rd, hb4.wr]
      exact ⟨_, List.mem_append_right _ hcw, in_c (by have := DecMul.slots_bound p hp'; omega_arith)⟩
    · rw [hm']
      refine hf.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [rT hp, rS hp, rC hp]
    · rw [hm', getD_get _ (by rw [List.length_map, vecAt_length]; exact hj)]
      exact polyIs_frame hf5 (hmxv (dSC hp :) hj) (hs4 j hj)
    · simp [addVec, mulMatVec, hM, hEl]
    · rw [hm', tgt_eqG _ hi hM _ _ (by rw [List.length_map, hEl]), hrA i hi]
      exact polyIs_frame hf5 (hmxv (dTC hp :) hi) (ht4 i hi)


end

end KgMul

theorem kgMulS_correct {B : Bodies} {R : AccRep} {T : TabRep} (hB : BodiesOk B R T) {k : Nat} (hk : k ≤ 4)
    (hk2 : 2 ≤ k) (hctl : ctlOk (keygenMulS B) = true) (s : State) (hs : (kgMulRK k).pre s) :
    ∃ t s', Exec isa (keygenMulS B) s t s' ∧ abiPreserved s s' ∧ (kgMulRK k).post s s' := by
  obtain ⟨t, s', he, hg, hpost⟩ := KgMul.wp_allS hs.1 hk hB hk2 hs.2
  exact ⟨t, s', he, abiPreserved_of_ctl hctl he hg, hpost⟩

/-- Both states have `k` in `r9`, so the rank is public too. -/
theorem kgMulS_agree {k : Nat} (s₁ s₂ : State) (h₁ : (kgMulRK k).pre s₁) (h₂ : (kgMulRK k).pre s₂)
    (hp : (kgMulRK k).pub s₁ s₂) :
    X86_64.Taint.Agree (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rsp]) s₁ s₂ :=
  X86_64.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, h₁.2.trans h₂.2.symm, hp.2.2.2.2.2]

/-! The facts about the code, each checked once (on the literals of `Lit.lean`). -/

theorem kgMulSse_ctl : ctlOk (keygenMulS .sse) = true := by lit_decide

theorem kgMulSse_ct (k : Nat) : ConstantTime isa (kgMulRK k).pre (kgMulRK k).pub (keygenMulS .sse) :=
  VG.Taint.constantTime (A := taint) _ kgMulS_agree (by taint_decide)

theorem kgMulSse_correct {k : Nat} (hk : k = 3 ∨ k = 4) : ∀ s, (kgMulRK k).pre s →
    ∃ t s', Exec isa (keygenMulS .sse) s t s' ∧ abiPreserved s s' ∧ (kgMulRK k).post s s' :=
  kgMulS_correct BodiesOk.sse (by omega) (by omega) kgMulSse_ctl

end VG.Proof.MlKem.X86_64
