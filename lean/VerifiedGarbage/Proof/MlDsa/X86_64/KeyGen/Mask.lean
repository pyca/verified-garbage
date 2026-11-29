module

import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Call
import VerifiedGarbage.Proof.MlKem.X86_64.Rel
import VerifiedGarbage.Proof.MlKem.X86_64.SampleLoop
import VerifiedGarbage.Proof.MlKem.X86_64.Bytes
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Flag
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Sse

/-!
# ML-DSA key generation on x86-64: masking a sampled polynomial

After each sampler, `mask a` ANDs its result (0 or 1, in `eax`) into `r15`,
and each coefficient of the polynomial at `a` with `-eax`: the polynomial is
kept if the sampler succeeded, and zeroed if it failed (`mask_ok`), without a
branch (`mask_tr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.KeyGen

open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.MlKem.X86_64 (Ptr sc lea at_)
open VG.Impl.MlDsa.X86_64.KeyGen
open VG.Spec.MlDsa (Params)
open VG.Proof.MlDsa (coeffAt)

/-! ## The polynomial -/

/-- The coefficients after masking with the 32 bits `r`, 0 or 1. -/
theorem and_mask {r : BitVec 32} (hr : r = 0 ∨ r = 1) (x : BitVec 32) :
    x &&& (0 - r) = if r = 1 then x else 0 := by
  rcases hr with rfl | rfl
  · simp
  · rw [ifp rfl, show (0 - (1 : BitVec 32)) = BitVec.allOnes 32 by decide]
    exact BitVec.and_allOnes

abbrev maskPre (a : Ptr) (N : Nat) : List Instr :=
  [.alu32 .and .r15 (.reg .rax), .alu32 .xor .r8 (.reg .r8), .alu32 .sub .r8 (.reg .rax),
    .xop (.movq .xmm0 .r8), .xop (.pshufd .xmm0 .xmm0 0)] ++ lea .rdi a ++ imm .rcx (N / 4)

theorem maskVec_ok (s : State) :
    WP isa (.block [.alu32 .and .r15 (.reg .rax), .alu32 .xor .r8 (.reg .r8), .alu32 .sub .r8 (.reg .rax),
      .xop (.movq .xmm0 .r8), .xop (.pshufd .xmm0 .xmm0 0)]) s fun s' =>
      (s'.mem = s.mem ∧ s'.gpr .r15 = BitVec.setWidth 64 ((s.gpr .r15).setWidth 32 &&& (s.gpr .rax).setWidth 32) ∧
        ∀ j < 4, dword (s'.xmm .xmm0) j = 0 - (s.gpr .rax).setWidth 32) ∧ Keep [.r15, .r8] s s' := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by decide))
  vrunm [BitVec.xor_self]
  intro j hj
  rw [show (0 : BitVec 8) = BitVec.ofNat 8 (0x55 * 0) from rfl, dword_shufDwords_bcast _ (by decide) hj]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [dword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_append, ifp (by omega_using [hi]), BitVec.getLsbD_setWidth]
  simp [hi, show i < 64 by omega_using [hi]]

theorem maskPtr_ok {a : Ptr} (ha : PtrOk a) {N : Nat} (hN : N < 2 ^ 32) (s : State) :
    WP isa (.block (lea .rdi a ++ imm .rcx (N / 4))) s fun s' =>
      (s'.mem = s.mem ∧ s'.xmm = s.xmm ∧ s'.gpr .rdi = pa s a ∧ s'.gpr .rcx = BitVec.ofNat 64 (N / 4)) ∧
        Keep [.rdi, .rcx] s s' := by
  refine WP.keep _ ?_ (by rfl)
  unfold lea imm
  xrun [sx_ofNat ha.off, imm_eq (show N / 4 < 2 ^ 32 by omega_using [hN]),
    ha.ne (r := .rdi) (by decide), List.cons_append, List.nil_append]
  rfl

theorem maskN_ok {p : Params} {s : State} (L : Lay kgR (kgW p) s) {a : Ptr} (ha : PtrOk a) (ha15 : a.1 ≠ .r15)
    (ha8 : a.1 ≠ .r8) {N : Nat} (hN0 : 0 < N) (hN4 : N % 4 = 0) (hN : N ≤ 2 ^ 20) (w : inB (kgW p) a (4 * N) = true)
    (hr : (s.gpr .rax).setWidth 32 = 0 ∨ (s.gpr .rax).setWidth 32 = 1) :
    WP isa (mask a N) s fun s' => PostB s s' [⟨pa s a, 4 * N⟩] ∧ MX s' = MX s ∧
      s'.gpr .r15 = BitVec.setWidth 64 ((s.gpr .r15).setWidth 32 &&& (s.gpr .rax).setWidth 32) ∧
      ∀ i < N, coeffAt s'.mem (pa s a) i =
        if (s.gpr .rax).setWidth 32 = 1 then coeffAt s.mem (pa s a) i else 0 := by
  have hW : InRegions s.wr (pa s a) (4 * N) := L.cW w _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  refine WP.mono (WP.mx (c := mask a N) (noLd_spec (by rfl)) (Q := fun s' => PostB s s' [⟨pa s a, 4 * N⟩] ∧
      s'.gpr .r15 = BitVec.setWidth 64 ((s.gpr .r15).setWidth 32 &&& (s.gpr .rax).setWidth 32) ∧
      ∀ i < N, coeffAt s'.mem (pa s a) i =
        if (s.gpr .rax).setWidth 32 = 1 then coeffAt s.mem (pa s a) i else 0) ?_)
    fun s' ⟨⟨hP, h15, hc⟩, hx⟩ => ⟨hP, hx, h15, hc⟩
  unfold mask
  refine WP.seq ?_
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (maskVec_ok s) fun s0 ⟨⟨hm0, h15, hx0⟩, k0⟩ => ?_
  refine WP.mono (maskPtr_ok ha (N := N) (by omega_using [hN]) s0) fun s1 ⟨⟨hm1, hxm, hdi, hcx⟩, k1⟩ => ?_
  have ep : pa s0 a = pa s a := by
    simp only [pa]; rw [k0.gpr (by simp [ha15, ha8])]
  rw [ep] at hdi
  have k01 : Keep [.r15, .r8, .rdi, .rcx] s s1 := (k0.trans k1).mono (by simp)
  have e15 : s1.gpr .r15 = s0.gpr .r15 := k1.gpr (by decide)
  refine WP.mono (wp_countdown (cnt := .rcx) (N := N / 4) (by omega_using [hN]) (by omega_using [hN0, hN4]) (fun k s' =>
      s'.gpr .rdi = pa s a + BitVec.ofNat 64 (16 * k) ∧ s'.gpr .r15 = s1.gpr .r15 ∧
      (∀ j < 4, dword (s'.xmm .xmm0) j = 0 - (s.gpr .rax).setWidth 32) ∧
      Frame [⟨pa s a, 4 * N⟩] s.mem s'.mem ∧
      (∀ i < N, coeffAt s'.mem (pa s a) i =
        if i < 4 * k then coeffAt s.mem (pa s a) i &&& (0 - (s.gpr .rax).setWidth 32) else coeffAt s.mem (pa s a) i) ∧
      Keep [.r15, .r8, .rdi, .rcx] s s')
    (fun k hk s' ⟨hdi', h15', hdx, hf, hc, kk⟩ _ => ?_) (fun _ h => h)
    ⟨by rw [hdi, add_ofNat_zero], rfl, fun j hj => by rw [hxm]; exact hx0 j hj,
      by rw [hm1, hm0]; exact Frame.refl _ _,
      fun i _ => by rw [hm1, hm0, ifn (Nat.not_lt_zero _)], k01⟩ hcx)
    fun s' ⟨_, h15', _, hf, hc, kk⟩ => ⟨⟨kk.2.1, kk.2.2, fun r hr => kk.gpr ?_, kk.gpr (by decide),
      hf.mono fun _ hr => List.mem_append_left _ hr⟩, by rw [h15', e15, h15], fun i hi => by
        rw [hc i hi, ifp (by omega_using [hN4, hi]), and_mask hr]⟩
  · have hin : InRegions s'.wr (s'.gpr .rdi) 16 := by
      rw [kk.2.2, hdi']; exact inRegions_sub hW (by omega_using [hk]) (by omega_using [hN])
    have hin0 : InRegions (s'.rd ++ s'.wr) (s'.gpr .rdi) 16 :=
      let ⟨r, hr, hc⟩ := hin; ⟨r, List.mem_append_right _ hr, hc⟩
    refine WP.mono (Verify.maskBody_ok s' hin0 hin)
      fun s'' ⟨⟨hm, hdi'', hcx', hx', hz⟩, k'⟩ => ⟨⟨?_, (k'.gpr (by decide)).trans h15', by rw [hx']; exact hdx, ?_,
        fun i hi => ?_, (kk.trans k').mono (by simp)⟩, hcx', hz⟩
    · rw [hdi'', hdi', show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, off_add,
        show 16 * k + 16 = 16 * (k + 1) by omega_using []]
    · rw [hm, hdi']
      exact hf.writeW (List.mem_singleton_self _) _ (contains_offset' (by omega_using [hk]) (by omega_using [hN]))
    · rw [hm, hdi', Verify.coeffAt_writeW16 _ _ (N := N) (by omega_using [hN]) hi (by omega_using [hk])]
      split
      · rename_i h
        rw [Verify.dword_and, hdx _ (by omega_using [h]), dword_readW _ _ (by omega_using [h]), VG.Offset.add_add,
          show 16 * k + 4 * (i - 4 * k) = 4 * i by omega_using [h]]
        refine (congrArg (· &&& _) ((Verify.coeffAt_def _ _ _).trans (hc i hi))).trans ?_
        rw [ifn (by omega_using [h]), ifp (by omega_using [h])]
      · rename_i h
        rw [hc i hi]
        by_cases h' : i < 4 * k
        · rw [ifp h', ifp (by omega_using [h'])]
        · rw [ifn h', ifn (by omega_using [h, h'])]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, bases] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

theorem mask_ok {p : Params} {s : State} (L : Lay kgR (kgW p) s) {a : Ptr} (ha : PtrOk a) (ha15 : a.1 ≠ .r15)
    (ha8 : a.1 ≠ .r8) (w : inB (kgW p) a 1024 = true) (hr : (s.gpr .rax).setWidth 32 = 0 ∨ (s.gpr .rax).setWidth 32 = 1) :
    WP isa (mask a) s fun s' => PostB s s' [⟨pa s a, 1024⟩] ∧ MX s' = MX s ∧
      s'.gpr .r15 = BitVec.setWidth 64 ((s.gpr .r15).setWidth 32 &&& (s.gpr .rax).setWidth 32) ∧
      ∀ i < 256, coeffAt s'.mem (pa s a) i =
        if (s.gpr .rax).setWidth 32 = 1 then coeffAt s.mem (pa s a) i else 0 :=
  maskN_ok L ha ha15 ha8 (N := 256) (by decide) (by decide) (by decide) w hr

/-! ## Constant time -/

/-- The check is the same for every offset: its hint is computed once, for offset 0. -/
theorem mask_taint : ∀ j < 128, (taint.check (X86_64.Taint.ofRegs [.rbx]) (mask (sc (oP j)))
    (VG.Taint.hintOf taint (X86_64.Taint.ofRegs [.rbx]) (mask (sc 0)))).isSome = true := by decide +kernel

theorem mask_tr {j : Nat} (hj : j < 128) {P : State → State → Prop} (h : ∀ x y, P x y → x.gpr .rbx = y.gpr .rbx) :
    RelCT isa P (mask (sc (oP j))) fun _ _ => True :=
  taintRel [.rbx] (fun x y hp r hr => by simp only [List.mem_singleton] at hr; subst hr; exact h x y hp)
    (mask_taint j hj)

/-- The same for the four polynomials from `oP j`. -/
theorem mask4_taint : ∀ j < 128, (taint.check (X86_64.Taint.ofRegs [.rbx]) (mask (sc (oP j)) 1024)
    (VG.Taint.hintOf taint (X86_64.Taint.ofRegs [.rbx]) (mask (sc 0) 1024))).isSome = true := by decide +kernel

theorem mask4_tr {j : Nat} (hj : j < 128) {P : State → State → Prop} (h : ∀ x y, P x y → x.gpr .rbx = y.gpr .rbx) :
    RelCT isa P (mask (sc (oP j)) 1024) fun _ _ => True :=
  taintRel [.rbx] (fun x y hp r hr => by simp only [List.mem_singleton] at hr; subst hr; exact h x y hp)
    (mask4_taint j hj)

end VG.Proof.MlDsa.X86_64.KeyGen
