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

/-- `r15 ← r15 ∧ eax`, and the moves of `mask`'s arguments. -/
theorem maskArgs_ok {a : Ptr} (ha : PtrOk a) (ha15 : a.1 ≠ .r15) {N : Nat} (hN : N < 2 ^ 32) (s : State) :
    WP isa (.block (.alu32 .and .r15 (.reg .rax) :: (lea .rdi a ++ imm .rcx (N / 4)))) s fun s' =>
      (s'.mem = s.mem ∧ s'.gpr .r15 = BitVec.setWidth 64 ((s.gpr .r15).setWidth 32 &&& (s.gpr .rax).setWidth 32) ∧
        s'.gpr .rdi = pa s a ∧ s'.gpr .rcx = BitVec.ofNat 64 (N / 4)) ∧ Keep [.r15, .rdi, .rcx] s s' := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by rfl))
  unfold lea imm
  xrun [sx_ofNat ha.off, imm_eq (show N / 4 < 2 ^ 32 by omega_using [hN]),
    ha.ne (r := .rdi) (by decide), ha15, List.cons_append, List.nil_append]

theorem maskN_ok {p : Params} {s : State} (L : Lay kgR (kgW p) s) {a : Ptr} (ha : PtrOk a) (ha15 : a.1 ≠ .r15)
    {N : Nat} (hN0 : 0 < N) (hN4 : N % 4 = 0) (hN : N ≤ 2 ^ 20) (w : inB (kgW p) a (4 * N) = true)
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
  refine WP.seq (WP.mono (maskArgs_ok ha ha15 (N := N) (by omega_using [hN]) s) fun s1 ⟨⟨hm1, h15, hdi, hcx⟩, k1⟩ => ?_)
  have hsp : s1.gpr .rsp = s.gpr .rsp := k1.gpr (by decide)
  have hW1 : InRegions s1.wr (pa s a) (4 * N) := by rw [k1.2.2]; exact hW
  refine WP.mono (Verify.maskCall_ok hN0 hN4 (by omega_using [hN]) hdi hcx
    (let ⟨r, hr, hc⟩ := hW1; ⟨r, List.mem_append_right _ hr, hc⟩) hW1
    (by rw [hsp]; exact L.stkD (inB_mono w))) fun s' ⟨⟨hf, hc⟩, k2⟩ => ?_
  have kk : Keep [.r15, .rdi, .rcx, .rdx] s s' := (k1.trans k2).mono (by simp)
  rw [hm1, hsp] at hf
  refine ⟨⟨kk.2.1, kk.2.2, fun r hr => kk.gpr ?_, kk.gpr (by decide), hf⟩,
    (k2.gpr (by decide)).trans h15, fun i hi => by rw [hc i hi, hm1, k1.gpr (by decide), and_mask hr]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, bases] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

theorem mask_ok {p : Params} {s : State} (L : Lay kgR (kgW p) s) {a : Ptr} (ha : PtrOk a) (ha15 : a.1 ≠ .r15)
    (w : inB (kgW p) a 1024 = true) (hr : (s.gpr .rax).setWidth 32 = 0 ∨ (s.gpr .rax).setWidth 32 = 1) :
    WP isa (mask a) s fun s' => PostB s s' [⟨pa s a, 1024⟩] ∧ MX s' = MX s ∧
      s'.gpr .r15 = BitVec.setWidth 64 ((s.gpr .r15).setWidth 32 &&& (s.gpr .rax).setWidth 32) ∧
      ∀ i < 256, coeffAt s'.mem (pa s a) i =
        if (s.gpr .rax).setWidth 32 = 1 then coeffAt s.mem (pa s a) i else 0 :=
  maskN_ok L ha ha15 (N := 256) (by decide) (by decide) (by decide) w hr

/-! ## Constant time -/

theorem mask_tr {a : Ptr} (ha : PtrOk a) (ha15 : a.1 ≠ .r15) {N : Nat} (hN : N < 2 ^ 32) {P : State → State → Prop}
    (h : ∀ x y, P x y → pa x a = pa y a ∧ x.gpr .rsp = y.gpr .rsp) : RelCT isa P (mask a N) fun _ _ => True := by
  unfold mask
  refine RelCT.seq (RelCT.postDep (moves_tr fun i hi => ?_)
    (fun x y _ => ⟨maskArgs_ok ha ha15 hN x, maskArgs_ok ha ha15 hN y⟩)
    fun x y x' y' hp ⟨⟨_, _, hx1, hx2⟩, kx⟩ ⟨⟨_, _, hy1, hy2⟩, ky⟩ => ⟨by rw [hx1, hy1, (h x y hp).1], by rw [hx2, hy2],
      by rw [kx.gpr (by decide), ky.gpr (by decide), (h x y hp).2]⟩) Verify.maskCall_tr
  rcases List.mem_cons.mp hi with rfl | hi
  · exact fun _ => rfl
  · exact nomem_append (lea_nomem _ _) (imm_nomem _ _) i hi

end VG.Proof.MlDsa.X86_64.KeyGen
