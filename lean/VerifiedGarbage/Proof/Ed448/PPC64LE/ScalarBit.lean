module

public import VerifiedGarbage.Impl.Ed448.PPC64LE.Scalar
public import VerifiedGarbage.Proof.X448.PPC64LE.Field
public import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.X448.PPC64LE.Cswap
import VerifiedGarbage.Proof.Ed448.Binary
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Offset

/-!
# Ed448 on PPC64LE: whether a scalar is below `L`

`o + (2⁴⁴⁸ - 1 - L) + 1` goes to `SD`, whose carry out is 1 exactly when the
number at `o` is at least `L` (`subtract_ok`).
-/

@[expose] public section

namespace VG.Proof.Ed448.PPC64LE

open VG VG.PPC64LE VG.Impl.Ed448.PPC64LE VG.Proof.X448.PPC64LE
open VG.Impl.X448.PPC64LE (pass)
open VG.Proof.X25519.PPC64LE hiding V FS V_lt pass_ok limb_frame
open VG.Spec.Ed448 (L)

theorem SD_eq : SD = 56 := rfl

theorem L_lt : L < 2 ^ 224 * 2 ^ 222 := by decide +kernel

theorem scalarComplement_lt (k : Nat) : scalarComplement k < 2 ^ 32 := by
  unfold scalarComplement; omega_arith

/-- The complement's words are those of `2⁴⁴⁸ - 1 - L`. -/
theorem val32_complement : val32 scalarComplement 14 = 2 ^ 224 * 2 ^ 224 - 1 - L := by decide +kernel

/-- `rlwinm d, n, 0, 0, 31`: the low word of `n`. -/
theorem wp_rotr0 {is : List Instr} {s : State} {Q : State → Prop} {d n : Reg}
    (k : ∀ s', Upd s s' d (BitVec.ofNat 64 ((s.gpr n).toNat % 2 ^ 32)) → WP isa (.block is) s' Q) :
    WP isa (.block (.rotr .w d n 0 :: is)) s Q := by
  obtain e : (((s.gpr n).setWidth 32).rotateRight 0).setWidth 64 = BitVec.ofNat 64 ((s.gpr n).toNat % 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    obtain r0 : ∀ v : BitVec 32, v.rotateRight 0 = v := fun v => by
      simp [BitVec.rotateRight, BitVec.rotateRightAux]
    simp only [r0, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact WP.cons (exec_rotr_w (by decide)) (by rw [e]; exact k _ (Upd.write _ _ _))

/-- `lis` of the high half of a word and `ori` of its low half: the word in
the low 32 bits. -/
theorem lis_ori_word (w : Nat) :
    (((BitVec.ofNat 16 (w / 2 ^ 16) ++ (0 : BitVec 16)).signExtend 64 |||
      (BitVec.ofNat 16 w).setWidth 64)).toNat % 2 ^ 32 = w % 2 ^ 32 := by
  obtain h := lis_ori (BitVec.ofNat 32 w)
  obtain e1 : (BitVec.ofNat 32 w).extractLsb' 16 16 = BitVec.ofNat 16 (w / 2 ^ 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [show (2 : Nat) ^ 32 = 2 ^ 16 * 2 ^ 16 from rfl, Nat.mod_mul_right_div_self, Nat.mod_mod]
  obtain e2 : (BitVec.ofNat 32 w).extractLsb' 0 16 = BitVec.ofNat 16 w := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    exact Nat.mod_mod_of_dvd _ (by decide)
  rw [e1, e2] at h
  rw [← toNat_lo32, h, BitVec.toNat_ofNat]

/-- A remainder's place: within the first 4096 bytes and apart from `SD`. -/
structure Rem (o : Nat) : Prop where
  fits : o + 56 ≤ 4096
  sep : o + 56 ≤ SD ∨ SD + 56 ≤ o

section
variable {b : Addr}

/-- The pass from the remainder at `o` to `SD` adding the complement of `L`
and 1: its carry out says whether the remainder is at least `L`. -/
theorem subtract_ok {o : Nat} (ho : Rem o) {s : State} (hc : Ctx b s) (h8 : s.gpr .r8 = 1) :
    WP isa (.block (pass .r6 SD (scalarSubtractSrc o))) s fun t =>
      Rest [.r5, .r7, .r8] s t ∧ Frame [⟨b + BitVec.ofNat 64 SD, 56⟩] s.mem t.mem ∧
      (∀ k < 14, limb t.mem b o k = limb s.mem b o k) ∧
      (t.gpr .r8).toNat = (if L ≤ V s.mem b o then 1 else 0) ∧
      (L ≤ V s.mem b o → V t.mem b SD = V s.mem b o - L) := by
  have hf := ho.fits
  have hs := ho.sep
  have hD := SD_eq
  obtain hl : ∀ k < 14, limb s.mem b o k < 2 ^ 32 := fun k _ => limb_lt _ _ _ _
  let c : Nat → Nat := fun k => limb s.mem b o k + scalarComplement k
  refine WP.mono (pass_ok (s0 := s) (c := c) (cin := 1) (by decide) (by decide)
    (by omega_arith) (fun k hk => by rw [hc.r6]; exact hc.inW (by omega_arith)) (by rw [h8]; rfl)
    (fun k hk => by have := hl k hk; have := scalarComplement_lt k; simp only [c]; omega_arith) (by decide) ?_)
    fun t hp => ?_
  · intro k hk s' hp
    obtain hc' : Ctx b s' := hc.of_rest hp.rest (by decide)
    simp only [scalarSubtractSrc]
    refine lw0_ok hc' (d := o + 4 * k) (by omega_arith) fun t1 v1 => wp_lis fun t2 v2 => wp_ori fun t3 v3 => ?_
    refine wp_rotr0 fun t4 v4 => wp_add fun t5 v5 => WP.block_nil ⟨?_, ?_, ?_⟩
    · have ex : wd s'.mem b (o + 4 * k) = limb s.mem b o k := by
        rw [wd_pass hc hp.frame (by omega_arith) (by omega_arith) (by omega_arith)]; rfl
      obtain e5 : (t4.gpr .r5).toNat = scalarComplement k := by
        rw [v4.gpr, v3.gpr, v2.gpr, lis_ori_word, Nat.mod_eq_of_lt (scalarComplement_lt k)]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := scalarComplement_lt k; omega_arith)]
      obtain e7 : (t4.gpr .r7).toNat = limb s.mem b o k := by
        rw [v4.other _ (by decide), v3.other _ (by decide), v2.other _ (by decide), v1.gpr, toNat_ext32]
        exact ex
      have := hl k hk; have := scalarComplement_lt k
      rw [v5.gpr, toNat_add_lt (by rw [e7, e5]; omega_arith), e7, e5]
    · exact (v1.rest (by decide)).trans ((v2.rest (by decide)).trans ((v3.rest (by decide)).trans
        ((v4.rest (by decide)).trans (v5.rest (by decide)))))
    · rw [v5.mem, v4.mem, v3.mem, v2.mem, v1.mem]
  · have hfr : Frame [⟨b + BitVec.ofNat 64 SD, 56⟩] s.mem t.mem := by have := hp.frame; rwa [hc.r6] at this
    obtain hpo : ∀ j < 14, limb t.mem b SD j = out c 1 j := fun j hj => by
      have := hp.outs j hj; rwa [hc.r6] at this
    obtain hv := chain_val c 1 14
    rw [pow448] at hv
    obtain hlt := val32_lt (f := out c 1) (n := 14) fun k _ => out_lt _ _ _
    rw [pow448] at hlt
    obtain hcv : val32 c 14 = V s.mem b o + (2 ^ 224 * 2 ^ 224 - 1 - L) := by
      simp only [c]; rw [val32_add, val32_complement]; rfl
    obtain hVlt := V_lt s.mem b o
    have := L_lt
    rw [hcv] at hv
    obtain hch : chain c 1 14 = if L ≤ V s.mem b o then 1 else 0 := by
      split <;> omega_arith
    refine ⟨hp.rest, hfr, fun k hk => ?_, by rw [hp.r8, hch], fun hge => ?_⟩
    · refine wd_frame hfr fun r hr => ?_
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint _ (by omega_arith) (by omega_arith) (by omega_arith)
    · rw [V, val32_congr hpo]
      rw [hch, ite_eq_left_iff.mpr (fun h => absurd hge h)] at hv
      omega_arith

end

end VG.Proof.Ed448.PPC64LE
