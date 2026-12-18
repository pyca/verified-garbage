module

-- separate module: a stage of `forsSign`'s proof, so that a change to one stage rebuilds only the stages after it

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSTreeA
import VerifiedGarbage.Proof.SlhDsa.X86.ForsSLane
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86.Exec
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.SlhDsa.VerifySpec

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, the indices

`Fors.index t` reads the four bytes of the digest from byte `⌊t·a / 8⌋`
big-endian, shifts them right by `32 - (t·a mod 8) - a` and keeps `a` bits:
index `t` of `base_2b(md, a, k)` (`idx_val`), whatever the bytes past `md`;
the indices to `oFidx`, from the state after the leaf's push, give the trees'
invariant before tree 0 (`indices_wp`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (E0 P0 frameR)
open VG.Proof.SlhDsa (pre pre_succ need digitAt_three base2b_eq div_shift8)

theorem or_shift8 (x y : Nat) (hy : y < 2 ^ 8) : x * 2 ^ 8 ||| y = 256 * x + y := by
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hy]

/-- Four bytes, big-endian. -/
theorem bytes4_val (x₀ x₁ x₂ x₃ : Byte) :
    (x₀ ++ x₁ ++ x₂ ++ x₃ : BitVec 32).toNat = 256 * (x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) + x₃.toNat := by
  have h₁ := x₁.isLt; have h₂ := x₂.isLt; have h₃ := x₃.isLt
  simp only [BitVec.toNat_append, Nat.shiftLeft_eq]
  rw [or_shift8 _ _ h₁, or_shift8 _ _ h₂, or_shift8 _ _ h₃]
  omega_using [h₁, h₂, h₃]

theorem at_succ (S : Addr) (o : Nat) : at' S o + 1 = at' S (o + 1) := by
  rw [at', at', BitVec.add_assoc, show (1 : Addr) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]

/-- `pre` reads only the bytes below `i`. -/
private theorem pre_congr {X Y : List Byte} : ∀ i, (∀ j < i, X.getD j 0 = Y.getD j 0) → pre X i = pre Y i
  | 0, _ => rfl
  | i + 1, h => by
    rw [pre_succ, pre_succ, pre_congr i fun j hj => h j (by omega_using [hj]), h i (by omega_using [])]

/-- What `Fors.index t` computes from the digest's bytes in `m`, as `m₀` has them. -/
theorem idx_val {p : Params} (hp : PF p) {m m₀ : Mem} {S : Addr}
    (hm : bytesAt m (at' S Layout.oDigest) 64 = bytesAt m₀ (at' S Layout.oDigest) 64) {t : Nat} (ht : t < p.k) :
    (bswap (m.readW (at' S (Layout.oDigest + t * p.a / 8)) 32) >>> (32 - t * p.a % 8 - p.a)) &&&
      BitVec.ofNat 32 (2 ^ p.a - 1) = BitVec.ofNat 32 ((base2b (mdAt p m₀ S) p.a p.k).getD t 0) := by
  have ha6 := hp.a6; have ha := hp.a14; have hka := hp.ka
  have hta : t * p.a + p.a ≤ p.k * p.a := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
  have hmd' : p.mdLen = (p.k * p.a + 7) / 8 := rfl
  have hneed : need p.a t ≤ p.mdLen := by simp only [need, hmd']; rw [Nat.succ_mul]; omega_using [hta]
  have hml : p.mdLen ≤ 64 := by rw [hmd']; omega_using [hka]
  have ho : t * p.a / 8 + 3 < 64 := by omega_using [hta, hka]
  obtain ⟨X, hX⟩ : ∃ X, X = bytesAt m₀ (at' S Layout.oDigest) 64 := ⟨_, rfl⟩
  have hb : ∀ j < 64, m (at' S (Layout.oDigest + j)) = X.getD j 0 := fun j hj => by
    rw [hX, ← hm, Proof.MlKem.bytesAt_getD _ _ hj, at', at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have e : Proof.SlhDsa.digitAt (mdAt p m₀ S) p.a t = Proof.SlhDsa.digitAt X p.a t := by
    simp only [Proof.SlhDsa.digitAt]
    rw [pre_congr (Y := X) _ fun j hj => by
      rw [hX, mdAt, Proof.MlKem.bytesAt_getD _ _ (by omega_using [hj, hneed]),
        Proof.MlKem.bytesAt_getD _ _ (by omega_using [hj, hneed, hml])]]
  rw [base2b_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht, Option.map_some,
    Option.getD_some, e, digitAt_three X ha t]
  have hq := Nat.mod_lt (t * p.a) (show 0 < 8 by decide)
  apply BitVec.eq_of_toNat_eq
  rw [Proof.MlKem.X86.toNat_and_mask _ _ (by omega_using [ha]), Proof.MlKem.X86.toNat_shr, bswap_readW, at_succ, at_succ,
    at_succ, bytes4_val, toNat_ofNat32 (by
      have := Nat.mod_lt (((X.getD (t * p.a / 8) 0).toNat * 65536 + (X.getD (t * p.a / 8 + 1) 0).toNat * 256 +
        (X.getD (t * p.a / 8 + 2) 0).toNat) / 2 ^ (24 - t * p.a % 8 - p.a)) (Nat.two_pow_pos p.a)
      have : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha
      omega_using [this]),
    show Layout.oDigest + t * p.a / 8 + 1 + 1 + 1 = Layout.oDigest + (t * p.a / 8 + 3) by omega_using [],
    show Layout.oDigest + t * p.a / 8 + 1 + 1 = Layout.oDigest + (t * p.a / 8 + 2) by omega_using [],
    show Layout.oDigest + t * p.a / 8 + 1 = Layout.oDigest + (t * p.a / 8 + 1) by omega_using [],
    hb _ (by omega_using [ho]), hb _ (by omega_using [ho]), hb _ (by omega_using [ho]), hb _ (by omega_using [ho]),
    show 32 - t * p.a % 8 - p.a = (24 - t * p.a % 8 - p.a) + 8 by omega_using [hq, ha], div_shift8 _ _ _ (BitVec.isLt _)]

section
variable {p stack} {s₀ : State} (hp : PF p) (hst : 36 ≤ stack) (h₀ : FP p stack s₀)
include hp hst h₀

/-- The indices to `oFidx`, and tree 0. -/
theorem indices_wp : WP isa (.block (Impl.SlhDsa.X86.Fors.indices p.a p.k)) (P0 s₀) (TI p stack s₀ 0) := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have fit : (Sb s₀).toNat + 65536 ≤ 2 ^ 32 := h₀.R.scr_fit
  have hk := hp.k33
  have hka := hp.ka
  have ha := hp.a14
  have ha6 := hp.a6
  have hE := h₀.E16 hst
  have rb : RB s₀ (P0 s₀) := ⟨Proof.MlKem.X86.P0_esp s₀, by
    rw [pushed_gpr _ _ (by decide)], by rw [pushed_rd], rfl⟩
  have hscr : (⟨(Sb s₀).setWidth 64, scratchLen⟩ : Region) ∈ (P0 s₀).wr := rb.scr h₀
  -- the indices below `i`
  let P : Nat → State → Prop := fun i u => (∀ r, r ≠ .eax → u.gpr r = (P0 s₀).gpr r) ∧ u.rd = (P0 s₀).rd ∧
    u.wr = (P0 s₀).wr ∧ Frame ([Pt.s Layout.oFidx (8 * p.k)].map (Pt.reg (lay p stack s₀))) (P0 s₀).mem u.mem ∧
    ∀ t < i, u.mem.readW (at' (Sa s₀) (Layout.oFidx + 8 * t)) 32 = BitVec.ofNat 32 (ixS p s₀ t)
  have hok : ∀ x ∈ [Pt.s Layout.oFidx (8 * p.k)], x.Ok (lay p stack s₀) := fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.Ok, oFidx_eq, oSigTmp_eq]; omega_using [hk]
  have hgf : ∀ {m : Mem}, Frame ([Pt.s Layout.oFidx (8 * p.k)].map (Pt.reg (lay p stack s₀))) (P0 s₀).mem m →
      GF p stack s₀ m := fun f => Frame.pts f fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx
    exact ⟨.s Layout.oFidx 320, by simp [gW], Pt.sub_s _ (Nat.le_refl _) (by omega_using [hk])⟩
  rw [Impl.SlhDsa.X86.Fors.indices]
  refine flatMap_wp P p.k (fun t ht u is Q ⟨g, r, w, f, v⟩ k => ?_) (P0 s₀) _ _
    ⟨fun _ _ => rfl, rfl, rfl, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    fun u ⟨g, r, w, f, v⟩ => wp_movi fun u₁ e₁ => WP.block_nil ?_
  · -- index `t`
    have hta : t * p.a + p.a ≤ p.k * p.a := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
    have hq := Nat.mod_lt (t * p.a) (show 0 < 8 by decide)
    have hD : Layout.oDigest + t * p.a / 8 + 4 ≤ 65536 := by rw [oDigest_eq]; omega_using [hta, hka]
    have hbx : u.gpr .ebx = Sb s₀ := by rw [g _ (by decide)]; exact rb.ebx
    have hm : bytesAt u.mem (at' (Sa s₀) Layout.oDigest) 64 = bytesAt s₀.mem (at' (Sa s₀) Layout.oDigest) 64 :=
      (hgf f).keep hp hst h₀ (by rw [oDigest_eq, oSigTmp_eq]; omega_using []) (gW_apS hn32 (.inr (.inr (.inr (.inr
        ⟨Nat.le_refl _, by rw [oDigest_eq, oDigits_eq]⟩)))))
    simp only [Impl.SlhDsa.X86.Fors.index, List.cons_append, List.nil_append]
    refine wp_ldm (b := .ebx) hbx (by rw [r, w]; exact inR_app (in_scr hscr fit hD (by decide))) fun u₁ e₁ =>
      wp_bswap fun u₂ e₂ => wp_shr (by omega_using [hq, ha, ha6]) fun u₃ e₃ _ => wp_andi fun u₄ e₄ => ?_
    have hF : Layout.oFidx + 8 * t + 4 ≤ 65536 := by rw [oFidx_eq]; omega_using [ht, hk]
    refine wp_stm (b := .ebx) (o := Layout.oFidx + 8 * t)
      (by rw [e₄.other _ (by decide), e₃.other _ (by decide), e₂.other _ (by decide), e₁.other _ (by decide), hbx])
      (by rw [e₄.wr, e₃.wr, e₂.wr, e₁.wr, w]; exact in_scr hscr fit hF (by decide)) fun u₅ e₅ => k u₅ ?_
    have a₄ : u₄.gpr .eax = BitVec.ofNat 32 (ixS p s₀ t) := by
      rw [e₄.gpr, e₃.gpr, e₂.gpr, e₁.gpr, addr_scr fit (by omega_using [hD])]
      exact idx_val hp hm ht
    have eF : addr (Sb s₀) (Layout.oFidx + 8 * t) = at' (Sa s₀) (Layout.oFidx + 8 * t) := addr_scr fit (by omega_using [hF])
    have m₅ : u₅.mem = u.mem.writeW (at' (Sa s₀) (Layout.oFidx + 8 * t)) (BitVec.ofNat 32 (ixS p s₀ t)) := by
      rw [e₅.mem, e₄.gpr, e₃.gpr, e₂.gpr, e₁.gpr, e₄.mem, e₃.mem, e₂.mem, e₁.mem, eF, addr_scr fit (by omega_using [hD]),
        idx_val hp hm ht]
      rfl
    refine ⟨fun r' hr' => by rw [e₅.gpr, e₄.other _ hr', e₃.other _ hr', e₂.other _ hr', e₁.other _ hr', g _ hr'],
      by rw [e₅.rd, e₄.rd, e₃.rd, e₂.rd, e₁.rd, r], by rw [e₅.wr, e₄.wr, e₃.wr, e₂.wr, e₁.wr, w], ?_, fun t' ht' => ?_⟩
    · rw [m₅]
      refine f.writeW (List.mem_singleton_self _) _ ?_
      show Region.Contains ⟨Sa s₀ + BitVec.ofNat 64 Layout.oFidx, 8 * p.k⟩ _ 4
      rw [show at' (Sa s₀) (Layout.oFidx + 8 * t) = Sa s₀ + BitVec.ofNat 64 Layout.oFidx + BitVec.ofNat 64 (8 * t) by
        rw [at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]]
      exact Offset.contains_base _ (by omega_using [ht]) (by omega_using [ht, hk])
    · by_cases e : t' = t
      · subst e; rw [m₅, Mem.readW_writeW_self32]
      · rw [m₅, readW_of_bytes (m' := u.mem) (b := at' (Sa s₀) (Layout.oFidx + 8 * t'))
          (keep1 (d := Layout.oFidx + 8 * t) (q := Layout.oFidx + 8 * t') (wframe _ _ _)
            (by omega_using [e]) (by rw [oFidx_eq]; omega_using [ht, hk]) (by rw [oFidx_eq]; omega_using [ht', hk, ht]))]
        exact v t' (by omega_using [ht', e])
  · -- tree 0
    have gs : ∀ r', r' ≠ .eax → r' ≠ .esi → u₁.gpr r' = (P0 s₀).gpr r' := fun r' h₁ h₂ => by rw [e₁.other _ h₂, g _ h₁]
    exact ⟨⟨by rw [gs _ (by decide) (by decide)]; exact rb.esp, by rw [gs _ (by decide) (by decide)]; exact rb.ebx,
      by rw [e₁.rd, r]; exact rb.rd, by rw [e₁.wr, w]⟩, by rw [e₁.gpr]; rfl,
      ⟨by rw [e₁.mem]; exact hgf f, fun t ht => by rw [e₁.mem]; exact v t ht⟩,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

end

end VG.Proof.SlhDsa.X86.ForsS
