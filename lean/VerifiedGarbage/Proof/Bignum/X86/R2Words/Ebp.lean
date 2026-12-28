module

public import VerifiedGarbage.Proof.Bignum.X86.R2Words.Add
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Bignum.WordStep32
import VerifiedGarbage.Proof.Bignum.WordStepNorm32

/-!
# `R2Words`' step pieces on x86 with `ebp`, for RSA key generation

`WordModRt` and `RecoverDetRt` still run the step's quotient (`quotE`,
`refine3E`) and word loops (`subBodyE`, `addBodyE`) with `ebp` as a register:
these are their proofs, as they were before `R2Words` itself left `ebp`.
-/

@[expose] public section

namespace VG.Proof.Bignum.X86.R2Words

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86.PublicRt VG.Proof.Mont VG.Proof.Mont.X86
open VG.Proof.Mont.X86.Rt VG.Proof.Bignum.X86.PublicRt VG.Impl.Bignum.X86.R2Words VG.Proof.Bignum.X86.PrecomputeRt

/-- `quot`: `q̂` at `h + 20` (`R2Words`' own: 180), `min(⌊(u₂ 2^32 + u₁) / d⌋, 2^32 - 1)` for `u₂ ≤ d`. -/
theorem quotE_ok {h : Nat} {s : State} {base : Addr} {bytes : Nat} {u2 u1 d : Nat}
    (ws : Ws s base bytes) (di : PtrAt s base .edi 0) (hb : h + 24 ≤ bytes)
    (hax : s.gpr .eax = BitVec.ofNat 32 u2) (hbp : s.gpr .ebp = BitVec.ofNat 32 u1)
    (hD : w32 s.mem base (oD h) = d) (hV : w32 s.mem base (oV h) = (2 ^ 64 - 1) / d - 2 ^ 32)
    (hd1 : 2 ^ 31 ≤ d) (hd2 : d < 2 ^ 32) (hu2 : u2 ≤ d) (hu1 : u1 < 2 ^ 32) :
    WP isa (.block (quotE h)) s fun t =>
      w32 t.mem base (oQ h) = (if u2 = d then 2 ^ 32 - 1 else (u2 * 2 ^ 32 + u1) / d) ∧
      Outside base (oMask h) 12 s.mem t.mem ∧ w32 t.mem base (oSteps h) = w32 s.mem base (oSteps h) ∧ Keeps k6 s t := by
  have nw := ws.nowrap
  obtain hu2' : u2 < 2 ^ 32 := by omega_using [hd2, hu2]
  obtain pt : ∀ {t : State}, Keeps k6 s t → PtrAt t base .edi 0 := fun K => by rw [PtrAt, K.1 _ (by decide)]; exact di
  obtain wt : ∀ {t : State}, Keeps k6 s t → Ws t base bytes := fun K => ws.of_keeps K
  obtain rd : ∀ {t : State} (o : Nat), Keeps k6 s t → o + 4 ≤ bytes →
      readSrc t (.mem (hd o)) = some (t.mem.readW (off base o) 32) := fun o K ho => by
    obtain r := readSrc_ptr (wt K) (pt K) (d := o) (by omega_using [ho])
    rw [Nat.zero_add] at r; exact r
  obtain hd0 : 0 < d := by omega_using [hd1]
  -- The mask of `u₂ = d`.
  refine wp_movS (rd (oD h) (Keeps.refl _ _) (by simp only [oD]; omega_using [hb])) fun t₁ U₁ _ => ?_
  refine wp_subS rfl fun t₂ U₂ _ => wp_cmpi fun t₃ F₃ c₃ _ => wp_sbbS rfl c₃ fun t₄ U₄ _ => ?_
  obtain K₄ : Keeps k6 s t₄ := (U₁.keeps.mono (by decide)).trans (((U₂.keeps.mono (by decide)).trans F₃.keeps6).trans
    (U₄.keeps.mono (by decide)))
  obtain m₄ : t₄.mem = s.mem := by rw [U₄.mem, F₃.mem, U₂.mem, U₁.mem]
  obtain e₂ : (t₂.gpr .ecx).toNat = d - u2 := by
    rw [U₂.gpr, U₁.gpr, U₁.other _ (by decide), hax, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu2']
    change (2 ^ 32 - u2 + w32 s.mem base (oD h)) % 2 ^ 32 = _
    rw [hD]; omega_using [hd2, hu2]
  obtain e₄ : t₄.gpr .ecx = BitVec.ofNat 32 (if u2 = d then 2 ^ 32 - 1 else 0) := by
    apply BitVec.eq_of_toNat_eq
    rw [U₄.gpr, F₃.gpr, sbb_self]
    by_cases e : u2 = d
    · rw [ite_eq_left (by rw [e₂]; simp only [decide_eq_true_eq]; show d - u2 < 1; omega_using [e]), ite_eq_left e]; rfl
    · rw [ite_eq_right (by rw [e₂]; simp only [decide_eq_true_eq]; show ¬ d - u2 < 1; omega_using [hu2, e]), ite_eq_right e]; rfl
  refine wp_storeS (ea_ptr (wt K₄) (pt K₄) (d := (oMask h)) (by simp only [oMask]; omega_using [hb]))
    (ws_write (wt K₄) (by simp only [oMask]; omega_using [hb])) fun t₅ M₅ => ?_
  refine wp_logicS (Or.inr rfl) rfl fun t₆ U₆ => wp_logicS (Or.inl rfl) rfl fun t₇ U₇ => ?_
  obtain K₇ : Keeps k6 s t₇ := K₄.trans (((M₅.keeps _).trans (U₆.keeps.mono (by decide))).trans (U₇.keeps.mono (by decide)))
  obtain m₇ : t₇.mem = s.mem.writeW (off base (0 + (oMask h))) (BitVec.ofNat 32 (if u2 = d then 2 ^ 32 - 1 else 0)) := by
    rw [U₇.mem, U₆.mem, M₅.mem, m₄, e₄]
  -- `u = u₂` but `0` where `u₂ = d`.
  obtain e₇ : (t₇.gpr .eax).toNat = if u2 = d then 0 else u2 := by
    rw [U₇.gpr, ite_eq_left rfl, U₆.gpr, U₆.other _ (by decide), M₅.gpr, U₄.other _ (by decide), F₃.gpr,
      U₂.other _ (by decide), U₁.other _ (by decide), hax, ite_eq_right (by decide), e₄]
    by_cases e : u2 = d
    · rw [ite_eq_left e, ite_eq_left e,
        show BitVec.ofNat 32 (2 ^ 32 - 1) ^^^ -1 = 0#32 from rfl, BitVec.and_zero]; rfl
    · rw [ite_eq_right e, ite_eq_right e, show (0#32 ^^^ -1 : BitVec 32) = BitVec.allOnes 32 from rfl,
        BitVec.and_allOnes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu2']
  -- `(q₁, q₀) = V u + u₁`.
  obtain hVB : 2 ^ 32 ≤ (2 ^ 64 - 1) / d := by
    rw [Nat.le_div_iff_mul_le hd0]
    have := Nat.mul_le_mul_left (2 ^ 32) (show d ≤ 2 ^ 32 - 1 by omega_using [hd2]); omega_using [hd2]
  obtain bp₇ : t₇.gpr .ebp = BitVec.ofNat 32 u1 := by
    rw [U₇.other _ (by decide), U₆.other _ (by decide), M₅.gpr, U₄.other _ (by decide), F₃.gpr,
      U₂.other _ (by decide), U₁.other _ (by decide), hbp]
  obtain ⟨u, hu⟩ : ∃ u, u = if u2 = d then 0 else u2 := ⟨_, rfl⟩
  rw [← hu] at e₇
  obtain hud : u < d := by
    by_cases e : u2 = d
    · rw [hu, ite_eq_left e]; exact hd0
    · rw [hu, ite_eq_right e]; omega_using [hu2, e]
  obtain hmask : ∀ k, (k + 4 ≤ (oMask h) ∨ (oMask h) + 4 ≤ k) → k + 4 ≤ 2 ^ 64 → w32 t₇.mem base k = w32 s.mem base k :=
    fun k h1 h2 => by rw [m₇, Nat.zero_add]; exact (writeW32_outside _ base _ (by simp only [oMask]; omega_using [hb, nw])).w32 h1 h2
  refine wp_movS rfl fun t₈ U₈ _ => ?_
  obtain K₈ : Keeps k6 s t₈ := K₇.trans (U₈.keeps.mono (by decide))
  refine wp_movS (rd (oV h) K₈ (by simp only [oV]; omega_using [hb])) fun t₉ U₉ _ => wp_mul fun t₁₀ U₁₀ => ?_
  refine wp_addS rfl fun t₁₁ U₁₁ c₁₁ => wp_adcS rfl c₁₁ fun t₁₂ U₁₂ _ => ?_
  obtain K₁₂ : Keeps k6 s t₁₂ := K₈.trans ((U₉.keeps.mono (by decide)).trans ((U₁₀.keeps.mono (by decide)).trans
    ((U₁₁.keeps.mono (by decide)).trans (U₁₂.keeps.mono (by decide)))))
  obtain m₁₂ : t₁₂.mem = t₇.mem := by rw [U₁₂.mem, U₁₁.mem, U₁₀.mem, U₉.mem, U₈.mem]
  obtain v₉ : (t₉.gpr .eax).toNat = (2 ^ 64 - 1) / d - 2 ^ 32 := by
    rw [U₉.gpr, U₈.mem]; change w32 t₇.mem base (oV h) = _
    rw [hmask (oV h) (.inl (by simp only [oV, oMask]; omega_using [])) (by simp only [oV]; omega_using [hb, nw]), hV]
  obtain x₉ : (t₉.gpr .ecx).toNat = u := by rw [U₉.other _ (by decide), U₈.gpr, e₇]
  obtain b₁₀ : t₁₀.gpr .ebp = BitVec.ofNat 32 u1 := by
    rw [U₁₀.other _ (by decide) (by decide), U₉.other _ (by decide), U₈.other _ (by decide), bp₇]
  obtain ⟨v, hv⟩ : ∃ v, v = (2 ^ 64 - 1) / d - 2 ^ 32 := ⟨_, rfl⟩
  rw [← hv] at v₉
  obtain ⟨P, hP⟩ : ∃ P, P = (2 ^ 64 - 1) / d * u + u1 := ⟨_, rfl⟩
  obtain hP' : P = v * u + 2 ^ 32 * u + u1 := by
    rw [hP, show (2 ^ 64 - 1) / d = v + 2 ^ 32 by omega_using [hVB, hv], Nat.add_mul, Nat.mul_comm (2 ^ 32) u]
  obtain hu32 : u < 2 ^ 32 := by omega_using [e₇]
  obtain ea₁₀ : (t₁₀.gpr .eax).toNat = v * u % 2 ^ 32 := by rw [U₁₀.eax, BitVec.toNat_ofNat, v₉, x₉]
  obtain a₁₂ : (t₁₂.gpr .eax).toNat = P % 2 ^ 32 := by
    rw [U₁₂.other _ (by decide), U₁₁.gpr, BitVec.toNat_add, ea₁₀, b₁₀, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu1, hP']
    exact (mgP_words _ u _ hu1).1
  obtain d₁₂ : (t₁₂.gpr .edx).toNat = P / 2 ^ 32 % 2 ^ 32 := by
    rw [U₁₂.gpr, add3_toNat, U₁₁.other .edx (by decide), U₁₁.other .ecx (by decide), ea₁₀, b₁₀, U₁₀.edx,
      U₁₀.other .ecx (by decide) (by decide), x₉, BitVec.toNat_ofNat, BitVec.toNat_ofNat, v₉,
      Nat.mod_eq_of_lt hu1, hP']
    have := (mgP_words (v * u) u u1 hu1).2
    rw [Nat.mod_eq_of_lt hu32] at this; exact this
  -- The candidate `Q = q₁ + 1` and its remainder.
  refine wp_movS rfl fun t₁₃ U₁₃ _ => wp_addS rfl fun t₁₄ U₁₄ _ => wp_movS rfl fun t₁₅ U₁₅ _ =>
    wp_movS rfl fun t₁₆ U₁₆ _ => ?_
  obtain K₁₆ : Keeps k6 s t₁₆ := K₁₂.trans (((U₁₃.keeps.mono (by decide)).trans (U₁₄.keeps.mono (by decide))).trans
    ((U₁₅.keeps.mono (by decide)).trans (U₁₆.keeps.mono (by decide))))
  obtain m₁₆ : t₁₆.mem = t₇.mem := by rw [U₁₆.mem, U₁₅.mem, U₁₄.mem, U₁₃.mem, m₁₂]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (P / 2 ^ 32 + 1) % 2 ^ 32 := ⟨_, rfl⟩
  obtain bx₁₄ : (t₁₄.gpr .ebx).toNat = Q := by
    rw [U₁₄.gpr, BitVec.toNat_add, U₁₃.gpr, d₁₂, hQ]
    show (P / 2 ^ 32 % 2 ^ 32 + 1) % 2 ^ 32 = _; omega_using []
  obtain q₁₆ : (t₁₆.gpr .eax).toNat = Q := by rw [U₁₆.gpr, U₁₅.other .ebx (by decide), bx₁₄]
  obtain bx₁₆ : (t₁₆.gpr .ebx).toNat = Q := by rw [U₁₆.other .ebx (by decide), U₁₅.other .ebx (by decide), bx₁₄]
  obtain cx₁₆ : (t₁₆.gpr .ecx).toNat = P % 2 ^ 32 := by
    rw [U₁₆.other .ecx (by decide), U₁₅.gpr, U₁₄.other .eax (by decide), U₁₃.other .eax (by decide), a₁₂]
  obtain bp₁₆ : t₁₆.gpr .ebp = BitVec.ofNat 32 u1 := by
    rw [U₁₆.other .ebp (by decide), U₁₅.other .ebp (by decide), U₁₄.other .ebp (by decide),
      U₁₃.other .ebp (by decide), U₁₂.other .ebp (by decide), U₁₁.other .ebp (by decide), b₁₀]
  refine wp_movS (rd (oD h) K₁₆ (by simp only [oD]; omega_using [hb])) fun t₁₇ U₁₇ _ => wp_mul fun t₁₈ U₁₈ => ?_
  refine wp_movS rfl fun t₁₉ U₁₉ _ => wp_subS rfl fun t₂₀ U₂₀ _ => ?_
  obtain si₁₇ : (t₁₇.gpr .esi).toNat = d := by
    rw [U₁₇.gpr, m₁₆]; change w32 t₇.mem base (oD h) = _
    rw [hmask (oD h) (.inl (by simp only [oD, oMask]; omega_using [])) (by simp only [oD]; omega_using [hb, nw]), hD]
  obtain ⟨r, hr⟩ : ∃ r, r = (u1 + (2 ^ 32 - Q * d % 2 ^ 32)) % 2 ^ 32 := ⟨_, rfl⟩
  obtain dx₂₀ : (t₂₀.gpr .edx).toNat = r := by
    rw [U₂₀.gpr, BitVec.toNat_sub, U₁₉.gpr, U₁₉.other .eax (by decide), U₁₈.eax, U₁₈.other .ebp (by decide) (by decide),
      U₁₇.other .ebp (by decide), U₁₇.other .eax (by decide), bp₁₆, q₁₆, si₁₇, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hu1, hr]
    omega_using []
  obtain cx₂₀ : (t₂₀.gpr .ecx).toNat = P % 2 ^ 32 := by
    rw [U₂₀.other .ecx (by decide), U₁₉.other .ecx (by decide), U₁₈.other .ecx (by decide) (by decide),
      U₁₇.other .ecx (by decide), cx₁₆]
  obtain si₂₀ : (t₂₀.gpr .esi).toNat = d := by
    rw [U₂₀.other .esi (by decide), U₁₉.other .esi (by decide), U₁₈.other .esi (by decide) (by decide), si₁₇]
  obtain bx₂₀ : (t₂₀.gpr .ebx).toNat = Q := by
    rw [U₂₀.other .ebx (by decide), U₁₉.other .ebx (by decide), U₁₈.other .ebx (by decide) (by decide),
      U₁₇.other .ebx (by decide), bx₁₆]
  obtain K₂₀ : Keeps k6 s t₂₀ := K₁₆.trans (((U₁₇.keeps.mono (by decide)).trans (U₁₈.keeps.mono (by decide))).trans
    ((U₁₉.keeps.mono (by decide)).trans (U₂₀.keeps.mono (by decide))))
  obtain m₂₀ : t₂₀.mem = t₇.mem := by rw [U₂₀.mem, U₁₉.mem, U₁₈.mem, U₁₇.mem, m₁₆]
  -- One less if `r > q₀`.
  refine wp_cmp fun t₂₁ F₂₁ c₂₁ _ => wp_sbbS rfl c₂₁ fun t₂₂ U₂₂ _ => wp_addS rfl fun t₂₃ U₂₃ _ => ?_
  refine wp_logicS (Or.inl rfl) rfl fun t₂₄ U₂₄ => wp_addS rfl fun t₂₅ U₂₅ _ => ?_
  obtain mk₂₂ : t₂₂.gpr .eax = BitVec.ofNat 32 (if P % 2 ^ 32 < r then 2 ^ 32 - 1 else 0) := by
    apply BitVec.eq_of_toNat_eq
    rw [U₂₂.gpr, F₂₁.gpr, sbb_self, cx₂₀, dx₂₀, BitVec.toNat_ofNat]
    by_cases e : P % 2 ^ 32 < r
    · rw [ite_eq_left (by simp only [decide_eq_true_eq]; exact e), ite_eq_left e]
    · rw [ite_eq_right (by simp only [decide_eq_true_eq]; exact e), ite_eq_right e]
  obtain ⟨Q1, hQ1⟩ : ∃ Q1, Q1 = (Q + if P % 2 ^ 32 < r then 2 ^ 32 - 1 else 0) % 2 ^ 32 := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = (r + if P % 2 ^ 32 < r then d else 0) % 2 ^ 32 := ⟨_, rfl⟩
  obtain bx₂₃ : (t₂₃.gpr .ebx).toNat = Q1 := by
    rw [U₂₃.gpr, BitVec.toNat_add, mk₂₂, U₂₂.other .ebx (by decide), F₂₁.gpr, bx₂₀, BitVec.toNat_ofNat, hQ1]
    congr 1; split <;> omega_using []
  obtain si₂₃ : (t₂₃.gpr .esi).toNat = d := by
    rw [U₂₃.other .esi (by decide), U₂₂.other .esi (by decide), F₂₁.gpr, si₂₀]
  obtain si₂₃' : t₂₃.gpr .esi = BitVec.ofNat 32 d :=
    BitVec.eq_of_toNat_eq (by rw [si₂₃, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd2])
  obtain dx₂₅ : (t₂₅.gpr .edx).toNat = r1 := by
    rw [U₂₅.gpr, BitVec.toNat_add, U₂₄.gpr, ite_eq_left rfl, U₂₄.other .edx (by decide), U₂₃.other .eax (by decide),
      U₂₃.other .edx (by decide), mk₂₂, U₂₂.other .edx (by decide), F₂₁.gpr, dx₂₀, hr1,
      si₂₃', BitVec.and_comm, and_mask]
    congr 1; split <;> simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd2]
  -- One more if then `r ≥ d`.
  refine wp_movS rfl fun t₂₆ U₂₆ _ => wp_subS rfl fun t₂₇ U₂₇ _ => wp_cmp fun t₂₈ F₂₈ c₂₈ _ => ?_
  refine wp_adcS rfl c₂₈ fun t₂₉ U₂₉ _ => ?_
  obtain K₂₉ : Keeps k6 s t₂₉ := K₂₀.trans ((F₂₁.keeps6.trans ((U₂₂.keeps.mono (by decide)).trans
    (U₂₃.keeps.mono (by decide)))).trans (((U₂₄.keeps.mono (by decide)).trans (U₂₅.keeps.mono (by decide))).trans
    (((U₂₆.keeps.mono (by decide)).trans (U₂₇.keeps.mono (by decide))).trans (F₂₈.keeps6.trans
    (U₂₉.keeps.mono (by decide))))))
  obtain m₂₉ : t₂₉.mem = t₇.mem := by
    rw [U₂₉.mem, F₂₈.mem, U₂₇.mem, U₂₆.mem, U₂₅.mem, U₂₄.mem, U₂₃.mem, U₂₂.mem, F₂₁.mem, m₂₀]
  obtain ax₂₇ : (t₂₇.gpr .eax).toNat = d - 1 := by
    rw [U₂₇.gpr, BitVec.toNat_sub, U₂₆.gpr, U₂₅.other .esi (by decide), U₂₄.other .esi (by decide), si₂₃]
    show (2 ^ 32 - 1 + d) % 2 ^ 32 = _; omega_using [hd1, hd2]
  obtain dx₂₇ : (t₂₇.gpr .edx).toNat = r1 := by
    rw [U₂₇.other .edx (by decide), U₂₆.other .edx (by decide), dx₂₅]
  obtain bx₂₉ : (t₂₉.gpr .ebx).toNat = (u * 2 ^ 32 + u1) / d := by
    rw [U₂₉.gpr, add3_toNat, F₂₈.gpr, U₂₇.other .ebx (by decide), U₂₆.other .ebx (by decide),
      U₂₅.other .ebx (by decide), U₂₄.other .ebx (by decide), bx₂₃, ax₂₇, dx₂₇, ofBool_toNat]
    exact mg_quot' hd2 hd1 hud hu1 hP hQ hr hQ1 hr1
  refine wp_orS (rd (oMask h) K₂₉ (by simp only [oMask]; omega_using [hb])) fun t₃₀ U₃₀ => ?_
  obtain K₃₀ : Keeps k6 s t₃₀ := K₂₉.trans (U₃₀.keeps.mono (by decide))
  refine wp_storeS (ea_ptr (wt K₃₀) (pt K₃₀) (d := (oQ h)) (by simp only [oQ]; omega_using [hb]))
    (ws_write (wt K₃₀) (by simp only [oQ]; omega_using [hb])) fun t₃₁ M₃₁ => WP.block_nil ?_
  obtain m₃₁ : t₃₁.mem = (s.mem.writeW (off base (oMask h)) (BitVec.ofNat 32 (if u2 = d then 2 ^ 32 - 1 else 0))).writeW
      (off base (oQ h)) (t₃₀.gpr .ebx) := by rw [M₃₁.mem, U₃₀.mem, m₂₉, m₇, Nat.zero_add, Nat.zero_add]
  refine ⟨?_, ?_, ?_, K₃₀.trans (M₃₁.keeps _)⟩
  · rw [m₃₁, w32_write_self, U₃₀.gpr, m₂₉, m₇, Nat.zero_add, Mem.readW_writeW_self32]
    by_cases e : u2 = d
    · rw [ite_eq_left e, ite_eq_left e, show BitVec.ofNat 32 (2 ^ 32 - 1) = BitVec.allOnes 32 from rfl,
        BitVec.or_allOnes]; rfl
    · rw [ite_eq_right e, ite_eq_right e, show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.or_zero, bx₂₉, hu,
        ite_eq_right e]
  · rw [m₃₁]
    exact ((writeW32_outside _ base _ (d := (oMask h)) (by simp only [oMask]; omega_using [hb, nw])).mono (by omega_using [])
      (by simp only [oMask]; omega_using [])).trans
      ((writeW32_outside _ base _ (d := (oQ h)) (by simp only [oQ]; omega_using [hb, nw])).mono (by simp only [oMask, oQ]; omega_using [])
        (by simp only [oMask, oQ]; omega_using []))
  · rw [m₃₁, w32_write_ne (size := bytes) nw (by simp only [oQ]; omega_using [hb]) (by simp only [oSteps]; omega_using [hb])
      (by simp only [oQ, oSteps]; omega_using []), w32_write_ne (size := bytes) nw (by simp only [oMask]; omega_using [hb])
      (by simp only [oSteps]; omega_using [hb]) (by simp only [oMask, oSteps]; omega_using [])]

/-- `t` in `eax`, `ebp`, `esi`. -/
abbrev rem3E (s : State) : Nat := (s.gpr .eax).toNat * 2 ^ 64 + (s.gpr .ebp).toNat * 2 ^ 32 + (s.gpr .esi).toNat

/-- `quot3`: `q̂` (`h + 20`) into `ecx`, and `t = U - q̂ D` over three words, with
its borrow `b`, for `U = (u₂, u₁, u₀)` (`h + 28`, `ebp`, `h + 24`) and `D = (d, d₁)`
(`h + 4`, `h + 32`). -/
theorem quot3E_ok {h : Nat} {s : State} {base : Addr} {bytes : Nat} (ws : Ws s base bytes) (di : PtrAt s base .edi 0)
    (hb : h + 36 ≤ bytes) :
    WP isa (.block (quot3E h)) s fun t => (t.gpr .ecx).toNat = w32 s.mem base (oQ h) ∧
      (∃ b < 2, rem3E t + w32 s.mem base (oQ h) * (w32 s.mem base (oD h) * 2 ^ 32 + w32 s.mem base (oD1 h)) =
        w32 s.mem base (oU2 h) * 2 ^ 64 + (s.gpr .ebp).toNat * 2 ^ 32 + w32 s.mem base (oU0 h) + 2 ^ 96 * b) ∧
      t.mem = s.mem ∧ Keeps k6 s t := by
  refine WP.mono (WP.keeps k6 (Q := fun t => (t.gpr .ecx).toNat = w32 s.mem base (oQ h) ∧
      (∃ b < 2, rem3E t + w32 s.mem base (oQ h) * (w32 s.mem base (oD h) * 2 ^ 32 + w32 s.mem base (oD1 h)) =
        w32 s.mem base (oU2 h) * 2 ^ 64 + (s.gpr .ebp).toNat * 2 ^ 32 + w32 s.mem base (oU0 h) + 2 ^ 96 * b) ∧
      t.mem = s.mem) ?_ rfl) fun t ⟨h, k⟩ => ⟨h.1, h.2.1, h.2.2, k⟩
  obtain ⟨hdi, aQ, rQ⟩ := hdr_read (o := (oQ h)) ws di (by simp only [oQ]; omega_using [hb])
  obtain ⟨-, aD, rD⟩ := hdr_read (o := (oD h)) ws di (by simp only [oD]; omega_using [hb])
  obtain ⟨-, aD1, rD1⟩ := hdr_read (o := (oD1 h)) ws di (by simp only [oD1]; omega_using [hb])
  obtain ⟨-, aU0, rU0⟩ := hdr_read (o := (oU0 h)) ws di (by simp only [oU0]; omega_using [hb])
  obtain ⟨-, aU2, rU2⟩ := hdr_read (o := (oU2 h)) ws di (by simp only [oU2]; omega_using [hb])
  dsimp only [rem3E]
  xrun [quot3E, hd, execMul, hdi, aQ, rQ, aD, rD, aD1, rD1, aU0, rU0, aU2, rU2]
  simp only [Nat.zero_add]
  refine ⟨trivial, ?_⟩
  dsimp only [w32]
  generalize s.mem.readW (off base (oU2 h)) 32 = u2
  generalize s.mem.readW (off base (oU0 h)) 32 = u0
  generalize s.gpr .ebp = u1
  generalize s.mem.readW (off base (oD h)) 32 = d1
  generalize s.mem.readW (off base (oD1 h)) 32 = d0
  generalize s.mem.readW (off base (oQ h)) 32 = q
  obtain m1 := (mul_words d1 q).1; have l1 := (mul_words d1 q).2
  obtain m0 := (mul_words d0 q).1
  obtain eq : q.toNat * (d1.toNat * 2 ^ 32 + d0.toNat) = d1.toNat * q.toNat * 2 ^ 32 + d0.toNat * q.toNat := by
    rw [Nat.mul_comm, Nat.add_mul, Nat.mul_right_comm]
  rw [eq]
  generalize d1.toNat * q.toNat = p1 at *
  generalize d0.toNat * q.toNat = p0 at *
  generalize BitVec.ofNat 32 (p1 / 2 ^ 32) = H1 at *
  generalize BitVec.ofNat 32 p1 = P1 at *
  generalize BitVec.ofNat 32 (p0 / 2 ^ 32) = H0 at *
  generalize BitVec.ofNat 32 p0 = P0 at *
  obtain hH0 := H0.isLt; have hH1 := H1.isLt; have hP1 := P1.isLt
  obtain a1 := adc32_toNat H1 0 (decide (2 ^ 32 ≤ P1.toNat + H0.toNat))
  obtain a0 := add32_toNat P1 H0
  rw [show (0 : BitVec 32).toNat = 0 from rfl] at a1
  obtain s0 := sbb32_toNat u0 P0 false
  obtain s1 := sbb32_toNat u1 (P1 + H0) (decide (u0.toNat < P0.toNat))
  obtain s2 := sbb32_toNat u2 (H1 + 0 + (BitVec.ofBool (decide (2 ^ 32 ≤ P1.toNat + H0.toNat))).setWidth 32)
    (decide (u1.toNat < (P1 + H0).toNat + (decide (u0.toNat < P0.toNat)).toNat))
  simp only [Bool.toNat_false, Nat.add_zero, show (BitVec.ofBool false).setWidth 32 = 0#32 from rfl,
    BitVec.sub_zero] at s0
  generalize decide (u0.toNat < P0.toNat) = c0 at *
  generalize decide (2 ^ 32 ≤ P1.toNat + H0.toNat) = c1 at *
  generalize decide (u1.toNat < (P1 + H0).toNat + c0.toNat) = c2 at *
  generalize decide (u2.toNat < _ + c2.toNat) = c3 at s2
  generalize (u2 - _ - (BitVec.ofBool c2).setWidth 32) = R2 at *
  generalize (u1 - (P1 + H0) - (BitVec.ofBool c0).setWidth 32) = R1 at *
  generalize (u0 - P0) = R0 at *
  generalize (H1 + 0 + (BitVec.ofBool c1).setWidth 32) = RDX at *
  generalize (P1 + H0) = RAX at *
  have := Bool.toNat_le c1
  exact ⟨c3.toNat, Bool.toNat_lt _, by omega_using [l1, m1, m0, s0, a1, s2, a0, s1]⟩

/-- `fix3`: if `t` (`rem3`) is negative, `q̂ := q̂ - 1` (`ecx`) and `t := t + D`,
with its carry `c`, for `D = (d, d₁)` (`h + 4`, `h + 32`). -/
theorem fix3E_ok {h : Nat} {s : State} {base : Addr} {bytes : Nat} (ws : Ws s base bytes) (di : PtrAt s base .edi 0)
    (hb : h + 36 ≤ bytes) :
    WP isa (.block (fix3E h)) s fun t =>
      (∀ n, (s.gpr .ecx).toNat = n + (if 2 ^ 96 / 2 ≤ rem3E s then 1 else 0) → (t.gpr .ecx).toNat = n) ∧
      (∃ c < 2, rem3E t + 2 ^ 96 * c = rem3E s + if 2 ^ 96 / 2 ≤ rem3E s then (w32 s.mem base (oD h) * 2 ^ 32 + w32 s.mem base (oD1 h)) else 0) ∧
      t.mem = s.mem ∧ Keeps k6 s t := by
  refine WP.mono (WP.keeps k6 (Q := fun t =>
      (∀ n, (s.gpr .ecx).toNat = n + (if 2 ^ 96 / 2 ≤ rem3E s then 1 else 0) → (t.gpr .ecx).toNat = n) ∧
      (∃ c < 2, rem3E t + 2 ^ 96 * c = rem3E s + if 2 ^ 96 / 2 ≤ rem3E s then (w32 s.mem base (oD h) * 2 ^ 32 + w32 s.mem base (oD1 h)) else 0) ∧
      t.mem = s.mem) ?_ rfl) fun t ⟨h, k⟩ => ⟨h.1, h.2.1, h.2.2, k⟩
  obtain ⟨hdi, aD, rD⟩ := hdr_read (o := (oD h)) ws di (by simp only [oD]; omega_using [hb])
  obtain ⟨-, aD1, rD1⟩ := hdr_read (o := (oD1 h)) ws di (by simp only [oD1]; omega_using [hb])
  dsimp only [rem3E]
  xrun [fix3E, hd, hdi, aD, rD, aD1, rD1]
  simp only [Nat.zero_add]
  dsimp only [w32]
  generalize s.mem.readW (off base (oD h)) 32 = d1
  generalize s.mem.readW (off base (oD1 h)) 32 = d0
  generalize s.gpr .ecx = q
  obtain l0 := (s.gpr .esi).isLt; have l1 := (s.gpr .ebp).isLt; have l2 := (s.gpr .eax).isLt; have lq := q.isLt
  by_cases hn : 2 ^ 32 ≤ (s.gpr .eax).toNat + (s.gpr .eax).toNat
  · have hc : 2 ^ 96 / 2 ≤ (s.gpr .eax).toNat * 2 ^ 64 + (s.gpr .ebp).toNat * 2 ^ 32 + (s.gpr .esi).toNat := by omega_using [hn]
    simp only [hc, ↓reduceIte, hn, decide_true]
    rw [show (0#32 - BitVec.setWidth 32 (BitVec.ofBool true)) = BitVec.allOnes 32 by decide,
      BitVec.allOnes_and, BitVec.allOnes_and]
    obtain e1 := add32_toNat (s.gpr .esi) d0
    generalize decide (2 ^ 32 ≤ (s.gpr .esi).toNat + d0.toNat) = c1 at *
    obtain e2 := adc32_toNat (s.gpr .ebp) d1 c1
    generalize decide (2 ^ 32 ≤ (s.gpr .ebp).toNat + d1.toNat + c1.toNat) = c2 at *
    obtain e3 := adc32_toNat (s.gpr .eax) 0 c2
    rw [show (0 : BitVec 32).toNat = 0 from rfl] at e3
    refine ⟨fun n hq => ?_, _, Bool.toNat_lt (decide (2 ^ 32 ≤ (s.gpr .eax).toNat + 0 + c2.toNat)), ?_⟩
    · rw [BitVec.toNat_add, BitVec.toNat_allOnes]; omega_using [hq]
    · omega_using [e1, e2, e3]
  · have hc : ¬ 2 ^ 96 / 2 ≤ (s.gpr .eax).toNat * 2 ^ 64 + (s.gpr .ebp).toNat * 2 ^ 32 + (s.gpr .esi).toNat := by
      omega_using [hn]
    simp only [hc, ↓reduceIte, hn, decide_false]
    rw [show (0#32 - BitVec.setWidth 32 (BitVec.ofBool false)) = 0#32 by decide, BitVec.zero_and, BitVec.zero_and]
    obtain e1 := add32_toNat (s.gpr .esi) 0#32
    generalize decide (2 ^ 32 ≤ (s.gpr .esi).toNat + (0#32).toNat) = c1 at *
    obtain e2 := adc32_toNat (s.gpr .ebp) 0#32 c1
    generalize decide (2 ^ 32 ≤ (s.gpr .ebp).toNat + (0#32).toNat + c1.toNat) = c2 at *
    obtain e3 := adc32_toNat (s.gpr .eax) 0 c2
    rw [show (0#32 : BitVec 32).toNat = 0 from rfl] at e1 e2
    rw [show (0 : BitVec 32).toNat = 0 from rfl] at e3
    refine ⟨fun n hq => ?_, _, Bool.toNat_lt (decide (2 ^ 32 ≤ (s.gpr .eax).toNat + 0 + c2.toNat)), ?_⟩
    · rw [BitVec.add_zero]; omega_using [hq]
    · omega_using [e1, e2, e3]

theorem rem3E_lt (t : State) : rem3E t < 2 ^ 96 := by
  have := (t.gpr .eax).isLt; have := (t.gpr .ebp).isLt; have := (t.gpr .esi).isLt; dsimp only [rem3E]; omega_using []

/-- `refine3`: `q̂` at `h + 20`, `Q ≤ q̂ ≤ Q + 2`, refined to `Q = min(⌊U / D⌋, 2^32 - 1)`,
for `U = (u₂, u₁, u₀)` (`h + 28`, `ebp`, `h + 24`) and `D = (d, d₁)` (`h + 4`, `h + 32`), `U < (2^32 + 1) D`. -/
theorem refine3E_ok {h : Nat} {s : State} {base : Addr} {bytes : Nat} (ws : Ws s base bytes) (di : PtrAt s base .edi 0)
    (hb : h + 36 ≤ bytes) {U D : Nat}
    (hU : U = w32 s.mem base (oU2 h) * 2 ^ 64 + (s.gpr .ebp).toNat * 2 ^ 32 + w32 s.mem base (oU0 h))
    (hD : D = w32 s.mem base (oD h) * 2 ^ 32 + w32 s.mem base (oD1 h)) (hD0 : 0 < D) (hUD : U < (2 ^ 32 + 1) * D)
    (hge : min (U / D) (2 ^ 32 - 1) ≤ w32 s.mem base (oQ h)) (hle : w32 s.mem base (oQ h) ≤ min (U / D) (2 ^ 32 - 1) + 2) :
    WP isa (.block (refine3E h)) s fun t =>
      t.mem = s.mem.writeW (off base (oQ h)) (BitVec.ofNat 32 (min (U / D) (2 ^ 32 - 1))) ∧ Keeps k6 s t := by
  obtain pt : ∀ {t : State} {rs : List Reg}, .edi ∉ rs → Keeps rs s t → PtrAt t base .edi 0 := fun hr K => by
    rw [PtrAt, K.1 _ hr]; exact di
  obtain bQ : 0 + (oQ h) < bytes := by simp only [oQ]; omega_using [hb]
  obtain bQ' : 0 + (oQ h) + 4 ≤ bytes := by simp only [oQ]; omega_using [hb]
  simp only [refine3E, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (quot3E_ok ws di hb) fun t₁ ⟨hq₁, ⟨b, hb', h1⟩, hm₁, K₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (fix3E_ok (ws.of_keeps K₁) (pt (by decide) K₁) hb) fun t₂ ⟨hq₂, ⟨c, hc, h2⟩, hm₂, K₂⟩ => ?_
  rw [WP.block_append_iff]
  obtain K₁₂ := K₁.trans K₂
  refine WP.mono (fix3E_ok (ws.of_keeps K₁₂) (pt (by decide) K₁₂) hb) fun t₃ ⟨hq₃, _, hm₃, K₃⟩ => ?_
  obtain K₁₃ := K₁₂.trans K₃
  refine wp_storeS (ea_ptr (ws.of_keeps K₁₃) (pt (by decide) K₁₃) (d := (oQ h)) bQ)
    (ws_write (ws.of_keeps K₁₃) bQ') fun t₄ M₄ => WP.block_nil ⟨?_, (K₁₃.trans (M₄.keeps _)).mono (by decide)⟩
  rw [← hU, ← hD] at h1
  rw [hm₁, ← hD] at h2
  obtain hDW : 4 * D < 2 ^ 96 / 2 := hD ▸ two_words_lt (s.mem.readW _ 32).isLt (s.mem.readW _ 32).isLt
  obtain hT1 := rem3E_lt t₁
  obtain hT2 := rem3E_lt t₂
  obtain hv := VG.Proof.Bignum.WordStep32.quot3_val (W := 2 ^ 96) (T1 := rem3E t₁) (T2 := rem3E t₂) hD0 hDW hUD hge hle
    (by dsimp only [w32]; exact BitVec.isLt _) hT1 hb' h1 hT2 hc h2
  obtain e3 := hq₃ (min (U / D) (2 ^ 32 - 1)) (hq₂ (min (U / D) (2 ^ 32 - 1) + if 2 ^ 96 / 2 ≤ rem3E t₂ then 1 else 0)
    (by rw [hq₁, hv, Nat.add_right_comm]))
  obtain hQ : min (U / D) (2 ^ 32 - 1) < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
  rw [M₄.mem, hm₃, hm₂, hm₁, Nat.zero_add,
    show t₃.gpr .ecx = BitVec.ofNat 32 (min (U / D) (2 ^ 32 - 1)) from
      BitVec.eq_of_toNat_eq (by rw [e3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hQ])]

/-- A word of `addBack`, with `ebx` at `Mᵢ` (`a`), `ebp` at `tᵢ` (`tt`), the
mask `m` in `ecx` and the carry `c` in `esi`. -/
theorem addBodyE_ok {t : State} {base : Addr} {bytes a tt : Nat} {m c : Bool} (ws : Ws t base bytes)
    (pb : PtrAt t base .ebx a) (pp : PtrAt t base .ebp tt) (ha : a + 4 ≤ bytes) (ht : tt + 4 ≤ bytes)
    (hcx : t.gpr .ecx = bmask m) (hsi : t.gpr .esi = bmask c) :
    WP isa (.block addBodyE) t fun t' => ∃ c' : Bool, t'.gpr .esi = bmask c' ∧
      w32 t'.mem base tt + 2 ^ 32 * c'.toNat = (if m then w32 t.mem base a else 0) + w32 t.mem base tt + c.toNat ∧
      t'.mem = t.mem.writeW (off base tt) (BitVec.ofNat 32 (w32 t'.mem base tt)) ∧
      PtrAt t' base .ebx (a + 4) ∧ PtrAt t' base .ebp (tt + 4) ∧ t'.gpr .edi = t.gpr .edi - 4 ∧
      t'.zf = some (t.gpr .edi - 4 == 0) ∧ Keeps [.eax, .ebx, .esi, .ebp, .edi] t t' := by
  have nw := ws.nowrap
  simp only [addBodyE]
  refine wp_movS (readSrc_ptr ws pb (d := 0) (by omega_using [ha])) fun t₁ U₁ _ => wp_logicS (Or.inl rfl) rfl fun t₂ U₂ => ?_
  refine wp_addS rfl fun t₃ U₃ c₃ => ?_
  obtain ws₃ := ws.of_wr (U₃.wr.trans (U₂.wr.trans U₁.wr))
  obtain pp₃ : PtrAt t₃ base .ebp tt := by
    rw [PtrAt, U₃.other _ (by decide), U₂.other _ (by decide), U₁.other _ (by decide)]; exact pp
  obtain si₂ : t₂.gpr .esi = bmask c := by rw [U₂.other _ (by decide), U₁.other _ (by decide), hsi]
  refine wp_adcS (readSrc_ptr ws₃ pp₃ (d := 0) (by omega_using [ht])) (by rw [c₃, si₂, bmask_add]) fun t₄ U₄ c₄ => ?_
  obtain ws₄ := ws₃.of_wr U₄.wr
  obtain pp₄ : PtrAt t₄ base .ebp tt := by rw [PtrAt, U₄.other _ (by decide)]; exact pp₃
  refine wp_storeS (ea_ptr ws₄ pp₄ (d := 0) (by omega_using [ht])) (ws_write ws₄ (by omega_using [ht])) fun t₅ M₅ => ?_
  refine wp_sbbS rfl (by rw [M₅.cf]; exact c₄) fun t₆ U₆ _ => ?_
  refine wp_addS rfl fun t₇ U₇ _ => wp_addS rfl fun t₈ U₈ _ => wp_subZ rfl fun t₉ U₉ z₉ => WP.block_nil ?_
  obtain hA : (t₂.gpr .eax).toNat = if m then w32 t.mem base a else 0 := by
    rw [U₂.gpr, ite_eq_left rfl, U₁.gpr, U₁.other _ (by decide), hcx, and_bmask,
      Nat.add_zero]
  obtain m₃ : t₃.mem = t.mem := by rw [U₃.mem, U₂.mem, U₁.mem]
  obtain hv : (t₄.gpr .eax).toNat = ((if m then w32 t.mem base a else 0) + w32 t.mem base tt + c.toNat) % 2 ^ 32 := by
    rw [U₄.gpr, add3_toNat, U₃.other _ (by decide), hA, m₃, Nat.add_zero]
  obtain hm : t₉.mem = t.mem.writeW (off base tt) (t₄.gpr .eax) := by
    rw [U₉.mem, U₈.mem, U₇.mem, U₆.mem, M₅.mem, U₄.mem, m₃, Nat.add_zero]
  obtain hw : w32 t₉.mem base tt = (t₄.gpr .eax).toNat := by rw [hm, w32_write_self]
  obtain hA' : (if m then w32 t.mem base a else 0) < 2 ^ 32 := by
    split
    · exact (t.mem.readW _ 32).isLt
    · omega_using []
  obtain ht' : w32 t.mem base tt < 2 ^ 32 := (t.mem.readW _ 32).isLt
  obtain hc : c.toNat < 2 := by cases c <;> decide
  refine ⟨decide (2 ^ 32 ≤ (t₂.gpr .eax).toNat + (t.mem.readW (off base (tt + 0)) 32).toNat + c.toNat), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [U₉.other _ (by decide), U₈.other _ (by decide), U₇.other _ (by decide), U₆.gpr, M₅.gpr, sbb_bmask]
    congr 2; rw [U₃.other _ (by decide), m₃]
  · rw [hw, hv, hA]
    simp only [Nat.add_zero]
    change _ = (if m then w32 t.mem base a else 0) + w32 t.mem base tt + c.toNat
    cases h : decide (2 ^ 32 ≤ (if m then w32 t.mem base a else 0) + w32 t.mem base tt + c.toNat) <;>
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h <;> simp only [Bool.toNat_false, Bool.toNat_true] <;>
      omega_arith
  · rw [hw, BitVec.ofNat_toNat, BitVec.setWidth_eq, hm]
  · have pb₆ : PtrAt t₆ base .ebx a := by
      rw [PtrAt, U₆.other _ (by decide), M₅.gpr, U₄.other _ (by decide), U₃.other _ (by decide),
        U₂.other _ (by decide), U₁.other _ (by decide)]; exact pb
    rw [PtrAt, U₉.other _ (by decide), U₈.other _ (by decide), U₇.gpr, ptr_add pb₆]; rfl
  · have pp₆ : PtrAt t₆ base .ebp tt := by rw [PtrAt, U₆.other _ (by decide), M₅.gpr]; exact pp₄
    rw [PtrAt, U₉.other _ (by decide), U₈.gpr, U₇.other _ (by decide), ptr_add pp₆]; rfl
  · rw [U₉.gpr, U₈.other _ (by decide), U₇.other _ (by decide), U₆.other _ (by decide), M₅.gpr,
      U₄.other _ (by decide), U₃.other _ (by decide), U₂.other _ (by decide), U₁.other _ (by decide)]
  · rw [z₉, U₈.other _ (by decide), U₇.other _ (by decide), U₆.other _ (by decide), M₅.gpr,
      U₄.other _ (by decide), U₃.other _ (by decide), U₂.other _ (by decide), U₁.other _ (by decide)]
  · exact ((((U₁.keeps.mono (by decide)).trans (U₂.keeps.mono (by decide))).trans
      ((U₃.keeps.mono (by decide)).trans (U₄.keeps.mono (by decide)))).trans
      (((M₅.keeps _).trans (U₆.keeps.mono (by decide))).trans
      ((U₇.keeps.mono (by decide)).trans (U₈.keeps.mono (by decide))))).trans (U₉.keeps.mono (by decide))

/-- A word of `mulSub`, with `ebx` at `Mᵢ` (`a`), `esi` at `x[i - 1]` (`xx`),
`ebp` at `t[i]` (`tt`), holding the carry, and `q̂` in `ecx`. -/
theorem subBodyE_ok {t : State} {base : Addr} {bytes a xx tt : Nat} (ws : Ws t base bytes)
    (pb : PtrAt t base .ebx a) (ps : PtrAt t base .esi xx) (pp : PtrAt t base .ebp tt)
    (ha : a + 4 ≤ bytes) (hx : xx + 4 ≤ bytes) (ht : tt + 8 ≤ bytes) (hxt : xx + 4 ≤ tt ∨ tt + 8 ≤ xx) :
    WP isa (.block subBodyE) t fun t' =>
      w32 t'.mem base tt + (t.gpr .ecx).toNat * w32 t.mem base a + w32 t.mem base tt =
        w32 t.mem base xx + 2 ^ 32 * w32 t'.mem base (tt + 4) ∧
      Outside base tt 8 t.mem t'.mem ∧ PtrAt t' base .ebx (a + 4) ∧ PtrAt t' base .esi (xx + 4) ∧
      PtrAt t' base .ebp (tt + 4) ∧ t'.gpr .edi = t.gpr .edi - 4 ∧ t'.zf = some (t.gpr .edi - 4 == 0) ∧
      Keeps [.eax, .ebx, .edx, .esi, .ebp, .edi] t t' := by
  have nw := ws.nowrap
  simp only [subBodyE]
  refine wp_movS (readSrc_ptr ws pb (d := 0) (by omega_using [ha])) fun t₁ U₁ _ => wp_mul fun t₂ U₂ => ?_
  obtain ws₂ := ws.of_wr (U₂.wr.trans U₁.wr)
  obtain pp₂ : PtrAt t₂ base .ebp tt := by rw [PtrAt, U₂.other _ (by decide) (by decide), U₁.other _ (by decide)]; exact pp
  refine wp_addS (readSrc_ptr ws₂ pp₂ (d := 0) (by omega_using [ht])) fun t₃ U₃ c₃ => wp_adcS rfl c₃ fun t₄ U₄ _ => ?_
  obtain ws₄ := ws₂.of_wr (U₄.wr.trans U₃.wr)
  obtain pp₄ : PtrAt t₄ base .ebp tt := by rw [PtrAt, U₄.other _ (by decide), U₃.other _ (by decide)]; exact pp₂
  refine wp_storeS (ea_ptr ws₄ pp₄ (d := 4) (by omega_using [ht])) (ws_write ws₄ (by omega_using [ht])) fun t₅ M₅ => ?_
  obtain ws₅ := ws₄.of_wr M₅.wr
  obtain ps₅ : PtrAt t₅ base .esi xx := by
    rw [PtrAt, M₅.gpr, U₄.other _ (by decide), U₃.other _ (by decide), U₂.other _ (by decide) (by decide),
      U₁.other _ (by decide)]; exact ps
  refine wp_movS (readSrc_ptr ws₅ ps₅ (d := 0) (by omega_using [hx])) fun t₆ U₆ _ => wp_subS rfl fun t₇ U₇ c₇ => ?_
  obtain ws₇ := ws₅.of_wr (U₇.wr.trans U₆.wr)
  obtain pp₇ : PtrAt t₇ base .ebp tt := by rw [PtrAt, U₇.other _ (by decide), U₆.other _ (by decide), M₅.gpr]; exact pp₄
  refine wp_storeS (ea_ptr ws₇ pp₇ (d := 0) (by omega_using [ht])) (ws_write ws₇ (by omega_using [ht])) fun t₈ M₈ => ?_
  obtain ws₈ := ws₇.of_wr M₈.wr
  obtain pp₈ : PtrAt t₈ base .ebp tt := by rw [PtrAt, M₈.gpr]; exact pp₇
  refine wp_sbbS rfl (by rw [M₈.cf]; exact c₇) fun t₉ U₉ _ => ?_
  obtain ws₉ := ws₈.of_wr U₉.wr
  obtain pp₉ : PtrAt t₉ base .ebp tt := by rw [PtrAt, U₉.other _ (by decide)]; exact pp₈
  refine wp_movS (readSrc_ptr ws₉ pp₉ (d := 4) (by omega_using [ht])) fun t₁₀ U₁₀ _ => wp_subS rfl fun t₁₁ U₁₁ _ => ?_
  obtain ws₁₁ := ws₉.of_wr (U₁₁.wr.trans U₁₀.wr)
  obtain pp₁₁ : PtrAt t₁₁ base .ebp tt := by rw [PtrAt, U₁₁.other _ (by decide), U₁₀.other _ (by decide)]; exact pp₉
  refine wp_storeS (ea_ptr ws₁₁ pp₁₁ (d := 4) (by omega_using [ht])) (ws_write ws₁₁ (by omega_using [ht])) fun t₁₂ M₁₂ => ?_
  refine wp_addS rfl fun t₁₃ U₁₃ _ => wp_addS rfl fun t₁₄ U₁₄ _ => wp_addS rfl fun t₁₅ U₁₅ _ => ?_
  refine wp_subZ rfl fun t₁₆ U₁₆ z₁₆ => WP.block_nil ?_
  -- The words read.
  obtain hA : (t₁.gpr .eax).toNat = w32 t.mem base a := by rw [U₁.gpr, Nat.add_zero]
  obtain hq : t₁.gpr .ecx = t.gpr .ecx := U₁.other _ (by decide)
  obtain m₄ : t₄.mem = t.mem := by rw [U₄.mem, U₃.mem, U₂.mem, U₁.mem]
  obtain lo₃ : (t₃.gpr .eax).toNat = (w32 t.mem base a * (t.gpr .ecx).toNat + w32 t.mem base tt) % 2 ^ 32 := by
    rw [U₃.gpr, BitVec.toNat_add, U₂.eax, hA, hq, BitVec.toNat_ofNat, U₂.mem, U₁.mem, Nat.add_zero]
    simp only [w32] at *; omega_using []
  obtain hi₄ : (t₄.gpr .edx).toNat = (w32 t.mem base a * (t.gpr .ecx).toNat + w32 t.mem base tt) / 2 ^ 32 := by
    rw [U₄.gpr, add3_toNat, U₃.other .edx (by decide), U₂.edx, U₂.eax, hA, hq, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, U₂.mem, U₁.mem, Nat.add_zero]
    obtain hb := (mul_words (t.mem.readW (off base a) 32) (t.gpr .ecx)).2
    obtain hc : w32 t.mem base tt < 2 ^ 32 := (t.mem.readW (off base tt) 32).isLt
    change (w32 t.mem base a * (t.gpr .ecx).toNat / 2 ^ 32 % 2 ^ 32 + 0 +
      (decide (2 ^ 32 ≤ w32 t.mem base a * (t.gpr .ecx).toNat % 2 ^ 32 + w32 t.mem base tt)).toNat) % 2 ^ 32 = _
    generalize w32 t.mem base a * (t.gpr .ecx).toNat = P at *
    cases h : decide (2 ^ 32 ≤ P % 2 ^ 32 + w32 t.mem base tt) <;>
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h <;> simp only [Bool.toNat_false, Bool.toNat_true] <;>
      omega_arith
  obtain m₅ : t₅.mem = t.mem.writeW (off base (tt + 4)) (t₄.gpr .edx) := by rw [M₅.mem, m₄]
  obtain hX : (t₆.gpr .edx).toNat = w32 t.mem base xx := by
    rw [U₆.gpr, Nat.add_zero, m₅]
    exact w32_write_ne (size := bytes) nw (by omega_using [ht]) (by omega_using [hx]) (by omega_using [hxt]) _
  obtain ax₆ : t₆.gpr .eax = t₃.gpr .eax := by rw [U₆.other _ (by decide), M₅.gpr, U₄.other _ (by decide)]
  obtain m₈ : t₈.mem = t₅.mem.writeW (off base tt) (t₇.gpr .edx) := by rw [M₈.mem, U₇.mem, U₆.mem, Nat.add_zero]
  obtain hi₁₀ : t₁₀.gpr .edx = t₄.gpr .edx := by
    rw [U₁₀.gpr, U₉.mem, m₈]
    apply BitVec.eq_of_toNat_eq
    change w32 _ base (tt + 4) = _
    rw [w32_write_ne (size := bytes) nw (by omega_using [ht]) (by omega_using [ht]) (by omega_using []), m₅, w32_write_self]
  obtain b₁₀ : (t₁₀.gpr .eax).toNat = if (t₆.gpr .edx).toNat < (t₆.gpr .eax).toNat then 2 ^ 32 - 1 else 0 := by
    rw [U₁₀.other _ (by decide), U₉.gpr, sbb_self]
    by_cases e : (t₆.gpr .edx).toNat < (t₆.gpr .eax).toNat
    · rw [ite_eq_left (by simp only [decide_eq_true_eq]; exact e), ite_eq_left e]
    · rw [ite_eq_right (by simp only [decide_eq_true_eq]; exact e), ite_eq_right e]
  rw [ax₆, lo₃, hX] at b₁₀
  obtain hc : w32 t.mem base tt < 2 ^ 32 := (t.mem.readW (off base tt) 32).isLt
  obtain hxl : w32 t.mem base xx < 2 ^ 32 := (t.mem.readW (off base xx) 32).isLt
  obtain fits := carry_fits (t.mem.readW (off base a) 32).isLt (t.gpr .ecx).isLt hc hxl
  obtain c₁₁ : (t₁₁.gpr .edx).toNat = (w32 t.mem base a * (t.gpr .ecx).toNat + w32 t.mem base tt) / 2 ^ 32 +
      (if w32 t.mem base xx < (w32 t.mem base a * (t.gpr .ecx).toNat + w32 t.mem base tt) % 2 ^ 32 then 1 else 0) := by
    rw [U₁₁.gpr, BitVec.toNat_sub, b₁₀, hi₁₀, hi₄]
    by_cases e : w32 t.mem base xx < (w32 t.mem base a * (t.gpr .ecx).toNat + w32 t.mem base tt) % 2 ^ 32
    · simp only [e, ↓reduceIte] at fits ⊢; simp only [w32] at *; omega_using [fits]
    · simp only [e, ↓reduceIte] at fits ⊢; simp only [w32] at *; omega_using [hi₄]
  obtain lo₇ : (t₇.gpr .edx).toNat = (2 ^ 32 - (w32 t.mem base a * (t.gpr .ecx).toNat + w32 t.mem base tt) % 2 ^ 32 +
      w32 t.mem base xx) % 2 ^ 32 := by
    rw [U₇.gpr, BitVec.toNat_sub, ax₆, lo₃, hX]
  obtain m₁₂ : t₁₆.mem = (t₅.mem.writeW (off base tt) (t₇.gpr .edx)).writeW (off base (tt + 4)) (t₁₁.gpr .edx) := by
    rw [U₁₆.mem, U₁₅.mem, U₁₄.mem, U₁₃.mem, M₁₂.mem, U₁₁.mem, U₁₀.mem, U₉.mem, m₈]
  -- Pointers and the count.
  obtain pb₁₂ : PtrAt t₁₂ base .ebx a := by
    rw [PtrAt, M₁₂.gpr, U₁₁.other _ (by decide), U₁₀.other _ (by decide), U₉.other _ (by decide), M₈.gpr,
      U₇.other _ (by decide), U₆.other _ (by decide), M₅.gpr, U₄.other _ (by decide), U₃.other _ (by decide),
      U₂.other _ (by decide) (by decide), U₁.other _ (by decide)]; exact pb
  obtain ps₁₂ : PtrAt t₁₂ base .esi xx := by
    rw [PtrAt, M₁₂.gpr, U₁₁.other _ (by decide), U₁₀.other _ (by decide), U₉.other _ (by decide), M₈.gpr,
      U₇.other _ (by decide), U₆.other _ (by decide)]; exact ps₅
  obtain pp₁₂ : PtrAt t₁₂ base .ebp tt := by rw [PtrAt, M₁₂.gpr]; exact pp₁₁
  obtain di₁₂ : t₁₂.gpr .edi = t.gpr .edi := by
    rw [M₁₂.gpr, U₁₁.other _ (by decide), U₁₀.other _ (by decide), U₉.other _ (by decide), M₈.gpr,
      U₇.other _ (by decide), U₆.other _ (by decide), M₅.gpr, U₄.other _ (by decide), U₃.other _ (by decide),
      U₂.other _ (by decide) (by decide), U₁.other _ (by decide)]
  obtain K : Keeps [.eax, .ebx, .edx, .esi, .ebp, .edi] t t₁₆ := by
    refine ((((U₁.keeps.mono (by decide)).trans (U₂.keeps.mono (by decide))).trans
      (((U₃.keeps.mono (by decide)).trans (U₄.keeps.mono (by decide))).trans (M₅.keeps _))).trans
      ((((U₆.keeps.mono (by decide)).trans (U₇.keeps.mono (by decide))).trans
      ((M₈.keeps _).trans (U₉.keeps.mono (by decide)))).trans
      (((U₁₀.keeps.mono (by decide)).trans (U₁₁.keeps.mono (by decide))).trans (M₁₂.keeps _)))).trans
      (((U₁₃.keeps.mono (by decide)).trans (U₁₄.keeps.mono (by decide))).trans
      ((U₁₅.keeps.mono (by decide)).trans (U₁₆.keeps.mono (by decide))))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, K⟩
  · rw [m₁₂, w32_write_ne (size := bytes) nw (by omega_using [ht]) (by omega_using [ht]) (by omega_using []), w32_write_self, w32_write_self,
      lo₇, c₁₁, Nat.mul_comm (t.gpr .ecx).toNat, Nat.add_assoc]
    simp only [w32] at *
    generalize (t.mem.readW (off base a) 32).toNat * (t.gpr .ecx).toNat + (t.mem.readW (off base tt) 32).toNat = P at *
    split <;> omega_arith
  · rw [m₁₂, m₅]
    exact (((writeW32_outside _ base _ (d := tt + 4) (by omega_using [ht, nw])).mono (by omega_using []) (by omega_using [])).trans
      ((writeW32_outside _ base _ (d := tt) (by omega_using [ht, nw])).mono (by omega_using []) (by omega_using []))).trans
      ((writeW32_outside _ base _ (d := tt + 4) (by omega_using [ht, nw])).mono (by omega_using []) (by omega_using []))
  · rw [PtrAt, U₁₆.other _ (by decide), U₁₅.other _ (by decide), U₁₄.other _ (by decide), U₁₃.gpr,
      ptr_add pb₁₂]; rfl
  · rw [PtrAt, U₁₆.other _ (by decide), U₁₅.other _ (by decide), U₁₄.gpr, U₁₃.other _ (by decide),
      ptr_add ps₁₂]; rfl
  · rw [PtrAt, U₁₆.other _ (by decide), U₁₅.gpr, U₁₄.other _ (by decide), U₁₃.other _ (by decide),
      ptr_add pp₁₂]; rfl
  · rw [U₁₆.gpr, U₁₅.other _ (by decide), U₁₄.other _ (by decide), U₁₃.other _ (by decide), di₁₂]
  · rw [z₁₆, U₁₅.other _ (by decide), U₁₄.other _ (by decide), U₁₃.other _ (by decide), di₁₂]

end VG.Proof.Bignum.X86.R2Words
