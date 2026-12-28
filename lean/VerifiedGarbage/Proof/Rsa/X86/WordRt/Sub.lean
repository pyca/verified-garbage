module

public import VerifiedGarbage.Proof.Rsa.X86.WordRt.Prep
public import VerifiedGarbage.Proof.Bignum.X86.R2Words.Sub
import VerifiedGarbage.Proof.Rsa.X86.KeyRt.Chain
import VerifiedGarbage.Proof.Bignum.X86.R2Words.Ptr
import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Power
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Bignum.X86.R2Words.Quot
import VerifiedGarbage.Proof.Framework.X86.NoXmm

-- separate module: the word steps' proof is split in a chain of modules, so that a change rebuilds only the modules after it

/-! # `WordModRt` on i686: `t = r 2^32 + u - q̂ m`

`mulSub` over `W' + 1` words, for the digit `u` in the header (`oDig`):
word 0 is `u - lo(q̂ m₀)` (`subHead_ok`, which also puts `q̂` in `xmm7`),
the words up to `W' - 1` `subBody` (`subBodyX_ok`, `subLoop_ok`), and word `W'`
`r[W' - 1] - c` (`subTop_ok`), so that `t + q̂ m = u + r 2^32 + 2^(32 (W' + 1)) b`.
-/

@[expose] public section

namespace VG.Proof.Rsa.X86.WordRt

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Rsa.X86.KeyRt VG.Proof.Mont VG.Proof.Mont.X86
open VG.Proof.Mont.X86.Rt VG.Proof.Bignum.X86
open VG.Proof.Rsa.X86.Keys (Keep arr num S slot)
open VG.Proof.Rsa.X86.KeyRt (RtWs kw arrPtr_ok lenSrc)
open VG.Impl.Rsa.X86.WordModRt (oQ oDig h0)

variable {L : Lay} {B : Addr} {Z len N : Nat}

theorem oQ_val : oQ = 76 := rfl
theorem oDig_val : oDig = 92 := rfl

/-- `subHead` from `mul edx`, with `ebx` at `m₀` (`a`), `eax = m₀`, `q̂` in `edx`, `ecx` at `t₀`
(`tt`) and the digit `u` at `oDig`: `t₀ + q̂ m₀ = u + 2^32 c` for the carry `c` in `t₁`; then
`ebx` and `ecx` a word on and `edi = 4 (W' - 1)`. -/
theorem subHeadR_ok {t : State} {is : List Instr} {Q : State → Prop} {bytes ml a' a tt : Nat}
    (ws : Ws t B bytes) (di : PtrAt t B .edi 0) (pb : PtrAt t B .ebx a) (pp : PtrAt t B .ecx tt)
    (hA : (t.gpr .eax).toNat = w32 t.mem B a)
    (ht : tt + 8 ≤ bytes) (hdig : oDig + 4 ≤ tt) (hm : MLen t B bytes ml a') (hl : 1 ≤ a')
    (kk : ∀ t', w32 t'.mem B tt + (t.gpr .edx).toNat * w32 t.mem B a =
        w32 t.mem B oDig + 2 ^ 32 * w32 t'.mem B (tt + 4) →
      Outside B tt 8 t.mem t'.mem → PtrAt t' B .ebx (a + 4) → PtrAt t' B .ecx (tt + 4) →
      t'.gpr .edi = BitVec.ofNat 32 (4 * wq a' - 4) → Keeps [.eax, .ebx, .ecx, .edx, .edi] t t' →
      WP isa (.block is) t' Q) :
    WP isa (.block ((VG.Impl.Rsa.X86.WordModRt.subHead ml).drop 3 ++ is)) t Q := by
  have nw := ws.nowrap
  simp only [VG.Impl.Rsa.X86.WordModRt.subHead, List.drop_succ_cons, List.drop_zero, List.append_assoc, List.cons_append]
  refine wp_mul fun t₂ U₂ => ?_
  obtain ws₂ := ws.of_wr U₂.wr
  obtain pp₂ : PtrAt t₂ B .ecx tt := by rw [PtrAt, U₂.other _ (by decide) (by decide)]; exact pp
  obtain di₂ : PtrAt t₂ B .edi 0 := by rw [PtrAt, U₂.other _ (by decide) (by decide)]; exact di
  refine wp_storeS (ea_ptr ws₂ pp₂ (d := 4) (by omega_using [ht])) (ws_write ws₂ (by omega_using [ht])) fun t₃ M₃ => ?_
  obtain ws₃ := ws₂.of_wr M₃.wr
  obtain di₃ : PtrAt t₃ B .edi 0 := by rw [PtrAt, M₃.gpr]; exact di₂
  obtain rdig := readSrc_ptr ws₃ di₃ (d := oDig) (by rw [oDig_val] at hdig ⊢; omega_using [ht, hdig])
  rw [Nat.zero_add] at rdig
  refine wp_movS rdig fun t₄ U₄ _ => wp_subS rfl fun t₅ U₅ c₅ => ?_
  obtain ws₅ := ws₃.of_wr (U₅.wr.trans U₄.wr)
  obtain pp₅ : PtrAt t₅ B .ecx tt := by rw [PtrAt, U₅.other _ (by decide), U₄.other _ (by decide), M₃.gpr]; exact pp₂
  refine wp_storeS (ea_ptr ws₅ pp₅ (d := 0) (by omega_using [ht])) (ws_write ws₅ (by omega_using [ht])) fun t₆ M₆ => ?_
  refine wp_sbbS rfl (by rw [M₆.cf]; exact c₅) fun t₇ U₇ _ => ?_
  obtain ws₇ := ws₅.of_wr (U₇.wr.trans M₆.wr)
  obtain pp₇ : PtrAt t₇ B .ecx tt := by rw [PtrAt, U₇.other _ (by decide), M₆.gpr]; exact pp₅
  refine wp_movS (readSrc_ptr ws₇ pp₇ (d := 4) (by omega_using [ht])) fun t₈ U₈ _ => wp_subS rfl fun t₉ U₉ _ => ?_
  obtain ws₉ := ws₇.of_wr (U₉.wr.trans U₈.wr)
  obtain pp₉ : PtrAt t₉ B .ecx tt := by rw [PtrAt, U₉.other _ (by decide), U₈.other _ (by decide)]; exact pp₇
  refine wp_storeS (ea_ptr ws₉ pp₉ (d := 4) (by omega_using [ht])) (ws_write ws₉ (by omega_using [ht])) fun t₁₀ M₁₀ => ?_
  obtain K₁₀ : Keeps [.eax, .edx] t t₁₀ :=
    ((U₂.keeps.trans (M₃.keeps _)).trans
      (((U₄.keeps.mono (by decide)).trans (U₅.keeps.mono (by decide))).trans (M₆.keeps _))).trans
      (((U₇.keeps.mono (by decide)).trans (U₈.keeps.mono (by decide))).trans
      ((U₉.keeps.mono (by decide)).trans (M₁₀.keeps _)))
  -- The values.
  obtain lo : (t₂.gpr .eax).toNat = w32 t.mem B a * (t.gpr .edx).toNat % 2 ^ 32 := by
    rw [U₂.eax, hA, BitVec.toNat_ofNat]
  obtain hb := (mul_words (t.gpr .eax) (t.gpr .edx)).2
  rw [hA] at hb
  obtain hi : (t₂.gpr .edx).toNat = w32 t.mem B a * (t.gpr .edx).toNat / 2 ^ 32 := by
    rw [U₂.edx, hA, BitVec.toNat_ofNat]; simp only [w32] at *; omega_using [hb]
  obtain m₃ : t₃.mem = t.mem.writeW (off B (tt + 4)) (t₂.gpr .edx) := by rw [M₃.mem, U₂.mem]
  obtain dg : (t₄.gpr .edx).toNat = w32 t.mem B oDig := by
    rw [U₄.gpr, m₃]
    change w32 _ B oDig = _
    rw [w32_write_ne (size := bytes) nw (by omega_using [ht]) (by rw [oDig_val] at hdig ⊢; omega_using [ht, hdig]) (by omega_using [hdig])]
  generalize hu : w32 t.mem B oDig = u at dg
  obtain hu32 : u < 2 ^ 32 := by rw [← hu]; exact (t.mem.readW _ 32).isLt
  obtain b₇ : (t₇.gpr .eax).toNat = if u < w32 t.mem B a * (t.gpr .edx).toNat % 2 ^ 32 then 2 ^ 32 - 1 else 0 := by
    rw [U₇.gpr, VG.Proof.Bignum.X86.R2Words.sbb_self, U₄.other .eax (by decide), M₃.gpr, dg, lo]
    by_cases e : u < w32 t.mem B a * (t.gpr .edx).toNat % 2 ^ 32
    · rw [ite_eq_left (by simp only [decide_eq_true_eq]; exact e), ite_eq_left e]
    · rw [ite_eq_right (by simp only [decide_eq_true_eq]; exact e), ite_eq_right e]
  obtain t₀ : (t₅.gpr .edx).toNat = (2 ^ 32 - w32 t.mem B a * (t.gpr .edx).toNat % 2 ^ 32 + u) % 2 ^ 32 := by
    rw [U₅.gpr, BitVec.toNat_sub, dg, U₄.other .eax (by decide), M₃.gpr, lo]
  obtain m₆ : t₆.mem = t₃.mem.writeW (off B tt) (t₅.gpr .edx) := by rw [M₆.mem, U₅.mem, U₄.mem, Nat.add_zero]
  obtain hi₈ : t₈.gpr .edx = t₂.gpr .edx := by
    rw [U₈.gpr, U₇.mem, m₆]
    apply BitVec.eq_of_toNat_eq
    change w32 _ B (tt + 4) = _
    rw [w32_write_ne (size := bytes) nw (by omega_using [ht]) (by omega_using [ht]) (by omega_using []), m₃, w32_write_self]
  obtain c₉ : (t₉.gpr .edx).toNat = w32 t.mem B a * (t.gpr .edx).toNat / 2 ^ 32 +
      (if u < w32 t.mem B a * (t.gpr .edx).toNat % 2 ^ 32 then 1 else 0) := by
    rw [U₉.gpr, BitVec.toNat_sub, U₈.other .eax (by decide), b₇, hi₈, hi]
    by_cases e : u < w32 t.mem B a * (t.gpr .edx).toNat % 2 ^ 32
    · simp only [e, ↓reduceIte]; simp only [w32] at *; omega_using [hb]
    · simp only [e, ↓reduceIte]; simp only [w32] at *; omega_using [hb]
  obtain m₁₀ : t₁₀.mem = (t₃.mem.writeW (off B tt) (t₅.gpr .edx)).writeW (off B (tt + 4)) (t₉.gpr .edx) := by
    rw [M₁₀.mem, U₉.mem, U₈.mem, U₇.mem, m₆]
  obtain O₁₀ : Outside B tt 8 t.mem t₁₀.mem := by
    rw [m₁₀, m₃]
    exact (((writeW32_outside _ B _ (d := tt + 4) (by omega_using [ht, nw])).mono (by omega_using []) (by omega_using [])).trans
      ((writeW32_outside _ B _ (d := tt) (by omega_using [ht, nw])).mono (by omega_using []) (by omega_using []))).trans
      ((writeW32_outside _ B _ (d := tt + 4) (by omega_using [ht, nw])).mono (by omega_using []) (by omega_using []))
  obtain hm₁₀ := hm.keep K₁₀ (by decide) (O₁₀.mono (by omega_using []) (by omega_using [ht]))
  refine width4_ok hm₁₀ fun u' Ku mu eu => ?_
  refine wp_subS rfl fun u₁ V₁ _ => wp_addS rfl fun u₂ V₂ _ => wp_addS rfl fun u₃ V₃ _ => ?_
  obtain pb₁₀ : PtrAt t₁₀ B .ebx a := by
    rw [PtrAt, K₁₀.1 _ (by decide)]; exact pb
  obtain pp₁₀ : PtrAt t₁₀ B .ecx tt := by rw [PtrAt, M₁₀.gpr]; exact pp₉
  obtain hw : 1 ≤ wq a' := by simp only [wq]; omega_using [hl]
  obtain hw' : 4 * wq a' < 2 ^ 32 := by have := hm.le; simp only [wq]; omega_using [this]
  refine kk u₃ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [V₃.mem, V₂.mem, V₁.mem, mu, m₁₀, w32_write_ne (size := bytes) nw (by omega_using [ht]) (by omega_using [ht]) (by omega_using []),
      w32_write_self, w32_write_self, t₀, c₉, Nat.mul_comm (t.gpr .edx).toNat, hu]
    simp only [w32] at *
    generalize (t.mem.readW (off B a) 32).toNat * (t.gpr .edx).toNat = P at *
    split <;> omega_arith
  · rw [V₃.mem, V₂.mem, V₁.mem, mu]; exact O₁₀
  · rw [PtrAt, V₃.other _ (by decide), V₂.gpr, V₁.other _ (by decide), Ku.1 _ (by decide), ptr_add pb₁₀]; rfl
  · rw [PtrAt, V₃.gpr, V₂.other _ (by decide), V₁.other _ (by decide), Ku.1 _ (by decide), ptr_add pp₁₀]; rfl
  · rw [V₃.other _ (by decide), V₂.other _ (by decide), V₁.gpr, eu]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (4 : BitVec 32).toNat = 4 from rfl]
    omega_using [hw]
  · exact (K₁₀.mono (by decide)).trans ((Ku.mono (by decide)).trans
      (((V₁.keeps.mono (by decide)).trans (V₂.keeps.mono (by decide))).trans (V₃.keeps.mono (by decide))))

/-- Word 0 of `mulSub`, with `ebx` at `m₀` (`a`), `ecx` at `t₀` (`tt`), `q̂` at `oQ` and the
digit `u` at `oDig`: `t₀ + q̂ m₀ = u + 2^32 c` for the carry `c` in `t₁`; then `ebx` and `ecx`
a word on, `edi = 4 (W' - 1)` and `q̂` in `xmm7`. -/
theorem subHead_ok {t : State} {bytes ml a' a tt : Nat}
    (ws : Ws t B bytes) (di : PtrAt t B .edi 0) (pb : PtrAt t B .ebx a) (pp : PtrAt t B .ecx tt)
    (ha : a + 4 ≤ bytes) (ht : tt + 8 ≤ bytes) (hdig : oDig + 4 ≤ tt) (hm : MLen t B bytes ml a') (hl : 1 ≤ a') :
    WP isa (.block (VG.Impl.Rsa.X86.WordModRt.subHead ml)) t fun t' =>
      w32 t'.mem B tt + w32 t.mem B oQ * w32 t.mem B a = w32 t.mem B oDig + 2 ^ 32 * w32 t'.mem B (tt + 4) ∧
      Outside B tt 8 t.mem t'.mem ∧ PtrAt t' B .ebx (a + 4) ∧ PtrAt t' B .ecx (tt + 4) ∧
      t'.gpr .edi = BitVec.ofNat 32 (4 * wq a' - 4) ∧ Keeps [.eax, .ebx, .ecx, .edx, .edi] t t' ∧
      xmmW t' = w32 t.mem B oQ := by
  have nw := ws.nowrap
  rw [← List.take_append_drop 3 (VG.Impl.Rsa.X86.WordModRt.subHead ml), WP.block_append_iff]
  rw [show (VG.Impl.Rsa.X86.WordModRt.subHead ml).take 3 =
    [.mov .eax (.mem (at_ .ebx 0)), .mov .edx (.mem (at_ .edi oQ)), .xop (.movd .xmm7 .edx)] from rfl]
  refine wp_movS (readSrc_ptr ws pb (d := 0) (by omega_using [ha])) fun t₁ U₁ _ => ?_
  obtain ws₁ := ws.of_wr U₁.wr
  obtain di₁ : PtrAt t₁ B .edi 0 := by rw [PtrAt, U₁.other _ (by decide)]; exact di
  obtain rq := readSrc_ptr ws₁ di₁ (d := oQ) (by rw [oQ_val]; rw [oDig_val] at hdig; omega_using [ht, hdig])
  rw [Nat.zero_add] at rq
  refine wp_movS rq fun t₂ U₂ _ => ?_
  let t₃ := t₂.setXmm .xmm7 ((0 : BitVec 96) ++ t₂.gpr .edx)
  refine Wp.cons (s' := t₃) rfl (WP.block_nil ?_)
  obtain m₂ : t₂.mem = t.mem := by rw [U₂.mem, U₁.mem]
  obtain ws₃ : Ws t₃ B bytes := ws.of_wr (U₂.wr.trans U₁.wr)
  obtain di₃ : PtrAt t₃ B .edi 0 := by show PtrAt t₂ B .edi 0; rw [PtrAt, U₂.other _ (by decide)]; exact di₁
  obtain pb₃ : PtrAt t₃ B .ebx a := by
    show PtrAt t₂ B .ebx a; rw [PtrAt, U₂.other _ (by decide), U₁.other _ (by decide)]; exact pb
  obtain pp₃ : PtrAt t₃ B .ecx tt := by
    show PtrAt t₂ B .ecx tt; rw [PtrAt, U₂.other _ (by decide), U₁.other _ (by decide)]; exact pp
  have m₃ : t₃.mem = t.mem := m₂
  obtain hA : (t₃.gpr .eax).toNat = w32 t₃.mem B a := by
    show (t₂.gpr .eax).toNat = _; rw [m₃, U₂.other _ (by decide), U₁.gpr, Nat.add_zero]
  obtain hq : (t₃.gpr .edx).toNat = w32 t.mem B oQ := by show (t₂.gpr .edx).toNat = _; rw [U₂.gpr, U₁.mem]
  obtain xq : xmmW t₃ = w32 t.mem B oQ := by
    show ((((0 : BitVec 96) ++ t₂.gpr .edx) : BitVec 128).extractLsb' 0 32).toNat = _
    rw [show (((0 : BitVec 96) ++ t₂.gpr .edx) : BitVec 128).extractLsb' 0 32 = t₂.gpr .edx by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_append, (t₂.gpr .edx).isLt]]
    exact hq
  obtain K₃ : Keeps [.eax, .edx] t t₃ := (U₁.keeps.mono (by decide)).trans (U₂.keeps.mono (by decide))
  obtain R := subHeadR_ok (is := []) (Q := fun t' =>
      w32 t'.mem B tt + w32 t.mem B oQ * w32 t.mem B a = w32 t.mem B oDig + 2 ^ 32 * w32 t'.mem B (tt + 4) ∧
      Outside B tt 8 t.mem t'.mem ∧ PtrAt t' B .ebx (a + 4) ∧ PtrAt t' B .ecx (tt + 4) ∧
      t'.gpr .edi = BitVec.ofNat 32 (4 * wq a' - 4) ∧ Keeps [.eax, .ebx, .ecx, .edx, .edi] t t')
    ws₃ di₃ pb₃ pp₃ hA ht hdig (hm.keep K₃ (by decide) (by rw [m₃]; exact Outside.refl _ _ _ _)) hl
    fun t' hv O pb' pp' di' K' => WP.block_nil ⟨by rw [hq, m₃] at hv; exact hv, by rw [m₃] at O; exact O, pb', pp', di',
      (K₃.mono (by decide)).trans K'⟩
  rw [List.append_nil] at R
  refine WP.mono (VG.X86.NoXmm.WP.keepX rfl R) fun t' ⟨⟨hv, O, pb', pp', di', K'⟩, hX⟩ => ⟨hv, O, pb', pp', di', K', ?_⟩
  rw [xmmW, hX]; exact xq

/-- `subBody` after the read of `q̂` from `xmm7`. -/
abbrev subBodyD : List Instr := VG.Impl.Rsa.X86.WordModRt.subBody.tail

open VG.Proof.Bignum.X86.R2Words (carry_fits) in
/-- A word of `mulSub`, with `ebx` at `Mᵢ` (`a`), `esi` at `x[i - 1]` (`xx`),
`ebp` at `t[i]` (`tt`), holding the carry, and `q̂` in `ecx`. -/
theorem subBodyD_ok {t : State} {base : Addr} {bytes a xx tt : Nat} (ws : Ws t base bytes)
    (pb : PtrAt t base .ebx a) (ps : PtrAt t base .esi xx) (pp : PtrAt t base .ecx tt)
    (ha : a + 4 ≤ bytes) (hx : xx + 4 ≤ bytes) (ht : tt + 8 ≤ bytes) (hxt : xx + 4 ≤ tt ∨ tt + 8 ≤ xx) :
    WP isa (.block subBodyD) t fun t' =>
      w32 t'.mem base tt + (t.gpr .edx).toNat * w32 t.mem base a + w32 t.mem base tt =
        w32 t.mem base xx + 2 ^ 32 * w32 t'.mem base (tt + 4) ∧
      Outside base tt 8 t.mem t'.mem ∧ PtrAt t' base .ebx (a + 4) ∧ PtrAt t' base .esi (xx + 4) ∧
      PtrAt t' base .ecx (tt + 4) ∧ t'.gpr .edi = t.gpr .edi - 4 ∧ t'.zf = some (t.gpr .edi - 4 == 0) ∧
      Keeps [.eax, .ebx, .edx, .esi, .ecx, .edi] t t' := by
  have nw := ws.nowrap
  simp only [subBodyD]
  refine wp_movS (readSrc_ptr ws pb (d := 0) (by omega_using [ha])) fun t₁ U₁ _ => wp_mul fun t₂ U₂ => ?_
  obtain ws₂ := ws.of_wr (U₂.wr.trans U₁.wr)
  obtain pp₂ : PtrAt t₂ base .ecx tt := by rw [PtrAt, U₂.other _ (by decide) (by decide), U₁.other _ (by decide)]; exact pp
  refine wp_addS (readSrc_ptr ws₂ pp₂ (d := 0) (by omega_using [ht])) fun t₃ U₃ c₃ => wp_adcS rfl c₃ fun t₄ U₄ _ => ?_
  obtain ws₄ := ws₂.of_wr (U₄.wr.trans U₃.wr)
  obtain pp₄ : PtrAt t₄ base .ecx tt := by rw [PtrAt, U₄.other _ (by decide), U₃.other _ (by decide)]; exact pp₂
  refine wp_storeS (ea_ptr ws₄ pp₄ (d := 4) (by omega_using [ht])) (ws_write ws₄ (by omega_using [ht])) fun t₅ M₅ => ?_
  obtain ws₅ := ws₄.of_wr M₅.wr
  obtain ps₅ : PtrAt t₅ base .esi xx := by
    rw [PtrAt, M₅.gpr, U₄.other _ (by decide), U₃.other _ (by decide), U₂.other _ (by decide) (by decide),
      U₁.other _ (by decide)]; exact ps
  refine wp_movS (readSrc_ptr ws₅ ps₅ (d := 0) (by omega_using [hx])) fun t₆ U₆ _ => wp_subS rfl fun t₇ U₇ c₇ => ?_
  obtain ws₇ := ws₅.of_wr (U₇.wr.trans U₆.wr)
  obtain pp₇ : PtrAt t₇ base .ecx tt := by rw [PtrAt, U₇.other _ (by decide), U₆.other _ (by decide), M₅.gpr]; exact pp₄
  refine wp_storeS (ea_ptr ws₇ pp₇ (d := 0) (by omega_using [ht])) (ws_write ws₇ (by omega_using [ht])) fun t₈ M₈ => ?_
  obtain ws₈ := ws₇.of_wr M₈.wr
  obtain pp₈ : PtrAt t₈ base .ecx tt := by rw [PtrAt, M₈.gpr]; exact pp₇
  refine wp_sbbS rfl (by rw [M₈.cf]; exact c₇) fun t₉ U₉ _ => ?_
  obtain ws₉ := ws₈.of_wr U₉.wr
  obtain pp₉ : PtrAt t₉ base .ecx tt := by rw [PtrAt, U₉.other _ (by decide)]; exact pp₈
  refine wp_movS (readSrc_ptr ws₉ pp₉ (d := 4) (by omega_using [ht])) fun t₁₀ U₁₀ _ => wp_subS rfl fun t₁₁ U₁₁ _ => ?_
  obtain ws₁₁ := ws₉.of_wr (U₁₁.wr.trans U₁₀.wr)
  obtain pp₁₁ : PtrAt t₁₁ base .ecx tt := by rw [PtrAt, U₁₁.other _ (by decide), U₁₀.other _ (by decide)]; exact pp₉
  refine wp_storeS (ea_ptr ws₁₁ pp₁₁ (d := 4) (by omega_using [ht])) (ws_write ws₁₁ (by omega_using [ht])) fun t₁₂ M₁₂ => ?_
  refine wp_addS rfl fun t₁₃ U₁₃ _ => wp_addS rfl fun t₁₄ U₁₄ _ => wp_addS rfl fun t₁₅ U₁₅ _ => ?_
  refine wp_subZ rfl fun t₁₆ U₁₆ z₁₆ => WP.block_nil ?_
  -- The words read.
  obtain hA : (t₁.gpr .eax).toNat = w32 t.mem base a := by rw [U₁.gpr, Nat.add_zero]
  obtain hq : t₁.gpr .edx = t.gpr .edx := U₁.other _ (by decide)
  obtain m₄ : t₄.mem = t.mem := by rw [U₄.mem, U₃.mem, U₂.mem, U₁.mem]
  obtain lo₃ : (t₃.gpr .eax).toNat = (w32 t.mem base a * (t.gpr .edx).toNat + w32 t.mem base tt) % 2 ^ 32 := by
    rw [U₃.gpr, BitVec.toNat_add, U₂.eax, hA, hq, BitVec.toNat_ofNat, U₂.mem, U₁.mem, Nat.add_zero]
    simp only [w32] at *; omega_using []
  obtain hi₄ : (t₄.gpr .edx).toNat = (w32 t.mem base a * (t.gpr .edx).toNat + w32 t.mem base tt) / 2 ^ 32 := by
    rw [U₄.gpr, add3_toNat, U₃.other .edx (by decide), U₂.edx, U₂.eax, hA, hq, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, U₂.mem, U₁.mem, Nat.add_zero]
    obtain hb := (mul_words (t.mem.readW (off base a) 32) (t.gpr .edx)).2
    obtain hc : w32 t.mem base tt < 2 ^ 32 := (t.mem.readW (off base tt) 32).isLt
    change (w32 t.mem base a * (t.gpr .edx).toNat / 2 ^ 32 % 2 ^ 32 + 0 +
      (decide (2 ^ 32 ≤ w32 t.mem base a * (t.gpr .edx).toNat % 2 ^ 32 + w32 t.mem base tt)).toNat) % 2 ^ 32 = _
    generalize w32 t.mem base a * (t.gpr .edx).toNat = P at *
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
    rw [U₁₀.other _ (by decide), U₉.gpr, VG.Proof.Bignum.X86.R2Words.sbb_self]
    by_cases e : (t₆.gpr .edx).toNat < (t₆.gpr .eax).toNat
    · rw [ite_eq_left (by simp only [decide_eq_true_eq]; exact e), ite_eq_left e]
    · rw [ite_eq_right (by simp only [decide_eq_true_eq]; exact e), ite_eq_right e]
  rw [ax₆, lo₃, hX] at b₁₀
  obtain hc : w32 t.mem base tt < 2 ^ 32 := (t.mem.readW (off base tt) 32).isLt
  obtain hxl : w32 t.mem base xx < 2 ^ 32 := (t.mem.readW (off base xx) 32).isLt
  obtain fits := carry_fits (t.mem.readW (off base a) 32).isLt (t.gpr .edx).isLt hc hxl
  obtain c₁₁ : (t₁₁.gpr .edx).toNat = (w32 t.mem base a * (t.gpr .edx).toNat + w32 t.mem base tt) / 2 ^ 32 +
      (if w32 t.mem base xx < (w32 t.mem base a * (t.gpr .edx).toNat + w32 t.mem base tt) % 2 ^ 32 then 1 else 0) := by
    rw [U₁₁.gpr, BitVec.toNat_sub, b₁₀, hi₁₀, hi₄]
    by_cases e : w32 t.mem base xx < (w32 t.mem base a * (t.gpr .edx).toNat + w32 t.mem base tt) % 2 ^ 32
    · simp only [e, ↓reduceIte] at fits ⊢; simp only [w32] at *; omega_using [fits]
    · simp only [e, ↓reduceIte] at fits ⊢; simp only [w32] at *; omega_using [hi₄]
  obtain lo₇ : (t₇.gpr .edx).toNat = (2 ^ 32 - (w32 t.mem base a * (t.gpr .edx).toNat + w32 t.mem base tt) % 2 ^ 32 +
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
  obtain pp₁₂ : PtrAt t₁₂ base .ecx tt := by rw [PtrAt, M₁₂.gpr]; exact pp₁₁
  obtain di₁₂ : t₁₂.gpr .edi = t.gpr .edi := by
    rw [M₁₂.gpr, U₁₁.other _ (by decide), U₁₀.other _ (by decide), U₉.other _ (by decide), M₈.gpr,
      U₇.other _ (by decide), U₆.other _ (by decide), M₅.gpr, U₄.other _ (by decide), U₃.other _ (by decide),
      U₂.other _ (by decide) (by decide), U₁.other _ (by decide)]
  obtain K : Keeps [.eax, .ebx, .edx, .esi, .ecx, .edi] t t₁₆ := by
    refine ((((U₁.keeps.mono (by decide)).trans (U₂.keeps.mono (by decide))).trans
      (((U₃.keeps.mono (by decide)).trans (U₄.keeps.mono (by decide))).trans (M₅.keeps _))).trans
      ((((U₆.keeps.mono (by decide)).trans (U₇.keeps.mono (by decide))).trans
      ((M₈.keeps _).trans (U₉.keeps.mono (by decide)))).trans
      (((U₁₀.keeps.mono (by decide)).trans (U₁₁.keeps.mono (by decide))).trans (M₁₂.keeps _)))).trans
      (((U₁₃.keeps.mono (by decide)).trans (U₁₄.keeps.mono (by decide))).trans
      ((U₁₅.keeps.mono (by decide)).trans (U₁₆.keeps.mono (by decide))))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, K⟩
  · rw [m₁₂, w32_write_ne (size := bytes) nw (by omega_using [ht]) (by omega_using [ht]) (by omega_using []), w32_write_self, w32_write_self,
      lo₇, c₁₁, Nat.mul_comm (t.gpr .edx).toNat, Nat.add_assoc]
    simp only [w32] at *
    generalize (t.mem.readW (off base a) 32).toNat * (t.gpr .edx).toNat + (t.mem.readW (off base tt) 32).toNat = P at *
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

/-- A word of `mulSub`'s loop, `subBody`: `subBodyD_ok` for `q̂` in `xmm7`, which it keeps. -/
theorem subBodyX_ok {t : State} {base : Addr} {bytes a xx tt : Nat} (ws : Ws t base bytes)
    (pb : PtrAt t base .ebx a) (ps : PtrAt t base .esi xx) (pp : PtrAt t base .ecx tt)
    (ha : a + 4 ≤ bytes) (hx : xx + 4 ≤ bytes) (ht : tt + 8 ≤ bytes) (hxt : xx + 4 ≤ tt ∨ tt + 8 ≤ xx) :
    WP isa (.block VG.Impl.Rsa.X86.WordModRt.subBody) t fun t' =>
      w32 t'.mem base tt + xmmW t * w32 t.mem base a + w32 t.mem base tt =
        w32 t.mem base xx + 2 ^ 32 * w32 t'.mem base (tt + 4) ∧
      Outside base tt 8 t.mem t'.mem ∧ PtrAt t' base .ebx (a + 4) ∧ PtrAt t' base .esi (xx + 4) ∧
      PtrAt t' base .ecx (tt + 4) ∧ t'.gpr .edi = t.gpr .edi - 4 ∧ t'.zf = some (t.gpr .edi - 4 == 0) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .esi, .edi] t t' ∧ t'.xmm = t.xmm := by
  let t₀ := t.setReg .edx ((t.xmm .xmm7).extractLsb' 0 32)
  obtain U₀ : Upd t t₀ .edx ((t.xmm .xmm7).extractLsb' 0 32) := Upd.setReg _ _ _
  refine Wp.cons (s' := t₀) rfl ?_
  obtain ws₀ : Ws t₀ base bytes := ws.of_wr U₀.wr
  obtain pb₀ : PtrAt t₀ base .ebx a := by rw [PtrAt, U₀.other _ (by decide)]; exact pb
  obtain ps₀ : PtrAt t₀ base .esi xx := by rw [PtrAt, U₀.other _ (by decide)]; exact ps
  obtain pp₀ : PtrAt t₀ base .ecx tt := by rw [PtrAt, U₀.other _ (by decide)]; exact pp
  refine WP.mono (VG.X86.NoXmm.WP.keepX (by decide) (subBodyD_ok ws₀ pb₀ ps₀ pp₀ ha hx ht hxt))
    fun t' ⟨⟨hv, O, pb', ps', pp', di', z', K'⟩, hX⟩ => ?_
  obtain e₀ : (t₀.gpr .edx).toNat = xmmW t := by rw [U₀.gpr]
  rw [U₀.mem, e₀] at hv
  rw [U₀.mem] at O
  rw [U₀.other _ (by decide)] at di' z'
  exact ⟨hv, O, pb', ps', pp', di', z', (U₀.keeps.mono (by decide)).trans (K'.mono (by decide)), hX⟩

/-- After words `0, …, j - 1` of `mulSub` from `s`, for `q̂ = q` in `xmm7` and the digit `u`: the
words `T_j` of `t` (at `to`) and the carry `c` in `t[j]`:
`T_j + q m_j = u + r_(j-1) 2^32 + 2^(32 j) c`, for `m` at `mo` and `r` at `xo`. -/
structure SubI (s : State) (B : Addr) (mo xo to W q u j : Nat) (v : State) : Prop where
  bx : PtrAt v B .ebx (mo + 4 * j)
  si : PtrAt v B .esi (xo + 4 * (j - 1))
  bp : PtrAt v B .ecx (to + 4 * j)
  di : v.gpr .edi = BitVec.ofNat 32 (4 * (W - j))
  xm : xmmW v = q
  qlt : q < 2 ^ 32
  keep : Keeps [.eax, .ebx, .ecx, .edx, .esi, .ebp, .edi] s v
  out : Outside B to (4 * (j + 1)) s.mem v.mem
  val : val32 v.mem B to j + q * val32 s.mem B mo j =
    u + val32 s.mem B xo (j - 1) * 2 ^ 32 + 2 ^ (32 * j) * w32 v.mem B (to + 4 * j)

/-- Where `mulSub`'s numbers are: `m` and `r` of `W` words and `t` of `W + 1`, `t` apart from both. -/
structure SubGeo (B : Addr) (bytes mo xo to W : Nat) : Prop where
  nw : B.toNat + bytes ≤ 2 ^ 32
  m : mo + 4 * W ≤ bytes
  x : xo + 4 * W ≤ bytes
  t : to + 4 * (W + 1) ≤ bytes
  mt : mo + 4 * W ≤ to ∨ to + 4 * (W + 1) ≤ mo
  xt : xo + 4 * W ≤ to ∨ to + 4 * (W + 1) ≤ xo
  w2 : 2 ≤ W

/-- The arithmetic of a word of `mulSub`. -/
theorem subStepD_val {T q M Y G t' A C c' Xw : Nat}
    (hI : T + q * M = Y + G * 2 ^ 32 * C) (hv : t' + q * A + C = Xw + 2 ^ 32 * c') :
    T + G * 2 ^ 32 * t' + q * (M + G * 2 ^ 32 * A) = Y + G * 2 ^ 32 * Xw + G * 2 ^ 32 * 2 ^ 32 * c' := by
  obtain e := congrArg (G * 2 ^ 32 * ·) hv
  simp only [Nat.mul_add] at e
  grind

/-- A word of `mulSub`'s loop. -/
theorem subStep_ok {s v : State} {bytes mo xo to W q u j : Nat} (ws : Ws s B bytes) (g : SubGeo B bytes mo xo to W)
    (hj1 : 1 ≤ j) (hj : j < W) (I : SubI s B mo xo to W q u j v) :
    WP isa (.block VG.Impl.Rsa.X86.WordModRt.subBody) v fun v' => v'.zf = some (decide (j + 1 = W)) ∧
      SubI s B mo xo to W q u (j + 1) v' := by
  have nw := g.nw
  obtain gm := g.m; have gx := g.x; have gt := g.t; have gmt := g.mt; have gxt := g.xt
  obtain wsv : Ws v B bytes := ws.of_wr I.keep.2.2
  refine WP.mono (subBodyX_ok wsv I.bx I.si I.bp (by omega_using [hj, gm]) (by omega_using [hj, gx]) (by omega_using [hj, gt])
    (by omega_using [hj, gxt])) fun v' ⟨hv, O', pb', ps', pp', di', z', K', hXm⟩ => ?_
  obtain hc := VG.Proof.Mont.X86.Rt.count_zf (N := W) (x := v.gpr .edi)
    (by rw [I.di, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hj1, nw, gm])]) hj
  refine ⟨by rw [z', hc.2], ⟨?_, ?_, ?_, ?_, ?_, I.qlt, I.keep.trans (K'.mono (by decide)), ?_, ?_⟩⟩
  · rw [show mo + 4 * (j + 1) = mo + 4 * j + 4 by omega_using []]; exact pb'
  · rw [show xo + 4 * (j + 1 - 1) = xo + 4 * (j - 1) + 4 by omega_using [hj1]]; exact ps'
  · rw [show to + 4 * (j + 1) = to + 4 * j + 4 by omega_using []]; exact pp'
  · apply BitVec.eq_of_toNat_eq
    rw [di', hc.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [nw, gm])]
  · rw [xmmW, hXm]; exact I.xm
  · exact (I.out.mono (by omega_using []) (by omega_using [])).trans (O'.mono (by omega_using []) (by omega_using []))
  · have hA : w32 v.mem B (mo + 4 * j) = w32 s.mem B (mo + 4 * j) := I.out.w32 (by omega_using [hj, gmt]) (by omega_using [hj, nw, gm])
    obtain hX : w32 v.mem B (xo + 4 * (j - 1)) = w32 s.mem B (xo + 4 * (j - 1)) := I.out.w32 (by omega_using [hj, gxt]) (by omega_using [hj, nw, gx])
    obtain hT : val32 v'.mem B to j = val32 v.mem B to j := O'.val32 (.inl (by omega_using [])) (by omega_using [hj, nw, gt])
    rw [hA, hX, I.xm] at hv
    rw [val32_succ, val32_succ, hT, show j + 1 - 1 = (j - 1) + 1 by omega_using [hj1], val32_succ,
      show 32 * (j + 1) = 32 * (j - 1) + 32 + 32 by omega_using [hj1], show 32 * j = 32 * (j - 1) + 32 by omega_using [hj1],
      show to + 4 * (j + 1) = to + 4 * j + 4 by omega_using [], Nat.pow_add, Nat.pow_add]
    have hI := I.val
    rw [show 32 * j = 32 * (j - 1) + 32 by omega_using [hj1], Nat.pow_add] at hI
    obtain e := subStepD_val hI hv
    grind

/-- `mulSub`'s loop: words `1, …, W - 1`. -/
theorem subLoop_ok {s v : State} {bytes mo xo to W q u : Nat} (ws : Ws s B bytes) (g : SubGeo B bytes mo xo to W)
    (I : SubI s B mo xo to W q u 1 v) :
    WP isa (.loop (.block VG.Impl.Rsa.X86.WordModRt.subBody) .ne) v fun v' => SubI s B mo xo to W q u W v' := by
  have hw := g.w2
  refine WP.loop (M := isa) (fun n v => ∃ j, n = W - j ∧ 1 ≤ j ∧ j < W ∧ SubI s B mo xo to W q u j v) ?_ _ v
    ⟨1, rfl, Nat.le_refl _, by omega_using [hw], I⟩
  rintro n v ⟨j, rfl, hj1, hj, I⟩
  refine WP.mono (subStep_ok ws g hj1 hj I) fun v' ⟨z, I'⟩ => ?_
  by_cases e : j + 1 = W
  · exact .inl ⟨by simp only [eval, z, e, decide_true, Option.map_some, Bool.not_true], e ▸ I'⟩
  · exact .inr ⟨by simp only [eval, z, e, decide_false, Option.map_some, Bool.not_false], W - (j + 1),
      by omega_using [hj], j + 1, rfl, by omega_using [], by omega_using [hj, e], I'⟩

/-- Word `W'` of `mulSub`, with `esi` at `r[W' - 1]` (`xx`) and `ecx` at `t[W']` (`tt`), holding
the carry: `t[W'] + c = r[W' - 1] + 2^32 b`; and `edi` set back. -/
theorem subTop_ok {t : State} {bytes xx tt : Nat} {v : BitVec 32} (ws : Ws t B bytes)
    (ps : PtrAt t B .esi xx) (pp : PtrAt t B .ecx tt) (hx : xx + 4 ≤ bytes) (ht : tt + 4 ≤ bytes)
    (ca : CallArgument t B bytes L.ws v) :
    WP isa (.block (VG.Impl.Rsa.X86.WordModRt.subTop L)) t fun t' => ∃ b, b < 2 ∧
      w32 t'.mem B tt + w32 t.mem B tt = w32 t.mem B xx + 2 ^ 32 * b ∧
      t'.mem = t.mem.writeW (off B tt) (BitVec.ofNat 32 (w32 t'.mem B tt)) ∧
      t'.gpr .edi = v ∧ Keeps [.edx, .edi] t t' := by
  have nw := ws.nowrap
  simp only [VG.Impl.Rsa.X86.WordModRt.subTop, restoreEdi, List.cons_append, List.nil_append]
  refine wp_movS (readSrc_ptr ws ps (d := 0) (by omega_using [hx])) fun t₁ U₁ _ => ?_
  obtain pp₁ : PtrAt t₁ B .ecx tt := by rw [PtrAt, U₁.other _ (by decide)]; exact pp
  obtain ws₁ := ws.of_wr U₁.wr
  refine wp_subS (readSrc_ptr ws₁ pp₁ (d := 0) (by omega_using [ht])) fun t₂ U₂ _ => ?_
  obtain pp₂ : PtrAt t₂ B .ecx tt := by rw [PtrAt, U₂.other _ (by decide)]; exact pp₁
  obtain ws₂ := ws₁.of_wr U₂.wr
  refine wp_storeS (ea_ptr ws₂ pp₂ (d := 0) (by omega_using [ht])) (ws_write ws₂ (by omega_using [ht])) fun t₃ M₃ => ?_
  obtain K₃ : Keeps [.edx, .edi] t t₃ := ((U₁.keeps.mono (by decide)).trans (U₂.keeps.mono (by decide))).trans (M₃.keeps _)
  obtain m₃ : t₃.mem = t.mem.writeW (off B tt) (t₂.gpr .edx) := by rw [M₃.mem, U₂.mem, U₁.mem, Nat.add_zero]
  obtain O₃ : Outside B 0 bytes t.mem t₃.mem := by
    rw [m₃]; exact (writeW32_outside _ B _ (d := tt) (by omega_using [ht, nw])).mono (by omega_using []) (by omega_using [ht])
  refine wp_movS (ca.keep K₃ (by decide) O₃).readSrc fun t₄ U₄ _ => WP.block_nil ?_
  obtain e₂ : (t₂.gpr .edx).toNat = (2 ^ 32 - w32 t.mem B tt + w32 t.mem B xx) % 2 ^ 32 := by
    rw [U₂.gpr, BitVec.toNat_sub, U₁.gpr, U₁.mem, Nat.add_zero, Nat.add_zero]
  obtain hw : w32 t₄.mem B tt = (t₂.gpr .edx).toNat := by rw [U₄.mem, m₃, w32_write_self]
  obtain hc : w32 t.mem B tt < 2 ^ 32 := (t.mem.readW (off B tt) 32).isLt
  obtain hxl : w32 t.mem B xx < 2 ^ 32 := (t.mem.readW (off B xx) 32).isLt
  refine ⟨if w32 t.mem B xx < w32 t.mem B tt then 1 else 0, by split <;> omega_using [], ?_, ?_, U₄.gpr,
    K₃.trans (U₄.keeps.mono (by decide))⟩
  · rw [hw, e₂]; split <;> omega_arith
  · rw [hw, BitVec.ofNat_toNat, BitVec.setWidth_eq, U₄.mem, m₃]

theorem subFinalD_val {mt mu ms : Mem} {T M X q W b u : Nat} (hW : 1 ≤ W)
    (hT : val32 mt B T W = val32 mu B T W)
    (hI : val32 mu B T W + q * val32 ms B M W =
      u + val32 ms B X (W - 1) * 2 ^ 32 + 2 ^ (32 * W) * w32 mu B (T + 4 * W))
    (hv : w32 mt B (T + 4 * W) + w32 mu B (T + 4 * W) = w32 ms B (X + 4 * (W - 1)) + 2 ^ 32 * b) :
    val32 mt B T (W + 1) + q * val32 ms B M W = u + val32 ms B X W * 2 ^ 32 + 2 ^ (32 * (W + 1)) * b := by
  obtain ⟨k, rfl⟩ : ∃ k, W = k + 1 := ⟨W - 1, by omega_using [hW]⟩
  simp only [Nat.add_sub_cancel] at hI hv
  rw [val32_succ mt B T (k + 1), hT, val32_succ ms B X k, show 32 * (k + 1 + 1) = 32 * k + 32 + 32 by omega_using [],
    show 32 * (k + 1) = 32 * k + 32 by omega_using [], Nat.pow_add, Nat.pow_add]
  rw [show 32 * (k + 1) = 32 * k + 32 by omega_using [], Nat.pow_add] at hI
  obtain e := congrArg (2 ^ (32 * k) * 2 ^ 32 * ·) hv
  simp only [Nat.mul_add] at e
  grind

/-- `mulSub ml r m t`: `t = r 2^32 + u - q̂ m` over `W' + 1` words, for `q̂` at `oQ` and the
digit `u` at `oDig`: `t + q̂ m = u + r 2^32 + 2^(32 (W' + 1)) b`, over `m`'s and `r`'s `W'` words. -/
theorem mulSub_ok {s : State} (h : RtWs L s B Z len N) {ml a r m t : Nat} (hm : MLen s B Z ml a)
    (hr : r < N) (hmN : m < N) (ht : t < N) (hrt : r ≠ t) (hmt : m ≠ t) (h2 : 2 ≤ wq a) (hw : wq a ≤ kw len) :
    WP isa (VG.Impl.Rsa.X86.WordModRt.mulSub L ml r m t) s fun v => RtWs L v B Z len N ∧
      Keep B (kw len) [t] [] s.mem v.mem ∧
      (∃ b, b < 2 ∧ val32 v.mem B (arr (kw len) t) (wq a + 1) + slot s.mem B oQ * val32 s.mem B (arr (kw len) m) (wq a) =
        slot s.mem B oDig + val32 s.mem B (arr (kw len) r) (wq a) * 2 ^ 32 + 2 ^ (32 * (wq a + 1)) * b) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .esi, .ebp] s v := by
  have nw := h.ws.workspace.nowrap
  obtain fr := h.ws.arr_fit hr
  obtain fm := h.ws.arr_fit hmN
  obtain ft := h.ws.arr_fit ht
  have hdr := h.ws.hdr_le
  simp only [S] at fr fm ft
  simp only [VG.Impl.Rsa.X86.Keys.hdr] at hdr
  have ws := h.rt
  obtain sep : ∀ {i j : Nat}, i ≠ j → arr (kw len) i + 4 * (kw len + 2) ≤ arr (kw len) j ∨
      arr (kw len) j + 4 * (kw len + 2) ≤ arr (kw len) i := fun hij => by
    have := VG.Proof.Rsa.X86.Keys.arr_disj (w := kw len) hij; simpa only [S] using this
  obtain g : SubGeo B Z (arr (kw len) m) (arr (kw len) r) (arr (kw len) t) (wq a) :=
    ⟨nw, by omega_using [hw, fm], by omega_using [hw, fr], by omega_using [hw, ft], by have := sep hmt; omega_using [hw, this], by have := sep hrt; omega_using [hw, this], h2⟩
  obtain tdig : oDig + 4 ≤ arr (kw len) t := by rw [oDig_val]; simp only [arr, VG.Impl.Rsa.X86.Keys.hdr]; omega_using []
  obtain ⟨q, hq⟩ : ∃ q, q = slot s.mem B oQ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = slot s.mem B oDig := ⟨_, rfl⟩
  rw [← hq, ← hu]
  unfold VG.Impl.Rsa.X86.WordModRt.mulSub
  simp only [VG.Impl.Rsa.X86.WordModRt.seqs, VG.Impl.Rsa.X86.WordModRt.subPtrs, List.append_assoc]
  refine WP.seq (arrPtr_ok (lenSrc h) h.lenLe h.edi (r := .ebx) (t := .edx) (j := m) (by decide) (by decide)
    (by omega_using [nw, fm]) fun u₁ K₁ m₁ p₁ _ => ?_)
  obtain edi₁ : (u₁.gpr .edi).toNat = B.toNat := by rw [K₁.1 _ (by decide)]; exact h.edi
  refine arrPtr_ok ((lenSrc h).keep K₁ (by decide) m₁) h.lenLe edi₁ (r := .esi) (t := .edx) (j := r) (by decide)
    (by decide) (by omega_using [nw, fr]) fun u₂ K₂ m₂ p₂ _ => ?_
  obtain edi₂ : (u₂.gpr .edi).toNat = B.toNat := by rw [K₂.1 _ (by decide)]; exact edi₁
  refine arrPtr_ok (((lenSrc h).keep K₁ (by decide) m₁).keep K₂ (by decide) m₂) h.lenLe edi₂ (r := .ecx) (t := .edx)
    (j := t) (by decide) (by decide) (by omega_using [nw, ft]) fun u₃ K₃ m₃ p₃ _ => ?_
  obtain K₁₃ : Keeps [.ebx, .ecx, .edx, .esi] s u₃ := ((K₁.mono (by decide)).trans (K₂.mono (by decide))).trans
    (K₃.mono (by decide))
  obtain m₁₃ : u₃.mem = s.mem := by rw [m₃, m₂, m₁]
  obtain di₃ : PtrAt u₃ B .edi 0 := by
    rw [PtrAt, K₁₃.1 _ (by decide), h.edi, Nat.add_zero, Nat.mod_eq_of_lt (by omega_using [edi₁])]
  obtain pb₃ : PtrAt u₃ B .ebx (arr (kw len) m) := by
    rw [PtrAt, K₃.1 _ (by decide), K₂.1 _ (by decide)]; exact p₁
  obtain ps₃ : PtrAt u₃ B .esi (arr (kw len) r) := by
    rw [PtrAt, K₃.1 _ (by decide)]; exact p₂
  obtain hq32 : q < 2 ^ 32 := by rw [hq]; exact (s.mem.readW _ 32).isLt
  obtain hm₃ : MLen u₃ B Z ml a := hm.keep K₁₃ (by decide) (by rw [m₁₃]; exact Outside.refl _ _ _ _)
  refine WP.mono (subHead_ok (ws.of_keeps K₁₃) di₃ pb₃ p₃ (by omega_using [fm]) (by omega_using [ft]) tdig hm₃
    (by simp only [wq] at h2; omega_using [h2])) fun v ⟨hv, O, pb, pp, di, K, hx⟩ => ?_
  have hu' : w32 s.mem B oDig = u := hu.symm
  have hq' : w32 s.mem B oQ = q := hq.symm
  rw [m₁₃, hu', hq'] at hv
  rw [m₁₃, hq'] at hx
  refine WP.seq (WP.mono (subLoop_ok (u := u) (q := q) ws g ⟨by rw [Nat.mul_one]; exact pb, ?_, by rw [Nat.mul_one]; exact pp, ?_,
      hx, hq32, (K₁₃.mono (by decide)).trans (K.mono (by decide)), ?_, ?_⟩)
    fun v' I => ?_)
  · rw [PtrAt, K.1 _ (by decide), Nat.sub_self, Nat.mul_zero, Nat.add_zero]; exact ps₃
  · rw [di]; congr 1; omega_using []
  · rw [← m₁₃]; exact O
  · have e1 : ∀ (mm : Mem) d, val32 mm B d 1 = w32 mm B d := fun mm d => by
      rw [show (1 : Nat) = 0 + 1 from rfl, val32_succ]; simp [val32]
    rw [e1, e1, Nat.sub_self, show val32 s.mem B (arr (kw len) r) 0 = 0 from rfl, Nat.zero_mul, Nat.add_zero,
      Nat.mul_one, Nat.mul_one]
    exact hv
  -- The top word.
  obtain wsv := ws.of_wr I.keep.2.2
  obtain ca := h.wsArg.keep I.keep (by decide) (I.out.mono (by omega_using []) (by omega_using [hw, ft]))
  refine WP.mono (subTop_ok wsv I.si I.bp (by omega_using [hw, fr]) (by omega_using [hw, ft]) ca) fun t' ⟨b, hb, hv', hmt', hdi, K'⟩ => ?_
  obtain O' := writeW32_outside v'.mem B (d := arr (kw len) t + 4 * wq a)
    (BitVec.ofNat 32 (w32 t'.mem B (arr (kw len) t + 4 * wq a))) (by omega_using [hw, nw, ft])
  rw [← hmt'] at O'
  obtain Ot : Outside B (arr (kw len) t) (4 * (wq a + 1)) s.mem t'.mem :=
    (I.out.mono (by omega_using []) (by omega_using [])).trans (O'.mono (by omega_using []) (by omega_using []))
  obtain Kall : Keeps [.eax, .ebx, .ecx, .edx, .esi, .ebp] s t' :=
    VG.Proof.Bignum.X86.PublicRt.Keeps.drop_edi (rs := [.eax, .ebx, .ecx, .edx, .esi, .ebp])
      ((I.keep.trans (K'.mono (by decide))).mono (by decide)) (hdi.trans h.edi_eq.symm)
  refine ⟨h.keep Kall (by decide) (by decide) (Ot.mono (Nat.zero_le _) (by omega_using [hw, ft])),
    Keep.of_arr (d := 0) (by simpa using Ot) (by simp only [S]; omega_using [hw]) (by simp), ⟨b, hb, ?_⟩, Kall⟩
  obtain hX : w32 v'.mem B (arr (kw len) r + 4 * (wq a - 1)) = w32 s.mem B (arr (kw len) r + 4 * (wq a - 1)) :=
    I.out.w32 (by have := sep hrt; omega_using [hw, this]) (by omega_using [hw, nw, fr])
  obtain hT : val32 t'.mem B (arr (kw len) t) (wq a) = val32 v'.mem B (arr (kw len) t) (wq a) :=
    O'.val32 (.inl (by omega_using [])) (by omega_using [hw, nw, ft])
  rw [hX] at hv'
  exact subFinalD_val (by omega_using [h2]) hT I.val hv'

end VG.Proof.Rsa.X86.WordRt
