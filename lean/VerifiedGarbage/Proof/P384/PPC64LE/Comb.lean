module

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombZ
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.HCombZ
import VerifiedGarbage.Proof.P384.Prime
import VerifiedGarbage.Proof.Weierstrass.Law3
public import VerifiedGarbage.Impl.Ecdsa.P384.PPC64LEComb
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.LadPow
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.Stages
import VerifiedGarbage.Proof.Ecdsa.PPC64LE.P384
public import VerifiedGarbage.Proof.P384.HComb6
import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Weierstrass.BytesLen
public import VerifiedGarbage.Proof.Framework.ConstMem

/-!
# P-384's Hamburg comb on PPC64LE

The configuration the proof of the comb with XYZZ formulas takes
(`HConfigZ`, on the signature's layout: the ladder's `R`, the entry in its
`T`, the sum and `-y` in its `D`, zero at `ZERO`, the bits of `B` in the
fifth table of bits), and the comb as the generator (`GeneratorPost`) of the
signature's and the public key's stages, from `k` in `K`
(`comb_generator_ok`), and of the verification's, from `u` in `XM`
(`comb_gen_ok`), from the table's words in memory, for `k < 2^384`: the
comb's last addition is of distinct points but for `k mod n` one of `717`
and `n - 717` (`safe62`), the scalars it sets after it.
-/

@[expose] public section

namespace VG.Proof.P384.PPC64LE

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Ecdsa.PPC64LE VG.Impl.P384
open VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE VG.Proof.Weierstrass.PPC64LE.Point
  VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombHI VG.Proof.Weierstrass.PPC64LE.TCombZ
  VG.Proof.Ecdsa.PPC64LE VG.Proof.Weierstrass.PPC64LE.Mont
open Spec.Weierstrass

theorem comb_lad : LadLayI p384Comb.L :=
  ladLayI p384_ok (gx := GX) (gy := GY) (by decide) (by decide) (by decide) (by decide)

theorem comb_layout : LayoutI p384Comb where
  lad := comb_lad
  bitsE := by decide
  wx := by decide
  qT := rfl
  qy := rfl
  qz := rfl
  negD := rfl
  zeroLe := by decide
  zero4 := by decide
  zeroW := by decide
  apart := ⟨by decide, by decide⟩

set_option exponentiation.threshold 512 in
theorem comb_config (hC : Law Spec.P384.curve) :
    HConfigZ p384Comb Spec.P384.curve (ptN Spec.P384.curve Proof.P384.hcomb6P) hcomb6 2 p384.hbW where
  e := {
    layout := comb_layout
    fieldK := rfl
    fieldM := rfl
    modulus := modP p384_ok
    odd := p384_ok.p_odd
    unit := unitMod_pow_two p384_ok.p_odd _
    hamb := Proof.P384.hcomb6Ok hC
    one_lt := Nat.mod_lt _ (by decide)
    one := toM_one (unitMod_pow_two p384_ok.p_odd _)
    w2 := by decide
    w9 := by decide
    st1 := by decide
    J2 := by decide
    J15 := by decide
    ws15 := by decide
    bitsEnd := by decide
    bitsApart := by decide
    row := by decide
    n18 := by decide }
  zSl := by decide
  zMo := by decide
  zTmp := by decide
  apE := ⟨by decide, by decide⟩
  apA := ⟨by decide, by decide⟩
  t5Q := by decide
  t5R := by decide
  t5D := by decide

set_option exponentiation.threshold 512 in
theorem comb_words_eq : tableWords p384Comb Spec.P384.curve hcomb6 = p384CombWords := by
  unfold p384CombWords
  rfl

set_option exponentiation.threshold 512 in
theorem comb_words_length : p384CombWords.length = 12288 := by
  unfold p384CombWords
  rw [tcombWords_length (H := 32) (J := 32) (by rfl) (by decide)]

theorem comb_writes_cover : ∀ w ∈ slW p384 [XM] ++ (p384.gAt, 16) :: (hPrepWf p384 ++
    [(p384.hbW, 64 * (p384.n + 1))] ++ ladWx p384Comb.L ++ slW p384 [RY] ++
    slW p384 [DX, ACC, TX, TY, TZ, RX, RY, RZ]),
    ∃ v ∈ ladWp (ladderAt p384 GX GY) ++ genX p384, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by decide

set_option exponentiation.threshold 512 in
/-- `[k]G` for the scalars the comb sets after it. -/
theorem comb_fix (hC : Law Spec.P384.curve) : ∀ f ∈ p384CombFix, 0 < f.1 ∧ f.1 < 2 ^ (64 * p384.n) ∧
    mul f.1 (G p384.C) = ptN p384.C (f.2.1, f.2.2) := by
  intro f hf
  simp only [p384CombFix, List.mem_cons, List.not_mem_nil, or_false] at hf
  obtain hT := Proof.P384.hcomb6Ok hC
  rcases hf with rfl | rfl | rfl
  · exact ⟨by decide, by decide, Proof.P384.mul717 hC⟩
  · refine ⟨by decide, by decide, Eq.trans ?_ (Proof.P384.mul717 hC)⟩
    exact (hamb_final_mod (N := 384) (k' := 717) hC hT.onP hT.dbl hT.ord (by decide) (by decide) (by decide)
      (by decide) (Nat.add_mod_left _ _).symm).symm.trans
      (hamb_final_mod (N := 384) (k' := 717) hC hT.onP hT.dbl hT.ord (by decide) (by decide) (by decide)
        (by decide) rfl)
  · exact ⟨by decide, by decide, Proof.P384.mulN717 hC⟩

set_option exponentiation.threshold 512 in
/-- Every mixed addition of the comb is of distinct points but for the
scalars it sets after it. -/
theorem comb_safe : ∀ k < 2 ^ (8 * p384.C.len), (∀ f ∈ p384CombFix, k ≠ f.1) →
    HSafeZ p384.C (k % p384.C.n + p384.hC0 (p384Comb.w * 2 * p384Comb.J)) p384Comb.w 2 p384Comb.J True := by
  intro k hk hf
  simp only [p384CombFix, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hf
  obtain ⟨a1, a2, a3⟩ := hf
  obtain hc0 : p384.hC0 (p384Comb.w * 2 * p384Comb.J) = (2 ^ (32 * 6 * 2) - 1 - p384.C.n) / 2 := by decide
  obtain h := hsafeZ_of_bound (C := p384.C) (t := 6) (nc := 32) (k := k % p384.C.n) (by decide) (by decide)
    (by decide) (by decide) (by decide) (Nat.mod_lt _ (by decide))
  obtain hc0' : (2 ^ (32 * 6 * 2) - 1 - p384.C.n) / 2 = 694062309031186191973521007654973366310363626097168182086 :=
    by decide
  rw [hc0' ] at h
  rw [hc0, hc0']
  refine fun _ => h ?_
  exact safe62 (n := Spec.P384.curve.n) (c0 := 694062309031186191973521007654973366310363626097168182086)
    (k1 := 717) (L := 8 * Spec.P384.curve.len) (by decide) (by decide) (by decide) (by decide)
    (by decide) Proof.P384.hcomb6Lo Proof.P384.hcomb6Hi k hk a1 a2 a3

theorem comb_src_apart : ∀ src < 45, PT < src → ∀ w ∈ ladWx p384Comb.L, ∀ i ∈ [src, ONEP],
    p384.sl i + 8 * p384.n ≤ w.1 ∨ w.1 + w.2 ≤ p384.sl i := by decide

set_option exponentiation.threshold 512 in
/-- The comb as a generator, from `k < 2^(8 len)` in the slot `src`, with the
constants in place. -/
theorem comb_gen_ok (hC : Law Spec.P384.curve) {s : State} {base : Addr}
    (hw : WsReg s base) {g : Reg → BitVec 64} {lr : BitVec 64} (F' : Fixed p384 base g lr s.mem)
    {T : Addr} (ht : TableMem s T p384CombWords) (sym : s.syms p384Comb.tsym = T)
    (hd : Region.Disjoint ⟨T, 8 * p384CombWords.length⟩ ⟨base, 8192⟩)
    {src k : Nat} (hsrc1 : PT < src) (hsrc2 : src < 45) (hk : sv p384 base s src = k)
    (hkl : k < 2 ^ (8 * Spec.P384.curve.len)) :
    WP isa (p384.hGenZGS p384Comb 2 src [] p384CombFix) s (GeneratorPost p384 base k (G Spec.P384.curve) s) := by
  have eC : p384.C = Spec.P384.curve := rfl
  have ht' : TableMem s T (tableWords p384Comb p384.C hcomb6) := by
    rw [eC, comb_words_eq]; exact ht
  have hd' : Region.Disjoint ⟨T, 8 * (tableWords p384Comb p384.C hcomb6).length⟩ ⟨base, 8192⟩ := by
    rw [eC, comb_words_eq]; exact hd
  obtain hT := Proof.P384.hcomb6Ok hC
  exact hGenZGS_ok p384_ok (comb_config hC) hC (by unfold AM3; decide)
    (HSafe.of_prime hC hT.onP hT.dbl hT.ord (by unfold AM3; decide) VG.Proof.P384.n_prime (by decide) (by decide)) rfl rfl rfl rfl rfl
    (fun w hw => comb_writes_cover w (List.mem_append_right _ hw))
    (by decide) hsrc1 hsrc2 (comb_src_apart src hsrc2 hsrc1) (by decide) (by decide) (by decide) (comb_fix hC) comb_safe hw ht' sym hd'
    F'.zero (by unfold sv Cfg.mont; rw [F'.onep, Nat.one_mul]; rfl) F'.mn (ms := []) rfl hk
    (Nat.lt_of_lt_of_le hkl (by decide)) hkl

set_option exponentiation.threshold 512 in
/-- The comb as the generator of the stages after the setup and the
tables, from the table's words at `T`, apart from the working space. -/
theorem comb_generator_ok (hC : Law Spec.P384.curve) {A : Args} {s₀ : State}
    {base : Addr} {F : BitVec 64}
    {s : State} (S : St₁ p384 A s₀ base F s) {T : Addr} (ht : TableMem s T p384CombWords)
    (sym : s.syms p384Comb.tsym = T) (hd : Region.Disjoint ⟨T, 8 * p384CombWords.length⟩ ⟨base, 8192⟩) :
    WP isa mulGeneratorP384 s (GeneratorPost p384 base (kv p384 A s₀) (G Spec.P384.curve) s) := by
  have eC : p384.C = Spec.P384.curve := rfl
  have ht' : TableMem s T (tableWords p384Comb p384.C hcomb6) := by
    rw [eC, comb_words_eq]; exact ht
  have hd' : Region.Disjoint ⟨T, 8 * (tableWords p384Comb p384.C hcomb6).length⟩ ⟨base, 8192⟩ := by
    rw [eC, comb_words_eq]; exact hd
  obtain hT := Proof.P384.hcomb6Ok hC
  obtain hkl : kv p384 A s₀ < 2 ^ (8 * Spec.P384.curve.len) :=
    Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (ofBytes_bytesAt_lt _ _ _)
  exact hGenZGSFrom_ok p384_ok (comb_config hC) hC (by unfold AM3; decide)
    (HSafe.of_prime hC hT.onP hT.dbl hT.ord (by unfold AM3; decide) VG.Proof.P384.n_prime (by decide) (by decide))
    rfl rfl rfl rfl rfl comb_writes_cover (by decide) (by decide) (by decide) (by decide) (by decide)
    (comb_src_apart XM (by decide) (by decide)) (by decide) (by decide) (by decide) (comb_fix hC) comb_safe
    S.ws ht' sym hd' S.fixed.zero (by unfold sv Cfg.mont; rw [S.fixed.onep, Nat.one_mul]; rfl) S.fixed.mn
    (ms := []) rfl S.k (Nat.lt_of_lt_of_le hkl (by decide)) hkl

/-- The memory of the witnesses with the table: the table at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
table). -/
@[irreducible] def combSatMem : Mem := constMem 0x100000 p384CombWords

theorem combSatMem_held : ∀ i < p384CombWords.length,
    combSatMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p384CombWords.getD i 0 := by
  unfold combSatMem
  exact constMem_held _ _ (by rw [comb_words_length]; omega_using [])

end VG.Proof.P384.PPC64LE
