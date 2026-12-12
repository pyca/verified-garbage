module

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombZ
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.HCombZ
import VerifiedGarbage.Proof.P521.Prime
import VerifiedGarbage.Proof.Weierstrass.Law3
public import VerifiedGarbage.Impl.Ecdsa.P521.PPC64LEComb
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.LadPow
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.Stages
import VerifiedGarbage.Proof.Ecdsa.PPC64LE.P521
public import VerifiedGarbage.Proof.P521.HComb6
import VerifiedGarbage.Proof.P521.HComb6Safe
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Weierstrass.BytesLen
public import VerifiedGarbage.Proof.Framework.ConstMem

/-!
# P-521's Hamburg comb on PPC64LE

The configuration the proof of the comb with XYZZ formulas takes
(`HConfigZ`, on the signature's layout: the ladder's `R`, the entry in its
`T`, the sum and `-y` in its `D`, zero at `ZERO`, the bits of `B` in the
fifth table of bits), and the comb as the generator (`GeneratorPost`) of the
signature's and the public key's stages, from `k` in `K`
(`comb_generator_ok`), and of the verification's, from `u` in `XM`
(`comb_gen_ok`), from the table's words in memory, for `k < 2^528`, reduced
modulo `n` first: the comb's additions are then never of equal points
(`Proof.P521.hcomb6Safe`).
-/

@[expose] public section

namespace VG.Proof.P521.PPC64LE

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Ecdsa.PPC64LE VG.Impl.P521
open VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE VG.Proof.Weierstrass.PPC64LE.Point
  VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombHI VG.Proof.Weierstrass.PPC64LE.TCombZ
  VG.Proof.Ecdsa.PPC64LE VG.Proof.Weierstrass.PPC64LE.Mont
open Spec.Weierstrass

theorem comb_lad : LadLayI p521Comb.L :=
  ladLayI p521_ok (gx := GX) (gy := GY) (by decide) (by decide) (by decide) (by decide)

theorem comb_layout : LayoutI p521Comb where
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

set_option exponentiation.threshold 1024 in
theorem comb_config (hC : Law Spec.P521.curve) :
    HConfigZ p521Comb Spec.P521.curve (ptN Spec.P521.curve Proof.P521.hcomb6P) hcomb6 2 p521.hbW where
  e := {
    layout := comb_layout
    fieldK := rfl
    fieldM := rfl
    modulus := modP p521_ok
    odd := p521_ok.p_odd
    unit := unitMod_pow_two p521_ok.p_odd _
    hamb := Proof.P521.hcomb6Ok hC
    one_lt := Nat.mod_lt _ (by decide)
    one := toM_one (unitMod_pow_two p521_ok.p_odd _)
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

set_option exponentiation.threshold 1024 in
theorem comb_words_eq : tableWords p521Comb Spec.P521.curve hcomb6 = p521CombWords := by
  unfold p521CombWords
  rfl

set_option exponentiation.threshold 1024 in
theorem comb_words_length : p521CombWords.length = 25344 := by
  unfold p521CombWords
  rw [tcombWords_length (H := 32) (J := 44) (by rfl) (by decide)]

theorem comb_writes_cover : ∀ w ∈ slW p521 [PT] ++ (p521.gAt, 16) :: (hPrepWf p521 ++ [(p521.hbW, 64 * (p521.n + 1))] ++
    ladWx p521Comb.L ++ slW p521 [RY]),
    ∃ v ∈ ladWp (ladderAt p521 GX GY) ++ genX p521, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by decide

set_option exponentiation.threshold 1024 in
/-- Every mixed addition of the comb is of distinct points
(`Proof.P521.hcomb6Safe`): `k mod n + c₀ < 2^528`. -/
theorem comb_safe : ∀ k < 2 ^ (8 * p521.C.len), (∀ f ∈ ([] : List (Nat × Nat × Nat)), k ≠ f.1) →
    HSafeZ p521.C (k % p521.C.n + p521.hC0 (p521Comb.w * 2 * p521Comb.J)) p521Comb.w 2 p521Comb.J True := by
  intro k _ _ _
  obtain hc0 : p521.hC0 (p521Comb.w * 2 * p521Comb.J) = Proof.P521.hc0 := rfl
  obtain hkn : k % Spec.P521.curve.n < Spec.P521.curve.n := Nat.mod_lt _ (by decide)
  obtain hn : Spec.P521.curve.n < 2 ^ 528 := by decide
  obtain e : (k % Spec.P521.curve.n + Proof.P521.hc0) % 2 ^ 528 = k % Spec.P521.curve.n + Proof.P521.hc0 :=
    Nat.mod_eq_of_lt (by unfold Proof.P521.hc0; omega_using [hkn, hn])
  rw [hc0]
  have h := Proof.P521.hcomb6Safe hkn
  rw [e] at h
  exact h

set_option exponentiation.threshold 1024 in
/-- `comb_safe` for `k mod n`. -/
theorem comb_safeR : ∀ k < p521.C.n,
    HSafeZ p521.C (k + p521.hC0 (p521Comb.w * 2 * p521Comb.J)) p521Comb.w 2 p521Comb.J True := fun k hk => by
  have h := comb_safe k (Nat.lt_of_lt_of_le hk (by decide)) (by simp)
  rwa [Nat.mod_eq_of_lt hk] at h

theorem comb_apart : ∀ w ∈ ladWx p521Comb.L, ∀ i ∈ [PT, ONEP],
    p521.sl i + 8 * p521.n ≤ w.1 ∨ w.1 + w.2 ≤ p521.sl i := by decide

set_option exponentiation.threshold 1024 in
/-- The comb as a generator, from `k < 2^(8 len)` in the slot `src`, with the
constants in place. -/
theorem comb_gen_ok (hC : Law Spec.P521.curve) {s : State} {base : Addr}
    (hw : WsReg s base) {g : Reg → BitVec 64} {lr : BitVec 64} (F' : Fixed p521 base g lr s.mem)
    {T : Addr} (ht : TableMem s T p521CombWords) (sym : s.syms p521Comb.tsym = T)
    (hd : Region.Disjoint ⟨T, 8 * p521CombWords.length⟩ ⟨base, 8192⟩)
    {src k : Nat} (hsrc1 : PT < src) (hsrc2 : src < 45) (hk : sv p521 base s src = k)
    (hkl : k < 2 ^ (8 * Spec.P521.curve.len)) :
    WP isa (p521.hGenZGFrom p521Comb 2 src p521CombRed) s (GeneratorPost p521 base k (G Spec.P521.curve) s) := by
  have eC : p521.C = Spec.P521.curve := rfl
  have ht' : TableMem s T (tableWords p521Comb p521.C hcomb6) := by
    rw [eC, comb_words_eq]; exact ht
  have hd' : Region.Disjoint ⟨T, 8 * (tableWords p521Comb p521.C hcomb6).length⟩ ⟨base, 8192⟩ := by
    rw [eC, comb_words_eq]; exact hd
  obtain hT := Proof.P521.hcomb6Ok hC
  exact hGenZGFrom_ok p521_ok (comb_config hC) hC (by unfold AM3; decide)
    (HSafe.of_prime hC hT.onP hT.dbl hT.ord (by unfold AM3; decide) VG.Proof.P521.n_prime (by decide) (by decide)) rfl rfl rfl rfl rfl comb_writes_cover
    (by decide) hsrc1 hsrc2 comb_apart (by decide) (by decide) (by decide) comb_safeR hw ht' sym hd'
    F'.zero (by unfold sv Cfg.mont; rw [F'.onep, Nat.one_mul]; rfl) F'.mn (ms := p521CombRed) (by decide) hk
    (Nat.lt_of_lt_of_le hkl (by decide))

set_option exponentiation.threshold 1024 in
/-- The comb as the generator of the stages after the setup and the
tables, from the table's words at `T`, apart from the working space. -/
theorem comb_generator_ok (hC : Law Spec.P521.curve) {A : Args} {s₀ : State}
    {base : Addr} {F : BitVec 64}
    {s : State} (S : St₁ p521 A s₀ base F s) {T : Addr} (ht : TableMem s T p521CombWords)
    (sym : s.syms p521Comb.tsym = T) (hd : Region.Disjoint ⟨T, 8 * p521CombWords.length⟩ ⟨base, 8192⟩) :
    WP isa mulGeneratorP521 s (GeneratorPost p521 base (kv p521 A s₀) (G Spec.P521.curve) s) :=
  comb_gen_ok hC S.ws S.fixed ht sym hd (by decide) (by decide) S.k
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (ofBytes_bytesAt_lt _ _ _))

/-- The memory of the witnesses with the table: the table at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
table). -/
@[irreducible] def combSatMem : Mem := constMem 0x100000 p521CombWords

theorem combSatMem_held : ∀ i < p521CombWords.length,
    combSatMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p521CombWords.getD i 0 := by
  unfold combSatMem
  exact constMem_held _ _ (by rw [comb_words_length]; omega_using [])

end VG.Proof.P521.PPC64LE
