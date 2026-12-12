module

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombH
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.MulG
import VerifiedGarbage.Proof.P384.Prime
import VerifiedGarbage.Proof.Weierstrass.Law3
public import VerifiedGarbage.Impl.Ecdsa.P384.PPC64LEComb
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.LadPow
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.Stages
import VerifiedGarbage.Proof.Ecdsa.PPC64LE.P384
public import VerifiedGarbage.Proof.P384.HComb4
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Weierstrass.BytesLen
public import VerifiedGarbage.Proof.Framework.ConstMem

/-!
# P-384's Hamburg comb on PPC64LE

The configuration the comb's proof takes (on the signature's layout: the
ladder's `R`, `a` and `3b`, zero at `ZERO`, `-y` in `ACC`, the bits of `B` in
the ladder's slots from `DX`), and the comb as the generator (`GeneratorPost`)
of the signature's and the public key's stages, from `k` in `K`
(`comb_generator_ok`), and of the verification's, from `u` in `XM`
(`comb_gen_ok`), from the table's words in memory.
-/

@[expose] public section

namespace VG.Proof.P384.PPC64LE

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Ecdsa.PPC64LE VG.Impl.P384
open VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE VG.Proof.Weierstrass.PPC64LE.Point
  VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH VG.Proof.Ecdsa.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Mont
open Spec.Weierstrass

theorem comb_layout : Layout p384Comb where
  point := ladPtLay p384_ok (by decide) (by decide) (gx := GX) (gy := GY) (by decide) (by decide)
  low := by decide
  al := by decide
  negApart := by decide
  zeroApart := by decide
  qAt := rfl

set_option exponentiation.threshold 512 in
theorem comb_config (hC : Law Spec.P384.curve) :
    HConfig p384Comb Spec.P384.curve (ptN Spec.P384.curve Proof.P384.hcombP) hcomb4 4 (p384.sl DX) where
  layout := comb_layout
  fieldK := rfl
  fieldM := rfl
  modulus := modP p384_ok
  odd := p384_ok.p_odd
  unit := unitMod_pow_two p384_ok.p_odd _
  hamb := (Proof.P384.hcomb4Ok hC).1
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

set_option exponentiation.threshold 512 in
theorem comb_words_eq : tableWords p384Comb Spec.P384.curve (hcomb4 ++ hcomb4S) = p384CombWords := by
  unfold p384CombWords
  rfl

set_option exponentiation.threshold 512 in
theorem comb_words_length : p384CombWords.length = 13056 := by
  unfold p384CombWords
  rw [tcombWords_length (H := 64) (J := 17) (by rfl) (by decide)]

theorem comb_writes_cover : ∀ w ∈ hPrepWf p384 ++ (p384.gAt, 16) :: writes p384Comb,
    ∃ v ∈ ladWp (ladderAt p384 GX GY) ++ genX p384, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by decide

set_option exponentiation.threshold 512 in
/-- The comb as a generator, from `k < 2^(8 len)` in the slot `src`, with the
constants in place. -/
theorem comb_gen_ok (hC : Law Spec.P384.curve) {s : State} {base : Addr} (hw : WsReg s base)
    {g : Reg → BitVec 64} {lr : BitVec 64} (F' : Fixed p384 base g lr s.mem)
    {T : Addr} (ht : TableMem s T p384CombWords) (sym : s.syms p384Comb.tsym = T)
    (hd : Region.Disjoint ⟨T, 8 * p384CombWords.length⟩ ⟨base, 8192⟩)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv p384 base s src = k)
    (hkl : k < 2 ^ (8 * Spec.P384.curve.len)) :
    WP isa (p384.hGenCG p384Comb 4 false src) s (GeneratorPost p384 base k (G Spec.P384.curve) s) := by
  have eC : p384.C = Spec.P384.curve := rfl
  have ht' : TableMem s T (tableWords p384Comb p384.C (hcomb4 ++ hcomb4S)) := by
    rw [eC, comb_words_eq]; exact ht
  have hd' : Region.Disjoint ⟨T, 8 * (tableWords p384Comb p384.C (hcomb4 ++ hcomb4S)).length⟩ ⟨base, 8192⟩ := by
    rw [eC, comb_words_eq]; exact hd
  obtain hT := (comb_config hC).hamb
  exact hGenCG_ok p384_ok (by decide) (comb_config hC) hC
    (VG.Proof.Weierstrass.HSafe.of_prime hC hT.onP hT.dbl hT.ord (by unfold AM3; decide)
      VG.Proof.P384.n_prime (by decide) (by decide)) (VG.Proof.P384.hcomb4Ok hC).2 (by decide) rfl rfl rfl rfl (by decide) comb_writes_cover (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hw ht' sym hd' F'.zero F'.ap F'.b3p hsrc1 hsrc2 hk F'.mn
    (fun h => nomatch h)
    (.inr ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; exact hkl, by decide⟩)

set_option exponentiation.threshold 512 in
/-- The comb as the generator of the stages after the setup and the
tables, from the table's words at `T`, apart from the working space. -/
theorem comb_generator_ok (hC : Law Spec.P384.curve) {A : Args} {s₀ : State} {base : Addr} {F : BitVec 64}
    {s : State} (S : St₁ p384 A s₀ base F s) {T : Addr} (ht : TableMem s T p384CombWords)
    (sym : s.syms p384Comb.tsym = T) (hd : Region.Disjoint ⟨T, 8 * p384CombWords.length⟩ ⟨base, 8192⟩) :
    WP isa mulGeneratorP384 s (GeneratorPost p384 base (kv p384 A s₀) (G Spec.P384.curve) s) :=
  comb_gen_ok hC S.ws S.fixed ht sym hd (by decide) (by decide) S.k
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (ofBytes_bytesAt_lt _ _ _))

/-- The memory of the witnesses with the table: the table at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
table). -/
@[irreducible] def combSatMem : Mem := constMem 0x100000 p384CombWords

theorem combSatMem_held : ∀ i < p384CombWords.length,
    combSatMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p384CombWords.getD i 0 := by
  unfold combSatMem
  exact constMem_held _ _ (by rw [comb_words_length]; omega_using [])

end VG.Proof.P384.PPC64LE
