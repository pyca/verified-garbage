module

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombS
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.MulGS
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP384r1.PPC64LEComb
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.LadPow
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.Stages
import VerifiedGarbage.Proof.Ecdsa.PPC64LE.BrainpoolP384r1
public import VerifiedGarbage.Proof.BrainpoolP384r1.HComb2
import VerifiedGarbage.Proof.BrainpoolP384r1.Prime
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Weierstrass.BytesLen
public import VerifiedGarbage.Proof.Framework.ConstMem

/-!
# brainpoolp384r1's Hamburg comb of one accumulator on PPC64LE

The configuration the comb's proof takes (on the signature's layout: the
ladder's `R`, `a` and `3b`, zero at `ZERO`, `-y` in `ACC`, the bits of `B` in
the ladder's slots from `DX`), and the comb as the generator (`GeneratorPost`)
of the signature's and the public key's stages, from `k` in `K`
(`comb_generator_ok`), and of the verification's, from `u` in `XM`
(`comb_gen_ok`), from the table's words in memory.
-/

@[expose] public section

namespace VG.Proof.BrainpoolP384r1.PPC64LE

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Ecdsa.PPC64LE VG.Impl.BrainpoolP384r1
open VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE VG.Proof.Weierstrass.PPC64LE.Point
  VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH VG.Proof.Ecdsa.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TCombS
open Spec.Weierstrass

theorem comb_layout : Layout brainpoolp384r1Comb where
  point := ladPtLay brainpoolp384r1_ok (by decide) (by decide) (gx := GX) (gy := GY) (by decide) (by decide)
  low := by decide
  al := by decide
  negApart := by decide
  zeroApart := by decide
  qAt := rfl

theorem comb_layoutT : Layout (brainpoolp384r1Comb.topK 6) where
  point := ladPtLay brainpoolp384r1_ok (by decide) (by decide) (gx := GX) (gy := GY) (by decide) (by decide)
  low := by decide
  al := by decide
  negApart := by decide
  zeroApart := by decide
  qAt := rfl

theorem comb_spec : Proof.BrainpoolP384r1.hcomb2Spec = sSpec 6 31 6 := by decide

set_option exponentiation.threshold 512 in
theorem comb_rows (hC : Law Spec.BrainpoolP384r1.curve) :
    GRows Spec.BrainpoolP384r1.curve (ptN Spec.BrainpoolP384r1.curve Proof.BrainpoolP384r1.hcomb2P) (sSpec 6 31 6) hcomb2 := by
  rw [← comb_spec]; exact Proof.BrainpoolP384r1.hcomb2Rows hC

set_option exponentiation.threshold 512 in
theorem comb_top (hC : Law Spec.BrainpoolP384r1.curve) :
    STop brainpoolp384r1Comb Spec.BrainpoolP384r1.curve (ptN Spec.BrainpoolP384r1.curve Proof.BrainpoolP384r1.hcomb2P) hcomb2
      (brainpoolp384r1.sl DX) 6 where
  cfg := {
    layout := comb_layout
    fieldK := rfl
    fieldM := rfl
    modulus := modP brainpoolp384r1_ok
    odd := brainpoolp384r1_ok.p_odd
    unit := unitMod_pow_two brainpoolp384r1_ok.p_odd _
    hamb := hambOk_of_gRows (comb_rows hC)
    one_lt := Nat.mod_lt _ (by decide)
    one := toM_one (unitMod_pow_two brainpoolp384r1_ok.p_odd _)
    w2 := by decide
    w9 := by decide
    st1 := by decide
    J2 := by decide
    J15 := by decide
    ws15 := by decide
    bitsEnd := by decide
    bitsApart := by decide
    row := by decide }
  top := {
    layout := comb_layoutT
    fieldK := rfl
    fieldM := rfl
    modulus := modP brainpoolp384r1_ok
    unit := unitMod_pow_two brainpoolp384r1_ok.p_odd _
    one_lt := Nat.mod_lt _ (by decide)
    one := toM_one (unitMod_pow_two brainpoolp384r1_ok.p_odd _)
    w2 := by decide
    w9 := by decide
    J15 := by decide
    ws15 := by decide
    bitsEnd := by decide
    bitsApart := by decide
    row := by decide }
  lw := rfl
  rows := comb_rows hC
  w1 := by decide
  ww := by decide
  row15 := by decide

set_option exponentiation.threshold 512 in
theorem comb_words_eq : tableWords brainpoolp384r1Comb Spec.BrainpoolP384r1.curve hcomb2 = brainpoolp384r1CombWords := by
  unfold brainpoolp384r1CombWords
  rfl

set_option exponentiation.threshold 512 in
theorem comb_words_length : brainpoolp384r1CombWords.length = 12288 := by
  have hl : hcomb2.length = 31 + 1 := by decide
  rw [← comb_words_eq, take_getD_eq (d := []) hl, TCombC.tableWords_append, List.length_append, tableWords, tableWords,
    tcombWords_length (H := 32) (J := 31) (by decide) (by decide),
    tcombWords_length (H := 32) (J := 1) rfl (by decide)]
  rfl

set_option exponentiation.threshold 512 in
theorem comb_writes_cover : ∀ w ∈ hPrepWf brainpoolp384r1 ++ (brainpoolp384r1.gAt, 16) :: writes brainpoolp384r1Comb,
    ∃ v ∈ ladWp (ladderAt brainpoolp384r1 GX GY) ++ genX brainpoolp384r1, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by decide

set_option exponentiation.threshold 512 in
/-- No scalar below `n` makes the comb's last addition exceptional. -/
theorem comb_last :
    evCheck Spec.BrainpoolP384r1.curve.n ((2 ^ (2 * (6 * 31 + 6)) - 1 - Spec.BrainpoolP384r1.curve.n) / 2) 6
      (fun e => 2 * evDig 6 0 e) ((Spec.BrainpoolP384r1.curve.n + 1) / 2 : Nat) = true := by
  decide +kernel

set_option exponentiation.threshold 512 in
/-- The comb as a generator, from `k < 2^(8 len)` in the slot `src`, with the
constants in place. -/
theorem comb_gen_ok (hC : Law Spec.BrainpoolP384r1.curve) {s : State} {base : Addr} (hw : WsReg s base)
    {g : Reg → BitVec 64} {lr : BitVec 64} (F' : Fixed brainpoolp384r1 base g lr s.mem)
    {T : Addr} (ht : TableMem s T brainpoolp384r1CombWords) (sym : s.syms brainpoolp384r1Comb.tsym = T)
    (hd : Region.Disjoint ⟨T, 8 * brainpoolp384r1CombWords.length⟩ ⟨base, 8192⟩)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv brainpoolp384r1 base s src = k)
    (hkl : k < 2 ^ (8 * Spec.BrainpoolP384r1.curve.len)) :
    WP isa (brainpoolp384r1.hGenSG brainpoolp384r1Comb 6 src) s (GeneratorPost brainpoolp384r1 base k (G Spec.BrainpoolP384r1.curve) s) := by
  have eC : brainpoolp384r1.C = Spec.BrainpoolP384r1.curve := rfl
  have ht' : TableMem s T (tableWords brainpoolp384r1Comb brainpoolp384r1.C hcomb2) := by
    rw [eC, comb_words_eq]; exact ht
  have hd' : Region.Disjoint ⟨T, 8 * (tableWords brainpoolp384r1Comb brainpoolp384r1.C hcomb2).length⟩ ⟨base, 8192⟩ := by
    rw [eC, comb_words_eq]; exact hd
  obtain hT := comb_top hC
  exact hGenSG_ok brainpoolp384r1_ok (by decide) hT hC
    (SSafe.of_prime hC hT.rows.onP hT.rows.dbl hT.rows.ord Proof.BrainpoolP384r1.n_prime (by decide) (by decide))
    (by rw [CombForm.ofA, ite_eq_right (by decide), ite_eq_right (by decide)]; nofun)
    (fun k' hk' => lastSafe_of_evCheck (by decide) (by decide) (by decide) (by decide) comb_last hk')
    rfl rfl rfl rfl (by decide) comb_writes_cover (by decide) (by decide) (by decide) (by decide) (by decide)
    hw ht' sym hd' F'.zero F'.ap F'.b3p hsrc1 hsrc2 hk F'.mn
    (Nat.lt_of_lt_of_le hkl (by decide))

set_option exponentiation.threshold 512 in
/-- The comb as the generator of the stages after the setup and the
tables, from the table's words at `T`, apart from the working space. -/
theorem comb_generator_ok (hC : Law Spec.BrainpoolP384r1.curve) {A : Args} {s₀ : State} {base : Addr} {F : BitVec 64}
    {s : State} (S : St₁ brainpoolp384r1 A s₀ base F s) {T : Addr} (ht : TableMem s T brainpoolp384r1CombWords)
    (sym : s.syms brainpoolp384r1Comb.tsym = T) (hd : Region.Disjoint ⟨T, 8 * brainpoolp384r1CombWords.length⟩ ⟨base, 8192⟩) :
    WP isa mulGeneratorBrainpoolP384r1 s (GeneratorPost brainpoolp384r1 base (kv brainpoolp384r1 A s₀) (G Spec.BrainpoolP384r1.curve) s) :=
  comb_gen_ok hC S.ws S.fixed ht sym hd (by decide) (by decide) S.k
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (ofBytes_bytesAt_lt _ _ _))

/-- The memory of the witnesses with the table: the table at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
table). -/
@[irreducible] def combSatMem : Mem := constMem 0x100000 brainpoolp384r1CombWords

theorem combSatMem_held : ∀ i < brainpoolp384r1CombWords.length,
    combSatMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = brainpoolp384r1CombWords.getD i 0 := by
  unfold combSatMem
  exact constMem_held _ _ (by rw [comb_words_length]; omega_using [])

end VG.Proof.BrainpoolP384r1.PPC64LE
