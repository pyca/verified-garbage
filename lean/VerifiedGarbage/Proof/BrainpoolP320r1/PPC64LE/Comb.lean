module

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombT
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.MulGT
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.PPC64LEComb
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.LadPow
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.Stages
import VerifiedGarbage.Proof.Ecdsa.PPC64LE.BrainpoolP320r1
public import VerifiedGarbage.Proof.BrainpoolP320r1.HCombT
import VerifiedGarbage.Proof.BrainpoolP320r1.Prime
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Weierstrass.BytesLen
public import VerifiedGarbage.Proof.Framework.ConstMem

/-!
# brainpoolp320r1's Hamburg comb with a top comb on PPC64LE

The configuration the comb's proof takes (on the signature's layout: the
ladder's `R`, `a` and `3b`, zero at `ZERO`, `-y` in `ACC`, the bits of `B` in
the ladder's slots from `DX`), and the comb as the generator (`GeneratorPost`)
of the signature's and the public key's stages, from `k` in `K`
(`comb_generator_ok`), and of the verification's, from `u` in `XM`
(`comb_gen_ok`), from the table's words in memory.
-/

@[expose] public section

namespace VG.Proof.BrainpoolP320r1.PPC64LE

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Ecdsa.PPC64LE VG.Impl.BrainpoolP320r1
open VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE VG.Proof.Weierstrass.PPC64LE.Point
  VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH VG.Proof.Ecdsa.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TCombT
open Spec.Weierstrass

theorem comb_layout : Layout brainpoolp320r1Comb where
  point := ladPtLay brainpoolp320r1_ok (by decide) (by decide) (gx := GX) (gy := GY) (by decide) (by decide)
  low := by decide
  al := by decide
  negApart := by decide
  zeroApart := by decide
  qAt := rfl

theorem comb_layoutT : Layout (brainpoolp320r1Comb.topK 8) where
  point := ladPtLay brainpoolp320r1_ok (by decide) (by decide) (gx := GX) (gy := GY) (by decide) (by decide)
  low := by decide
  al := by decide
  negApart := by decide
  zeroApart := by decide
  qAt := rfl

theorem comb_rows (hC : Law Spec.BrainpoolP320r1.curve) :
    HambOk Spec.BrainpoolP320r1.curve (ptN Spec.BrainpoolP320r1.curve Proof.BrainpoolP320r1.hcombP) 12 6 4 hcombT ∧
      HRows Spec.BrainpoolP320r1.curve (zmul (2 ^ (12 * 6 * 4)) (ptN Spec.BrainpoolP320r1.curve Proof.BrainpoolP320r1.hcombP)) 1 8 4 [hcombTTop] :=
  Proof.BrainpoolP320r1.hcombTRows hC

set_option exponentiation.threshold 512 in
theorem comb_top (hC : Law Spec.BrainpoolP320r1.curve) :
    STopT brainpoolp320r1Comb Spec.BrainpoolP320r1.curve (ptN Spec.BrainpoolP320r1.curve Proof.BrainpoolP320r1.hcombP) hcombT hcombTTop 4
      (brainpoolp320r1.sl DX) 8 where
  cfg := {
    layout := comb_layout
    fieldK := rfl
    fieldM := rfl
    modulus := modP brainpoolp320r1_ok
    odd := brainpoolp320r1_ok.p_odd
    unit := unitMod_pow_two brainpoolp320r1_ok.p_odd _
    hamb := (comb_rows hC).1
    one_lt := Nat.mod_lt _ (by decide)
    one := toM_one (unitMod_pow_two brainpoolp320r1_ok.p_odd _)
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
    modulus := modP brainpoolp320r1_ok
    unit := unitMod_pow_two brainpoolp320r1_ok.p_odd _
    one_lt := Nat.mod_lt _ (by decide)
    one := toM_one (unitMod_pow_two brainpoolp320r1_ok.p_odd _)
    w2 := by decide
    w9 := by decide
    J15 := by decide
    ws15 := by decide
    bitsEnd := by decide
    bitsApart := by decide
    row := by decide }
  lw := rfl
  row := {
    rows := (comb_rows hC).2
    w1 := by decide
    dvd := by decide
    row15 := by decide }

set_option exponentiation.threshold 512 in
theorem comb_words_eq : tableWords brainpoolp320r1Comb Spec.BrainpoolP320r1.curve (hcombT ++ [hcombTTop]) = brainpoolp320r1CombWords := by
  unfold brainpoolp320r1CombWords
  rfl

set_option exponentiation.threshold 512 in
theorem comb_words_length : brainpoolp320r1CombWords.length = 5120 := by
  rw [← comb_words_eq, TCombC.tableWords_append, List.length_append, tableWords, tableWords,
    tcombWords_length (H := 32) (J := 12) (by decide) (by decide),
    tcombWords_length (H := 128) (J := 1) rfl (by decide +kernel)]
  rfl

set_option exponentiation.threshold 512 in
theorem comb_writes_cover : ∀ w ∈ [(brainpoolp320r1.sl DX, 8 * brainpoolp320r1.n)] ++ (brainpoolp320r1.gAt, 24) ::
    (hPrepWf brainpoolp320r1 ++ writes brainpoolp320r1Comb),
    ∃ v ∈ ladWp (ladderAt brainpoolp320r1 GX GY) ++ genX brainpoolp320r1, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by decide

set_option exponentiation.threshold 512 in
/-- The comb as a generator, from `k < 2^(8 len)` in the slot `src`, with the
constants in place. -/
theorem comb_gen_ok (hC : Law Spec.BrainpoolP320r1.curve) {s : State} {base : Addr} (hw : WsReg s base)
    {g : Reg → BitVec 64} {lr : BitVec 64} (F' : Fixed brainpoolp320r1 base g lr s.mem)
    {T : Addr} (ht : TableMem s T brainpoolp320r1CombWords) (sym : s.syms brainpoolp320r1Comb.tsym = T)
    (hd : Region.Disjoint ⟨T, 8 * brainpoolp320r1CombWords.length⟩ ⟨base, 8192⟩)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv brainpoolp320r1 base s src = k)
    (hkl : k < 2 ^ (8 * Spec.BrainpoolP320r1.curve.len)) :
    WP isa (brainpoolp320r1.hGenTLFrom brainpoolp320r1Comb 8 4 0 src) s (GeneratorPost brainpoolp320r1 base k (G Spec.BrainpoolP320r1.curve) s) := by
  have eC : brainpoolp320r1.C = Spec.BrainpoolP320r1.curve := rfl
  have ht' : TableMem s T (tableWords brainpoolp320r1Comb brainpoolp320r1.C (hcombT ++ [hcombTTop])) := by
    rw [eC, comb_words_eq]; exact ht
  have hd' : Region.Disjoint ⟨T, 8 * (tableWords brainpoolp320r1Comb brainpoolp320r1.C (hcombT ++ [hcombTTop])).length⟩ ⟨base, 8192⟩ := by
    rw [eC, comb_words_eq]; exact hd
  exact hGenTLFrom_ok brainpoolp320r1_ok (by decide) (comb_top hC) hC Proof.BrainpoolP320r1.n_prime Proof.BrainpoolP320r1.hcombTSafe (by decide)
    rfl rfl rfl rfl (by decide) comb_writes_cover (by decide) (by decide)
    hw ht' sym hd' F'.zero F'.ap F'.b3p hsrc1 hsrc2 hk F'.mn
    (Nat.lt_of_lt_of_le hkl (by decide))

set_option exponentiation.threshold 512 in
/-- The comb as the generator of the stages after the setup and the
tables, from the table's words at `T`, apart from the working space. -/
theorem comb_generator_ok (hC : Law Spec.BrainpoolP320r1.curve) {A : Args} {s₀ : State} {base : Addr} {F : BitVec 64}
    {s : State} (S : St₀ brainpoolp320r1 A s₀ base F s) {T : Addr} (ht : TableMem s T brainpoolp320r1CombWords)
    (sym : s.syms brainpoolp320r1Comb.tsym = T) (hd : Region.Disjoint ⟨T, 8 * brainpoolp320r1CombWords.length⟩ ⟨base, 8192⟩) :
    WP isa mulGeneratorBrainpoolP320r1 s (GeneratorPost brainpoolp320r1 base (kv brainpoolp320r1 A s₀) (G Spec.BrainpoolP320r1.curve) s) :=
  comb_gen_ok hC S.ws S.fixed ht sym hd (by decide) (by decide) S.k
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (ofBytes_bytesAt_lt _ _ _))

/-- The memory of the witnesses with the table: the table at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
table). -/
@[irreducible] def combSatMem : Mem := constMem 0x100000 brainpoolp320r1CombWords

theorem combSatMem_held : ∀ i < brainpoolp320r1CombWords.length,
    combSatMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = brainpoolp320r1CombWords.getD i 0 := by
  unfold combSatMem
  exact constMem_held _ _ (by rw [comb_words_length]; omega_using [])

end VG.Proof.BrainpoolP320r1.PPC64LE
