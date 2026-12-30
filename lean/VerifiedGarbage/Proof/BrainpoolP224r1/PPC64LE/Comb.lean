module

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombT
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.MulGT
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.PPC64LEComb
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.LadPow
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.Stages
import VerifiedGarbage.Proof.Ecdsa.PPC64LE.BrainpoolP224r1
public import VerifiedGarbage.Proof.BrainpoolP224r1.HComb4T
import VerifiedGarbage.Proof.BrainpoolP224r1.Prime
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Weierstrass.BytesLen
public import VerifiedGarbage.Proof.Framework.ConstMem

/-!
# brainpoolp224r1's Hamburg comb with a top comb on PPC64LE

The configuration the comb's proof takes (on the signature's layout: the
ladder's `R`, `a` and `3b`, zero at `ZERO`, `-y` in `ACC`, the bits of `B` in
the ladder's slots from `DX`), and the comb as the generator (`GeneratorPost`)
of the signature's and the public key's stages, from `k` in `K`
(`comb_generator_ok`), and of the verification's, from `u` in `XM`
(`comb_gen_ok`), from the table's words in memory.
-/

@[expose] public section

namespace VG.Proof.BrainpoolP224r1.PPC64LE

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Ecdsa.PPC64LE VG.Impl.BrainpoolP224r1
open VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE VG.Proof.Weierstrass.PPC64LE.Point
  VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH VG.Proof.Ecdsa.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TCombT
open Spec.Weierstrass

theorem comb_layout : Layout brainpoolp224r1Comb where
  point := ladPtLay brainpoolp224r1_ok (by decide) (by decide) (gx := GX) (gy := GY) (by decide) (by decide)
  low := by decide
  al := by decide
  negApart := by decide
  zeroApart := by decide
  qAt := rfl

theorem comb_layoutT : Layout (brainpoolp224r1Comb.topK 3) where
  point := ladPtLay brainpoolp224r1_ok (by decide) (by decide) (gx := GX) (gy := GY) (by decide) (by decide)
  low := by decide
  al := by decide
  negApart := by decide
  zeroApart := by decide
  qAt := rfl

theorem comb_rows (hC : Law Spec.BrainpoolP224r1.curve) :
    HambOk Spec.BrainpoolP224r1.curve (ptN Spec.BrainpoolP224r1.curve Proof.BrainpoolP224r1.hcomb4TP) 9 6 4 hcomb4T ∧
      HRows Spec.BrainpoolP224r1.curve (zmul (2 ^ (9 * 6 * 4)) (ptN Spec.BrainpoolP224r1.curve Proof.BrainpoolP224r1.hcomb4TP)) 1 3 4 [hcomb4TTop] :=
  Proof.BrainpoolP224r1.hcomb4TRows hC

theorem comb_top (hC : Law Spec.BrainpoolP224r1.curve) :
    STopT brainpoolp224r1Comb Spec.BrainpoolP224r1.curve (ptN Spec.BrainpoolP224r1.curve Proof.BrainpoolP224r1.hcomb4TP) hcomb4T hcomb4TTop 4
      (brainpoolp224r1.sl DX) 3 where
  cfg := {
    layout := comb_layout
    fieldK := rfl
    fieldM := rfl
    modulus := modP brainpoolp224r1_ok
    odd := brainpoolp224r1_ok.p_odd
    unit := unitMod_pow_two brainpoolp224r1_ok.p_odd _
    hamb := (comb_rows hC).1
    one_lt := Nat.mod_lt _ (by decide)
    one := toM_one (unitMod_pow_two brainpoolp224r1_ok.p_odd _)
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
    modulus := modP brainpoolp224r1_ok
    unit := unitMod_pow_two brainpoolp224r1_ok.p_odd _
    one_lt := Nat.mod_lt _ (by decide)
    one := toM_one (unitMod_pow_two brainpoolp224r1_ok.p_odd _)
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

theorem comb_words_eq : tableWords brainpoolp224r1Comb Spec.BrainpoolP224r1.curve (hcomb4T ++ [hcomb4TTop]) = brainpoolp224r1CombWords := by
  unfold brainpoolp224r1CombWords
  rfl

theorem comb_words_length : brainpoolp224r1CombWords.length = 2336 := by
  rw [← comb_words_eq, TCombC.tableWords_append, List.length_append, tableWords, tableWords,
    tcombWords_length (H := 32) (J := 9) (by decide) (by decide),
    tcombWords_length (H := 4) (J := 1) rfl (by decide +kernel)]
  rfl

theorem comb_writes_cover : ∀ w ∈ [(brainpoolp224r1.sl DX, 8 * brainpoolp224r1.n)] ++ (brainpoolp224r1.gAt, 24) ::
    (hPrepWf brainpoolp224r1 ++ writes brainpoolp224r1Comb),
    ∃ v ∈ ladWp (ladderAt brainpoolp224r1 GX GY) ++ genX brainpoolp224r1, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by decide

/-- The comb as a generator, from `k < 2^(8 len)` in the slot `src`, with the
constants in place. -/
theorem comb_gen_ok (hC : Law Spec.BrainpoolP224r1.curve) {s : State} {base : Addr} (hw : WsReg s base)
    {g : Reg → BitVec 64} {lr : BitVec 64} (F' : Fixed brainpoolp224r1 base g lr s.mem)
    {T : Addr} (ht : TableMem s T brainpoolp224r1CombWords) (sym : s.syms brainpoolp224r1Comb.tsym = T)
    (hd : Region.Disjoint ⟨T, 8 * brainpoolp224r1CombWords.length⟩ ⟨base, 8192⟩)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv brainpoolp224r1 base s src = k)
    (hkl : k < 2 ^ (8 * Spec.BrainpoolP224r1.curve.len)) :
    WP isa (brainpoolp224r1.hGenTLFrom brainpoolp224r1Comb 3 4 2 src) s (GeneratorPost brainpoolp224r1 base k (G Spec.BrainpoolP224r1.curve) s) := by
  have eC : brainpoolp224r1.C = Spec.BrainpoolP224r1.curve := rfl
  have ht' : TableMem s T (tableWords brainpoolp224r1Comb brainpoolp224r1.C (hcomb4T ++ [hcomb4TTop])) := by
    rw [eC, comb_words_eq]; exact ht
  have hd' : Region.Disjoint ⟨T, 8 * (tableWords brainpoolp224r1Comb brainpoolp224r1.C (hcomb4T ++ [hcomb4TTop])).length⟩ ⟨base, 8192⟩ := by
    rw [eC, comb_words_eq]; exact hd
  exact hGenTLFrom_ok brainpoolp224r1_ok (by decide) (comb_top hC) hC Proof.BrainpoolP224r1.n_prime Proof.BrainpoolP224r1.hcomb4TSafe (by decide)
    rfl rfl rfl rfl (by decide) comb_writes_cover (by decide) (by decide)
    hw ht' sym hd' F'.zero F'.ap F'.b3p hsrc1 hsrc2 hk F'.mn
    (Nat.lt_of_lt_of_le hkl (by decide))

/-- The comb as the generator of the stages after the setup and the
tables, from the table's words at `T`, apart from the working space. -/
theorem comb_generator_ok (hC : Law Spec.BrainpoolP224r1.curve) {A : Args} {s₀ : State} {base : Addr} {F : BitVec 64}
    {s : State} (S : St₀ brainpoolp224r1 A s₀ base F s) {T : Addr} (ht : TableMem s T brainpoolp224r1CombWords)
    (sym : s.syms brainpoolp224r1Comb.tsym = T) (hd : Region.Disjoint ⟨T, 8 * brainpoolp224r1CombWords.length⟩ ⟨base, 8192⟩) :
    WP isa mulGeneratorBrainpoolP224r1 s (GeneratorPost brainpoolp224r1 base (kv brainpoolp224r1 A s₀) (G Spec.BrainpoolP224r1.curve) s) :=
  comb_gen_ok hC S.ws S.fixed ht sym hd (by decide) (by decide) S.k
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (ofBytes_bytesAt_lt _ _ _))

/-- The memory of the witnesses with the table: the table at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
table). -/
@[irreducible] def combSatMem : Mem := constMem 0x100000 brainpoolp224r1CombWords

theorem combSatMem_held : ∀ i < brainpoolp224r1CombWords.length,
    combSatMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = brainpoolp224r1CombWords.getD i 0 := by
  unfold combSatMem
  exact constMem_held _ _ (by rw [comb_words_length]; omega_using [])

end VG.Proof.BrainpoolP224r1.PPC64LE
