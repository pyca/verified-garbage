module

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TComb
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.PPC64LEComb
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.LadPow
import VerifiedGarbage.Proof.Ecdsa.PPC64LE.BrainpoolP224r1
import VerifiedGarbage.Proof.Ecdsa.PPC64LE.Stages
import VerifiedGarbage.Proof.BrainpoolP224r1.Comb7
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Weierstrass.BytesLen
import VerifiedGarbage.Proof.BrainpoolP224r1.Comb7Shape
public import VerifiedGarbage.Proof.Framework.ConstMem

/-!
# brainpoolP224r1's seven-bit comb on PPC64LE

The configuration the comb's proof takes (on the signature's layout: the
ladder's `R`, `a`, `3b` and table of bits, zero at `ZERO`, `-y` in the
ladder's `T`), and the comb as the generator of the signature's and the
public key's stages (`GeneratorPost`), from the table's words in memory.
-/

@[expose] public section

namespace VG.Proof.BrainpoolP224r1.PPC64LE

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Ecdsa.PPC64LE VG.Impl.BrainpoolP224r1
open VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE VG.Proof.Weierstrass.PPC64LE.Point
  VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Ecdsa.PPC64LE
open Spec.Weierstrass

theorem comb_layout : Layout brainpoolp224r1Comb where
  point := ladPtLay brainpoolp224r1_ok (by decide) (by decide) (gx := GX) (gy := GY) (by decide) (by decide)
  low := by decide
  al := by decide
  negApart := by decide
  zeroApart := by decide
  qAt := rfl

theorem comb_config (hC : Law Spec.BrainpoolP224r1.curve) :
    Config brainpoolp224r1Comb Spec.BrainpoolP224r1.curve comb7x32 comb7Start32 where
  layout := comb_layout
  fieldK := rfl
  fieldM := rfl
  modulus := modP brainpoolp224r1_ok
  odd := brainpoolp224r1_ok.p_odd
  unit := unitMod_pow_two brainpoolp224r1_ok.p_odd _
  tables := Proof.BrainpoolP224r1.combOk7x32 hC
  one_lt := Nat.mod_lt _ (by decide)
  one := toM_one (unitMod_pow_two brainpoolp224r1_ok.p_odd _)
  startX := rfl
  startY := rfl
  w1 := by decide
  w9 := by decide
  J1 := by decide
  J15 := by decide
  startBits := by decide
  coverBits := by decide
  bitsOff := by decide
  row := by decide

theorem comb_words_eq : tableWords brainpoolp224r1Comb Spec.BrainpoolP224r1.curve comb7x32 = brainpoolp224r1CombWords := by
  unfold brainpoolp224r1CombWords
  rfl

theorem comb_words_length : brainpoolp224r1CombWords.length = 16384 := by
  unfold brainpoolp224r1CombWords
  rw [tcombWords_length (H := 64) Proof.BrainpoolP224r1.comb7x32_length Proof.BrainpoolP224r1.comb7x32_rows]

theorem comb_writes_cover : ∀ w ∈ writes brainpoolp224r1Comb, ∃ v ∈ ladWp (ladderAt brainpoolp224r1 GX GY) ++ genX brainpoolp224r1,
    v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by decide

/-- The comb as the generator of the stages after the setup and the
tables, from the table's words at `T`, apart from the working space. -/
theorem comb_generator_ok (hC : Law Spec.BrainpoolP224r1.curve) {A : Args} {s₀ : State} {base : Addr} {F : BitVec 64}
    {s : State} (S : St₁ brainpoolp224r1 A s₀ base F s) {T : Addr} (ht : TableMem s T brainpoolp224r1CombWords)
    (sym : s.syms brainpoolp224r1Comb.tsym = T) (hd : Region.Disjoint ⟨T, 8 * brainpoolp224r1CombWords.length⟩ ⟨base, 8192⟩) :
    WP isa mulGeneratorBrainpoolP224r1 s (GeneratorPost brainpoolp224r1 base (kv brainpoolp224r1 A s₀) (G Spec.BrainpoolP224r1.curve) s) := by
  have F' := S.fixed
  have ht' : TableMem s T (tableWords brainpoolp224r1Comb Spec.BrainpoolP224r1.curve comb7x32) := by
    rw [comb_words_eq]; exact ht
  have hd' : Region.Disjoint ⟨T, 8 * (tableWords brainpoolp224r1Comb Spec.BrainpoolP224r1.curve comb7x32).length⟩ ⟨base, 8192⟩ := by
    rw [comb_words_eq]; exact hd
  refine WP.mono (comb_ok brainpoolp224r1Comb (comb_config hC) hC brainpoolp224r1_ok.onG S.ws ht' sym hd'
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (ofBytes_bytesAt_lt _ _ _)) F'.zero
    (fun i hi => S.t₀ i (Nat.lt_of_lt_of_le hi (by decide))) F'.ap F'.b3p)
    fun t ⟨keep, unch, lt, rep⟩ => ⟨keep, unch.cover comb_writes_cover, lt, rep⟩

/-- The memory of the witnesses with the table: the table at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
table). -/
@[irreducible] def combSatMem : Mem := constMem 0x100000 brainpoolp224r1CombWords

theorem combSatMem_held : ∀ i < brainpoolp224r1CombWords.length,
    combSatMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = brainpoolp224r1CombWords.getD i 0 := by
  unfold combSatMem
  exact constMem_held _ _ (by rw [comb_words_length]; omega_using [])

end VG.Proof.BrainpoolP224r1.PPC64LE
