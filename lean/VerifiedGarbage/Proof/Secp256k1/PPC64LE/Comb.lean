module

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombS
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.MulGS
public import VerifiedGarbage.Impl.Ecdsa.Secp256k1.PPC64LEComb
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.LadPow
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.Stages
import VerifiedGarbage.Proof.Ecdsa.PPC64LE.Secp256k1
public import VerifiedGarbage.Proof.Secp256k1.HComb2
import VerifiedGarbage.Proof.Secp256k1.Prime
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Weierstrass.BytesLen
public import VerifiedGarbage.Proof.Framework.ConstMem

/-!
# secp256k1's Hamburg comb of one accumulator on PPC64LE

The configuration the comb's proof takes (on the signature's layout: the
ladder's `R`, `a` and `3b`, zero at `ZERO`, `-y` in `ACC`, the bits of `B` in
the ladder's slots from `DX`), and the comb as the generator (`GeneratorPost`)
of the signature's and the public key's stages, from `k` in `K`
(`comb_generator_ok`), and of the verification's, from `u` in `XM`
(`comb_gen_ok`), from the table's words in memory.
-/

@[expose] public section

namespace VG.Proof.Secp256k1.PPC64LE

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Ecdsa.PPC64LE VG.Impl.Secp256k1
open VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE VG.Proof.Weierstrass.PPC64LE.Point
  VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH VG.Proof.Ecdsa.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TCombS
open Spec.Weierstrass

theorem comb_layout : Layout secp256k1Comb where
  point := ladPtLay secp256k1_ok (by decide) (by decide) (gx := GX) (gy := GY) (by decide) (by decide)
  low := by decide
  al := by decide
  negApart := by decide
  zeroApart := by decide
  qAt := rfl

theorem comb_layoutT : Layout (secp256k1Comb.topK 2) where
  point := ladPtLay secp256k1_ok (by decide) (by decide) (gx := GX) (gy := GY) (by decide) (by decide)
  low := by decide
  al := by decide
  negApart := by decide
  zeroApart := by decide
  qAt := rfl

theorem comb_spec : Proof.Secp256k1.hcomb2Spec = sSpec 6 21 2 := by decide

theorem comb_rows (hC : Law Spec.Secp256k1.curve) :
    GRows Spec.Secp256k1.curve (ptN Spec.Secp256k1.curve Proof.Secp256k1.hcomb2P) (sSpec 6 21 2) hcomb2 := by
  rw [← comb_spec]; exact Proof.Secp256k1.hcomb2Rows hC

theorem comb_top (hC : Law Spec.Secp256k1.curve) :
    STop secp256k1Comb Spec.Secp256k1.curve (ptN Spec.Secp256k1.curve Proof.Secp256k1.hcomb2P) hcomb2
      (secp256k1.sl DX) 2 where
  cfg := {
    layout := comb_layout
    fieldK := rfl
    fieldM := rfl
    modulus := modP secp256k1_ok
    odd := secp256k1_ok.p_odd
    unit := unitMod_pow_two secp256k1_ok.p_odd _
    hamb := hambOk_of_gRows (comb_rows hC)
    one_lt := Nat.mod_lt _ (by decide)
    one := toM_one (unitMod_pow_two secp256k1_ok.p_odd _)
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
    modulus := modP secp256k1_ok
    unit := unitMod_pow_two secp256k1_ok.p_odd _
    one_lt := Nat.mod_lt _ (by decide)
    one := toM_one (unitMod_pow_two secp256k1_ok.p_odd _)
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

theorem comb_words_eq : tableWords secp256k1Comb Spec.Secp256k1.curve hcomb2 = secp256k1CombWords := by
  unfold secp256k1CombWords
  rfl

theorem comb_words_length : secp256k1CombWords.length = 5392 := by
  have hl : hcomb2.length = 21 + 1 := by decide
  rw [← comb_words_eq, take_getD_eq (d := []) hl, TCombC.tableWords_append, List.length_append, tableWords, tableWords,
    tcombWords_length (H := 32) (J := 21) (by decide) (by decide),
    tcombWords_length (H := 2) (J := 1) rfl (by decide)]
  rfl

theorem comb_writes_cover : ∀ w ∈ hPrepWf secp256k1 ++ (secp256k1.gAt, 16) :: writes secp256k1Comb,
    ∃ v ∈ ladWp (ladderAt secp256k1 GX GY) ++ genX secp256k1, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by decide

/-- No scalar below `n` makes the comb's last addition exceptional. -/
theorem comb_last :
    evCheck Spec.Secp256k1.curve.n ((2 ^ (2 * (6 * 21 + 2)) - 1 - Spec.Secp256k1.curve.n) / 2) 6
      (fun e => 2 * evDig 6 0 e) ((Spec.Secp256k1.curve.n + 1) / 2 : Nat) = true := by
  decide +kernel

/-- The comb as a generator, from `k < 2^(8 len)` in the slot `src`, with the
constants in place. -/
theorem comb_gen_ok (hC : Law Spec.Secp256k1.curve) {s : State} {base : Addr} (hw : WsReg s base)
    {g : Reg → BitVec 64} {lr : BitVec 64} (F' : Fixed secp256k1 base g lr s.mem)
    {T : Addr} (ht : TableMem s T secp256k1CombWords) (sym : s.syms secp256k1Comb.tsym = T)
    (hd : Region.Disjoint ⟨T, 8 * secp256k1CombWords.length⟩ ⟨base, 8192⟩)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv secp256k1 base s src = k)
    (hkl : k < 2 ^ (8 * Spec.Secp256k1.curve.len)) :
    WP isa (secp256k1.hGenSG secp256k1Comb 2 src) s (GeneratorPost secp256k1 base k (G Spec.Secp256k1.curve) s) := by
  have eC : secp256k1.C = Spec.Secp256k1.curve := rfl
  have ht' : TableMem s T (tableWords secp256k1Comb secp256k1.C hcomb2) := by
    rw [eC, comb_words_eq]; exact ht
  have hd' : Region.Disjoint ⟨T, 8 * (tableWords secp256k1Comb secp256k1.C hcomb2).length⟩ ⟨base, 8192⟩ := by
    rw [eC, comb_words_eq]; exact hd
  obtain hT := comb_top hC
  exact hGenSG_ok secp256k1_ok (by decide) hT hC
    (SSafe.of_prime hC hT.rows.onP hT.rows.dbl hT.rows.ord Proof.Secp256k1.n_prime (by decide) (by decide))
    (by rw [CombForm.ofA, ite_eq_left (by decide)]; nofun)
    (fun k' hk' => lastSafe_of_evCheck (by decide) (by decide) (by decide) (by decide) comb_last hk')
    rfl rfl rfl rfl (by decide) comb_writes_cover (by decide) (by decide) (by decide) (by decide) (by decide)
    hw ht' sym hd' F'.zero F'.ap F'.b3p hsrc1 hsrc2 hk F'.mn
    (Nat.lt_of_lt_of_le hkl (by decide))

/-- The comb as the generator of the stages after the setup and the
tables, from the table's words at `T`, apart from the working space. -/
theorem comb_generator_ok (hC : Law Spec.Secp256k1.curve) {A : Args} {s₀ : State} {base : Addr} {F : BitVec 64}
    {s : State} (S : St₁ secp256k1 A s₀ base F s) {T : Addr} (ht : TableMem s T secp256k1CombWords)
    (sym : s.syms secp256k1Comb.tsym = T) (hd : Region.Disjoint ⟨T, 8 * secp256k1CombWords.length⟩ ⟨base, 8192⟩) :
    WP isa mulGeneratorSecp256k1 s (GeneratorPost secp256k1 base (kv secp256k1 A s₀) (G Spec.Secp256k1.curve) s) :=
  comb_gen_ok hC S.ws S.fixed ht sym hd (by decide) (by decide) S.k
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (ofBytes_bytesAt_lt _ _ _))

/-- The memory of the witnesses with the table: the table at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
table). -/
@[irreducible] def combSatMem : Mem := constMem 0x100000 secp256k1CombWords

theorem combSatMem_held : ∀ i < secp256k1CombWords.length,
    combSatMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = secp256k1CombWords.getD i 0 := by
  unfold combSatMem
  exact constMem_held _ _ (by rw [comb_words_length]; omega_using [])

end VG.Proof.Secp256k1.PPC64LE
