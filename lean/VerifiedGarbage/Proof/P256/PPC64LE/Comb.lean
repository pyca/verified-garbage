module

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombS
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.MulGS
public import VerifiedGarbage.Impl.Ecdsa.P256.PPC64LEComb
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.LadPow
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.Stages
import VerifiedGarbage.Proof.Ecdsa.PPC64LE.P256
public import VerifiedGarbage.Proof.P256.HComb7
import VerifiedGarbage.Proof.P256.Prime
import VerifiedGarbage.Proof.Weierstrass.Law3
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Weierstrass.BytesLen
public import VerifiedGarbage.Proof.Framework.ConstMem

/-!
# p256's Hamburg comb of one accumulator on PPC64LE

The configuration the comb's proof takes (on the signature's layout: the
ladder's `R`, `a` and `3b`, zero at `ZERO`, `-y` in `ACC`, the bits of `B` in
the ladder's slots from `DX`), and the comb as the generator (`GeneratorPost`)
of the signature's and the public key's stages, from `k` in `K`
(`comb_generator_ok`), and of the verification's, from `u` in `XM`
(`comb_gen_ok`), from the table's words in memory.
-/

@[expose] public section

namespace VG.Proof.P256.PPC64LE

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Ecdsa.PPC64LE VG.Impl.P256
open VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE VG.Proof.Weierstrass.PPC64LE.Point
  VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH VG.Proof.Ecdsa.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TCombS
open Spec.Weierstrass

theorem comb_layout : Layout p256Comb where
  point := ladPtLay p256_ok (by decide) (by decide) (gx := GX) (gy := GY) (by decide) (by decide)
  low := by decide
  al := by decide
  negApart := by decide
  zeroApart := by decide
  qAt := rfl

theorem comb_layoutT : Layout (p256Comb.topK 2) where
  point := ladPtLay p256_ok (by decide) (by decide) (gx := GX) (gy := GY) (by decide) (by decide)
  low := by decide
  al := by decide
  negApart := by decide
  zeroApart := by decide
  qAt := rfl

theorem comb_spec : Proof.P256.hcomb7Spec = sSpec 7 18 2 := by decide

theorem comb_rows (hC : Law Spec.P256.curve) :
    GRows Spec.P256.curve (ptN Spec.P256.curve Proof.P256.hcomb7P) (sSpec 7 18 2) hcomb7 := by
  rw [← comb_spec]; exact Proof.P256.hcomb7Rows hC

theorem comb_top (hC : Law Spec.P256.curve) :
    STop p256Comb Spec.P256.curve (ptN Spec.P256.curve Proof.P256.hcomb7P) hcomb7
      (p256.sl DX) 2 where
  cfg := {
    layout := comb_layout
    fieldK := rfl
    fieldM := rfl
    modulus := modP p256_ok
    odd := p256_ok.p_odd
    unit := unitMod_pow_two p256_ok.p_odd _
    hamb := hambOk_of_gRows (comb_rows hC)
    one_lt := Nat.mod_lt _ (by decide)
    one := toM_one (unitMod_pow_two p256_ok.p_odd _)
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
    modulus := modP p256_ok
    unit := unitMod_pow_two p256_ok.p_odd _
    one_lt := Nat.mod_lt _ (by decide)
    one := toM_one (unitMod_pow_two p256_ok.p_odd _)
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

theorem comb_words_eq : tableWords p256Comb Spec.P256.curve hcomb7 = p256CombWords := by
  unfold p256CombWords
  rfl

theorem comb_words_length : p256CombWords.length = 9232 := by
  have hl : hcomb7.length = 18 + 1 := by decide
  rw [← comb_words_eq, take_getD_eq (d := []) hl, TCombC.tableWords_append, List.length_append, tableWords, tableWords,
    tcombWords_length (H := 64) (J := 18) (by decide) (by decide),
    tcombWords_length (H := 2) (J := 1) rfl (by decide)]
  rfl

theorem comb_writes_cover : ∀ w ∈ hPrepWf p256 ++ (p256.gAt, 16) :: writes p256Comb ++
    [(p256.sl TMP, 8 * p256.n), (p256.sl TX, 8 * p256.n), (p256.sl TY, 8 * p256.n), (p256.sl TZ, 8 * p256.n),
      (p256.sl RX, 8 * p256.n), (p256.sl RY, 8 * p256.n), (p256.sl RZ, 8 * p256.n)],
    ∃ v ∈ ladWp (ladderAt p256 GX GY) ++ genX p256, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by decide

/-- No scalar below `n` but `2731` and `n - 2731` makes the comb's last
addition exceptional: the code sets those two after it (`Cfg.hfixP`). -/
theorem comb_last :
    evCheckEx Spec.P256.curve.n ((2 ^ (2 * (7 * 18 + 2)) - 1 - Spec.P256.curve.n) / 2) 7
      (fun e => 2 * evDig 7 0 e) ((Spec.P256.curve.n + 1) / 2 : Nat) [2731, Spec.P256.curve.n - 2731] = true := by
  decide +kernel

/-- The comb as a generator, from `k < 2^(8 len)` in the slot `src`, with the
constants in place. -/
theorem comb_gen_ok (hC : Law Spec.P256.curve) {s : State} {base : Addr} (hw : WsReg s base)
    {g : Reg → BitVec 64} {lr : BitVec 64} (F' : Fixed p256 base g lr s.mem)
    {T : Addr} (ht : TableMem s T p256CombWords) (sym : s.syms p256Comb.tsym = T)
    (hd : Region.Disjoint ⟨T, 8 * p256CombWords.length⟩ ⟨base, 8192⟩)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv p256 base s src = k)
    (hkl : k < 2 ^ (8 * Spec.P256.curve.len))
    (hsd : src ≠ TMP ∧ src ≠ TX ∧ src ≠ TY ∧ src ≠ TZ)
    (hsrcW : ∀ w ∈ hPrepWf p256 ++ (p256.gAt, 16) :: writes p256Comb,
      p256.sl src + 8 * p256.n ≤ w.1 ∨ w.1 + w.2 ≤ p256.sl src) :
    WP isa (p256.hGenSF p256Comb 2 src 2731 Impl.P256.hcomb7G2731.1 Impl.P256.hcomb7G2731.2) s
      (GeneratorPost p256 base k (G Spec.P256.curve) s) := by
  have eC : p256.C = Spec.P256.curve := rfl
  have ht' : TableMem s T (tableWords p256Comb p256.C hcomb7) := by
    rw [eC, comb_words_eq]; exact ht
  have hd' : Region.Disjoint ⟨T, 8 * (tableWords p256Comb p256.C hcomb7).length⟩ ⟨base, 8192⟩ := by
    rw [eC, comb_words_eq]; exact hd
  obtain hT := comb_top hC
  exact hGenSF_ok p256_ok (by decide) hT hC
    (SSafe.of_prime hC hT.rows.onP hT.rows.dbl hT.rows.ord Proof.P256.n_prime (by decide) (by decide))
    (by decide) (by decide) (unitMod_pow_two p256_ok.p_odd _) (by decide)
    (Proof.P256.mul2731 hC) (Proof.P256.mulN2731 hC)
    (fun k' hk' h1 h2 => lastSafe_of_evCheckEx (by decide) (by decide) (by decide) (by decide) comb_last hk'
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h1, h2⟩))
    rfl rfl rfl rfl (by decide) comb_writes_cover (by decide) (by decide) (by decide) (by decide) (by decide)
    hw ht' sym hd' F'.zero F'.ap F'.b3p hsrc1 hsrc2 hsd hsrcW hk F'.mn
    (by show k + 2731 < 2 * Spec.P256.curve.n
        have := Nat.lt_of_lt_of_le hkl (show 2 ^ (8 * Spec.P256.curve.len) ≤ 2 * Spec.P256.curve.n - 2731 by decide)
        have h2 : 2731 ≤ 2 * Spec.P256.curve.n := by decide
        omega_using [this, h2])

/-- The comb as the generator of the stages after the setup and the
tables, from the table's words at `T`, apart from the working space. -/
theorem comb_generator_ok (hC : Law Spec.P256.curve) {A : Args} {s₀ : State} {base : Addr} {F : BitVec 64}
    {s : State} (S : St₁ p256 A s₀ base F s) {T : Addr} (ht : TableMem s T p256CombWords)
    (sym : s.syms p256Comb.tsym = T) (hd : Region.Disjoint ⟨T, 8 * p256CombWords.length⟩ ⟨base, 8192⟩) :
    WP isa mulGeneratorP256 s (GeneratorPost p256 base (kv p256 A s₀) (G Spec.P256.curve) s) :=
  comb_gen_ok hC S.ws S.fixed ht sym hd (by decide) (by decide) S.k
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (ofBytes_bytesAt_lt _ _ _)) (by decide) (by decide)

/-- The memory of the witnesses with the table: the table at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
table). -/
@[irreducible] def combSatMem : Mem := constMem 0x100000 p256CombWords

theorem combSatMem_held : ∀ i < p256CombWords.length,
    combSatMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p256CombWords.getD i 0 := by
  unfold combSatMem
  exact constMem_held _ _ (by rw [comb_words_length]; omega_using [])

end VG.Proof.P256.PPC64LE
