module

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombSI
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.MulGS
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.PPC64LEComb
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.LadPow
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.Stages
import VerifiedGarbage.Proof.Ecdsa.PPC64LE.BrainpoolP512r1
public import VerifiedGarbage.Proof.BrainpoolP512r1.HComb2
import VerifiedGarbage.Proof.BrainpoolP512r1.Prime
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Weierstrass.BytesLen
public import VerifiedGarbage.Proof.Framework.ConstMem

/-!
# brainpoolP512r1's Hamburg comb on PPC64LE

The configuration the proof of the comb of one XYZZ accumulator with the
formulas inlined takes (`STopSI`, on the signature's layout: the ladder's
`R`, `a` and `3b`, the entry in its `T`, `-y` in its `D`, zero at `ZERO`, the
accumulator in `accW`, the bits of `B` in the fifth table of bits), and the
comb as the generator
(`GeneratorPost`) of the signature's and the public key's stages, from `k`
in `K` (`comb_generator_ok`), and of the verification's, from `u` in `XM`
(`comb_gen_ok`), each copied to `DX` before the call,, from the table's words in memory.
-/

@[expose] public section

namespace VG.Proof.BrainpoolP512r1.PPC64LE

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Ecdsa.PPC64LE VG.Impl.BrainpoolP512r1
open VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE VG.Proof.Weierstrass.PPC64LE.Point
  VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombHI VG.Proof.Ecdsa.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TCombS VG.Proof.Weierstrass.PPC64LE.TCombAI
  VG.Proof.Weierstrass.PPC64LE.TCombSI
open Spec.Weierstrass

theorem comb_lad : LadLayI brainpoolp512r1Comb.L :=
  ladLayI brainpoolp512r1_ok (gx := GX) (gy := GY) (by decide) (by decide) (by decide) (by decide)

theorem comb_layout : LayoutI brainpoolp512r1Comb where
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

theorem comb_layoutT : LayoutI (brainpoolp512r1Comb.topK 4) where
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

theorem comb_spec : Proof.BrainpoolP512r1.hcomb2Spec = sSpec 6 42 4 := by decide

set_option exponentiation.threshold 1024 in
theorem comb_rows (hC : Law Spec.BrainpoolP512r1.curve) :
    GRows Spec.BrainpoolP512r1.curve (ptN Spec.BrainpoolP512r1.curve Proof.BrainpoolP512r1.hcomb2P) (sSpec 6 42 4) hcomb2 := by
  rw [← comb_spec]; exact Proof.BrainpoolP512r1.hcomb2Rows hC

set_option exponentiation.threshold 1024 in
theorem comb_top (hC : Law Spec.BrainpoolP512r1.curve) :
    STopSI brainpoolp512r1Comb Spec.BrainpoolP512r1.curve (ptN Spec.BrainpoolP512r1.curve Proof.BrainpoolP512r1.hcomb2P)
      hcomb2 brainpoolp512r1.hbW 4 (brainpoolp512r1.sl ACC) brainpoolp512r1.accW where
  cfg := {
    layout := comb_layout
    fieldK := rfl
    fieldM := rfl
    modulus := modP brainpoolp512r1_ok
    odd := brainpoolp512r1_ok.p_odd
    unit := unitMod_pow_two brainpoolp512r1_ok.p_odd _
    hamb := hambOk_of_gRowsS (comb_rows hC)
    one_lt := Nat.mod_lt _ (by decide)
    one := toM_one (unitMod_pow_two brainpoolp512r1_ok.p_odd _)
    w2 := by decide
    w9 := by decide
    st1 := by decide
    J2 := by decide
    J15 := by decide
    ws15 := by decide
    bitsEnd := by decide
    bitsApart := by decide
    row := by decide
    n18 := by decide
    bLe := by decide
    bMo := by decide
    bTmp := by decide
    bSlots := by decide
    bW := by decide
    bZero := by decide
    bBits := by decide }
  top := {
    layout := comb_layoutT
    fieldK := rfl
    fieldM := rfl
    modulus := modP brainpoolp512r1_ok
    odd := brainpoolp512r1_ok.p_odd
    unit := unitMod_pow_two brainpoolp512r1_ok.p_odd _
    one_lt := Nat.mod_lt _ (by decide)
    one := toM_one (unitMod_pow_two brainpoolp512r1_ok.p_odd _)
    w2 := by decide
    w9 := by decide
    J15 := by decide
    ws15 := by decide
    bitsEnd := by decide
    bitsApart := by decide
    row := by decide
    n18 := by decide
    bLe := by decide
    bMo := by decide
    bTmp := by decide
    bSlots := by decide
    bW := by decide
    bZero := by decide
    bBits := by decide }
  acc := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  rows := comb_rows hC
  w1 := by decide
  ww := by decide
  row15 := by decide
  zok := ⟨by decide, by decide, by decide⟩

set_option exponentiation.threshold 1024 in
theorem comb_words_eq : tableWords brainpoolp512r1Comb Spec.BrainpoolP512r1.curve hcomb2 = brainpoolp512r1CombWords := by
  unfold brainpoolp512r1CombWords
  rfl

set_option exponentiation.threshold 1024 in
theorem comb_words_length : brainpoolp512r1CombWords.length = 21632 := by
  have hl : hcomb2.length = 42 + 1 := by decide
  rw [← comb_words_eq, take_getD_eq (d := []) hl, TCombC.tableWords_append, List.length_append, tableWords, tableWords,
    tcombWords_length (H := 32) (J := 42) (by decide) (by decide),
    tcombWords_length (H := 8) (J := 1) rfl (by decide)]
  rfl

theorem comb_writes_cover : ∀ w ∈ [(brainpoolp512r1.sl DX, 8 * brainpoolp512r1.n)] ++ (brainpoolp512r1.gAt, 16) ::
    (hPrepWf brainpoolp512r1 ++ [(brainpoolp512r1.hbW, 64 * (brainpoolp512r1.n + 1))] ++ lwA brainpoolp512r1Comb brainpoolp512r1.accW),
    ∃ v ∈ ladWp (ladderAt brainpoolp512r1 GX GY) ++ genX brainpoolp512r1, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by
  decide

set_option exponentiation.threshold 1024 in
/-- No scalar below `n` makes the comb's last addition exceptional. -/
theorem comb_last :
    evCheck Spec.BrainpoolP512r1.curve.n ((2 ^ (2 * (6 * 42 + 4)) - 1 - Spec.BrainpoolP512r1.curve.n) / 2) 6
      (fun e => 2 * evDig 6 0 e) ((Spec.BrainpoolP512r1.curve.n + 1) / 2 : Nat) = true := by
  decide +kernel

set_option exponentiation.threshold 1024 in
/-- The comb as a generator, from `k < 2^(8 len)` in the slot `src`, with the
constants in place. -/
theorem comb_gen_ok (hC : Law Spec.BrainpoolP512r1.curve) {s : State} {base : Addr} (hw : WsReg s base)
    {g : Reg → BitVec 64} {lr : BitVec 64} (F' : Fixed brainpoolp512r1 base g lr s.mem)
    {T : Addr} (ht : TableMem s T brainpoolp512r1CombWords) (sym : s.syms brainpoolp512r1Comb.tsym = T)
    (hd : Region.Disjoint ⟨T, 8 * brainpoolp512r1CombWords.length⟩ ⟨base, 8192⟩)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv brainpoolp512r1 base s src = k)
    (hkl : k < 2 ^ (8 * Spec.BrainpoolP512r1.curve.len)) :
    WP isa (brainpoolp512r1.hGenSWGFrom brainpoolp512r1Comb 4 src) s
      (GeneratorPost brainpoolp512r1 base k (G Spec.BrainpoolP512r1.curve) s) := by
  have eC : brainpoolp512r1.C = Spec.BrainpoolP512r1.curve := rfl
  have ht' : TableMem s T (tableWords brainpoolp512r1Comb brainpoolp512r1.C hcomb2) := by
    rw [eC, comb_words_eq]; exact ht
  have hd' : Region.Disjoint ⟨T, 8 * (tableWords brainpoolp512r1Comb brainpoolp512r1.C hcomb2).length⟩ ⟨base, 8192⟩ := by
    rw [eC, comb_words_eq]; exact hd
  obtain hT := comb_top hC
  exact hGenSWGFrom_ok brainpoolp512r1_ok (by decide) hT hC
    (SSafe.of_prime hC hT.rows.onP hT.rows.dbl hT.rows.ord Proof.BrainpoolP512r1.n_prime (by decide) (by decide))
    (by rw [CombForm.ofA, ite_eq_right (by decide), ite_eq_right (by decide)]; nofun)
    (fun k' hk' => lastSafe_of_evCheck (by decide) (by decide) (by decide) (by decide) comb_last hk')
    rfl rfl rfl rfl (by decide) comb_writes_cover (by decide) (by decide) (by decide)
    hw ht' sym hd' F'.zero F'.ap F'.b3p hsrc1 hsrc2 hk F'.mn
    (Nat.lt_of_lt_of_le hkl (by decide))

set_option exponentiation.threshold 1024 in
/-- The comb as the generator of the stages after the setup and the
tables, from the table's words at `T`, apart from the working space. -/
theorem comb_generator_ok (hC : Law Spec.BrainpoolP512r1.curve) {A : Args} {s₀ : State} {base : Addr} {F : BitVec 64}
    {s : State} (S : St₀ brainpoolp512r1 A s₀ base F s) {T : Addr} (ht : TableMem s T brainpoolp512r1CombWords)
    (sym : s.syms brainpoolp512r1Comb.tsym = T) (hd : Region.Disjoint ⟨T, 8 * brainpoolp512r1CombWords.length⟩ ⟨base, 8192⟩) :
    WP isa mulGeneratorBrainpoolP512r1 s (GeneratorPost brainpoolp512r1 base (kv brainpoolp512r1 A s₀) (G Spec.BrainpoolP512r1.curve) s) :=
  comb_gen_ok hC S.ws S.fixed ht sym hd (by decide) (by decide) S.k
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (ofBytes_bytesAt_lt _ _ _))

set_option exponentiation.threshold 1024 in
/-- `mulGeneratorBitsBrainpoolP512r1`: the table of `k`'s bits, then the
comb, as the generator of the stages after the setup. -/
theorem combBits_generator_ok (hC : Law Spec.BrainpoolP512r1.curve) {A : Args} {s₀ : State} {base : Addr}
    {F : BitVec 64} {s : State} (S : St₀ brainpoolp512r1 A s₀ base F s) {T : Addr}
    (ht : TableMem s T brainpoolp512r1CombWords) (sym : s.syms brainpoolp512r1Comb.tsym = T)
    (hd : Region.Disjoint ⟨T, 8 * brainpoolp512r1CombWords.length⟩ ⟨base, 8192⟩) :
    WP isa mulGeneratorBitsBrainpoolP512r1 s
      (GeneratorPost brainpoolp512r1 base (kv brainpoolp512r1 A s₀) (G Spec.BrainpoolP512r1.curve) s) :=
  Proof.Ecdsa.PPC64LE.genBits_ok brainpoolp512r1_ok S fun _ S' U sy =>
    comb_gen_ok hC S'.ws S'.fixed
      (ht.unch (by rw [S'.rk.rd, S'.rk.wr, S.rk.rd, S.rk.wr]) U (fun w hw => by
        rw [List.mem_singleton.mp hw]; decide) hd) (by rw [sy]; exact sym) hd (by decide) (by decide) S'.k
      (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (ofBytes_bytesAt_lt _ _ _))

/-- The memory of the witnesses with the table: the table at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
table). -/
@[irreducible] def combSatMem : Mem := constMem 0x100000 brainpoolp512r1CombWords

theorem combSatMem_held : ∀ i < brainpoolp512r1CombWords.length,
    combSatMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = brainpoolp512r1CombWords.getD i 0 := by
  unfold combSatMem
  exact constMem_held _ _ (by rw [comb_words_length]; omega_using [])

end VG.Proof.BrainpoolP512r1.PPC64LE
