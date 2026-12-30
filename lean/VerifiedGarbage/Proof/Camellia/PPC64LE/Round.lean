module

-- separate module: the proof of the block functions is split in a chain of modules, so that a change rebuilds only the modules after it

public import VerifiedGarbage.Impl.Camellia.PPC64LE.Layers
public import VerifiedGarbage.Proof.Camellia.PPC64LE.SerialSbox
public import VerifiedGarbage.Proof.Camellia.SerialPure
public import VerifiedGarbage.Proof.Framework.PPC64LE.VSR
public import VerifiedGarbage.Proof.Framework.PPC64LE.VectorBytes
public import VerifiedGarbage.Proof.Framework.PPC64LE.VWords
public import VerifiedGarbage.Proof.VBlocks.PPC64LE.Blocks
import VerifiedGarbage.Proof.Aes.Vector
import VerifiedGarbage.Proof.Framework.Interleave
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector

/-!
# Camellia's rounds on PPC64LE's vector registers

Every doubleword (`half`) of a pair's vectors goes through the same round
(`fV_run`), FL (`fl_run`) and FLINV (`flinv_run`,
`Impl/Camellia/PPC64LE/Layers.lean`).
-/

@[expose] public section

namespace VG.Proof.Camellia.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.Bytes VG.PPC64LE.RegUpd
open VG.Impl.Camellia.PPC64LE
open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE
open VG.Proof.Camellia.PPC64LE.Serial (sbox1_affine sbox2_affine sbox3_affine sbox4_affine)

/-! ## Doublewords -/

/-- Doubleword `e` of a vector. -/
def half (x : BitVec 128) (e : Nat) : BitVec 64 := vword x (2 * e) ++ vword x (2 * e + 1)

theorem half_xor (x y : BitVec 128) (e : Nat) : half (x ^^^ y) e = half x e ^^^ half y e := by
  rw [half, vword_xor, vword_xor]
  exact BitVec.xor_append.symm

theorem app_hi (a b : BitVec 32) : ((a ++ b : BitVec 64) >>> 32).setWidth 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  rw [show (a ++ b : BitVec 64) = (a ++ b : BitVec (32 + 32)) from rfl, BitVec.getLsbD_append, ite_eq_right (by omega)]
  exact congrArg _ (by omega)

theorem app_lo (a b : BitVec 32) : (a ++ b : BitVec 64).setWidth 32 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [show (a ++ b : BitVec 64) = (a ++ b : BitVec (32 + 32)) from rfl, BitVec.getLsbD_append, ite_eq_left hi]

theorem ext_byte64 {x y : BitVec 64} (h : ∀ j < 8, Serial.byte x j = Serial.byte y j) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e := congrArg (fun b : Byte => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [Serial.byte, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, Nat.mod_lt i (by decide : 0 < 8),
    Nat.div_add_mod] using e

theorem half_byte (x : BitVec 128) {e j : Nat} (he : e < 2) (hj : j < 8) :
    Serial.byte (half x e) j = vbyte x (8 * e + (7 - j)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Serial.byte, vbyte, half, vword, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  split
  · rename_i h
    simp only [h, decide_true, Bool.true_and]; exact congrArg _ (by omega)
  · rename_i h
    simp only [show 8 * j + i - 32 < 32 by omega, decide_true, Bool.true_and]; exact congrArg _ (by omega)

/-! ## The S-boxes -/

/-- The S-box of byte `p` of a half, from the most significant. -/
def sbOf (p : Nat) : Byte → Byte :=
  if p = 1 ∨ p = 4 then Spec.Camellia.sbox2 else if p = 2 ∨ p = 5 then Spec.Camellia.sbox3
  else if p = 3 ∨ p = 6 then Spec.Camellia.sbox4 else Spec.Camellia.sbox1

/-- Byte `i` is a table's. -/
theorem idx_nat : ∀ i < 16, ∀ b < 256,
    ((BitVec.ofNat 8 b &&& ~~~(nibF.getD i 0)) ||| (selIn.getD i 0 &&& nibF.getD i 0)).toNat % 32 =
      (BitVec.ofNat 8 b &&& 15#8).toNat + (if i % 8 = 3 ∨ i % 8 = 6 then 16 else 0) ∧
    ((BitVec.ofNat 8 b &&& ~~~(nibF.getD i 0)) ||| (selOut.getD i 0 &&& nibF.getD i 0)).toNat % 32 =
      (BitVec.ofNat 8 b &&& 15#8).toNat + (if i % 8 = 1 ∨ i % 8 = 4 then 16 else 0) := by decide +kernel

theorem vbyte_selV (a b c : BitVec 128) (i : Nat) :
    vbyte (selV a b c) i = (vbyte a i &&& ~~~vbyte c i) ||| (vbyte b i &&& vbyte c i) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have : 8 * (15 - i) + j < 128 := by omega
  simp only [selV, vbyte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hj,
    decide_true, Bool.true_and, this]

/-- The rounds' constants in their registers. -/
structure Regs (f : VSR → BitVec 128) : Prop where
  c28 : Count 28 (f (.v .v4))
  inLo : TabOk (f (.v .v5)) inLo
  in4Lo : TabOk (f (.v .v6)) in4Lo
  inHi : TabOk (f (.v .v7)) inHi
  in4Hi : TabOk (f (.v .v8)) in4Hi
  outLo : TabOk (f (.v .v9)) outLo
  out2Lo : TabOk (f (.v .v10)) out2Lo
  outHi : TabOk (f (.v .v11)) outHi
  out2Hi : TabOk (f (.v .v12)) out2Hi
  out3Lo : TabOk (f (.v .v13)) out3Lo
  out3Hi : TabOk (f (.v .v14)) out3Hi
  nib : TabOk (f (.v .v15)) nibF
  sIn : TabOk (f (.v .v16)) selIn
  sOut : TabOk (f (.v .v17)) selOut
  m36 : TabOk (f (.v .v18)) mask36
  pP : TabOk (f (.v .v19)) permP
  low : TabOk (f (.f .vs10)) lowW

/-- The registers of `Regs`. -/
def consts : List VSR :=
  [.v .v4, .v .v5, .v .v6, .v .v7, .v .v8, .v .v9, .v .v10, .v .v11, .v .v12, .v .v13, .v .v14, .v .v15, .v .v16, .v .v17,
    .v .v18, .v .v19, .f .vs10]

theorem Regs.congr {f g : VSR → BitVec 128} (h : Regs f) (e : ∀ x ∈ consts, g x = f x) : Regs g := by
  obtain ⟨a, b, c, d, i, j, k, l, m, n, o, p, q, r, s, t, u⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e _ (by decide)] <;>
    with_reducible assumption

/-- The words of a table that is a count too. -/
theorem count_tab {v : BitVec 128} {t : Vector Byte 16} (h : TabOk v t) {n : Nat}
    (ht : ∀ i < 4, (t.getD (4 * i + 3) 0).toNat % 32 = n) : Count n v := fun i hi => by
  have e := congrArg BitVec.toNat (vbyte_vword v hi (show 0 < 4 by decide))
  rw [show 4 * i + (3 - 0) = 4 * i + 3 from rfl, h _ (by omega)] at e
  rw [← ht i hi, e, BitVec.extractLsb'_toNat]
  simp only [Nat.mul_zero, Nat.shiftRight_zero]
  omega

theorem Regs.c16 {f : VSR → BitVec 128} (h : Regs f) : Count 16 (f (.v .v15)) := count_tab h.nib (by decide)
theorem Regs.c8 {f : VSR → BitVec 128} (h : Regs f) : Count 8 (f (.v .v17)) := count_tab h.sOut (by decide)

theorem rotV28_byte (x : BitVec 128) {i : Nat} (hi : i < 16) : vbyte (rotV 28 x) i &&& 15#8 = vbyte x i >>> 4 := by
  have e : i = 4 * (i / 4) + (3 - (3 - i % 4)) := by omega
  rw [e, vbyte_vword _ (by omega) (by omega), vbyte_vword _ (by omega) (by omega), vword_rotV _ _ (by omega),
    rot28_nibble _ (by omega)]

/-- A pair of maps chosen by bit 4, on every byte. -/
theorem sel_look {A0 A1 B0 B1 m n : BitVec 128} {a0 a1 b0 b1 s : Vector Byte 16} (hA0 : TabOk A0 a0) (hA1 : TabOk A1 a1)
    (hB0 : TabOk B0 b0) (hB1 : TabOk B1 b1) (hm : TabOk m s) (hn : TabOk n nibF) (x : BitVec 128) {i : Nat} (hi : i < 16)
    {p : Prop} [Decidable p] (hs : ∀ b < 256, ((BitVec.ofNat 8 b &&& ~~~(nibF.getD i 0)) ||| (s.getD i 0 &&& nibF.getD i 0)).toNat % 32 =
      (BitVec.ofNat 8 b &&& 15#8).toNat + (if p then 16 else 0)) :
    vbyte (permV A0 A1 (selV x m n) ^^^ permV B0 B1 (selV (rotV 28 x) m n)) i =
      aff (if p then a1 else a0) (if p then b1 else b0) (vbyte x i) := by
  have ix : ∀ y, (vbyte (selV y m n) i).toNat % 32 = (vbyte y i &&& 15#8).toNat + (if p then 16 else 0) := fun y => by
    have := hs _ (vbyte y i).isLt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    rw [vbyte_selV, hm i hi, hn i hi, this]
  rw [vbyte_xor', vbyte_look2 hA0 hA1 hi (ix _), vbyte_look2 hB0 hB1 hi (ix _), rotV28_byte _ hi]
  rfl

/-- What `sboxes` computes. -/
def sbV (f : VSR → BitVec 128) (x : BitVec 128) : BitVec 128 :=
  let y := sboxV (permV (f (.v .v5)) (f (.v .v6)) (selV x (f (.v .v16)) (f (.v .v15))) ^^^
    permV (f (.v .v7)) (f (.v .v8)) (selV (rotV 28 x) (f (.v .v16)) (f (.v .v15))))
  selV (permV (f (.v .v9)) (f (.v .v10)) (selV y (f (.v .v17)) (f (.v .v15))) ^^^
    permV (f (.v .v11)) (f (.v .v12)) (selV (rotV 28 y) (f (.v .v17)) (f (.v .v15))))
    (affV (f (.v .v13)) (f (.v .v14)) y) (f (.v .v18))

theorem affV_byte {T U : BitVec 128} {t u : Vector Byte 16} (hT : TabOk T t) (hU : TabOk U u) (x : BitVec 128) {i : Nat}
    (hi : i < 16) : vbyte (affV T U x) i = aff t u (vbyte x i) := by
  rw [affV, vbyte_xor', vbyte_look hT _ hi, vbyte_look hU _ hi, rotV28_byte _ hi]; rfl

theorem mask36_val : ∀ i < 16, mask36.getD i 0 = if i % 8 = 2 ∨ i % 8 = 5 then 0xff else 0 := by decide

theorem sbV_byte {f : VSR → BitVec 128} (h : Regs f) (x : BitVec 128) {i : Nat} (hi : i < 16) :
    vbyte (sbV f x) i = sbOf (i % 8) (vbyte x i) := by
  have e1 := sel_look h.inLo h.in4Lo h.inHi h.in4Hi h.sIn h.nib x hi fun b hb => (idx_nat i hi b hb).1
  have e2 := fun y => sel_look h.outLo h.out2Lo h.outHi h.out2Hi h.sOut h.nib y hi fun b hb => (idx_nat i hi b hb).2
  have m := (h.m36 i hi).trans (mask36_val i hi)
  have c : vbyte (f (.v .v18)) i = 0 ∨ vbyte (f (.v .v18)) i = 0xff := by rw [m]; split <;> simp
  rw [sbV, selV, vbyte_sel _ _ _ hi c, e2, affV_byte h.out3Lo h.out3Hi _ hi, sboxV, vbyte_packed _ hi, e1,
    Proof.Aes.Vector.sbox_eq, m]
  have : i % 8 < 8 := Nat.mod_lt _ (by decide)
  rcases (by omega : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7) with
    h | h | h | h | h | h | h | h <;> rw [h]
  · exact sbox1_affine _
  · exact sbox2_affine _
  · exact sbox3_affine _
  · exact sbox4_affine _
  · exact sbox2_affine _
  · exact sbox3_affine _
  · exact sbox4_affine _
  · exact sbox1_affine _

theorem sbV_half {f : VSR → BitVec 128} (h : Regs f) (x : BitVec 128) {e : Nat} (he : e < 2) :
    half (sbV f x) e = Serial.substituted (half x e) := by
  refine ext_byte64 fun j hj => ?_
  rw [half_byte _ he hj, sbV_byte h _ (by omega), Serial.substituted, Serial.byte_packed _ j hj, ← half_byte _ he hj]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [show ∀ k ≤ 7, (8 * e + k) % 8 = k from fun k hk => by omega, Nat.reduceSub, Nat.reduceLeDiff] <;> rfl

/-! ## The P-function -/

theorem rotl_bit (x : BitVec 32) {r i : Nat} (hr : r < 32) (hi : i < 32) :
    (x.rotateLeft r).getLsbD i = x.getLsbD ((i + (32 - r)) % 32) := by
  rw [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hr]
  by_cases h : i < r
  · simp only [h, ite_true]; exact congrArg _ (by omega)
  · simp only [h, ite_false, hi, decide_true, Bool.true_and]; exact congrArg _ (by omega)

theorem rotr_bit (x : BitVec 32) {r i : Nat} (hr : r < 32) (hi : i < 32) :
    (x.rotateRight r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hr]
  by_cases h : i < 32 - r
  · simp only [h, ite_true]; exact congrArg _ (by omega)
  · simp only [h, ite_false, hi, decide_true, Bool.true_and]; exact congrArg _ (by omega)

/-- `z ⊕ (z <<< 8)`, and `z ⊕ (a <<< 16)` for that `a`. -/
def pA (z : BitVec 32) : BitVec 32 := z.rotateLeft 8 ^^^ z
def pB (z : BitVec 32) : BitVec 32 := (pA z).rotateLeft 16 ^^^ z

theorem p_words (u l : BitVec 32) :
    (pB u ^^^ (pB l).rotateRight 8) ++ (pA u ^^^ (pB l).rotateRight 8) = Serial.linearWord (u ++ l) := by
  have m : ∀ n, n % 32 < 32 := fun n => Nat.mod_lt _ (by decide)
  have a : ∀ i r t, ((i + r) % 32 + t) % 32 = (i + (r + t)) % 32 := fun i r t => by omega
  simp only [Serial.linearWord, app_hi, app_lo]
  congr 1 <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp (disch := first | with_reducible assumption | decide | exact m _) only [pA, pB, BitVec.getLsbD_xor, rotl_bit, rotr_bit, a,
      Nat.reduceSub, Nat.reduceAdd]
    simp only [show (i + 40) % 32 = (i + 8) % 32 by omega,
      show (i + 48) % 32 = (i + 16) % 32 by omega, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

/-- Two words of a permutation of bytes. -/
theorem permP_word : ∀ e < 2, ∀ t < 4, (permP.getD (4 * (2 * e) + t) 0).toNat % 32 = 4 * (2 * e) + t ∧
    (permP.getD (4 * (2 * e + 1) + t) 0).toNat % 32 = 4 * (2 * e + 4) + t := by decide

/-- `b₈, b₅, b₆, b₇`: a rotation of the low word. -/
theorem selIn_byte : ∀ i < 4, ∀ k < 4, (selIn.getD (4 * i + (3 - k)) 0).toNat % 32 % 16 = 4 * (2 * (i / 2) + 1) + (3 - (k + 1) % 4) := by
  decide

theorem permSelf_byte (n c : BitVec 128) {i : Nat} (hi : i < 16) :
    vbyte (permV n n c) i = vbyte n ((vbyte c i).toNat % 32 % 16) := by
  rw [permV, vbyte_packed _ hi]
  simp only
  split
  · exact congrArg _ (by omega)
  · exact congrArg _ (by omega)

theorem rotr8_byte (w : BitVec 32) {k : Nat} (hk : k < 4) :
    (w.rotateRight 8).extractLsb' (8 * k) 8 = w.extractLsb' (8 * ((k + 1) % 4)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [rotr_bit _ (by decide) (by omega)]; exact congrArg _ (by omega)

theorem selIn_word {c : BitVec 128} (h : TabOk c selIn) (n : BitVec 128) {i : Nat} (hi : i < 4) :
    vword (permV n n c) i = (vword n (2 * (i / 2) + 1)).rotateRight 8 := by
  refine ext_bytes32 fun k hk => ?_
  rw [← vbyte_vword _ hi hk, permSelf_byte _ _ (by omega), h _ (by omega), selIn_byte i hi k hk,
    vbyte_vword _ (by omega) (by omega), rotr8_byte _ hk]

/-- What `pV` leaves in `v0`, and `v2`. -/
def pV0 (c z : BitVec 128) : BitVec 128 := permV (rotV 16 (rotV 8 z ^^^ z) ^^^ z) (rotV 8 z ^^^ z) c
def pV2 (c z : BitVec 128) : BitVec 128 :=
  permV (rotV 16 (rotV 8 z ^^^ z) ^^^ z) (rotV 16 (rotV 8 z ^^^ z) ^^^ z) c

theorem pV_half {c d : BitVec 128} (hc : TabOk c permP) (hd : TabOk d selIn) (z : BitVec 128) {e : Nat} (he : e < 2) :
    half (pV0 c z ^^^ pV2 d z) e = Serial.linearWord (half z e) := by
  have wa : ∀ i < 4, vword (rotV 8 z ^^^ z) i = pA (vword z i) := fun i hi => by rw [vword_xor, vword_rotV _ _ hi, pA]
  have wb : ∀ i < 4, vword (rotV 16 (rotV 8 z ^^^ z) ^^^ z) i = pB (vword z i) := fun i hi => by
    rw [vword_xor, vword_rotV _ _ hi, wa i hi, pB]
  rw [half, vword_xor, vword_xor, pV0, pV2, selIn_word hd _ (by omega), selIn_word hd _ (by omega), vword_permV _ _ _ (k := 2 * e) (by omega) (by omega) fun t ht => by
      rw [hc _ (by omega)]; exact (permP_word e he t ht).1,
    vword_permV _ _ _ (k := 2 * e + 4) (by omega) (by omega) fun t ht => by
      rw [hc _ (by omega)]; exact (permP_word e he t ht).2,
    show 2 * e / 2 = e by omega, show (2 * e + 1) / 2 = e by omega,
    ite_eq_left (by omega), ite_eq_right (by omega), Nat.add_sub_cancel, wa _ (by omega), wb _ (by omega), wb _ (by omega), p_words]
  rfl

/-! ## A round -/

/-- The temporaries, and the subkeys' registers. -/
def rtmps : List VSR := [.v .v0, .v .v1, .v .v2, .v .v3]
def kregs : List VSR := [.f .vs8, .f .vs9]

theorem consts_tmps : ∀ x ∈ consts, x ∉ rtmps ∧ x ∉ kregs := by decide

theorem rd_tmp {s : State} {d : VSR} {v : BitVec 128} {r : VSR} (hr : r ∈ consts) (hd : d ∈ rtmps) :
    (s.writeX d v).readX r = s.readX r :=
  readX_writeX_of_ne _ _ fun e => (consts_tmps r hr).1 (e ▸ hd)

theorem sboxes_run {s : State} (h : Regs s.readX) :
    VRun sboxes s rtmps fun t => t.readX (.v .v0) = sbV s.readX (s.readX (.v .v0)) := by
  have k0 := h.c28
  refine .one (exec_vrl k0) (by decide) (.one exec_sel (by decide) (.one exec_sel (by decide) (.one exec_perm (by decide)
    (.one exec_perm (by decide) (.one exec_xor (by decide) (.one exec_sbox (by decide) (.one (exec_vrl (k := 28) ?_) (by decide)
    (.one exec_perm (by decide) (.one exec_perm (by decide) (.one exec_xor (by decide) (.one exec_sel (by decide)
    (.one exec_sel (by decide) (.one exec_perm (by decide) (.one exec_perm (by decide) (.one exec_xor (by decide)
    (.one exec_sel (by decide) (.nil ?_)))))))))))))))))
  · rw [rd_tmp (by decide) (by decide), rd_tmp (by decide) (by decide), rd_tmp (by decide) (by decide),
      rd_tmp (by decide) (by decide), rd_tmp (by decide) (by decide), rd_tmp (by decide) (by decide),
      rd_tmp (by decide) (by decide)]
    exact k0
  · simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, sbV, affV]

theorem pV_run {s : State} (h : Regs s.readX) : VRun pV s rtmps fun t =>
    t.readX (.v .v0) = pV0 (s.readX (.v .v19)) (s.readX (.v .v0)) ∧ t.readX (.v .v2) = pV2 (s.readX (.v .v16)) (s.readX (.v .v0)) := by
  refine .one (exec_vrl h.c8) (by decide) (.one exec_xor (by decide) (.one (exec_vrl (k := 16) ?_) (by decide)
    (.one exec_xor (by decide) (.one exec_perm (by decide) (.one exec_perm (by decide) (.nil ?_))))))
  · rw [rd_tmp (by decide) (by decide), rd_tmp (by decide) (by decide)]; exact h.c16
  · simp only [readX_writeX, VSR.v.injEq, reduceCtorEq, ite_true, ite_false, pV0, pV2, and_self]

/-- A half's register: none that a round uses otherwise. -/
def Word (x : VSR) : Prop := x ∉ rtmps ∧ x ∉ consts ∧ x ∉ kregs

instance (x : VSR) : Decidable (Word x) := by unfold Word; infer_instance

/-- Both doublewords are `k`. -/
def Dup (x : BitVec 128) (k : BitVec 64) : Prop := ∀ e < 2, half x e = k

theorem fV_run {s : State} (h : Regs s.readX) {a b : VSR} (ha : Word a) (hb : Word b) (hab : a ≠ b) {k : BitVec 64}
    (hk : Dup (s.readX (.f .vs8)) k) : VRun (fV a b) s ([a, b] ++ rtmps) fun t => ∀ e < 2,
      half (t.readX a) e = half (s.readX b) e ^^^ Spec.Camellia.f (half (s.readX a) e) k ∧
      half (t.readX b) e = half (s.readX a) e := by
  have T : ∀ x ∈ rtmps, x ∈ [a, b] ++ rtmps := fun x h => List.mem_append_right _ h
  have a0 : a ≠ .v .v0 := fun e => ha.1 (e ▸ by decide)
  have b0 : b ≠ .v .v0 := fun e => hb.1 (e ▸ by decide)
  rw [fV, List.append_assoc, List.append_assoc]
  refine .append (P := fun t => (∀ x, x ∉ rtmps → t.readX x = s.readX x) ∧ t.readX (.v .v0) = s.readX a ^^^ s.readX (.f .vs8))
    (.imp (VRun.one (ch := rtmps) (P := fun t => t.readX (.v .v0) = s.readX a ^^^ s.readX (.f .vs8)) exec_xor (by decide)
      (.nil (readX_writeX_self _ _ _))) T fun t _ f p => ⟨f, p⟩) fun t _ _ ⟨ft, t0⟩ => ?_
  have ht := h.congr fun x hx => ft x (consts_tmps x hx).1
  refine .append ((sboxes_run ht).imp T fun u _ f p => And.intro f p) fun u _ _ ⟨fu, u0⟩ => ?_
  have hu := ht.congr fun x hx => fu x (consts_tmps x hx).1
  refine .append ((pV_run hu).imp T fun u _ f p => And.intro f p) fun v _ _ ⟨fv, v0, v2⟩ => ?_
  refine .one exec_xor (T _ (by decide)) (.one exec_xor (T _ (by decide)) (.one exec_mov (by simp) (.one exec_mov (by simp)
    (.nil fun e he => ?_))))
  have keep : ∀ x, x ∉ rtmps → v.readX x = s.readX x := fun x hx => by rw [fv x hx, fu x hx, ft x hx]
  simp only [readX_writeX, ite_true, ite_false, a0, b0, hab, Ne.symm b0, Ne.symm hab, keep a ha.1,
    keep b hb.1, half_xor, and_true]
  rw [← half_xor, v0, v2, pV_half hu.pP hu.sIn _ he, u0, sbV_half ht _ he, t0, half_xor, hk e he, ← Serial.f_eq, BitVec.xor_comm]

/-! ## FL -/

/-- What `vsldoi` by `w` words computes. -/
def slV (a b : BitVec 128) (w : Nat) : BitVec 128 := ((a ++ b) <<< (8 * (4 * w))).extractLsb' 128 128

theorem exec_sldoi {s : State} {d n m : VReg} {w : Nat} (hw : 4 * w < 16) :
    exec (.vop (.sldoi d n m (4 * w))) s = some (s.writeX (.v d) (slV (s.readX (.v n)) (s.readX (.v m)) w)) := by
  show (VOp.eval s.vpr (.sldoi d n m (4 * w))).map _ = _
  simp only [VOp.eval, hw, ite_true, Option.map_some]
  rfl

theorem vword_slV (a b : BitVec 128) {w i : Nat} (hw : w < 4) (hi : i < 4) :
    vword (slV a b w) i = if i + w < 4 then vword a (i + w) else vword b (i + w - 4) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have l : 32 * (3 - i) + j < 128 := by omega
  simp only [vword, slV, BitVec.getLsbD_extractLsb', hj, l, decide_true, Bool.true_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_append, show 128 + (32 * (3 - i) + j) < 128 + 128 by omega,
    show ¬ 128 + (32 * (3 - i) + j) < 8 * (4 * w) by omega, decide_false, Bool.not_false]
  by_cases h : i + w < 4
  · rw [ite_eq_right (by omega), ite_eq_left h]
    simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]; exact congrArg _ (by omega)
  · rw [ite_eq_left (by omega), ite_eq_right h]
    simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]; exact congrArg _ (by omega)

theorem lowW_val : ∀ e < 2, ∀ k < 4, lowW.getD (4 * (2 * e) + (3 - k)) 0 = 0 ∧ lowW.getD (4 * (2 * e + 1) + (3 - k)) 0 = 0xff := by
  decide

theorem lowW_word {c : BitVec 128} (h : TabOk c lowW) {e : Nat} (he : e < 2) :
    vword c (2 * e) = 0 ∧ vword c (2 * e + 1) = 0xffffffff := by
  constructor
  · refine ext_bytes32 fun k hk => ?_
    rw [← vbyte_vword _ (by omega) hk, h _ (by omega), (lowW_val e he k hk).1]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide
  · refine ext_bytes32 fun k hk => ?_
    rw [← vbyte_vword _ (by omega) hk, h _ (by omega), (lowW_val e he k hk).2]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide

theorem vword_or (x y : BitVec 128) (i : Nat) : vword (x ||| y) i = vword x i ||| vword y i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [vword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, hj, decide_true, Bool.true_and]

theorem vword_andc (x y : BitVec 128) {i : Nat} (hi : i < 4) : vword (x &&& ~~~y) i = vword x i &&& ~~~vword y i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [vword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_not, hj,
    show 32 * (3 - i) + j < 128 by omega, decide_true, Bool.true_and]

/-- `half` and its words. -/
def lowF (x k : BitVec 64) : BitVec 64 :=
  let x1 : BitVec 32 := (x >>> 32).setWidth 32
  x1 ++ (x.setWidth 32 ^^^ (x1 &&& (k >>> 32).setWidth 32).rotateLeft 1)
def highF (x k : BitVec 64) : BitVec 64 :=
  let x2 : BitVec 32 := x.setWidth 32
  ((x >>> 32).setWidth 32 ^^^ (x2 ||| k.setWidth 32)) ++ x2

theorem fl_parts (x k : BitVec 64) : highF (lowF x k) k = Spec.Camellia.fl x k := by
  simp only [highF, lowF, app_hi, app_lo, Spec.Camellia.fl]
theorem flinv_parts (x k : BitVec 64) : lowF (highF x k) k = Spec.Camellia.flinv x k := by
  simp only [highF, lowF, app_hi, app_lo, Spec.Camellia.flinv]

theorem half_hi (x : BitVec 128) (e : Nat) : ((half x e) >>> 32).setWidth 32 = vword x (2 * e) := app_hi _ _
theorem half_lo (x : BitVec 128) (e : Nat) : (half x e).setWidth 32 = vword x (2 * e + 1) := app_lo _ _

theorem exec_and {s : State} {d n m : VSR} : exec (.xxlogic .and d n m) s = some (s.writeX d (s.readX n &&& s.readX m)) := rfl
theorem exec_or {s : State} {d n m : VSR} : exec (.xxlogic .or d n m) s = some (s.writeX d (s.readX n ||| s.readX m)) := rfl
theorem exec_andc {s : State} {d n m : VSR} : exec (.xxlogic .andc d n m) s = some (s.writeX d (s.readX n &&& ~~~s.readX m)) := rfl

theorem flLo_run {s : State} {x y : VSR} (hx : x ≠ .v .v0) (h1 : Count 1 (s.readX (.v .v3)))
    (hm : TabOk (s.readX (.f .vs10)) lowW) {k : BitVec 64} (hk : Dup (s.readX y) k) :
    VRun (flLo x y) s [x, .v .v0] fun t => ∀ e < 2, half (t.readX x) e = lowF (half (s.readX x) e) k := by
  refine .one exec_and (by simp) (.one (exec_vrl (k := 1) ?_) (by simp) (.one (exec_sldoi (w := 3) (by decide)) (by simp)
    (.one exec_and (by simp) (.one exec_xor (by simp) (.nil fun e he => ?_)))))
  · rw [readX_writeX_of_ne _ _ (by decide)]; exact h1
  · obtain ⟨m0, m1⟩ := lowW_word hm he
    simp only [readX_writeX, reduceCtorEq, ite_true, ite_false, hx, lowF]
    rw [half_hi, half_lo, ← hk e he, half_hi, half, vword_xor, vword_xor, vword_and, vword_and, m0, m1,
      vword_slV _ _ (by decide) (by omega), vword_slV _ _ (by decide) (by omega), ite_eq_right (show ¬ 2 * e + 1 + 3 < 4 by omega),
      show 2 * e + 1 + 3 - 4 = 2 * e by omega, vword_rotV _ _ (show 2 * e < 4 by omega), vword_and,
      show ∀ z : BitVec 32, z &&& 0 = 0 from fun _ => BitVec.and_zero, show ∀ z : BitVec 32, z ^^^ 0 = z from fun _ => BitVec.xor_zero,
      show (0xffffffff : BitVec 32) = BitVec.allOnes 32 by decide, BitVec.and_allOnes]

theorem flHi_run {s : State} {x y : VSR} (hx : x ≠ .v .v0)
    (hm : TabOk (s.readX (.f .vs10)) lowW) {k : BitVec 64} (hk : Dup (s.readX y) k) :
    VRun (flHi x y) s [x, .v .v0] fun t => ∀ e < 2, half (t.readX x) e = highF (half (s.readX x) e) k := by
  refine .one exec_or (by simp) (.one (exec_sldoi (w := 1) (by decide)) (by simp)
    (.one exec_andc (by simp) (.one exec_xor (by simp) (.nil fun e he => ?_))))
  obtain ⟨m0, m1⟩ := lowW_word hm he
  simp only [readX_writeX, reduceCtorEq, ite_true, ite_false, hx, highF]
  rw [half_hi, half_lo, ← hk e he, half_lo, half, vword_xor, vword_xor, vword_andc _ _ (by omega), vword_andc _ _ (by omega), m0, m1,
    vword_slV _ _ (by decide) (by omega), ite_eq_left (show 2 * e + 1 < 4 by omega), vword_or,
    show ~~~(0xffffffff : BitVec 32) = 0 by decide, show ~~~(0 : BitVec 32) = BitVec.allOnes 32 by decide, BitVec.and_allOnes,
    show ∀ z : BitVec 32, z &&& 0 = 0 from fun _ => BitVec.and_zero, show ∀ z : BitVec 32, z ^^^ 0 = z from fun _ => BitVec.xor_zero]

end VG.Proof.Camellia.PPC64LE
