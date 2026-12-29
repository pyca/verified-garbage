module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Step
public import VerifiedGarbage.Proof.SlhDsa.Thash4Sha2Spec
public import VerifiedGarbage.Proof.SlhDsa.Fld
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: the block of a chain step as bytes and as words, apart from the machine.

/-!
# SLH-DSA (SHA2) on x86-64: a step of a chain, as words

A lane's block (`msg`) is the end of the padded message of `F` or `PRF` whose
address has the fields that the rows and the shared words hold, so a step's
compression gives the first 16 bytes of its hash (`msg_hash`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2

open VG
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Spec.Sha256 (Word HashValue Block wordBytes compress)
open VG.Spec.SlhDsa (toByte)
open VG.Proof.Sha256 (md)
open VG.Proof.SlhDsa.Thash4Sha2

/-- The bytes of a value, whose words are in rows `r` to `r + 3`. -/
def vb (m : Nat → Word) (r : Nat) : List Byte := (List.range 4).flatMap fun k => wordBytes (m (r + k))

theorem vb_length (m : Nat → Word) (r : Nat) : (vb m r).length = 16 := rfl

/-- What the shared words hold for the layer and tree addresses `a16`, the
type `ty` and the hash address `h`. -/
structure Shared (E : Env) (a16 : List Byte) (ty h : Nat) : Prop where
  w0 : E.sh uW0 = a16.getD 3 0 ++ a16.getD 8 0 ++ a16.getD 9 0 ++ a16.getD 10 0
  w1 : E.sh uW1 = a16.getD 11 0 ++ a16.getD 12 0 ++ a16.getD 13 0 ++ a16.getD 14 0
  w2 : E.sh uW2 = a16.getD 15 0 ++ BitVec.ofNat 8 ty ++ (0 : Byte) ++ (0 : Byte)
  hash : E.sh uHash = BitVec.ofNat 32 h <<< 16
  pad : E.sh uPad = 0x8000
  len : E.sh uLen = 816

/-- What the shared words and a lane's words `m` hold for the layer and tree
addresses `a16`, the type `ty` and the last three words of the address. -/
structure Msg (E : Env) (m : Nat → Word) (a16 : List Byte) (ty κ c h : Nat) : Prop where
  w0 : E.sh uW0 = a16.getD 3 0 ++ a16.getD 8 0 ++ a16.getD 9 0 ++ a16.getD 10 0
  w1 : E.sh uW1 = a16.getD 11 0 ++ a16.getD 12 0 ++ a16.getD 13 0 ++ a16.getD 14 0
  w2 : E.sh uW2 = a16.getD 15 0 ++ BitVec.ofNat 8 ty ++ (BitVec.ofNat 32 κ).extractLsb' 24 8 ++ (BitVec.ofNat 32 κ).extractLsb' 16 8
  w3 : m 20 = BitVec.ofNat 32 κ <<< 16 ||| BitVec.ofNat 32 c >>> 16
  w4 : m 21 >>> 16 <<< 16 = BitVec.ofNat 32 c <<< 16 ||| BitVec.ofNat 32 h >>> 16
  w5 : E.sh uHash ||| m 21 <<< 16 = BitVec.ofNat 32 h <<< 16
  pad : E.sh uPad = 0x8000
  len : E.sh uLen = 816

theorem join (w v : Word) : (w.extractLsb' 8 8 ++ w.extractLsb' 0 8 ++ v.extractLsb' 24 8 ++ v.extractLsb' 16 8 : Word) =
    w <<< 16 ||| v >>> 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  simp only [BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp [h1, show i < 16 by omega_using [h1], show i < 32 by omega_using [h1]]
  · by_cases h2 : i < 16
    · simp [h1, h2, show i - 8 < 8 by omega_using [h2, h1], show 24 + (i - 8) = 16 + i by omega_using [h1]]
    · have z : v.getLsbD (16 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega_using [h2])
      by_cases h3 : i < 24
      · rw [ite_eq_left (show i - 8 - 8 < 8 by omega_using [h3, h2]), show i - 8 - 8 = i - 16 by omega_using []]
        simp [h1, h2, show ¬ i - 8 < 8 by omega_using [h2], show i - 16 < 8 by omega_using [h3, h2], hi, z]
      · rw [ite_eq_right (show ¬ i - 8 - 8 < 8 by omega_using [h3]), show 8 + (i - 8 - 8 - 8) = i - 16 by omega_using [h3]]
        simp [h1, h2, show ¬ i - 8 < 8 by omega_using [h2], show i - 8 - 8 - 8 < 8 by omega_using [h3, hi], hi, z]

theorem ofNat_byte (x k : Nat) (hk : k < 4) : BitVec.ofNat 8 (x / 256 ^ k) = (BitVec.ofNat 32 x).extractLsb' (8 * k) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, show 256 ^ k = 2 ^ (8 * k) by rw [Nat.pow_mul],
    Nat.testBit_div_two_pow]
  simp [hi, Nat.add_comm (8 * k) i, show i + 8 * k < 32 by omega_using [hk, hi]]

theorem toByte4 (x : Nat) : toByte x 4 = wordBytes (BitVec.ofNat 32 x) := by
  show [BitVec.ofNat 8 (x / 256 ^ 3), BitVec.ofNat 8 (x / 256 ^ 2), BitVec.ofNat 8 (x / 256 ^ 1), BitVec.ofNat 8 (x / 256 ^ 0)] = _
  rw [ofNat_byte x 3 (by decide), ofNat_byte x 2 (by decide), ofNat_byte x 1 (by decide), ofNat_byte x 0 (by decide)]; rfl

theorem shr16_zero {x : Nat} (h : x < 65536) : BitVec.ofNat 32 x >>> 16 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega_using [h])]
  exact Nat.div_eq_of_lt h

/-- The bytes of a small number's upper half are zero. -/
theorem hi_zero {x : Nat} (h : x < 65536) :
    (BitVec.ofNat 32 x).extractLsb' 24 8 = 0 ∧ (BitVec.ofNat 32 x).extractLsb' 16 8 = 0 := by
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega_using [h]),
      Nat.div_eq_of_lt (by omega_using [h])] <;> rfl

theorem shl_shl (x : Word) : x <<< 16 <<< 16 = 0 := by
  rw [← BitVec.shiftLeft_add]; exact BitVec.shiftLeft_eq_zero (by decide)

theorem shl_shr_shl (x : Word) : x <<< 16 >>> 16 <<< 16 = x <<< 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 16
  · simp [h]
  · simp [h, hi, show 16 + (i - 16) = i by omega_using [h]]

/-- The words of a chain: the hash address is the shared one. -/
theorem Shared.msg {E : Env} {a16 : List Byte} {ty κ c h : Nat} (hs : Shared E a16 ty h) (hκ : κ < 65536) (hc : c < 65536)
    (hh : h < 65536) {m : Nat → Word} (m20 : m 20 = BitVec.ofNat 32 κ <<< 16) (m21 : m 21 = BitVec.ofNat 32 c <<< 16) :
    Msg E m a16 ty κ c h := by
  obtain ⟨κ1, κ0⟩ := hi_zero hκ
  exact ⟨hs.w0, hs.w1, by rw [κ1, κ0]; exact hs.w2, by rw [m20, shr16_zero hc]; exact BitVec.or_zero.symm,
    by rw [m21, shr16_zero hh, shl_shr_shl]; exact BitVec.or_zero.symm, by rw [hs.hash, m21, shl_shl]; exact BitVec.or_zero,
    hs.pad, hs.len⟩

/-- The block of `ADRSᶜ ‖ M` for a 16-byte value. -/
theorem msg_block {E : Env} {pk a16 : List Byte} {ty κ c h : Nat} (hpk : pk.length = 16) (h16 : a16.length = 16)
    {m : Nat → Word} (hs : Msg E m a16 ty κ c h) :
    Spec.Sha256.parseBlock (fun k => (tail (pk ++ fld a16 ty κ c h ++ vb m 0)).getD k 0) = msg E m := by
  generalize hX : pk ++ fld a16 ty κ c h ++ vb m 0 = X
  have hl : X.length = 64 := by rw [← hX, List.length_append, List.length_append, hpk, fld_length h16, vb_length]
  have hn : nbOf X.length = 1 := by rw [hl]; rfl
  have g : ∀ q, X.getD (16 + q) 0 = (a16 ++ (wordBytes (BitVec.ofNat 32 ty) ++ (wordBytes (BitVec.ofNat 32 κ) ++
      (wordBytes (BitVec.ofNat 32 c) ++ (wordBytes (BitVec.ofNat 32 h) ++ vb m 0))))).getD q 0 := fun q => by
    rw [← hX, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hpk]; omega_using []), hpk,
      Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, fld, toByte4, toByte4, toByte4, toByte4]
    simp only [List.append_assoc]
  have ga : ∀ q < 16, X.getD (16 + q) 0 = a16.getD q 0 := fun q hq => by
    rw [g, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [h16]; exact hq), ← List.getD_eq_getElem?_getD]
  have gb : ∀ q, X.getD (32 + q) 0 = (wordBytes (BitVec.ofNat 32 ty) ++ (wordBytes (BitVec.ofNat 32 κ) ++
      (wordBytes (BitVec.ofNat 32 c) ++ (wordBytes (BitVec.ofNat 32 h) ++ vb m 0)))).getD q 0 := fun q => by
    rw [show 32 + q = 16 + (16 + q) by omega_using [], g, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [h16]; omega_using []), h16, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
  have tl : ∀ k < 64, (tail X).getD k 0 = tb X k := fun k hk => tail_getD (by rw [hl]; decide) (by rw [hn]; exact hk)
  funext i
  obtain ⟨i, hi⟩ := i
  simp only [Spec.Sha256.parseBlock]
  rw [tl _ (by omega_using [hi]), tl _ (by omega_using [hi]), tl _ (by omega_using [hi]), tl _ (by omega_using [hi])]
  -- A byte of the address or the value.
  have t0 : tb X 0 = a16.getD 3 0 := ga 3 (by decide)
  have tA : ∀ j, 1 ≤ j → j < 9 → tb X j = a16.getD (7 + j) 0 := fun j h₁ h₂ => by
    rw [← ga _ (by omega_using [h₂])]
    simp only [tb, adrsIdx, ite_eq_left (show j < 22 by omega_using [h₂]), ite_eq_right (show ¬ j = 0 by omega_using [h₁]), ite_eq_left h₂]
    exact congrArg (X.getD · 0) (by omega_using [])
  have tB : ∀ j, 10 ≤ j → j < 38 → tb X j = X.getD (32 + (j - 6)) 0 := fun j h₁ h₂ => by
    by_cases h22 : j < 22
    · simp only [tb, adrsIdx, ite_eq_left h22, ite_eq_right (show ¬ j = 0 by omega_using [h₁]),
        ite_eq_right (show ¬ j < 9 by omega_using [h₁]), ite_eq_right (show ¬ j = 9 by omega_using [h₁])]
      exact congrArg (X.getD · 0) (by omega_using [h₁])
    · simp only [tb, ite_eq_right h22, hl, ite_eq_left (show j < 64 - 26 by omega_using [h₂])]
      exact congrArg (X.getD · 0) (by omega_using [h₁])
  have t9 : tb X 9 = BitVec.ofNat 8 ty := by
    rw [show tb X 9 = X.getD (32 + 3) 0 from rfl, gb]
    exact (ofNat_byte ty 0 (by decide)).symm.trans (by rw [Nat.pow_zero, Nat.div_one])
  have tC : ∀ j, 38 < j → j < 56 → tb X j = 0 := fun j h₁ h₂ => by
    simp only [tb, hl, show nbOf 64 = 1 from rfl, ite_eq_right (show ¬ j < 22 by omega_using [h₁]), ite_eq_right (show ¬ j < 64 - 26 by omega_using [h₁]),
      ite_eq_right (show ¬ j = 64 - 26 by omega_using [h₁]), ite_eq_left (show j < 64 * 1 - 8 by omega_using [h₂])]
  have t38 : tb X 38 = 0x80 := by
    simp only [tb, hl]; rfl
  have tD : ∀ j, 56 ≤ j → j < 64 → tb X j = (816 : BitVec 64).extractLsb' (8 * (63 - j)) 8 := fun j h₁ h₂ => by
    simp only [tb, hl, show nbOf 64 = 1 from rfl, ite_eq_right (show ¬ j < 22 by omega_using [h₁]), ite_eq_right (show ¬ j < 64 - 26 by omega_using [h₁]),
      ite_eq_right (show ¬ j = 64 - 26 by omega_using [h₁]), ite_eq_right (show ¬ j < 64 * 1 - 8 by omega_using [h₁])]
    rfl
  match i, hi with
  | 0, _ =>
    rw [t0, tA _ (by decide) (by decide), tA _ (by decide) (by decide), tA _ (by decide) (by decide)]; exact hs.w0.symm
  | 1, _ =>
    rw [tA _ (by decide) (by decide), tA _ (by decide) (by decide), tA _ (by decide) (by decide), tA _ (by decide) (by decide)]
    exact hs.w1.symm
  | 2, _ =>
    rw [tA _ (by decide) (by decide), show 4 * 2 + 1 = 9 from rfl, t9, tB _ (by decide) (by decide), tB _ (by decide) (by decide), gb, gb]
    exact hs.w2.symm
  | 3, _ =>
    rw [tB _ (by decide) (by decide), tB _ (by decide) (by decide), tB _ (by decide) (by decide), tB _ (by decide) (by decide),
      gb, gb, gb, gb]
    exact (join (BitVec.ofNat 32 κ) (BitVec.ofNat 32 c)).trans hs.w3.symm
  | 4, _ =>
    rw [tB _ (by decide) (by decide), tB _ (by decide) (by decide), tB _ (by decide) (by decide), tB _ (by decide) (by decide),
      gb, gb, gb, gb]
    exact (join (BitVec.ofNat 32 c) (BitVec.ofNat 32 h)).trans hs.w4.symm
  | 5, _ =>
    rw [tB _ (by decide) (by decide), tB _ (by decide) (by decide), tB _ (by decide) (by decide), tB _ (by decide) (by decide),
      gb, gb, gb, gb]
    refine (join (BitVec.ofNat 32 h) (m 0)).trans ?_
    rw [← hs.w5, BitVec.or_comm, ← BitVec.or_assoc]; rfl
  | 6, _ =>
    rw [tB _ (by decide) (by decide), tB _ (by decide) (by decide), tB _ (by decide) (by decide), tB _ (by decide) (by decide),
      gb, gb, gb, gb]
    exact join (m 0) (m 1)
  | 7, _ =>
    rw [tB _ (by decide) (by decide), tB _ (by decide) (by decide), tB _ (by decide) (by decide), tB _ (by decide) (by decide),
      gb, gb, gb, gb]
    exact join (m 1) (m 2)
  | 8, _ =>
    rw [tB _ (by decide) (by decide), tB _ (by decide) (by decide), tB _ (by decide) (by decide), tB _ (by decide) (by decide),
      gb, gb, gb, gb]
    exact join (m 2) (m 3)
  | 9, _ =>
    rw [tB _ (by decide) (by decide), tB _ (by decide) (by decide), show 4 * 9 + 2 = 38 from rfl, t38, tC _ (by decide) (by decide),
      gb, gb]
    refine (join (m 3) 0x80000000#32).trans ?_
    rw [show msg E m ⟨9, _⟩ = m 3 <<< 16 ||| E.sh uPad from rfl, hs.pad]; rfl
  | 10, _ =>
    rw [tC _ (by decide) (by decide), tC _ (by decide) (by decide), tC _ (by decide) (by decide), tC _ (by decide) (by decide)]; rfl
  | 11, _ =>
    rw [tC _ (by decide) (by decide), tC _ (by decide) (by decide), tC _ (by decide) (by decide), tC _ (by decide) (by decide)]; rfl
  | 12, _ =>
    rw [tC _ (by decide) (by decide), tC _ (by decide) (by decide), tC _ (by decide) (by decide), tC _ (by decide) (by decide)]; rfl
  | 13, _ =>
    rw [tC _ (by decide) (by decide), tC _ (by decide) (by decide), tC _ (by decide) (by decide), tC _ (by decide) (by decide)]; rfl
  | 14, _ =>
    rw [tD _ (by decide) (by decide), tD _ (by decide) (by decide), tD _ (by decide) (by decide), tD _ (by decide) (by decide)]; rfl
  | 15, _ =>
    rw [tD _ (by decide) (by decide), tD _ (by decide) (by decide), tD _ (by decide) (by decide), tD _ (by decide) (by decide)]
    exact Eq.trans (by decide) hs.len.symm
  | n + 16, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left ..))

/-- A lane's compression is the hash of the address and the value. -/
theorem Msg.th {E : Env} {pk a16 : List Byte} {ty κ c h : Nat} (hpk : pk.length = 16) (h16 : a16.length = 16)
    {m m' : Nat → Word} (hs : Msg E m a16 ty κ c h) {H : HashValue}
    (hH : H = md.compressList Spec.Sha256.H0 (pk ++ toByte 0 (64 - pk.length)) 1) {r : Nat}
    (hm : ∀ k, (hk : k < 4) → m' (r + k) = (compress H (msg E m))[k]) :
    vb m' r = sha2Th pk (pk ++ fld a16 ty κ c h ++ vb m 0) 16 := by
  have hl : (pk ++ fld a16 ty κ c h ++ vb m 0).length = 64 := by
    rw [List.length_append, List.length_append, hpk, fld_length h16, vb_length]
  rw [sha2Th_blocks _ _ (by rw [hl]; decide), hl, show nbOf 64 = 1 from rfl, ← hH]
  have e : md.compressList H (tail (pk ++ fld a16 ty κ c h ++ vb m 0)) 1 = compress H (msg E m) := by
    rw [← msg_block hpk h16 hs]
    show compress H (Spec.Sha256.parseBlock fun k => (tail _).getD (64 * 0 + k) 0) = _
    simp only [Nat.mul_zero, Nat.zero_add]
  rw [e]
  have d : ∀ V : HashValue, (md.digest V).take 16 = wordBytes V[0] ++ (wordBytes V[1] ++ (wordBytes V[2] ++ wordBytes V[3])) := by
    intro V
    obtain ⟨⟨l⟩, hl⟩ := V
    match l, hl with
    | [a, b, c, d, e, f, g, h], _ => rfl
  rw [d, ← hm 0 (by decide), ← hm 1 (by decide), ← hm 2 (by decide), ← hm 3 (by decide)]
  rfl

/-- `Msg.th` for a chain. -/
theorem msg_hash {E : Env} {pk a16 : List Byte} {ty κ c h : Nat} (hpk : pk.length = 16) (h16 : a16.length = 16)
    (hs : Shared E a16 ty h) (hκ : κ < 65536) (hc : c < 65536) (hh : h < 65536) {m m' : Nat → Word}
    (m20 : m 20 = BitVec.ofNat 32 κ <<< 16) (m21 : m 21 = BitVec.ofNat 32 c <<< 16) {H : HashValue}
    (hH : H = md.compressList Spec.Sha256.H0 (pk ++ toByte 0 (64 - pk.length)) 1) {r : Nat}
    (hm : ∀ k, (hk : k < 4) → m' (r + k) = (compress H (msg E m))[k]) :
    vb m' r = sha2Th pk (pk ++ fld a16 ty κ c h ++ vb m 0) 16 :=
  (hs.msg hκ hc hh m20 m21).th hpk h16 hH hm

end VG.Proof.SlhDsa.X86_64.WotsSha2
