module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Rej8
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Zmm
public import VerifiedGarbage.Proof.MlDsa.Sample.RejNtt
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShortCT
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttLoop
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.ResidueKeep
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.X86_64.ZFrame
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Rej8
meta import VerifiedGarbage.Proof.MlKem.X86_64.S4Zmm
meta import VerifiedGarbage.Proof.MlDsa.Sample.RejNtt
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShortCT
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttLoop
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Sha3.Arith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueKeep
meta import VerifiedGarbage.Proof.Framework.X86_64.Syms
meta import VerifiedGarbage.Proof.Framework.X86_64.Words
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.Framework.X86_64.Sse
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# ML-DSA on x86-64 with AVX2 and AVX-512: `vg_mldsa_rej_ntt_parse`

The loop of `RejNTTPoly` over 840 bytes. `LAt σ m s`: the coefficients of the
first `m` candidates are stored.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sample.Parse

open VG VG.X86_64
open VG.Proof.MlKem.X86_64
open VG.Impl.MlDsa.X86_64.Sample (rnBody)
open VG.Impl.MlDsa.X86_64.Sample.Rej8
open VG.Impl.MlKem.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (vb)
open VG.Proof.MlDsa.Sample
open VG.Proof.MlKem.X86_64.S4 (wp_vst256 byteY laneP perm_lane byte_laneP byte_ofBytes' toNat_dword_ofBytes bsum bsum_lt bsum_congr bsum_add byteMask_eq halves256 itT itF
  LUpd wp_vbin wp_vld256 wp_vpermq wp_vpmovmskb wp_vtbl wp_zld wp_zpermw wp_zbin wp_zshuf wp_zcmplt ZUpd byteZ wordZ zpermL permI permI_lt permL zword_permL zlane_load perm_byte
  foldl_bsum)
open VG.Spec.MlDsa (Zq q)
open VG.Spec.Sha3 (bytesAt)

/-! ## The candidates -/

/-- The `vpshufb` mask of lane `l`: bytes `4 l + 3 i` to
`4 l + 3 i + 2` to doubleword `i`. -/
def shufD (l : Nat) : BitVec 128 :=
  if l = 0 then 0x800b0a09800807068005040380020100#128 else 0x800f0e0d800c0b0a8009080780060504#128

/-- `2²³ - 1` in each doubleword. -/
def mskD : BitVec 128 := 0x007fffff007fffff007fffff007fffff#128

/-- `q` in each doubleword. -/
def qD : BitVec 128 := 0x007fe001007fe001007fe001007fe001#128

theorem pshufb_shufD (a : BitVec 128) {l : Nat} (hl : l < 2) :
    XBinOp.eval .pshufb a (shufD l) = ofBytes fun j => if j % 4 < 3 then byte a (4 * l + 3 * (j / 4) + j % 4) else 0 := by
  rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl <;>
  · simp only [XBinOp.eval, ofBytes, shufD]
    rfl

/-- Lane `l` of the candidates, from the 32 bytes `X`. -/
def candD (X : BitVec 256) (l : Nat) : BitVec 128 :=
  XBinOp.eval .pand (XBinOp.eval .pshufb (laneP X l) (shufD l)) mskD

/-- Candidate `k` of the 24 bytes of `X`: `RejNTTPoly`'s value of bytes `3 k` to `3 k + 2`. -/
abbrev candK (X : BitVec 256) (k : Nat) : Nat := rnZ (byteY X (3 * k)) (byteY X (3 * k + 1)) (byteY X (3 * k + 2))

theorem dword_mskD {i : Nat} (hi : i < 4) : dword mskD i = 0x7fffff#32 := by
  rcases cases4 hi with rfl | rfl | rfl | rfl <;> rfl

theorem dword_qD {i : Nat} (hi : i < 4) : dword qD i = 0x7fe001#32 := by
  rcases cases4 hi with rfl | rfl | rfl | rfl <;> rfl

theorem dword_pand' (a b : BitVec 128) (i : Nat) : dword (XBinOp.eval .pand a b) i = dword a i &&& dword b i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [XBinOp.eval, getLsbD_dword, BitVec.getLsbD_and]
  cases decide (j < 32) <;> simp

theorem mask_dword (a : BitVec 128) {l i : Nat} (hl : l < 2) (hi : i < 4) :
    (dword (XBinOp.eval .pand (XBinOp.eval .pshufb a (shufD l)) mskD) i).toNat =
      rnZ (byte a (4 * l + 3 * i)) (byte a (4 * l + 3 * i + 1)) (byte a (4 * l + 3 * i + 2)) := by
  rw [dword_pand', dword_mskD hi, BitVec.toNat_and, show (0x7fffff#32).toNat = 2 ^ 23 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, pshufb_shufD _ hl, toNat_dword_ofBytes _ hi]
  simp only [show (4 * i) % 4 < 3 by omega_using [], show (4 * i + 1) % 4 < 3 by omega_using [], show (4 * i + 2) % 4 < 3 by omega_using [],
    show ¬ (4 * i + 3) % 4 < 3 by omega_using [], ↓reduceIte, show (0 : BitVec 8).toNat = 0 from rfl,
    show 4 * l + 3 * (4 * i / 4) + 4 * i % 4 = 4 * l + 3 * i by omega_using [],
    show 4 * l + 3 * ((4 * i + 1) / 4) + (4 * i + 1) % 4 = 4 * l + 3 * i + 1 by omega_using [],
    show 4 * l + 3 * ((4 * i + 2) / 4) + (4 * i + 2) % 4 = 4 * l + 3 * i + 2 by omega_using []]
  have b0 := (byte a (4 * l + 3 * i)).isLt
  have b1 := (byte a (4 * l + 3 * i + 1)).isLt
  have b2 := (byte a (4 * l + 3 * i + 2)).isLt
  simp only [rnZ]
  omega_using []

theorem cand_dword (X : BitVec 256) {l i : Nat} (hl : l < 2) (hi : i < 4) :
    (dword (candD X l) i).toNat = candK X (4 * l + i) := by
  rw [candD, mask_dword _ hl hi, byte_laneP _ (by omega_using [hl, hi]), byte_laneP _ (by omega_using [hl, hi]),
    byte_laneP _ (by omega_using [hl, hi]), show 8 * l + (4 * l + 3 * i) = 3 * (4 * l + i) by omega_using [],
    show 8 * l + (4 * l + 3 * i + 1) = 3 * (4 * l + i) + 1 by omega_using [],
    show 8 * l + (4 * l + 3 * i + 2) = 3 * (4 * l + i) + 2 by omega_using []]

theorem rnZ_lt (a b c : Byte) : rnZ a b c < 2 ^ 23 := by
  have b0 := a.isLt
  have b1 := b.isLt
  have := Nat.mod_lt c.toNat (show 128 > 0 by decide)
  simp only [rnZ]
  omega_using []

theorem dword_psubd (a b : BitVec 128) {i : Nat} (hi : i < 4) :
    dword (XBinOp.eval .psubd a b) i = dword a i - dword b i := by
  rcases cases4 hi with rfl | rfl | rfl | rfl <;> simp [XBinOp.eval]

/-- The sign of `x - q`, for `x < 2²³`. -/
theorem msb_sub_q {x : BitVec 32} (hx : x.toNat < 2 ^ 23) :
    (x - 0x7fe001#32).getLsbD 31 = decide (x.toNat < Spec.MlDsa.q) := by
  rw [show (x - 0x7fe001#32).getLsbD 31 = (x - 0x7fe001#32).msb from (BitVec.msb_eq_getLsbD_last _).symm,
    BitVec.msb_eq_decide, BitVec.toNat_sub, show (0x7fe001#32).toNat = 8380417 from rfl]
  simp only [Spec.MlDsa.q]
  by_cases h : x.toNat < 8380417 <;> simp [h] <;> omega_arith

theorem ea_aJ (s : State) : s.ea aJ = s.gpr .r15 + BitVec.ofNat 64 (4 * (s.gpr .rdi).toNat) := by
  simp only [State.ea, aJ, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega_using []

/-- The value of candidate `k` of the bytes `g`. -/
abbrev candG (g : Nat → Byte) (k : Nat) : Nat := rnZ (g (3 * k)) (g (3 * k + 1)) (g (3 * k + 2))

/-- What one iteration adds, with room for it. -/
abbrev addG (g : Nat → Byte) (k : Nat) : List Zq :=
  if candG g k < Spec.MlDsa.q then [Fin.ofNat Spec.MlDsa.q (candG g k)] else []

theorem rnStep_room {a : List Zq} (h : a.length < Spec.MlDsa.n) (g : Nat → Byte) (k : Nat) :
    rnStep a (g (3 * k)) (g (3 * k + 1)) (g (3 * k + 2)) = a ++ addG g k := by
  unfold rnStep addG; rw [itT h]; split <;> simp

/-- `k` iterations on the bytes `g`, from `a`. -/
def stepsG (a : List Zq) (g : Nat → Byte) : Nat → List Zq
  | 0 => a
  | k + 1 => rnStep (stepsG a g k) (g (3 * k)) (g (3 * k + 1)) (g (3 * k + 2))

/-- The candidates of lane `l` of `X` are those of the bytes `g`. -/
abbrev CandOf (X : BitVec 256) (g : Nat → Byte) (l : Nat) : Prop := ∀ i < 4, candK X (4 * l + i) = candG g (4 * l + i)

/-! ## A group's coefficients -/

/-- Iterations whose candidates are all less than `q`. -/
theorem stepsG_all {a : List Zq} {n : Nat} (ha : a.length + n ≤ Spec.MlDsa.n) {g : Nat → Byte} (h : ∀ k < n, candG g k < q) :
    ∀ k ≤ n, stepsG a g k = a ++ (List.range k).map fun i => Fin.ofNat q (candG g i)
  | 0, _ => by simp [stepsG]
  | k + 1, hk => by
    rw [stepsG, stepsG_all ha h k (by omega_using [hk]), rnStep_room (by
      rw [List.length_append, List.length_map, List.length_range]; omega_using [ha, hk]), List.range_succ, List.map_append,
      List.append_assoc]
    simp [h k (by omega_using [hk])]

/-- The coefficients `L ++ A` are stored after a write of `V`, `N` doublewords of which the first are the
coefficients `A`, at `a[|L|]`. -/
theorem stored_write {m : Mem} {p : Addr} {L A : List Zq} {N w : Nat} (h : Stored m p L) (hl : L.length + N ≤ 256)
    (hA : A.length ≤ N) (V : BitVec w) (hw : w = 32 * N) (hV : ∀ i < A.length, (V.extractLsb' (32 * i) 32).toNat = (A.getD i 0).val) :
    Stored (m.writeW (coeffAddr p L.length) V) p (L ++ A) := by
  intro k hk
  rw [List.length_append] at hk
  rw [coeffAt_eq]
  by_cases hkL : k < L.length
  · have := readW_writeW_off m p V (d := 4 * k) (e := 4 * L.length) (n := 4) (by omega_using [hl, hk, hA]) (by omega_using [hl, hw]) (by omega_using [hkL])
    rw [this, show (L ++ A).getD k 0 = L.getD k 0 by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hkL]]
    exact h k hkL
  · have e := readW_writeW_inside m (coeffAddr p L.length) V (k := 4 * (k - L.length)) (n := 4) (by omega_using [hk, hw, hkL, hA]) (by omega_using [hl, hw])
    rw [coeffAddr, Offset.add_add, show 4 * L.length + 4 * (k - L.length) = 4 * k by omega_using [hkL]] at e
    rw [e, show (L ++ A).getD k 0 = A.getD (k - L.length) 0 by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (show L.length ≤ k by omega_using [hkL])]]
    apply BitVec.eq_of_toNat_eq
    rw [zw_toNat, show 8 * (4 * (k - L.length)) = 32 * (k - L.length) by omega_using [], hV _ (by omega_using [hk, hkL])]

/-- The first `n` of `N` candidates `f` are less than `q`, and the next is not. -/
structure Lead (N : Nat) (f : Nat → Nat) (n : Nat) : Prop where
  le : n ≤ N
  lt : ∀ k < n, f k < q
  stop : n < N → ¬ f n < q

/-- That number of candidates. -/
def lead (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => if lead f N = N ∧ f N < q then N + 1 else lead f N

theorem lead_ok (f : Nat → Nat) : ∀ N, Lead N f (lead f N)
  | 0 => ⟨Nat.le_refl _, fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 => by
    have h := lead_ok f N
    have hl := h.le
    unfold lead
    by_cases c : lead f N = N ∧ f N < q
    · rw [itT c]
      exact ⟨Nat.le_refl _, fun k hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (fun hk => h.lt k (by rw [c.1]; exact hk)) fun e => by rw [e]; exact c.2,
        fun h => absurd h (Nat.lt_irrefl _)⟩
    · rw [itF c]
      refine ⟨Nat.le_succ_of_le hl, h.lt, fun _ hq => ?_⟩
      rcases Nat.lt_or_eq_of_le hl with h1 | h1
      · exact h.stop h1 hq
      · exact c ⟨h1, by rw [h1] at hq; exact hq⟩

theorem Lead.eq {N n : Nat} {f : Nat → Nat} (h : Lead N f n) : n = lead f N := by
  have h' := lead_ok f N
  rcases Nat.lt_trichotomy n (lead f N) with c | c | c
  · exact absurd (h'.lt n c) (h.stop (Nat.lt_of_lt_of_le c h'.le))
  · exact c
  · exact absurd (h.lt _ c) (h'.stop (Nat.lt_of_lt_of_le c h.le))

/-- Whether they are all less than `q`. -/
def allB (N : Nat) (f : Nat → Nat) : Bool := (List.range N).all fun k => decide (f k < q)

theorem allB_iff {N : Nat} {f : Nat → Nat} : allB N f = true ↔ ∀ k < N, f k < q := by
  simp only [allB, List.all_eq_true, List.mem_range, decide_eq_true_iff]

/-! ## The test -/

/-- Bit 3 of the hexadecimal digit of each of the eight candidates less than `q`. -/
def good (f : Nat → Nat) : BitVec 32 := BitVec.ofNat 32 (bsum (fun j => decide (j % 4 = 3 ∧ f (j / 4) < q)) 32)

/-- The last of the `c` bits of each candidate that is not less than `q`. -/
def bad (c : Nat) (f : Nat → Nat) : BitVec 64 := BitVec.ofNat 64 (bsum (fun j => decide (j % c = c - 1 ∧ ¬ f (j / c) < q)) 32)

theorem bsum_bit (f : Nat → Bool) {n k : Nat} (hk : k < n) : (bsum f n).testBit k = f k := by
  have e : bsum f n = bsum f k + 2 ^ k * bsum (fun i => f (k + i)) (1 + (n - k - 1)) := by
    rw [← bsum_add, show k + (1 + (n - k - 1)) = n by omega_using [hk]]
  rw [e, Nat.testBit_eq_decide_div_mod_eq, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt (bsum_lt f k), bsum_add]
  simp only [bsum, Nat.add_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.pow_one]
  cases f k <;> simp <;> omega_using []

/-- Doubleword `k` of two lanes. -/
theorem dword_lanes (f : Nat → BitVec 128) {k : Nat} (hk : k < 8) :
    (f 1 ++ f 0).extractLsb' (32 * k) 32 = dword (f (k / 4)) (k % 4) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [getLsbD_dword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  by_cases h4 : k < 4
  · rw [itT (by omega_using [h4, hj]), Nat.div_eq_of_lt h4, Nat.mod_eq_of_lt h4]
  · rw [itF (by omega_using [h4]), show k / 4 = 1 by omega_using [hk, h4]]
    exact congrArg (fun x => decide (j < 32) && (f 1).getLsbD x) (by omega_using [h4, hk])

/-- The sign of doubleword `k`. -/
theorem sign_bit (f : Nat → BitVec 128) {k : Nat} (hk : k < 8) :
    (f 1 ++ f 0).getLsbD (8 * (4 * k + 3) + 7) = (dword (f (k / 4)) (k % 4)).getLsbD 31 := by
  rw [← dword_lanes f hk, BitVec.getLsbD_extractLsb', decide_eq_true (show 31 < 32 by decide), Bool.true_and]
  exact congrArg _ (by omega_using [])

theorem good_bit (f : Nat → Nat) {i : Nat} (hi : i < 32) : (good f).getLsbD i = decide (i % 4 = 3 ∧ f (i / 4) < q) := by
  rw [good, BitVec.getLsbD_ofNat, bsum_bit _ hi, decide_eq_true hi, Bool.true_and]

theorem bad_bit (c : Nat) (f : Nat → Nat) (i : Nat) : (bad c f).getLsbD i = decide (i < 32 ∧ i % c = c - 1 ∧ ¬ f (i / c) < q) := by
  by_cases hi : i < 32
  · rw [bad, BitVec.getLsbD_ofNat, bsum_bit _ hi, decide_eq_true (show i < 64 by omega_using [hi]), Bool.true_and]
    exact decide_eq_decide.mpr ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩
  · rw [bad, BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bsum_lt _ 32) (Nat.pow_le_pow_right (by decide) (by omega_using [hi]))),
      Bool.and_false]
    exact (decide_eq_false fun h => hi h.1).symm

theorem digit_bit : ∀ i < 32, (0x88888888#32).getLsbD i = decide (i % 4 = 3) := by decide

theorem good_xor (f : Nat → Nat) : (good f ^^^ 0x88888888#32).setWidth 64 = bad 4 f := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and, bad_bit]
  by_cases h : i < 32
  · rw [BitVec.getLsbD_xor, good_bit f h, digit_bit i h]
    by_cases h1 : i % 4 = 3 <;> by_cases h2 : f (i / 4) < q <;> simp [h, h1, h2]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega_using [h]), decide_eq_false fun c => h c.1]

theorem bad_zero {c N : Nat} (hN : c * N = 32) {f : Nat → Nat} (h : allB N f = true) : bad c f = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [bad_bit, show (0 : BitVec 64) = 0#64 from rfl, BitVec.getLsbD_zero]
  exact decide_eq_false fun e => e.2.2 (allB_iff.mp h _ (Nat.div_lt_of_lt_mul (by rw [hN]; exact e.1)))

/-- The first of the bits of `bad` is that of the first candidate not less than `q`. -/
theorem bad_first {c k N : Nat} (hc : c = 2 ^ k) (hN : c * N = 32) {f : Nat → Nat} (h : allB N f = false) :
    bad c f ≠ 0 ∧ lead f N < N ∧ (bad c f).ctz >>> k = BitVec.ofNat 64 (lead f N) := by
  have hc0 : 0 < c := by rw [hc]; exact Nat.two_pow_pos k
  have h0 : bad c f ≠ 0 := fun e => by
    refine Bool.false_ne_true (h.symm.trans (allB_iff.mpr fun j hj => Classical.byContradiction fun hq => ?_))
    have b := bad_bit c f (c * j + (c - 1))
    have h1 : (c * j + (c - 1)) % c = c - 1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hc0 (by decide))]
    have h2 : (c * j + (c - 1)) / c = j := by rw [Nat.mul_add_div hc0, Nat.div_eq_of_lt (Nat.sub_lt hc0 (by decide)), Nat.add_zero]
    have h3 : c * (j + 1) ≤ 32 := by rw [← hN]; exact Nat.mul_le_mul_left c hj
    rw [Nat.mul_add, Nat.mul_one] at h3
    rw [e, h1, h2, decide_eq_true ⟨by omega_using [h3, hc0], rfl, hq⟩] at b
    exact Bool.false_ne_true ((BitVec.getLsbD_zero).symm.trans b)
  have ht := BitVec.getLsbD_true_ctz_of_ne_zero h0
  rw [bad_bit] at ht
  obtain ⟨t1, t2, t3⟩ := of_decide_eq_true ht
  have hd : (bad c f).ctz.toNat / c < N := Nat.div_lt_of_lt_mul (by rw [hN]; exact t1)
  have hl : Lead N f ((bad c f).ctz.toNat / c) := ⟨Nat.le_of_lt hd, fun j hj => Classical.byContradiction fun hq => by
    have h1 : (c * j + (c - 1)) % c = c - 1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hc0 (by decide))]
    have h2 : (c * j + (c - 1)) / c = j := by rw [Nat.mul_add_div hc0, Nat.div_eq_of_lt (Nat.sub_lt hc0 (by decide)), Nat.add_zero]
    have h3 : c * (j + 1) ≤ c * ((bad c f).ctz.toNat / c) := Nat.mul_le_mul_left c hj
    have h4 := Nat.mul_div_le (bad c f).ctz.toNat c
    rw [Nat.mul_add, Nat.mul_one] at h3
    have b := bad_bit c f (c * j + (c - 1))
    rw [BitVec.getLsbD_false_of_lt_ctz (by omega_using [h3, h4, hc0]), h1, h2, decide_eq_true ⟨by omega_using [h3, h4, hc0, t1], rfl, hq⟩] at b
    exact Bool.false_ne_true b, fun _ => t3⟩
  rw [← hl.eq]
  refine ⟨h0, hd, BitVec.eq_of_toNat_eq ?_⟩
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hc, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (bad c f).ctz.isLt)]

/-- The comparison of `cand`, on its 32 bytes. -/
theorem good_mask {Y : BitVec 256} {f : Nat → Nat} (hf : ∀ k < 8, candK Y k = f k) :
    (byteMask (XBinOp.eval .psubd (candD Y 1) qD ++ XBinOp.eval .psubd (candD Y 0) qD) 32).setWidth 32 &&& 0x88888888#32 = good f := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, digit_bit i hi, good_bit f hi, BitVec.getLsbD_setWidth, byteMask_eq _ (show 32 ≤ 64 by decide),
    BitVec.getLsbD_ofNat, bsum_bit _ hi, decide_eq_true hi, decide_eq_true (show i < 64 by omega_using [hi]), Bool.true_and, Bool.true_and]
  by_cases h3 : i % 4 = 3
  · obtain ⟨k, rfl⟩ : ∃ k, i = 4 * k + 3 := ⟨i / 4, by omega_using [h3]⟩
    have hk : k < 8 := by omega_using [hi]
    have hl : k / 4 < 2 := by omega_using [hk]
    have hi : k % 4 < 4 := by omega_using []
    have ec := cand_dword Y hl hi
    rw [show 4 * (k / 4) + k % 4 = k by omega_using []] at ec
    have em := msb_sub_q (x := dword (candD Y (k / 4)) (k % 4)) (by rw [ec]; exact rnZ_lt ..)
    rw [sign_bit (fun l => XBinOp.eval .psubd (candD Y l) qD) hk, dword_psubd _ _ hi, dword_qD hi, em, ec, hf k hk,
      show (4 * k + 3) / 4 = k by omega_using [], decide_eq_true h3, Bool.and_true]
    exact decide_eq_decide.mpr ⟨fun h => ⟨h3, h⟩, fun h => h.2⟩
  · rw [decide_eq_false h3, Bool.and_false, decide_eq_false fun h => h3 h.1]

/-! ## Sixteen candidates -/

/-- `2¹⁶` in each doubleword. -/
def cmpD : BitVec 128 := 0x00010000000100000001000000010000#128

/-- Candidate `k` of the 48 bytes of `X`. -/
abbrev candKZ (X : BitVec 512) (k : Nat) : Nat := rnZ (byteZ X (3 * k)) (byteZ X (3 * k + 1)) (byteZ X (3 * k + 2))

/-- Lane `l` of the candidates, from the 64 bytes `X`. -/
def candDZ (X : BitVec 512) (l : Nat) : BitVec 128 :=
  XBinOp.eval .pand (XBinOp.eval .pshufb (zpermL X l) (shufD 0)) mskD

theorem candZ_dword (X : BitVec 512) {l i : Nat} (hi : i < 4) : (dword (candDZ X l) i).toNat = candKZ X (4 * l + i) := by
  rw [candDZ, mask_dword _ (by decide) hi, perm_byte _ (by omega_using [hi]), perm_byte _ (by omega_using [hi]),
    perm_byte _ (by omega_using [hi]), show 12 * l + (4 * 0 + 3 * i) = 3 * (4 * l + i) by omega_using [],
    show 12 * l + (4 * 0 + 3 * i + 1) = 3 * (4 * l + i) + 1 by omega_using [],
    show 12 * l + (4 * 0 + 3 * i + 2) = 3 * (4 * l + i) + 2 by omega_using []]

/-- The words of a doubleword. -/
theorem word_dword (x : BitVec 128) (j : Nat) :
    (word x j).toNat = (dword x (j / 2)).toNat / 65536 ^ (j % 2) % 65536 := by
  have e : word x j = (dword x (j / 2)).extractLsb' (16 * (j % 2)) 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', getLsbD_dword, word, BitVec.getLsbD_extractLsb',
      decide_eq_true (show 16 * (j % 2) + i < 32 by omega_using [hi]), Bool.true_and]
    exact congrArg (fun n => decide (i < 16) && x.getLsbD n) (by omega_using [])
  rw [e, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- The comparison of word `j` of `x - q`. -/
theorem word_lt {x d : BitVec 128} {j : Nat} (hj : j < 8) (hx : (dword x (j / 2)).toNat < 2 ^ 23)
    (hd : d = XBinOp.eval .psubd x qD) :
    (word d j).toNat < (word cmpD j).toNat ↔ decide (j % 2 = 1 ∧ ¬ (dword x (j / 2)).toNat < q) = true := by
  subst hd
  have hc : (word cmpD j).toNat = j % 2 := (by decide : ∀ j < 8, (word cmpD j).toNat = j % 2) j hj
  rw [hc, word_dword, dword_psubd _ _ (by omega_using [hj]), dword_qD (by omega_using [hj]), BitVec.toNat_sub,
    show (0x7fe001#32).toNat = 8380417 from rfl, decide_eq_true_iff]
  generalize (dword x (j / 2)).toNat = y at hx
  simp only [q, Spec.MlDsa.q]
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h]
  · simp
  · rw [Nat.pow_one]; omega_arith

/-! ## The function -/

/-- `parse(x = rdi, a = rsi) -> eax`. -/
def parK : Contract isa where
  pre s := s.rd = [⟨s.gpr .rdi, 840⟩] ∧ s.wr = [pR (s.gpr .rsi)] ∧ Region.Disjoint ⟨s.gpr .rdi, 840⟩ (pR (s.gpr .rsi)) ∧
    (retR s).Disjoint (pR (s.gpr .rsi))
  post s s' := (s'.gpr .rax).setWidth 32 = (if (rnFold [] (bytesAt s.mem (s.gpr .rdi) 840)).length = 256 then 1 else 0) ∧
    Stored s'.mem (s.gpr .rsi) (rnFold [] (bytesAt s.mem (s.gpr .rdi) 840))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rsp = s₂.gpr .rsp ∧
    bytesAt s₁.mem (s₁.gpr .rdi) 840 = bytesAt s₂.mem (s₂.gpr .rdi) 840

/-- The input. -/
abbrev X (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .rdi) 840

/-- The coefficients of the first `m` candidates. -/
abbrev Lt (σ : State) (m : Nat) : List Zq := rnFold [] ((X σ).take (3 * m))

abbrev vol : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r15]

/-- After `m` candidates. -/
structure LAt (σ : State) (m : Nat) (s : State) : Prop where
  rsi : s.gpr .rsi = σ.gpr .rdi + BitVec.ofNat 64 (3 * m)
  rdi : s.gpr .rdi = BitVec.ofNat 64 (Lt σ m).length
  r15 : s.gpr .r15 = σ.gpr .rsi
  r9 : s.gpr .r9 = σ.gpr .r15
  stored : Stored s.mem (σ.gpr .rsi) (Lt σ m)
  fr : Frame [pR (σ.gpr .rsi)] σ.mem s.mem
  kp : Keep vol σ s

/-- The constants. -/
structure VP (s : State) : Prop where
  c2 : ∀ l < 2, s.lane .xmm2 l = shufD l
  c3 : ∀ l < 2, s.lane .xmm3 l = mskD
  c4 : ∀ l < 2, s.lane .xmm4 l = qD

theorem VP.same {s s' : State} (h : VP s) (e : ∀ r l, s'.lane r l = s.lane r l) : VP s' :=
  ⟨fun l hl => by rw [e, h.c2 l hl], fun l hl => by rw [e, h.c3 l hl], fun l hl => by rw [e, h.c4 l hl]⟩

theorem VP.lupd {s s' : State} (h : VP s) {d : XReg} {v : Nat → BitVec 128} (hu : LUpd s s' d v) (hd : d = .xmm0 ∨ d = .xmm1) :
    VP s' := by
  have e : ∀ r, r ≠ XReg.xmm0 → r ≠ .xmm1 → ∀ l < 2, s'.lane r l = s.lane r l := fun r h0 h1 l hl =>
    hu.other r (by rcases hd with rfl | rfl <;> with_reducible assumption) l hl
  exact ⟨fun l hl => by rw [e _ (by decide) (by decide) l hl, h.c2 l hl],
    fun l hl => by rw [e _ (by decide) (by decide) l hl, h.c3 l hl], fun l hl => by rw [e _ (by decide) (by decide) l hl, h.c4 l hl]⟩

/-- The constants of the AVX-512 code. -/
structure ZV (s : State) : Prop where
  c2 : ∀ l < 4, s.zlane .xmm2 l = shufD 0
  c3 : ∀ l < 4, s.zlane .xmm3 l = mskD
  c4 : ∀ l < 4, s.zlane .xmm4 l = qD
  c5 : ∀ l < 4, s.zlane .xmm5 l = permL l
  c6 : ∀ l < 4, s.zlane .xmm6 l = cmpD

theorem ZV.same {s s' : State} (h : ZV s) (e : ∀ r, r ≠ XReg.xmm0 → r ≠ .xmm1 → ∀ l < 4, s'.zlane r l = s.zlane r l) : ZV s' :=
  ⟨fun l hl => by rw [e _ (by decide) (by decide) l hl, h.c2 l hl], fun l hl => by rw [e _ (by decide) (by decide) l hl, h.c3 l hl],
    fun l hl => by rw [e _ (by decide) (by decide) l hl, h.c4 l hl], fun l hl => by rw [e _ (by decide) (by decide) l hl, h.c5 l hl],
    fun l hl => by rw [e _ (by decide) (by decide) l hl, h.c6 l hl]⟩

theorem ZV.zupd {s s' : State} (h : ZV s) {d : XReg} {v : Nat → BitVec 128} (hu : ZUpd s s' d v) (hd : d = .xmm0 ∨ d = .xmm1) :
    ZV s' := h.same fun r h0 h1 l hl => hu.other r (by rcases hd with rfl | rfl <;> with_reducible assumption) l hl

/-- Their vector registers are the same. -/
abbrev VSame (s s' : State) : Prop := (∀ r l, s'.lane r l = s.lane r l) ∧ ∀ r l, s'.zlane r l = s.zlane r l

/-- The constants of each kind of group. -/
def VZ (z : Bool) (s : State) : Prop := bif z then ZV s else VP s

theorem VZ.same {z : Bool} {s s' : State} (h : VZ z s) (e : VSame s s') : VZ z s' := by
  cases z
  · exact VP.same h e.1
  · exact ZV.same h fun r _ _ l _ => e.2 r l

theorem X_length (σ : State) : (X σ).length = 840 := Sha3.bytesAt_length _ _ _

theorem Lt_succ (σ : State) {m : Nat} (hm : m < 280) : Lt σ (m + 1) =
    rnStep (Lt σ m) ((X σ).getD (3 * m) 0) ((X σ).getD (3 * m + 1) 0) ((X σ).getD (3 * m + 2) 0) := by
  simp only [Lt]
  rw [show 3 * (m + 1) = 3 * m + 3 by omega_using [], RejNttShort.take_add_three _ (by rw [X_length]; omega_using [hm]),
    rnFold_snoc _ (by rw [List.length_take, X_length]; omega_using [])]

theorem Lt_length_le (σ : State) (m : Nat) : (Lt σ m).length ≤ 256 := rnFold_length_le (by simp) _

theorem Lt_le (σ : State) : ∀ m ≤ 280, (Lt σ m).length ≤ m
  | 0, _ => by simp [Lt, rnFold]
  | m + 1, h => by
    have := Lt_le σ m (by omega_using [h])
    rw [Lt_succ σ (by omega_using [h]), rnStep]
    split
    · split
      · rw [List.length_append, List.length_singleton]; omega_using [this]
      · omega_using [this]
    · omega_using [this]

/-- `k` more iterations. -/
theorem Lt_steps (σ : State) (m : Nat) : ∀ k, m + k ≤ 280 → Lt σ (m + k) = stepsG (Lt σ m) (fun p => (X σ).getD (3 * m + p) 0) k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [← Nat.add_assoc, Lt_succ σ (by omega_using [hk]), Lt_steps σ m k (by omega_using [hk]), stepsG]
    simp only [show 3 * (m + k) = 3 * m + 3 * k by omega_using [], Nat.add_assoc]

section
variable {σ : State} (hp : parK.pre σ)
include hp

theorem lat_byte {m : Nat} {s : State} (h : LAt σ m s) {k : Nat} (hk : 3 * m + k < 840) :
    s.mem (s.gpr .rsi + BitVec.ofNat 64 k) = (X σ).getD (3 * m + k) 0 := by
  rw [h.rsi, Offset.add_add, MlKem.bytesAt_getD _ _ hk]
  exact h.fr _ fun r hr hc => by
    rw [List.mem_singleton.mp hr] at hc
    exact hp.2.2.1 _ (Offset.contains_base _ (by omega_using [hk]) (by omega_using [hk])) hc

theorem lat_in {m n : Nat} {s : State} (h : LAt σ m s) {k : Nat} (hk : 3 * m + k + n ≤ 840) :
    InRegions (s.rd ++ s.wr) (s.gpr .rsi + BitVec.ofNat 64 k) n := by
  rw [h.rsi, Offset.add_add, h.kp.2.1, h.kp.2.2, hp.1]
  exact ⟨⟨σ.gpr .rdi, 840⟩, by simp, Offset.contains_base _ (by omega_using [hk]) (by omega_using [hk])⟩

theorem lat_wr {m : Nat} {s : State} (h : LAt σ m s) : pR (σ.gpr .rsi) ∈ s.wr := by rw [h.kp.2.2, hp.2.1]; simp

/-! ### One candidate at a time -/

/-- An iteration. -/
theorem lat_step {m : Nat} {s : State} (hm : m < 280) (h : LAt σ m s) : WP isa rnBody s fun s' => LAt σ (m + 1) s' ∧
    s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) ∧ s'.gpr .r10 = s.gpr .r10 := by
  refine WP.mono (rnBody_ok s (aP := σ.gpr .rsi) h.r15 h.rdi (Lt_length_le σ m) (.of_mem (lat_wr hp h)) h.stored
    (by simpa using lat_in hp h (k := 0) (n := 1) (by omega_using [hm])) (lat_in hp h (by omega_using [hm]))
    (lat_in hp h (by omega_using [hm]))) fun s' ⟨hdi, hst, hf, hsi, hcx, hz, hk⟩ => ?_
  have e0 := lat_byte hp h (k := 0) (by omega_using [hm])
  rw [add_ofNat_zero, Nat.add_zero] at e0
  rw [e0, lat_byte hp h (k := 1) (by omega_using [hm]), lat_byte hp h (k := 2) (by omega_using [hm]), ← Lt_succ σ hm] at hdi hst
  exact ⟨⟨by rw [hsi, h.rsi, Offset.add_add, show 3 * (m + 1) = 3 * m + 3 by omega_using []], hdi, by rw [hk.gpr (by decide), h.r15],
    by rw [hk.gpr (by decide), h.r9], hst, h.fr.trans hf, (h.kp.trans hk).mono (by simp)⟩, hcx, hz, hk.gpr (by decide)⟩

omit hp in
theorem wp_scal {c : Prog isa} {s : State} {Q : State → Prop}
    (hc : (instrs c).all (fun i => i.vecLevel == 0 && !Impl.Scrub.X86_64.writesVec i) = true) (h : WP isa c s Q) :
    WP isa c s fun s' => Q s' ∧ VSame s s' := by
  obtain ⟨t, s', e, q⟩ := h
  have hc' := List.all_eq_true.mp hc
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc'
  have x := VG.X86_64.Residue.Exec.xmmKeep (fun i hi => (hc' i hi).2) e
  have y := VG.X86_64.Residue.Exec.vecKeep0 (fun i hi => (hc' i hi).1) e
  simp only [VG.X86_64.Residue.vk0, Prod.mk.injEq] at y
  exact ⟨t, s', e, q, fun r l => by unfold State.lane; rw [x]; simp only [y],
    fun r l => by unfold State.zlane State.lane; rw [x]; simp only [y]⟩

omit hp in
theorem LAt.keep {m : Nat} {s s' : State} (h : LAt σ m s) (hm : s'.mem = s.mem) {rs : List Reg} (k : Keep rs s s')
    (hr : rs.all (fun r => vol.contains r && ![Reg.rsi, .rdi, .r15, .r9].contains r) = true) : LAt σ m s' := by
  have hr' := List.all_eq_true.mp hr
  have hn : ∀ r ∈ [Reg.rsi, .rdi, .r15, .r9], r ∉ rs := fun r h1 h2 => by
    have := hr' r h2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    rw [List.contains_iff_mem.mpr h1] at this; exact absurd this.2 (by decide)
  exact ⟨by rw [k.gpr (hn _ (by simp)), h.rsi], by rw [k.gpr (hn _ (by simp)), h.rdi], by rw [k.gpr (hn _ (by simp)), h.r15],
    by rw [k.gpr (hn _ (by simp)), h.r9], by rw [hm]; exact h.stored, by rw [hm]; exact h.fr,
    (h.kp.trans k).mono fun r hr1 => by
      rcases List.mem_append.mp hr1 with h1 | h1
      · exact h1
      · have := hr' r h1; simp only [Bool.and_eq_true] at this; exact List.contains_iff_mem.mp this.1⟩

/-! ### A group at a time -/

/-- The 32 bytes `cand` loads. -/
abbrev Yb (s : State) : BitVec 256 := s.mem.readW (s.gpr .rsi) 256

/-- The 64 bytes `candZ` loads. -/
abbrev Yz (s : State) : BitVec 512 := s.mem.readW (s.gpr .rsi) 512

omit hp in
theorem cand_ok {s : State} (hc : VP s) (hin : InRegions (s.rd ++ s.wr) (s.gpr .rsi) 32) {f : Nat → Nat}
    (hf : ∀ k < 8, candK (Yb s) k = f k) :
    WP isa (.block cand) s fun s' => s'.gpr .rax = bad 4 f ∧ (∀ l < 2, s'.lane .xmm0 l = candD (Yb s) l) ∧ VP s' ∧
      s'.mem = s.mem ∧ Keep [.rax] s s' := by
  refine wp_vld256 (a := s.gpr .rsi) (by rw [ea_at, add_ofNat_zero]) hin fun s1 u1 =>
    wp_vpermq fun s2 u2 => wp_vbin fun s3 u3 => wp_vbin fun s4 u4 => wp_vbin fun s5 u5 => wp_vpmovmskb fun s7 u7 => ?_
  have c2 : VP s2 := (hc.lupd u1 (.inl rfl)).lupd u2 (.inl rfl)
  have c3 : VP s3 := c2.lupd u3 (.inl rfl)
  have c4 : VP s4 := c3.lupd u4 (.inl rfl)
  have y1 : s1.ymm .xmm0 = Yb s := by
    rw [State.ymm_eq, u1.val 1 (by decide), u1.val 0 (by decide), Nat.mul_one, Nat.mul_zero, halves256]
  have l4 : ∀ l < 2, s4.lane .xmm0 l = candD (Yb s) l := fun l hl => by
    rw [u4.val l hl, u3.val l hl, u2.val l hl, y1, perm_lane _ hl, c2.c2 l hl, c3.c3 l hl]
    rfl
  have l5 : ∀ l < 2, s5.lane .xmm1 l = XBinOp.eval .psubd (candD (Yb s) l) qD := fun l hl => by
    rw [u5.val l hl, l4 l hl, c4.c4 l hl]; rfl
  have c7 : VP s7 := (c4.lupd u5 (.inr rfl)).same u7.lane
  have k7 : Keep [.rax] s s7 := ⟨fun r hr => by
      rw [u7.other r (by simpa using hr), u5.gpr, u4.gpr, u3.gpr, u2.gpr, u1.gpr],
    by rw [u7.rd, u5.rd, u4.rd, u3.rd, u2.rd, u1.rd], by rw [u7.wr, u5.wr, u4.wr, u3.wr, u2.wr, u1.wr]⟩
  refine WP.mono (WP.keep [.rax] (Q := fun s' => s'.gpr .rax = ((s7.gpr .rax).setWidth 32 &&& 0x88888888#32 ^^^ 0x88888888#32).setWidth 64 ∧
      s'.mem = s7.mem ∧ ∀ r l, s'.lane r l = s7.lane r l) (by
      xrun
      exact ⟨rfl, fun _ _ => rfl⟩) rfl) fun s8 ⟨⟨ha, hm, hl⟩, k8⟩ => ⟨?_, fun l h => ?_, c7.same hl, ?_, (k7.trans k8).mono (by simp)⟩
  · have e : (s7.gpr .rax).setWidth 32 &&& 0x88888888#32 = good f := by
      rw [u7.gpr, State.ymm_eq, l5 1 (by decide), l5 0 (by decide)]; exact good_mask hf
    rw [ha, e, good_xor]
  · rw [hl, u7.lane, u5.other _ (by decide) l h, l4 l h]
  · rw [hm, u7.mem, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]

/-- The candidates of the bytes loaded. -/
theorem lat_cand {m : Nat} {s : State} (h : LAt σ m s) (hm : m + 8 ≤ 280) {k : Nat} (hk : k < 8) :
    candK (Yb s) k = candG (fun p => (X σ).getD (3 * m + p) 0) k := by
  have hb : ∀ i < 24, byteY (Yb s) i = (X σ).getD (3 * m + i) 0 := fun i hi => by
    rw [byteY, byte_readW _ _ (by omega_using [hi]), lat_byte hp h (by omega_using [hi, hm])]
  simp only [candK, candG]
  rw [hb _ (by omega_using [hk]), hb _ (by omega_using [hk]), hb _ (by omega_using [hk])]

/-- The candidates of the bytes loaded, sixteen at a time. -/
theorem lat_candZ {m : Nat} {s : State} (h : LAt σ m s) (hm : m + 16 ≤ 280) {k : Nat} (hk : k < 16) :
    candKZ (Yz s) k = candG (fun p => (X σ).getD (3 * m + p) 0) k := by
  have hb : ∀ i < 48, byteZ (Yz s) i = (X σ).getD (3 * m + i) 0 := fun i hi => by
    rw [byteZ, byte_readW _ _ (by omega_using [hi]), lat_byte hp h (by omega_using [hi, hm])]
  simp only [candKZ, candG]
  rw [hb _ (by omega_using [hk]), hb _ (by omega_using [hk]), hb _ (by omega_using [hk])]

omit hp in
theorem idx {s : State} (hc : ∀ l < 4, s.zlane .xmm5 l = permL l) {j : Nat} (hj : j < 32) :
    (s.zword .xmm5 j).toNat % 32 = permI j := by
  have h1 : permI j < 32 := permI_lt hj
  rw [State.zword, hc _ (by omega_using [hj]), permL, word_ofWords _ (Nat.mod_lt _ (by decide)), BitVec.toNat_ofNat,
    show 8 * (j / 8) + j % 8 = j by omega_using [], Nat.mod_eq_of_lt (show permI j < 2 ^ 16 by omega_using [h1]), Nat.mod_eq_of_lt h1]

omit hp in
theorem candZ_ok {s : State} (hc : ZV s) (hin : InRegions (s.rd ++ s.wr) (s.gpr .rsi) 64) {f : Nat → Nat}
    (hf : ∀ k < 16, candKZ (Yz s) k = f k) :
    WP isa (.block candZ) s fun s' => s'.gpr .rax = bad 2 f ∧ (∀ l < 4, s'.zlane .xmm0 l = candDZ (Yz s) l) ∧ ZV s' ∧
      s'.mem = s.mem ∧ Keep [.rax] s s' := by
  refine wp_zld (a := s.gpr .rsi) (by rw [ea_at, add_ofNat_zero]) hin fun s1 u1 =>
    wp_zpermw fun s2 u2 => wp_zbin fun s3 u3 => wp_zbin fun s4 u4 => wp_zbin fun s5 u5 =>
    wp_zcmplt fun s6 r6 g6 z6 m6 rd6 wr6 _ => ?_
  have c1 := hc.zupd u1 (.inl rfl)
  have c2 := c1.zupd u2 (.inl rfl)
  have c3 := c2.zupd u3 (.inl rfl)
  have c4 := c3.zupd u4 (.inl rfl)
  have c5 := c4.zupd u5 (.inr rfl)
  have w1 : ∀ j < 32, s1.zword .xmm0 j = wordZ (Yz s) j := fun j hj => by
    rw [State.zword, u1.val _ (by omega_using [hj]), zlane_load _ j]
  have l2 : ∀ l < 4, s2.zlane .xmm0 l = zpermL (Yz s) l := fun l hl => by
    rw [u2.val l hl, zpermL]
    exact ext_word fun k hk => by
      rw [word_ofWords _ hk, word_ofWords _ hk, State.permWord, idx c1.c5 (by omega_using [hl, hk]),
        w1 _ (permI_lt (by omega_using [hl, hk]))]
  have l4 : ∀ l < 4, s4.zlane .xmm0 l = candDZ (Yz s) l := fun l hl => by
    rw [u4.val l hl, u3.val l hl, l2 l hl, c2.c2 l hl, c3.c3 l hl]; rfl
  have l5 : ∀ l < 4, s5.zlane .xmm1 l = XBinOp.eval .psubd (candDZ (Yz s) l) qD := fun l hl => by
    rw [u5.val l hl, l4 l hl, c4.c4 l hl]; rfl
  have hw : ∀ j < 32, (s5.zword .xmm1 j).toNat < (s5.zword .xmm6 j).toNat ↔
      decide (j % 2 = 2 - 1 ∧ ¬ f (j / 2) < q) = true := fun j hj => by
    have e := candZ_dword (Yz s) (l := j / 8) (i := j % 8 / 2) (by omega_using [])
    have t := word_lt (x := candDZ (Yz s) (j / 8)) (j := j % 8) (by omega_using []) (by rw [e]; exact rnZ_lt ..) rfl
    rw [e, show 4 * (j / 8) + j % 8 / 2 = j / 2 by omega_using [], hf _ (by omega_using [hj]), show j % 8 % 2 = j % 2 by omega_using []] at t
    rw [State.zword, State.zword, l5 _ (by omega_using [hj]), c5.c6 _ (by omega_using [hj])]
    exact t
  have hm : (cmpltuMask s5 .xmm1 .xmm6).toNat = bsum (fun j => decide (j % 2 = 2 - 1 ∧ ¬ f (j / 2) < q)) 32 := by
    rw [cmpltuMask, BitVec.toNat_ofNat, foldl_bsum _ 32 hw]
    exact Nat.mod_eq_of_lt (bsum_lt _ 32)
  have k6 : Keep [.rax] s s6 := ⟨fun r hr => by
      rw [g6 r (by simpa using hr), u5.gpr, u4.gpr, u3.gpr, u2.gpr, u1.gpr],
    by rw [rd6, u5.rd, u4.rd, u3.rd, u2.rd, u1.rd], by rw [wr6, u5.wr, u4.wr, u3.wr, u2.wr, u1.wr]⟩
  refine WP.block_nil ⟨?_, fun l h => ?_, c5.same fun r _ _ l _ => z6 r l, ?_, k6⟩
  · rw [r6, bad, ← hm]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  · rw [z6, u5.other _ (by decide) l h, l4 l h]
  · rw [m6, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]

/-! ### A group at a time -/

/-- The value of candidate `k` after the first `m`. -/
abbrev Cg (σ : State) (m : Nat) : Nat → Nat := candG (fun p => (X σ).getD (3 * m + p) 0)

/-- Where the group from candidate `m` ends: after the first candidate not less than `q`, if there is one. -/
def nxt (z : Bool) (σ : State) (m : Nat) : Nat := m + min (lead (Cg σ m) (gz z) + 1) (gz z)

/-- How many of the first `m` candidates have been rejected. -/
abbrev rjd (σ : State) (m : Nat) : Nat := m - (Lt σ m).length

/-- Whether there are bytes, and room, for a group after `m` candidates. -/
def more (z : Bool) (σ : State) (m : Nat) : Bool := decide (rjd σ m ≤ lim z ∧ (Lt σ m).length ≤ 256 - gz z)

omit hp in
theorem more_bd {z : Bool} {m : Nat} (h : more z σ m = true) :
    m + gz z ≤ 277 ∧ 3 * m + 4 * gz z ≤ 840 ∧ (Lt σ m).length + gz z ≤ 256 := by
  have h := of_decide_eq_true h
  cases z <;> simp only [rjd, lim, gz, cond] at h ⊢ <;> omega_using [h]

omit hp in
theorem gz_pos (z : Bool) : 0 < gz z := by cases z <;> decide

omit hp in
theorem gz_le (z : Bool) : gz z ≤ 16 := by cases z <;> decide

omit hp in
theorem nxt_bd {z : Bool} {m : Nat} (h : more z σ m = true) : m < nxt z σ m ∧ nxt z σ m < 280 := by
  have h1 := more_bd h
  have h2 := gz_pos z
  unfold nxt
  omega_using [h1, h2]

omit hp in
theorem Lt_add {m n : Nat} (hm : m + n ≤ 280) (hl : (Lt σ m).length + n ≤ 256) (h : ∀ k < n, Cg σ m k < q) :
    Lt σ (m + n) = Lt σ m ++ (List.range n).map fun i => Fin.ofNat q (Cg σ m i) :=
  (Lt_steps σ m n hm).trans (stepsG_all (by exact hl) h n (Nat.le_refl n))

omit hp in
theorem Lt_skip {m n : Nat} (hm : m + n < 280) (h : ¬ Cg σ m n < q) : Lt σ (m + (n + 1)) = Lt σ (m + n) := by
  rw [← Nat.add_assoc, Lt_succ σ hm, show 3 * (m + n) = 3 * m + 3 * n by omega_using []]
  unfold rnStep
  split
  · exact ite_eq_right h
  · rfl

/-- The bits of `bad` for each candidate, and their logarithm. -/
def cz (z : Bool) : Nat := bif z then 2 else 4
def kz (z : Bool) : Nat := bif z then 1 else 2

omit hp in
theorem cz_gz (z : Bool) : cz z * gz z = 32 := by cases z <;> rfl

/-- After `m` candidates, with the number of those rejected in `r10`. -/
structure Aft (z : Bool) (σ : State) (m : Nat) (s : State) : Prop where
  lat : LAt σ m s
  vz : VZ z s
  r10 : s.gpr .r10 = BitVec.ofNat 64 (rjd σ m)
  r8 : s.gpr .r8 = 1

/-- Before a group. -/
structure Grp (z : Bool) (σ : State) (m : Nat) (s : State) : Prop extends Aft z σ m s where
  ok : more z σ m = true

/-- After the store of the group from candidate `m`. -/
structure Mid (z : Bool) (σ : State) (m : Nat) (s : State) : Prop extends Grp z σ m s where
  st : ∀ n ≤ gz z, (∀ k < n, Cg σ m k < q) → Stored s.mem (σ.gpr .rsi) (Lt σ (m + n))
  rax : s.gpr .rax = bad (cz z) (Cg σ m)

theorem lat_aJ {m N : Nat} {s s₁ : State} (hl : (Lt σ m).length + N ≤ 256) (h : LAt σ m s) (k₁ : Keep [.rax] s s₁) :
    s₁.ea aJ = coeffAddr (σ.gpr .rsi) (Lt σ m).length ∧
      InRegions s₁.wr (coeffAddr (σ.gpr .rsi) (Lt σ m).length) (4 * N) := by
  refine ⟨?_, _, by rw [k₁.2.2]; exact lat_wr hp h, Offset.contains_base _ (by omega_using [hl]) (by omega_using [hl])⟩
  rw [ea_aJ, k₁.gpr (by decide), k₁.gpr (by decide), h.r15, h.rdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hl])]

omit hp in
/-- The store of a group's `N` candidates. -/
theorem sto_lat {m N w : Nat} {s s₂ : State} (hm : m + N ≤ 280) (hl : (Lt σ m).length + N ≤ 256) (h : LAt σ m s)
    {V : BitVec w} (hw : w = 32 * N) (hV : ∀ i < N, (V.extractLsb' (32 * i) 32).toNat = Cg σ m i)
    (hm₂ : s₂.mem = s.mem.writeW (coeffAddr (σ.gpr .rsi) (Lt σ m).length) V) (k₂ : Keep [.rax] s s₂) :
    LAt σ m s₂ ∧ ∀ n ≤ N, (∀ k < n, Cg σ m k < q) → Stored s₂.mem (σ.gpr .rsi) (Lt σ (m + n)) := by
  have st : ∀ n ≤ N, (∀ k < n, Cg σ m k < q) → Stored s₂.mem (σ.gpr .rsi) (Lt σ (m + n)) := fun n hn hlt => by
    rw [hm₂, Lt_add (by omega_using [hm, hn]) (by omega_using [hl, hn]) hlt]
    refine stored_write h.stored hl (by rw [List.length_map, List.length_range]; exact hn) V hw fun i hi => ?_
    rw [List.length_map, List.length_range] at hi
    rw [hV i (Nat.lt_of_lt_of_le hi hn)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some,
      Fin.val_ofNat]
    exact (Nat.mod_eq_of_lt (hlt i hi)).symm
  refine ⟨⟨by rw [k₂.gpr (by decide), h.rsi], by rw [k₂.gpr (by decide), h.rdi], by rw [k₂.gpr (by decide), h.r15],
    by rw [k₂.gpr (by decide), h.r9], st 0 (Nat.zero_le _) fun _ hk => absurd hk (Nat.not_lt_zero _), ?_, (h.kp.trans k₂).mono (by simp)⟩, st⟩
  rw [hm₂]
  exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hl, hw]) (by omega_using [hl, hw]))

theorem mid_ok {z : Bool} {m : Nat} {s : State} (h : Grp z σ m s) :
    WP isa (.block (bif z then candZ else cand)) s fun s₁ => WP isa (.block (sto z)) s₁ (Mid z σ m) := by
  obtain ⟨b1, b2, b3⟩ := more_bd h.ok
  cases z
  · simp only [gz, cond] at b1 b2 b3
    refine WP.mono (cand_ok h.vz (by simpa using lat_in hp h.lat (k := 0) (n := 32) (by omega_using [b2])) (f := Cg σ m)
      fun k hk => lat_cand hp h.lat (by omega_using [b1]) hk) fun s₁ ⟨ha, h0, hv, hm, k⟩ => ?_
    obtain ⟨ea, hi⟩ := lat_aJ hp (N := 8) b3 h.lat k
    refine WP.block_cons_iff.mpr ⟨s₁.setMem (s₁.mem.writeW (coeffAddr (σ.gpr .rsi) (Lt σ m).length) (s₁.ymm .xmm0)), by
      simp only [cond, exec, State.store256, ea]; exact itT hi _ _, WP.block_nil ?_⟩
    obtain ⟨l, st⟩ := sto_lat (N := 8) (V := s₁.ymm .xmm0) (s₂ := s₁.setMem (s₁.mem.writeW (coeffAddr (σ.gpr .rsi) (Lt σ m).length) (s₁.ymm .xmm0)))
      (by omega_using [b1]) b3 h.lat rfl (fun i hi => by
        rw [State.ymm_eq, h0 1 (by decide), h0 0 (by decide), dword_lanes (fun l => candD (Yb s) l) hi,
          cand_dword _ (by omega_using [hi]) (by omega_using []), show 4 * (i / 4) + i % 4 = i by omega_using [],
          lat_cand hp h.lat (by omega_using [b1]) hi]) (congrArg (fun m : Mem => m.writeW _ _) hm) k
    exact ⟨⟨⟨l, VP.same hv fun _ _ => rfl, (k.gpr (by decide)).trans h.r10, (k.gpr (by decide)).trans h.r8⟩, h.ok⟩, st, ha⟩
  · simp only [gz, cond] at b1 b2 b3
    refine WP.mono (candZ_ok h.vz (by simpa using lat_in hp h.lat (k := 0) (n := 64) (by omega_using [b2])) (f := Cg σ m)
      fun k hk => lat_candZ hp h.lat (by omega_using [b1]) hk) fun s₁ ⟨ha, h0, hv, hm, k⟩ => ?_
    obtain ⟨ea, hi⟩ := lat_aJ hp (N := 16) b3 h.lat k
    refine WP.block_cons_iff.mpr ⟨s₁.setMem (s₁.mem.writeW (coeffAddr (σ.gpr .rsi) (Lt σ m).length) (s₁.zmm .xmm0)), by
      simp only [cond, exec, State.store512_eq, ea]; exact itT hi _ _, WP.block_nil ?_⟩
    obtain ⟨l, st⟩ := sto_lat (N := 16) (V := s₁.zmm .xmm0) (s₂ := s₁.setMem (s₁.mem.writeW (coeffAddr (σ.gpr .rsi) (Lt σ m).length) (s₁.zmm .xmm0)))
      (by omega_using [b1]) b3 h.lat rfl (fun i hi => by
        have e := State.zmm_extract s₁ .xmm0 (l := i / 4) (q := i % 4) (by omega_using [hi]) (by omega_using [])
        rw [show 8 * (16 * (i / 4) + 4 * (i % 4)) = 32 * i by omega_using []] at e
        rw [e, h0 _ (by omega_using [hi]), candZ_dword _ (by omega_using []), show 4 * (i / 4) + i % 4 = i by omega_using [],
          lat_candZ hp h.lat (by omega_using [b1]) hi]) (congrArg (fun m : Mem => m.writeW _ _) hm) k
    exact ⟨⟨⟨l, ZV.same hv fun _ _ _ _ _ => rfl, (k.gpr (by decide)).trans h.r10, (k.gpr (by decide)).trans h.r8⟩, h.ok⟩, st, ha⟩

omit hp in
/-- `n` coefficients taken from `d` candidates. -/
theorem take_ok {z : Bool} {m n d : Nat} {s s' : State} (h : Mid z σ m s) (hn : n ≤ gz z) (hd : n ≤ d) (hlt : ∀ k < n, Cg σ m k < q)
    (he : Lt σ (m + d) = Lt σ (m + n)) (hm : s'.mem = s.mem) (hdi : s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 n)
    (hsi : s'.gpr .rsi = s.gpr .rsi + BitVec.ofNat 64 (3 * d)) (h10 : s'.gpr .r10 = s.gpr .r10 + BitVec.ofNat 64 (d - n))
    (k : Keep [.rax, .rcx, .rdi, .rsi, .r10] s s') (vs : VSame s s') : Aft z σ (m + d) s' := by
  obtain ⟨b1, _, b3⟩ := more_bd h.ok
  have hl := Lt_le σ m (by omega_using [b1])
  have hlen : (Lt σ (m + d)).length = (Lt σ m).length + n := by
    rw [he, Lt_add (by omega_using [b1, hn]) (by omega_using [b3, hn]) hlt, List.length_append, List.length_map, List.length_range]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, (h.lat.kp.trans k).mono (by simp)⟩, h.vz.same vs, ?_, ?_⟩
  · rw [hsi, h.lat.rsi, Offset.add_add, Nat.mul_add]
  · rw [hdi, h.lat.rdi, hlen, BitVec.ofNat_add]
  · rw [k.gpr (by decide), h.lat.r15]
  · rw [k.gpr (by decide), h.lat.r9]
  · rw [hm, he]; exact h.st n hn hlt
  · rw [hm]; exact h.lat.fr
  · rw [h10, h.r10, ← BitVec.ofNat_add, rjd, rjd, hlen]
    exact congrArg _ (by omega_using [hl, hd])
  · rw [k.gpr (by decide), h.r8]

/-- Whether the inner loop goes on after the group from candidate `m`. -/
def stay (z : Bool) (σ : State) (m : Nat) : Bool := allB (gz z) (Cg σ m) && decide ((Lt σ m).length + gz z ≤ 256 - gz z)

/-- After `all`, from the state `u` after the store of the group from candidate `m`. -/
structure Ovr (z : Bool) (σ : State) (m : Nat) (u s : State) : Prop where
  mid : Mid z σ m u
  mem : s.mem = u.mem
  rdi : s.gpr .rdi = u.gpr .rdi + BitVec.ofNat 64 (gz z)
  rsi : s.gpr .rsi = u.gpr .rsi + BitVec.ofNat 64 (3 * gz z)
  kp : Keep [.rdi, .rsi, .rcx] u s
  vs : VSame u s

omit hp in
theorem Ovr.rax {z : Bool} {m : Nat} {u s : State} (h : Ovr z σ m u s) : s.gpr .rax = bad (cz z) (Cg σ m) := by
  rw [h.kp.gpr (by decide), h.mid.rax]

omit hp in
theorem all_ok {z : Bool} {m : Nat} {u : State} (h : Mid z σ m u) : WP isa (.block (all z)) u fun s => Ovr z σ m u s ∧ s.zf = some (stay z σ m) := by
  have hg := gz_le z
  obtain ⟨_, _, b3⟩ := more_bd h.ok
  refine WP.mono (wp_scal (by cases z <;> rfl) (WP.keep [.rdi, .rsi, .rcx] (Q := fun s' => s'.mem = u.mem ∧
      s'.gpr .rdi = u.gpr .rdi + BitVec.ofNat 64 (gz z) ∧ s'.gpr .rsi = u.gpr .rsi + BitVec.ofNat 64 (3 * gz z) ∧
      s'.zf = some ((if (u.gpr .rdi + BitVec.ofNat 64 (gz z)).toNat < (BitVec.ofNat 64 (257 - gz z)).toNat then u.gpr .rax else u.gpr .r8) == 0))
    (by
      by_cases c : (u.gpr .rdi + BitVec.ofNat 64 (gz z)).toNat < (BitVec.ofNat 64 (257 - gz z)).toNat
      · xrun [all, sx_ofNat (n := gz z) (by omega_using [hg]), sx_ofNat (n := 3 * gz z) (by omega_using [hg]),
          sx_ofNat (n := 257 - gz z) (by omega_using []), execCmov, eval, c, decide_true, Bool.not_true, Bool.false_eq_true, BitVec.and_self]
      · xrun [all, sx_ofNat (n := gz z) (by omega_using [hg]), sx_ofNat (n := 3 * gz z) (by omega_using [hg]),
          sx_ofNat (n := 257 - gz z) (by omega_using []), execCmov, eval, c, decide_false, Bool.not_false, BitVec.and_self]) rfl))
    fun s' ⟨⟨⟨hm, hdi, hsi, hz⟩, k⟩, vs⟩ => ⟨⟨h, hm, hdi, hsi, k, vs⟩, ?_⟩
  rw [hz, h.lat.rdi, ← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [b3]),
    Nat.mod_eq_of_lt (show 257 - gz z < 2 ^ 64 by omega_using []), h.rax, h.r8, stay]
  refine congrArg some ?_
  by_cases c : (Lt σ m).length + gz z < 257 - gz z
  · rw [itT c, decide_eq_true (by omega_using [c]), Bool.and_true]
    cases ha : allB (gz z) (Cg σ m)
    · exact beq_eq_false_iff_ne.mpr (bad_first (k := kz z) (by cases z <;> rfl) (cz_gz z) ha).1
    · rw [bad_zero (cz_gz z) ha]; rfl
  · rw [itF c, decide_eq_false (by omega_using [c]), Bool.and_false]; rfl

omit hp in
/-- All the candidates less than `q`. -/
theorem Ovr.aft {z : Bool} {m : Nat} {u s : State} (h : Ovr z σ m u s) (ha : allB (gz z) (Cg σ m) = true) : Aft z σ (m + gz z) s :=
  take_ok h.mid (Nat.le_refl _) (Nat.le_refl _) (allB_iff.mp ha) rfl h.mem h.rdi h.rsi
    (by rw [h.kp.gpr (by decide), Nat.sub_self]; exact (BitVec.add_zero _).symm) (h.kp.mono (by simp)) h.vs

omit hp in
theorem nxt_all {z : Bool} {m : Nat} (ha : allB (gz z) (Cg σ m) = true) : nxt z σ m = m + gz z := by
  have e : lead (Cg σ m) (gz z) = gz z := (Lead.eq ⟨Nat.le_refl _, allB_iff.mp ha, fun h => absurd h (Nat.lt_irrefl _)⟩).symm
  rw [nxt, e, Nat.min_eq_right (Nat.le_succ _)]

omit hp in
theorem scan_ok {z : Bool} {s : State} (h0 : s.gpr .rax ≠ 0) :
    WP isa (.block (rej z)) s fun s' =>
      (s'.mem = s.mem ∧ s'.gpr .rdi = s.gpr .rdi + (s.gpr .rax).ctz >>> kz z - BitVec.ofNat 64 (gz z) ∧ s'.gpr .r10 = s.gpr .r10 + 1 ∧
        s'.gpr .rsi = s.gpr .rsi + ((s.gpr .rax).ctz >>> kz z + (s.gpr .rax).ctz >>> kz z * 2 + 3) - BitVec.ofNat 64 (3 * gz z)) ∧
      Keep [.rax, .rdi, .rsi, .r10] s s' := by
  refine WP.keep _ ?_ (by cases z <;> rfl)
  cases z <;> · xrun [rej, execBitScan, ite_eq_right h0, State.ea, kz, gz, cond]; exact ⟨rfl, rfl⟩

omit hp in
theorem rej_ok {z : Bool} {m : Nat} {u s : State} (h : Ovr z σ m u s) (ha : allB (gz z) (Cg σ m) = false) :
    WP isa (.block (rej z)) s (Aft z σ (nxt z σ m)) := by
  obtain ⟨h0, hl, ht⟩ := bad_first (c := cz z) (k := kz z) (N := gz z) (by cases z <;> rfl) (cz_gz z) ha
  have L := lead_ok (Cg σ m) (gz z)
  have hg := gz_le z
  obtain ⟨b1, _, _⟩ := more_bd h.mid.ok
  rw [nxt, Nat.min_eq_left hl]
  generalize hn : lead (Cg σ m) (gz z) = n at hl ht L
  refine WP.mono (wp_scal (by cases z <;> rfl) (scan_ok (by rw [h.rax]; exact h0))) fun s' ⟨⟨⟨hm, hdi, h10, hsi⟩, k⟩, vs⟩ =>
    take_ok h.mid (Nat.le_of_lt hl) (Nat.le_succ n) L.lt (Lt_skip (by omega_using [b1, hl]) (L.stop hl)) (hm.trans h.mem) ?_ ?_ ?_
      ((h.kp.trans k).mono (by simp)) ⟨fun r l => (vs.1 r l).trans (h.vs.1 r l), fun r l => (vs.2 r l).trans (h.vs.2 r l)⟩
  · rw [hdi, h.rax, ht, h.rdi, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (gz z)), ← BitVec.add_assoc, BitVec.add_sub_cancel]
  · rw [hsi, h.rax, ht, h.rsi, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (3 * gz z)), ← BitVec.add_assoc, BitVec.add_sub_cancel]
    refine congrArg (_ + ·) (BitVec.eq_of_toNat_eq ?_)
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, show BitVec.toNat (2 : BitVec 64) = 2 from rfl, show BitVec.toNat (3 : BitVec 64) = 3 from rfl]
    omega_using [hl, hg]
  · rw [h10, h.kp.gpr (by decide), Nat.succ_sub (Nat.le_refl n), Nat.sub_self]; rfl

omit hp in
/-- A comparison with a constant. -/
theorem cmpi_ok {r : Reg} {v n : Nat} (hn : n < 2 ^ 31) (hv : v < 2 ^ 32) {s : State} (h : s.gpr r = BitVec.ofNat 64 v) :
    WP isa (.block [.alu .cmp r (.imm (BitVec.ofNat 32 n))]) s fun s' =>
      ((s'.mem = s.mem ∧ s'.cf = some (decide (v < n)) ∧ s'.zf = some (decide (v = n))) ∧ Keep [] s s') ∧ VSame s s' := by
  refine wp_scal (by cases r <;> rfl) (WP.mono (Q := fun s' : State => s'.mem = s.mem ∧ s'.cf = some (decide ((s.gpr r).toNat < (BitVec.ofNat 64 n).toNat)) ∧
    s'.zf = some (s.gpr r - BitVec.ofNat 64 n == 0) ∧ s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr) (by xrun [sx_ofNat hn])
    fun s' ⟨hm, hc, hz, hg, hr, hw⟩ => ⟨⟨hm, ?_, ?_⟩, fun r _ => by rw [hg], hr, hw⟩)
  · rw [hc, h, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hv]), Nat.mod_eq_of_lt (by omega_using [hn])]
  · rw [hz, h]
    refine congrArg some ?_
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add, show (0 : BitVec 64) = 0#64 from rfl, BitVec.zero_add]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega_using [this, hn, hv]

omit hp in
theorem Aft.keep {z : Bool} {m : Nat} {s s' : State} (h : Aft z σ m s) (hm : s'.mem = s.mem) (k : Keep [] s s') (vs : VSame s s') : Aft z σ m s' :=
  ⟨h.lat.keep hm k (by decide), h.vz.same vs, by rw [k.gpr (by decide), h.r10], by rw [k.gpr (by decide), h.r8]⟩

omit hp in
/-- The conditions of the loop. -/
theorem end_ok {z : Bool} {m : Nat} (hm : m < 280) {s : State} (h : Aft z σ m s) :
    WP isa (.seq (.block [.alu .cmp .r10 (.imm (BitVec.ofNat 32 (lim z)))])
        (.ite .a (.block []) (.block [.alu .cmp .rdi (.imm (BitVec.ofNat 32 (256 - gz z)))]))) s fun s' =>
      Aft z σ m s' ∧ isa.eval .be s' = some (more z σ m) := by
  have hz : lim z < 2 ^ 31 := by cases z <;> decide
  have hl := Lt_length_le σ m
  refine WP.seq (WP.mono (cmpi_ok (v := rjd σ m) hz (by rw [rjd]; omega_using [hm]) h.r10) fun s₁ ⟨⟨⟨hm₁, hc₁, hz₁⟩, k₁⟩, v₁⟩ => ?_)
  have h₁ := h.keep hm₁ k₁ v₁
  refine WP.ite (decide (lim z < rjd σ m)) ?_ (fun c => WP.block_nil ⟨h₁, ?_⟩) fun c =>
    WP.mono (cmpi_ok (v := (Lt σ m).length) (by have := gz_pos z; omega_using []) (by omega_using [hl]) h₁.lat.rdi)
      fun s₂ ⟨⟨⟨hm₂, hc₂, hz₂⟩, k₂⟩, v₂⟩ => ⟨h₁.keep hm₂ k₂ v₂, ?_⟩
  · show (s₁.cf.bind fun c => s₁.zf.map fun z => !c && !z) = _
    rw [hc₁, hz₁]
    refine congrArg some ?_
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff]; omega_using []
  · have c := of_decide_eq_true c
    show (s₁.cf.bind fun c => s₁.zf.map fun z => c || z) = _
    rw [hc₁, hz₁, more, decide_eq_false (show ¬ rjd σ m < lim z by omega_using [c]), decide_eq_false (show ¬ rjd σ m = lim z by omega_using [c]),
      decide_eq_false fun h => absurd h.1 (by omega_using [c])]
    rfl
  · have c := of_decide_eq_false c
    show (s₂.cf.bind fun c => s₂.zf.map fun z => c || z) = _
    rw [hc₂, hz₂, more]
    refine congrArg some ?_
    rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_iff]; omega_using [c]

/-- A group. -/
theorem one_grp {z : Bool} {m : Nat} {s : State} (h : Grp z σ m s) :
    WP isa (.block ((bif z then candZ else cand) ++ (sto z ++ all z))) s fun s' => (∃ u, Ovr z σ m u s') ∧ s'.zf = some (stay z σ m) := by
  rw [WP.block_append_iff]
  refine WP.mono (mid_ok hp h) fun s₁ h₁ => ?_
  rw [WP.block_append_iff]
  exact WP.mono h₁ fun u hu => WP.mono (all_ok hu) fun s' h' => ⟨⟨u, h'.1⟩, h'.2⟩

omit hp in
theorem Ovr.grp {z : Bool} {m : Nat} {u s : State} (h : Ovr z σ m u s) (hs : stay z σ m = true) : Grp z σ (m + gz z) s := by
  obtain ⟨ha, hl⟩ := Bool.and_eq_true_iff.mp hs
  have hl := of_decide_eq_true hl
  have hk := (of_decide_eq_true h.mid.ok).1
  obtain ⟨b1, _, b3⟩ := more_bd h.mid.ok
  have e : (Lt σ (m + gz z)).length = (Lt σ m).length + gz z := by
    rw [Lt_add (by omega_using [b1]) b3 (allB_iff.mp ha), List.length_append, List.length_map, List.length_range]
  exact ⟨h.aft ha, decide_eq_true ⟨by rw [rjd, e]; rw [rjd] at hk; omega_using [hk], by rw [e]; exact hl⟩⟩

/-- The end of the inner loop. -/
abbrev Ins (z : Bool) (σ : State) (m : Nat) (s : State) : Prop := ∃ u, Ovr z σ m u s

/-- The groups up to the first with a candidate not less than `q`. -/
theorem inner_ok {z : Bool} {m : Nat} {s : State} (h : Grp z σ m s) :
    WP isa (.loop (.block ((bif z then candZ else cand) ++ (sto z ++ all z))) .e) s fun s' => ∃ m', m ≤ m' ∧ Ins z σ m' s' := by
  refine WP.loop (M := isa) (fun n s => ∃ m', m ≤ m' ∧ n = 280 - m' ∧ Grp z σ m' s) ?_ (280 - m) s ⟨m, Nat.le_refl _, rfl, h⟩
  rintro n s ⟨m', hm, rfl, h⟩
  have hg := gz_pos z
  obtain ⟨b1, _, _⟩ := more_bd h.ok
  refine WP.mono (one_grp hp h) fun s' ⟨⟨u, h'⟩, hz⟩ => ?_
  have e : isa.eval .e s' = some (stay z σ m') := hz
  cases c : stay z σ m' <;> rw [c] at e
  · exact .inl ⟨e, m', hm, u, h'⟩
  · exact .inr ⟨e, 280 - (m' + gz z), by omega_using [b1, hg], _, by omega_using [hm], rfl, h'.grp c⟩

/-- After the test of `rax`. -/
structure Tst (z : Bool) (σ : State) (m : Nat) (s : State) : Prop where
  ins : Ins z σ m s
  zf : s.zf = some (allB (gz z) (Cg σ m))

omit hp in
theorem Ins.ok {z : Bool} {m : Nat} {s : State} (h : Ins z σ m s) : more z σ m = true := h.elim fun _ h => h.mid.ok

omit hp in
theorem tst_ok {z : Bool} {m : Nat} {s : State} (h : Ins z σ m s) : WP isa (.block [.alu .test .rax (.reg .rax)]) s (Tst z σ m) := by
  obtain ⟨u, h⟩ := h
  refine WP.mono (wp_scal (Q := fun s' : State => s'.mem = s.mem ∧ s'.zf = some (s.gpr .rax &&& s.gpr .rax == 0) ∧ s'.gpr = s.gpr ∧
    s'.rd = s.rd ∧ s'.wr = s.wr) (by rfl) (by xrun)) fun s' ⟨⟨hm, hz, hg, hr, hw⟩, vs⟩ => ⟨⟨u, h.mid, hm.trans h.mem, by rw [hg, h.rdi],
      by rw [hg, h.rsi], ⟨fun r hr => by rw [hg, h.kp.gpr hr], hr.trans h.kp.2.1, hw.trans h.kp.2.2⟩,
      ⟨fun r l => (vs.1 r l).trans (h.vs.1 r l), fun r l => (vs.2 r l).trans (h.vs.2 r l)⟩⟩, ?_⟩
  rw [hz, BitVec.and_self, h.rax]
  refine congrArg some ?_
  cases ha : allB (gz z) (Cg σ m)
  · exact beq_eq_false_iff_ne.mpr (bad_first (k := kz z) (by cases z <;> rfl) (cz_gz z) ha).1
  · rw [bad_zero (cz_gz z) ha]; rfl

omit hp in
theorem fix_ok {z : Bool} {m : Nat} {s : State} (h : Tst z σ m s) :
    WP isa (.ite .e (.block []) (.block (rej z))) s (Aft z σ (nxt z σ m)) := by
  obtain ⟨⟨u, hu⟩, hz⟩ := h
  exact WP.ite _ hz (fun c => WP.block_nil (by rw [nxt_all c]; exact hu.aft c)) fun c => rej_ok hu c

theorem grp_ok {z : Bool} {m : Nat} {s : State} (h : Grp z σ m s) : WP isa (grp z) s fun s' => ∃ m', (m < m' ∧ m' < 280) ∧
    Aft z σ m' s' ∧ isa.eval .be s' = some (more z σ m') :=
  WP.seq (WP.mono (inner_ok hp h) fun _ ⟨m', hm, h₁⟩ => WP.seq (WP.mono (tst_ok h₁) fun _ h₂ => WP.seq (WP.mono (fix_ok h₂)
    fun _ h₃ => WP.mono (end_ok (nxt_bd h₁.ok).2 h₃) fun _ h₄ => ⟨nxt z σ m', ⟨Nat.lt_of_le_of_lt hm (nxt_bd h₁.ok).1, (nxt_bd h₁.ok).2⟩, h₄⟩)))

/-- The groups. -/
theorem groups_ok {z : Bool} {s : State} (h : Grp z σ 0 s) : WP isa (.loop (grp z) .be) s fun s' => ∃ m < 280, Aft z σ m s' := by
  refine WP.loop (M := isa) (fun n s => ∃ m, n = 280 - m ∧ Grp z σ m s) ?_ 280 s ⟨0, rfl, h⟩
  rintro n s ⟨m, rfl, h⟩
  refine WP.mono (grp_ok hp h) fun s' ⟨m', ⟨b1, b2⟩, h', e⟩ => ?_
  cases c : more z σ m' <;> rw [c] at e
  · exact .inl ⟨e, _, b2, h'⟩
  · exact .inr ⟨e, 280 - m', by omega_using [b1, b2], _, rfl, h', c⟩

omit hp in
theorem cst_ok (s : State) : WP isa (.block cst) s fun s' => VP s' ∧ s'.mem = s.mem ∧ Keep [.r11] s s' := by
  refine WP.block_cons_iff.2 ⟨_, rfl, ?_⟩
  generalize hs₂ : s.setReg .r11 (s.syms tblName) = s₂
  have t₂ : s₂.gpr .r11 = s₂.syms tblName := by rw [← hs₂]; exact RegUpd.gpr_setReg_self _ _ _
  have eaT : ∀ (st : State) (d : Nat), d < 2 ^ 64 → st.gpr .r11 = st.syms tblName →
      (st.ea (at_ .r11 d) - st.syms tblName).toNat = d := fun st d hd hst => by
    rw [ea_at, hst, Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]
  refine wp_vtbl (o := 0) t₂ (eaT _ _ (by decide) t₂) (by decide) fun s₃ u₃ => ?_
  have t₃ : s₃.gpr .r11 = s₃.syms tblName := by rw [u₃.gpr, u₃.syms]; exact t₂
  refine wp_vtbl (o := 4) t₃ (eaT _ _ (by decide) t₃) (by decide) fun s₄ u₄ => ?_
  have t₄ : s₄.gpr .r11 = s₄.syms tblName := by rw [u₄.gpr, u₄.syms]; exact t₃
  refine wp_vtbl (o := 8) t₄ (eaT _ _ (by decide) t₄) (by decide) fun s₅ u₅ => WP.block_nil ?_
  refine ⟨⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩, ?_, fun r hr => ?_, ?_, ?_⟩
  · rw [u₅.other _ (by decide) l hl, u₄.other _ (by decide) l hl, u₃.val l hl]
    revert l; decide
  · rw [u₅.other _ (by decide) l hl, u₄.val l hl]
    revert l; decide
  · rw [u₅.val l hl]
    revert l; decide
  · rw [u₅.mem, u₄.mem, u₃.mem, ← hs₂]; rfl
  · rw [u₅.gpr, u₄.gpr, u₃.gpr, ← hs₂]; exact RegUpd.gpr_setReg_of_ne _ _ (by simpa using hr)
  · rw [u₅.rd, u₄.rd, u₃.rd, ← hs₂]; rfl
  · rw [u₅.wr, u₄.wr, u₃.wr, ← hs₂]; rfl

omit hp in
theorem wp_ztbl {is : List Instr} {Q : State → Prop} {s : State} {d : XReg} {m : MemOp} {name : String} {ws : List (BitVec 64)} {o : Nat}
    (hb : s.gpr m.base = s.syms name) (ho : (s.ea m - s.syms name).toNat = 8 * o) (hl : o + 8 ≤ ws.length)
    (k : ∀ s', ZUpd s s' d (fun l => ws.getD (o + (2 * l + 1)) 0 ++ ws.getD (o + 2 * l) 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovdqu32Tbl d m name ws :: is)) s Q := by
  refine WP.block_cons_iff.mpr ⟨_, ?_, k _ (ZUpd.setZ s d fun l => ws.getD (o + (2 * l + 1)) 0 ++ ws.getD (o + 2 * l) 0)⟩
  simp only [exec, hb, ho, show 8 * o % 8 = 0 by omega_using [], show 8 * o / 8 = o by omega_using [], hl, and_self, ite_true]

omit hp in
theorem cstZ_ok (s : State) : WP isa (.block cstZ) s fun s' => ZV s' ∧ s'.mem = s.mem ∧ Keep [.r11] s s' := by
  refine WP.block_cons_iff.2 ⟨_, rfl, ?_⟩
  generalize hs₂ : s.setReg .r11 (s.syms tblZ) = s₂
  have t₂ : s₂.gpr .r11 = s₂.syms tblZ := by rw [← hs₂]; exact RegUpd.gpr_setReg_self _ _ _
  have eaT : ∀ (st : State) (d : Nat), d < 2 ^ 64 → st.gpr .r11 = st.syms tblZ →
      (st.ea (at_ .r11 d) - st.syms tblZ).toNat = d := fun st d hd hst => by
    rw [ea_at, hst, Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]
  refine wp_ztbl (o := 0) t₂ (eaT _ _ (by decide) t₂) (by decide) fun s₃ u₃ => ?_
  have t₃ : s₃.gpr .r11 = s₃.syms tblZ := by rw [u₃.gpr, u₃.syms]; exact t₂
  refine wp_ztbl (o := 8) t₃ (eaT _ _ (by decide) t₃) (by decide) fun s₄ u₄ =>
    wp_zshuf fun s₅ u₅ => wp_zshuf fun s₆ u₆ => wp_zshuf fun s₇ u₇ => wp_zshuf fun s₈ u₈ => WP.block_nil ?_
  have e6 : ∀ j < 4, s₄.zlane .xmm6 j = constsZ.getD (8 + (2 * j + 1)) 0 ++ constsZ.getD (8 + 2 * j) 0 := u₄.val
  refine ⟨⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩, ?_, fun r hr => ?_, ?_, ?_⟩
  · rw [u₈.other _ (by decide) l hl, u₇.other _ (by decide) l hl, u₆.other _ (by decide) l hl, u₅.val l hl, shuf4Lanes_eq, ite_self,
      show ((0 : BitVec 8).extractLsb' (2 * l) 2).toNat = 0 by revert l; decide, e6 _ (by decide)]
    decide
  · rw [u₈.other _ (by decide) l hl, u₇.other _ (by decide) l hl, u₆.val l hl, shuf4Lanes_eq, ite_self,
      show ((0x55 : BitVec 8).extractLsb' (2 * l) 2).toNat = 1 by revert l; decide, u₅.other _ (by decide) _ (by decide), e6 _ (by decide)]
    decide
  · rw [u₈.other _ (by decide) l hl, u₇.val l hl, shuf4Lanes_eq, ite_self,
      show ((0xaa : BitVec 8).extractLsb' (2 * l) 2).toNat = 2 by revert l; decide, u₆.other _ (by decide) _ (by decide),
      u₅.other _ (by decide) _ (by decide), e6 _ (by decide)]
    decide
  · rw [u₈.other _ (by decide) l hl, u₇.other _ (by decide) l hl, u₆.other _ (by decide) l hl, u₅.other _ (by decide) l hl,
      u₄.other _ (by decide) l hl, u₃.val l hl]
    revert l; decide
  · rw [u₈.val l hl, shuf4Lanes_eq, ite_self,
      show ((0xff : BitVec 8).extractLsb' (2 * l) 2).toNat = 3 by revert l; decide, u₇.other _ (by decide) _ (by decide),
      u₆.other _ (by decide) _ (by decide), u₅.other _ (by decide) _ (by decide), e6 _ (by decide)]
    decide
  · rw [u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, ← hs₂]; rfl
  · rw [u₈.gpr, u₇.gpr, u₆.gpr, u₅.gpr, u₄.gpr, u₃.gpr, ← hs₂]; exact RegUpd.gpr_setReg_of_ne _ _ (by simpa using hr)
  · rw [u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, ← hs₂]; rfl
  · rw [u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, ← hs₂]; rfl

omit hp in
theorem cstG_ok (z : Bool) (s : State) : WP isa (.block (bif z then cstZ else cst)) s fun s' => VZ z s' ∧ s'.mem = s.mem ∧ Keep [.r11] s s' := by
  cases z
  · exact cst_ok s
  · exact cstZ_ok s

omit hp in
theorem setup_ok (z : Bool) (σ : State) : WP isa (.block (([.mov .r9 (.reg .r15), .mov .r15 (.reg .rsi), .mov .rsi (.reg .rdi), .mov32 .rdi (.imm 0),
    .mov32 .r10 (.imm 0), .mov32 .r8 (.imm 1)] : List Instr) ++ bif z then cstZ else cst)) σ (Grp z σ 0) := by
  rw [WP.block_append_iff]
  refine WP.mono (WP.keep [.r9, .r15, .rsi, .rdi, .r10, .r8] (Q := fun s => s.mem = σ.mem ∧ s.gpr .r9 = σ.gpr .r15 ∧ s.gpr .r15 = σ.gpr .rsi ∧
      s.gpr .rsi = σ.gpr .rdi ∧ s.gpr .rdi = 0 ∧ s.gpr .r10 = 0 ∧ s.gpr .r8 = 1) (by xrun) rfl) fun s ⟨⟨hm, h9, hb, hs, hd, h10, h8⟩, k⟩ =>
    WP.mono (cstG_ok z s) fun s' ⟨hv, hm', k'⟩ => ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, (k.trans k').mono (by simp)⟩, hv, ?_, ?_⟩, by cases z <;> rfl⟩
  · rw [k'.gpr (by decide), hs]; exact (BitVec.add_zero _).symm
  · rw [k'.gpr (by decide), hd]; rfl
  · rw [k'.gpr (by decide), hb]
  · rw [k'.gpr (by decide), h9]
  · exact stored_nil _ _
  · rw [hm', hm]; exact Frame.refl _ _
  · rw [k'.gpr (by decide), h10]; rfl
  · rw [k'.gpr (by decide), h8]

omit hp in
theorem sub256 {n : Nat} (hn : n ≤ 256) : (BitVec.ofNat 64 n - 256#64 == 0#64) = decide (n = 256) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  omega_using [this, hn]

omit hp in
theorem shr8 {n : Nat} (hn : n ≤ 256) : (BitVec.ofNat 64 n >>> 8).setWidth 32 = if n = 256 then 1#32 else 0#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  split <;> simp only [BitVec.toNat_ofNat] <;> omega_arith

/-- All candidates, or enough of them. -/
structure Fin' (σ : State) (s : State) : Prop where
  len : s.gpr .rdi = BitVec.ofNat 64 (rnFold [] (X σ)).length
  r9 : s.gpr .r9 = σ.gpr .r15
  stored : Stored s.mem (σ.gpr .rsi) (rnFold [] (X σ))
  fr : Frame [pR (σ.gpr .rsi)] σ.mem s.mem
  kp : Keep vol σ s

omit hp in
theorem full_eq {m : Nat} (h : (Lt σ m).length = 256 ∨ m = 280) : rnFold [] (X σ) = Lt σ m := by
  rcases h with h | rfl
  · by_cases hm : m ≤ 280
    · have e := rnFold_append [] ((X σ).take (3 * m)) ((X σ).drop (3 * m)) (by rw [List.length_take, X_length]; omega_using [hm])
      rw [List.take_append_drop] at e
      rw [e, rnFold_full h]
    · rw [Lt, List.take_of_length_le (by rw [X_length]; omega_using [hm])]
  · rw [Lt, List.take_of_length_le (by rw [X_length])]

omit hp in
theorem LAt.fin {m : Nat} {s : State} (h : LAt σ m s) (hf : (Lt σ m).length = 256 ∨ m = 280) : Fin' σ s := by
  have e := full_eq hf
  exact ⟨by rw [e]; exact h.rdi, h.r9, by rw [e]; exact h.stored, h.fr, h.kp⟩

/-! ### The last candidates -/

/-- Before the iteration for candidate `m`, with the number of those left in `rcx`. -/
abbrev One (σ : State) (m : Nat) (s : State) : Prop := LAt σ m s ∧ s.gpr .rcx = BitVec.ofNat 64 (280 - m)

/-- Whether there are more iterations after `m` candidates. -/
def go (σ : State) (m : Nat) : Bool := decide (m ≠ 280 ∧ (Lt σ m).length ≠ 256)

/-- After an iteration of `rnBody`. -/
theorem body_ok {m : Nat} (hm : m < 280) {s : State} (h : One σ m s) :
    WP isa rnBody s fun s' => One σ (m + 1) s' ∧ s'.zf = some (decide (m + 1 = 280)) :=
  WP.mono (lat_step hp hm h.1) fun s' ⟨h1, h2, h3, _⟩ => by
    rw [h.2, ofNat64_pred (by omega_using [hm]) (by omega_using [])] at h2 h3
    rw [ofNat64_beq_zero (by omega_using [])] at h3
    exact ⟨⟨h1, by rw [h2, Nat.sub_sub]⟩, by rw [h3]; exact congrArg some (decide_eq_decide.mpr (by omega_using [hm]))⟩

omit hp in
theorem left_ok {m : Nat} {s : State} (h : One σ m s) (hz : s.zf = some (decide (m = 280))) :
    WP isa (.ite .e (.block []) (.block [.alu .cmp .rdi (.imm 256)])) s fun s' => One σ m s' ∧ isa.eval .ne s' = some (go σ m) := by
  have hl := Lt_length_le σ m
  refine WP.ite _ hz (fun c => WP.block_nil ⟨h, ?_⟩) fun c => WP.mono (cmpi_ok (n := 256) (by decide) (by omega_using [hl]) h.1.rdi)
    fun s₂ ⟨⟨⟨hm₂, _, hz₂⟩, k₂⟩, _⟩ => ⟨⟨h.1.keep hm₂ k₂ (by decide), by rw [k₂.gpr (by decide), h.2]⟩, ?_⟩
  · show s.zf.map (!·) = _
    rw [hz, c, go, decide_eq_false fun h => h.1 (of_decide_eq_true c)]; rfl
  · show s₂.zf.map (!·) = _
    rw [hz₂, go]
    refine congrArg some ?_
    have c := of_decide_eq_false c
    rw [Bool.eq_iff_iff]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff]
    exact ⟨fun h => ⟨c, h⟩, fun h => h.2⟩

theorem one_ok {m : Nat} (hm : m < 280) {s : State} (h : One σ m s) :
    WP isa one s fun s' => One σ (m + 1) s' ∧ isa.eval .ne s' = some (go σ (m + 1)) :=
  WP.seq (WP.mono (body_ok hp hm h) fun _ ⟨h1, h2⟩ => left_ok h1 h2)

omit hp in
theorem go_false {m : Nat} (h : go σ m = false) : (Lt σ m).length = 256 ∨ m = 280 := by
  have h := of_decide_eq_false h
  omega_using [h]

theorem ones_ok {m : Nat} (hm : m < 280) {s : State} (h : One σ m s) : WP isa (.loop one .ne) s (Fin' σ) := by
  refine WP.loop (M := isa) (fun n s => ∃ m < 280, n = 280 - m ∧ One σ m s) ?_ (280 - m) s ⟨m, hm, rfl, h⟩
  rintro n s ⟨m, hm, rfl, h⟩
  refine WP.mono (one_ok hp hm h) fun s' ⟨h', e⟩ => ?_
  cases c : go σ (m + 1) <;> rw [c] at e
  · exact .inl ⟨e, h'.1.fin (go_false c)⟩
  · have := (of_decide_eq_true c).1
    exact .inr ⟨e, 280 - (m + 1), by omega_using [hm], _, by omega_using [hm, this], rfl, h'⟩

omit hp in
theorem cnt_ok {z : Bool} {m : Nat} (hm : m < 280) {s : State} (h : Aft z σ m s) :
    WP isa (.block [.mov32 .rcx (.imm 280), .alu .sub .rcx (.reg .r10), .alu .sub .rcx (.reg .rdi)]) s (One σ m) :=
  WP.mono (WP.keep [.rcx] (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .rcx = 280 - s.gpr .r10 - s.gpr .rdi) (by xrun; rfl) rfl) fun s' ⟨⟨hm', hc⟩, k⟩ =>
    ⟨h.lat.keep hm' k (by decide), by
      have hl := Lt_le σ m (Nat.le_of_lt hm)
      rw [hc, h.r10, h.lat.rdi]
      apply BitVec.eq_of_toNat_eq
      simp only [rjd, BitVec.toNat_sub, BitVec.toNat_ofNat, show BitVec.toNat (280 : BitVec 64) = 280 from rfl]
      omega_using [hm, hl]⟩

/-- After the comparison of the number of coefficients with 256. -/
structure Cmp (z : Bool) (σ : State) (m : Nat) (s : State) : Prop extends Aft z σ m s where
  zf : s.zf = some (decide ((Lt σ m).length = 256))

omit hp in
theorem cmp_ok {z : Bool} {m : Nat} {s : State} (h : Aft z σ m s) : WP isa (.block [.alu .cmp .rdi (.imm 256)]) s (Cmp z σ m) := by
  have hl := Lt_length_le σ m
  exact WP.mono (cmpi_ok (n := 256) (by decide) (by omega_using [hl]) h.lat.rdi) fun s₂ ⟨⟨⟨hm₂, _, hz₂⟩, k₂⟩, v₂⟩ => ⟨h.keep hm₂ k₂ v₂, hz₂⟩

theorem rest_ok {z : Bool} {m : Nat} (hm : m < 280) {s : State} (h : Cmp z σ m s) :
    WP isa (.ite .e (.block []) (.seq (.block [.mov32 .rcx (.imm 280), .alu .sub .rcx (.reg .r10), .alu .sub .rcx (.reg .rdi)]) (.loop one .ne))) s (Fin' σ) :=
  WP.ite _ h.zf (fun hb => WP.block_nil (h.lat.fin (.inl (of_decide_eq_true hb)))) fun _ =>
    WP.seq (WP.mono (cnt_ok hm h.toAft) fun _ h' => ones_ok hp hm h')

omit hp in
theorem ret_ok {s : State} (h : Fin' σ s) :
    WP isa (.block [.mov .rax (.reg .rdi), .shift .shr .rax 8, .mov .r15 (.reg .r9), .vop .vzeroupper]) s fun s' =>
      parK.post σ s' ∧ Keep (vol.filter (· ≠ .r15)) σ s' ∧ Frame [pR (σ.gpr .rsi)] σ.mem s'.mem := by
  have hv : ∀ t : State, WP isa (.block [.vop .vzeroupper]) t fun s' => s'.mem = t.mem ∧ Keep [] t s' := fun t =>
    WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ⟨rfl, fun _ _ => rfl, rfl, rfl⟩⟩
  rw [show ([.mov .rax (.reg .rdi), .shift .shr .rax 8, .mov .r15 (.reg .r9), .vop .vzeroupper] : List Instr) =
    [.mov .rax (.reg .rdi), .shift .shr .rax 8, .mov .r15 (.reg .r9)] ++ [.vop .vzeroupper] from rfl, WP.block_append_iff]
  refine WP.mono (WP.keep [.rax, .r15] (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .rax = s.gpr .rdi >>> 8 ∧ s'.gpr .r15 = s.gpr .r9)
    (by xrun) (by decide)) fun t ⟨⟨hm', ha', hb'⟩, k'⟩ => WP.mono (hv t) fun s' ⟨hm₁, k₁⟩ => ?_
  have hm : s'.mem = s.mem := hm₁.trans hm'
  have ha : s'.gpr .rax = s.gpr .rdi >>> 8 := by rw [k₁.gpr (by decide), ha']
  have hb : s'.gpr .r15 = s.gpr .r9 := by rw [k₁.gpr (by decide), hb']
  have k : Keep [.rax, .r15] s s' := (k'.trans k₁).mono (by simp)
  refine ⟨⟨?_, by rw [hm]; exact h.stored⟩, ⟨fun r hr => ?_, k.2.1.trans h.kp.2.1, k.2.2.trans h.kp.2.2⟩, by rw [hm]; exact h.fr⟩
  · have hl : (rnFold [] (X σ)).length ≤ 256 := rnFold_length_le (by simp) _
    rw [ha, h.len, shr8 hl]; rfl
  · by_cases e : r = .r15
    · rw [e, hb, h.r9]
    · have hr' : r ∉ vol := fun hv => hr (List.mem_filter.mpr ⟨hv, by simpa using e⟩)
      rw [k.gpr (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨fun h' => hr' (by rw [h']; decide), e⟩), h.kp.gpr hr']

theorem parse_ok (z : Bool) : WP isa (parse z) σ fun s' =>
    parK.post σ s' ∧ Keep (vol.filter (· ≠ .r15)) σ s' ∧ Frame [pR (σ.gpr .rsi)] σ.mem s'.mem :=
  WP.seq (WP.mono (setup_ok z σ) fun _ h₀ => WP.seq (WP.mono (groups_ok hp h₀) fun _ ⟨_, hm, h₁⟩ =>
    WP.seq (WP.mono (cmp_ok h₁) fun _ h₂ => WP.seq (WP.mono (rest_ok hp hm h₂) fun _ h₃ => ret_ok h₃))))

end

theorem correct (z : Bool) (σ : State) (hp : parK.pre σ) :
    ∃ t s', Exec isa (parse z) σ t s' ∧ abiPreserved σ s' ∧ parK.post σ s' := by
  obtain ⟨t, s', he, h, hk, hf⟩ := parse_ok hp z
  exact ⟨t, s', he, abiPreserved_of_exec (by cases z <;> lit_decide) he (gprPreserved_of hk (by decide) hf (by simpa using hp.2.2.2)), h⟩

/-! ## Constant time -/

open RejNttCT (BRel BPre body_ct)

/-- Two runs, each in `I` from its entry state. -/
abbrev RR (I : State → State → Prop) := Rel2 parK.pre parK.pub I

theorem pub_X {σ₁ σ₂ : State} (h : parK.pub σ₁ σ₂) : X σ₁ = X σ₂ := h.2.2.2
theorem pub_Lt {σ₁ σ₂ : State} (h : parK.pub σ₁ σ₂) (m : Nat) : Lt σ₁ m = Lt σ₂ m := by simp only [Lt, pub_X h]

theorem bpre {σ : State} (hp : parK.pre σ) {m : Nat} (hm : m < 280) {s : State} (h : LAt σ m s) : BPre s (σ.gpr .rsi) (Lt σ m) :=
  ⟨h.r15, h.rdi, Lt_length_le σ m, .of_mem (lat_wr hp h), h.stored, by simpa using lat_in hp h (k := 0) (n := 1) (by omega_using [hm]),
    lat_in hp h (by omega_using [hm]), lat_in hp h (by omega_using [hm])⟩

theorem brel {m : Nat} {v : BitVec 64} (hm : m < 280) (s₁ s₂ : State) (h : RR (fun σ s => LAt σ m s ∧ s.gpr .rcx = v) s₁ s₂) : BRel s₁ s₂ := by
  obtain ⟨σ₁, σ₂, p₁, p₂, hq, ⟨l₁, c₁⟩, l₂, c₂⟩ := h
  refine ⟨σ₁.gpr .rsi, Lt σ₁ m, bpre p₁ hm l₁, by rw [hq.2.1, pub_Lt hq]; exact bpre p₂ hm l₂, by rw [l₁.rsi, l₂.rsi, hq.1],
    by rw [c₁, c₂], fun k hk => ?_⟩
  rw [lat_byte p₁ l₁ (by omega_using [hm, hk]), lat_byte p₂ l₂ (by omega_using [hm, hk]), pub_X hq]

theorem pub_Cg {σ₁ σ₂ : State} (h : parK.pub σ₁ σ₂) (m : Nat) : Cg σ₁ m = Cg σ₂ m := by simp only [Cg, pub_X h]
theorem pub_nxt {σ₁ σ₂ : State} (h : parK.pub σ₁ σ₂) (z : Bool) (m : Nat) : nxt z σ₁ m = nxt z σ₂ m := by rw [nxt, nxt, pub_Cg h]
theorem pub_more {σ₁ σ₂ : State} (h : parK.pub σ₁ σ₂) (z : Bool) (m : Nat) : more z σ₁ m = more z σ₂ m := by rw [more, more, rjd, rjd, pub_Lt h]
theorem pub_go {σ₁ σ₂ : State} (h : parK.pub σ₁ σ₂) (m : Nat) : go σ₁ m = go σ₂ m := by rw [go, go, pub_Lt h]

/-! ### The last candidates -/

theorem one_ct {m : Nat} (hm : m < 280) : RelCT isa (RR fun σ => One σ m) one fun _ _ => True := by
  refine RelCT.seq (relInv (I' := fun σ s => One σ (m + 1) s ∧ s.zf = some (decide (m + 1 = 280))) (fun σ s hp h => body_ok hp hm h)
    (RelCT.mono body_ct (brel hm) fun _ _ _ => trivial)) (RelCT.ite ?_ (taintRel [] nil_regs (by taint_decide)) (taintRel [] nil_regs (by taint_decide)))
  intro x y ⟨_, _, _, _, _, h₁, h₂⟩
  show x.zf = y.zf
  rw [h₁.2, h₂.2]

theorem ones_ct {m : Nat} (hm : m < 280) : RelCT isa (RR fun σ => One σ m) (.loop one .ne) fun _ _ => True := by
  refine RelCT.mono (RelCT.loop (M := isa) (Q := fun _ _ => True) (fun k x y => ∃ m < 280, k = 280 - m ∧ RR (fun σ => One σ m) x y)
    (fun k => ?_) (280 - m)) (fun x y h => ⟨m, hm, rfl, h⟩) fun _ _ h => h
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨m, hm, hk, hr⟩ e₁ e₂
  obtain ⟨ht, σ₁, σ₂, p₁, p₂, hq, ⟨l₁, z₁⟩, l₂, z₂⟩ := relInv (I' := fun σ s => One σ (m + 1) s ∧ isa.eval .ne s = some (go σ (m + 1)))
    (fun σ s hp h => one_ok hp hm h) (one_ct hm) _ _ _ _ _ _ hr e₁ e₂
  refine ⟨ht, by rw [z₁, z₂, pub_go hq], fun _ => trivial, fun hc => ?_⟩
  rw [z₁] at hc
  have := (of_decide_eq_true (Option.some.inj hc)).1
  exact ⟨280 - (m + 1), by omega_using [hk, hm], m + 1, by omega_using [hm, this], rfl, σ₁, σ₂, p₁, p₂, hq, l₁, l₂⟩

/-! ### The groups -/

/-- The taints of the parts that depend on `z`. -/
theorem taints (z : Bool) :
    (∃ h : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs []) (.block (([.mov .r9 (.reg .r15), .mov .r15 (.reg .rsi),
      .mov .rsi (.reg .rdi), .mov32 .rdi (.imm 0), .mov32 .r10 (.imm 0), .mov32 .r8 (.imm 1)] : List Instr) ++ bif z then cstZ else cst)) h).isSome = true) ∧
    (∃ h : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs [.r15, .rdi, .rsi])
      (.block ((bif z then candZ else cand) ++ (sto z ++ all z))) h).isSome = true) ∧
    (∃ h : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs [.rax]) (.block (rej z)) h).isSome = true) ∧
    (∃ h : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs []) (.block [.alu .cmp .r10 (.imm (BitVec.ofNat 32 (lim z)))]) h).isSome = true) ∧
    ∃ h : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs []) (.block [.alu .cmp .rdi (.imm (BitVec.ofNat 32 (256 - gz z)))]) h).isSome = true := by
  cases z <;> exact ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem lat_regs {m : Nat} {σ₁ σ₂ x y : State} (hq : parK.pub σ₁ σ₂) (h₁ : LAt σ₁ m x) (h₂ : LAt σ₂ m y) :
    ∀ r ∈ [Reg.r15, .rdi, .rsi], x.gpr r = y.gpr r := fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [h₁.r15, h₂.r15, hq.2.1]
  · rw [h₁.rdi, h₂.rdi, pub_Lt hq]
  · rw [h₁.rsi, h₂.rsi, hq.1]

theorem pub_stay {σ₁ σ₂ : State} (h : parK.pub σ₁ σ₂) (z : Bool) (m : Nat) : stay z σ₁ m = stay z σ₂ m := by
  rw [stay, stay, pub_Lt h, pub_Cg h]

/-- The inner loop. -/
theorem inner_ct {z : Bool} {m : Nat} : RelCT isa (RR fun σ => Grp z σ m) (.loop (.block ((bif z then candZ else cand) ++ (sto z ++ all z))) .e)
    fun x y => ∃ m', m ≤ m' ∧ RR (fun σ => Ins z σ m') x y := by
  obtain ⟨_, ⟨_, ha⟩, _⟩ := taints z
  refine RelCT.mono (RelCT.loop (M := isa) (Q := fun x y => ∃ m', m ≤ m' ∧ RR (fun σ => Ins z σ m') x y)
    (fun k x y => ∃ m', m ≤ m' ∧ k = 280 - m' ∧ RR (fun σ => Grp z σ m') x y) (fun k => ?_) (280 - m)) (fun x y h => ⟨m, Nat.le_refl _, rfl, h⟩) fun _ _ h => h
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨m', hm, hk, hr⟩ e₁ e₂
  have hg := gz_pos z
  obtain ⟨ht, σ₁, σ₂, p₁, p₂, hq, ⟨b, ⟨u₁, l₁⟩, z₁⟩, _, ⟨u₂, l₂⟩, z₂⟩ := relInv
    (I' := fun σ s => m' + gz z ≤ 277 ∧ (∃ u, Ovr z σ m' u s) ∧ s.zf = some (stay z σ m'))
    (fun σ s hp h => WP.mono (one_grp hp h) fun _ h' => ⟨(more_bd h.ok).1, h'⟩)
    (taintRel [.r15, .rdi, .rsi] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ => lat_regs hq h₁.lat h₂.lat) ha) _ _ _ _ _ _ hr e₁ e₂
  refine ⟨ht, by show s₁'.zf = s₂'.zf; rw [z₁, z₂, pub_stay hq], fun _ => ⟨m', hm, σ₁, σ₂, p₁, p₂, hq, ⟨u₁, l₁⟩, u₂, l₂⟩, fun hc => ?_⟩
  have hc : s₁'.zf = some true := hc
  rw [z₁] at hc
  have c := Option.some.inj hc
  exact ⟨280 - (m' + gz z), by omega_using [hk, b, hg], _, by omega_using [hm], rfl, σ₁, σ₂, p₁, p₂, hq, l₁.grp c, l₂.grp (by rw [← pub_stay hq]; exact c)⟩

/-- The comparison of the number of candidates rejected with the most before a group. -/
structure Lim (z : Bool) (σ : State) (m : Nat) (s : State) : Prop where
  cf : s.cf = some (decide (rjd σ m < lim z))
  zf : s.zf = some (decide (rjd σ m = lim z))

theorem lim_ok {z : Bool} {σ s : State} {m : Nat} (hm : m < 280) (h : Aft z σ m s) :
    WP isa (.block [.alu .cmp .r10 (.imm (BitVec.ofNat 32 (lim z)))]) s (Lim z σ m) :=
  WP.mono (cmpi_ok (v := rjd σ m) (by cases z <;> decide) (by rw [rjd]; omega_using [hm]) h.r10) fun _ ⟨⟨⟨_, hc, hz⟩, _⟩, _⟩ => ⟨hc, hz⟩

/-- The rest of a group. -/
theorem fix_ct {z : Bool} {m : Nat} : RelCT isa (RR fun σ => Ins z σ m) (.seq (.block [.alu .test .rax (.reg .rax)])
      (.seq (.ite .e (.block []) (.block (rej z))) (.seq (.block [.alu .cmp .r10 (.imm (BitVec.ofNat 32 (lim z)))])
          (.ite .a (.block []) (.block [.alu .cmp .rdi (.imm (BitVec.ofNat 32 (256 - gz z)))])))))
    (RR fun σ s => (m < nxt z σ m ∧ nxt z σ m < 280) ∧ Aft z σ (nxt z σ m) s ∧ isa.eval .be s = some (more z σ (nxt z σ m))) := by
  obtain ⟨_, _, ⟨_, hc⟩, ⟨_, hd⟩, _, he⟩ := taints z
  refine relInv (fun σ s _ h => WP.seq (WP.mono (tst_ok h) fun _ h₂ => WP.seq (WP.mono (fix_ok h₂)
      fun _ h₃ => WP.mono (end_ok (nxt_bd h.ok).2 h₃) fun _ h₄ => ⟨nxt_bd h.ok, h₄⟩)))
    (RelCT.seq (relInv (I' := fun σ => Tst z σ m) (fun σ s _ h => tst_ok h) (taintRel [] nil_regs (by taint_decide)))
    (RelCT.seq (R := RR fun σ s => nxt z σ m < 280 ∧ Aft z σ (nxt z σ m) s) ?_ (RelCT.seq (R := RR fun σ => Lim z σ (nxt z σ m)) ?_ (RelCT.ite ?_
      (taintRel [] nil_regs (by taint_decide)) (taintRel [] nil_regs he)))))
  · refine relInv (fun σ s _ h => WP.mono (fix_ok h) fun _ h' => ⟨(nxt_bd h.ins.ok).2, h'⟩)
      (RelCT.ite ?_ (taintRel [] nil_regs (by taint_decide)) (taintRel [.rax] ?_ hc))
    · intro x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩
      show x.zf = y.zf
      rw [h₁.zf, h₂.zf, pub_Cg hq]
    · intro x y ⟨⟨σ₁, σ₂, _, _, hq, ⟨⟨_, h₁⟩, _⟩, ⟨_, h₂⟩, _⟩, _⟩ r hr
      rw [List.mem_singleton.mp hr, h₁.rax, h₂.rax, pub_Cg hq]
  · exact relInv (fun σ s _ h => lim_ok h.1 h.2) (taintRel [] nil_regs hd)
  · intro x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩
    show (x.cf.bind fun c => x.zf.map fun z => !c && !z) = (y.cf.bind fun c => y.zf.map fun z => !c && !z)
    rw [h₁.cf, h₁.zf, h₂.cf, h₂.zf, pub_nxt hq, rjd, rjd, pub_Lt hq]

theorem grp_ct {z : Bool} {m : Nat} : RelCT isa (RR fun σ => Grp z σ m) (grp z)
    fun x y => ∃ m', (m < m' ∧ m' < 280) ∧ RR (fun σ s => Aft z σ m' s ∧ isa.eval .be s = some (more z σ m')) x y := by
  refine RelCT.seq inner_ct ?_
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨m', hm, hr⟩ e₁ e₂
  obtain ⟨ht, σ₁, σ₂, p₁, p₂, hq, ⟨⟨b1, b2⟩, h₁⟩, _, h₂⟩ := fix_ct _ _ _ _ _ _ hr e₁ e₂
  rw [← pub_nxt hq] at h₂
  exact ⟨ht, _, ⟨Nat.lt_of_le_of_lt hm b1, b2⟩, σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩

theorem groups_ct {z : Bool} : RelCT isa (RR fun σ => Grp z σ 0) (.loop (grp z) .be) fun x y => ∃ m < 280, RR (fun σ => Aft z σ m) x y := by
  refine RelCT.mono (RelCT.loop (M := isa) (Q := fun x y => ∃ m < 280, RR (fun σ => Aft z σ m) x y) (fun k x y => ∃ m, k = 280 - m ∧ RR (fun σ => Grp z σ m) x y)
    (fun k => ?_) 280) (fun x y h => ⟨0, rfl, h⟩) fun _ _ h => h
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨m, hk, hr⟩ e₁ e₂
  obtain ⟨ht, m', ⟨b1, b2⟩, σ₁, σ₂, p₁, p₂, hq, ⟨l₁, z₁⟩, l₂, z₂⟩ := grp_ct _ _ _ _ _ _ hr e₁ e₂
  refine ⟨ht, by rw [z₁, z₂, pub_more hq], fun _ => ⟨_, b2, σ₁, σ₂, p₁, p₂, hq, l₁, l₂⟩, fun hc => ?_⟩
  rw [z₁] at hc
  have c := Option.some.inj hc
  exact ⟨280 - m', by omega_using [hk, b1, b2], _, rfl, σ₁, σ₂, p₁, p₂, hq, ⟨l₁, c⟩, l₂, by rw [← pub_more hq]; exact c⟩

theorem ct (z : Bool) : ConstantTime isa parK.pre parK.pub (parse z) := by
  obtain ⟨⟨_, hs⟩, _⟩ := taints z
  refine relStart (Q := fun _ _ => True) (RelCT.seq (relInv (I' := fun σ => Grp z σ 0) (fun σ s _ h => by rw [h]; exact setup_ok z σ)
    (taintRel [] nil_regs hs)) (RelCT.seq groups_ct ?_))
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨m, hm, hr⟩ e₁ e₂
  refine (RelCT.seq (relInv (I' := fun σ => Cmp z σ m) (fun _ _ _ h => cmp_ok h)
      (taintRel [] nil_regs (by taint_decide))) (RelCT.seq (R := fun _ _ => True) (RelCT.ite ?_ (taintRel [] nil_regs (by taint_decide)) ?_)
        (taintRel [] nil_regs (by taint_decide)))) _ _ _ _ _ _ hr e₁ e₂
  · intro x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩
    show x.zf = y.zf
    rw [h₁.zf, h₂.zf, pub_Lt hq]
  · exact RelCT.mono (P := RR fun σ => Cmp z σ m) (RelCT.seq (relInv (I' := fun σ => One σ m) (fun _ _ _ h => cnt_ok hm h.toAft) (taintRel [] nil_regs (by taint_decide)))
      (ones_ct hm)) (fun x y h => h.1) fun _ _ h => h

end VG.Proof.MlDsa.X86_64.Sample.Parse
