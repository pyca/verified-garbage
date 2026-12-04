module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Rej8
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Wide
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
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Rej8
meta import VerifiedGarbage.Proof.MlKem.X86_64.S4Wide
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
# ML-DSA on x86-64 with AVX2: `vg_mldsa_rej_ntt_parse`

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
  LUpd GUpd wp_vbin wp_vld256 wp_vpermq wp_vpmovmskb wp_vtbl wp_addi')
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

theorem cand_dword (X : BitVec 256) {l i : Nat} (hl : l < 2) (hi : i < 4) :
    (dword (candD X l) i).toNat = candK X (4 * l + i) := by
  rw [candD, dword_pand', dword_mskD hi, BitVec.toNat_and, show (0x7fffff#32).toNat = 2 ^ 23 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, pshufb_shufD _ hl, toNat_dword_ofBytes _ hi]
  simp only [show (4 * i) % 4 < 3 by omega_using [], show (4 * i + 1) % 4 < 3 by omega_using [], show (4 * i + 2) % 4 < 3 by omega_using [],
    show ¬ (4 * i + 3) % 4 < 3 by omega_using [], ↓reduceIte, show (0 : BitVec 8).toNat = 0 from rfl,
    byte_laneP _ (show 4 * l + 3 * (4 * i / 4) + 4 * i % 4 < 16 by omega_using [hl, hi]),
    byte_laneP _ (show 4 * l + 3 * ((4 * i + 1) / 4) + (4 * i + 1) % 4 < 16 by omega_using [hl, hi]),
    byte_laneP _ (show 4 * l + 3 * ((4 * i + 2) / 4) + (4 * i + 2) % 4 < 16 by omega_using [hl, hi])]
  rw [show 8 * l + (4 * l + 3 * (4 * i / 4) + 4 * i % 4) = 3 * (4 * l + i) by omega_using [],
    show 8 * l + (4 * l + 3 * ((4 * i + 1) / 4) + (4 * i + 1) % 4) = 3 * (4 * l + i) + 1 by omega_using [],
    show 8 * l + (4 * l + 3 * ((4 * i + 2) / 4) + (4 * i + 2) % 4) = 3 * (4 * l + i) + 2 by omega_using []]
  have b0 := (byteY X (3 * (4 * l + i))).isLt
  have b1 := (byteY X (3 * (4 * l + i) + 1)).isLt
  have b2 := (byteY X (3 * (4 * l + i) + 2)).isLt
  simp only [candK, rnZ]
  omega_using []

theorem candK_lt (X : BitVec 256) (k : Nat) : candK X k < 2 ^ 23 := by
  have b0 := (byteY X (3 * k)).isLt
  have b1 := (byteY X (3 * k + 1)).isLt
  have := Nat.mod_lt (byteY X (3 * k + 2)).toNat (show 128 > 0 by decide)
  simp only [candK, rnZ]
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

theorem ea_aJ (s : State) : s.ea aJ = s.gpr .rbp + BitVec.ofNat 64 (4 * (s.gpr .rdi).toNat) := by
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

/-! ## Eight coefficients -/

/-- Eight iterations whose candidates are all less than `q`. -/
theorem stepsG_all {a : List Zq} (ha : a.length + 8 ≤ Spec.MlDsa.n) {g : Nat → Byte} (h : ∀ k < 8, candG g k < q) :
    ∀ k ≤ 8, stepsG a g k = a ++ (List.range k).map fun i => Fin.ofNat q (candG g i)
  | 0, _ => by simp [stepsG]
  | k + 1, hk => by
    rw [stepsG, stepsG_all ha h k (by omega_using [hk]), rnStep_room (by
      rw [List.length_append, List.length_map, List.length_range]; omega_using [ha, hk]), List.range_succ, List.map_append,
      List.append_assoc]
    simp [h k (by omega_using [hk])]

/-- The coefficients `L ++ A` are stored after a write of `V`, the eight coefficients `A`, at `a[|L|]`. -/
theorem stored_write8 {m : Mem} {p : Addr} {L A : List Zq} (h : Stored m p L) (hl : L.length + 8 ≤ 256)
    (hA : A.length = 8) (V : BitVec 256) (hV : ∀ i < 8, (V.extractLsb' (32 * i) 32).toNat = (A.getD i 0).val) :
    Stored (m.writeW (coeffAddr p L.length) V) p (L ++ A) := by
  intro k hk
  rw [List.length_append, hA] at hk
  rw [coeffAt_eq]
  by_cases hkL : k < L.length
  · have := readW_writeW_off m p V (d := 4 * k) (e := 4 * L.length) (n := 4) (by omega_using [hl, hk]) (by omega_using [hl]) (by omega_using [hkL])
    rw [this, show (L ++ A).getD k 0 = L.getD k 0 by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hkL]]
    exact h k hkL
  · have e := readW_writeW_inside m (coeffAddr p L.length) V (k := 4 * (k - L.length)) (n := 4) (by omega_using [hk, hA]) (by decide)
    rw [coeffAddr, Offset.add_add, show 4 * L.length + 4 * (k - L.length) = 4 * k by omega_using [hkL]] at e
    rw [e, show (L ++ A).getD k 0 = A.getD (k - L.length) 0 by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (show L.length ≤ k by omega_using [hkL])]]
    apply BitVec.eq_of_toNat_eq
    rw [zw_toNat, show 8 * (4 * (k - L.length)) = 32 * (k - L.length) by omega_using [], hV _ (by omega_using [hk, hkL])]

/-! ## The test -/

/-- The comparison of `cand`, on its 32 bytes. -/
def hit (Y : BitVec 256) : Bool :=
  (byteMask (XBinOp.eval .psubd (candD Y 1) qD ++ XBinOp.eval .psubd (candD Y 0) qD) 32).setWidth 32 &&& 0x88888888#32 == 0x88888888#32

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

/-- It is true only if all candidates are less than `q`. -/
theorem hit_lt {Y : BitVec 256} (h : hit Y = true) {k : Nat} (hk : k < 8) : candK Y k < q := by
  have e := congrArg (fun x : BitVec 32 => x.getLsbD (4 * k + 3)) (eq_of_beq h)
  have hm : (0x88888888#32).getLsbD (4 * k + 3) = true := (by decide : ∀ k < 8, (0x88888888#32).getLsbD (4 * k + 3) = true) k hk
  simp only [BitVec.getLsbD_and, hm, Bool.and_true, BitVec.getLsbD_setWidth, byteMask_eq _ (show 32 ≤ 64 by decide),
    BitVec.getLsbD_ofNat, bsum_bit _ (show 4 * k + 3 < 32 by omega_using [hk]), show 4 * k + 3 < 32 by omega_using [hk],
    show 4 * k + 3 < 64 by omega_using [hk], decide_true, Bool.true_and] at e
  have hl : k / 4 < 2 := by omega_using [hk]
  have hi : k % 4 < 4 := by omega_using []
  have e' := (sign_bit (fun l => XBinOp.eval .psubd (candD Y l) qD) hk).symm.trans e
  have ec := cand_dword Y hl hi
  rw [show 4 * (k / 4) + k % 4 = k by omega_using []] at ec
  have em := msb_sub_q (x := dword (candD Y (k / 4)) (k % 4)) (by rw [ec]; exact candK_lt Y k)
  rw [dword_psubd _ _ hi, dword_qD hi] at e'
  rw [e', ec] at em
  exact of_decide_eq_true em.symm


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

abbrev vol : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .rbp]

/-- After `m` candidates. -/
structure LAt (σ : State) (m : Nat) (s : State) : Prop where
  rsi : s.gpr .rsi = σ.gpr .rdi + BitVec.ofNat 64 (3 * m)
  rdi : s.gpr .rdi = BitVec.ofNat 64 (Lt σ m).length
  rbp : s.gpr .rbp = σ.gpr .rsi
  r9 : s.gpr .r9 = σ.gpr .rbp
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
  refine WP.mono (rnBody_ok s (aP := σ.gpr .rsi) h.rbp h.rdi (Lt_length_le σ m) (.of_mem (lat_wr hp h)) h.stored
    (by simpa using lat_in hp h (k := 0) (n := 1) (by omega_using [hm])) (lat_in hp h (by omega_using [hm]))
    (lat_in hp h (by omega_using [hm]))) fun s' ⟨hdi, hst, hf, hsi, hcx, hz, hk⟩ => ?_
  have e0 := lat_byte hp h (k := 0) (by omega_using [hm])
  rw [add_ofNat_zero, Nat.add_zero] at e0
  rw [e0, lat_byte hp h (k := 1) (by omega_using [hm]), lat_byte hp h (k := 2) (by omega_using [hm]), ← Lt_succ σ hm] at hdi hst
  exact ⟨⟨by rw [hsi, h.rsi, Offset.add_add, show 3 * (m + 1) = 3 * m + 3 by omega_using []], hdi, by rw [hk.gpr (by decide), h.rbp],
    by rw [hk.gpr (by decide), h.r9], hst, h.fr.trans hf, (h.kp.trans hk).mono (by simp)⟩, hcx, hz, hk.gpr (by decide)⟩

/-- `n` iterations. -/
theorem sloop_ok {m n : Nat} (hn : 0 < n) (hm : m + n ≤ 280) {s : State} (h : LAt σ m s) (hc : s.gpr .rcx = BitVec.ofNat 64 n) :
    WP isa (.loop rnBody .ne) s fun s' => LAt σ (m + n) s' ∧ s'.gpr .r10 = s.gpr .r10 :=
  wp_countdown (N := n) (by omega_using [hm]) hn (fun t u => LAt σ (m + t) u ∧ u.gpr .r10 = s.gpr .r10)
    (fun t ht u hu _ => WP.mono (lat_step hp (by omega_using [ht, hm]) hu.1) fun u' ⟨hu', hc', hz, h10⟩ =>
      ⟨⟨hu', h10.trans hu.2⟩, hc', hz⟩) (fun _ h => h) ⟨h, rfl⟩ hc

omit hp in
theorem wp_scal {c : Prog isa} {s : State} {Q : State → Prop}
    (hc : (instrs c).all (fun i => i.vecLevel == 0 && !Impl.Scrub.X86_64.writesVec i) = true) (h : WP isa c s Q) :
    WP isa c s fun s' => Q s' ∧ ∀ r l, s'.lane r l = s.lane r l := by
  obtain ⟨t, s', e, q⟩ := h
  have hc' := List.all_eq_true.mp hc
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc'
  have x := VG.X86_64.Residue.Exec.xmmKeep (fun i hi => (hc' i hi).2) e
  have y := VG.X86_64.Residue.Exec.vecKeep0 (fun i hi => (hc' i hi).1) e
  simp only [VG.X86_64.Residue.vk0, Prod.mk.injEq] at y
  exact ⟨t, s', e, q, fun r l => by unfold State.lane; rw [x]; simp only [y]⟩

omit hp in
theorem LAt.keep {m : Nat} {s s' : State} (h : LAt σ m s) (hm : s'.mem = s.mem) {rs : List Reg} (k : Keep rs s s')
    (hr : rs.all (fun r => vol.contains r && ![Reg.rsi, .rdi, .rbp, .r9].contains r) = true) : LAt σ m s' := by
  have hr' := List.all_eq_true.mp hr
  have hn : ∀ r ∈ [Reg.rsi, .rdi, .rbp, .r9], r ∉ rs := fun r h1 h2 => by
    have := hr' r h2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    rw [List.contains_iff_mem.mpr h1] at this; exact absurd this.2 (by decide)
  exact ⟨by rw [k.gpr (hn _ (by simp)), h.rsi], by rw [k.gpr (hn _ (by simp)), h.rdi], by rw [k.gpr (hn _ (by simp)), h.rbp],
    by rw [k.gpr (hn _ (by simp)), h.r9], by rw [hm]; exact h.stored, by rw [hm]; exact h.fr,
    (h.kp.trans k).mono fun r hr1 => by
      rcases List.mem_append.mp hr1 with h1 | h1
      · exact h1
      · have := hr' r h1; simp only [Bool.and_eq_true] at this; exact List.contains_iff_mem.mp this.1⟩

omit hp in
theorem cnt_ok {n : Nat} (hn : n < 2 ^ 32) (s : State) : WP isa (.block [.mov32 .rcx (.imm (BitVec.ofNat 32 n))]) s fun s' =>
    (s'.mem = s.mem ∧ s'.gpr .rcx = BitVec.ofNat 64 n) ∧ Keep [.rcx] s s' :=
  WP.keep [.rcx] (by
    xrun
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega_using [hn]) rfl

/-- `n` iterations, with their count. -/
theorem sca_ok {m n : Nat} (hn : 0 < n) (hm : m + n ≤ 280) {s : State} (h : LAt σ m s) :
    WP isa (.seq (.block [.mov32 .rcx (.imm (BitVec.ofNat 32 n))]) (.loop rnBody .ne)) s fun s' =>
      (LAt σ (m + n) s' ∧ s'.gpr .r10 = s.gpr .r10) ∧ ∀ r l, s'.lane r l = s.lane r l :=
  wp_scal (by rfl) (WP.seq (WP.mono (cnt_ok (by omega_using [hm]) s)
    fun s1 ⟨⟨hm1, hc⟩, k⟩ => WP.mono (sloop_ok hp hn hm (h.keep hm1 k (by decide)) hc) fun s2 ⟨h2, e2⟩ =>
      ⟨h2, by rw [e2, k.gpr (by decide)]⟩))

/-! ### Eight candidates at a time -/

/-- The 32 bytes `cand` loads. -/
abbrev Yb (s : State) : BitVec 256 := s.mem.readW (s.gpr .rsi) 256

omit hp in
theorem cand_ok {s : State} (hc : VP s) (hin : InRegions (s.rd ++ s.wr) (s.gpr .rsi) 32) :
    WP isa (.block cand) s fun s' => s'.zf = some (hit (Yb s)) ∧ (∀ l < 2, s'.lane .xmm0 l = candD (Yb s) l) ∧ VP s' ∧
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
  refine WP.mono (WP.keep [.rax] (Q := fun s' => s'.zf = some ((s7.gpr .rax).setWidth 32 &&& 0x88888888#32 == 0x88888888#32) ∧
      s'.mem = s7.mem ∧ ∀ r l, s'.lane r l = s7.lane r l) (by
      xrun
      refine ⟨?_, fun _ _ => rfl⟩
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, BitVec.sub_eq_iff_eq_add]
      simp) rfl) fun s8 ⟨⟨hz, hm, hl⟩, k8⟩ => ⟨?_, fun l h => ?_, c7.same hl, ?_, (k7.trans k8).mono (by simp)⟩
  · rw [hz, u7.gpr, State.ymm_eq, l5 1 (by decide), l5 0 (by decide)]; rfl
  · rw [hl, u7.lane, u5.other _ (by decide) l h, l4 l h]
  · rw [hm, u7.mem, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]

/-- The candidates of the bytes loaded. -/
theorem lat_cand {m : Nat} {s : State} (h : LAt σ m s) (hm : m + 8 ≤ 280) {k : Nat} (hk : k < 8) :
    candK (Yb s) k = candG (fun p => (X σ).getD (3 * m + p) 0) k := by
  have hb : ∀ i < 24, byteY (Yb s) i = (X σ).getD (3 * m + i) 0 := fun i hi => by
    rw [byteY, byte_readW _ _ (by omega_using [hi]), lat_byte hp h (by omega_using [hi, hm])]
  simp only [candK, candG]
  rw [hb _ (by omega_using [hk]), hb _ (by omega_using [hk]), hb _ (by omega_using [hk])]

/-- After `cand`, with all candidates less than `q`. -/
theorem all8_ok {m : Nat} {s s₁ : State} (hm : m ≤ 248) (h : LAt σ m s) (hh : hit (Yb s) = true)
    (h0 : ∀ l < 2, s₁.lane .xmm0 l = candD (Yb s) l) (hc : VP s₁) (hm₁ : s₁.mem = s.mem) (k₁ : Keep [.rax] s s₁) :
    WP isa (.block all8) s₁ fun s' => (LAt σ (m + 8) s' ∧ s'.gpr .r10 = s.gpr .r10) ∧ VP s' := by
  have hl := Nat.le_trans (Lt_le σ m (by omega_using [hm])) hm
  have hdi : (s₁.gpr .rdi).toNat = (Lt σ m).length := by
    rw [k₁.gpr (by decide), h.rdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hl])]
  have hlt : ∀ k < 8, candG (fun p => (X σ).getD (3 * m + p) 0) k < q := fun k hk => by
    rw [← lat_cand hp h (by omega_using [hm]) hk]; exact hit_lt hh hk
  have e8 := (Lt_steps σ m 8 (by omega_using [hm])).trans (stepsG_all (by show _ ≤ 256; omega_using [hl]) hlt 8 (by decide))
  refine wp_vst256 (a := coeffAddr (σ.gpr .rsi) (Lt σ m).length) ((ea_aJ s₁).trans (by
      rw [hdi, k₁.gpr (by decide), h.rbp]))
    ⟨_, by rw [k₁.2.2]; exact lat_wr hp h, Offset.contains_base _ (by omega_using [hl]) (by omega_using [hl])⟩
    fun s2 g2 l2 m2 r2 w2 => wp_addi' fun s3 u3 => wp_addi' fun s4 u4 => WP.block_nil ?_
  have st := stored_write8 h.stored (by omega_using [hl])
    (A := (List.range 8).map fun i => Fin.ofNat q (candG (fun p => (X σ).getD (3 * m + p) 0) i)) (by simp) (s₁.ymm .xmm0)
    fun i hi => by
      rw [State.ymm_eq, h0 1 (by decide), h0 0 (by decide), dword_lanes (fun l => candD (Yb s) l) hi,
        cand_dword _ (by omega_using [hi]) (by omega_using []), show 4 * (i / 4) + i % 4 = i by omega_using [], lat_cand hp h (by omega_using [hm]) hi]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some,
        Fin.val_ofNat]
      exact (Nat.mod_eq_of_lt (hlt i hi)).symm
  have g4 : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rax → s4.gpr r = s.gpr r := fun r h1 h2 h3 => by
    rw [u4.other r h2, u3.other r h1, g2, k₁.gpr (by simpa using h3)]
  have m4 : s4.mem = s.mem.writeW (coeffAddr (σ.gpr .rsi) (Lt σ m).length) (s₁.ymm .xmm0) := by rw [u4.mem, u3.mem, m2, hm₁]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, g4 _ (by decide) (by decide) (by decide)⟩, ((hc.same l2).same u3.lane).same u4.lane⟩
  · rw [u4.gpr, u3.other _ (by decide), g2, k₁.gpr (by decide), h.rsi, show BitVec.signExtend 64 (24 : BitVec 32) = BitVec.ofNat 64 24 by decide,
      Offset.add_add]
    exact congrArg (fun x => σ.gpr .rdi + BitVec.ofNat 64 x) (by omega_using [])
  · rw [u4.other _ (by decide), u3.gpr, g2, k₁.gpr (by decide), h.rdi, e8, List.length_append, List.length_map, List.length_range,
      show BitVec.signExtend 64 (8 : BitVec 32) = BitVec.ofNat 64 8 by decide, BitVec.ofNat_add]
  · rw [g4 _ (by decide) (by decide) (by decide), h.rbp]
  · rw [g4 _ (by decide) (by decide) (by decide), h.r9]
  · rw [m4, e8]; exact st
  · rw [m4]
    exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hl]) (by omega_using [hl]))
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · rw [g4 r (fun e => hr (by rw [e]; decide)) (fun e => hr (by rw [e]; decide)) (fun e => hr (by rw [e]; decide)), h.kp.gpr hr]
    · rw [u4.rd, u3.rd, r2, k₁.2.1, h.kp.2.1]
    · rw [u4.wr, u3.wr, w2, k₁.2.2, h.kp.2.2]

omit hp in
theorem sub10_ok (s : State) : WP isa (.block [.alu .sub .r10 (.imm 1)]) s fun s' => (s'.mem = s.mem ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧
    s'.zf = some (s.gpr .r10 - 1 == 0) ∧ ∀ x l, s'.lane x l = s.lane x l) ∧ Keep [.r10] s s' := by
  refine WP.keep _ ?_ (by decide)
  xrun
  exact fun _ _ => rfl

/-- After the test of group `t`. -/
structure Mid (σ : State) (t : Nat) (s₁ : State) : Prop where
  lat : LAt σ (8 * t) s₁
  vp : VP s₁
  r10 : s₁.gpr .r10 = BitVec.ofNat 64 (32 - t)
  ex : ∃ s, LAt σ (8 * t) s ∧ s₁.zf = some (hit (Yb s)) ∧ (∀ l < 2, s₁.lane .xmm0 l = candD (Yb s) l) ∧ s₁.mem = s.mem ∧ Keep [.rax] s s₁

/-- Before group `t`. -/
structure Grp (σ : State) (t : Nat) (s : State) : Prop where
  lat : LAt σ (8 * t) s
  vp : VP s
  r10 : s.gpr .r10 = BitVec.ofNat 64 (32 - t)

theorem mid_ok {t : Nat} (ht : t < 32) {s : State} (h : Grp σ t s) : WP isa (.block cand) s (Mid σ t) :=
  WP.mono (cand_ok h.vp (by simpa using lat_in hp h.lat (k := 0) (n := 32) (by omega_using [ht]))) fun s₁ ⟨hz, h0, hv, hm, k⟩ =>
    ⟨h.lat.keep hm k (by decide), hv, by rw [k.gpr (by decide), h.r10], s, h.lat, hz, h0, hm, k⟩

theorem ite_ok {t : Nat} (ht : t < 32) {s : State} (h : Mid σ t s) : WP isa (.ite .e (.block all8) sca8) s fun s' =>
    (LAt σ (8 * t + 8) s' ∧ VP s') ∧ s'.gpr .r10 = BitVec.ofNat 64 (32 - t) := by
  obtain ⟨u, hu, hz, h0, hm, k⟩ := h.ex
  refine WP.ite _ hz (fun hb => WP.mono (all8_ok hp (by omega_using [ht]) hu hb h0 h.vp hm k) fun s' ⟨⟨h1, h2⟩, h3⟩ =>
      ⟨⟨h1, h3⟩, by rw [h2, ← h.r10, k.gpr (by decide)]⟩)
    fun _ => WP.mono (sca_ok hp (n := 8) (by decide) (by omega_using [ht]) h.lat) fun s' ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h.vp.same h3⟩, by rw [h2, h.r10]⟩

theorem grp_ok {t : Nat} (ht : t < 32) {s : State} (h : Grp σ t s) : WP isa grp s fun s' => Grp σ (t + 1) s' ∧
    s'.zf = some (decide (t + 1 = 32)) := by
  refine WP.seq (WP.mono (mid_ok hp ht h) fun s₁ h₁ => WP.seq (WP.mono (ite_ok hp ht h₁) fun s₂ ⟨⟨h₂, v₂⟩, e₂⟩ =>
    WP.mono (sub10_ok s₂) fun s₃ ⟨⟨hm, h10, hz, hl⟩, k⟩ => ?_))
  have e := ofNat64_pred (k := 32 - t) (by omega_using [ht]) (by omega_using [])
  refine ⟨⟨h₂.keep hm k (by decide), v₂.same hl, by rw [h10, e₂, e]; rfl⟩, ?_⟩
  rw [hz, e₂, e, ofNat64_beq_zero (by omega_using [])]
  exact congrArg some (decide_eq_decide.mpr (by omega_using [ht]))

/-- The 32 groups. -/
theorem groups_ok {s : State} (h : Grp σ 0 s) : WP isa (.loop grp .ne) s (Grp σ 32) :=
  wp_countdown (N := 32) (cnt := .r10) (by decide) (by decide) (fun t u => Grp σ t u)
    (fun t ht u hu hc => WP.mono (grp_ok hp ht hu) fun u' ⟨hu', hz⟩ => ⟨hu', by
      rw [hu'.r10, hu.r10, ofNat64_pred (by omega_using [ht]) (by omega_using [])]; rfl, by
      rw [hz, hu.r10, ofNat64_pred (by omega_using [ht]) (by omega_using []), ofNat64_beq_zero (by omega_using [])]
      exact congrArg some (decide_eq_decide.mpr (by omega_using [ht]))⟩) (fun _ h => h) h h.r10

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
theorem setup_ok (σ : State) : WP isa (.block (([.mov .r9 (.reg .rbp), .mov .rbp (.reg .rsi), .mov .rsi (.reg .rdi), .mov32 .rdi (.imm 0),
    .mov32 .r10 (.imm 32)] : List Instr) ++ cst)) σ (Grp σ 0) := by
  rw [WP.block_append_iff]
  refine WP.mono (WP.keep [.r9, .rbp, .rsi, .rdi, .r10] (Q := fun s => s.mem = σ.mem ∧ s.gpr .r9 = σ.gpr .rbp ∧ s.gpr .rbp = σ.gpr .rsi ∧
      s.gpr .rsi = σ.gpr .rdi ∧ s.gpr .rdi = 0 ∧ s.gpr .r10 = 32) (by xrun) rfl) fun s ⟨⟨hm, h9, hb, hs, hd, h10⟩, k⟩ =>
    WP.mono (cst_ok s) fun s' ⟨hv, hm', k'⟩ => ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, (k.trans k').mono (by simp)⟩, hv, ?_⟩
  · rw [k'.gpr (by decide), hs]; exact (BitVec.add_zero _).symm
  · rw [k'.gpr (by decide), hd]; rfl
  · rw [k'.gpr (by decide), hb]
  · rw [k'.gpr (by decide), h9]
  · exact stored_nil _ _
  · rw [hm', hm]; exact Frame.refl _ _
  · rw [k'.gpr (by decide), h10]; rfl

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

/-- After the comparison of the number of coefficients with 256. -/
structure Cmp (σ : State) (s : State) : Prop where
  lat : LAt σ 256 s
  zf : s.zf = some (decide ((Lt σ 256).length = 256))

omit hp in
theorem cmp_ok {s : State} (h : Grp σ 32 s) : WP isa (.block [.alu .cmp .rdi (.imm 256)]) s (Cmp σ) := by
  refine WP.mono (Q := fun s' : State => s'.mem = s.mem ∧ s'.zf = some (s.gpr .rdi - 256 == 0) ∧ s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr) (by xrun; rfl)
    fun s' ⟨hm, hz, hg, hr, hw⟩ => ⟨h.lat.keep hm (rs := []) ⟨fun r _ => by rw [hg], hr, hw⟩ (by decide), ?_⟩
  rw [hz, h.lat.rdi]
  refine congrArg some ?_
  exact sub256 (Lt_length_le σ 256)

/-- All candidates, or enough of them. -/
structure Fin' (σ : State) (s : State) : Prop where
  len : s.gpr .rdi = BitVec.ofNat 64 (rnFold [] (X σ)).length
  r9 : s.gpr .r9 = σ.gpr .rbp
  stored : Stored s.mem (σ.gpr .rsi) (rnFold [] (X σ))
  fr : Frame [pR (σ.gpr .rsi)] σ.mem s.mem
  kp : Keep vol σ s

omit hp in
theorem full_eq (h : (Lt σ 256).length = 256) : rnFold [] (X σ) = Lt σ 256 := by
  have e := rnFold_append [] ((X σ).take (3 * 256)) ((X σ).drop (3 * 256)) (by rw [List.length_take, X_length]; decide)
  rw [List.take_append_drop] at e
  rw [e, rnFold_full h]

theorem rest_ok {s : State} (h : Cmp σ s) :
    WP isa (.ite .e (.block []) (.seq (.block [.mov32 .rcx (.imm 24)]) (.loop rnBody .ne))) s (Fin' σ) := by
  refine WP.ite _ h.zf (fun hb => WP.block_nil ?_) fun _ => WP.mono (sca_ok hp (n := 24) (by decide) (by decide) h.lat) fun s' ⟨⟨h', _⟩, _⟩ => ?_
  · have e := full_eq (of_decide_eq_true hb)
    exact ⟨by rw [e]; exact h.lat.rdi, h.lat.r9, by rw [e]; exact h.lat.stored, h.lat.fr, h.lat.kp⟩
  · have e : Lt σ (256 + 24) = rnFold [] (X σ) := by
      simp only [Lt]; rw [List.take_of_length_le (by rw [X_length])]
    exact ⟨by rw [← e]; exact h'.rdi, h'.r9, by rw [← e]; exact h'.stored, h'.fr, h'.kp⟩

omit hp in
theorem ret_ok {s : State} (h : Fin' σ s) :
    WP isa (.block [.mov .rax (.reg .rdi), .shift .shr .rax 8, .mov .rbp (.reg .r9), .vop .vzeroupper]) s fun s' =>
      parK.post σ s' ∧ Keep (vol.filter (· ≠ .rbp)) σ s' ∧ Frame [pR (σ.gpr .rsi)] σ.mem s'.mem := by
  have hv : ∀ t : State, WP isa (.block [.vop .vzeroupper]) t fun s' => s'.mem = t.mem ∧ Keep [] t s' := fun t =>
    WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ⟨rfl, fun _ _ => rfl, rfl, rfl⟩⟩
  rw [show ([.mov .rax (.reg .rdi), .shift .shr .rax 8, .mov .rbp (.reg .r9), .vop .vzeroupper] : List Instr) =
    [.mov .rax (.reg .rdi), .shift .shr .rax 8, .mov .rbp (.reg .r9)] ++ [.vop .vzeroupper] from rfl, WP.block_append_iff]
  refine WP.mono (WP.keep [.rax, .rbp] (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .rax = s.gpr .rdi >>> 8 ∧ s'.gpr .rbp = s.gpr .r9)
    (by xrun) (by decide)) fun t ⟨⟨hm', ha', hb'⟩, k'⟩ => WP.mono (hv t) fun s' ⟨hm₁, k₁⟩ => ?_
  have hm : s'.mem = s.mem := hm₁.trans hm'
  have ha : s'.gpr .rax = s.gpr .rdi >>> 8 := by rw [k₁.gpr (by decide), ha']
  have hb : s'.gpr .rbp = s.gpr .r9 := by rw [k₁.gpr (by decide), hb']
  have k : Keep [.rax, .rbp] s s' := (k'.trans k₁).mono (by simp)
  refine ⟨⟨?_, by rw [hm]; exact h.stored⟩, ⟨fun r hr => ?_, k.2.1.trans h.kp.2.1, k.2.2.trans h.kp.2.2⟩, by rw [hm]; exact h.fr⟩
  · have hl : (rnFold [] (X σ)).length ≤ 256 := rnFold_length_le (by simp) _
    rw [ha, h.len, shr8 hl]; rfl
  · by_cases e : r = .rbp
    · rw [e, hb, h.r9]
    · have hr' : r ∉ vol := fun hv => hr (List.mem_filter.mpr ⟨hv, by simpa using e⟩)
      rw [k.gpr (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨fun h' => hr' (by rw [h']; decide), e⟩), h.kp.gpr hr']

theorem parse_ok : WP isa parse σ fun s' =>
    parK.post σ s' ∧ Keep (vol.filter (· ≠ .rbp)) σ s' ∧ Frame [pR (σ.gpr .rsi)] σ.mem s'.mem :=
  WP.seq (WP.mono (setup_ok σ) fun _ h₀ => WP.seq (WP.mono (groups_ok hp h₀) fun _ h₁ =>
    WP.seq (WP.mono (cmp_ok h₁) fun _ h₂ => WP.seq (WP.mono (rest_ok hp h₂) fun _ h₃ => ret_ok h₃))))

end

theorem correct (σ : State) (hp : parK.pre σ) :
    ∃ t s', Exec isa parse σ t s' ∧ abiPreserved σ s' ∧ parK.post σ s' := by
  obtain ⟨t, s', he, h, hk, hf⟩ := parse_ok hp
  exact ⟨t, s', he, abiPreserved_of_exec (by lit_decide) he (gprPreserved_of hk (by decide) hf (by simpa using hp.2.2.2)), h⟩

/-! ## Constant time -/

open RejNttCT (BRel BPre body_ct)

/-- Two runs, each in `I` from its entry state. -/
abbrev RR (I : State → State → Prop) := Rel2 parK.pre parK.pub I

theorem pub_X {σ₁ σ₂ : State} (h : parK.pub σ₁ σ₂) : X σ₁ = X σ₂ := h.2.2.2
theorem pub_Lt {σ₁ σ₂ : State} (h : parK.pub σ₁ σ₂) (m : Nat) : Lt σ₁ m = Lt σ₂ m := by simp only [Lt, pub_X h]

theorem bpre {σ : State} (hp : parK.pre σ) {m : Nat} (hm : m < 280) {s : State} (h : LAt σ m s) : BPre s (σ.gpr .rsi) (Lt σ m) :=
  ⟨h.rbp, h.rdi, Lt_length_le σ m, .of_mem (lat_wr hp h), h.stored, by simpa using lat_in hp h (k := 0) (n := 1) (by omega_using [hm]),
    lat_in hp h (by omega_using [hm]), lat_in hp h (by omega_using [hm])⟩

theorem brel {m : Nat} {v : BitVec 64} (hm : m < 280) (s₁ s₂ : State) (h : RR (fun σ s => LAt σ m s ∧ s.gpr .rcx = v) s₁ s₂) : BRel s₁ s₂ := by
  obtain ⟨σ₁, σ₂, p₁, p₂, hq, ⟨l₁, c₁⟩, l₂, c₂⟩ := h
  refine ⟨σ₁.gpr .rsi, Lt σ₁ m, bpre p₁ hm l₁, by rw [hq.2.1, pub_Lt hq]; exact bpre p₂ hm l₂, by rw [l₁.rsi, l₂.rsi, hq.1],
    by rw [c₁, c₂], fun k hk => ?_⟩
  rw [lat_byte p₁ l₁ (by omega_using [hm, hk]), lat_byte p₂ l₂ (by omega_using [hm, hk]), pub_X hq]

/-- The scalar loop. -/
theorem sloop_ct {m n : Nat} (hm : m + n ≤ 280) (hn : 0 < n) :
    RelCT isa (RR fun σ s => LAt σ m s ∧ s.gpr .rcx = BitVec.ofNat 64 n) (.loop rnBody .ne) fun _ _ => True := by
  refine RelCT.mono (RelCT.loop (M := isa) (Q := fun _ _ => True) (fun k x y => (0 < k ∧ k ≤ n) ∧
    RR (fun σ s => LAt σ (m + (n - k)) s ∧ s.gpr .rcx = BitVec.ofNat 64 k) x y) (fun k => ?_) n)
    (fun x y h => ⟨⟨hn, Nat.le_refl n⟩, by rw [Nat.sub_self]; exact h⟩) fun _ _ h => h
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨⟨h0, hk⟩, hr⟩ e₁ e₂
  obtain ⟨ht, σ₁, σ₂, p₁, p₂, hq, ⟨⟨l₁, c₁⟩, z₁⟩, ⟨l₂, c₂⟩, z₂⟩ := relInv (Pre := parK.pre) (Pub := parK.pub)
    (I' := fun σ s => (LAt σ (m + (n - k) + 1) s ∧ s.gpr .rcx = BitVec.ofNat 64 (k - 1)) ∧ s.zf = some (decide (k - 1 = 0)))
    (fun σ s hp h => WP.mono (lat_step hp (by omega_using [hm, h0, hk]) h.1) fun s' ⟨h1, h2, h3, _⟩ => by
      rw [h.2, ofNat64_pred h0 (by omega_using [hm, hk])] at h2 h3
      rw [ofNat64_beq_zero (by omega_using [hm, hk])] at h3
      exact ⟨⟨h1, h2⟩, h3⟩)
    (RelCT.mono body_ct (brel (by omega_using [hm, h0, hk])) fun _ _ _ => trivial) _ _ _ _ _ _ hr e₁ e₂
  refine ⟨ht, by show s₁'.zf.map _ = s₂'.zf.map _; rw [z₁, z₂], fun _ => trivial, fun hc => ?_⟩
  have h1 : k - 1 ≠ 0 := by
    have : s₁'.zf.map (!·) = some true := hc
    rw [z₁] at this; simpa using this
  refine ⟨k - 1, by omega_using [h0], ⟨by omega_using [h1], by omega_using [hk]⟩, σ₁, σ₂, p₁, p₂, hq, ?_⟩
  rw [show m + (n - (k - 1)) = m + (n - k) + 1 by omega_using [h0, hk]]
  exact ⟨⟨l₁, c₁⟩, l₂, c₂⟩

/-- The scalar loop and its count. -/
theorem sca_ct {m n : Nat} (hm : m + n ≤ 280) (hn : 0 < n) {h : VG.Taint.Hint X86_64.Taint.T}
    (hc : (taint.check (X86_64.Taint.ofRegs []) (.block [.mov32 .rcx (.imm (BitVec.ofNat 32 n))]) h).isSome = true) :
    RelCT isa (RR fun σ s => LAt σ m s) (.seq (.block [.mov32 .rcx (.imm (BitVec.ofNat 32 n))]) (.loop rnBody .ne)) fun _ _ => True :=
  RelCT.seq (relInv (I' := fun σ s => LAt σ m s ∧ s.gpr .rcx = BitVec.ofNat 64 n)
    (fun σ s _ h => WP.mono (cnt_ok (by omega_using [hm]) s) fun s' ⟨⟨hm1, hc⟩, k⟩ => ⟨h.keep hm1 k (by decide), hc⟩)
    (taintRel [] nil_regs hc)) (sloop_ct hm hn)

theorem Yb_eq {σ₁ σ₂ : State} (p₁ : parK.pre σ₁) (p₂ : parK.pre σ₂) (hq : parK.pub σ₁ σ₂) {t : Nat} (ht : t < 32) {s₁ s₂ : State}
    (l₁ : LAt σ₁ (8 * t) s₁) (l₂ : LAt σ₂ (8 * t) s₂) : Yb s₁ = Yb s₂ := by
  have e : s₁.gpr .rsi = s₂.gpr .rsi := by rw [l₁.rsi, l₂.rsi, hq.1]
  unfold Yb
  rw [← e]
  refine Mem.readW_congr fun i hi => ?_
  rw [lat_byte p₁ l₁ (by omega_using [ht, hi]), e, lat_byte p₂ l₂ (by omega_using [ht, hi]), pub_X hq]

/-- A group. -/
theorem grp_ct {t : Nat} (ht : t < 32) : RelCT isa (RR fun σ => Grp σ t) grp
    (RR fun σ s => Grp σ (t + 1) s ∧ s.zf = some (decide (t + 1 = 32))) := by
  refine relInv (fun σ s hp h => grp_ok hp ht h) (RelCT.seq (relInv (I' := fun σ => Mid σ t) (fun σ s hp h => mid_ok hp ht h)
    (taintRel [.rsi] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => by
      rw [List.mem_singleton.mp hr, h₁.lat.rsi, h₂.lat.rsi, hq.1]) (by taint_decide))) (RelCT.seq (R := fun _ _ => True) (RelCT.ite ?_ ?_ ?_)
    (taintRel [] nil_regs (by taint_decide))))
  · intro x y ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩
    obtain ⟨u₁, l₁, z₁, _⟩ := h₁.ex
    obtain ⟨u₂, l₂, z₂, _⟩ := h₂.ex
    show x.zf = y.zf
    rw [z₁, z₂, Yb_eq p₁ p₂ hq ht l₁ l₂]
  · refine taintRel [.rbp, .rdi, .rsi] (fun x y ⟨⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩, _⟩ r hr => ?_) (by taint_decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [h₁.lat.rbp, h₂.lat.rbp, hq.2.1]
    · rw [h₁.lat.rdi, h₂.lat.rdi, pub_Lt hq]
    · rw [h₁.lat.rsi, h₂.lat.rsi, hq.1]
  · exact RelCT.mono (sca_ct (m := 8 * t) (n := 8) (by omega_using [ht]) (by decide) (by taint_decide))
      (fun x y ⟨⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩, _⟩ => ⟨σ₁, σ₂, p₁, p₂, hq, h₁.lat, h₂.lat⟩) fun _ _ h => h

theorem groups_ct : RelCT isa (RR fun σ => Grp σ 0) (.loop grp .ne) (RR fun σ => Grp σ 32) := by
  refine relInv (fun σ s hp h => groups_ok hp h) (RelCT.mono (RelCT.loop (M := isa) (Q := fun _ _ => True) (fun k x y => (0 < k ∧ k ≤ 32) ∧
    RR (fun σ => Grp σ (32 - k)) x y) (fun k => ?_) 32) (fun x y h => ⟨by decide, h⟩) fun _ _ h => h)
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨⟨h0, hk⟩, hr⟩ e₁ e₂
  obtain ⟨ht, σ₁, σ₂, p₁, p₂, hq, ⟨l₁, z₁⟩, l₂, z₂⟩ := grp_ct (t := 32 - k) (by omega_using [h0, hk]) _ _ _ _ _ _ hr e₁ e₂
  refine ⟨ht, by show s₁'.zf.map _ = s₂'.zf.map _; rw [z₁, z₂], fun _ => trivial, fun hc => ?_⟩
  have h1 : 32 - k + 1 ≠ 32 := by
    have : s₁'.zf.map (!·) = some true := hc
    rw [z₁] at this; simpa using this
  refine ⟨k - 1, by omega_using [h0], ⟨by omega_using [h1, h0], by omega_using [hk]⟩, σ₁, σ₂, p₁, p₂, hq, ?_⟩
  rw [show 32 - (k - 1) = 32 - k + 1 by omega_using [h0, hk]]
  exact ⟨l₁, l₂⟩

theorem ct : ConstantTime isa parK.pre parK.pub parse := by
  refine relStart (Q := fun _ _ => True) (RelCT.seq (relInv (I' := fun σ => Grp σ 0) (fun σ s _ h => by rw [h]; exact setup_ok σ)
    (taintRel [] nil_regs (by taint_decide))) (RelCT.seq groups_ct (RelCT.seq (relInv (I' := Cmp) (fun _ _ _ h => cmp_ok h)
      (taintRel [] nil_regs (by taint_decide))) (RelCT.seq (R := fun _ _ => True) (RelCT.ite ?_ (taintRel [] nil_regs (by taint_decide)) ?_)
        (taintRel [] nil_regs (by taint_decide))))))
  · intro x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩
    show x.zf = y.zf
    rw [h₁.zf, h₂.zf, pub_Lt hq]
  · exact RelCT.mono (sca_ct (m := 256) (n := 24) (by decide) (by decide) (by taint_decide))
      (fun x y ⟨⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩, _⟩ => ⟨σ₁, σ₂, p₁, p₂, hq, h₁.lat, h₂.lat⟩) fun _ _ h => h

end VG.Proof.MlDsa.X86_64.Sample.Parse
