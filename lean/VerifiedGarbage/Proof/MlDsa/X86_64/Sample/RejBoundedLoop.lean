module

import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttLoop
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.RejBounded
public import VerifiedGarbage.Proof.MlDsa.Sample.RejBounded
import VerifiedGarbage.Proof.MlKem.X86_64.Bytes
public import VerifiedGarbage.Proof.MlKem.X86_64.VLay
import VerifiedGarbage.Proof.MlKem.X86_64.VPack
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Offset

/-!
# ML-DSA on x86-64: the half-bytes of `vg_mldsa_rej_bounded_poly`

The code keeps the half-bytes that `CoeffFromHalfByte` accepts (`acc`), and
then makes coefficients of the first 256 (`coefs`), which are those that the
loop of `RejBoundedPoly` samples (`coefs_acc`). It adds one half-byte to the
list in memory (`Wds`) without a branch (`rbNib_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sample

open VG VG.X86_64
open VG.Proof.MlKem.X86_64
open VG.Impl.MlDsa.X86_64.Sample
open VG.Proof.MlDsa.Sample
open VG.Impl.MlKem.X86_64 (xb xmov)
open VG.Spec.MlDsa (Zq q ofInt coeffFromHalfByte halfByteOk n)

/-! ## The accepted half-bytes -/

/-- The half-bytes `CoeffFromHalfByte` accepts: those less than this. -/
def rbB (η : Nat) : Nat := if η = 2 then 15 else 9

/-- The coefficient of an accepted half-byte. -/
def rbC (η b : Nat) : Int := if η = 2 then 2 - (b % 5 : Nat) else 4 - b

theorem coeffFromHalfByte_eq {η : Nat} (hη : η = 2 ∨ η = 4) (b : Nat) :
    coeffFromHalfByte η b = if b < rbB η then some (rbC η b) else none := by
  rcases hη with rfl | rfl <;> simp [coeffFromHalfByte, rbB, rbC]

theorem rbBound_toNat {η : Nat} (hη : η = 2 ∨ η = 4) : (rbBound η).toNat = rbB η := by
  rcases hη with rfl | rfl <;> rfl

theorem rbB_le (η : Nat) : rbB η ≤ 15 := by unfold rbB; split <;> decide

theorem hbTry_eq {η : Nat} (hη : η = 2 ∨ η = 4) (L : List Zq) (b : Nat) :
    hbTry η L b = if b < rbB η then L ++ [ofInt (rbC η b)] else L := by
  unfold hbTry
  rw [coeffFromHalfByte_eq hη]
  by_cases h : b < rbB η <;> simp [h]

theorem halfByteOk_eq {η : Nat} (hη : η = 2 ∨ η = 4) (b : Nat) :
    halfByteOk η b = if b < rbB η then 1 else 0 := by
  unfold halfByteOk
  rw [coeffFromHalfByte_eq hη]
  by_cases h : b < rbB η <;> simp [h]

/-- The half-byte `b` at the end of the list, if it is accepted. -/
def hbA (η : Nat) (A : List Nat) (b : Nat) : List Nat := if b < rbB η then A ++ [b] else A

/-- The two half-bytes of the byte `z`. -/
def stA (η : Nat) (A : List Nat) (z : Byte) : List Nat := hbA η (hbA η A (z.toNat % 16)) (z.toNat / 16)

/-- The accepted half-bytes of the bytes `L`. -/
def acc (η : Nat) (L : List Byte) : List Nat := L.foldl (stA η) []

/-- The coefficients of the first 256 half-bytes of `A`. -/
def coefs (η : Nat) (A : List Nat) : List Zq := (A.take 256).map fun b => ofInt (rbC η b)

theorem acc_snoc (η : Nat) (L : List Byte) (z : Byte) : acc η (L ++ [z]) = stA η (acc η L) z := by
  simp only [acc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem coefs_length (η : Nat) (A : List Nat) : (coefs η A).length = min 256 A.length := by
  simp only [coefs, List.length_map, List.length_take]

theorem coefs_hb {η : Nat} (hη : η = 2 ∨ η = 4) (A : List Nat) (b : Nat) :
    coefs η (hbA η A b) = if (coefs η A).length < 256 then hbTry η (coefs η A) b else coefs η A := by
  rw [coefs_length, hbTry_eq hη, hbA]
  by_cases hb : b < rbB η
  · rw [ifp hb, ifp hb]
    by_cases h : A.length < 256
    · rw [ifp (show min 256 A.length < 256 by omega_using [h])]
      simp only [coefs]
      rw [List.take_of_length_le (by simp only [List.length_append, List.length_cons, List.length_nil]; omega_using [h]),
        List.take_of_length_le (by omega_using [h]), List.map_append]
      rfl
    · rw [ifn (show ¬ min 256 A.length < 256 by omega_using [h])]
      simp only [coefs]
      rw [List.take_append_of_le_length (by omega_using [h])]
  · rw [ifn hb, ifn hb, ite_self]

theorem coefs_st {η : Nat} (hη : η = 2 ∨ η = 4) (A : List Nat) (z : Byte) :
    coefs η (stA η A z) = rbStep η (coefs η A) z := by
  rw [stA, coefs_hb hη, coefs_hb hη, rbStep]
  by_cases h : (coefs η A).length < 256
  · rw [ifp h, ifp (show (coefs η A).length < n from h)]
  · rw [ifn h, ifn h, ifn (show ¬ (coefs η A).length < n from h)]

theorem coefs_fold {η : Nat} (hη : η = 2 ∨ η = 4) : ∀ (L : List Byte) (A : List Nat),
    coefs η (L.foldl (stA η) A) = rbFold η (coefs η A) L
  | [], _ => rfl
  | z :: L, A => by rw [List.foldl_cons, coefs_fold hη L, coefs_st hη, rbFold]

/-- The coefficients are those of `RejBoundedPoly`'s loop. -/
theorem coefs_acc {η : Nat} (hη : η = 2 ∨ η = 4) (L : List Byte) : coefs η (acc η L) = rbFold η [] L :=
  coefs_fold hη L []

theorem hbA_length {η : Nat} (hη : η = 2 ∨ η = 4) (A : List Nat) (b : Nat) :
    (hbA η A b).length = A.length + halfByteOk η b := by
  rw [hbA, halfByteOk_eq hη]
  split
  · rw [List.length_append]; rfl
  · rfl

theorem hbA_length_le (η : Nat) (A : List Nat) (b : Nat) : (hbA η A b).length ≤ A.length + 1 := by
  rw [hbA]
  split
  · exact Nat.le_of_eq List.length_append
  · exact Nat.le_succ _

theorem stA_length_le (η : Nat) (A : List Nat) (z : Byte) : (stA η A z).length ≤ A.length + 2 :=
  Nat.le_trans (hbA_length_le _ _ _) (Nat.add_le_add_right (hbA_length_le _ _ _) 1)

/-- The number of half-bytes accepted from bytes accepted alike. -/
theorem foldl_length_congr {η : Nat} (hη : η = 2 ∨ η = 4) : ∀ {A₁ A₂ : List Nat} {L₁ L₂ : List Byte},
    A₁.length = A₂.length → L₁.map (hbOks η) = L₂.map (hbOks η) →
      (L₁.foldl (stA η) A₁).length = (L₂.foldl (stA η) A₂).length
  | _, _, [], [], ha, _ => ha
  | _, _, z₁ :: L₁, z₂ :: L₂, ha, h => by
    simp only [List.map_cons, List.cons.injEq, hbOks, Prod.mk.injEq] at h
    rw [List.foldl_cons, List.foldl_cons]
    exact foldl_length_congr hη (by rw [stA, stA, hbA_length hη, hbA_length hη, hbA_length hη, hbA_length hη,
      ha, h.1.1, h.1.2]) h.2
  | _, _, [], _ :: _, _, h | _, _, _ :: _, [], _, h => by simp at h

theorem hbA_lt {η : Nat} {A : List Nat} (h : ∀ b ∈ A, b < rbB η) (b : Nat) : ∀ c ∈ hbA η A b, c < rbB η := by
  rw [hbA]
  split
  · rename_i hb
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h c hc
    · rw [List.mem_singleton.mp hc]; exact hb
  · exact h

theorem foldl_lt {η : Nat} : ∀ (L : List Byte) {A : List Nat}, (∀ b ∈ A, b < rbB η) →
    ∀ c ∈ L.foldl (stA η) A, c < rbB η
  | [], _, h => h
  | _ :: L, _, h => foldl_lt L (hbA_lt (hbA_lt h _) _)

theorem acc_lt (η : Nat) (L : List Byte) : ∀ c ∈ acc η L, c < rbB η := foldl_lt L fun _ h => absurd h List.not_mem_nil

/-! ## The list in memory -/

/-- The half-bytes `A` in the words at `p`. -/
def Wds (m : Mem) (p : Addr) (A : List Nat) : Prop :=
  ∀ i < A.length, m.readW (p + BitVec.ofNat 64 (2 * i)) 16 = BitVec.ofNat 16 (A.getD i 0)

theorem wds_nil (m : Mem) (p : Addr) : Wds m p [] := fun _ h => absurd h (Nat.not_lt_zero _)

/-- The list is unchanged by writes apart from it. -/
theorem Wds.frame {m m' : Mem} {p : Addr} {A : List Nat} (h : Wds m p A) {rs : List Region} (hf : Frame rs m m')
    {L : Nat} (hd : ∀ r ∈ rs, (⟨p, L⟩ : Region).Disjoint r) (hA : 2 * A.length ≤ L) (hL : L ≤ 2 ^ 32) : Wds m' p A := fun i hi => by
  rw [hf.readW (Offset.contains_base p (by omega_using [hA, hi]) (by omega_using [hA, hi, hL])) hd (by decide)]
  exact h i hi

/-- The half-byte `b` at the end of the list. -/
theorem wds_hb {η : Nat} {m : Mem} {p : Addr} {A : List Nat} (h : Wds m p A) (hA : A.length < 1024) (b : Nat) :
    Wds (m.writeW (p + BitVec.ofNat 64 (2 * A.length)) (BitVec.ofNat 16 b)) p (hbA η A b) := by
  have old : ∀ i < A.length, (m.writeW (p + BitVec.ofNat 64 (2 * A.length)) (BitVec.ofNat 16 b)).readW
      (p + BitVec.ofNat 64 (2 * i)) 16 = BitVec.ofNat 16 (A.getD i 0) := fun i hi => by
    rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [hi]) (by omega_using [hi, hA]) (by omega_using [hA])) (by decide)]
    exact h i hi
  rw [hbA]
  split
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hi' : i < A.length
    · rw [old i hi', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
    · obtain rfl : i = A.length := by omega_using [hi, hi']
      rw [List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some]
      exact Mem.readW_writeW_self _ _ 2 _ (by decide)
  · exact old

/-- The end of the list. -/
theorem ea_nib (s : State) {p : Addr} {k : Nat} (h9 : s.gpr .r9 = p) (hdi : s.gpr .rdi = BitVec.ofNat 64 k) :
    s.ea { base := .r9, index := some .rdi, scale := 2 } = p + BitVec.ofNat 64 (2 * k) := by
  simp only [State.ea, h9, hdi]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega_using []

/-- The half-byte `b` in `r`, to the end of the list. -/
theorem rbNib_ok {η : Nat} (hη : η = 2 ∨ η = 4) {r : Reg} (hr : r = .rax ∨ r = .rdx) (s : State) {p : Addr}
    {A : List Nat} (h9 : s.gpr .r9 = p) (hdi : s.gpr .rdi = BitVec.ofNat 64 A.length) {b : Nat} (hb : b < 16)
    (hv : s.gpr r = BitVec.ofNat 64 b) (hw : InRegions s.wr (p + BitVec.ofNat 64 (2 * A.length)) 2) :
    WP isa (.block (rbNib η r)) s fun s' =>
      (s'.gpr .rdi = BitVec.ofNat 64 (hbA η A b).length ∧
        s'.mem = s.mem.writeW (p + BitVec.ofNat 64 (2 * A.length)) (BitVec.ofNat 16 b)) ∧ Keep [.rdi, r] s s' := by
  have ha := ea_nib s h9 hdi
  have e16 : (s.gpr r).setWidth 16 = BitVec.ofNat 16 b := by
    rw [hv]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega_using [hb]
  have e32 : ((s.gpr r).setWidth 32).toNat = b := by
    rw [hv]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega_using [hb]
  refine WP.keep _ ?_ (by rcases hη with rfl | rfl <;> rcases hr with rfl | rfl <;> exact Proof.MlKem.X86_64.writesOnly_of (by decide))
  have hrd : r ≠ .rdi := by rcases hr with rfl | rfl <;> decide
  unfold rbNib
  xrun [ha, hw, State.store16, e16, hdi, hrd, rbBound_toNat hη, e32]
  rw [hbA]
  by_cases h : b < rbB η
  · rw [ifp h, decide_eq_true h, List.length_append, BitVec.ofNat_add]
    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from rfl, BitVec.add_zero]
    rfl
  · rw [ifn h, decide_eq_false h]
    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from rfl, BitVec.add_zero]
    exact BitVec.add_zero _

/-- The half-bytes of the byte `k` of the iteration. -/
theorem rbLoad_ok (k : Nat) (s : State) (h : InRegions (s.rd ++ s.wr) (s.gpr .rsi + BitVec.ofNat 64 k) 1) :
    WP isa (.block (rbLoad k)) s fun s' =>
      (s'.gpr .rdx = BitVec.ofNat 64 ((s.mem (s.gpr .rsi + BitVec.ofNat 64 k)).toNat % 16) ∧
        s'.gpr .rax = BitVec.ofNat 64 ((s.mem (s.gpr .rsi + BitVec.ofNat 64 k)).toNat / 16) ∧ s'.mem = s.mem) ∧
      Keep [.rax, .rdx] s s' := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by rfl))
  unfold rbLoad
  xrun [h]
  generalize s.mem (s.gpr .rsi + BitVec.ofNat 64 k) = z
  have hz := z.isLt
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, show (15 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega_using [hz]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega_using [hz]

/-- The end of an iteration of `u` bytes. -/
theorem rbEnd_ok {u c a : Nat} (hu : u < 2 ^ 31) (hc : u ≤ c) (hc' : c < 2 ^ 32) (ha : a < 2 ^ 32) (s : State)
    (hdi : s.gpr .rdi = BitVec.ofNat 64 a) (hcx : s.gpr .rcx = BitVec.ofNat 64 c) :
    WP isa (.block (rbEnd u)) s fun s' => (s'.gpr .rcx = BitVec.ofNat 64 (c - u) ∧
        s'.gpr .rdi = s.gpr .rdi ∧ s'.mem = s.mem ∧ s'.zf = some (decide (256 ≤ a ∨ c = u)) ∧
        (∀ x l, s'.lane x l = s.lane x l) ∧ s'.syms = s.syms) ∧ Keep [.rcx, .rdi, .rax] s s' := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by rfl))
  unfold rbEnd
  xrun [hdi, hcx, sx_ofNat hu]
  have e : BitVec.ofNat 64 c - BitVec.ofNat 64 u = BitVec.ofNat 64 (c - u) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega_using [hc, hc']
  refine ⟨e, ?_, fun _ _ => rfl, rfl⟩
  rw [e, show (BitVec.signExtend 64 (256 : BitVec 32)).toNat = 256 from rfl, ofNat64_toNat (by omega_using [ha])]
  by_cases h : a < 256
  · rw [decide_eq_true h, show (0#64 - BitVec.setWidth 64 (BitVec.ofBool true)) = BitVec.allOnes 64 from rfl,
      BitVec.allOnes_and, ofNat64_beq_zero (by omega_using [hc'])]
    exact decide_eq_decide.mpr (by omega_using [h, hc])
  · rw [decide_eq_false h, show (0#64 - BitVec.setWidth 64 (BitVec.ofBool false)) = 0#64 from rfl, BitVec.zero_and,
      decide_eq_true (Or.inl (Nat.le_of_not_lt h))]
    rfl

theorem rbStepEnd_ok {u c a : Nat} (hu : u < 2 ^ 31) (hc : u ≤ c) (hc' : c < 2 ^ 32) (ha : a < 2 ^ 32) (s : State)
    (hdi : s.gpr .rdi = BitVec.ofNat 64 a) (hcx : s.gpr .rcx = BitVec.ofNat 64 c) :
    WP isa (.block (rbStepEnd u)) s fun s' =>
      (s'.gpr .rsi = s.gpr .rsi + BitVec.ofNat 64 u ∧ s'.gpr .rcx = BitVec.ofNat 64 (c - u) ∧
        s'.gpr .rdi = s.gpr .rdi ∧ s'.mem = s.mem ∧ s'.zf = some (decide (256 ≤ a ∨ c = u))) ∧
      Keep [.rsi, .rcx, .rdi, .rax] s s' := by
  rw [show rbStepEnd u = ([.alu .add .rsi (.imm (BitVec.ofNat 32 u))] : List Instr) ++ rbEnd u from rfl, WP.block_append_iff]
  refine WP.mono (WP.keep [.rsi] (Q := fun s' => s'.gpr .rsi = s.gpr .rsi + BitVec.ofNat 64 u ∧ s'.mem = s.mem)
    (by xrun [sx_ofNat hu]) (Proof.MlKem.X86_64.writesOnly_of (by rfl))) fun s1 ⟨⟨hsi, hm⟩, k1⟩ => ?_
  refine WP.mono (rbEnd_ok hu hc hc' ha s1 ((k1.gpr (by decide)).trans hdi) ((k1.gpr (by decide)).trans hcx))
    fun s2 ⟨⟨hc2, hd2, hm2, hz, _⟩, k2⟩ => ⟨⟨(k2.gpr (by decide)).trans hsi, hc2, hd2.trans (k1.gpr (by decide)),
      hm2.trans hm, hz⟩, (k1.trans k2).mono (by decide)⟩

/-! ## The coefficients of the half-bytes -/

/-- `x - s`, if it is more than `g`. -/
def subW (g s x : BitVec 16) : BitVec 16 := x - ((if g.slt x then 0xFFFF#16 else 0#16) &&& s)

/-- `η` less the half-byte `x`, or less `x mod 5`. -/
def etaW (η : Nat) (x : BitVec 16) : BitVec 16 := BitVec.ofNat 16 η - if η = 2 then subW 4 5 (subW 9 10 x) else x

/-- What `rbExpandBody` makes of the half-byte `x`. -/
def outW (η : Nat) (x : BitVec 16) : BitVec 32 :=
  ((etaW η x).sshiftRight 15 &&& 0x007F#16) ++ (etaW η x + ((etaW η x).sshiftRight 15 &&& 0xE001#16))

theorem outW_eq {η : Nat} (hη : η = 2 ∨ η = 4) : ∀ b < rbB η, outW η (BitVec.ofNat 16 b) = zw (ofInt (rbC η b)) := by
  rcases hη with rfl | rfl <;> decide

/-- The constants of `rbExpand`. -/
structure ECs (η : Nat) (s : State) : Prop where
  c4 : ∀ i < 8, word (s.xmm .xmm4) i = BitVec.ofNat 16 η
  c5 : ∀ i < 8, word (s.xmm .xmm5) i = 0xE001#16
  c6 : ∀ i < 8, word (s.xmm .xmm6) i = 0x007F#16
  c7 : η = 2 → ∀ i < 8, word (s.xmm .xmm7) i = 9#16 ∧ word (s.xmm .xmm8) i = 10#16 ∧ word (s.xmm .xmm9) i = 4#16 ∧
    word (s.xmm .xmm10) i = 5#16

theorem word_pcmpgtw (a b : BitVec 128) {i : Nat} (hi : i < 8) :
    word (XBinOp.eval .pcmpgtw a b) i = if (word b i).slt (word a i) then 0xFFFF#16 else 0#16 := by
  simp only [XBinOp.eval]; exact word_ofWords _ hi

theorem ECs.only {η : Nat} {s s' : State} (h : ECs η s) (ho : XOnly [.xmm0, .xmm1, .xmm2, .xmm3] s s') : ECs η s' :=
  ⟨by rw [ho.xmm _ (by decide)]; exact h.c4, by rw [ho.xmm _ (by decide)]; exact h.c5,
    by rw [ho.xmm _ (by decide)]; exact h.c6, by
      rw [ho.xmm .xmm7 (by decide), ho.xmm .xmm8 (by decide), ho.xmm .xmm9 (by decide), ho.xmm .xmm10 (by decide)]
      exact h.c7⟩

theorem rbSub_ok {g d : XReg} (hg : g ≠ .xmm1) (hd : d ≠ .xmm1) {s : State} {v w : BitVec 16}
    (hv : ∀ i < 8, word (s.xmm g) i = v) (hw : ∀ i < 8, word (s.xmm d) i = w) :
    WP isa (.block (rbSub g d)) s fun s' =>
      WLanes (s'.xmm .xmm0) (fun i => subW v w (word (s.xmm .xmm0) i)) ∧ XOnly [.xmm0, .xmm1] s s' := by
  simp only [rbSub, xmov, xb]
  vrun [hg, hd, hg.symm, hd.symm]
  refine ⟨fun i hi => ?_, ?_⟩
  swap
  · xonly
  simp only [word_psubw _ _ hi, word_pand _ _, word_pcmpgtw _ _ hi, word_movdqa, hv i hi, hw i hi]
  rfl

theorem rbMod_ok {η : Nat} (hη : η = 2 ∨ η = 4) {s : State} (hc : ECs η s) :
    WP isa (.block (rbMod η)) s fun s' =>
      WLanes (s'.xmm .xmm0) (fun i => if η = 2 then subW 4 5 (subW 9 10 (word (s.xmm .xmm0) i)) else word (s.xmm .xmm0) i) ∧
        XOnly [.xmm0, .xmm1] s s' := by
  rcases hη with rfl | rfl
  · have c := hc.c7 rfl
    rw [rbMod, WP.block_append_iff]
    refine WP.mono (rbSub_ok (by decide) (by decide) (fun i hi => (c i hi).1) (fun i hi => (c i hi).2.1)) fun s1 ⟨l1, o1⟩ => ?_
    refine WP.mono (rbSub_ok (by decide) (by decide) (v := 4#16) (w := 5#16)
      (fun i hi => by rw [o1.xmm _ (by decide)]; exact (c i hi).2.2.1)
      (fun i hi => by rw [o1.xmm _ (by decide)]; exact (c i hi).2.2.2)) fun s2 ⟨l2, o2⟩ =>
      ⟨fun i hi => by rw [l2 i hi]; dsimp only; rw [l1 i hi]; rfl, (o1.trans o2).mono (by decide)⟩
  · exact WP.block_nil ⟨fun _ _ => rfl, XOnly.refl _ _⟩

theorem rbEta_ok {η : Nat} {s : State} (hc : ECs η s) :
    WP isa (.block rbEta) s fun s' =>
      WLanes (s'.xmm .xmm1) (fun i => let y := BitVec.ofNat 16 η - word (s.xmm .xmm0) i; y + (y.sshiftRight 15 &&& 0xE001#16)) ∧
      WLanes (s'.xmm .xmm2) (fun i => (BitVec.ofNat 16 η - word (s.xmm .xmm0) i).sshiftRight 15 &&& 0x007F#16) ∧
        XOnly [.xmm1, .xmm2, .xmm3] s s' := by
  simp only [rbEta, xmov, xb]
  vrun
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  rotate_left 2
  · xonly
  all_goals
    simp only [word_psubw _ _ hi, word_paddw _ _ hi, word_pand _ _, word_psraw _ _ hi, word_movdqa, hc.c4 i hi, hc.c5 i hi, hc.c6 i hi]
    rfl

theorem dword_words' (v : BitVec 128) (k : Nat) : dword v k = word v (2 * k + 1) ++ word v (2 * k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_dword, BitVec.getLsbD_append, getLsbD_word, decide_eq_true hi, Bool.true_and]
  split
  · simp only [decide_eq_true ‹i < 16›, Bool.true_and]; exact congrArg _ (by omega_using [])
  · simp only [decide_eq_true (show i - 16 < 16 by omega_using [hi]), Bool.true_and]; exact congrArg _ (by omega_arith)

theorem dword_lwd (a b : BitVec 128) {j : Nat} (hj : j < 4) :
    dword (XBinOp.eval .punpcklwd a b) j = word b j ++ word a j := by
  rw [dword_words', word_punpcklwd _ _ (by omega_using [hj]), word_punpcklwd _ _ (by omega_using [hj]),
    ifn (show ¬ (2 * j + 1) % 2 = 0 by omega_using []), ifp (show 2 * j % 2 = 0 by omega_using []),
    show (2 * j + 1) / 2 = j by omega_using [], show 2 * j / 2 = j by omega_using []]

theorem dword_hwd (a b : BitVec 128) {j : Nat} (hj : j < 4) :
    dword (XBinOp.eval .punpckhwd a b) j = word b (4 + j) ++ word a (4 + j) := by
  rw [dword_words', word_punpckhwd _ _ (by omega_using [hj]), word_punpckhwd _ _ (by omega_using [hj]),
    ifn (show ¬ (2 * j + 1) % 2 = 0 by omega_using []), ifp (show 2 * j % 2 = 0 by omega_using []),
    show (2 * j + 1) / 2 = j by omega_using [], show 2 * j / 2 = j by omega_using []]

/-- Eight half-bytes to coefficients. -/
theorem rbExpandBody_ok {η : Nat} (hη : η = 2 ∨ η = 4) {s : State} (hc : ECs η s)
    (h1 : InRegions (s.rd ++ s.wr) (s.gpr .rsi) 16) (h2 : InRegions s.wr (s.gpr .rdx) 16)
    (h3 : InRegions s.wr (s.gpr .rdx + BitVec.ofNat 64 16) 16) :
    WP isa (.block (rbExpandBody η)) s fun s' => (ECs η s' ∧ s'.gpr .rsi = s.gpr .rsi + BitVec.ofNat 64 16 ∧
      s'.gpr .rdx = s.gpr .rdx + BitVec.ofNat 64 32 ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) ∧
      ∃ X Y, s'.mem = (s.mem.writeW (s.gpr .rdx) X).writeW (s.gpr .rdx + BitVec.ofNat 64 16) Y ∧
        ∀ j < 4, dword X j = outW η (word (s.mem.readW (s.gpr .rsi) 128) j) ∧
          dword Y j = outW η (word (s.mem.readW (s.gpr .rsi) 128) (4 + j))) ∧ Keep [.rsi, .rdx, .rcx] s s' := by
  refine WP.keep _ ?_ (by rcases hη with rfl | rfl <;> exact Proof.MlKem.X86_64.writesOnly_of (by rfl))
  rw [rbExpandBody, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (Q := fun s' => s' = s.setXmm .xmm0 (s.mem.readW (s.gpr .rsi) 128)) (by vrunm [h1]) fun s1 e1 => ?_
  have o1 : XOnly [.xmm0, .xmm1, .xmm2, .xmm3] s s1 := by rw [e1]; xonly
  have x1 : s1.xmm .xmm0 = s.mem.readW (s.gpr .rsi) 128 := by rw [e1]; rfl
  rw [WP.block_append_iff]
  refine WP.mono (rbMod_ok hη (hc.only o1)) fun s2 ⟨l2, o2⟩ => ?_
  have o2 := o2.mono (rs' := [.xmm0, .xmm1, .xmm2, .xmm3]) (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (rbEta_ok ((hc.only o1).only o2)) fun s3 ⟨l3, h3', o3⟩ => ?_
  have o := ((o1.trans o2).trans (o3.mono (rs' := [.xmm0, .xmm1, .xmm2, .xmm3]) (by decide))).mono
    (rs' := [.xmm0, .xmm1, .xmm2, .xmm3]) (by decide)
  have lo : ∀ i < 8, word (s3.xmm .xmm2) i ++ word (s3.xmm .xmm1) i = outW η (word (s.mem.readW (s.gpr .rsi) 128) i) := fun i hi => by
    rw [l3 i hi, h3' i hi]; dsimp only; rw [l2 i hi, x1]; rfl
  have c3 := hc.only o
  rw [← o.wr] at h2 h3
  have g : s3.gpr = s.gpr := o.gpr
  have m : s3.mem = s.mem := o.mem
  rw [← g] at h2 h3
  vrunm [h2, h3, eval_movdqa, sx32]
  simp only [g, m]
  refine ⟨⟨c3.c4, c3.c5, c3.c6, c3.c7⟩, rfl, rfl, trivial, trivial, _, _, rfl, fun j hj => ?_⟩
  rw [dword_lwd _ _ hj, dword_hwd _ _ hj]
  exact ⟨lo j (by omega_using [hj]), lo (4 + j) (by omega_using [hj])⟩

/-- A constant in every word. -/
theorem word_bc : ∀ w ∈ [2#16, 4#16, 5#16, 9#16, 10#16, 0x007F#16, 0xE001#16], ∀ i < 8,
    word (shufDwords (0#64 ++ BitVec.setWidth 64 (w ++ w)) 0) i = w := by decide

/-- The constants and the pointers. -/
theorem rbExpandArgs_ok {η : Nat} (hη : η = 2 ∨ η = 4) (s : State) :
    WP isa (.block (rbConsts η ++ ([.mov .rsi (.reg .rbx), .alu .add .rsi (.imm (BitVec.ofNat 32 oNib)), .mov .rdx (.reg .r15),
      .mov32 .rcx (.imm 32)] : List Instr))) s fun s' => (ECs η s' ∧ s'.gpr .rsi = s.gpr .rbx + BitVec.ofNat 64 1384 ∧
        s'.gpr .rdx = s.gpr .r15 ∧ s'.gpr .rcx = BitVec.ofNat 64 32 ∧ s'.mem = s.mem) ∧ Keep [.rax, .rsi, .rdx, .rcx] s s' := by
  refine WP.keep _ ?_ (by rcases hη with rfl | rfl <;> exact Proof.MlKem.X86_64.writesOnly_of (by rfl))
  rcases hη with rfl | rfl
  · simp only [rbConsts, Impl.MlKem.X86_64.bcast, oNib]
    vrunm
    exact ⟨⟨word_bc 2#16 (by decide), word_bc 0xE001#16 (by decide), word_bc 0x007F#16 (by decide),
      fun _ i hi => ⟨word_bc 9#16 (by decide) i hi, word_bc 10#16 (by decide) i hi, word_bc 4#16 (by decide) i hi,
        word_bc 5#16 (by decide) i hi⟩⟩, rfl⟩
  · simp only [rbConsts, Impl.MlKem.X86_64.bcast, oNib]
    vrunm
    exact ⟨⟨word_bc 4#16 (by decide), word_bc 0xE001#16 (by decide), word_bc 0x007F#16 (by decide),
      fun h => absurd h (by decide)⟩, rfl⟩

end VG.Proof.MlDsa.X86_64.Sample
