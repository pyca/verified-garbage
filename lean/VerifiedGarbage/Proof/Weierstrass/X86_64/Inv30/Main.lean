module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv30.Math
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
import VerifiedGarbage.Proof.Weierstrass.InvArith
import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Code
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.PassInt
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# The P-384 AVX2 inversion on x86-64: the start, the finish and the whole code

The start (`start_ok`) leaves the loop's first state (`Head`): the frame's constants, the lanes
`m`, `x`, `0`, `st` as limbs, the identity as the first update's matrix, and the second group of
the first pass's words, as if its first group had run no steps (`T = 2^26 I`).
-/

@[expose] public section

/-!
## The P-384 AVX2 inversion on x86-64: the finish and the whole code

The finish (`fin30_ok`): the last update (`pcs_ok`, writing only the working area), `d`'s limbs
into seven words (`ltws_ok`, `words_val`), and the end `vg_inv6_ifma` shares (`Inv52.tail_ok`).
-/



namespace VG.Proof.Weierstrass.X86_64.Inv30

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv30
open VG.Impl.Weierstrass.X86_64.Inv52 (Cfg fr wsm Rot group cntDec w K60 CNT G0 FH GH FI GAM64 GAM128 G0B FIB U1
  Q1 V1 R1 AOLD BOLD)
open VG.Proof.Divstep52 (Regs Word run mat halfDelta Mat)
open VG.Proof.Poly1305.X86_64.Avx2 (qw)
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans)

local notation "DS" => VG.Proof.Divstep52.State
local notation "word" => VG.Proof.Divstep52.word

/-! ## The working space -/

/-- The working space with its working area: `Inv52.WSB` with `FRAME` bytes at `fb`. -/
structure WS30 (C : Cfg) (s : State) (base : Addr) (Z : Nat) : Prop extends Inv52.WSB C s base Z where
  fbZ : C.fb + FRAME ≤ Z

theorem WS30.of {C : Cfg} {s t : State} {base : Addr} {Z : Nat} (hs : WS30 C s base Z)
    (hg : t.gpr .rdi = s.gpr .rdi) (hw : t.wr = s.wr) : WS30 C t base Z := ⟨hs.toWSB.of hg hw, hs.fbZ⟩

theorem WS30.frame {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WS30 C s base Z) : FrameOk s := by
  have hn := hs.nowrap
  have hf := hs.fbZ
  simp only [FRAME] at hf
  refine ⟨_, hs.wr, ?_, by simp only; omega⟩
  simp only [Region.Contains]
  rw [hs.rdi, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), FRAME]
  omega

/-- Word `d` of the working space is apart from the working area at `sp`. -/
def Dj30 (sp base : Addr) (d : Nat) : Prop := Region.Disjoint ⟨base + BitVec.ofNat 64 d, 8⟩ ⟨sp, FRAME⟩

theorem dj30_of {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WS30 C s base Z) {d : Nat} (hd : d + 8 ≤ Z)
    (h : d + 8 ≤ C.fb ∨ C.fb + FRAME ≤ d) : Dj30 (s.gpr .rdi) base d := by
  have hn := hs.nowrap
  have hf := hs.fbZ
  simp only [FRAME] at h hf
  rw [hs.rdi]
  have e1 : (base + BitVec.ofNat 64 d).toNat = base.toNat + d := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := d) (by omega), Nat.mod_eq_of_lt (by omega)]
  have e2 : (base + BitVec.ofNat 64 C.fb).toNat = base.toNat + C.fb := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := C.fb) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rcases h with h | h
  · exact Offset.disjoint_of_le (by simp only [e1, e2]; omega) (by simp only [e2, FRAME]; omega)
  · exact (Offset.disjoint_of_le (by simp only [e1, e2, FRAME]; omega) (by simp only [e1]; omega)).symm

theorem wd_frame30 {s : State} {m m' : Mem} (h : Frame [area30 s] m m') {base : Addr} {d : Nat}
    (hd : Dj30 (s.gpr .rdi) base d) : Inv52.wd m' base d = Inv52.wd m base d := by
  unfold Inv52.wd VG.Proof.Mont.word VG.Proof.Mont.off
  refine h.readW (r := ⟨base + BitVec.ofNat 64 d, 8⟩) (Region.contains_self _ _) ?_ (by decide)
  intro r hr
  rw [List.mem_singleton.mp hr]
  exact hd

/-! ## The last update -/

/-- Pieces `0 … n - 1` of the update. -/
theorem pcs_ok (U : UIn) : ∀ n, n ≤ 14 → ∀ {s : State}, Base U s → Prog U 0 s →
    WP isa (.block ((List.range n).flatMap piece)) s fun t => Base U t ∧ Prog U n t ∧ t.gpr = s.gpr ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧
      ∀ o k, k < 4 → (o + 32 ≤ XV ∨ XV + 32 * 13 ≤ o) → o < 2 ^ 32 → fq t o k = fq s o k
  | 0, _, s, hB, hP => WP.block_nil ⟨hB, hP, rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩
  | n + 1, hn, s, hB, hP => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    apply WP.block_append
    refine (pcs_ok U n (by omega) hB hP).mono fun t ⟨hB1, hP1, g, r, w', f⟩ => ?_
    refine (upd_step U hB1 (p := n) (by omega) hP1).mono fun t' ⟨hB2, hP2, hv⟩ =>
      ⟨hB2, hP2, hv.1.gpr.trans g, hv.1.rd.trans r, hv.1.wr.trans w', fun o k hk a b => ?_⟩
    rw [hv.2.1 o k hk a b, f o k hk a b]

/-- The last update, writing only the working area. -/
theorem fp_ok (U : UIn) {s : State} (hB : Base U s) (hP : Prog U 0 s) :
    WP isa (.block ((List.range 14).flatMap piece)) s fun t => Base U t ∧ Prog U 14 t ∧ t.gpr = s.gpr ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ Frame [area30 s] s.mem t.mem ∧
      ∀ o k, k < 4 → (o + 32 ≤ XV ∨ XV + 32 * 13 ≤ o) → o < 2 ^ 32 → fq t o k = fq s o k := by
  have hF : FrameOk s := hB.frame
  have hF' : FrameOk (s.withRegions (s.rd ++ s.wr) [area30 s]) :=
    ⟨area30 s, List.mem_singleton_self _, by simp only [Region.Contains, State.withRegions_gpr, area30,
      BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, Nat.le_refl], by simp only [area30, FRAME]; omega⟩
  have hs : Same s (s.withRegions (s.rd ++ s.wr) [area30 s]) := ⟨rfl, rfl, rfl, rfl⟩
  refine regionModel.wp_narrow (r := s.rd ++ s.wr) (w := [area30 s])
    (pcs_ok U 14 (le_refl _) (hB.same hs hF') (hP.same hs))
    (Covers.append_left (Covers.refl _) (Covers.right hF.covers)) hF.covers rfl (.inl rfl)
    fun t s' _ hr hw hf ⟨hB', hP', g, _, _, fqk⟩ => ?_
  have hs' : Same (regionModel.withRegions s' (s.rd ++ s.wr) [area30 s]) s' := ⟨rfl, rfl, rfl, rfl⟩
  have hw' : s'.wr = s.wr := hw
  have g' : s'.gpr = s.gpr := g
  exact ⟨hB'.same hs' (hF.of g' hw'), hP'.same hs', g', hr, hw, hf, fqk⟩

/-! ## `d`'s words -/

theorem zw_eq : ((List.range 7).map fun i => (.alu32 .xor (w i) (.reg (w i)) : Instr)) =
    [.alu32 .xor .r8 (.reg .r8), .alu32 .xor .r9 (.reg .r9), .alu32 .xor .r10 (.reg .r10),
      .alu32 .xor .r11 (.reg .r11), .alu32 .xor .r12 (.reg .r12), .alu32 .xor .r13 (.reg .r13),
      .alu32 .xor .r14 (.reg .r14)] := rfl

/-- The seven words zeroed. -/
theorem zw_ok (s : State) :
    WP isa (.block ((List.range 7).map fun i => (.alu32 .xor (w i) (.reg (w i)) : Instr))) s fun t =>
      (∀ i, i < 7 → t.gpr (w i) = 0) ∧ Keeps ltwRegs s t := by
  rw [zw_eq]
  irun [execAlu32]
  refine ⟨fun i hi => ?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [w, VG.Impl.Weierstrass.X86_64.Inv52.W8]
  · simp only [ltwRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨-, h8, h9, h10, h11, h12, h13, h14⟩ := hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, h8, h9, h10, h11, h12, h13, h14,
      ↓reduceIte]

theorem val7_sum (g : Nat → Nat) :
    ((Inv52.val7 g : Nat) : Int) = ∑ i ∈ Finset.range 7, (g i : Int) * 2 ^ (64 * i) := by
  have key : ∀ B : Nat, (((g 0 + B * (g 1 + B * (g 2 + B * (g 3 + B * (g 4 + B * (g 5 + B * g 6)))))) : Nat) : Int) =
      ∑ i ∈ Finset.range 7, (g i : Int) * (B : Int) ^ i := by
    intro B; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  have h := key (2 ^ 64)
  simp only [pow_mul]
  rw [Inv52.val7]
  exact_mod_cast h

/-- A number's thirteen limbs, as `words_val` reads them. -/
theorem rep_sum {l : Nat → BitVec 64} {D : Int} (h : Rep30 l D) :
    ∑ j ∈ Finset.range 12, (((l j).toNat : Nat) : Int) * 2 ^ (30 * j) + limbI l 12 * 2 ^ 360 = D := by
  rw [← h.val]
  unfold val
  rw [Finset.sum_range_succ (fun j => limbI l j * (2 ^ 30) ^ j) 12,
    show (2 : Int) ^ 360 = (2 ^ 30) ^ 12 by rw [← pow_mul]]
  have e : ∀ j ∈ Finset.range 12, (((l j).toNat : Nat) : Int) * 2 ^ (30 * j) = limbI l j * (2 ^ 30) ^ j :=
    fun j hj => by rw [limbI_lt l (Finset.mem_range.mp hj), pow_mul]
  rw [Finset.sum_congr rfl e]

theorem lo32_toInt_mod (a : BitVec 64) : ((a.toNat : Nat) : Int) % 2 ^ 32 = (lo32 a).toInt % 2 ^ 32 := by
  rw [BitVec.toInt_eq_toNat_bmod]
  have hb : ((((lo32 a).toNat : Nat) : Int).bmod (2 ^ 32)) % ((2 ^ 32 : Nat) : Int) =
      (((lo32 a).toNat : Nat) : Int) % ((2 ^ 32 : Nat) : Int) := Int.bmod_emod
  push_cast at hb
  rw [show (2 : Int) ^ 32 = 4294967296 by norm_num, hb]
  simp only [lo32, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  omega

/-- The words of `d`: from its limbs, modulo `2^448`. -/
theorem words_D {l : Nat → BitVec 64} {D : Int} (h : Rep30 l D) :
    (∑ i ∈ Finset.range 7, ((wordUpTo l i 13).toNat : Int) * 2 ^ (64 * i)) % 2 ^ 448 = D % 2 ^ 448 := by
  have e := words_val (a := l) (n := fun j => (l j).toNat) (X := limbI l 12)
    (fun j hj => ⟨by apply BitVec.eq_of_toNat_eq; simp, h.low j hj⟩) (by rw [limbI]; exact lo32_toInt_mod _)
    ⟨by have := h.top.1; omega, by have := h.top.2; omega⟩
  rw [rep_sum h] at e
  exact e

/-- The low limb of `F` is `F mod 2^30`. -/
theorem rep_low {l : Nat → BitVec 64} {F : Int} (h : Rep30 l F) : ((l 0).toNat : Int) = F % 2 ^ 30 := by
  rw [← h.val]
  unfold val
  rw [Finset.sum_range_succ', show ∀ x : Int, ∑ j ∈ Finset.range 12, limbI l (j + 1) * (2 ^ 30) ^ (j + 1) + x =
      x + 2 ^ 30 * ∑ j ∈ Finset.range 12, limbI l (j + 1) * (2 ^ 30) ^ j from fun x => by
    rw [Finset.mul_sum, add_comm]; congr 1; refine Finset.sum_congr rfl fun j _ => by ring]
  rw [Int.add_mul_emod_self_left, limbI_lt l (by decide), pow_zero, mul_one]
  have := h.low 0 (by decide)
  omega

/-- `f = ±1` has its sign in bit 1 of its low limb. -/
theorem rep_sign {l : Nat → BitVec 64} {F : Int} (h : Rep30 l F) (hf : F = 1 ∨ F = -1) :
    ((l 0).toNat / 2 % 2 = 1 ↔ F = -1) := by
  have e := rep_low h
  rcases hf with rfl | rfl
  · have : (l 0).toNat = 1 := by omega
    simp [this]
  · have : (l 0).toNat = 2 ^ 30 - 1 := by omega
    simp [this]

theorem wordUpTo_congr {a b : Nat → BitVec 64} (i : Nat) : ∀ n, (∀ j < n, a j = b j) →
    wordUpTo a i n = wordUpTo b i n
  | 0, _ => rfl
  | n + 1, h => by
    rw [wordUpTo, wordUpTo, wordUpTo_congr i n fun j hj => h j (by omega), h n (by omega)]

/-- After the last update, the lanes' limbs at the frame are those `outL` gives. -/
theorem out_fq {U : UIn} {s : State} (hP : Prog U 14 s) {k : Nat} (hk : k < 4) {j : Nat} (hj : j < 13) :
    fq s (XV + 32 * j) k = outL U k j := by
  obtain ⟨-, -, -, -, -, h1, h2⟩ := hP k hk
  unfold outL
  split
  · exact h1 j (by omega) (by omega)
  · rw [show j = 12 by omega]; exact h2 rfl

theorem val6_frame30 {s : State} {m m' : Mem} (h : Frame [area30 s] m m') {base : Addr} {C : Cfg} {Z : Nat}
    (hs : WS30 C s base Z) (hmo : C.mo + 48 ≤ Z) (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) :
    Inv52.val6 (fun i => (Inv52.Wb m' base C.mo i).toNat) = Inv52.val6 (fun i => (Inv52.Wb m base C.mo i).toNat) := by
  have e : ∀ i, i < 6 → Inv52.Wb m' base C.mo i = Inv52.Wb m base C.mo i := fun i hi =>
    wd_frame30 h (dj30_of hs (by omega) (by omega))
  simp only [Inv52.val6, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide),
    e 5 (by decide)]

/-- The finish: from the last update's inputs, `±d / 2^19 mod m` to `[out]`. -/
theorem fin30_ok (C : Cfg) {U : UIn} {f g0 fh gh : BitVec 64} {sp : Addr} {m0 : Mem} {s : State} {base : Addr}
    {Z : Nat} (hs : WS30 C s base Z) (hT : T U f g0 fh gh sp m0 0 0 s) {F D : Int} (hf : Rep30 (outL U 0) F)
    (hD : Rep30 (outL U 2) D) {M : Nat} (hMv : Inv52.val6 (fun i => (Inv52.Wb s.mem base C.mo i).toNat) = M)
    (hDb : |D| < 31 * M) (hM0 : 0 < M) (hMo : M % 2 = 1) (hM : M < (2 ^ 64) ^ 6)
    (hmi : (Inv52.wd s.mem base C.minv).toNat * (Inv52.wd s.mem base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1)
    (hfb : C.fb < 2 ^ 31) (hmo : C.mo + 48 ≤ Z) (hmi8 : C.minv + 8 ≤ Z) (hout : C.out + 48 ≤ Z)
    (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (ami : C.minv + 8 ≤ C.fb ∨ C.fb + FRAME ≤ C.minv)
    (aout : C.out + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.out) :
    WP isa (.block (finish C)) s fun t =>
      t.gpr .rbp = s.gpr .rbp ∧ t.gpr .rbx = sl s.mem (s.gpr .rdi) SAV 64 ∧
      t.gpr .r12 = sl s.mem (s.gpr .rdi) (SAV + 8) 64 ∧ t.gpr .r13 = sl s.mem (s.gpr .rdi) (SAV + 16) 64 ∧
      t.gpr .r15 = sl s.mem (s.gpr .rdi) (SAV + 24) 64 ∧ t.gpr .rdi = s.gpr .rdi - BitVec.ofNat 64 C.fb ∧
      t.gpr .rsp = s.gpr .rsp ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ x, (∀ r ∈ [area30 s], ¬ r.Contains x 1) →
        (VG.Proof.Mont.ofs base x < C.out ∨ C.out + 48 ≤ VG.Proof.Mont.ofs base x) → t.mem x = s.mem x) ∧
      VG.Proof.Mont.wordsVal t.mem base C.out 6 < M ∧
      ((F = 1 ∨ F = -1) → (M : Int) ∣ (VG.Proof.Mont.wordsVal t.mem base C.out 6 : Int) * 2 ^ 19 - F * D) ∧
      ((M : Int) ∣ D → VG.Proof.Mont.wordsVal t.mem base C.out 6 = 0) := by
  have hF : FrameOk s := hs.frame
  rw [finish_eq, WP.block_append_iff, WP.block_append_iff]
  refine (fp_ok U hT.1 hT.2.1).mono fun t1 ⟨_, hP1, g1, rd1, wr1, fr1, fq1⟩ => ?_
  have hs1 := hs.of (by rw [g1]) wr1
  rw [WP.block_append_iff]
  refine (zw_ok t1).mono fun t2 ⟨z2, k2⟩ => ?_
  have di2 : t2.gpr .rdi = t1.gpr .rdi := k2.1 .rdi (by decide)
  have hs2 := hs1.of di2 k2.2.2.2
  refine (ltws_ok hs2.frame (fun j => sl t2.mem (t2.gpr .rdi) (XV + 32 * j + 8 * 2) 64) (fun _ => rfl) 13
    (by decide)).mono fun t3 ⟨w3, k3⟩ => ?_
  have di3 : t3.gpr .rdi = s.gpr .rdi := by rw [k3.1 .rdi (by decide), di2, g1]
  have hs3 := hs2.of (k3.1 .rdi (by decide)) k3.2.2.2
  have m3 : t3.mem = t1.mem := by rw [k3.2.1, k2.2.1]
  have hl2 : ∀ j < 13, sl t2.mem (t2.gpr .rdi) (XV + 32 * j + 8 * 2) 64 = outL U 2 j := fun j hj => by
    rw [k2.2.1, di2, ← fq_sl t1 _ (by decide), out_fq hP1 (by decide) hj]
  rw [WP.block_append_iff]
  have hl : t3.load64 (t3.ea (fr XV)) = some (outL U 0 0) := by
    rw [load64_fr hs3.frame (by decide), m3, show t3.gpr .rdi = t1.gpr .rdi by rw [di3, g1],
      show XV = XV + 32 * 0 + 8 * 0 from rfl, ← fq_sl t1 _ (by decide), out_fq hP1 (by decide) (by decide)]
  have hW3 : (Inv52.W7 t3 : Int) % (2 ^ 64) ^ 7 = D % (2 ^ 64) ^ 7 := by
    have e : ∀ i, i < 7 → (t3.gpr (w i)).toNat = (wordUpTo (outL U 2) i 13).toNat := fun i hi => by
      rw [w3 i hi, z2 i hi, wordUpTo_congr i 13 hl2]; simp
    rw [Inv52.W7, val7_sum, show ((2 : Int) ^ 64) ^ 7 = 2 ^ 448 by rw [← pow_mul],
      Finset.sum_congr rfl fun i hi => by rw [e i (Finset.mem_range.mp hi)]]
    exact words_D hD
  have eM : Inv52.val6 (fun i => (Inv52.Wb t3.mem base C.mo i).toNat) = M := by
    rw [m3, val6_frame30 fr1 hs hmo amo, hMv]
  have eMi : Inv52.wd t3.mem base C.minv = Inv52.wd s.mem base C.minv := by
    rw [m3]; exact wd_frame30 fr1 (dj30_of hs hmi8 ami)
  have eM0 : Inv52.wd t3.mem base C.mo = Inv52.wd s.mem base C.mo := by
    rw [m3]; exact wd_frame30 fr1 (dj30_of hs (by omega) (by omega))
  refine (Inv52.tail_ok C hs3.toWSB hl hW3 eM hDb hM0 hMo hM (by rw [eMi, eM0]; exact hmi) hmo hmi8 hout).mono
    fun t6 ⟨hR, hRv, hR0, o6, g6, r6⟩ => ?_
  have hs6 := hs3.of (g6 .rdi (by decide)) (Inv52.restM_wr r6)
  refine (endc_ok C hs6.frame hfb).mono fun t ⟨b2, b3, b4, b5, b7, g7, m7, rd7, wr7⟩ => ?_
  have rr : ∀ {a b : State}, Inv52.restM a = Inv52.restM b → a.rd = b.rd :=
    fun h => congrArg (fun x => x.2.2.2.2.2.2.2.1) h
  have di6 : t6.gpr .rdi = s.gpr .rdi := by rw [g6 .rdi (by decide), di3]
  have hz := hs.nowrap
  have hfZ := hs.fbZ
  have slk : ∀ o, XV + 32 * 13 ≤ o → o + 8 ≤ FRAME →
      sl t6.mem (t6.gpr .rdi) o 64 = sl s.mem (s.gpr .rdi) o 64 := fun o h1 h2 => by
    have ew : ∀ m : Mem, sl m (s.gpr .rdi) o 64 = VG.Proof.Mont.word m base (C.fb + o) := fun m => by
      rw [sl, hs.rdi, Offset.add_add]
    simp only [XV, FRAME] at h1 h2
    rw [di6, ew, o6.word (d := C.fb + o) (by simp only [FRAME] at aout ⊢; omega)
      (by simp only [FRAME] at hfZ ⊢; omega), m3, ← ew]
    have q := fq1 o 0 (by decide) (.inr (by simp only [XV]; omega)) (by omega)
    rw [fq_sl _ _ (by decide), fq_sl _ _ (by decide), g1] at q
    simpa using q
  refine ⟨by rw [g7 .rbp (by decide), g6 .rbp (by decide), k3.1 .rbp (by decide), k2.1 .rbp (by decide), g1],
    by rw [b2, slk SAV (by decide) (by decide)], by rw [b3, slk (SAV + 8) (by decide) (by decide)],
    by rw [b4, slk (SAV + 16) (by decide) (by decide)], by rw [b5, slk (SAV + 24) (by decide) (by decide)],
    by rw [b7, di6], ?_, ?_, ?_, fun x hx ho => ?_, by rw [m7]; exact hR, fun h1 => ?_,
    fun hd => by rw [m7]; exact hR0 hd⟩
  · rw [g7 .rsp (by decide), g6 .rsp (by decide), k3.1 .rsp (by decide), k2.1 .rsp (by decide), g1]
  · rw [rd7, rr r6, k3.2.2.1, k2.2.2.1, rd1]
  · rw [wr7, Inv52.restM_wr r6, k3.2.2.2, k2.2.2.2, wr1]
  · rw [m7, o6 x ho, m3]
    exact fr1 x hx
  · rw [m7]
    have hb' := rep_sign hf h1
    rcases h1 with rfl | rfl
    · have : ¬ (outL U 0 0).toNat / 2 % 2 = 1 := fun h => by have := hb'.mp h; omega
      simp only [this, ↓reduceIte] at hRv
      simpa using hRv
    · have : (outL U 0 0).toNat / 2 % 2 = 1 := hb'.mpr rfl
      simp only [this, ↓reduceIte] at hRv
      simpa using hRv

end VG.Proof.Weierstrass.X86_64.Inv30

namespace VG.Proof.Weierstrass.X86_64.Inv30

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv30
open VG.Impl.Weierstrass.X86_64.Inv52 (Cfg fr wsm Rot group cntDec newton w K60 CNT G0 FH GH FI GAM64 GAM128 G0B FIB U1
  Q1 V1 R1 AOLD BOLD)
open VG.Proof.Divstep52 (Regs Word run mat halfDelta Mat)
open VG.Proof.Poly1305.X86_64.Avx2 (qw)

local notation "DS" => VG.Proof.Divstep52.State
local notation "word" => VG.Proof.Divstep52.word

/-! ## The header -/

/-- The callee-saved registers, the count and two constants to the frame. -/
def hdrL (C : Cfg) : List Instr :=
  [.store (fr SAV) .rbx, .store (fr (SAV + 8)) .r12, .store (fr (SAV + 16)) .r13, .store (fr (SAV + 24)) .r15,
   .storeImm (fr CNT) (BitVec.ofNat 32 C.passes), .movImm64 .rax 0x1ffffffff, .store (fr MASK33) .rax,
   .movImm64 .rax 0x1000000000000000, .store (fr K60) .rax, .movImm64 .rax 0x4000000000000000]

theorem hdr_ok (C : Cfg) {t : State} (hF : FrameOk t) :
    WP isa (.block (hdrL C)) t fun t' => SFr [.rax] t t' ∧ t'.gpr .rax = 0x4000000000000000 ∧
      t'.mem = ((((((t.mem.writeW (t.gpr .rdi + BitVec.ofNat 64 SAV) (t.gpr .rbx)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 (SAV + 8)) (t.gpr .r12)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 (SAV + 16)) (t.gpr .r13)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 (SAV + 24)) (t.gpr .r15)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 CNT) ((BitVec.ofNat 32 C.passes).signExtend 64)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 MASK33) (0x1ffffffff : BitVec 64)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 K60) (0x1000000000000000 : BitVec 64) := by
  have w0 := fr_wr hF (o := SAV) (k := 8) (by decide)
  have w1 := fr_wr hF (o := SAV + 8) (k := 8) (by decide)
  have w2 := fr_wr hF (o := SAV + 16) (k := 8) (by decide)
  have w3 := fr_wr hF (o := SAV + 24) (k := 8) (by decide)
  have w4 := fr_wr hF (o := CNT) (k := 8) (by decide)
  have w5 := fr_wr hF (o := MASK33) (k := 8) (by decide)
  have w6 := fr_wr hF (o := K60) (k := 8) (by decide)
  rw [ea_fr] at w0 w1 w2 w3 w4 w5 w6
  irun [hdrL, store64_eq, ea_fr, w0, w1, w2, w3, w4, w5, w6, gpr_setMem, wr_setMem, RegUpd.wr_setReg,
    RegUpd.gpr_setReg, ne_eq, reduceCtorEq, not_false_eq_true, mem_setMem, RegUpd.mem_setReg]
  sfr

/-! ## The frame's constants -/

theorem mi64_ok (t : State) (r : Reg) (v : BitVec 64) :
    WP isa (.block [.movImm64 r v]) t fun t' => t'.gpr r = v ∧ SFr [r] t t' ∧ t'.mem = t.mem := by
  irun [RegUpd.mem_setReg]
  sfr

theorem mi32_ok (t : State) (r : Reg) (v : BitVec 32) :
    WP isa (.block [.mov32 r (.imm v)]) t fun t' => t'.gpr r = v.setWidth 64 ∧ SFr [r] t t' ∧ t'.mem = t.mem := by
  irun [RegUpd.mem_setReg]
  sfr

theorem minv_ok (C : Cfg) {t : State} {base : Addr} (hrdi : t.gpr .rdi = base + BitVec.ofNat 64 C.fb)
    (l : InRegions (t.rd ++ t.wr) (t.gpr .rdi + BitVec.ofInt 64 ((C.minv : Int) - (C.fb : Int))) 8) :
    WP isa (.block [.mov .rax (.mem (wsm C C.minv)), .alu .and .rax (.reg .rdx)]) t fun t' =>
      t'.gpr .rax = Inv52.wd t.mem base C.minv &&& t.gpr .rdx ∧ SFr [.rax] t t' ∧ t'.mem = t.mem := by
  have v : t.mem.readW (t.gpr .rdi + BitVec.ofInt 64 ((C.minv : Int) - (C.fb : Int))) 64 =
      Inv52.wd t.mem base C.minv := by rw [hrdi, Inv52.wsa]
  irun [State.load64, Inv52.ea_wsm, l, v, RegUpd.mem_setReg, RegUpd.mem_arithFlags]
  sfr

/-- Code that writes only the working area, run with only it to write. -/
theorem narrow30 {c : List Instr} (hn : ((.block c : VG.Prog isa)).noFrames = true) {s : State} (hF : FrameOk s)
    {P Q : State → Prop} (h : WP isa (.block c) (s.withRegions (s.rd ++ s.wr) [area30 s]) P)
    (hPQ : ∀ s', P (regionModel.withRegions s' (s.rd ++ s.wr) [area30 s]) → Q s') :
    WP isa (.block c) s fun s' => Q s' ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ Frame [area30 s] s.mem s'.mem :=
  regionModel.wp_narrow (r := s.rd ++ s.wr) (w := [area30 s]) h
    (Covers.append_left (Covers.refl _) (Covers.right hF.covers)) hF.covers hn (.inl rfl)
    fun _ s' _ hr hw hf hP => ⟨hPQ s' hP, hr, hw, hf⟩

theorem frameOk_narrow (s : State) : FrameOk (s.withRegions (s.rd ++ s.wr) [area30 s]) :=
  ⟨area30 s, List.mem_singleton_self _, by simp only [Region.Contains, State.withRegions_gpr, area30,
    BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, Nat.le_refl], by simp only [area30, FRAME]; omega⟩

theorem fq_keep {t t' : State} (hm : t'.mem = t.mem) (hd : t'.gpr .rdi = t.gpr .rdi) (o k : Nat) :
    fq t' o k = fq t o k := by simp only [fq, hm, hd]

/-- The first constants: `2^62`, `2^62 - 2^32`, the mask (and in lanes 2, 3 only). -/
def cstA : List Instr :=
  bcast .rax BIASV false ++ ([.movImm64 .rax 0x3fffffff00000000] ++ (bcast .rax NEXTB false ++
    ([.mov32 .rdx (.imm 0x3fffffff)] ++ (bcast .rdx MASKV false ++ bcast .rdx MASKDE true))))

theorem cstA_ok {t : State} (hF : FrameOk t) (hrax : t.gpr .rax = 0x4000000000000000) :
    WP isa (.block cstA) t fun t' => (∀ k, k < 4 → fq t' BIASV k = 0x4000000000000000 ∧
      fq t' NEXTB k = 0x3fffffff00000000 ∧ fq t' MASKV k = 0x3fffffff ∧
      fq t' MASKDE k = (if k < 2 then 0 else 0x3fffffff)) ∧ t'.gpr .rdx = 0x3fffffff ∧
      (∀ r, r ≠ .rax → r ≠ .rdx → t'.gpr r = t.gpr r) ∧ t'.wr = t.wr ∧
      ∀ o k, k < 4 → (o + 32 ≤ BIASV ∨ MASKDE + 32 ≤ o) → o < 2 ^ 32 → fq t' o k = fq t o k := by
  unfold cstA
  rw [WP.block_append_iff]
  refine (bcast_ok t hF .rax (d := BIASV) (by decide) false).mono fun t1 ⟨k1, h1⟩ => ?_
  have hF1 : FrameOk t1 := hF.of k1.gpr k1.wr
  rw [WP.block_append_iff]
  refine (mi64_ok t1 .rax 0x3fffffff00000000).mono fun t2 ⟨a2, k2, m2⟩ => ?_
  have hF2 : FrameOk t2 := hF1.of_rdi (k2.1 _ (by decide)) k2.2.2.2.2
  rw [WP.block_append_iff]
  refine (bcast_ok t2 hF2 .rax (d := NEXTB) (by decide) false).mono fun t3 ⟨k3, h3⟩ => ?_
  have hF3 : FrameOk t3 := hF2.of k3.gpr k3.wr
  rw [WP.block_append_iff]
  refine (mi32_ok t3 .rdx 0x3fffffff).mono fun t4 ⟨a4, k4, m4⟩ => ?_
  have hF4 : FrameOk t4 := hF3.of_rdi (k4.1 _ (by decide)) k4.2.2.2.2
  rw [WP.block_append_iff]
  refine (bcast_ok t4 hF4 .rdx (d := MASKV) (by decide) false).mono fun t5 ⟨k5, h5⟩ => ?_
  have hF5 : FrameOk t5 := hF4.of k5.gpr k5.wr
  refine (bcast_ok t5 hF5 .rdx (d := MASKDE) (by decide) true).mono fun t6 ⟨k6, h6⟩ => ?_
  have f2 : ∀ o k, fq t2 o k = fq t1 o k := fq_keep m2 (k2.1 _ (by decide))
  have f4 : ∀ o k, fq t4 o k = fq t3 o k := fq_keep m4 (k4.1 _ (by decide))
  have r4 : t4.gpr .rdx = 0x3fffffff := by rw [a4]; rfl
  refine ⟨fun k hk => ⟨?_, ?_, ?_, ?_⟩, by rw [k6.gpr, k5.gpr, r4], fun r a b => ?_, ?_, fun o k hk p q => ?_⟩
  · rw [(h6 k hk).2.1 _ (by decide) (by decide), (h5 k hk).2.1 _ (by decide) (by decide), f4,
      (h3 k hk).2.1 _ (by decide) (by decide), f2, (h1 k hk).1, hrax]; rfl
  · rw [(h6 k hk).2.1 _ (by decide) (by decide), (h5 k hk).2.1 _ (by decide) (by decide), f4,
      (h3 k hk).1, a2]; rfl
  · rw [(h6 k hk).2.1 _ (by decide) (by decide), (h5 k hk).1, r4]; rfl
  · rw [(h6 k hk).1, k5.gpr, r4]
    by_cases h2 : k < 2 <;> simp [h2]
  · rw [k6.gpr, k5.gpr, k4.1 r (by simpa using b), k3.gpr, k2.1 r (by simpa using a), k1.gpr]
  · rw [k6.wr, k5.wr, k4.2.2.2.2, k3.wr, k2.2.2.2.2, k1.wr]
  · simp only [BIASV, MASKDE] at p
    rw [(h6 k hk).2.1 _ (by simp only [MASKDE]; omega) q, (h5 k hk).2.1 _ (by simp only [MASKV]; omega) q, f4,
      (h3 k hk).2.1 _ (by simp only [NEXTB]; omega) q, f2, (h1 k hk).2.1 _ (by simp only [BIASV]; omega) q]

/-- `-1/m mod 2^30` in lanes 2 and 3, and the mask into `MASK`. -/
def cstB (C : Cfg) : List Instr :=
  [.mov .rax (.mem (wsm C C.minv)), .alu .and .rax (.reg .rdx)] ++ (bcast .rax INVDE true ++ [vload MASK (fr MASKV)])

theorem fq_vload {t : State} (o k : Nat) : qword256 (t.mem.readW (t.ea (fr o)) 256) k = fq t o k := by
  rw [ea_fr]; rfl

theorem cstB_ok (C : Cfg) {t : State} {base : Addr} (hrdi : t.gpr .rdi = base + BitVec.ofNat 64 C.fb)
    (hin : InRegions (t.rd ++ t.wr) (t.gpr .rdi + BitVec.ofInt 64 ((C.minv : Int) - (C.fb : Int))) 8) (hF : FrameOk t)
    (hrdx : t.gpr .rdx = 0x3fffffff) (hmv : ∀ k, k < 4 → fq t MASKV k = 0x3fffffff) :
    WP isa (.block (cstB C)) t fun t' => (∀ k, k < 4 →
      fq t' INVDE k = (if k < 2 then 0 else Inv52.wd t.mem base C.minv &&& 0x3fffffff) ∧
      qw t' MASK k = 0x3fffffff) ∧ (∀ r, r ≠ .rax → t'.gpr r = t.gpr r) ∧ t'.wr = t.wr ∧
      ∀ o k, k < 4 → (o + 32 ≤ INVDE ∨ INVDE + 32 ≤ o) → o < 2 ^ 32 → fq t' o k = fq t o k := by
  unfold cstB
  rw [WP.block_append_iff]
  refine (minv_ok C hrdi hin).mono fun t1 ⟨a1, k1, m1⟩ => ?_
  have hF1 : FrameOk t1 := hF.of_rdi (k1.1 _ (by decide)) k1.2.2.2.2
  have f1 : ∀ o k, fq t1 o k = fq t o k := fq_keep m1 (k1.1 _ (by decide))
  rw [WP.block_append_iff]
  refine (bcast_ok t1 hF1 .rax (d := INVDE) (by decide) true).mono fun t2 ⟨k2, h2⟩ => ?_
  have hF2 : FrameOk t2 := hF1.of k2.gpr k2.wr
  refine wp_ex (ex_load t2 MASK (fr MASKV) (fr_rw hF2 (by decide))) fun t3 v3 => WP.block_nil ?_
  refine ⟨fun k hk => ⟨?_, ?_⟩, fun r hr => ?_, ?_, fun o k hk p q => ?_⟩
  · rw [fq_keep v3.keep.mem (by rw [v3.keep.gpr]) .., (h2 k hk).1, a1, hrdx]
    by_cases h : k < 2 <;> simp [h]
  · rw [v3.qw_eq _ hk, ite_eq_left rfl, fq_vload, (h2 k hk).2.1 _ (by decide) (by decide), f1, hmv k hk]
  · rw [v3.keep.gpr, k2.gpr, k1.1 r (by simpa using hr)]
  · rw [v3.keep.wr, k2.wr, k1.2.2.2.2]
  · rw [fq_keep v3.keep.mem (by rw [v3.keep.gpr]) .., (h2 k hk).2.1 _ p q, f1]

/-- The identity, scaled to `2^60`: `lo = 0`, `hi = 2^30` (and `hi' = 0`). -/
def idL : List Instr :=
  [vbin .vpxor LO0 LO0 LO0, vbin .vpxor LO1 LO1 LO1, vbin .vpxor HI1 HI1 HI1] ++
    ([.mov32 .rax (.imm 0x40000000)] ++ [.vop (.vmovq HI0 .rax), .vop (.vpbroadcastq .l256 HI0 HI0)])

set_option linter.unusedSimpArgs false in
theorem id_ok (t : State) :
    WP isa (.block idL) t fun t' => (∀ k, k < 4 → qw t' LO0 k = 0 ∧ qw t' LO1 k = 0 ∧ qw t' HI0 k = 0x40000000 ∧
      qw t' HI1 k = 0) ∧ (∀ r k, k < 4 → r ≠ LO0 → r ≠ LO1 → r ≠ HI0 → r ≠ HI1 → qw t' r k = qw t r k) ∧
      (∀ r, r ≠ .rax → t'.gpr r = t.gpr r) ∧ t'.mem = t.mem ∧ t'.wr = t.wr ∧ t'.rd = t.rd := by
  unfold idL
  rw [WP.block_append_iff]
  refine wp_vs (vs_xor_self t LO0 LO0) fun t1 v1 => ?_
  refine wp_vs (vs_xor_self t1 LO1 LO1) fun t2 v2 => ?_
  refine wp_vs (vs_xor_self t2 HI1 HI1) fun t3 v3 => WP.block_nil ?_
  rw [WP.block_append_iff]
  refine (mi32_ok t3 .rax 0x40000000).mono fun t4 ⟨a4, k4, m4⟩ => ?_
  refine wp_vs128 (vs128_movq t4 HI0 .rax) fun t5 v5 => ?_
  refine wp_vs (vs_bcq t5 HI0 HI0) fun t6 v6 => WP.block_nil ?_
  have q4 : ∀ r k, qw t4 r k = qw t3 r k := fun r k => by simp only [qw, State.lane, k4.2.1, k4.2.2.1]
  refine ⟨fun k hk => ⟨?_, ?_, ?_, ?_⟩, fun r k hk a b c d => ?_, fun r hr => ?_, ?_, ?_, ?_⟩
  · simp only [v6.qw_eq _ hk, v5.qw_eq _ hk, q4, v3.qw_eq _ hk, v2.qw_eq _ hk, v1.qw_eq _ hk, LO0, HI0, HI1, LO1]
    simp
  · simp only [v6.qw_eq _ hk, v5.qw_eq _ hk, q4, v3.qw_eq _ hk, v2.qw_eq _ hk, LO0, HI0, HI1, LO1]
    simp
  · rw [v6.qw_eq _ hk, ite_eq_left rfl, v5.qw_eq _ (by decide), ite_eq_left rfl, ite_eq_left (by decide), a4]
    rfl
  · simp only [v6.qw_eq _ hk, v5.qw_eq _ hk, q4, v3.qw_eq _ hk, LO0, HI0, HI1, LO1]
    simp
  · rw [v6.qw_eq _ hk, ite_eq_right c, v5.qw_eq _ hk, ite_eq_right c, q4, v3.qw_eq _ hk, ite_eq_right d,
      v2.qw_eq _ hk, ite_eq_right b, v1.qw_eq _ hk, ite_eq_right a]
  · rw [v6.keep.gpr, v5.keep.gpr, k4.1 r (by simpa using hr), v3.keep.gpr, v2.keep.gpr, v1.keep.gpr]
  · rw [v6.keep.mem, v5.keep.mem, m4, v3.keep.mem, v2.keep.mem, v1.keep.mem]
  · rw [v6.keep.wr, v5.keep.wr, k4.2.2.2.2, v3.keep.wr, v2.keep.wr, v1.keep.wr]
  · rw [v6.keep.rd, v5.keep.rd, k4.2.2.2.1, v3.keep.rd, v2.keep.rd, v1.keep.rd]

/-! ## The second group's start -/

/-- The low 32 bits' low `k` bits, as `and r32, imm` leaves them. -/
abbrev lo32m (x : BitVec 64) (c : BitVec 32) : BitVec 64 := (x.setWidth 32 &&& c).setWidth 64

def gA1 (C : Cfg) : List Instr :=
  [.mov .rax (.mem (wsm C C.mo)), .mov .rdx (.mem (wsm C C.x)), .mov .r12 (.reg .rax),
    .alu32 .and .r12 (.imm 0x3ffffff)]

theorem gA1_ok (C : Cfg) {t : State} {base : Addr} {Z : Nat} (hs : Inv52.WSB C t base Z)
    (hmo : C.mo + 8 ≤ Z) (hx : C.x + 8 ≤ Z) :
    WP isa (.block (gA1 C)) t fun t' => t'.gpr .rax = Inv52.wd t.mem base C.mo ∧
      t'.gpr .rdx = Inv52.wd t.mem base C.x ∧ t'.gpr .r12 = lo32m (Inv52.wd t.mem base C.mo) 0x3ffffff ∧
      t'.mem = t.mem ∧ SFr [.rax, .rdx, .r12] t t' := by
  have l0 := Inv52.ws_rw hs hmo
  have l1 := Inv52.ws_rw hs hx
  have v0 := Inv52.wsv hs t.mem C.mo
  have v1 := Inv52.wsv hs t.mem C.x
  irun [gA1, State.load64, Inv52.ea_wsm, l0, l1, v0, v1, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, execAlu32,
    RegUpd.mem_setReg, RegUpd.mem_arithFlags]
  sfr

/-- The first Newton value, `f` in `r12`. -/
theorem nwA0_ok (s : State) :
    WP isa (.block [.lea .r13 { base := .r12, index := some .r12, scale := 2 }, .alu .xor .r13 (.imm 2)]) s
      fun s' => s'.gpr .r13 = Inv52.xi (s.gpr .r12) 0 ∧ s'.mem = s.mem ∧ SFr [.r13] s s' := by
  irun [Inv52.ea_idx, Inv52.xi, Inv52.x0, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

/-- A Newton step, `f` in `r12`. -/
theorem nwA1_ok (s : State) :
    WP isa (.block [.mov .r14 (.reg .r12), .imul .r14 .r13, .neg .r14, .alu .add .r14 (.imm 2), .imul .r13 .r14]) s
      fun s' => s'.gpr .r13 = Inv52.nstep (s.gpr .r12) (s.gpr .r13) ∧ s'.mem = s.mem ∧ SFr [.r13, .r14] s s' := by
  irun [execImul, execNeg, imul_lo, Inv52.nstep, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

theorem newton_flat : (newton .r12 .r13 .r14).flatten =
    ([.lea .r13 { base := .r12, index := some .r12, scale := 2 }, .alu .xor .r13 (.imm 2)] : List Instr) ++
    (([.mov .r14 (.reg .r12), .imul .r14 .r13, .neg .r14, .alu .add .r14 (.imm 2), .imul .r13 .r14] : List Instr) ++
    (([.mov .r14 (.reg .r12), .imul .r14 .r13, .neg .r14, .alu .add .r14 (.imm 2), .imul .r13 .r14] : List Instr) ++
    [.mov .r14 (.reg .r12), .imul .r14 .r13, .neg .r14, .alu .add .r14 (.imm 2), .imul .r13 .r14])) := rfl

/-- `f₀⁻¹` from `r12` into `r13`. -/
theorem newtonA_ok (s : State) :
    WP isa (.block (newton .r12 .r13 .r14).flatten) s
      fun s' => s'.gpr .r13 = Inv52.fiW (s.gpr .r12) ∧ s'.mem = s.mem ∧ SFr [.r13, .r14] s s' := by
  rw [newton_flat, WP.block_append_iff]
  refine (nwA0_ok s).mono fun s1 ⟨a1, m1, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine (nwA1_ok s1).mono fun s2 ⟨a2, m2, k2⟩ => ?_
  rw [WP.block_append_iff]
  refine (nwA1_ok s2).mono fun s3 ⟨a3, m3, k3⟩ => ?_
  refine (nwA1_ok s3).mono fun s4 ⟨a4, m4, k4⟩ => ?_
  have g12 : ∀ u v : State, SFr [.r13, .r14] u v → v.gpr .r12 = u.gpr .r12 := fun u v h => h.1 _ (by decide)
  refine ⟨?_, by rw [m4, m3, m2, m1], ?_⟩
  · rw [a4, a3, a2, a1, g12 _ _ k3, g12 _ _ k2, k1.1 _ (by decide)]; rfl
  · exact ⟨fun r hr => by
      have h1 : r ∉ [Reg.r13] := fun h => hr (by simp at h; simp [h])
      rw [k4.1 r hr, k3.1 r hr, k2.1 r hr, k1.1 r h1],
      by rw [k4.2.1, k3.2.1, k2.2.1, k1.2.1], by rw [k4.2.2.1, k3.2.2.1, k2.2.2.1, k1.2.2.1],
      by rw [k4.2.2.2.1, k3.2.2.2.1, k2.2.2.2.1, k1.2.2.2.1], by rw [k4.2.2.2.2, k3.2.2.2.2, k2.2.2.2.2, k1.2.2.2.2]⟩

def gA2 : List Instr :=
  [.store (fr FI) .r13, .mov .r14 (.reg .r12), .shift .shl .r14 6, .store (fr AOLD) .r14,
    .mov .r14 (.reg .rdx), .alu32 .and .r14 (.imm 0x3ffffff), .store (fr G0) .r14, .shift .shl .r14 7]

theorem gA2_ok {t : State} (hF : FrameOk t) :
    WP isa (.block gA2) t fun t' => t'.gpr .r14 = lo32m (t.gpr .rdx) 0x3ffffff <<< 7 ∧
      t'.mem = ((t.mem.writeW (t.gpr .rdi + BitVec.ofNat 64 FI) (t.gpr .r13)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 AOLD) (t.gpr .r12 <<< 6)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 G0) (lo32m (t.gpr .rdx) 0x3ffffff) ∧ SFr [.r14] t t' := by
  have w0 := fr_wr hF (o := FI) (k := 8) (by decide)
  have w1 := fr_wr hF (o := AOLD) (k := 8) (by decide)
  have w2 := fr_wr hF (o := G0) (k := 8) (by decide)
  have h6 : 1 ≤ 6 ∧ 6 ≤ 63 := by decide
  have h7 : 1 ≤ 7 ∧ 7 ≤ 63 := by decide
  rw [ea_fr] at w0 w1 w2
  irun [gA2, store64_eq, ea_fr, w0, w1, w2, h6, h7, gpr_setMem, wr_setMem, RegUpd.wr_setReg, RegUpd.wr_arithFlags,
    RegUpd.wr_setFlags, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, execAlu32, mem_setMem,
    RegUpd.mem_setReg, RegUpd.mem_arithFlags, RegUpd.mem_setFlags, ne_eq, reduceCtorEq, not_false_eq_true]
  sfr

/-- `B`: `128 g₀ ∨ 2^60` to its slot. -/
theorem gB_ok {t : State} (hF : FrameOk t) :
    WP isa (.block [.alu .or .r14 (.mem (fr K60)), .store (fr BOLD) .r14]) t fun t' =>
      t'.gpr .r14 = t.gpr .r14 ||| sl t.mem (t.gpr .rdi) K60 64 ∧
      t'.mem = t.mem.writeW (t.gpr .rdi + BitVec.ofNat 64 BOLD) (t.gpr .r14 ||| sl t.mem (t.gpr .rdi) K60 64) ∧
      SFr [.r14] t t' := by
  have w0 := fr_wr hF (o := BOLD) (k := 8) (by decide)
  rw [ea_fr] at w0
  have hl : t.load64 (t.gpr .rdi + BitVec.ofNat 64 K60) = some (sl t.mem (t.gpr .rdi) K60 64) := by
    rw [← ea_fr]; exact load64_fr hF (by decide)
  irun [hl, store64_eq, ea_fr, w0, gpr_setMem, wr_setMem, RegUpd.wr_setReg,
    RegUpd.wr_arithFlags, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, mem_setMem, RegUpd.mem_setReg,
    RegUpd.mem_arithFlags, ne_eq, reduceCtorEq, not_false_eq_true]
  sfr

/-- Bits 26 to 89 of a number from its words `d`, `d + 8`, the low one in `r`, to slot `o`. -/
theorem gC_ok (C : Cfg) {t : State} {base : Addr} {Z : Nat} (hs : Inv52.WSB C t base Z) (hF : FrameOk t)
    {d : Nat} (hd : d + 16 ≤ Z) (r : Reg) (hr : r ≠ .r14) {o : Nat} (ho : o + 8 ≤ FRAME) :
    WP isa (.block [.mov .r14 (.mem (wsm C (d + 8))), .shld .r14 r 38, .store (fr o) .r14]) t fun t' =>
      t'.mem = t.mem.writeW (t.gpr .rdi + BitVec.ofNat 64 o)
        (Inv52.wd t.mem base (d + 8) <<< 38 ||| t.gpr r >>> 26) ∧ SFr [.r14] t t' := by
  have w0 := fr_wr hF ho
  rw [ea_fr] at w0
  have l0 := Inv52.ws_rw hs (o := d + 8) (by omega)
  have v0 := Inv52.wsv hs t.mem (d + 8)
  irun [State.load64, Inv52.ea_wsm, l0, v0, store64_eq, ea_fr, w0, gpr_setMem, wr_setMem, RegUpd.wr_setReg,
    RegUpd.wr_arithFlags, RegUpd.wr_setFlags, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags,
    mem_setMem, RegUpd.mem_setReg, RegUpd.mem_arithFlags, RegUpd.mem_setFlags, ne_eq, reduceCtorEq,
    not_false_eq_true, execShld, hr]
  sfr

def gE : List Instr :=
  [.mov .r15 (.reg .rax), .alu32 .and .r15 (.imm 0x1ffffff), .mov .r9 (.reg .r15), .shift .shl .r9 6,
    .mov .r14 (.reg .rdx), .alu32 .and .r14 (.imm 0x1ffffff), .store (fr G0B) .r14, .shift .shl .r14 7]

theorem gE_ok {t : State} (hF : FrameOk t) :
    WP isa (.block gE) t fun t' => t'.gpr .r15 = lo32m (t.gpr .rax) 0x1ffffff ∧
      t'.gpr .r9 = lo32m (t.gpr .rax) 0x1ffffff <<< 6 ∧ t'.gpr .r14 = lo32m (t.gpr .rdx) 0x1ffffff <<< 7 ∧
      t'.mem = t.mem.writeW (t.gpr .rdi + BitVec.ofNat 64 G0B) (lo32m (t.gpr .rdx) 0x1ffffff) ∧
      SFr [.r15, .r9, .r14] t t' := by
  have w0 := fr_wr hF (o := G0B) (k := 8) (by decide)
  have h6 : 1 ≤ 6 ∧ 6 ≤ 63 := by decide
  have h7 : 1 ≤ 7 ∧ 7 ≤ 63 := by decide
  rw [ea_fr] at w0
  irun [gE, store64_eq, ea_fr, w0, h6, h7, gpr_setMem, wr_setMem, RegUpd.wr_setReg, RegUpd.wr_arithFlags,
    RegUpd.wr_setFlags, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, execAlu32, mem_setMem,
    RegUpd.mem_setReg, RegUpd.mem_arithFlags, RegUpd.mem_setFlags, ne_eq, reduceCtorEq, not_false_eq_true]
  sfr

def gF : List Instr :=
  [.alu .or .r14 (.mem (fr K60)), .mov .rcx (.reg .r14), .alu32 .xor .rdx (.reg .rdx), .alu32 .xor .r13 (.reg .r13),
    .mov32 .r14 (.imm 0x4000000), .alu32 .xor .r10 (.reg .r10)]

theorem gF_ok {t : State} (hF : FrameOk t) :
    WP isa (.block gF) t fun t' => t'.gpr .rcx = t.gpr .r14 ||| sl t.mem (t.gpr .rdi) K60 64 ∧
      t'.gpr .rdx = 0 ∧ t'.gpr .r13 = 0 ∧ t'.gpr .r14 = 0x4000000 ∧ t'.gpr .r10 = 0 ∧ t'.mem = t.mem ∧
      SFr [.r14, .rcx, .rdx, .r13, .r10] t t' := by
  have hl : t.load64 (t.gpr .rdi + BitVec.ofNat 64 K60) = some (sl t.mem (t.gpr .rdi) K60 64) := by
    rw [← ea_fr]; exact load64_fr hF (by decide)
  irun [gF, hl, ea_fr, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, execAlu32, RegUpd.mem_setReg,
    RegUpd.mem_arithFlags, ne_eq, reduceCtorEq, not_false_eq_true]
  refine ⟨by simp, by simp, rfl, by simp, ?_⟩
  sfr

/-! ## The update's state, as if its first pieces had run under the identity -/

def vL : List Instr :=
  [vbin .vpxor T0 T0 T0, vbin .vpxor T1 T1 T1,
    vload PP (fr (XV + 32 * (KF - 2))), vshift .psllq PP PP 30, vbinM .vpaddq PP PP (fr (XV + 32 * (KF - 3))),
    vbinM .vpaddq SUM PP (fr BIASV),
    vload PP (fr (XV + 32 * (KF - 1))), vshift .psllq PP PP 30, vbinM .vpaddq NXT PP (fr NEXTB)]

set_option linter.unusedSimpArgs false in
theorem v_ok {t : State} (hF : FrameOk t) :
    WP isa (.block vL) t fun t' => (∀ k, k < 4 → qw t' T0 k = 0 ∧ qw t' T1 k = 0 ∧
      qw t' SUM k = (fq t (XV + 32 * 6) k <<< 30 + fq t (XV + 32 * 5) k) + fq t BIASV k ∧
      qw t' NXT k = fq t (XV + 32 * 7) k <<< 30 + fq t NEXTB k) ∧
      (∀ r k, k < 4 → r ≠ T0 → r ≠ T1 → r ≠ PP → r ≠ SUM → r ≠ NXT → qw t' r k = qw t r k) ∧ VKeep t t' := by
  unfold vL
  refine wp_vs (vs_xor_self t T0 T0) fun t1 v1 => ?_
  refine wp_vs (vs_xor_self t1 T1 T1) fun t2 v2 => ?_
  have k2 := v1.keep.trans v2.keep
  have hF2 : FrameOk t2 := hF.of k2.gpr k2.wr
  refine wp_ex (ex_load t2 PP _ (fr_rw hF2 (by decide))) fun t3 v3 => ?_
  have hF3 : FrameOk t3 := hF2.of v3.keep.gpr v3.keep.wr
  refine wp_vs (vs_sllq t3 PP PP (n := 30) (by decide)) fun t4 v4 => ?_
  have hF4 : FrameOk t4 := hF3.of v4.keep.gpr v4.keep.wr
  refine wp_ex (ex_binM t4 .vpaddq PP PP _ add_lane (fr_rw hF4 (by decide))) fun t5 v5 => ?_
  have hF5 : FrameOk t5 := hF4.of v5.keep.gpr v5.keep.wr
  refine wp_ex (ex_binM t5 .vpaddq SUM PP _ add_lane (fr_rw hF5 (by decide))) fun t6 v6 => ?_
  have hF6 : FrameOk t6 := hF5.of v6.keep.gpr v6.keep.wr
  refine wp_ex (ex_load t6 PP _ (fr_rw hF6 (by decide))) fun t7 v7 => ?_
  have hF7 : FrameOk t7 := hF6.of v7.keep.gpr v7.keep.wr
  refine wp_vs (vs_sllq t7 PP PP (n := 30) (by decide)) fun t8 v8 => ?_
  have hF8 : FrameOk t8 := hF7.of v8.keep.gpr v8.keep.wr
  refine wp_ex (ex_binM t8 .vpaddq NXT PP _ add_lane (fr_rw hF8 (by decide))) fun t9 v9 => WP.block_nil ?_
  have kk := k2.trans (v3.keep.trans (v4.keep.trans (v5.keep.trans (v6.keep.trans (v7.keep.trans
    (v8.keep.trans v9.keep))))))
  have fqs : ∀ (u : State), VKeep t u → ∀ o k, qword256 (u.mem.readW (u.ea (fr o)) 256) k = fq t o k :=
    fun u h o k => by rw [fq_vload, fq_keep h.mem (by rw [h.gpr])]
  have q4 := k2.trans (v3.keep.trans v4.keep)
  have q5 := q4.trans v5.keep
  have q8 := q5.trans (v6.keep.trans (v7.keep.trans v8.keep))
  have q6 := q5.trans v6.keep
  refine ⟨fun k hk => ?_, fun r k hk a b c d e => ?_, kk⟩
  · simp only [v9.qw_eq _ hk, v8.qw_eq _ hk, v7.qw_eq _ hk, v6.qw_eq _ hk, v5.qw_eq _ hk, v4.qw_eq _ hk,
      v3.qw_eq _ hk, v2.qw_eq _ hk, v1.qw_eq _ hk, T0, T1, PP, SUM, NXT, reduceCtorEq, ↓reduceIte, fqs t2 k2,
      fqs t4 q4, fqs t5 q5, fqs t6 q6, fqs t8 q8, KF, Nat.reduceSub, true_and]
    exact ⟨rfl, rfl⟩
  · simp only [v9.qw_eq _ hk, v8.qw_eq _ hk, v7.qw_eq _ hk, v6.qw_eq _ hk, v5.qw_eq _ hk, v4.qw_eq _ hk,
      v3.qw_eq _ hk, v2.qw_eq _ hk, v1.qw_eq _ hk, ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_right d,
      ite_eq_right e]

/-! ## The first update, the identity -/

theorem lo32_zero : lo32 (0 : BitVec 64) = BitVec.ofInt 32 0 := by decide
theorem lo32_hi30 : lo32 (0x40000000 : BitVec 64) = BitVec.ofInt 32 (2 ^ 30) := by decide

theorem rep_s32 {l : Nat → BitVec 64} {X : Int} (h : Rep30 l X) {j : Nat} (hj : j < 13) :
    -2 ^ 31 ≤ limbI l j ∧ limbI l j < 2 ^ 31 := by
  rcases Nat.lt_or_ge j 12 with h' | h'
  · rw [limbI_lt l h']; have := h.low j h'; omega
  · obtain rfl : j = 12 := by omega
    have := h.top; omega

/-- A lane under the identity: no factors `t`, columns `2^30 x_{q+1} + x_q`, its limbs kept. -/
theorem ident_lane (U : UIn) {k : Nat} {X X' Mv : Int} (hX : Rep30 (fun j => U.X j k) X)
    (hX' : Rep30 (fun j => U.X j (k ^^^ 1)) X') (hM : RepM (fun j => U.M j k) Mv) (hLO : U.LO k = 0)
    (hLO' : U.LO' k = 0) (hHI : U.HI k = 0x40000000) (hHI' : U.HI' k = 0)
    {inv : Int} (hinv : U.inv k = wd inv) (hi : 0 ≤ inv ∧ inv < 2 ^ 30)
    (hmde : U.mde k = wd 0 ∨ U.mde k = wd (2 ^ 30 - 1)) :
    U.t0 k = 0 ∧ U.t1 k = 0 ∧
      (∀ j, j < 11 → (U.W k).sum (j + 2) = wd (2 ^ 30 * limbI (fun j => U.X j k) (j + 1) +
        limbI (fun j => U.X j k) j + 2 ^ 62)) ∧
      (∀ p, p < 13 → (U.W k).nxt p = wd (2 ^ 30 * limbI (fun j => U.X j k) p + (2 ^ 62 - 2 ^ 32))) ∧
      (∀ j, j < 11 → (U.W k).sum (j + 2) &&& wd (2 ^ 30 - 1) = U.X j k) := by
  set x := limbI (fun j => U.X j k) with hx
  have s32 : ∀ j, j < 13 → -2 ^ 31 ≤ x j ∧ x j < 2 ^ 31 := fun j hj => rep_s32 hX hj
  have s32' : ∀ j, j < 13 → -2 ^ 31 ≤ limbI (fun j => U.X j (k ^^^ 1)) j ∧
      limbI (fun j => U.X j (k ^^^ 1)) j < 2 ^ 31 := fun j hj => rep_s32 hX' hj
  have z0 : ∀ j, j < 13 → mulS (U.X j k) (U.LO k) = 0 := fun j hj => by
    rw [hLO, mulS_of (lo32_limbI hX.low hj) lo32_zero (s32 j hj) (by norm_num), mul_zero]; rfl
  have z1 : ∀ j, j < 13 → mulS (U.X j (k ^^^ 1)) (U.LO' k) = 0 := fun j hj => by
    rw [hLO', mulS_of (lo32_limbI hX'.low hj) lo32_zero (s32' j hj) (by norm_num), mul_zero]; rfl
  have nx : ∀ p, p < 13 → (U.W k).nxt p = wd (2 ^ 30 * x p + (2 ^ 62 - 2 ^ 32)) := fun p hp => by
    rw [W_nxt, hHI, hHI', mulS_of (lo32_limbI hX.low hp) lo32_hi30 (s32 p hp) (by norm_num),
      mulS_of (lo32_limbI hX'.low hp) lo32_zero (s32' p hp) (by norm_num), add_wd, add_wd]
    congr 1; ring
  have mz : ∀ y, mulS 0 y = 0 := fun y => by simp [mulS, lo32]
  have tw : ∀ q : Int, (2 : Int) ^ 30 ∣ q → mulU (wd (q + 2 ^ 62)) (U.inv k) &&& U.mde k = 0 := by
    intro q hq
    rw [hinv]
    rcases hmde with h | h <;> rw [h]
    · exact t_word0
    · rw [t_word hi]
      have d1 : (2 : Int) ^ 30 ∣ (q + 2 ^ 62) % 2 ^ 32 := by
        rw [Int.emod_def]
        exact dvd_sub (dvd_add hq ⟨2 ^ 32, by norm_num⟩) (dvd_mul_of_dvd_left ⟨4, by norm_num⟩ _)
      rw [Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left d1 _)]; rfl
  have t0 : U.t0 k = 0 := by
    show mulU ((U.W0 k).pp 0 + wd (2 ^ 62)) (U.inv k) &&& U.mde k = 0
    rw [W_pp0', z0 0 (by decide), z1 0 (by decide)]
    simp only [show (0 : BitVec 64) = wd 0 from rfl, add_wd]
    rw [show (0 : Int) + 0 + 2 ^ 62 = 0 + 2 ^ 62 by ring]
    exact tw 0 (dvd_zero _)
  have t1 : U.t1 k = 0 := by
    rw [t1_eq, W_sum0, W_pp0, W_pp1, z0 0 (by decide), z1 0 (by decide), z0 1 (by decide), z1 1 (by decide), t0,
      mz, mz, nx 0 (by decide)]
    simp only [show (0 : BitVec 64) = wd 0 from rfl, add_wd]
    rw [shr_wd (by norm_num) (by norm_num), add_wd,
      show (0 + 0 + 2 ^ 62 + 0 : Int) / 2 ^ 30 + (0 + 0 + 0 + (2 ^ 30 * x 0 + (2 ^ 62 - 2 ^ 32))) =
        2 ^ 30 * x 0 + 2 ^ 62 by norm_num; ring]
    exact tw _ ⟨x 0, rfl⟩
  have lim : ∀ (l : Nat → BitVec 64), (∀ j < 12, (l j).toNat < 2 ^ 30) →
      ∀ j < 12, 0 ≤ limbI l j ∧ limbI l j < 2 ^ 30 := fun l hl j hj => by
    rw [limbI_lt _ hj]; have := hl j hj; omega
  have hl0 : lo32 (U.LO k) = BitVec.ofInt 32 0 := by rw [hLO]; exact lo32_zero
  have hl1 : lo32 (U.LO' k) = BitVec.ofInt 32 0 := by rw [hLO']; exact lo32_zero
  have hh0 : lo32 (U.HI k) = BitVec.ofInt 32 (2 ^ 30) := by rw [hHI]; exact lo32_hi30
  have hh1 : lo32 (U.HI' k) = BitVec.ofInt 32 0 := by rw [hHI']; exact lo32_zero
  have ht0 : lo32 (U.t0 k) = BitVec.ofInt 32 0 := by rw [t0]; exact lo32_zero
  have ht1 : lo32 (U.t1 k) = BitVec.ofInt 32 0 := by rw [t1]; exact lo32_zero
  let L : LIn := ⟨x, limbI (fun j => U.X j (k ^^^ 1)), limbI (fun j => U.M j k), 0, 0, 2 ^ 30, 0, 0, 0⟩
  have hO : (U.W k).Of L := ⟨fun j hj => lo32_limbI hX.low hj, fun j hj => lo32_limbI hX'.low hj,
    fun j hj => lo32_limbI hM.low hj, hl0, hl1, hh0, hh1, ht0, ht1⟩
  have hs : L.Small := ⟨lim (fun j => U.X j k) hX.low, lim (fun j => U.X j (k ^^^ 1)) hX'.low,
    lim (fun j => U.M j k) hM.low, hX.top, hX'.top, hM.top,
    ⟨le_refl _, by norm_num⟩, ⟨le_refl _, by norm_num⟩, ⟨by norm_num, le_refl _⟩, ⟨by norm_num, by norm_num⟩,
    ⟨le_refl _, by norm_num⟩, ⟨le_refl _, by norm_num⟩⟩
  have hf := LIn.fits_of hs
  have xl : ∀ j, j < 12 → 0 ≤ x j ∧ x j < 2 ^ 30 := lim (fun j => U.X j k) hX.low
  have pr : ∀ q, q < 13 → L.prod (q + 1) = 2 ^ 30 * x q := fun q hq => by
    simp only [LIn.prod, LIn.tm, LIn.xs, LIn.ys, LIn.ms, Nat.add_one_sub_one, show q + 1 ≠ 0 by omega, hq,
      ↓reduceIte]
    show 0 * _ + 0 * _ + (0 * _ + 0 * _) + (2 ^ 30 * x q + 0 * _) = _
    ring
  have c0 : L.col 0 = 0 := by
    show L.prod 0 = 0
    simp only [LIn.prod, LIn.tm, ↓reduceIte]
    show 0 * _ + 0 * _ + (0 * _ + 0) + 0 = _
    ring
  have cs : ∀ q, q < 12 → L.col (q + 1) = 2 ^ 30 * x q + (if q = 0 then 0 else x (q - 1)) := by
    intro q
    induction q with
    | zero =>
      intro _
      show L.prod 1 + L.col 0 / 2 ^ 30 = _
      rw [pr 0 (by decide), c0]; simp
    | succ q ih =>
      intro hq
      show L.prod (q + 2) + L.col (q + 1) / 2 ^ 30 = _
      rw [pr (q + 1) (by omega), ih (by omega)]
      have hc : 0 ≤ (if q = 0 then 0 else x (q - 1)) ∧ (if q = 0 then 0 else x (q - 1)) < 2 ^ 30 := by
        split
        · norm_num
        · exact xl (q - 1) (by omega)
      have e : (2 ^ 30 * x q + (if q = 0 then 0 else x (q - 1))) / 2 ^ 30 = x q := by
        rw [add_comm, Int.add_mul_ediv_left _ _ (by norm_num), Int.ediv_eq_zero_of_lt hc.1 hc.2, zero_add]
      rw [e, ite_eq_right (by omega), Nat.add_one_sub_one]
  have sm : ∀ j, j < 11 → (U.W k).sum (j + 2) = wd (2 ^ 30 * x (j + 1) + x j + 2 ^ 62) := fun j hj => by
    rw [LW.sum_eq hO hf (j + 2) (by omega), cs (j + 1) (by omega), ite_eq_right (by omega), Nat.add_one_sub_one]
  refine ⟨t0, t1, sm, nx, fun j hj => ?_⟩
  rw [sm j hj, mask_wd]
  obtain ⟨a0, a1⟩ := xl j (by omega)
  obtain ⟨b0, b1⟩ := xl (j + 1) (by omega)
  have e : (2 ^ 30 * x (j + 1) + x j + 2 ^ 62) % 2 ^ 30 = x j := by omega
  rw [e, hx, limbI_lt _ (by omega)]
  exact VG.Proof.Divstep52.word_of_toNat _

/-! ## The start's lanes as integers -/

theorem digits_sum (V B : Nat) : ∀ n, ∑ j ∈ Finset.range n, V / B ^ j % B * B ^ j = V % B ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [Finset.sum_range_succ, digits_sum V B n, Nat.mod_pow_succ]
    ring

theorem lo32_toInt_small {x : BitVec 64} (h : x.toNat < 2 ^ 30) : (lo32 x).toInt = (x.toNat : Int) := by
  rw [lo32_small h, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The start's limbs of six words of value `V < 2^384`. -/
theorem limbs_rep (w : Nat → BitVec 64) {V : Nat}
    (hV : ∑ k ∈ Finset.range 6, (w k).toNat * (2 ^ 64) ^ k = V) (hlt : V < 2 ^ 384) :
    Rep30 (limbOf w) V ∧ RepM (limbOf w) V := by
  have lv : ∀ j, j < 13 → (limbOf w j).toNat = V / 2 ^ (30 * j) % 2 ^ 30 := fun j hj => by
    rw [limb_val w hj, hV]
  have low : ∀ j < 12, (limbOf w j).toNat < 2 ^ 30 := fun j hj => by
    rw [lv j (by omega)]; exact Nat.mod_lt _ (by norm_num)
  have t12 : (limbOf w 12).toNat < 2 ^ 24 := by
    rw [lv 12 (by decide)]
    have : V / 2 ^ (30 * 12) < 2 ^ 24 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 24 + 30 * 12 = 384 from rfl]; exact hlt
    exact lt_of_le_of_lt (Nat.mod_le _ _) this
  have li : ∀ j, j < 13 → limbI (limbOf w) j = ((V / (2 ^ 30) ^ j % 2 ^ 30 : Nat) : Int) := fun j hj => by
    rcases Nat.lt_or_ge j 12 with h | h
    · rw [limbI_lt _ h, lv j hj, pow_mul]
    · obtain rfl : j = 12 := by omega
      rw [limbI, ite_eq_right (by decide), lo32_toInt_small (by omega), lv 12 (by decide), pow_mul]
  have hval : val (limbI (limbOf w)) = V := by
    unfold val
    rw [Finset.sum_congr rfl fun j hj => by rw [li j (Finset.mem_range.mp hj)]]
    have := digits_sum V (2 ^ 30) 13
    have h390 : (2 : Nat) ^ 384 ≤ 2 ^ (30 * 13) := pow_le_pow_right₀ (by norm_num) (show 384 ≤ 30 * 13 by decide)
    rw [← pow_mul, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt h390)] at this
    exact_mod_cast this
  have l12 : limbI (limbOf w) 12 = ((limbOf w 12).toNat : Int) := by
    rw [limbI, ite_eq_right (by decide), lo32_toInt_small (by omega)]
  exact ⟨⟨low, by rw [l12]; omega, hval⟩, ⟨low, by rw [l12]; omega, hval⟩⟩

/-! ## The first pass's second group's words -/

open VG.Proof.Divstep52 (word_toNat word_of_toNat word_add word_mul word_sub word_shl word_shr sar_word sx32_word)

theorem lo32m_26 (w : BitVec 64) : lo32m w 0x3ffffff = word ((w.toNat : Int) % 2 ^ 26) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth,
    show (0x3ffffff : BitVec 32).toNat = 2 ^ 26 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := word_toNat ((w.toNat : Int) % 2 ^ 26)
  omega

theorem lo32m_25 (w : BitVec 64) : lo32m w 0x1ffffff = word ((w.toNat : Int) % 2 ^ 25) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth,
    show (0x1ffffff : BitVec 32).toNat = 2 ^ 25 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := word_toNat ((w.toNat : Int) % 2 ^ 25)
  omega

theorem shld38 (a b : BitVec 64) :
    (a <<< 38 ||| b >>> 26).toNat = 2 ^ 38 * (a.toNat % 2 ^ 26) + b.toNat / 2 ^ 26 := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have hb : b.toNat / 2 ^ 26 < 2 ^ 38 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]; exact b.isLt
  have ha : a.toNat * 2 ^ 38 % 2 ^ 64 = 2 ^ 38 * (a.toNat % 2 ^ 26) := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 38 * 2 ^ 26 by norm_num, Nat.mul_comm, Nat.mul_mod_mul_left]
  rw [ha, ← Nat.two_pow_add_eq_or_of_lt hb]

/-- The first pass's second group's side work's start (`v₁ = 0`, `r₁ = 2^26`, the first group's
matrix `2^26 I`), from the low words of `m` and `x`. -/
def v0 (M0 M1 X0 X1 : BitVec 64) : V2 :=
  ⟨0, 0x4000000, lo32m M0 0x1ffffff, lo32m M0 0x3ffffff <<< 6, lo32m X0 0x3ffffff <<< 7 ||| 0x1000000000000000,
    lo32m X0 0x3ffffff, Inv52.fiW (lo32m M0 0x3ffffff), lo32m X0 0x1ffffff, M1 <<< 38 ||| M0 >>> 26,
    X1 <<< 38 ||| X0 >>> 26⟩

/-- Bits 26 to 89 of `M` from its two low words. -/
theorem hi26 {M : Int} {M0 M1 : BitVec 64} (e0 : (M0.toNat : Int) = M % 2 ^ 64)
    (e1 : (M1.toNat : Int) = M / 2 ^ 64 % 2 ^ 64) : M1 <<< 38 ||| M0 >>> 26 = word (M / 2 ^ 26) := by
  rw [← word_of_toNat (M1 <<< 38 ||| M0 >>> 26)]
  apply VG.Proof.Divstep52.word_congr
  rw [shld38]
  push_cast
  rw [e0, e1]
  omega

theorem sar_eq (x : Word) (n : Nat) : x.sshiftRight n = VG.Proof.Divstep52.sar x n := rfl

theorem v0_VF {M x : Int} (hMo : M % 2 = 1) {M0 M1 X0 X1 : BitVec 64}
    (e0 : (M0.toNat : Int) = M % 2 ^ 64) (e1 : (M1.toNat : Int) = M / 2 ^ 64 % 2 ^ 64)
    (f0 : (X0.toNat : Int) = x % 2 ^ 64) (f1 : (X1.toNat : Int) = x / 2 ^ 64 % 2 ^ 64) :
    VF x (v0 M0 M1 X0 X1) (VG.Proof.Divstep52.start M x) ⟨2 ^ 26, 0, 0, 2 ^ 26⟩
      (VG.Proof.Divstep52.start M x) := by
  have m26 : lo32m M0 0x3ffffff = word (M % 2 ^ 26) := by rw [lo32m_26, e0]; congr 1; omega
  have m25 : lo32m M0 0x1ffffff = word (M % 2 ^ 25) := by rw [lo32m_25, e0]; congr 1; omega
  have x26 : lo32m X0 0x3ffffff = word (x % 2 ^ 26) := by rw [lo32m_26, f0]; congr 1; omega
  have x25 : lo32m X0 0x1ffffff = word (x % 2 ^ 25) := by rw [lo32m_25, f0]; congr 1; omega
  have fh := hi26 e0 e1
  have gh := hi26 f0 f1
  obtain ⟨i, hi, hd⟩ := Inv52.fi_word (a := M % 2 ^ 26) (by omega)
  obtain ⟨c, hc⟩ := hd
  have y0 : 0 ≤ M % 2 ^ 26 ∧ M % 2 ^ 26 < 2 ^ 26 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have g0 : 0 ≤ x % 2 ^ 26 ∧ x % 2 ^ 26 < 2 ^ 26 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hA : (v0 M0 M1 X0 X1).A = word (64 * (M % 2 ^ 26)) := by
    show lo32m M0 0x3ffffff <<< 6 = _; rw [m26, word_shl]; congr 1; ring
  have hB : (v0 M0 M1 X0 X1).B = word (128 * (x % 2 ^ 26) + 2 ^ 60) := by
    show lo32m X0 0x3ffffff <<< 7 ||| (0x1000000000000000 : BitVec 64) = _
    rw [x26, word_shl, mul_comm, show (2 : Int) ^ 7 * (x % 2 ^ 26) = 128 * (x % 2 ^ 26) by norm_num,
      show (0x1000000000000000 : BitVec 64) = word (2 ^ 60) from rfl, or60' g0.1 g0.2]
  have u1 : (v0 M0 M1 X0 X1).u1 = word (2 ^ 26) := by
    unfold V2.u1 V2.u1p
    rw [hA, m64, Inv52.and_c0', word_shl, show (v0 M0 M1 X0 X1).v1 = word 0 from rfl,
      show (v0 M0 M1 X0 X1).g0 = lo32m X0 0x3ffffff from rfl, x26, word_mul, word_sub,
      show (v0 M0 M1 X0 X1).fi = Inv52.fiW (lo32m M0 0x3ffffff) from rfl, m26, hi, word_mul, sx_sx32]
    refine sx32_word ⟨2 ^ 34 * c, ?_⟩ (by norm_num) (by norm_num)
    linear_combination (2 : Int) ^ 26 * hc
  have q1 : (v0 M0 M1 X0 X1).q1 = word 0 := by
    unfold V2.q1 V2.q1p
    rw [hB, m128, show 128 * (x % 2 ^ 26) + 2 ^ 60 = 128 * (x % 2 ^ 26 + 2 ^ 53) + 0 by ring,
      Inv52.and_80' _ _ (le_refl _) (by norm_num), word_shl,
      show (v0 M0 M1 X0 X1).r1 = word (2 ^ 26) from rfl, show (v0 M0 M1 X0 X1).g0 = lo32m X0 0x3ffffff from rfl,
      x26, word_mul, word_sub, show (v0 M0 M1 X0 X1).fi = Inv52.fiW (lo32m M0 0x3ffffff) from rfl, m26, hi,
      word_mul, sx_sx32]
    refine sx32_word ⟨2 ^ 47 * i, ?_⟩ (by norm_num) (by norm_num)
    ring
  have ev1 : (v0 M0 M1 X0 X1).v1 = word 0 := rfl
  have er1 : (v0 M0 M1 X0 X1).r1 = word (2 ^ 26) := rfl
  have efh : (v0 M0 M1 X0 X1).fh = word (M / 2 ^ 26) := fh
  have egh : (v0 M0 M1 X0 X1).gh = word (x / 2 ^ 26) := gh
  refine ⟨m25, x25, ?_, ?_, u1, ev1, q1, er1, ⟨by norm_num, by norm_num⟩, by simp [VG.Proof.Divstep52.start],
    by simp [VG.Proof.Divstep52.start], fun hx0 => ⟨by simp [VG.Proof.Divstep52.start, hx0], rfl, rfl⟩⟩
  · unfold V2.ka
    rw [hA, sar_eq, sar_word (by omega) (by omega), ev1, word_shl, word_sub, u1, efh, egh, word_mul, word_mul,
      word_add, word_add]
    congr 1
    show 64 * (M % 2 ^ 26) / 2 ^ 6 - 0 * 2 ^ 27 + 2 ^ 26 * (M / 2 ^ 26) + 0 * (x / 2 ^ 26) = M
    omega
  · unfold V2.kd
    rw [hB, sar_eq, sar_word (by omega) (by omega), er1, word_shl, word_sub, q1, efh, egh, word_mul, word_mul,
      word_add, word_add]
    congr 1
    show (128 * (x % 2 ^ 26) + 2 ^ 60) / 2 ^ 7 - 2 ^ 26 * 2 ^ 27 + 0 * (M / 2 ^ 26) + 2 ^ 26 * (x / 2 ^ 26) = x
    omega

/-! ## The chunks that write the frame, writing only the working area -/

theorem cstA_n {t : State} (hF : FrameOk t) (hrax : t.gpr .rax = 0x4000000000000000) :
    WP isa (.block cstA) t fun t' => ((∀ k, k < 4 → fq t' BIASV k = 0x4000000000000000 ∧
      fq t' NEXTB k = 0x3fffffff00000000 ∧ fq t' MASKV k = 0x3fffffff ∧
      fq t' MASKDE k = (if k < 2 then 0 else 0x3fffffff)) ∧ t'.gpr .rdx = 0x3fffffff ∧
      (∀ r, r ≠ .rax → r ≠ .rdx → t'.gpr r = t.gpr r) ∧
      ∀ o k, k < 4 → (o + 32 ≤ BIASV ∨ MASKDE + 32 ≤ o) → o < 2 ^ 32 → fq t' o k = fq t o k) ∧
      t'.rd = t.rd ∧ t'.wr = t.wr ∧ Frame [area30 t] t.mem t'.mem :=
  narrow30 rfl hF (cstA_ok (frameOk_narrow t) hrax) fun _ ⟨a, b, c, _, d⟩ => ⟨a, b, c, d⟩

theorem cstB_n (C : Cfg) {t : State} {base : Addr} {Z : Nat} (hs : Inv52.WSB C t base Z) (hF : FrameOk t)
    (hmi : C.minv + 8 ≤ Z) (hrdx : t.gpr .rdx = 0x3fffffff) (hmv : ∀ k, k < 4 → fq t MASKV k = 0x3fffffff) :
    WP isa (.block (cstB C)) t fun t' => ((∀ k, k < 4 →
      fq t' INVDE k = (if k < 2 then 0 else Inv52.wd t.mem base C.minv &&& 0x3fffffff) ∧
      qw t' MASK k = 0x3fffffff) ∧ (∀ r, r ≠ .rax → t'.gpr r = t.gpr r) ∧
      ∀ o k, k < 4 → (o + 32 ≤ INVDE ∨ INVDE + 32 ≤ o) → o < 2 ^ 32 → fq t' o k = fq t o k) ∧
      t'.rd = t.rd ∧ t'.wr = t.wr ∧ Frame [area30 t] t.mem t'.mem := by
  obtain ⟨r, hr, hc⟩ := Inv52.ws_rw hs hmi
  exact narrow30 rfl hF (cstB_ok C hs.rdi ⟨r, List.mem_append_left _ hr, hc⟩ (frameOk_narrow t) hrdx hmv)
    fun _ ⟨a, b, _, d⟩ => ⟨a, b, d⟩

theorem inr_narrow {t : State} {a : Addr} {n : Nat} (h : InRegions (t.rd ++ t.wr) a n) :
    InRegions ((t.withRegions (t.rd ++ t.wr) [area30 t]).rd ++ (t.withRegions (t.rd ++ t.wr) [area30 t]).wr) a n := by
  obtain ⟨r, hr, hc⟩ := h
  exact ⟨r, List.mem_append_left _ hr, hc⟩

def lanesL (C : Cfg) : List Instr := (List.range 6).flatMap (wordLanes C) ++ (List.range 13).flatMap limbLanes

theorem lanes_n (C : Cfg) {t : State} (hF : FrameOk t) (hM : ∀ k, k < 4 → qw t MASK k = 0x3fffffff)
    (hrd : ∀ i, i < 6 → InRegions (t.rd ++ t.wr) (t.ea (wsm C (C.mo + 8 * i))) 8 ∧
      InRegions (t.rd ++ t.wr) (t.ea (wsm C (C.x + 8 * i))) 8 ∧ InRegions (t.rd ++ t.wr) (t.ea (wsm C (C.st + 8 * i))) 8) :
    WP isa (.block (lanesL C)) t fun t' => (t'.gpr = t.gpr ∧ ∀ k, k < 4 →
        (∀ j, j < 13 → fq t' (XV + 32 * j) k = limbOf (fun i => startW C t i k) j ∧
          fq t' (MV + 32 * j) k = limbOf (fun i => startW C t i 0) j) ∧
        (∀ o, (o + 32 ≤ XV ∨ XV + 32 * 13 ≤ o) → (o + 32 ≤ MV ∨ MV + 32 * 13 ≤ o) → o < 2 ^ 32 →
          fq t' o k = fq t o k) ∧
        ∀ r, r ≠ .xmm0 → r ≠ .xmm1 → r ≠ .xmm8 → (∀ i, i < 6 → r ≠ vr (2 + i)) → qw t' r k = qw t r k) ∧
      t'.rd = t.rd ∧ t'.wr = t.wr ∧ Frame [area30 t] t.mem t'.mem :=
  narrow30 rfl hF (startLanes_ok C _ (frameOk_narrow t) hM fun i hi =>
    ⟨inr_narrow (hrd i hi).1, inr_narrow (hrd i hi).2.1, inr_narrow (hrd i hi).2.2⟩) fun _ ⟨mk, h⟩ => ⟨mk.gpr, h⟩

theorem hdr_n (C : Cfg) {t : State} (hF : FrameOk t) :
    WP isa (.block (hdrL C)) t fun t' => ((∀ r, r ≠ .rax → t'.gpr r = t.gpr r) ∧ t'.xmm = t.xmm ∧
      t'.ymmHi = t.ymmHi ∧ t'.gpr .rax = 0x4000000000000000 ∧
      t'.mem = ((((((t.mem.writeW (t.gpr .rdi + BitVec.ofNat 64 SAV) (t.gpr .rbx)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 (SAV + 8)) (t.gpr .r12)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 (SAV + 16)) (t.gpr .r13)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 (SAV + 24)) (t.gpr .r15)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 CNT) ((BitVec.ofNat 32 C.passes).signExtend 64)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 MASK33) (0x1ffffffff : BitVec 64)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 K60) (0x1000000000000000 : BitVec 64)) ∧
      t'.rd = t.rd ∧ t'.wr = t.wr ∧ Frame [area30 t] t.mem t'.mem :=
  narrow30 rfl hF (hdr_ok C (frameOk_narrow t)) fun _ ⟨k, a, m⟩ =>
    ⟨fun r hr => k.1 r (by simpa using hr), k.2.1, k.2.2.1, a, m⟩

/-! ## The start, chunk by chunk -/

def adiL (C : Cfg) : List Instr := [.alu .add .rdi (.imm (BitVec.ofNat 32 C.fb))]

def gCL (C : Cfg) (d : Nat) (r : Reg) (o : Nat) : List Instr :=
  [.mov .r14 (.mem (wsm C (d + 8))), .shld .r14 r 38, .store (fr o) .r14]

theorem start_eq (C : Cfg) : start C = adiL C ++ (hdrL C ++ (cstA ++ (cstB C ++ (lanesL C ++ (idL ++
    (gA1 C ++ ((newton .r12 .r13 .r14).flatten ++ (gA2 ++ (([.alu .or .r14 (.mem (fr K60)), .store (fr BOLD) .r14] :
      List Instr) ++ (gCL C C.mo .rax FH ++ (gCL C C.x .rdx GH ++ (gE ++ (gF ++ vL))))))))))))) := by
  simp only [start, adiL, hdrL, cstA, cstB, lanesL, idL, gA1, gA2, gCL, gE, gF, vL, List.append_assoc,
    List.cons_append, List.nil_append, fh_B, fh_c]

/-! ## The first update -/

/-- The first update: lane `k`'s words `lw k`, the identity, `-1/m mod 2^30` from the word `mi`. -/
def U0 (lw : Nat → Nat → BitVec 64) (mi : BitVec 64) : UIn where
  X j k := limbOf (lw k) j
  M j _ := limbOf (lw 0) j
  LO _ := 0
  LO' _ := 0
  HI _ := 0x40000000
  HI' _ := 0
  inv k := if k < 2 then 0 else mi &&& 0x3fffffff
  mde k := if k < 2 then 0 else 0x3fffffff

/-- The identity scaled to `2^51`. -/
def T0m : Mat := ⟨2 ^ 51, 0, 0, 2 ^ 51⟩

theorem U0_mtx (lw : Nat → Nat → BitVec 64) (mi : BitVec 64) : Mtx (U0 lw mi) T0m := by
  refine ⟨⟨by norm_num [T0m], by norm_num [T0m]⟩, fun k hk => ?_⟩
  unfold Inv52.own Inv52.across
  rcases Nat.mod_two_eq_zero_or_one k with e | e <;> simp only [e, ↓reduceIte, one_ne_zero] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [U0, T0m] <;> decide

theorem inv_low {mi m0 : BitVec 64} (h : mi.toNat * m0.toNat % 2 ^ 64 = 2 ^ 64 - 1) :
    ((mi &&& 0x3fffffff).toNat : Int) * ((m0.toNat % 2 ^ 30 : Nat) : Int) % 2 ^ 30 = 2 ^ 30 - 1 := by
  rw [BitVec.toNat_and, show (0x3fffffff : BitVec 64).toNat = 2 ^ 30 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : mi.toNat * m0.toNat % 2 ^ 30 = 2 ^ 30 - 1 := by
    have := Nat.mod_mod_of_dvd (mi.toNat * m0.toNat) (show 2 ^ 30 ∣ 2 ^ 64 by norm_num)
    rw [← this, h]; norm_num
  have : mi.toNat % 2 ^ 30 * (m0.toNat % 2 ^ 30) % 2 ^ 30 = 2 ^ 30 - 1 := by
    rw [← Nat.mul_mod, h2]
  have h3 : ((mi.toNat % 2 ^ 30 * (m0.toNat % 2 ^ 30) % 2 ^ 30 : Nat) : Int) = 2 ^ 30 - 1 := by
    rw [this]; norm_num
  push_cast at h3
  exact h3

theorem U0_consts (lw : Nat → Nat → BitVec 64) (mi : BitVec 64) {M : Nat} (hM : RepM (limbOf (lw 0)) M)
    (hmi : mi.toNat * (lw 0 0).toNat % 2 ^ 64 = 2 ^ 64 - 1) : Consts M (U0 lw mi) := by
  intro k hk
  refine ⟨hM, ?_⟩
  rcases Nat.lt_or_ge k 2 with h | h
  · exact Or.inl ⟨h, by simp only [U0, h, ↓reduceIte]; rfl⟩
  · refine Or.inr ⟨h, by simp only [U0, show ¬k < 2 by omega, ↓reduceIte]; rfl, ((mi &&& 0x3fffffff).toNat : Int),
      by simp only [U0, show ¬k < 2 by omega, ↓reduceIte]; exact (VG.Proof.Divstep52.word_of_toNat _).symm,
      by positivity, ?_, ?_⟩
    · have := (mi &&& 0x3fffffff).isLt
      rw [BitVec.toNat_and, show (0x3fffffff : BitVec 64).toNat = 2 ^ 30 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      exact_mod_cast Nat.mod_lt _ (by norm_num)
    · rw [limbI_lt _ (by decide)]
      show _ * (((limbOf (lw 0) 0).toNat : Nat) : Int) % _ = _
      have e : (limbOf (lw 0) 0).toNat = (lw 0 0).toNat % 2 ^ 30 := by
        unfold limbOf; simp only [Nat.mul_zero, Nat.zero_div, Nat.zero_mod, ↓reduceIte]
        rw [BitVec.toNat_and, show (0x3fffffff : BitVec 64).toNat = 2 ^ 30 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      rw [e]
      exact inv_low hmi

theorem U0_LInv (lw : Nat → Nat → BitVec 64) (mi : BitVec 64) {M x st : Nat}
    (h0 : ∑ i ∈ Finset.range 6, (lw 0 i).toNat * (2 ^ 64) ^ i = M)
    (h1 : ∑ i ∈ Finset.range 6, (lw 1 i).toNat * (2 ^ 64) ^ i = x)
    (h2 : ∑ i ∈ Finset.range 6, (lw 2 i).toNat * (2 ^ 64) ^ i = 0)
    (h3 : ∑ i ∈ Finset.range 6, (lw 3 i).toNat * (2 ^ 64) ^ i = st)
    (hMb : M < 2 ^ 384) (hxM : x < M) (hstM : st < M) (hmi : mi.toNat * (lw 0 0).toNat % 2 ^ 64 = 2 ^ 64 - 1) :
    LInv M x st M (U0 lw mi) T0m (VG.Proof.Divstep52.start M x) := by
  obtain ⟨r0, m0⟩ := limbs_rep (lw 0) h0 hMb
  obtain ⟨r1, -⟩ := limbs_rep (lw 1) h1 (by omega)
  obtain ⟨r2, -⟩ := limbs_rep (lw 2) h2 (by positivity)
  obtain ⟨r3, -⟩ := limbs_rep (lw 3) h3 (by omega)
  refine ⟨fun k => [(M : Int), x, 0, st].getD k 0, U0_consts lw mi m0 hmi, U0_mtx lw mi, fun k hk => ?_,
    by simp, by simp; omega, by simp, by simp; omega, by simp [T0m, VG.Proof.Divstep52.start],
    by simp [T0m, VG.Proof.Divstep52.start], ⟨-(st : Int), by simp; ring⟩, ⟨0, by simp⟩, fun hx => ⟨by simp [hx], by simp, rfl, rfl⟩⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · exact r0
  · exact r1
  · exact r2
  · exact r3

theorem adi30_ok (C : Cfg) {base : Addr} {Z : Nat} {s : State} (hdi : s.gpr .rdi = base)
    (hw : (⟨base, Z⟩ : Region) ∈ s.wr) (hn : base.toNat + Z ≤ 2 ^ 64) (hZ : C.fb + FRAME ≤ Z)
    (hfb : C.fb < 2 ^ 31) :
    WP isa (.block (adiL C)) s fun t => WS30 C t base Z ∧ (∀ r, r ≠ .rdi → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧
      t.xmm = s.xmm ∧ t.ymmHi = s.ymmHi ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  unfold adiL
  irun
  refine ⟨⟨⟨?_, ?_, hn⟩, hZ⟩, fun r hr => by simp only [hr, ↓reduceIte], by and_intros <;> rfl⟩
  · simp only [RegUpd.gpr_setReg, ↓reduceIte, hdi, Inv52.sx_fb hfb]
  · simp only [RegUpd.wr_setReg, RegUpd.wr_arithFlags]; exact hw

/-! ## The start's first part: the header, the constants and the lanes -/

/-- Lane `k`'s word `i` of the start: of `m`, `x`, `0`, `st`. -/
def lw (C : Cfg) (m : Mem) (base : Addr) (k i : Nat) : BitVec 64 :=
  if k = 0 then Inv52.Wb m base C.mo i else if k = 1 then Inv52.Wb m base C.x i else if k = 2 then 0
  else Inv52.Wb m base C.st i

theorem area_contains (t : State) {o : Nat} (ho : o + 8 ≤ FRAME) :
    (area30 t).Contains (t.gpr .rdi + BitVec.ofNat 64 o) 8 :=
  Offset.contains_base _ ho (by simp only [FRAME] at ho; omega)

theorem frame_w {t : State} {m m' : Mem} (h : Frame [area30 t] m m') {o : Nat} (ho : o + 8 ≤ FRAME)
    (v : BitVec 64) : Frame [area30 t] m (m'.writeW (t.gpr .rdi + BitVec.ofNat 64 o) v) :=
  h.writeW (List.mem_singleton_self _) v (area_contains t ho)

/-- What the start's first part leaves, from `t1`. -/
structure PA (C : Cfg) (base : Addr) (t1 t : State) : Prop where
  rdi : t.gpr .rdi = t1.gpr .rdi
  gpr : ∀ r, r ≠ .rax → r ≠ .rdx → t.gpr r = t1.gpr r
  rd : t.rd = t1.rd
  wr : t.wr = t1.wr
  fr : Frame [area30 t1] t1.mem t.mem
  sav : sl t.mem (t1.gpr .rdi) SAV 64 = t1.gpr .rbx ∧ sl t.mem (t1.gpr .rdi) (SAV + 8) 64 = t1.gpr .r12 ∧
    sl t.mem (t1.gpr .rdi) (SAV + 16) 64 = t1.gpr .r13 ∧ sl t.mem (t1.gpr .rdi) (SAV + 24) 64 = t1.gpr .r15
  cnt : sl t.mem (t1.gpr .rdi) CNT 64 = (BitVec.ofNat 32 C.passes).signExtend 64
  m33 : sl t.mem (t1.gpr .rdi) MASK33 64 = 0x1ffffffff
  k60 : sl t.mem (t1.gpr .rdi) K60 64 = 0x1000000000000000
  cv : ∀ k, k < 4 → fq t BIASV k = 0x4000000000000000 ∧ fq t NEXTB k = 0x3fffffff00000000 ∧
    fq t MASKDE k = (if k < 2 then 0 else 0x3fffffff) ∧
    fq t INVDE k = (if k < 2 then 0 else Inv52.wd t1.mem base C.minv &&& 0x3fffffff) ∧ qw t MASK k = 0x3fffffff
  lanes : ∀ k, k < 4 → ∀ j, j < 13 → fq t (XV + 32 * j) k = limbOf (lw C t1.mem base k) j ∧
    fq t (MV + 32 * j) k = limbOf (lw C t1.mem base 0) j

/-- A word of the working space apart from the working area, through code writing only it. -/
theorem wd_fr {C : Cfg} {t1 : State} {base : Addr} {Z : Nat} (hs : WS30 C t1 base Z) {m : Mem}
    (h : Frame [area30 t1] t1.mem m) {d : Nat} (hd : d + 8 ≤ Z) (a : d + 8 ≤ C.fb ∨ C.fb + FRAME ≤ d) :
    Inv52.wd m base d = Inv52.wd t1.mem base d := wd_frame30 h (dj30_of hs hd a)

set_option linter.unusedSimpArgs false in
theorem preA_ok (C : Cfg) {t1 : State} {base : Addr} {Z : Nat} (hs : WS30 C t1 base Z) (hmo : C.mo + 48 ≤ Z)
    (hx : C.x + 48 ≤ Z) (hst : C.st + 48 ≤ Z) (hmi8 : C.minv + 8 ≤ Z)
    (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (ax : C.x + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.x)
    (ast : C.st + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.st) (ami : C.minv + 8 ≤ C.fb ∨ C.fb + FRAME ≤ C.minv) :
    WP isa (.block (hdrL C ++ (cstA ++ (cstB C ++ lanesL C)))) t1 (PA C base t1) := by
  have hF1 := hs.frame
  rw [WP.block_append_iff]
  refine (hdr_n C hF1).mono fun t2 ⟨⟨g2, x2, y2, a2, m2⟩, rd2, wr2, fr2⟩ => ?_
  have di2 : t2.gpr .rdi = t1.gpr .rdi := g2 _ (by decide)
  have hs2 : WS30 C t2 base Z := hs.of di2 wr2
  rw [WP.block_append_iff]
  refine (cstA_n hs2.frame a2).mono fun t3 ⟨⟨v3, d3, g3, f3⟩, rd3, wr3, fr3⟩ => ?_
  have di3 : t3.gpr .rdi = t1.gpr .rdi := by rw [g3 _ (by decide) (by decide), di2]
  have hs3 : WS30 C t3 base Z := hs.of di3 (wr3.trans wr2)
  have ar2 : area30 t2 = area30 t1 := by unfold area30; rw [di2]
  have ar3 : area30 t3 = area30 t1 := by unfold area30; rw [di3]
  rw [ar2] at fr3
  have fr23 := fr2.trans fr3
  rw [WP.block_append_iff]
  refine (cstB_n C hs3.toWSB hs3.frame hmi8 d3 fun k hk => (v3 k hk).2.2.1).mono
    fun t4 ⟨⟨v4, g4, f4⟩, rd4, wr4, fr4⟩ => ?_
  have di4 : t4.gpr .rdi = t1.gpr .rdi := by rw [g4 _ (by decide), di3]
  have hs4 : WS30 C t4 base Z := hs.of di4 (wr4.trans (wr3.trans wr2))
  rw [ar3] at fr4
  have fr24 := fr23.trans fr4
  have hmv : Inv52.wd t3.mem base C.minv = Inv52.wd t1.mem base C.minv := wd_fr hs fr23 hmi8 ami
  have rdw : ∀ o, o + 8 ≤ Z → InRegions (t4.rd ++ t4.wr) (t4.ea (wsm C o)) 8 := fun o ho => by
    rw [Inv52.ea_wsm]; exact Inv52.ws_rw hs4.toWSB ho
  refine (lanes_n C hs4.frame (fun k hk => (v4 k hk).2)
    fun i hi => ⟨rdw _ (by omega), rdw _ (by omega), rdw _ (by omega)⟩).mono
    fun t5 ⟨⟨g5, h5⟩, rd5, wr5, fr5⟩ => ?_
  have ar4 : area30 t4 = area30 t1 := by unfold area30; rw [di4]
  rw [ar4] at fr5
  have di5 : t5.gpr .rdi = t1.gpr .rdi := by rw [g5, di4]
  -- 8-byte slots below the constants, kept since the header
  have keep : ∀ o k, k < 4 → (o = 0 ∨ o = 160 ∨ o = 1248) → fq t5 o k = fq t2 o k := fun o k hk ho => by
    have o1 : o + 32 ≤ XV ∨ XV + 32 * 13 ≤ o := by simp only [XV]; omega
    have o2 : o + 32 ≤ MV ∨ MV + 32 * 13 ≤ o := by simp only [MV]; omega
    rw [(h5 k hk).2.1 o o1 o2 (by omega), f4 o k hk (by simp only [INVDE]; omega) (by omega),
      f3 o k hk (by simp only [BIASV, MASKDE]; omega) (by omega)]
  have sl5 : ∀ o k, k < 4 → (o = 0 ∨ o = 160 ∨ o = 1248) →
      sl t5.mem (t1.gpr .rdi) (o + 8 * k) 64 = sl t2.mem (t1.gpr .rdi) (o + 8 * k) 64 := fun o k hk ho => by
    have e := keep o k hk ho
    rw [fq_sl _ _ hk, fq_sl _ _ hk, di5, di2] at e
    exact e
  have ew : ∀ i, i < 6 → ∀ b, b + 48 ≤ Z → (b + 48 ≤ C.fb ∨ C.fb + FRAME ≤ b) →
      t4.mem.readW (t4.ea (wsm C (b + 8 * i))) 64 = Inv52.Wb t1.mem base b i := fun i hi b hb ab => by
    rw [Inv52.ea_wsm, Inv52.wsv hs4.toWSB, wd_fr hs fr24 (by omega) (by omega)]; rfl
  refine ⟨di5, fun r a b => ?_, by rw [rd5, rd4, rd3, rd2], by rw [wr5, wr4, wr3, wr2], fr24.trans fr5,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun k hk => ?_, fun k hk j hj => ?_⟩
  · rw [g5, g4 r a, g3 r a b, g2 r a]
  · rw [show SAV = 1248 + 8 * 0 from rfl, sl5 1248 0 (by decide) (by decide), m2]
    simp (disch := decide) only [SAV, CNT, MASK33, K60, Nat.reduceAdd, Nat.reduceMul, sl_wself, sl_write64]
  · rw [show SAV + 8 = 1248 + 8 * 1 from rfl, sl5 1248 1 (by decide) (by decide), m2]
    simp (disch := decide) only [SAV, CNT, MASK33, K60, Nat.reduceAdd, Nat.reduceMul, sl_wself, sl_write64]
  · rw [show SAV + 16 = 1248 + 8 * 2 from rfl, sl5 1248 2 (by decide) (by decide), m2]
    simp (disch := decide) only [SAV, CNT, MASK33, K60, Nat.reduceAdd, Nat.reduceMul, sl_wself, sl_write64]
  · rw [show SAV + 24 = 1248 + 8 * 3 from rfl, sl5 1248 3 (by decide) (by decide), m2]
    simp (disch := decide) only [SAV, CNT, MASK33, K60, Nat.reduceAdd, Nat.reduceMul, sl_wself, sl_write64]
  · rw [show CNT = 0 + 8 * 1 from rfl, sl5 0 1 (by decide) (by decide), m2]
    simp (disch := decide) only [SAV, CNT, MASK33, K60, Nat.reduceAdd, Nat.reduceMul, sl_wself, sl_write64]
  · rw [show MASK33 = 160 + 8 * 0 from rfl, sl5 160 0 (by decide) (by decide), m2]
    simp (disch := decide) only [SAV, CNT, MASK33, K60, Nat.reduceAdd, Nat.reduceMul, sl_wself, sl_write64]
  · rw [show K60 = 0 + 8 * 0 from rfl, sl5 0 0 (by decide) (by decide), m2]
    simp (disch := decide) only [SAV, CNT, MASK33, K60, Nat.reduceAdd, Nat.reduceMul, sl_wself, sl_write64]
  · have q1 : ∀ o, (o + 32 ≤ INVDE ∨ INVDE + 32 ≤ o) → o + 32 ≤ XV → fq t5 o k = fq t3 o k := fun o a b => by
      rw [(h5 k hk).2.1 o (.inl b) (.inl (by simp only [MV, XV] at b ⊢; omega)) (by simp only [XV] at b; omega),
        f4 o k hk a (by simp only [XV] at b; omega)]
    obtain ⟨b1, b2, -, b4⟩ := v3 k hk
    refine ⟨by rw [q1 _ (by decide) (by decide), b1], by rw [q1 _ (by decide) (by decide), b2],
      by rw [q1 _ (by decide) (by decide), b4], ?_, ?_⟩
    · rw [(h5 k hk).2.1 _ (by decide) (by decide) (by decide), (v4 k hk).1, hmv]
    · rw [(h5 k hk).2.2 _ (by decide) (by decide) (by decide) fun i hi => ((vr_ne i hi).2.2.2.1).symm]
      exact (v4 k hk).2
  · obtain ⟨l1, l2⟩ := (h5 k hk).1 j hj
    have e : ∀ k', k' < 4 → ∀ i, i < 6 → startW C t4 i k' = lw C t1.mem base k' i := fun k' hk' i hi => by
      unfold startW lw
      rcases (by omega : k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3) with rfl | rfl | rfl | rfl
      · simp only [↓reduceIte]; exact ew i hi _ hmo amo
      · simp only [↓reduceIte, one_ne_zero]; exact ew i hi _ hx ax
      · simp only [↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      · simp only [↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, show (3 : Nat) ≠ 2 by decide]
        exact ew i hi _ hst ast
    rw [l1, l2, limbOf_congr (fun i hi => e k hk i hi) hj, limbOf_congr (fun i hi => e 0 (by decide) i hi) hj]
    exact ⟨rfl, rfl⟩

/-! ## The start's second part: the identity and the second group's start -/

/-- What the start's second part leaves, from `t5`. -/
structure PB (C : Cfg) (base : Addr) (t5 t : State) : Prop where
  rdi : t.gpr .rdi = t5.gpr .rdi
  keep : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .r12 → r ≠ .r13 → r ≠ .r14 → r ≠ .r15 → r ≠ .r9 → r ≠ .rcx → r ≠ .r10 →
    t.gpr r = t5.gpr r
  rd : t.rd = t5.rd
  wr : t.wr = t5.wr
  fr : Frame [area30 t5] t5.mem t.mem
  lo : ∀ k, k < 4 → qw t LO0 k = 0 ∧ qw t LO1 k = 0 ∧ qw t HI0 k = 0x40000000 ∧ qw t HI1 k = 0
  qv : ∀ r k, k < 4 → r ≠ LO0 → r ≠ LO1 → r ≠ HI0 → r ≠ HI1 → qw t r k = qw t5 r k
  fqk : ∀ o k, k < 4 → BIASV ≤ o → o < 2 ^ 32 → fq t o k = fq t5 o k
  mem : t.mem = ((((((t5.mem.writeW (t5.gpr .rdi + BitVec.ofNat 64 FI)
      (Inv52.fiW (lo32m (Inv52.wd t5.mem base C.mo) 0x3ffffff))).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 AOLD) (lo32m (Inv52.wd t5.mem base C.mo) 0x3ffffff <<< 6)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 G0) (lo32m (Inv52.wd t5.mem base C.x) 0x3ffffff)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 BOLD)
        (lo32m (Inv52.wd t5.mem base C.x) 0x3ffffff <<< 7 ||| sl t5.mem (t5.gpr .rdi) K60 64)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 FH)
        (Inv52.wd t5.mem base (C.mo + 8) <<< 38 ||| Inv52.wd t5.mem base C.mo >>> 26)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 GH)
        (Inv52.wd t5.mem base (C.x + 8) <<< 38 ||| Inv52.wd t5.mem base C.x >>> 26)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 G0B) (lo32m (Inv52.wd t5.mem base C.x) 0x1ffffff)
  r9 : t.gpr .r9 = lo32m (Inv52.wd t5.mem base C.mo) 0x1ffffff <<< 6
  rcx : t.gpr .rcx = lo32m (Inv52.wd t5.mem base C.x) 0x1ffffff <<< 7 ||| sl t5.mem (t5.gpr .rdi) K60 64
  rdx : t.gpr .rdx = 0
  r13 : t.gpr .r13 = 0
  r14 : t.gpr .r14 = 0x4000000
  r10 : t.gpr .r10 = 0
  r15 : t.gpr .r15 = lo32m (Inv52.wd t5.mem base C.mo) 0x1ffffff

theorem fq_w (m : Mem) (sp : Addr) (v : BitVec 64) {e o : Nat} (he : e + 8 ≤ BIASV) (ho : BIASV ≤ o)
    (ho' : o < 2 ^ 32) (k : Nat) : qword256 (sl (m.writeW (sp + BitVec.ofNat 64 e) v) sp o 256) k =
      qword256 (sl m sp o 256) k := by
  rw [sl_write _ _ _ (by decide) (by omega) (by simp only [BIASV] at he; omega) (.inr (by omega))]

theorem sfr_rdi {rs : List Reg} {t t' : State} (h : SFr rs t t') (hr : Reg.rdi ∉ rs) : t'.gpr .rdi = t.gpr .rdi :=
  h.1 _ hr

theorem qw_sfr {rs : List Reg} {t t' : State} (h : SFr rs t t') (r : XReg) (k : Nat) : qw t' r k = qw t r k := by
  simp only [qw, State.lane, h.2.1, h.2.2.1]

set_option linter.unusedSimpArgs false in
theorem preB_ok (C : Cfg) {t5 : State} {base : Addr} {Z : Nat} (hs : WS30 C t5 base Z) (hmo : C.mo + 48 ≤ Z)
    (hx : C.x + 48 ≤ Z) (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (ax : C.x + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.x) :
    WP isa (.block (idL ++ (gA1 C ++ ((newton .r12 .r13 .r14).flatten ++ (gA2 ++
      (([.alu .or .r14 (.mem (fr K60)), .store (fr BOLD) .r14] : List Instr) ++ (gCL C C.mo .rax FH ++
      (gCL C C.x .rdx GH ++ (gE ++ gF))))))))) t5 (PB C base t5) := by
  rw [WP.block_append_iff]
  refine (id_ok t5).mono fun t6 ⟨lo6, qv6, g6, m6, w6, rd6⟩ => ?_
  have di6 : t6.gpr .rdi = t5.gpr .rdi := g6 _ (by decide)
  have hs6 : WS30 C t6 base Z := hs.of di6 w6
  rw [WP.block_append_iff]
  refine (gA1_ok C hs6.toWSB (by omega) (by omega)).mono fun t7 ⟨a7, d7, r7, m7, k7⟩ => ?_
  rw [m6] at a7 d7 r7
  rw [WP.block_append_iff]
  refine (newtonA_ok t7).mono fun t8 ⟨n8, m8, k8⟩ => ?_
  have hF8 : FrameOk t8 := hs6.frame.of_rdi (by rw [sfr_rdi k8 (by decide), sfr_rdi k7 (by decide)])
    (by rw [k8.2.2.2.2, k7.2.2.2.2])
  have di8 : t8.gpr .rdi = t5.gpr .rdi := by rw [sfr_rdi k8 (by decide), sfr_rdi k7 (by decide), di6]
  rw [WP.block_append_iff]
  refine (gA2_ok hF8).mono fun t9 ⟨r9, m9, k9⟩ => ?_
  have hF9 : FrameOk t9 := hF8.of_rdi (sfr_rdi k9 (by decide)) k9.2.2.2.2
  have di9 : t9.gpr .rdi = t5.gpr .rdi := by rw [sfr_rdi k9 (by decide), di8]
  rw [WP.block_append_iff]
  refine (gB_ok hF9).mono fun t10 ⟨r10, m10, k10⟩ => ?_
  have hF10 : FrameOk t10 := hF9.of_rdi (sfr_rdi k10 (by decide)) k10.2.2.2.2
  have di10 : t10.gpr .rdi = t5.gpr .rdi := by rw [sfr_rdi k10 (by decide), di9]
  have w10 : t10.wr = t5.wr := by rw [k10.2.2.2.2, k9.2.2.2.2, k8.2.2.2.2, k7.2.2.2.2, w6]
  have hs10 : WS30 C t10 base Z := hs.of di10 w10
  -- the memory so far, apart from the working area
  have e8 : t8.mem = t5.mem := by rw [m8, m7, m6]
  have fr10 : Frame [area30 t5] t5.mem t10.mem := by
    rw [m10, di9, m9, e8, di8]
    exact frame_w (t := t5) (frame_w (t := t5) (frame_w (t := t5) (frame_w (t := t5) (Frame.refl _ _)
      (by decide) _) (by decide) _) (by decide) _) (by decide) _
  rw [WP.block_append_iff]
  refine (gC_ok C hs10.toWSB hF10 (d := C.mo) (by omega) .rax (by decide) (o := FH) (by decide)).mono
    fun t11 ⟨m11, k11⟩ => ?_
  have hF11 : FrameOk t11 := hF10.of_rdi (sfr_rdi k11 (by decide)) k11.2.2.2.2
  have hs11 : WS30 C t11 base Z := hs10.of (sfr_rdi k11 (by decide)) k11.2.2.2.2
  have fr11 : Frame [area30 t5] t5.mem t11.mem := by rw [m11, di10]; exact frame_w fr10 (by decide) _
  rw [WP.block_append_iff]
  refine (gC_ok C hs11.toWSB hF11 (d := C.x) (by omega) .rdx (by decide) (o := GH) (by decide)).mono
    fun t12 ⟨m12, k12⟩ => ?_
  have hF12 : FrameOk t12 := hF11.of_rdi (sfr_rdi k12 (by decide)) k12.2.2.2.2
  rw [WP.block_append_iff]
  refine (gE_ok hF12).mono fun t13 ⟨r15, r9', r14', m13, k13⟩ => ?_
  have hF13 : FrameOk t13 := hF12.of_rdi (sfr_rdi k13 (by decide)) k13.2.2.2.2
  refine (gF_ok hF13).mono fun t14 ⟨rcx, rdx, r13, r14, r10', m14, k14⟩ => ?_
  have di11 : t11.gpr .rdi = t5.gpr .rdi := by rw [sfr_rdi k11 (by decide), di10]
  have di12 : t12.gpr .rdi = t5.gpr .rdi := by rw [sfr_rdi k12 (by decide), di11]
  have di13 : t13.gpr .rdi = t5.gpr .rdi := by rw [sfr_rdi k13 (by decide), di12]
  have di14 : t14.gpr .rdi = t5.gpr .rdi := by rw [sfr_rdi k14 (by decide), di13]
  -- registers through the chunks
  have ax12 : t12.gpr .rax = Inv52.wd t5.mem base C.mo := by
    rw [k12.1 _ (by decide), k11.1 _ (by decide), k10.1 _ (by decide), k9.1 _ (by decide), k8.1 _ (by decide), a7]
  have dx12 : t12.gpr .rdx = Inv52.wd t5.mem base C.x := by
    rw [k12.1 _ (by decide), k11.1 _ (by decide), k10.1 _ (by decide), k9.1 _ (by decide), k8.1 _ (by decide), d7]
  have ax10 : t10.gpr .rax = Inv52.wd t5.mem base C.mo := by
    rw [k10.1 _ (by decide), k9.1 _ (by decide), k8.1 _ (by decide), a7]
  have dx11 : t11.gpr .rdx = Inv52.wd t5.mem base C.x := by
    rw [k11.1 _ (by decide), k10.1 _ (by decide), k9.1 _ (by decide), k8.1 _ (by decide), d7]
  have r12_8 : t8.gpr .r12 = lo32m (Inv52.wd t5.mem base C.mo) 0x3ffffff := by rw [k8.1 _ (by decide), r7]
  have dx8 : t8.gpr .rdx = Inv52.wd t5.mem base C.x := by rw [k8.1 _ (by decide), d7]
  have r13_8 : t8.gpr .r13 = Inv52.fiW (lo32m (Inv52.wd t5.mem base C.mo) 0x3ffffff) := by rw [n8, r7]
  have k60_9 : sl t9.mem (t9.gpr .rdi) K60 64 = sl t5.mem (t5.gpr .rdi) K60 64 := by
    rw [m9, e8, di9, di8]
    simp (disch := decide) only [K60, FI, AOLD, G0, sl_write64]
  have wd10 : Inv52.wd t10.mem base (C.mo + 8) = Inv52.wd t5.mem base (C.mo + 8) :=
    wd_frame30 fr10 (dj30_of hs (by omega) (by omega))
  have wd11 : Inv52.wd t11.mem base (C.x + 8) = Inv52.wd t5.mem base (C.x + 8) :=
    wd_frame30 fr11 (dj30_of hs (by omega) (by omega))
  have hm : t14.mem = ((((((t5.mem.writeW (t5.gpr .rdi + BitVec.ofNat 64 FI)
      (Inv52.fiW (lo32m (Inv52.wd t5.mem base C.mo) 0x3ffffff))).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 AOLD) (lo32m (Inv52.wd t5.mem base C.mo) 0x3ffffff <<< 6)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 G0) (lo32m (Inv52.wd t5.mem base C.x) 0x3ffffff)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 BOLD)
        (lo32m (Inv52.wd t5.mem base C.x) 0x3ffffff <<< 7 ||| sl t5.mem (t5.gpr .rdi) K60 64)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 FH)
        (Inv52.wd t5.mem base (C.mo + 8) <<< 38 ||| Inv52.wd t5.mem base C.mo >>> 26)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 GH)
        (Inv52.wd t5.mem base (C.x + 8) <<< 38 ||| Inv52.wd t5.mem base C.x >>> 26)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 G0B) (lo32m (Inv52.wd t5.mem base C.x) 0x1ffffff) := by
    rw [m14, m13, di12, dx12, m12, di11, wd11, dx11, m11, di10, wd10, ax10, m10, k60_9, di9, r9, dx8, m9, di8, e8,
      r13_8, r12_8, dx8]
  have k60_13 : sl t13.mem (t13.gpr .rdi) K60 64 = sl t5.mem (t5.gpr .rdi) K60 64 := by
    rw [← m14, hm, di13]
    simp (disch := decide) only [K60, FI, AOLD, G0, BOLD, FH, GH, G0B, sl_write64]
  have qq : ∀ r k, qw t14 r k = qw t6 r k := fun r k => by
    rw [qw_sfr k14, qw_sfr k13, qw_sfr k12, qw_sfr k11, qw_sfr k10, qw_sfr k9, qw_sfr k8, qw_sfr k7]
  refine ⟨di14, fun r a b c d e f g h i => ?_, ?_, ?_, ?_, fun k hk => by simp only [qq]; exact lo6 k hk,
    fun r k hk a b c d => by rw [qq]; exact qv6 r k hk a b c d, fun o k hk h1 h2 => ?_, hm, ?_, ?_, rdx, r13, r14,
    r10', ?_⟩
  · have n14 : r ∉ [Reg.r14, .rcx, .rdx, .r13, .r10] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨e, h, b, d, i⟩
    have n13 : r ∉ [Reg.r15, .r9, .r14] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨f, g, e⟩
    have n1 : r ∉ [Reg.r14] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact e
    have n8 : r ∉ [Reg.r13, .r14] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨d, e⟩
    have n7 : r ∉ [Reg.rax, .rdx, .r12] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨a, b, c⟩
    rw [k14.1 r n14, k13.1 r n13, k12.1 r n1, k11.1 r n1, k10.1 r n1, k9.1 r n1, k8.1 r n8, k7.1 r n7, g6 r a]
  · rw [k14.2.2.2.1, k13.2.2.2.1, k12.2.2.2.1, k11.2.2.2.1, k10.2.2.2.1, k9.2.2.2.1, k8.2.2.2.1, k7.2.2.2.1, rd6]
  · rw [k14.2.2.2.2, k13.2.2.2.2, k12.2.2.2.2, k11.2.2.2.2, w10]
  · rw [hm]
    exact frame_w (t := t5) (frame_w (t := t5) (frame_w (t := t5) (frame_w (t := t5) (frame_w (t := t5)
      (frame_w (t := t5) (frame_w (t := t5) (Frame.refl _ _) (by decide) _) (by decide) _) (by decide) _)
      (by decide) _) (by decide) _) (by decide) _) (by decide) _
  · simp only [fq, hm, di14]
    rw [fq_w _ _ _ (by decide) h1 h2, fq_w _ _ _ (by decide) h1 h2, fq_w _ _ _ (by decide) h1 h2,
      fq_w _ _ _ (by decide) h1 h2, fq_w _ _ _ (by decide) h1 h2, fq_w _ _ _ (by decide) h1 h2,
      fq_w _ _ _ (by decide) h1 h2]
  · rw [k14.1 _ (by decide), r9', ax12]
  · rw [rcx, r14', dx12, k60_13]
  · rw [k14.1 _ (by decide), r15, ax12]

/-! ## The start -/

theorem val6_sum (w : Nat → Nat) : Inv52.val6 w = ∑ i ∈ Finset.range 6, w i * (2 ^ 64) ^ i := by
  simp only [Inv52.val6, Finset.sum_range_succ, Finset.sum_range_zero]
  generalize (2 : Nat) ^ 64 = B
  ring

theorem val6_digits (w : Nat → BitVec 64) {M : Nat} (h : Inv52.val6 (fun i => (w i).toNat) = M) :
    ((w 0).toNat : Int) = M % 2 ^ 64 ∧ ((w 1).toNat : Int) = M / 2 ^ 64 % 2 ^ 64 := by
  have a0 := (w 0).isLt; have a1 := (w 1).isLt; have a2 := (w 2).isLt; have a3 := (w 3).isLt
  have a4 := (w 4).isLt; have a5 := (w 5).isLt
  simp only [Inv52.val6] at h
  omega

theorem lw_sum (C : Cfg) (m : Mem) (base : Addr) (k : Nat) :
    ∑ i ∈ Finset.range 6, (lw C m base k i).toNat * (2 ^ 64) ^ i =
      if k = 0 then Inv52.val6 (fun i => (Inv52.Wb m base C.mo i).toNat)
      else if k = 1 then Inv52.val6 (fun i => (Inv52.Wb m base C.x i).toNat)
      else if k = 2 then 0 else Inv52.val6 (fun i => (Inv52.Wb m base C.st i).toNat) := by
  rw [val6_sum, val6_sum, val6_sum]
  unfold lw
  split_ifs <;> simp

theorem wb0 (m : Mem) (base : Addr) (b : Nat) : Inv52.Wb m base b 0 = Inv52.wd m base b := by
  simp only [Inv52.Wb, Nat.mul_zero, Nat.add_zero]

theorem wb1 (m : Mem) (base : Addr) (b : Nat) : Inv52.Wb m base b 1 = Inv52.wd m base (b + 8) := by
  simp only [Inv52.Wb, Nat.mul_one]

theorem start_eq' (C : Cfg) : start C = adiL C ++ ((hdrL C ++ (cstA ++ (cstB C ++ lanesL C))) ++
    ((idL ++ (gA1 C ++ ((newton .r12 .r13 .r14).flatten ++ (gA2 ++ (([.alu .or .r14 (.mem (fr K60)),
      .store (fr BOLD) .r14] : List Instr) ++ (gCL C C.mo .rax FH ++ (gCL C C.x .rdx GH ++ (gE ++ gF)))))))) ++ vL)) := by
  rw [start_eq]; simp only [List.append_assoc]

/-- The first update, lane by lane: no factors `t`, the identity's columns. -/
theorem U0_id (lw : Nat → Nat → BitVec 64) (mi : BitVec 64) {V : Nat → Int}
    (hr : ∀ k, k < 4 → Rep30 (limbOf (lw k)) (V k)) {M : Int} (hM : RepM (limbOf (lw 0)) M) {k : Nat}
    (hk : k < 4) : (U0 lw mi).t0 k = 0 ∧ (U0 lw mi).t1 k = 0 ∧
      (∀ j, j < 11 → ((U0 lw mi).W k).sum (j + 2) = wd (2 ^ 30 * limbI (fun j => (U0 lw mi).X j k) (j + 1) +
        limbI (fun j => (U0 lw mi).X j k) j + 2 ^ 62)) ∧
      (∀ p, p < 13 → ((U0 lw mi).W k).nxt p =
        wd (2 ^ 30 * limbI (fun j => (U0 lw mi).X j k) p + (2 ^ 62 - 2 ^ 32))) ∧
      (∀ j, j < 11 → ((U0 lw mi).W k).sum (j + 2) &&& wd (2 ^ 30 - 1) = (U0 lw mi).X j k) := by
  have hk' : k ^^^ 1 < 4 := xor1_lt hk
  rcases Nat.lt_or_ge k 2 with h | h
  · exact ident_lane (U0 lw mi) (hr k hk) (hr _ hk') hM rfl rfl rfl rfl (inv := 0)
      (by simp only [U0, h, ↓reduceIte]; rfl) ⟨le_refl _, by norm_num⟩
      (.inl (by simp only [U0, h, ↓reduceIte]; rfl))
  · refine ident_lane (U0 lw mi) (hr k hk) (hr _ hk') hM rfl rfl rfl rfl (inv := ((mi &&& 0x3fffffff).toNat : Int))
      (by simp only [U0, show ¬k < 2 by omega, ↓reduceIte]; exact (VG.Proof.Divstep52.word_of_toNat _).symm)
      ⟨by positivity, ?_⟩ (.inr (by simp only [U0, show ¬k < 2 by omega, ↓reduceIte]; rfl))
    rw [BitVec.toNat_and, show (0x3fffffff : BitVec 64).toNat = 2 ^ 30 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact_mod_cast Nat.mod_lt _ (by norm_num)

set_option linter.unusedSimpArgs false in
/-- The start: from `rdi` at the working space, the loop's first state. -/
theorem start_ok (C : Cfg) {base : Addr} {Z : Nat} {s0 : State} (hdi : s0.gpr .rdi = base)
    (hw : (⟨base, Z⟩ : Region) ∈ s0.wr) (hn : base.toNat + Z ≤ 2 ^ 64) (hZ : C.fb + FRAME ≤ Z)
    (hfb : C.fb < 2 ^ 31) (hmo : C.mo + 48 ≤ Z) (hx : C.x + 48 ≤ Z) (hst : C.st + 48 ≤ Z) (hmi8 : C.minv + 8 ≤ Z)
    (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (ax : C.x + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.x)
    (ast : C.st + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.st) (ami : C.minv + 8 ≤ C.fb ∨ C.fb + FRAME ≤ C.minv)
    (hp1 : 1 ≤ C.passes) (hp2 : C.passes ≤ 28)
    {M x st : Nat} (hM : Inv52.val6 (fun i => (Inv52.Wb s0.mem base C.mo i).toNat) = M)
    (hxv : Inv52.val6 (fun i => (Inv52.Wb s0.mem base C.x i).toNat) = x)
    (hstv : Inv52.val6 (fun i => (Inv52.Wb s0.mem base C.st i).toNat) = st) (hxM : x < M) (hstM : st < M)
    (hMo : M % 2 = 1) (hMb : M < 2 ^ 384)
    (hmi : (Inv52.wd s0.mem base C.minv).toNat * (Inv52.wd s0.mem base C.mo).toNat % 2 ^ 64 = 2 ^ 64 - 1) :
    WP isa (.block (start C)) s0 fun t => WS30 C t base Z ∧
      Head M x st C.passes (t.gpr .rdi) t.mem t C.passes t ∧
      sl t.mem (t.gpr .rdi) K60 64 = word (2 ^ 60) ∧ sl t.mem (t.gpr .rdi) MASK33 64 = word (2 ^ 33 - 1) ∧
      sl t.mem (t.gpr .rdi) SAV 64 = s0.gpr .rbx ∧ sl t.mem (t.gpr .rdi) (SAV + 8) 64 = s0.gpr .r12 ∧
      sl t.mem (t.gpr .rdi) (SAV + 16) 64 = s0.gpr .r13 ∧ sl t.mem (t.gpr .rdi) (SAV + 24) 64 = s0.gpr .r15 ∧
      t.gpr .rbp = s0.gpr .rbp ∧ t.gpr .rsp = s0.gpr .rsp ∧ t.rd = s0.rd ∧ t.wr = s0.wr ∧
      Frame [area30 t] s0.mem t.mem := by
  rw [start_eq', WP.block_append_iff]
  refine (adi30_ok C hdi hw hn hZ hfb).mono fun t1 ⟨hs1, g1, m1, x1, y1, rd1, wr1⟩ => ?_
  rw [WP.block_append_iff]
  refine (preA_ok C hs1 hmo hx hst hmi8 amo ax ast ami).mono fun t5 pa => ?_
  have hs5 : WS30 C t5 base Z := hs1.of pa.rdi pa.wr
  rw [WP.block_append_iff]
  refine (preB_ok C hs5 hmo hx amo ax).mono fun t14 pb => ?_
  have hs14 : WS30 C t14 base Z := hs5.of pb.rdi pb.wr
  refine (v_ok hs14.frame).mono fun tf ⟨vv, vq, vk⟩ => ?_
  have hsf : WS30 C tf base Z := hs14.of (by rw [vk.gpr]) vk.wr
  have dif : tf.gpr .rdi = t1.gpr .rdi := by rw [vk.gpr, pb.rdi, pa.rdi]
  have wsd : ∀ d, d + 8 ≤ Z → (d + 8 ≤ C.fb ∨ C.fb + FRAME ≤ d) →
      Inv52.wd t5.mem base d = Inv52.wd s0.mem base d := fun d hd a => by rw [wd_fr hs1 pa.fr hd a, m1]
  have k60 : sl t5.mem (t5.gpr .rdi) K60 64 = 0x1000000000000000 := by rw [pa.rdi]; exact pa.k60
  -- the memory at the end, from the start's words
  have hm : tf.mem = ((((((t5.mem.writeW (t1.gpr .rdi + BitVec.ofNat 64 FI)
      (Inv52.fiW (lo32m (Inv52.wd s0.mem base C.mo) 0x3ffffff))).writeW
      (t1.gpr .rdi + BitVec.ofNat 64 AOLD) (lo32m (Inv52.wd s0.mem base C.mo) 0x3ffffff <<< 6)).writeW
      (t1.gpr .rdi + BitVec.ofNat 64 G0) (lo32m (Inv52.wd s0.mem base C.x) 0x3ffffff)).writeW
      (t1.gpr .rdi + BitVec.ofNat 64 BOLD)
        (lo32m (Inv52.wd s0.mem base C.x) 0x3ffffff <<< 7 ||| 0x1000000000000000)).writeW
      (t1.gpr .rdi + BitVec.ofNat 64 FH)
        (Inv52.wd s0.mem base (C.mo + 8) <<< 38 ||| Inv52.wd s0.mem base C.mo >>> 26)).writeW
      (t1.gpr .rdi + BitVec.ofNat 64 GH)
        (Inv52.wd s0.mem base (C.x + 8) <<< 38 ||| Inv52.wd s0.mem base C.x >>> 26)).writeW
      (t1.gpr .rdi + BitVec.ofNat 64 G0B) (lo32m (Inv52.wd s0.mem base C.x) 0x1ffffff) := by
    rw [vk.mem, pb.mem, k60, wsd (C.mo + 8) (by omega) (by omega), wsd (C.x + 8) (by omega) (by omega),
      wsd C.mo (by omega) (by omega), wsd C.x (by omega) (by omega), pa.rdi]
  have slf : ∀ o, o ∈ [K60, CNT, MASK33, SAV, SAV + 8, SAV + 16, SAV + 24] →
      sl tf.mem (tf.gpr .rdi) o 64 = sl t5.mem (t1.gpr .rdi) o 64 := fun o ho => by
    rw [hm, dif]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [K60, CNT, MASK33, SAV, FI, AOLD, G0, BOLD, FH, GH, G0B, Nat.reduceAdd,
        sl_write64]
  have fqf : ∀ o k, k < 4 → BIASV ≤ o → o < 2 ^ 32 → fq tf o k = fq t5 o k := fun o k hk a b => by
    rw [fq_keep vk.mem (by rw [vk.gpr]), pb.fqk o k hk a b]
  have qf : ∀ r k, k < 4 → r ≠ T0 → r ≠ T1 → r ≠ PP → r ≠ SUM → r ≠ NXT → r ≠ LO0 → r ≠ LO1 → r ≠ HI0 →
      r ≠ HI1 → qw tf r k = qw t5 r k := fun r k hk a b c d e f g h i => by
    rw [vq r k hk a b c d e, pb.qv r k hk f g h i]
  have g15 : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .r12 → r ≠ .r13 → r ≠ .r14 → r ≠ .r15 → r ≠ .r9 → r ≠ .rcx →
      r ≠ .r10 → r ≠ .rdi → tf.gpr r = s0.gpr r := fun r a b c d e f g h i j => by
    rw [vk.gpr, pb.keep r a b c d e f g h i, pa.gpr r a b, g1 r j]
  have far : area30 tf = area30 t1 := by unfold area30; rw [dif]
  have far5 : area30 t5 = area30 t1 := by unfold area30; rw [pa.rdi]
  refine ⟨hsf, ?_, by rw [slf K60 (by simp), pa.k60]; rfl, by rw [slf MASK33 (by simp), pa.m33]; rfl,
    by rw [slf SAV (by simp), pa.sav.1, g1 _ (by decide)], by rw [slf (SAV + 8) (by simp), pa.sav.2.1, g1 _ (by decide)],
    by rw [slf (SAV + 16) (by simp), pa.sav.2.2.1, g1 _ (by decide)],
    by rw [slf (SAV + 24) (by simp), pa.sav.2.2.2, g1 _ (by decide)],
    g15 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),
    g15 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),
    by rw [vk.rd, pb.rd, pa.rd, rd1], by rw [vk.wr, pb.wr, pa.wr, wr1], ?_⟩
  · -- the integers
    have hV : ∀ k, k < 4 → ∑ i ∈ Finset.range 6, (lw C s0.mem base k i).toNat * (2 ^ 64) ^ i =
        [M, x, 0, st].getD k 0 := fun k hk => by
      rw [lw_sum]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simp [hM, hxv, hstv]
    have hVb : ∀ k, k < 4 → [M, x, 0, st].getD k 0 < 2 ^ 384 := fun k hk => by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega
    have hr : ∀ k, k < 4 → Rep30 (limbOf (lw C s0.mem base k)) (([M, x, 0, st].getD k 0 : Nat) : Int) :=
      fun k hk => (limbs_rep _ (hV k hk) (hVb k hk)).1
    have hRM : RepM (limbOf (lw C s0.mem base 0)) (M : Int) := (limbs_rep _ (hV 0 (by decide)) hMb).2
    set U := U0 (lw C s0.mem base) (Inv52.wd s0.mem base C.minv) with hU
    have idk := fun k (hk : k < 4) => U0_id (lw C s0.mem base) (Inv52.wd s0.mem base C.minv) hr hRM hk
    have f14 : ∀ o k, k < 4 → BIASV ≤ o → o < 2 ^ 32 → fq t14 o k = fq t5 o k := pb.fqk
    have lanes5 : ∀ k, k < 4 → ∀ j, j < 13 → fq t5 (XV + 32 * j) k = U.X j k ∧ fq t5 (MV + 32 * j) k = U.M j k :=
      fun k hk j hj => by have := pa.lanes k hk j hj; rw [m1] at this; exact this
    have lanes : ∀ k, k < 4 → ∀ j, j < 13 → fq tf (XV + 32 * j) k = U.X j k ∧ fq tf (MV + 32 * j) k = U.M j k :=
      fun k hk j hj => by
        rw [fqf _ k hk (by simp only [XV, BIASV]; omega) (by simp only [XV]; omega),
          fqf _ k hk (by simp only [MV, BIASV]; omega) (by simp only [MV]; omega)]
        exact lanes5 k hk j hj
    have x14 : ∀ k, k < 4 → ∀ j, j < 13 → fq t14 (XV + 32 * j) k = U.X j k := fun k hk j hj => by
      rw [f14 _ k hk (by simp only [XV, BIASV]; omega) (by simp only [XV]; omega)]; exact (lanes5 k hk j hj).1
    have toW : ∀ k j, j < 12 → U.X j k = wd (limbI (fun j => U.X j k) j) := fun k j hj => by
      rw [limbI_lt _ hj]; exact (VG.Proof.Divstep52.word_of_toNat _).symm
    have base_ok : Base U tf := ⟨hsf.frame, fun k hk => by
      obtain ⟨b1, b2, b3, b4, b5⟩ := pa.cv k hk
      rw [m1] at b4
      obtain ⟨l0, l1, l2, l3⟩ := pb.lo k hk
      refine ⟨by rw [vq _ k hk (by decide) (by decide) (by decide) (by decide) (by decide), l0]; rfl,
        by rw [vq _ k hk (by decide) (by decide) (by decide) (by decide) (by decide), l1]; rfl,
        by rw [vq _ k hk (by decide) (by decide) (by decide) (by decide) (by decide), l2]; rfl,
        by rw [vq _ k hk (by decide) (by decide) (by decide) (by decide) (by decide), l3]; rfl,
        by rw [qf _ k hk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), b5]; decide,
        by rw [fqf _ k hk (by decide) (by decide), b1]; decide,
        by rw [fqf _ k hk (by decide) (by decide), b2]; decide,
        by rw [fqf _ k hk (by decide) (by decide), b4]; rfl,
        by rw [fqf _ k hk (by decide) (by decide), b3]; rfl, fun j hj => (lanes k hk j hj).2⟩⟩
    have prog_ok : Prog U 8 tf := fun k hk => by
      obtain ⟨t0, t1, sm, nx, mk⟩ := idk k hk
      obtain ⟨v0', v1', vs, vn⟩ := vv k hk
      refine ⟨fun _ => by rw [v0', t0], fun _ => by rw [v1', t1], fun _ => ?_, fun _ _ => ?_,
        fun j h1 h2 => (lanes k hk j h2).1, fun j h1 h2 => by rw [(lanes k hk j (by omega)).1, mk j (by omega)],
        fun h => absurd h (by decide)⟩
      · show qw tf SUM k = (U.W k).sum (5 + 2)
        rw [vs, sm 5 (by decide), x14 k hk 6 (by decide), x14 k hk 5 (by decide),
          f14 _ k hk (by decide) (by decide), (pa.cv k hk).1, toW k 6 (by decide), toW k 5 (by decide), ← hU,
          wd_word, VG.Proof.Divstep52.word_shl,
          show (0x4000000000000000 : BitVec 64) = word (2 ^ 62) by decide, VG.Proof.Divstep52.word_add,
          VG.Proof.Divstep52.word_add]
        congr 1; simp only [Nat.reduceAdd]; ring
      · show qw tf NXT k = (U.W k).nxt 7
        rw [vn, nx 7 (by decide), x14 k hk 7 (by decide), f14 _ k hk (by decide) (by decide), (pa.cv k hk).2.1,
          toW k 7 (by decide), ← hU, wd_word, VG.Proof.Divstep52.word_shl,
          show (0x3fffffff00000000 : BitVec 64) = word (2 ^ 62 - 2 ^ 32) by decide, VG.Proof.Divstep52.word_add]
        congr 1; ring
    obtain ⟨e0, e1⟩ := val6_digits _ hM
    obtain ⟨f0, f1⟩ := val6_digits _ hxv
    rw [wb0] at e0 f0
    rw [wb1] at e1 f1
    set v := v0 (Inv52.wd s0.mem base C.mo) (Inv52.wd s0.mem base (C.mo + 8)) (Inv52.wd s0.mem base C.x)
      (Inv52.wd s0.mem base (C.x + 8)) with hv
    have sl_ok : ∀ q ∈ slots2 v 0, sl tf.mem (tf.gpr .rdi) q.1 64 = q.2 := by
      intro q hq
      rw [show slots2 v 0 = [(G0, v.g0), (AOLD, v.A), (BOLD, v.B), (FI, v.fi), (G0B, v.g0b), (FH, v.fh),
        (GH, v.gh)] from rfl] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [hm, dif]
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [FI, AOLD, G0, BOLD, FH, GH, G0B, sl_wself, sl_write64] <;> rfl
    have rg_ok : ∀ q ∈ regs2 v 0, tf.gpr q.1 = q.2 := by
      intro q hq
      rw [show regs2 v 0 = [(.r13, v.v1), (.r14, v.r1), (.r15, v.f)] from rfl] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [vk.gpr]; exact pb.r13
      · rw [vk.gpr]; exact pb.r14
      · rw [vk.gpr, pb.r15, wsd C.mo (by omega) (by omega)]; rfl
    have ch : Inv52.Chain (wk 25 (sj M x 0)) 0 firstHalf.2 tf := by
      refine ⟨rotOk_fh, by rw [vk.gpr]; exact pb.r10, ?_⟩
      rw [fh_B, fh_c, vk.gpr, pb.r9, pb.rcx, pb.rdx, k60, wsd C.mo (by omega) (by omega),
        wsd C.x (by omega) (by omega), lo32m_25, lo32m_25, e0, f0, VG.Proof.Divstep52.word_shl,
        VG.Proof.Divstep52.word_shl, show (0x1000000000000000 : BitVec 64) = word (2 ^ 60) by decide]
      have y0 : 0 ≤ (x : Int) % 2 ^ 64 % 2 ^ 25 ∧ (x : Int) % 2 ^ 64 % 2 ^ 25 < 2 ^ 26 := by omega
      rw [show (x : Int) % 2 ^ 64 % 2 ^ 25 * 2 ^ 7 = 128 * ((x : Int) % 2 ^ 64 % 2 ^ 25) by ring, or60' y0.1 y0.2]
      show (⟨_, _, _⟩ : Regs Word) = ⟨word (64 * ((M : Int) % 2 ^ 25)), word (128 * ((x : Int) % 2 ^ 25) + 2 ^ 60),
        word 0⟩
      congr 2 <;> omega
    have hmi' : (Inv52.wd s0.mem base C.minv).toNat * (lw C s0.mem base 0 0).toNat % 2 ^ 64 = 2 ^ 64 - 1 := by
      have e : lw C s0.mem base 0 0 = Inv52.wd s0.mem base C.mo := wb0 _ _ _
      rw [e]; exact hmi
    have hL := U0_LInv (lw C s0.mem base) (Inv52.wd s0.mem base C.minv) (hV 0 (by decide)) (hV 1 (by decide))
      (hV 2 (by decide)) (hV 3 (by decide)) hMb hxM hstM hmi'
    have hvf := v0_VF (M := M) (x := x) (by exact_mod_cast hMo) e0 e1 f0 f1
    refine ⟨hp1, le_refl _, ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ?_, U, v, T0m, ⟨2 ^ 26, 0, 0, 2 ^ 26⟩,
      VG.Proof.Divstep52.start M x, ⟨base_ok, prog_ok, rfl, sl_ok, rg_ok, fun _ _ _ _ _ _ _ => rfl⟩, ?_, ?_, ?_⟩
    · rw [slf CNT (by simp), pa.cnt, Inv52.sx_fb (by omega)]
    · rw [Nat.sub_self]; exact ch
    · rw [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]; exact hL
    · rw [Nat.sub_self]; exact hvf
  · rw [far, ← m1, vk.mem]
    have pf := pb.fr
    rw [far5] at pf
    exact pa.fr.trans pf

/-! ## The whole code -/

/-- A byte apart from `[fb, fb + FRAME)` of the working space is apart from the working area. -/
theorem not_area30 {x base : Addr} {fb : Nat} (h : (x - base).toNat < fb ∨ fb + FRAME ≤ (x - base).toNat)
    (hfb : fb + FRAME ≤ 2 ^ 64) : ¬ (⟨base + BitVec.ofNat 64 fb, FRAME⟩ : Region).Contains x 1 := by
  simp only [Region.Contains, FRAME] at h hfb ⊢
  have := base.isLt
  have := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  omega

theorem sj_end {M x : Int} {n0 : Nat} :
    run halfDelta (sj M x (n0 - 1)) 25 = run halfDelta (VG.Proof.Divstep52.start M x) (51 * (n0 - 1) + 25) := by
  simp only [sj]
  rw [VG.Proof.Divstep52.run_add]
  rfl

/-- The code from `rdi` at the working space: `[out] = st / (x 2^19) mod m`, `0` for `x = 0`. -/
theorem code30_ws (C : Cfg) {base : Addr} {Z : Nat} {s0 : State} (hdi : s0.gpr .rdi = base)
    (hw : (⟨base, Z⟩ : Region) ∈ s0.wr) (hn : base.toNat + Z ≤ 2 ^ 64) (hZ : C.fb + FRAME ≤ Z)
    (hfb : C.fb < 2 ^ 31) (hmo : C.mo + 48 ≤ Z) (hx : C.x + 48 ≤ Z) (hst : C.st + 48 ≤ Z) (hmi8 : C.minv + 8 ≤ Z)
    (hout : C.out + 48 ≤ Z)
    (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (ax : C.x + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.x)
    (ast : C.st + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.st) (ami : C.minv + 8 ≤ C.fb ∨ C.fb + FRAME ≤ C.minv)
    (aout : C.out + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.out) (hp1 : 18 ≤ C.passes) (hp2 : C.passes ≤ 28)
    {M x st : Nat} (hM : Inv52.val6 (fun i => (Inv52.Wb s0.mem base C.mo i).toNat) = M)
    (hxv : Inv52.val6 (fun i => (Inv52.Wb s0.mem base C.x i).toNat) = x)
    (hstv : Inv52.val6 (fun i => (Inv52.Wb s0.mem base C.st i).toNat) = st) (hxM : x < M) (hstM : st < M)
    (hMo : M % 2 = 1) (hMb : M < 2 ^ 384)
    (hmi : (Inv52.wd s0.mem base C.minv).toNat * (Inv52.wd s0.mem base C.mo).toNat % 2 ^ 64 = 2 ^ 64 - 1) :
    WP isa (code C) s0 fun t =>
      t.gpr .rbp = s0.gpr .rbp ∧ t.gpr .rbx = s0.gpr .rbx ∧ t.gpr .r12 = s0.gpr .r12 ∧
      t.gpr .r13 = s0.gpr .r13 ∧ t.gpr .r15 = s0.gpr .r15 ∧ t.gpr .rdi = s0.gpr .rdi ∧
      t.gpr .rsp = s0.gpr .rsp ∧ t.rd = s0.rd ∧ t.wr = s0.wr ∧
      Unch base [(C.fb, FRAME), (C.out, 48)] s0.mem t.mem ∧
      VG.Proof.Mont.wordsVal t.mem base C.out 6 < M ∧
      (x = 0 → VG.Proof.Mont.wordsVal t.mem base C.out 6 = 0) ∧
      (Nat.gcd M x = 1 → (M : Int) ∣ (VG.Proof.Mont.wordsVal t.mem base C.out 6 : Int) * 2 ^ 19 * x - st) := by
  refine WP.seq ((start_ok C hdi hw hn hZ hfb hmo hx hst hmi8 amo ax ast ami (by omega) hp2 hM hxv hstv hxM hstM
    hMo hMb hmi).mono fun t1 ⟨hs1, hH, k60, m33, sv0, sv1, sv2, sv3, bp1, sp1, rd1, wr1, fr1⟩ => ?_)
  have hM0' : (0 : Int) ≤ M := by positivity
  have hMo' : (M : Int) % 2 = 1 := by exact_mod_cast hMo
  have hMb' : (M : Int) < 2 ^ 384 := by exact_mod_cast hMb
  refine WP.seq ((loop_frame30 hM0' hMo' hMb' hp2 (by rw [k60]) (by rw [m33]) hH).mono
    fun t2 ⟨hMid, rd2, wr2, fr2⟩ => ?_)
  obtain ⟨-, -, ⟨di2, kp2, gk2⟩, -, -, -, U, Tm, fh, gh, hT, -, hL⟩ := hMid
  have di21 : t2.gpr .rdi = t1.gpr .rdi := di2
  have hs2 : WS30 C t2 base Z := hs1.of di21 wr2
  have tw : ∀ d, d + 8 ≤ Z → (d + 8 ≤ C.fb ∨ C.fb + FRAME ≤ d) →
      Inv52.wd t2.mem base d = Inv52.wd s0.mem base d := fun d hd h => by
    rw [wd_frame30 fr2 (dj30_of hs1 hd h), wd_frame30 fr1 (dj30_of hs1 hd h)]
  have hMv : Inv52.val6 (fun i => (Inv52.Wb t2.mem base C.mo i).toNat) = M := by
    rw [val6_frame30 fr2 hs1 hmo amo, val6_frame30 fr1 hs1 hmo amo, hM]
  have hmi2 : (Inv52.wd t2.mem base C.minv).toNat * (Inv52.wd t2.mem base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1 := by
    rw [tw _ hmi8 ami, tw _ (by omega) (by omega),
      ← Nat.mod_mod_of_dvd _ (show 2 ^ 52 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide)), hmi]
    rfl
  -- the integers
  set σ := run halfDelta (sj M x (C.passes - 1)) 25 with hσ
  have hM0 : 0 < M := by omega
  have hb30 : ((M : Int) + ((C.passes - 1 + 1 : Nat) : Int) * M) + M ≤ 30 * M := by
    have : ((C.passes - 1 + 1 : Nat) : Int) ≤ 28 := by omega
    nlinarith
  have hB := bnd_lt (k := 30) hM0' hMb' (by norm_num)
  have hBB := bnd_lt (k := 2) hM0' hMb' (by norm_num)
  obtain ⟨D, E, hf, -, hD, -, -, -, hDb, -, td, -, hz⟩ := hL.lanes hM0' hMo' (lt_of_le_of_lt hb30 hB) (lt_of_eq_of_lt (by ring) hBB)
  obtain ⟨-, hfa⟩ := VG.Proof.Divstep52.halfDelta_384 (f := (M : Int)) (g := (x : Int)) hMo' (by positivity)
    (by exact_mod_cast hxM.le) hMb'.le (n := 51 * (C.passes - 1) + 25) (by omega)
  rw [← sj_end] at hfa
  have hM6 : M < (2 ^ 64) ^ 6 := by rw [← pow_mul, show 64 * 6 = 384 from rfl]; exact hMb
  have hMp : (0 : Int) < M := by exact_mod_cast hM0
  refine (fin30_ok C hs2 hT hf hD hMv (by linarith) hM0 hMo hM6 hmi2 hfb hmo hmi8 hout amo ami aout).mono
    fun t ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, v1, v2, v3⟩ => ?_
  have slt : ∀ o ∈ keepL', sl t2.mem (t2.gpr .rdi) o 64 = sl t1.mem (t1.gpr .rdi) o 64 := fun o ho => by
    rw [di21]; exact kp2 o ho
  have m1 : SAV ∈ keepL' := by decide
  have m2 : SAV + 8 ∈ keepL' := by decide
  have m3 : SAV + 16 ∈ keepL' := by decide
  have m4 : SAV + 24 ∈ keepL' := by decide
  refine ⟨by rw [b1, gk2 .rbp (by decide), bp1], by rw [b2, slt _ m1, sv0], by rw [b3, slt _ m2, sv1],
    by rw [b4, slt _ m3, sv2], by rw [b5, slt _ m4, sv3], ?_, by rw [b7, gk2 .rsp (by decide), sp1],
    by rw [b8, rd2, rd1], by rw [b9, wr2, wr1], fun y hy => ?_, v1, fun h0 => v3 ?_, fun hg => ?_⟩
  · rw [b6, di21, hs1.rdi, BitVec.add_sub_cancel, hdi]
  · have hA : ∀ r ∈ [area30 t1], ¬ r.Contains y 1 := by
      intro r hr
      rw [List.mem_singleton.mp hr]
      unfold area30
      rw [hs1.rdi]
      exact not_area30 (hy _ (List.mem_cons_self ..)) (by simp only [FRAME]; omega)
    have hA2 : ∀ r ∈ [area30 t2], ¬ r.Contains y 1 := by unfold area30; rw [di21]; exact hA
    rw [b10 y hA2 (hy _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), fr2 y hA]
    exact fr1 y hA
  · obtain ⟨-, hd⟩ := hz (by exact_mod_cast h0)
    exact hd
  · have hf1 : σ.f = 1 ∨ σ.f = -1 := by
      have : σ.f.natAbs = 1 := by rw [hfa, Int.gcd_natCast_natCast, hg]
      omega
    have h1 := v2 hf1
    generalize σ.f = f at hf1 h1 td
    have hff : f * f = 1 := by rcases hf1 with rfl | rfl <;> rfl
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := td
    refine ⟨x * a + f * b, ?_⟩
    linear_combination (x : Int) * ha + f * hb + (st : Int) * hff

/-! ## The contract -/

/-- The AVX2 inversion is sound for every prime modulus. -/
theorem invSoundsA : InvSoundsA := by
  intro m _ hpr C base size hL h364 hR s hs hmo hx hst hmi
  have hm2 : 2 < m := by omega
  have hodd : m % 2 = 1 := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd (hpr.eq_one_or_self_of_dvd 2 ⟨k, by omega⟩) (by omega)
    · omega
  have hMb : m < 2 ^ 384 := by
    have key : ∀ k, VG.Proof.Mont.wordsVal s.mem base C.mo k < (2 ^ 64) ^ k := fun k =>
      (VG.Proof.Mont.wordsVal_lt _ _ _ k).trans_eq (Nat.pow_mul 2 64 k)
    have := hmo ▸ key 6
    rwa [← pow_mul, show 64 * 6 = 384 from rfl] at this
  have hsm : VG.Impl.Weierstrass.X86_64.Inv52.seed m < m := by unfold VG.Impl.Weierstrass.X86_64.Inv52.seed; exact Nat.mod_lt _ (by omega)
  refine (code30_ws C hs.rdi hs.wr hs.nowrap hL.fb hL.fb31 hL.mo hL.x hL.st hL.minv hL.out hL.amo hL.ax hL.ast
    hL.ami hL.aout hL.p1 hL.p2 (M := m) (x := VG.Proof.Mont.wordsVal s.mem base C.x 6) (st := VG.Impl.Weierstrass.X86_64.Inv52.seed m)
    (by rw [Inv52.val6_wordsVal]; exact hmo) (Inv52.val6_wordsVal _ _ _) (by rw [Inv52.val6_wordsVal]; exact hst)
    hx hsm hodd hMb hmi).mono fun t ⟨b1, _, _, _, _, b6, b7, b8, b9, U, lt, z, g⟩ => ⟨⟨fun r hr => ?_, b8, b9⟩, U, lt, ?_⟩
  · cases r <;> first | exact b1 | exact b6 | exact b7 | exact absurd (by decide) hr
  · refine Inv52.toM_of_dvd (invToM_of_prime hpr) hm2 hR hx z
      (fun h0 => (hpr.coprime_of_lt h0 hx).symm) fun h0 => ?_
    have hg := g (hpr.coprime_of_lt h0 hx)
    have hs' : (m : Int) ∣ 2 ^ 19 * (VG.Impl.Weierstrass.X86_64.Inv52.R384 : Int) ^ 2 - VG.Impl.Weierstrass.X86_64.Inv52.seed m := by
      refine ⟨(2 ^ 19 * VG.Impl.Weierstrass.X86_64.Inv52.R384 ^ 2 / m : Nat), ?_⟩
      have := Nat.mod_add_div (2 ^ 19 * VG.Impl.Weierstrass.X86_64.Inv52.R384 ^ 2) m
      unfold VG.Impl.Weierstrass.X86_64.Inv52.seed
      generalize VG.Impl.Weierstrass.X86_64.Inv52.R384 = R at this ⊢
      generalize 2 ^ 19 * R ^ 2 % m = r at this ⊢
      generalize 2 ^ 19 * R ^ 2 / m = q at this ⊢
      have h' : ((2 ^ 19 * R ^ 2 : Nat) : Int) = ((r + m * q : Nat) : Int) := by rw [this]
      push_cast at h' ⊢
      linear_combination h'
    have h2 : (m : Int) ∣ 2 ^ 19 * (((VG.Impl.Weierstrass.X86_64.Inv52.R384 : Nat) : Int) ^ 2 -
        (VG.Proof.Mont.wordsVal t.mem base C.out 6 : Int) * (VG.Proof.Mont.wordsVal s.mem base C.x 6 : Int)) := by
      obtain ⟨a, ha⟩ := hg
      obtain ⟨b, hb⟩ := hs'
      exact ⟨b - a, by push_cast; linear_combination hb - ha⟩
    have h3 := Inv52.cancel_pow2' hpr hm2 h2
    rw [VG.Impl.Weierstrass.X86_64.Inv52.R384] at h3
    exact_mod_cast h3

end VG.Proof.Weierstrass.X86_64.Inv30