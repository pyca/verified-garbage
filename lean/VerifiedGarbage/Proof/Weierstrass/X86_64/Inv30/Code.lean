module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv30.Loop
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# The P-384 AVX2 inversion on x86-64: the finish and the whole code

The finish (`fin30_ok`): the last update (`pcs_ok`, writing only the working area), `d`'s limbs
into seven words (`ltws_ok`, `words_val`), and the end `vg_inv6_ifma` shares (`Inv52.tail_ok`).
-/

@[expose] public section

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
