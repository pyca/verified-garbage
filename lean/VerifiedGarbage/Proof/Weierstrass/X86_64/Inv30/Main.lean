module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv30.Code
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# The P-384 AVX2 inversion on x86-64: the start and the whole code

The start (`start_ok`) leaves the loop's first state (`Head`): the frame's constants, the lanes
`m`, `x`, `0`, `st` as limbs, the identity as the first update's matrix, and the second group of
the first pass's words, as if its first group had run no steps (`T = 2^26 I`).
-/

@[expose] public section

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

theorem minv_ok (C : Cfg) {t : State} {base : Addr} {Z : Nat} (hs : Inv52.WSB C t base Z) (hmi : C.minv + 8 ≤ Z) :
    WP isa (.block [.mov .rax (.mem (wsm C C.minv)), .alu .and .rax (.reg .rdx)]) t fun t' =>
      t'.gpr .rax = Inv52.wd t.mem base C.minv &&& t.gpr .rdx ∧ SFr [.rax] t t' ∧ t'.mem = t.mem := by
  have l := Inv52.ws_rw hs hmi
  have v := Inv52.wsv hs t.mem C.minv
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

theorem cstB_ok (C : Cfg) {t : State} {base : Addr} {Z : Nat} (hs : Inv52.WSB C t base Z) (hF : FrameOk t)
    (hmi : C.minv + 8 ≤ Z) (hrdx : t.gpr .rdx = 0x3fffffff) (hmv : ∀ k, k < 4 → fq t MASKV k = 0x3fffffff) :
    WP isa (.block (cstB C)) t fun t' => (∀ k, k < 4 →
      fq t' INVDE k = (if k < 2 then 0 else Inv52.wd t.mem base C.minv &&& 0x3fffffff) ∧
      qw t' MASK k = 0x3fffffff) ∧ (∀ r, r ≠ .rax → t'.gpr r = t.gpr r) ∧ t'.wr = t.wr ∧
      ∀ o k, k < 4 → (o + 32 ≤ INVDE ∨ INVDE + 32 ≤ o) → o < 2 ^ 32 → fq t' o k = fq t o k := by
  unfold cstB
  rw [WP.block_append_iff]
  refine (minv_ok C hs hmi).mono fun t1 ⟨a1, k1, m1⟩ => ?_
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
      (∀ r, r ≠ .rax → t'.gpr r = t.gpr r) ∧ t'.mem = t.mem ∧ t'.wr = t.wr := by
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
  refine ⟨fun k hk => ⟨?_, ?_, ?_, ?_⟩, fun r k hk a b c d => ?_, fun r hr => ?_, ?_, ?_⟩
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
    [.lea .r13 { base := .r12, index := some .r12, scale := 2 }, .alu .xor .r13 (.imm 2)] ++
    ([.mov .r14 (.reg .r12), .imul .r14 .r13, .neg .r14, .alu .add .r14 (.imm 2), .imul .r13 .r14] ++
    ([.mov .r14 (.reg .r12), .imul .r14 .r13, .neg .r14, .alu .add .r14 (.imm 2), .imul .r13 .r14] ++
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

end VG.Proof.Weierstrass.X86_64.Inv30