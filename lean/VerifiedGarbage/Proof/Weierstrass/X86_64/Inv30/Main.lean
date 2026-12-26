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
open VG.Impl.Weierstrass.X86_64.Inv52 (Cfg fr wsm Rot group cntDec w K60 CNT G0 FH GH FI GAM64 GAM128 G0B FIB U1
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

end VG.Proof.Weierstrass.X86_64.Inv30