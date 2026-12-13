module

public import VerifiedGarbage.Proof.Aes.X86_64.AesNi.Rounds
public import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.Spec
public import VerifiedGarbage.Proof.Gcm.X86_64.StitchAvx8.AesHash
public import VerifiedGarbage.Proof.Gcm.X86_64.StitchAvx8.Buffers
import VerifiedGarbage.Proof.Aes.X86_64.AesNi.Ctr32
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Ctr32
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.Aes
import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.Base


/-! ## Env -/

@[expose] public section

section

/-!
# The part of the eight-state loop preserved by its scratch preparation

The hash inputs and counter templates occupy bytes 512–767. The powers,
constants and saved entry registers lie outside that range. Keeping their
frame separate lets both integer preparation and AES rounds preserve them.
-/

namespace VG.Proof.Gcm.X86_64.StitchAvx8

open VG VG.X86_64
open VG.Proof.Gcm.X86_64.Stitch
open VG.Spec.Gcm (Block)
open VG.Impl.Gcm.X86_64.Pclmul (poly)
open VG.Proof.Gcm.X86_64 (revMask)

def workR (s₀ : State) : Region := ⟨pp s₀ + 512, 256⟩

/-- The memory and pointers that every complete batch preserves. -/
structure Env (s₀ : State) (P : Nat → Block) (s : State) : Prop where
  rdi : s.gpr .rdi = kp s₀
  rsi : s.gpr .rsi = cp s₀
  rcx : s.gpr .rcx = yp s₀
  r11 : s.gpr .r11 = pp s₀
  r10 : s.gpr .r10 = kp s₀ + BitVec.ofNat 64 (16 * nr s₀)
  other : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .rsi →
    s.gpr r = s₀.gpr r
  frame : Frame [dR s₀, pR s₀] s₀.mem s.mem
  powers : ∀ k < 8, s.mem.readW (pp s₀ + BitVec.ofNat 64 (128 + 16 * k)) 128 = P k
  mask : s.mem.readW (pp s₀ + 768) 128 = revMask
  poly : s.mem.readW (pp s₀ + 784) 128 = poly
  rounds : s.mem.readW (pp s₀ + 800) 64 = s₀.gpr .rsi
  data : s.mem.readW (pp s₀ + 808) 64 = dp s₀
  /-- The 8 bytes at `scratch + 816`, which nothing writes after entry:
  out of place, the saved `rbx`. -/
  saved : s.mem.readW (pp s₀ + 816) 64 = s₀.mem.readW (pp s₀ + 816) 64
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem Env.keys {s₀ s : State} {lo : Nat} {P : Nat → Block} (hp : SPre s₀ lo) (h : Env s₀ P s) :
    VG.Proof.Aes.X86_64.AesNi.Keys (nr s₀) (sch s₀) s :=
  ⟨by rw [h.rdi, sch_frame hp h.frame], by rcases hp.rounds with h | h | h <;> omega_using [h],
    fun j hj => by
      rw [h.rd, h.wr, h.rdi]
      exact in_sub_int hp.k_in (by rcases hp.rounds with h | h | h <;> omega_using [hj, h])⟩

theorem Env.yframe {s₀ s t : State} {P : Nat → Block} {rs : List XReg}
    (h : Env s₀ P s) (f : YFrame rs s t) : Env s₀ P t := by
  constructor
  · rw [f.gpr]; exact h.rdi
  · rw [f.gpr]; exact h.rsi
  · rw [f.gpr]; exact h.rcx
  · rw [f.gpr]; exact h.r11
  · rw [f.gpr]; exact h.r10
  · intro r h1 h2 h3 h4 h5 h6; rw [f.gpr]; exact h.other r h1 h2 h3 h4 h5 h6
  · rw [f.mem]; exact h.frame
  · intro k hk; rw [f.mem]; exact h.powers k hk
  · rw [f.mem]; exact h.mask
  · rw [f.mem]; exact h.poly
  · rw [f.mem]; exact h.rounds
  · rw [f.mem]; exact h.data
  · rw [f.mem]; exact h.saved
  · exact f.rd.trans h.rd
  · exact f.wr.trans h.wr

/-- A scratch write preserves reads outside the two changing buffers. -/
theorem work_read {s₀ : State} {m m' : Mem} (h : Frame [workR s₀] m m')
    (d n : Nat) (hd : d + n ≤ 512 ∨ 768 ≤ d) (hn : d + n ≤ 1024) :
    m'.readW (pp s₀ + BitVec.ofNat 64 d) (8 * n) =
      m.readW (pp s₀ + BitVec.ofNat 64 d) (8 * n) := by
  apply h.readW (r := ⟨pp s₀ + BitVec.ofNat 64 d, n⟩)
  · simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; omega_using []
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact Offset.disjoint (pp s₀) hd (by omega_using [hn]) (by decide)
  · omega_using [hn]

theorem Env.buffer {s₀ s t : State} {P : Nat → Block}
    (h : Env s₀ P s) (f : BufferFrame s t) (hm : Frame [workR s₀] s.mem t.mem) :
    Env s₀ P t := by
  constructor
  · rw [f.gpr _ (by decide)]; exact h.rdi
  · rw [f.gpr _ (by decide)]; exact h.rsi
  · rw [f.gpr _ (by decide)]; exact h.rcx
  · rw [f.gpr _ (by decide)]; exact h.r11
  · rw [f.gpr _ (by decide)]; exact h.r10
  · intro r h1 h2 h3 h4 h5 h6; rw [f.gpr r h1]; exact h.other r h1 h2 h3 h4 h5 h6
  · refine h.frame.trans (hm.sub fun r hr => ?_)
    simp only [List.mem_singleton] at hr
    subst r
    exact ⟨pR s₀, by simp, Offset.sub_base _ (by decide)⟩
  · intro k hk
    rw [work_read hm (128 + 16 * k) 16 (by omega_using [hk]) (by omega_using [hk])]
    exact h.powers k hk
  · exact (work_read hm 768 16 (by omega_using []) (by omega_using [])).trans h.mask
  · exact (work_read hm 784 16 (by omega_using []) (by omega_using [])).trans h.poly
  · exact (work_read hm 800 8 (by omega_using []) (by omega_using [])).trans h.rounds
  · exact (work_read hm 808 8 (by omega_using []) (by omega_using [])).trans h.data
  · exact (work_read hm 816 8 (by omega_using []) (by omega_using [])).trans h.saved
  · exact f.rd.trans h.rd
  · exact f.wr.trans h.wr

end VG.Proof.Gcm.X86_64.StitchAvx8

end

/-! ## FinishOps -/
section

namespace VG.Proof.Gcm.X86_64.StitchAvx8
open VG VG.X86_64 VG.X86_64.RegUpd
open VG.Impl.Aes.X86_64.AesNi (at_)
open VG.Proof.Aes.X86_64.AesNi (ea_at)

private theorem store32_eq (s : State) (a : Addr) (v : BitVec 32) :
    s.store32 a v = if InRegions s.wr a 4 then some (s.setMem (s.mem.writeW a v)) else none := rfl

def finishHead : List Instr :=
  [.mov .rax (.reg .rsi), .alu32 .sub .r8 (.imm 8), .bswap32 .r8,
   .store32 (at_ .rax 12) .r8, .vmovdquLoad .l128 .xmm0 (at_ .r11 768)]

theorem finishHead_ok (s : State)
    (hw : InRegions s.wr (s.gpr .rsi + BitVec.ofNat 64 12) 4)
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .r11 + BitVec.ofNat 64 768) 16)
    (hs : Mem.Sep (s.gpr .r11 + BitVec.ofNat 64 768) 16 (s.gpr .rsi + BitVec.ofNat 64 12) 4) :
    WP isa (.block finishHead) s fun t =>
      t.mem = s.mem.writeW (s.gpr .rsi + BitVec.ofNat 64 12) (bswap32 ((s.gpr .r8).setWidth 32 - 8)) ∧
      t.lane .xmm0 0 = s.mem.readW (s.gpr .r11 + BitVec.ofNat 64 768) 128 ∧
      (∀ r, r ≠ .rax → r ≠ .r8 → t.gpr r = s.gpr r) ∧
      (∀ r, r ≠ .xmm0 → ∀ l < 2, t.lane r l = s.lane r l) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  apply WP.of_runBlock
  simp only [finishHead, runBlock_cons, runStep_some, runBlock_nil, exec, isa,
    readSrc, readSrc32, execAlu32, State.setReg32, store32_eq, State.load128,
    ea_at, BitVec.ofInt_natCast, gpr_setReg, gpr_arithFlags, mem_setReg, mem_arithFlags,
    rd_setReg, rd_arithFlags, wr_setReg, wr_arithFlags,
    State.setMem_gpr, State.setMem_mem, State.setMem_rd, State.setMem_wr,
    setWidth_setWidth_32, reduceCtorEq, ↓reduceIte, hw, hr, Option.map_some, Option.bind_some,
    Mem.readW_writeW_sep (w := 128) (w' := 32) hs (by decide), Option.some.injEq, exists_eq_left']
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [State.lane, xmm_setV, ite_true]
  · intro r hax h8
    simp only [State.setV_gpr, State.setMem_gpr, gpr_setReg, gpr_arithFlags, hax, h8, ite_false]
  · intro r hr l hl
    simp only [State.lane, xmm_setV, ymmHi_setV_128, State.setMem_xmm, State.setMem_ymmHi,
      xmm_setReg, ymmHi_setReg, xmm_arithFlags, ymmHi_arithFlags, hr, ite_false]
  · rfl
  · rfl

def restoreEntry : List Instr :=
  [.mov .r8 (.mem (at_ .r11 808)), .mov .rsi (.mem (at_ .r11 800))]

theorem restoreEntry_ok (s : State)
    (h8 : InRegions (s.rd ++ s.wr) (s.gpr .r11 + BitVec.ofNat 64 808) 8)
    (hi : InRegions (s.rd ++ s.wr) (s.gpr .r11 + BitVec.ofNat 64 800) 8) :
    WP isa (.block restoreEntry) s fun t =>
      t.gpr .r8 = s.mem.readW (s.gpr .r11 + BitVec.ofNat 64 808) 64 ∧
      t.gpr .rsi = s.mem.readW (s.gpr .r11 + BitVec.ofNat 64 800) 64 ∧
      (∀ r, r ≠ .r8 → r ≠ .rsi → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  apply WP.of_runBlock
  simp only [restoreEntry, runBlock_cons, runStep_some, runBlock_nil, exec, isa,
    readSrc, State.load64, ea_at, BitVec.ofInt_natCast, gpr_setReg, mem_setReg, rd_setReg, wr_setReg,
    reduceCtorEq, ↓reduceIte, h8, hi, Option.map_some, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, ?_, trivial, trivial, trivial⟩
  intro r h8 hi
  simp only [h8, hi, ite_false]

end VG.Proof.Gcm.X86_64.StitchAvx8

end

/-! ## SetupOps -/
section

/-! # Pointer setup and the saved entry state -/

namespace VG.Proof.Gcm.X86_64.StitchAvx8
open VG VG.X86_64 VG.X86_64.RegUpd
open VG.Impl.Gcm.X86_64.StitchAvx8 (setupC)
open VG.Impl.Aes.X86_64.AesNi (at_)
open VG.Proof.Gcm.X86_64 (revMask blockAt_eq)
open VG.Proof.Gcm.X86_64.Stitch (in_rdwr)
open VG.Proof.Aes.X86_64.AesNi (ea_at)

theorem setupC_ok (s : State) (h0 : s.lane .xmm0 0 = revMask)
    (hy : InRegions s.wr (s.gpr .rcx) 16) :
    WP isa (.block setupC) s fun t =>
      t.lane .xmm2 0 = Spec.Gcm.blockAt s.mem (s.gpr .rcx) ∧
      t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 (16 * (s.gpr .rsi).toNat) ∧
      t.gpr .rax = s.gpr .rdx ∧ t.gpr .rdx = s.gpr .r8 ∧
      (∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .r10 → t.gpr r = s.gpr r) ∧
      (∀ r, r ≠ .xmm2 → ∀ l < 2, t.lane r l = s.lane r l) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have hy' : InRegions (s.rd ++ s.wr) (s.gpr .rcx + BitVec.ofInt 64 ((0 : Nat) : Int)) 16 := by
    rw [BitVec.ofInt_natCast, BitVec.add_zero]; exact in_rdwr hy
  have m0 := h0
  simp only [State.lane, ite_true] at m0
  apply WP.of_runBlock
  simp only [setupC, reduceCtorEq, ↓reduceIte, runBlock_cons, runStep_some, runBlock_nil, exec, VOp.exec,
    execAlu, execShift, show 1 ≤ 4 ∧ 4 ≤ 63 from by decide, and_self, readSrc, arithFlags, State.setFlags, isa, State.setV, State.setReg, State.load128, State.lane,
    ea_at, hy', VBinOp.sse, Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left', m0]
  refine ⟨?_, ?_, trivial, trivial, fun r h1 h2 h3 => ?_, fun r h2 l hl => ?_, trivial⟩
  · rw [BitVec.ofInt_natCast, BitVec.add_zero]; exact (blockAt_eq _ _).symm
  · bv_omega
  · simp [h1, h2, h3]
  · rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl <;> simp [h2]

private theorem store64_eq (s : State) (a : Addr) (v : BitVec 64) :
    s.store64 a v = if InRegions s.wr a 8 then some (s.setMem (s.mem.writeW a v)) else none := rfl

def metaCode : List Instr :=
  [.vmovdquStore .l128 (at_ .r11 768) .xmm0,
   .vmovdquStore .l128 (at_ .r11 784) .xmm1,
   .store (at_ .r11 808) .rdx, .store (at_ .r11 800) .rsi]

def metaMem (s : State) : Mem :=
  (((s.mem.writeW (s.gpr .r11 + BitVec.ofNat 64 768) (s.lane .xmm0 0)).writeW
    (s.gpr .r11 + BitVec.ofNat 64 784) (s.lane .xmm1 0)).writeW
    (s.gpr .r11 + BitVec.ofNat 64 808) (s.gpr .rdx)).writeW (s.gpr .r11 + BitVec.ofNat 64 800) (s.gpr .rsi)

theorem meta_ok (s : State)
    (h0 : InRegions s.wr (s.gpr .r11 + 768) 16)
    (h1 : InRegions s.wr (s.gpr .r11 + 784) 16)
    (h2 : InRegions s.wr (s.gpr .r11 + 808) 8)
    (h3 : InRegions s.wr (s.gpr .r11 + 800) 8) :
    WP isa (.block metaCode) s fun t => t.mem = metaMem s ∧ t.gpr = s.gpr ∧
      (∀ r l, t.lane r l = s.lane r l) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  apply WP.of_runBlock
  change InRegions s.wr (s.gpr .r11 + BitVec.ofNat 64 768) 16 at h0
  change InRegions s.wr (s.gpr .r11 + BitVec.ofNat 64 784) 16 at h1
  change InRegions s.wr (s.gpr .r11 + BitVec.ofNat 64 808) 8 at h2
  change InRegions s.wr (s.gpr .r11 + BitVec.ofNat 64 800) 8 at h3
  simp only [metaCode, runBlock_cons, runStep_some, runBlock_nil, exec, isa,
    State.store128_eq, store64_eq, ea_at,
    BitVec.ofInt_natCast, h0, h1, h2, h3, ite_true,
    State.setMem_gpr, State.setMem_wr, State.setMem_xmm, State.setMem_mem, State.setMem_rd, State.setMem_lane,
    Option.some.injEq, exists_eq_left']
  exact ⟨rfl, trivial, fun _ _ => trivial, trivial, trivial⟩

def counterHead : List Instr :=
  [.mov .rsi (.reg .rax), .vmovdquLoad .l128 .xmm7 (at_ .rax 0),
   .mov32 .r8 (.mem (at_ .rax 12)), .bswap32 .r8]

theorem counterHead_ok (s : State)
    (hc : InRegions (s.rd ++ s.wr) (s.gpr .rax + BitVec.ofNat 64 0) 16)
    (hl : InRegions (s.rd ++ s.wr) (s.gpr .rax + BitVec.ofNat 64 12) 4) :
    WP isa (.block counterHead) s fun t =>
      t.gpr .rsi = s.gpr .rax ∧
      (t.gpr .r8).setWidth 32 = bswap32 (s.mem.readW (s.gpr .rax + BitVec.ofNat 64 12) 32) ∧
      t.lane .xmm7 0 = s.mem.readW (s.gpr .rax + BitVec.ofNat 64 0) 128 ∧
      (∀ r, r ≠ .rsi → r ≠ .r8 → t.gpr r = s.gpr r) ∧
      (∀ r, r ≠ .xmm7 → ∀ l, t.lane r l = s.lane r l) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  apply WP.of_runBlock
  simp only [counterHead, runBlock_cons, runStep_some, runBlock_nil, exec, isa,
    readSrc, readSrc32, State.load128, State.load32, State.setReg32,
    ea_at, BitVec.ofInt_natCast, gpr_setReg, mem_setReg, rd_setReg, wr_setReg,
    State.setV_gpr, State.setV_mem, State.setV_rd, State.setV_wr,
    reduceCtorEq, ↓reduceIte, hc, hl, Option.map_some, setWidth_setWidth_32,
    Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [State.lane, xmm_setReg, xmm_setV, ite_true]
  · intro r h1 h2
    simp only [h1, h2, ite_false]
  · intro r hr l
    simp only [State.lane, xmm_setReg, ymmHi_setReg, xmm_setV, ymmHi_setV_128, hr, ite_false]
  · trivial
  · trivial
  · trivial

end VG.Proof.Gcm.X86_64.StitchAvx8

end

/-! ## Metadata -/
section

/-! # Scratch metadata saved at entry and restored at exit -/

namespace VG.Proof.Gcm.X86_64.StitchAvx8
open VG VG.X86_64

def metaR (s : State) : Region := ⟨s.gpr .r11 + BitVec.ofNat 64 768, 48⟩

theorem meta_frame (s : State) : Frame [metaR s] s.mem (metaMem s) := by
  unfold metaMem
  refine (((Frame.refl _ _).writeW List.mem_cons_self _ ?_).writeW List.mem_cons_self _ ?_).writeW
    List.mem_cons_self _ ?_ |>.writeW List.mem_cons_self _ ?_
  · exact Offset.contains (s.gpr .r11) (d := 768) (n := 16) (e := 768) (k := 48) (by decide) (by decide) (by decide)
  · exact Offset.contains (s.gpr .r11) (d := 784) (n := 16) (e := 768) (k := 48) (by decide) (by decide) (by decide)
  · exact Offset.contains (s.gpr .r11) (d := 808) (n := 8) (e := 768) (k := 48) (by decide) (by decide) (by decide)
  · exact Offset.contains (s.gpr .r11) (d := 800) (n := 8) (e := 768) (k := 48) (by decide) (by decide) (by decide)

theorem meta_mask (s : State) :
    (metaMem s).readW (s.gpr .r11 + BitVec.ofNat 64 768) 128 = s.lane .xmm0 0 := by
  rw [metaMem,
    Mem.readW_writeW_sep (Offset.sep (s.gpr .r11) (d := 768) (n := 16) (e := 800) (k := 8) (by decide) (by decide) (by decide)) (by decide),
    Mem.readW_writeW_sep (Offset.sep (s.gpr .r11) (d := 768) (n := 16) (e := 808) (k := 8) (by decide) (by decide) (by decide)) (by decide),
    Mem.readW_writeW_sep (Offset.sep (s.gpr .r11) (d := 768) (n := 16) (e := 784) (k := 16) (by decide) (by decide) (by decide)) (by decide),
    Mem.readW_writeW_self s.mem _ 16 _ (by decide)]

theorem meta_poly (s : State) :
    (metaMem s).readW (s.gpr .r11 + BitVec.ofNat 64 784) 128 = s.lane .xmm1 0 := by
  rw [metaMem,
    Mem.readW_writeW_sep (Offset.sep (s.gpr .r11) (d := 784) (n := 16) (e := 800) (k := 8) (by decide) (by decide) (by decide)) (by decide),
    Mem.readW_writeW_sep (Offset.sep (s.gpr .r11) (d := 784) (n := 16) (e := 808) (k := 8) (by decide) (by decide) (by decide)) (by decide),
    Mem.readW_writeW_self _ _ 16 _ (by decide)]

theorem meta_rounds (s : State) :
    (metaMem s).readW (s.gpr .r11 + BitVec.ofNat 64 800) 64 = s.gpr .rsi := by
  rw [metaMem, Mem.readW_writeW_self64]

theorem meta_saved (s : State) :
    (metaMem s).readW (s.gpr .r11 + BitVec.ofNat 64 816) 64 = s.mem.readW (s.gpr .r11 + BitVec.ofNat 64 816) 64 := by
  rw [metaMem,
    Mem.readW_writeW_sep (Offset.sep (s.gpr .r11) (d := 816) (n := 8) (e := 800) (k := 8) (by decide) (by decide) (by decide)) (by decide),
    Mem.readW_writeW_sep (Offset.sep (s.gpr .r11) (d := 816) (n := 8) (e := 808) (k := 8) (by decide) (by decide) (by decide)) (by decide),
    Mem.readW_writeW_sep (Offset.sep (s.gpr .r11) (d := 816) (n := 8) (e := 784) (k := 16) (by decide) (by decide) (by decide)) (by decide),
    Mem.readW_writeW_sep (Offset.sep (s.gpr .r11) (d := 816) (n := 8) (e := 768) (k := 16) (by decide) (by decide) (by decide)) (by decide)]

theorem meta_data (s : State) :
    (metaMem s).readW (s.gpr .r11 + BitVec.ofNat 64 808) 64 = s.gpr .rdx := by
  rw [metaMem,
    Mem.readW_writeW_sep (Offset.sep (s.gpr .r11) (d := 808) (n := 8) (e := 800) (k := 8) (by decide) (by decide) (by decide)) (by decide),
    Mem.readW_writeW_self64]

end VG.Proof.Gcm.X86_64.StitchAvx8

end

end

/-! ## Counter -/

@[expose] public section

section

/-!
# Counter templates and 32-bit wraparound

Only the final four bytes of each copied counter are rewritten. Their
arithmetic is modulo 2^32, including batches that cross the wrap boundary.
-/

namespace VG.Proof.Gcm.X86_64.StitchAvx8

open VG VG.X86_64
open VG.Spec.Gcm (blockAt inc32)

def advanceCounter (m : Mem) (p : Addr) (n : Nat) : Mem :=
  m.writeW (p + BitVec.ofNat 64 12)
    (bswap32 (bswap32 (m.readW (p + BitVec.ofNat 64 12) 32) + BitVec.ofNat 32 n))

theorem advanceCounter_ok (m : Mem) (p : Addr) (n : Nat) :
    blockAt (advanceCounter m p n) p = Nat.repeat inc32 n (blockAt m p) := by
  apply VG.Proof.Aes.X86_64.ctr_after
  intro k hk
  simp only [advanceCounter, VG.Proof.Aes.X86_64.writeW_apply,
    Offset.sub_toNat' p (show 12 < 2 ^ 64 by decide) (show k < 2 ^ 64 by omega_arith)]
  by_cases h : k < 12
  · simp only [ite_eq_right (show ¬ 12 ≤ k by omega_arith),
      ite_eq_right (show ¬ 2 ^ 64 + k - 12 < 32 / 8 by omega_arith), ite_eq_left h]
  · simp only [ite_eq_left (show 12 ≤ k by omega_arith),
      ite_eq_left (show k - 12 < 32 / 8 by omega_arith), ite_eq_right h, BitVec.setWidth_eq]
    rw [BitVec.setWidth_ofNat_of_le (by decide)]

theorem inc32_add (C : Spec.Gcm.Block) (n d : Nat) :
    Nat.repeat inc32 d (Nat.repeat inc32 n C) = Nat.repeat inc32 (n + d) C := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change inc32 (Nat.repeat inc32 d (Nat.repeat inc32 n C)) = inc32 (Nat.repeat inc32 (n + d) C)
    exact congrArg inc32 ih

/-- Refresh a template from the numeric counter while retaining its prefix. -/
theorem refreshCounter_ok (m : Mem) (p : Addr) (C : Spec.Gcm.Block) (n d : Nat)
    (h : blockAt m p = Nat.repeat inc32 n C) :
    blockAt (m.writeW (p + BitVec.ofNat 64 12)
      (bswap32 (C.extractLsb' 0 32 + BitVec.ofNat 32 (n + d)))) p =
        Nat.repeat inc32 (n + d) C := by
  have hc := advanceCounter_ok m p d
  rw [advanceCounter, VG.Proof.Aes.X86_64.icb_lo, h,
    VG.Proof.Aes.repeat_inc32_lo, BitVec.add_assoc, ← BitVec.ofNat_add] at hc
  exact hc.trans (inc32_add C n d)

end VG.Proof.Gcm.X86_64.StitchAvx8

end

/-! ## Templates -/
section

/-! # Refreshing the next batch's eight counter templates -/

namespace VG.Proof.Gcm.X86_64.StitchAvx8

open VG VG.X86_64
open VG.Proof.Gcm.X86_64.Stitch
open VG.Spec.Gcm (Block blockAt inc32)
open VG.Impl.Gcm.X86_64.StitchAvx8 (prepCounter)

def templateAddr (s₀ : State) (i : Nat) : Addr := pp s₀ + BitVec.ofNat 64 (640 + 16 * i)

/-- Slots below `n` have advanced to the next batch; the others retain this batch. -/
def Templates (s₀ : State) (c n : Nat) (m : Mem) : Prop :=
  ∀ i < 8, blockAt m (templateAddr s₀ i) =
    Nat.repeat inc32 (c + i + if i < n then 8 else 0) (cb s₀)

def counterR (s₀ : State) : Region := ⟨pp s₀ + 640, 128⟩

theorem Templates.frame {s₀ : State} {c n : Nat} {m m' : Mem} {rs : List Region}
    (h : Templates s₀ c n m) (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, (counterR s₀).Disjoint r) : Templates s₀ c n m' := by
  intro i hi
  exact (VG.Proof.Aes.X86_64.AesNi.blockAt_frame hf (fun r hr =>
    (hd r hr).sub_left (Offset.sub (pp s₀) (d := 640 + 16 * i) (e := 640)
      (n := 16) (k := 128) (by omega_arith) (by omega_arith)))).trans (h i hi)

theorem Templates.next {s₀ : State} {c : Nat} {m : Mem} (h : Templates s₀ c 8 m) :
    Templates s₀ (c + 8) 0 m := by
  intro i hi
  have ht := h i hi
  simp only [hi, ite_true] at ht
  simp only [Nat.not_lt_zero, ite_false, Nat.add_zero]
  rw [show c + 8 + i = c + i + 8 by omega_arith]
  exact ht

theorem templateWord (s₀ : State) (i : Nat) :
    templateAddr s₀ i + BitVec.ofNat 64 12 = pp s₀ + BitVec.ofNat 64 (652 + 16 * i) := by
  rw [templateAddr, Offset.add_add]
  congr 2
  omega_arith

theorem prepTemplate_ok {s₀ s : State} {lo : Nat} {P : Nat → Block} (hp : SPre s₀ lo)
    (hE : Env s₀ P s) (c n : Nat) (hn : n < 8) (hT : Templates s₀ c n s.mem)
    (hv : (s.gpr .r8).setWidth 32 = (cb s₀).extractLsb' 0 32 + BitVec.ofNat 32 (c + 8)) :
    WP isa (.block (prepCounter n)) s fun t =>
      Env s₀ P t ∧ Templates s₀ c (n + 1) t.mem ∧ BufferFrame s t ∧
      Frame [⟨pp s₀ + BitVec.ofNat 64 (652 + 16 * n), 4⟩] s.mem t.mem := by
  refine WP.mono (prepCounter_ok s n (by
    rw [hE.wr, hE.r11]; exact in_sub hp.p_in (by omega_arith))) fun t ⟨hm, hf⟩ => ?_
  rw [hE.r11, hv, BitVec.add_assoc, ← BitVec.ofNat_add] at hm
  have hm' : t.mem = s.mem.writeW (templateAddr s₀ n + BitVec.ofNat 64 12)
      (bswap32 ((cb s₀).extractLsb' 0 32 + BitVec.ofNat 32 (c + n + 8))) := by
    rw [templateWord, show c + n + 8 = c + 8 + n by omega_arith]
    exact hm
  have hF : Frame [⟨pp s₀ + BitVec.ofNat 64 (652 + 16 * n), 4⟩] s.mem t.mem := by
    rw [hm]
    exact (Frame.refl _ _).writeW List.mem_cons_self _ (by
      simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; decide)
  have hW : Frame [workR s₀] s.mem t.mem := hF.sub fun r hr => by
    simp only [List.mem_singleton] at hr
    subst r
    exact ⟨workR s₀, List.mem_singleton_self _, Offset.sub (pp s₀) (d := 652 + 16 * n) (e := 512) (n := 4) (k := 256) (by omega_arith) (by omega_arith)⟩
  refine ⟨hE.buffer hf hW, ?_, hf, hF⟩
  intro i hi
  by_cases he : i = n
  · subst i
    have ht := hT n hn
    simp only [Nat.lt_irrefl, ite_false, Nat.add_zero] at ht
    simpa only [Templates, Nat.lt_add_one, Nat.le_refl, ite_true] using
      (hm' ▸ refreshCounter_ok s.mem (templateAddr s₀ n) (cb s₀) (c + n) 8 ht)
  · have hk : (if i < n + 1 then 8 else 0) = (if i < n then 8 else 0) := by
      (repeat' split) <;> omega_arith
    rw [VG.Proof.Aes.X86_64.AesNi.blockAt_frame hF (fun r hr => by
      simp only [List.mem_singleton] at hr
      subst r
      exact Offset.disjoint (pp s₀) (by omega_arith) (by omega_arith) (by omega_arith)), hk]
    exact hT i hi

/-- Prepare a consecutive portion of the next batch. The AES rounds use
the two instances starting at slots zero and four. -/
theorem prepTemplates_ok {s₀ : State} {lo : Nat} {P : Nat → Block} (hp : SPre s₀ lo)
    (c n k : Nat) (hk : n + k ≤ 8) (s : State) (hE : Env s₀ P s)
    (hT : Templates s₀ c n s.mem)
    (hv : (s.gpr .r8).setWidth 32 = (cb s₀).extractLsb' 0 32 + BitVec.ofNat 32 (c + 8)) :
    WP isa (.block ((List.range k).flatMap fun i => prepCounter (n + i))) s fun t =>
      Env s₀ P t ∧ Templates s₀ c (n + k) t.mem ∧ BufferFrame s t ∧
      Frame [counterR s₀] s.mem t.mem := by
  induction k with
  | zero => exact WP.block_nil ⟨hE, hT, BufferFrame.refl _, Frame.refl _ _⟩
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (ih (by omega_arith)) fun t ⟨hEt, hTt, hf, hm⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine WP.mono (prepTemplate_ok hp hEt c (n + k) (by omega_arith) hTt (by
      rw [hf.gpr .r8 (by decide)]; exact hv)) fun u ⟨hEu, hTu, hf', hm'⟩ => ?_
    refine ⟨hEu, ?_, hf.trans hf', hm.trans (hm'.sub fun r hr => ?_)⟩
    · simpa only [Nat.add_assoc] using hTu
    · simp only [List.mem_singleton] at hr
      subst r
      exact ⟨counterR s₀, List.mem_singleton_self _,
        Offset.sub (pp s₀) (d := 652 + 16 * (n + k)) (e := 640) (n := 4) (k := 128)
          (by omega_arith) (by omega_arith)⟩

end VG.Proof.Gcm.X86_64.StitchAvx8

end

/-! ## Work -/
section

/-! # One hash product in the interleaved pipeline -/

namespace VG.Proof.Gcm.X86_64.StitchAvx8

open VG VG.X86_64
open VG.Proof.Gcm.X86_64.Stitch
open VG.Proof.Gcm.X86_64.Pclmul (Prod prod)
open VG.Spec.Gcm (Block blockAt)
open VG.Impl.Gcm.X86_64.StitchAvx8 (gh8)
open VG.Proof.Aes.X86_64.AesNi (ea_at ofInt_natCast)

/-- What `gh8` reads from the data at `hashBase s hs + d`, byte-reversed
with the mask, is the block in GHASH order. -/
theorem dataIn_eq {s₀ s : State} {P : Nat → Block} (hE : Env s₀ P s) (d k : Nat) (hs : Bool) :
    dataIn s d k hs = blockAt s.mem (hashBase s hs + BitVec.ofNat 64 (d + 16 * (k % 8))) := by
  rw [dataIn, ea_srcAtH, ea_at, ofInt_natCast, hE.r11,
    VG.Proof.Gcm.X86_64.blockAt_eq]
  exact congrArg _ hE.mask

/-- The eight blocks from `a` that a batch hashes: readable, apart from the
working space, and `X` in GHASH order in `m`. -/
structure HashSrc (s₀ : State) (a : Addr) (m : Mem) (X : Nat → Block) : Prop where
  rd : ∀ k < 8, InRegions (s₀.rd ++ s₀.wr) (a + BitVec.ofNat 64 (16 * k)) 16
  sep : ∀ k < 8, Region.Disjoint ⟨a + BitVec.ofNat 64 (16 * k), 16⟩ (pR s₀)
  val : ∀ k < 8, blockAt m (a + BitVec.ofNat 64 (16 * k)) = X k

theorem hashStep_ok {s₀ s : State} {P X : Nat → Block} {y : Block}
    (hp : SPre s₀) (hE : Env s₀ P s) (n : Nat) (hn : n < 8) (hs : Bool)
    (hR : InRegions (s.rd ++ s.wr) (hashBase s hs + BitVec.ofNat 64 (16 * ((n + 1) % 8))) 16)
    (hX : blockAt s.mem (hashBase s hs + BitVec.ofNat 64 (16 * ((n + 1) % 8))) = X ((n + 1) % 8))
    (hy : s.lane .xmm2 0 = y)
    (ha : n ≠ 0 → prod (s.proj 0) = accN X P y n) :
    WP isa (.block (gh8 0 ((n + 1) % 8) hs)) s fun t =>
      Env s₀ P t ∧ prod (t.proj 0) = accN X P y (n + 1) ∧
      t.lane .xmm2 0 = y ∧ YFrame ghRegs s t := by
  have hk : (n + 1) % 8 < 8 := Nat.mod_lt _ (by decide)
  have hpow : power s ((n + 1) % 8) = P ((n + 1) % 8) := by
    simp only [power, ea_at, ofInt_natCast, hE.r11, Nat.mod_mod]
    rw [show 16 * (8 + (n + 1) % 8) = 128 + 16 * ((n + 1) % 8) by omega_arith]
    exact hE.powers _ hk
  have hin : input s 0 ((n + 1) % 8) hs = hashInput X y ((n + 1) % 8) := by
    rw [input, dataIn_eq hE, Nat.mod_mod, Nat.zero_add, hX, hy]
    rfl
  refine WP.mono (gh8_ok s 0 ((n + 1) % 8) hs (by
    simp only [ea_at, ofInt_natCast, hE.rd, hE.wr, hE.r11, Nat.mod_mod]
    exact in_rdwr (in_sub hp.p_in (by omega_arith))) (by
    simpa only [ea_srcAtH, Nat.mod_mod, Nat.zero_add] using hR) (by
    simp only [ea_at, ofInt_natCast, hE.rd, hE.wr, hE.r11]
    exact in_rdwr (in_sub hp.p_in (off := 768) (by decide)))) fun t ⟨hv, hf⟩ => ?_
  refine ⟨hE.yframe hf, ?_, (hf.lane .xmm2 (by decide) 0 (by decide)).trans hy, hf⟩
  rw [hv, hin, hpow, Nat.mod_mod, accN_succ]
  by_cases hz : n = 0
  · subst n
    simp only [Nat.zero_add, Nat.reduceMod, ite_true, accN, List.range_zero, List.foldl_nil]
  · rw [ite_eq_right (by omega_arith : (n + 1) % 8 ≠ 1), ha hz]

end VG.Proof.Gcm.X86_64.StitchAvx8

end

/-! ## Stages -/
section

/-!
# The invariant between AES rounds

`nc` counter slots and `nh` hash inputs have been consumed. Only the two
scratch buffers and `rax` may change between rounds. AES's state registers
and round-key register are absent from the invariant.
-/

namespace VG.Proof.Gcm.X86_64.StitchAvx8

open VG VG.X86_64
open VG.Proof.Gcm.X86_64.Stitch
open VG.Proof.Gcm.X86_64.Pclmul (Prod prod reduceB)
open VG.Impl.Gcm.X86_64.StitchAvx8 (aregs prepCounter gh8 reduceFinal)
open VG.Spec.Gcm (Block)

structure StageInv (s₀ start : State) (P X : Nat → Block) (y : Block)
    (c nc nh : Nat) (finished : Bool) (s : State) : Prop where
  env : Env s₀ P s
  templates : Templates s₀ c nc s.mem
  hash : s.lane .xmm2 0 = if finished then reduceB (accN X P y 8) else y
  product : finished = false → nh ≠ 0 → prod (s.proj 0) = accN X P y nh
  regs : ∀ r, r ≠ .rax → s.gpr r = start.gpr r
  frame : Frame [workR s₀] start.mem s.mem

theorem StageInv.yframe {s₀ start s t : State} {P X : Nat → Block} {y : Block}
    {c nc nh : Nat} {finished : Bool} (h : StageInv s₀ start P X y c nc nh finished s)
    (hf : YFrame (.xmm1 :: aregs) s t) : StageInv s₀ start P X y c nc nh finished t := by
  refine ⟨h.env.yframe hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf.mem]; exact h.templates
  · rw [hf.lane .xmm2 (by decide) 0 (by decide)]; exact h.hash
  · intro hfin hn
    have hp := h.product hfin hn
    simpa only [prod, State.proj_xmm,
      hf.lane .xmm8 (by decide) 0 (by decide), hf.lane .xmm9 (by decide) 0 (by decide),
      hf.lane .xmm10 (by decide) 0 (by decide)] using hp
  · intro r hr; rw [hf.gpr]; exact h.regs r hr
  · rw [hf.mem]; exact h.frame

theorem counter_sub_work (s₀ : State) : Region.Sub (counterR s₀) (workR s₀) :=
  Offset.sub (pp s₀) (d := 640) (e := 512) (n := 128) (k := 256) (by decide) (by decide)

theorem work_sub_p (s₀ : State) : Region.Sub (workR s₀) (pR s₀) :=
  Offset.sub_base (pp s₀) (d := 512) (n := 256) (k := 1024) (by decide)

theorem StageInv.counters {s₀ start s : State} {P X : Nat → Block} {y : Block}
    {c nc nh : Nat} {finished : Bool} (hp : SPre s₀)
    (h : StageInv s₀ start P X y c nc nh finished s) (k : Nat) (hk : nc + k ≤ 8)
    (hv : (start.gpr .r8).setWidth 32 = (cb s₀).extractLsb' 0 32 + BitVec.ofNat 32 (c + 8)) :
    WP isa (.block ((List.range k).flatMap fun i => prepCounter (nc + i))) s fun t =>
      StageInv s₀ start P X y c (nc + k) nh finished t ∧ FlowFrame ghRegs s t := by
  refine WP.mono (prepTemplates_ok hp c nc k hk s h.env h.templates (by
    rw [h.regs .r8 (by decide)]; exact hv)) fun t ⟨hEt, hTt, hf, hm⟩ => ?_
  refine ⟨⟨hEt, hTt, ?_, ?_, ?_, ?_⟩, .of_buffer _ hf⟩
  · rw [hf.lane]; exact h.hash
  · intro hfin hn
    have ha := h.product hfin hn
    simpa only [prod, State.proj_xmm, hf.lane] using ha
  · intro r hr; rw [hf.gpr r hr]; exact h.regs r hr
  · refine h.frame.trans (hm.sub fun r hr => ?_)
    simp only [List.mem_singleton] at hr
    subst r
    exact ⟨workR s₀, List.mem_singleton_self _, counter_sub_work s₀⟩

theorem StageInv.hashStep {s₀ start s : State} {P X : Nat → Block} {y : Block}
    {c nc nh : Nat} (hp : SPre s₀) (h : StageInv s₀ start P X y c nc nh false s)
    (hn : nh < 8) (hs : Bool) (hx : HashSrc s₀ (hashBase start hs) start.mem X) :
    WP isa (.block (gh8 0 ((nh + 1) % 8) hs)) s fun t =>
      StageInv s₀ start P X y c nc (nh + 1) false t ∧ FlowFrame ghRegs s t := by
  have hk : (nh + 1) % 8 < 8 := Nat.mod_lt _ (by decide)
  have hb : hashBase s hs = hashBase start hs := by
    simp only [hashBase, h.regs .rdx (by decide), h.regs .rbx (by decide)]
  refine WP.mono (hashStep_ok hp h.env nh hn hs
    (by rw [h.env.rd, h.env.wr, hb]; exact hx.rd _ hk)
    (by
      rw [hb]
      exact (VG.Proof.Aes.X86_64.AesNi.blockAt_frame h.frame (fun r hr' => by
        simp only [List.mem_singleton] at hr'
        subst r
        exact (hx.sep _ hk).sub_right (work_sub_p s₀))).trans (hx.val _ hk))
    h.hash (h.product rfl))
    fun t ⟨hEt, hat, hyt, hf⟩ => ?_
  refine ⟨⟨hEt, hf.mem ▸ h.templates, hyt, fun _ _ => hat,
    fun r hr' => (congrFun hf.gpr r).trans (h.regs r hr'), hf.mem ▸ h.frame⟩, .of_yframe hf⟩

theorem StageInv.finishHash {s₀ start s : State} {P X : Nat → Block} {y : Block}
    {c nc : Nat} (hp : SPre s₀) (h : StageInv s₀ start P X y c nc 8 false s) :
    WP isa (.block reduceFinal) s fun t =>
      StageInv s₀ start P X y c nc 8 true t ∧ FlowFrame (.xmm1 :: .xmm2 :: ghRegs) s t := by
  refine WP.mono (reduceFinal_ok s (by
    simp only [VG.Proof.Aes.X86_64.AesNi.ea_at, BitVec.ofInt_natCast, h.env.rd, h.env.wr, h.env.r11]
    exact in_rdwr (in_sub hp.p_in (off := 784) (by decide))) (by
    simp only [VG.Proof.Aes.X86_64.AesNi.ea_at, BitVec.ofInt_natCast, h.env.r11]
    exact h.env.poly)) fun t ⟨hv, hf⟩ => ?_
  refine ⟨⟨h.env.yframe hf, ?_, ?_, fun he => Bool.noConfusion he, ?_, ?_⟩,
    (FlowFrame.of_yframe hf).mono (by decide)⟩
  · rw [hf.mem]; exact h.templates
  · rw [hv, h.product rfl (by decide)]; rfl
  · intro r hr; rw [hf.gpr]; exact h.regs r hr
  · rw [hf.mem]; exact h.frame

end VG.Proof.Gcm.X86_64.StitchAvx8

end

/-! ## Memory -/
section

/-! # Preserving scratch constants while writing encrypted data -/

namespace VG.Proof.Gcm.X86_64.StitchAvx8
open VG VG.X86_64
open VG.Proof.Gcm.X86_64.Stitch
open VG.Spec.Gcm (Block)

theorem data_read {s₀ : State} {m m' : Mem} (hp : SPre s₀)
    (h : Frame [dR s₀] m m') (d n : Nat) (hn : d + n ≤ 1024) :
    m'.readW (pp s₀ + BitVec.ofNat 64 d) (8 * n) =
      m.readW (pp s₀ + BitVec.ofNat 64 d) (8 * n) := by
  apply h.readW (r := pR s₀)
  · exact Offset.contains_base _ (by omega_arith) (by omega_arith)
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact hp.d_p.symm
  · omega_arith

theorem Env.writeData {s₀ s t : State} {P : Nat → Block} (hp : SPre s₀)
    (h : Env s₀ P s) (hg : t.gpr = s.gpr) (hr : t.rd = s.rd) (hw : t.wr = s.wr)
    (hm : Frame [dR s₀] s.mem t.mem) : Env s₀ P t := by
  constructor
  · rw [hg]; exact h.rdi
  · rw [hg]; exact h.rsi
  · rw [hg]; exact h.rcx
  · rw [hg]; exact h.r11
  · rw [hg]; exact h.r10
  · intro r h1 h2 h3 h4 h5 h6; rw [hg]; exact h.other r h1 h2 h3 h4 h5 h6
  · exact h.frame.trans (hm.mono (by simp))
  · intro k hk
    exact (data_read hp hm (128 + 16 * k) 16 (by omega_arith)).trans (h.powers k hk)
  · exact (data_read hp hm 768 16 (by decide)).trans h.mask
  · exact (data_read hp hm 784 16 (by decide)).trans h.poly
  · exact (data_read hp hm 800 8 (by decide)).trans h.rounds
  · exact (data_read hp hm 808 8 (by decide)).trans h.data
  · exact (data_read hp hm 816 8 (by decide)).trans h.saved
  · exact hr.trans h.rd
  · exact hw.trans h.wr

/-- Changing loop counters and cursors does not change the environment. -/
theorem Env.move {s₀ s t : State} {P : Nat → Block} (h : Env s₀ P s)
    (hg : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .r8 → r ≠ .r9 → t.gpr r = s.gpr r)
    (hm : t.mem = s.mem) (hr : t.rd = s.rd) (hw : t.wr = s.wr) : Env s₀ P t := by
  constructor
  · rw [hg _ (by decide) (by decide) (by decide) (by decide)]; exact h.rdi
  · rw [hg _ (by decide) (by decide) (by decide) (by decide)]; exact h.rsi
  · rw [hg _ (by decide) (by decide) (by decide) (by decide)]; exact h.rcx
  · rw [hg _ (by decide) (by decide) (by decide) (by decide)]; exact h.r11
  · rw [hg _ (by decide) (by decide) (by decide) (by decide)]; exact h.r10
  · intro r h1 h2 h3 h4 h5 h6; rw [hg r h1 h2 h3 h4]; exact h.other r h1 h2 h3 h4 h5 h6
  · rw [hm]; exact h.frame
  · rw [hm]; exact h.powers
  · rw [hm]; exact h.mask
  · rw [hm]; exact h.poly
  · rw [hm]; exact h.rounds
  · rw [hm]; exact h.data
  · rw [hm]; exact h.saved
  · exact hr.trans h.rd
  · exact hw.trans h.wr

end VG.Proof.Gcm.X86_64.StitchAvx8

end

end

/-! ## Ready -/

@[expose] public section

section

namespace VG.Proof.Gcm.X86_64.StitchAvx8
open VG VG.X86_64
open VG.Proof.Gcm.X86_64.Stitch
open VG.Spec.Gcm (Block)

/-- The state after setup and before the first AES or hash batch. -/
structure Ready (s₀ : State) (P : Nat → Block) (s : State) : Prop where
  env : Env s₀ P s
  templates : Templates s₀ 0 0 s.mem
  counter : (s.gpr .r8).setWidth 32 = (cb s₀).extractLsb' 0 32 + 8
  cursor : s.gpr .rdx = dp s₀
  remaining : s.gpr .r9 = s₀.gpr .r9
  hash : s.lane .xmm2 0 = y₀ s₀
  frame : Frame [pR s₀] s₀.mem s.mem
  /-- The byte-reversal mask, and the counter block as loaded, from which
  `regCounters` builds the first batch's counters. -/
  mask : s.lane .xmm0 0 = revMask
  base : XBinOp.eval .pshufb (s.lane .xmm7 0) revMask = cb s₀

end VG.Proof.Gcm.X86_64.StitchAvx8

end

/-! ## Cursor -/
section

/-! # Public cursor updates and loop conditions -/

namespace VG.Proof.Gcm.X86_64.StitchAvx8
open VG VG.X86_64

theorem next8_ok (s : State) (n : BitVec 32) :
    WP isa (.block [.alu .add .rdx (.imm 128), .alu .sub .r9 (.imm 8), .alu .cmp .r9 (.imm n)]) s
      fun t => t.gpr .rdx = s.gpr .rdx + 128 ∧ t.gpr .r9 = s.gpr .r9 - 8 ∧
        t.cf = some (decide ((s.gpr .r9 - 8).toNat < (n.signExtend 64).toNat)) ∧
        (∀ r, r ≠ .rdx → r ≠ .r9 → t.gpr r = s.gpr r) ∧ (∀ r l, t.lane r l = s.lane r l) ∧
        t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  obtain e128 : BitVec.signExtend 64 (128 : BitVec 32) = 128 := by decide
  obtain e8 : BitVec.signExtend 64 (8 : BitVec 32) = 8 := by decide
  apply WP.of_runBlock
  simp only [reduceCtorEq, ↓reduceIte, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu,
    readSrc, arithFlags, State.setFlags, isa, State.setReg, e128, e8,
    Option.bind_some, Option.some.injEq, exists_eq_left', and_self]
  exact ⟨trivial, trivial, trivial, fun r h1 h2 => by simp only [h2, ↓reduceIte, h1], fun _ _ => rfl, trivial⟩

theorem cmp8_ok (s : State) (n : BitVec 32) :
    WP isa (.block [.alu .cmp .r9 (.imm n)]) s fun t =>
      t.cf = some (decide ((s.gpr .r9).toNat < (n.signExtend 64).toNat)) ∧ YFrame [] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc,
    Option.bind_some, isa, Option.some.injEq, exists_eq_left']
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩

end VG.Proof.Gcm.X86_64.StitchAvx8

end

/-! ## Dispatch -/
section

/-! # Selecting a fixed schedule from the public round count -/

namespace VG.Proof.Gcm.X86_64.StitchAvx8
open VG VG.X86_64
open VG.Proof.Gcm.X86_64.Stitch

open VG.X86_64.RegUpd
open VG.Impl.Aes.X86_64.AesNi (at_)
open VG.Proof.Aes.X86_64.AesNi (ea_at)

/-- `t` is `s` but for `rax` and the flags. -/
structure RaxStep (s t : State) : Prop where
  gpr : ∀ r, r ≠ .rax → t.gpr r = s.gpr r
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  lane : ∀ r, ∀ l < 2, t.lane r l = s.lane r l

theorem key_zf (p : Addr) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ((p + BitVec.ofNat 64 a) - (p + BitVec.ofNat 64 b) == 0) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro e
    obtain e2 := congrArg (· + (p + BitVec.ofNat 64 b)) e
    simp only [BitVec.sub_add_cancel] at e2
    obtain e3 : BitVec.ofNat 64 a = BitVec.ofNat 64 b := (BitVec.add_right_inj p).mp (by simpa using e2)
    have := congrArg BitVec.toNat e3
    simp only [BitVec.toNat_ofNat, Nat.reducePow] at this ha hb
    omega_arith

/-- The first test of the key size: `r10` against `rdi + 160`. -/
private theorem keyCmp10_ok (s : State) {n : Nat} (hn : n < 2 ^ 32)
    (h10 : s.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 (16 * n)) :
    WP isa (.block [.mov .rax (.reg .rdi), .alu .add .rax (.imm 160), .alu .cmp .r10 (.reg .rax)]) s
      fun t => t.zf = some (decide (n = 10)) ∧ t.gpr .rax = s.gpr .rdi + BitVec.ofNat 64 160 ∧
        RaxStep s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc,
    Option.bind_some, Option.map_some, Option.some.injEq, exists_eq_left']
  obtain e : BitVec.signExtend 64 (160 : BitVec 32) = BitVec.ofNat 64 160 := by decide
  refine ⟨?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, fun _ _ _ => rfl⟩⟩
  · simp only [zf_arithFlags, gpr_setReg, gpr_arithFlags, ite_true, reduceCtorEq, ite_false, h10, e]
    rw [key_zf _ (by simp only [Nat.reducePow]; omega_arith) (by decide)]
    simp only [Option.some.injEq]
    exact decide_eq_decide.mpr (by omega_arith)
  · simp [gpr_setReg]
  · simp [gpr_setReg, hr]

/-- The second: `r10` against `rdi + 192`. -/
private theorem keyCmp12_ok (t : State) {p : Addr} {n : Nat} (hn : n < 2 ^ 32)
    (h10 : t.gpr .r10 = p + BitVec.ofNat 64 (16 * n)) (hax : t.gpr .rax = p + BitVec.ofNat 64 160) :
    WP isa (.block [.alu .add .rax (.imm 32), .alu .cmp .r10 (.reg .rax)]) t
      fun u => u.zf = some (decide (n = 12)) ∧ RaxStep t u := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc,
    Option.bind_some, Option.some.injEq, exists_eq_left']
  obtain e : BitVec.signExtend 64 (32 : BitVec 32) = BitVec.ofNat 64 32 := by decide
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, fun _ _ _ => rfl⟩⟩
  · simp only [zf_arithFlags, gpr_setReg, gpr_arithFlags, ite_true, reduceCtorEq, ite_false, h10,
      hax, e, Offset.add_add]
    rw [key_zf _ (by simp only [Nat.reducePow]; omega_arith) (by decide)]
    simp only [Option.some.injEq]
    exact decide_eq_decide.mpr (by omega_arith)
  · simp [gpr_setReg, hr]

/-- The setup, then the loop for the key size, read back from where the
setup saved it. -/
theorem dispatch_ok {s₀ : State} {lo : Nat} (hp : SPre s₀ lo) {su : List Instr} {a b c : Prog isa}
    {R Q : State → Prop} (hsu : WP isa (.block su) s₀ R)
    (hR : ∀ s, R s → s.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 (16 * nr s₀))
    (ha : ∀ s t, R s → RaxStep s t → nr s₀ = 10 → WP isa a t Q)
    (hb : ∀ s t, R s → RaxStep s t → nr s₀ = 12 → WP isa b t Q)
    (hc : ∀ s t, R s → RaxStep s t → nr s₀ = 14 → WP isa c t Q) :
    WP isa (Impl.Gcm.X86_64.StitchAvx8.dispatch su a b c) s₀ Q := by
  obtain hn : nr s₀ < 2 ^ 32 := by rcases hp.rounds with h | h | h <;> omega_arith
  unfold Impl.Gcm.X86_64.StitchAvx8.dispatch
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono hsu fun s hs => ?_
  refine WP.mono (keyCmp10_ok s hn (hR s hs)) fun t ⟨hz, hax, ht⟩ => ?_
  refine WP.ite (decide (nr s₀ = 10)) (by simp only [eval, hz]) (fun he => ha s t hs ht (by simpa using he))
    (fun he => ?_)
  obtain h10 : nr s₀ ≠ 10 := by simpa using he
  obtain hr10 : t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 (16 * nr s₀) := by
    rw [ht.gpr _ (by decide)]; exact hR s hs
  refine WP.seq (WP.mono (keyCmp12_ok t hn hr10 hax) fun u ⟨hz', hu⟩ => ?_)
  obtain ht' : RaxStep s u := ⟨fun r hr => by rw [hu.gpr r hr, ht.gpr r hr], by rw [hu.mem, ht.mem],
    by rw [hu.rd, ht.rd], by rw [hu.wr, ht.wr], fun r l hl => by rw [hu.lane r l hl, ht.lane r l hl]⟩
  refine WP.ite (decide (nr s₀ = 12)) (by simp only [eval, hz'])
    (fun he => hb s u hs ht' (by simpa using he)) (fun he => ?_)
  obtain h12 : nr s₀ ≠ 12 := by simpa using he
  exact hc s u hs ht' (by rcases hp.rounds with he | he | he <;> omega_arith)

/-- What the setup leaves holds after reading the key size back. -/
theorem Ready.rax {s₀ s t : State} {P : Nat → VG.Spec.Gcm.Block} (h : Ready s₀ P s) (ht : RaxStep s t) :
    Ready s₀ P t := by
  have he := h.env
  have hm := ht.mem
  refine ⟨⟨by rw [ht.gpr _ (by decide)]; exact he.rdi, by rw [ht.gpr _ (by decide)]; exact he.rsi,
    by rw [ht.gpr _ (by decide)]; exact he.rcx, by rw [ht.gpr _ (by decide)]; exact he.r11,
    by rw [ht.gpr _ (by decide)]; exact he.r10,
    fun r h1 h2 h3 h4 h5 h6 => by rw [ht.gpr r h1]; exact he.other r h1 h2 h3 h4 h5 h6,
    by rw [hm]; exact he.frame, by rw [hm]; exact he.powers, by rw [hm]; exact he.mask,
    by rw [hm]; exact he.poly, by rw [hm]; exact he.rounds, by rw [hm]; exact he.data,
    by rw [hm]; exact he.saved, by rw [ht.rd]; exact he.rd, by rw [ht.wr]; exact he.wr⟩,
    by rw [hm]; exact h.templates, by rw [ht.gpr _ (by decide)]; exact h.counter,
    by rw [ht.gpr _ (by decide)]; exact h.cursor, by rw [ht.gpr _ (by decide)]; exact h.remaining,
    by rw [ht.lane _ _ (by decide)]; exact h.hash, by rw [hm]; exact h.frame,
    by rw [ht.lane _ _ (by decide)]; exact h.mask, by rw [ht.lane _ _ (by decide)]; exact h.base⟩

end VG.Proof.Gcm.X86_64.StitchAvx8

end

/-! ## Finish -/
section

/-! # Writing the final counter and hash and restoring the entry registers -/

namespace VG.Proof.Gcm.X86_64.StitchAvx8
open VG VG.X86_64
open VG.Proof.Gcm.X86_64.Stitch
open VG.Impl.Gcm.X86_64.StitchAvx8 (finish)
open VG.Impl.Aes.X86_64.AesNi (at_)
open VG.Proof.Aes.X86_64.AesNi (blockAt_frame)
open VG.Spec.Gcm (Block blockAt inc32)

structure FinishPost (s₀ start : State) (n : Nat) (y : Block) (s : State) : Prop where
  counter : blockAt s.mem (cp s₀) = Nat.repeat inc32 n (cb s₀)
  hash : blockAt s.mem (yp s₀) = y
  frame : Frame [cR s₀, yR s₀] start.mem s.mem
  regs : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .r9 → r ≠ .r10 → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem finish_ok {s₀ s : State} {lo : Nat} {P : Nat → Block} (hp : SPre s₀ lo) (hE : Env s₀ P s)
    (n : Nat) (hv : (s.gpr .r8).setWidth 32 = (cb s₀).extractLsb' 0 32 + BitVec.ofNat 32 (n + 8)) :
    WP isa (.block finish) s (FinishPost s₀ s n (s.lane .xmm2 0)) := by
  have hcode : finish = finishHead ++
      ([.vop (.vbin .vpshufb .l128 .xmm2 .xmm2 .xmm0),
        .vmovdquStore .l128 (at_ .rcx 0) .xmm2] : List Instr) ++
      [.vop .vzeroupper] ++ restoreEntry := rfl
  rw [hcode, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (finishHead_ok s (by
    rw [hE.wr, hE.rsi]; exact in_sub hp.c_in (off := 12) (by decide)) (by
    rw [hE.rd, hE.wr, hE.r11]; exact in_rdwr (in_sub hp.p_in (off := 768) (by decide))) (by
    rw [hE.r11, hE.rsi]
    exact (hp.p_c.sub_left (Offset.sub_base (pp s₀) (d := 768) (n := 16) (k := 1024) (by decide))).sub_right
      (Offset.sub_base (cp s₀) (d := 12) (n := 4) (k := 16) (by decide)) |>.sep
      (Region.contains_self _ _) (Region.contains_self _ _)))
    fun t ⟨htM, ht0, htG, htX, htR, htW⟩ => ?_
  obtain hnum : (s.gpr .r8).setWidth 32 - 8 = (cb s₀).extractLsb' 0 32 + BitVec.ofNat 32 n := by
    rw [hv, BitVec.ofNat_add]
    change ((cb s₀).extractLsb' 0 32 + (BitVec.ofNat 32 n + 8)) - 8 = _
    rw [← BitVec.add_assoc, BitVec.add_sub_cancel]
  rw [hE.rsi, hnum] at htM
  obtain fct : Frame [cR s₀] s.mem t.mem := by
    rw [htM]
    exact (Frame.refl _ _).writeW List.mem_cons_self _
      (Offset.contains_base (cp s₀) (d := 12) (n := 4) (k := 16) (by decide) (by decide))
  obtain hcb : blockAt s.mem (cp s₀) = cb s₀ := blockAt_frame hE.frame (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.d_c.symm
    · exact hp.p_c.symm)
  obtain ct : blockAt t.mem (cp s₀) = Nat.repeat inc32 n (cb s₀) := by
    rw [htM]
    obtain hc := refreshCounter_ok s.mem (cp s₀) (cb s₀) 0 n hcb
    simpa only [Nat.zero_add] using hc
  rw [WP.block_append_iff]
  refine WP.mono (store16_ok .xmm2 .xmm2 .rcx t (by
    rw [ht0, hE.r11]; exact hE.mask) (by
    rw [htW, hE.wr, htG _ (by decide) (by decide), hE.rcx]; exact hp.y_in))
    fun u ⟨huM, huG, huR, huW, _⟩ => ?_
  rw [htG _ (by decide) (by decide), hE.rcx, htX _ (by decide) 0 (by decide)] at huM
  obtain fyu : Frame [yR s₀] t.mem u.mem := by
    rw [huM]
    exact (Frame.refl _ _).writeW List.mem_cons_self _ (Region.contains_self _ _)
  obtain fu : Frame [cR s₀, yR s₀] s.mem u.mem :=
    (fct.mono (by simp)).trans (fyu.mono (by simp))
  obtain py : ∀ r ∈ [cR s₀, yR s₀], (pR s₀).Disjoint r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.p_c
    · exact hp.p_y
  obtain saved : ∀ d, d + 8 ≤ 1024 → u.mem.readW (pp s₀ + BitVec.ofNat 64 d) 64 =
      s.mem.readW (pp s₀ + BitVec.ofNat 64 d) 64 := fun d hd =>
    fu.readW (r := pR s₀) (Offset.contains_base _ hd (by omega_arith)) py (by decide)
  obtain ur11 : u.gpr .r11 = pp s₀ := by rw [huG, htG _ (by decide) (by decide), hE.r11]
  rw [WP.block_append_iff, WP.block_cons_iff]
  refine ⟨VOp.exec .vzeroupper u, rfl, ?_⟩
  rw [WP.block_nil_iff]
  refine WP.mono (restoreEntry_ok (VOp.exec .vzeroupper u)
    (by change InRegions (u.rd ++ u.wr) (u.gpr .r11 + BitVec.ofNat 64 808) 8
        rw [huR, huW, htR, htW, hE.rd, hE.wr, ur11]
        exact in_rdwr (in_sub hp.p_in (off := 808) (by decide)))
    (by change InRegions (u.rd ++ u.wr) (u.gpr .r11 + BitVec.ofNat 64 800) 8
        rw [huR, huW, htR, htW, hE.rd, hE.wr, ur11]
        exact in_rdwr (in_sub hp.p_in (off := 800) (by decide))))
    fun v ⟨hv8, hvi, hvG, hvM, hvR, hvW⟩ => ?_
  change v.gpr .r8 = u.mem.readW (u.gpr .r11 + BitVec.ofNat 64 808) 64 at hv8
  change v.gpr .rsi = u.mem.readW (u.gpr .r11 + BitVec.ofNat 64 800) 64 at hvi
  change v.mem = u.mem at hvM
  refine ⟨?_, ?_, hvM ▸ fu, ?_, ?_, ?_⟩
  · rw [hvM]
    exact (blockAt_frame fyu (by
      intro r hr; simp only [List.mem_singleton] at hr; subst r; exact hp.c_y)).trans ct
  · rw [hvM, huM, VG.Proof.Gcm.X86_64.blockAt_store]
  · intro r hax hdx h9 h10
    by_cases h8 : r = .r8
    · subst r
      rw [hv8, ur11, saved 808 (by decide)]; exact hE.data
    by_cases hi : r = .rsi
    · subst r
      rw [hvi, ur11, saved 800 (by decide)]; exact hE.rounds
    · rw [hvG r h8 hi]
      change u.gpr r = s₀.gpr r
      rw [huG, htG r hax h8]
      exact hE.other r hax hdx h8 h9 h10 hi
  · exact hvR.trans (huR.trans (htR.trans hE.rd))
  · exact hvW.trans (huW.trans (htW.trans hE.wr))

end VG.Proof.Gcm.X86_64.StitchAvx8

end

/-! ## SetupPrefix -/
section

/-! # Establishing the batch environment from the saved entry state -/

namespace VG.Proof.Gcm.X86_64.StitchAvx8
open VG VG.X86_64
open VG.Proof.Gcm.X86_64.Stitch
open VG.Impl.Gcm.X86_64.StitchAvx8 (setupC)
open VG.Proof.Gcm.X86_64 (revMask blockAt_eq)
open VG.Impl.Gcm.X86_64.Pclmul (poly)
open VG.Proof.Aes.X86_64.AesNi (blockAt_frame)
open VG.Spec.Gcm (Block blockAt)

theorem setupPrefix_ok {s₀ : State} {lo : Nat} (hp : SPre s₀ lo) (s : State) (P : Nat → Block)
    (hg : ∀ r, r ≠ .rax → s.gpr r = s₀.gpr r)
    (hm : Frame [pR s₀] s₀.mem s.mem) (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr)
    (h0 : s.lane .xmm0 0 = revMask) (h1 : s.lane .xmm1 0 = poly)
    (hP : ∀ k < 8, s.mem.readW (pp s₀ + BitVec.ofNat 64 (128 + 16 * k)) 128 = P k)
    (hsv : s.mem.readW (pp s₀ + 816) 64 = s₀.mem.readW (pp s₀ + 816) 64) :
    WP isa (.block (setupC ++ metaCode ++ counterHead)) s fun t =>
      Env s₀ P t ∧ Frame [pR s₀] s₀.mem t.mem ∧
      t.gpr .rdx = dp s₀ ∧ t.gpr .r9 = s₀.gpr .r9 ∧
      (t.gpr .r8).setWidth 32 = (cb s₀).extractLsb' 0 32 ∧
      XBinOp.eval .pshufb (t.lane .xmm7 0) revMask = cb s₀ ∧ t.lane .xmm2 0 = y₀ s₀ ∧
      t.lane .xmm0 0 = revMask := by
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (setupC_ok s h0 (by rw [hwr, hg _ (by decide)]; exact hp.y_in))
    fun u ⟨hyu, hu10, hax, hdx, hgu, hxu, hmu, hrdu, hwru⟩ => ?_
  obtain gu : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .r10 → u.gpr r = s₀.gpr r :=
    fun r hax hdx h10 => (hgu r hax hdx h10).trans (hg r hax)
  obtain gu11 : u.gpr .r11 = pp s₀ := gu _ (by decide) (by decide) (by decide)
  obtain gu10 : u.gpr .r10 = kp s₀ + BitVec.ofNat 64 (16 * nr s₀) := by
    rw [hu10, hg _ (by decide), hg _ (by decide)]
  obtain guax : u.gpr .rax = cp s₀ := hax.trans (hg _ (by decide))
  obtain gudx : u.gpr .rdx = dp s₀ := hdx.trans (hg _ (by decide))
  obtain hmu0 : Frame [pR s₀] s₀.mem u.mem := hmu ▸ hm
  rw [WP.block_append_iff]
  refine WP.mono (meta_ok u
    (by rw [hwru, hwr, gu11]; exact in_sub hp.p_in (off := 768) (by decide))
    (by rw [hwru, hwr, gu11]; exact in_sub hp.p_in (off := 784) (by decide))
    (by rw [hwru, hwr, gu11]; exact in_sub hp.p_in (off := 808) (by decide))
    (by rw [hwru, hwr, gu11]; exact in_sub hp.p_in (off := 800) (by decide)))
    fun v ⟨hmv, hgv, hxv, hrdv, hwrv⟩ => ?_
  obtain fm : Frame [metaR u] u.mem v.mem := hmv ▸ meta_frame u
  obtain fmv : Frame [pR s₀] s₀.mem v.mem := hmu0.trans (fm.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst r
    exact ⟨pR s₀, List.mem_singleton_self _, by
      simpa only [metaR, gu11] using (Offset.sub_base (pp s₀) (d := 768) (n := 48) (k := 1024) (by decide))⟩)
  obtain gvax : v.gpr .rax = cp s₀ := by rw [hgv]; exact guax
  obtain vcb : blockAt v.mem (cp s₀) = cb s₀ := blockAt_frame fmv (by
    intro r hr; simp only [List.mem_singleton] at hr; subst r; exact hp.p_c.symm)
  refine WP.mono (counterHead_ok v (by
    rw [hrdv, hwrv, hrdu, hwru, hrd, hwr, gvax, BitVec.add_zero]
    exact in_rdwr hp.c_in) (by
    rw [hrdv, hwrv, hrdu, hwru, hrd, hwr, gvax]
    exact in_rdwr (in_sub hp.c_in (off := 12) (by decide))))
    fun t ⟨hti, ht8, ht7, hgt, hxt, hmt, hrdt, hwrt⟩ => ?_
  obtain gt : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .r10 → r ≠ .rsi → r ≠ .r8 →
      t.gpr r = s₀.gpr r := by
    intro r hax hdx h10 hsi h8
    rw [hgt r hsi h8, hgv]; exact gu r hax hdx h10
  obtain ft : Frame [pR s₀] s₀.mem t.mem := hmt ▸ fmv
  obtain ep : Env s₀ P t := by
    constructor
    · exact gt _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hti, gvax]
    · exact gt _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact gt _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hgt _ (by decide) (by decide), hgv]; exact gu10
    · intro r hax hdx h8 h9 h10 hsi; exact gt r hax hdx h10 hsi h8
    · exact ft.mono (by simp)
    · intro k hk
      rw [hmt]
      obtain he : v.mem.readW (pp s₀ + BitVec.ofNat 64 (128 + 16 * k)) 128 =
          u.mem.readW (pp s₀ + BitVec.ofNat 64 (128 + 16 * k)) 128 :=
        fm.readW (r := ⟨pp s₀ + BitVec.ofNat 64 (128 + 16 * k), 16⟩)
          (by simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; decide)
          (by intro r hr; simp only [List.mem_singleton] at hr; subst r
              rw [metaR, gu11]
              exact Offset.disjoint (pp s₀) (by omega_arith) (by omega_arith) (by decide)) (by decide)
      rw [he, hmu]; exact hP k hk
    · rw [hmt, hmv, ← gu11]
      exact (meta_mask u).trans ((hxu _ (by decide) 0 (by decide)).trans h0)
    · rw [hmt, hmv, ← gu11]
      exact (meta_poly u).trans ((hxu _ (by decide) 0 (by decide)).trans h1)
    · rw [hmt, hmv, ← gu11]
      exact (meta_rounds u).trans (gu _ (by decide) (by decide) (by decide))
    · rw [hmt, hmv, ← gu11]
      exact (meta_data u).trans gudx
    · rw [hmt, hmv, ← gu11]
      exact (meta_saved u).trans (by rw [hmu, gu11]; exact hsv)
    · exact hrdt.trans (hrdv.trans (hrdu.trans hrd))
    · exact hwrt.trans (hwrv.trans (hwru.trans hwr))
  refine ⟨ep, ft, ?_, gt _ (by decide) (by decide) (by decide) (by decide) (by decide), ?_, ?_, ?_, ?_⟩
  · rw [hgt _ (by decide) (by decide), hgv]; exact gudx
  · rw [ht8, gvax, VG.Proof.Aes.X86_64.icb_lo, vcb]
  · rw [ht7, gvax, BitVec.add_zero, ← blockAt_eq]; exact vcb
  · rw [hxt _ (by decide), hxv, hyu, hg _ (by decide)]
    exact blockAt_frame hm (by
      intro r hr; simp only [List.mem_singleton] at hr; subst r; exact hp.p_y.symm)
  · rw [hxt _ (by decide), hxv]; exact (hxu _ (by decide) 0 (by decide)).trans h0

end VG.Proof.Gcm.X86_64.StitchAvx8

end

/-! ## Seeds -/
section

/-! # Seeding the first eight counter templates -/

namespace VG.Proof.Gcm.X86_64.StitchAvx8
open VG VG.X86_64
open VG.Proof.Gcm.X86_64.Stitch
open VG.Spec.Gcm (Block blockAt inc32)
open VG.Impl.Aes.X86_64.AesNi (at_)
open VG.Impl.Gcm.X86_64.StitchAvx8 (prepCounter)
open VG.Proof.Gcm.X86_64 (revMask blockAt_eq)

def Seeded (s₀ : State) (n : Nat) (m : Mem) : Prop :=
  ∀ i < 8, blockAt m (templateAddr s₀ i) = Nat.repeat inc32 (if i < n then i else 0) (cb s₀)

theorem Seeded.done {s₀ : State} {m : Mem} (h : Seeded s₀ 8 m) : Templates s₀ 0 0 m := by
  intro i hi
  simpa only [hi, ite_true, Nat.zero_add, Nat.not_lt_zero, ite_false, Nat.add_zero] using h i hi

theorem copyTemplate_ok {s₀ s : State} {P : Nat → Block} {lo : Nat} (hp : SPre s₀ lo)
    (hE : Env s₀ P s) (i : Nat) (hi : i < 8)
    (hC : XBinOp.eval .pshufb (s.lane .xmm7 0) revMask = cb s₀) :
    WP isa (.block [.vmovdquStore .l128 (at_ .r11 (640 + 16 * i)) .xmm7]) s fun t =>
      Env s₀ P t ∧ blockAt t.mem (templateAddr s₀ i) = cb s₀ ∧ BufferFrame s t ∧
      Frame [⟨templateAddr s₀ i, 16⟩] s.mem t.mem := by
  obtain hw : InRegions s.wr (s.ea (at_ .r11 (640 + 16 * i))) 16 := by
    rw [VG.Proof.Aes.X86_64.AesNi.ea_at, BitVec.ofInt_natCast, hE.wr, hE.r11]
    exact in_sub hp.p_in (by omega_arith)
  obtain hw' : InRegions s.wr (pp s₀ + BitVec.ofNat 64 (640 + 16 * i)) 16 := by
    simpa only [VG.Proof.Aes.X86_64.AesNi.ea_at, BitVec.ofInt_natCast, hE.r11] using hw
  rw [WP.block_cons_iff]
  refine ⟨s.setMem (s.mem.writeW (templateAddr s₀ i) (s.lane .xmm7 0)), ?_, ?_⟩
  · simp only [exec, isa, State.store128_eq,
      VG.Proof.Aes.X86_64.AesNi.ea_at, BitVec.ofInt_natCast, hE.r11, hw', ite_true]
    rfl
  obtain hf : BufferFrame s (s.setMem (s.mem.writeW (templateAddr s₀ i) (s.lane .xmm7 0))) :=
    ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  obtain hm : Frame [⟨templateAddr s₀ i, 16⟩] s.mem
      (s.mem.writeW (templateAddr s₀ i) (s.lane .xmm7 0)) :=
    (Frame.refl _ _).writeW List.mem_cons_self _ (by
      simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; decide)
  refine WP.block_nil ⟨hE.buffer hf (hm.sub fun r hr => ?_), ?_, hf, hm⟩
  · simp only [List.mem_singleton] at hr
    subst r
    exact ⟨workR s₀, List.mem_singleton_self _,
      Offset.sub (pp s₀) (d := 640 + 16 * i) (e := 512) (n := 16) (k := 256) (by omega_arith) (by omega_arith)⟩
  · rw [State.setMem_mem, blockAt_eq, Mem.readW_writeW_self s.mem _ 16 _ (by decide)]
    exact hC

theorem copyTemplates_ok {s₀ : State} {P : Nat → Block} {lo : Nat} (hp : SPre s₀ lo)
    (s : State) (hE : Env s₀ P s)
    (hC : XBinOp.eval .pshufb (s.lane .xmm7 0) revMask = cb s₀)
    (n : Nat) (hn : n ≤ 8) :
    WP isa (.block ((List.range n).map fun i =>
      .vmovdquStore .l128 (at_ .r11 (640 + 16 * i)) .xmm7)) s fun t =>
      Env s₀ P t ∧ (∀ i < n, blockAt t.mem (templateAddr s₀ i) = cb s₀) ∧
      BufferFrame s t ∧ Frame [counterR s₀] s.mem t.mem := by
  induction n with
  | zero => exact WP.block_nil ⟨hE, fun _ h => (Nat.not_lt_zero _ h).elim, .refl _, .refl _ _⟩
  | succ n ih =>
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (ih (by omega_arith)) fun t ⟨hEt, hTt, hf, hm⟩ => ?_
    simp only [List.map_cons, List.map_nil]
    refine WP.mono (copyTemplate_ok hp hEt n (by omega_arith) (by rw [hf.lane]; exact hC))
      fun u ⟨hEu, hTu, hf', hm'⟩ => ?_
    refine ⟨hEu, fun i hi => ?_, hf.trans hf', hm.trans (hm'.sub fun r hr => ?_)⟩
    · by_cases he : i = n
      · subst i; exact hTu
      · exact (VG.Proof.Aes.X86_64.AesNi.blockAt_frame hm' (by
          intro r hr; simp only [List.mem_singleton] at hr; subst r
          exact Offset.disjoint (pp s₀) (d := 640 + 16 * i) (e := 640 + 16 * n)
            (n := 16) (k := 16) (by omega_arith) (by omega_arith) (by omega_arith))).trans (hTt i (by omega_arith))
    · simp only [List.mem_singleton] at hr; subst r
      exact ⟨counterR s₀, List.mem_singleton_self _,
        Offset.sub (pp s₀) (d := 640 + 16 * n) (e := 640) (n := 16) (k := 128) (by omega_arith) (by omega_arith)⟩

theorem seedTemplate_ok {s₀ s : State} {P : Nat → Block} {lo : Nat} (hp : SPre s₀ lo)
    (hE : Env s₀ P s) (n : Nat) (hn : n < 8) (hT : Seeded s₀ n s.mem)
    (hv : (s.gpr .r8).setWidth 32 = (cb s₀).extractLsb' 0 32) :
    WP isa (.block (prepCounter n)) s fun t =>
      Env s₀ P t ∧ Seeded s₀ (n + 1) t.mem ∧ BufferFrame s t ∧
      Frame [⟨pp s₀ + BitVec.ofNat 64 (652 + 16 * n), 4⟩] s.mem t.mem := by
  refine WP.mono (prepCounter_ok s n (by
    rw [hE.wr, hE.r11]; exact in_sub hp.p_in (by omega_arith))) fun t ⟨hm, hf⟩ => ?_
  rw [hE.r11, hv] at hm
  obtain hF : Frame [⟨pp s₀ + BitVec.ofNat 64 (652 + 16 * n), 4⟩] s.mem t.mem := by
    rw [hm]
    exact (Frame.refl _ _).writeW List.mem_cons_self _ (by
      simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; decide)
  refine ⟨hE.buffer hf (hF.sub fun r hr => ?_), ?_, hf, hF⟩
  · simp only [List.mem_singleton] at hr; subst r
    exact ⟨workR s₀, List.mem_singleton_self _,
      Offset.sub (pp s₀) (d := 652 + 16 * n) (e := 512) (n := 4) (k := 256) (by omega_arith) (by omega_arith)⟩
  · intro i hi
    by_cases he : i = n
    · subst i
      obtain htn : blockAt s.mem (templateAddr s₀ n) = Nat.repeat inc32 0 (cb s₀) := by
        simpa only [Nat.lt_irrefl, ite_false] using hT n hn
      rw [hm, ← templateWord]
      simpa only [Nat.zero_add, Nat.lt_add_one, Nat.le_refl, ite_true] using
        refreshCounter_ok s.mem (templateAddr s₀ n) (cb s₀) 0 n htn
    · have hk : (if i < n + 1 then i else 0) = (if i < n then i else 0) := by
        (repeat' split) <;> omega_arith
      rw [VG.Proof.Aes.X86_64.AesNi.blockAt_frame hF (by
        intro r hr; simp only [List.mem_singleton] at hr; subst r
        exact Offset.disjoint (pp s₀) (by omega_arith) (by omega_arith) (by omega_arith)), hk]
      exact hT i hi

theorem seedTemplates_ok {s₀ : State} {P : Nat → Block} {lo : Nat} (hp : SPre s₀ lo)
    (s : State) (hE : Env s₀ P s) (hT : Seeded s₀ 0 s.mem)
    (hv : (s.gpr .r8).setWidth 32 = (cb s₀).extractLsb' 0 32) (n : Nat) (hn : n ≤ 8) :
    WP isa (.block ((List.range n).flatMap prepCounter)) s fun t =>
      Env s₀ P t ∧ Seeded s₀ n t.mem ∧ BufferFrame s t ∧ Frame [counterR s₀] s.mem t.mem := by
  induction n with
  | zero => exact WP.block_nil ⟨hE, hT, .refl _, .refl _ _⟩
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (ih (by omega_arith)) fun t ⟨hEt, hTt, hf, hm⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine WP.mono (seedTemplate_ok hp hEt n (by omega_arith) hTt (by
      rw [hf.gpr .r8 (by decide)]; exact hv)) fun u ⟨hEu, hTu, hf', hm'⟩ => ?_
    refine ⟨hEu, hTu, hf.trans hf', hm.trans (hm'.sub fun r hr => ?_)⟩
    simp only [List.mem_singleton] at hr; subst r
    exact ⟨counterR s₀, List.mem_singleton_self _,
      Offset.sub (pp s₀) (d := 652 + 16 * n) (e := 640) (n := 4) (k := 128) (by omega_arith) (by omega_arith)⟩

end VG.Proof.Gcm.X86_64.StitchAvx8

end

/-! ## SetupTail -/
section

namespace VG.Proof.Gcm.X86_64.StitchAvx8
open VG VG.X86_64
open VG.Proof.Gcm.X86_64.Stitch
open VG.Impl.Aes.X86_64.AesNi (at_)
open VG.Impl.Gcm.X86_64.StitchAvx8 (prepCounter)
open VG.Proof.Gcm.X86_64 (revMask)
open VG.Spec.Gcm (Block)

def counterTail : List Instr :=
  (List.range 8).map (fun i => .vmovdquStore .l128 (at_ .r11 (640 + 16 * i)) .xmm7) ++
  (List.range 8).flatMap prepCounter ++ [.alu32 .add .r8 (.imm 8)]

theorem counterTail_ok {s₀ s : State} {P : Nat → Block} {lo : Nat} (hp : SPre s₀ lo)
    (hE : Env s₀ P s) (hC : XBinOp.eval .pshufb (s.lane .xmm7 0) revMask = cb s₀)
    (hv : (s.gpr .r8).setWidth 32 = (cb s₀).extractLsb' 0 32) :
    WP isa (.block counterTail) s fun t => Env s₀ P t ∧ Templates s₀ 0 0 t.mem ∧
      (t.gpr .r8).setWidth 32 = (cb s₀).extractLsb' 0 32 + 8 ∧
      (∀ r, r ≠ .rax → r ≠ .r8 → t.gpr r = s.gpr r) ∧
      (∀ r l, t.lane r l = s.lane r l) ∧ Frame [counterR s₀] s.mem t.mem := by
  rw [counterTail, List.append_assoc, WP.block_append_iff]
  refine WP.mono (copyTemplates_ok hp s hE hC 8 (by decide)) fun u ⟨hu, hc, hf, hm⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (seedTemplates_ok hp u hu (by
    intro i hi; simpa only [Nat.not_lt_zero, ite_false, Nat.repeat] using hc i hi)
    (by rw [hf.gpr .r8 (by decide)]; exact hv) 8 (by decide)) fun v ⟨hvE, hvT, hvF, hvM⟩ => ?_
  refine WP.mono (bump_ok v) fun t ⟨ht8, htG, htM, htX, htR, htW⟩ => ?_
  refine ⟨hvE.move (fun r _ _ h8 _ => htG r h8) htM htR htW,
    htM ▸ hvT.done, ?_, ?_, ?_, htM ▸ hm.trans hvM⟩
  · rw [ht8, hvF.gpr .r8 (by decide), hf.gpr .r8 (by decide), hv]
  · intro r hax h8; rw [htG r h8, hvF.gpr r hax, hf.gpr r hax]
  · intro r l; rw [htX, hvF.lane, hf.lane]

end VG.Proof.Gcm.X86_64.StitchAvx8

end
