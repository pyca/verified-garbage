module

import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksVerifiedP
public import VerifiedGarbage.Spec.Gcm.OutOfPlace
public import VerifiedGarbage.Proof.Gcm.OutOfPlaceContract
public import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksTo.Contract
public import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksTo.Piece
public import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.Call
public import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.SpecTo
import VerifiedGarbage.Proof.AesGcm.X86_64.Absorb
public import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksTo.Mid
import VerifiedGarbage.Proof.AesGcm.X86_64.FnCT
import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
meta import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksTo.Piece
meta import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksTo.Mid
meta import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.Call
meta import VerifiedGarbage.Proof.AesGcm.X86_64.FnCT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Impl.AesGcm.X86_64
meta import VerifiedGarbage.Impl.AesGcm.X86_64.BlocksTo
meta import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.TCB.X86_64.Isa
meta import VerifiedGarbage.TCB.X86_64.State
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Gcm.Be64
meta import VerifiedGarbage.Impl.Gcm.X86_64
meta import VerifiedGarbage.Impl.Gcm.X86_64.Pclmul
meta import VerifiedGarbage.Proof.Aes.X86_64.Vaes.Rounds
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Cmp
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Fn
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Loops
meta import VerifiedGarbage.Proof.Cmac.Frame
meta import VerifiedGarbage.Proof.Cmac.Spec
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.RegSetOrder
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Masked
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Framework.X86_64.Sse
meta import VerifiedGarbage.Proof.Gcm.Be64
meta import VerifiedGarbage.Proof.Gcm.Bits
meta import VerifiedGarbage.Proof.Gcm.Spec
import VerifiedGarbage.Proof.AesGcm.X86_64.Run
import VerifiedGarbage.Proof.AesGcm.X86_64.Blocks.Full
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.Env
import VerifiedGarbage.Proof.Framework.TaintBatch
meta import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.SpecTo
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Blocks.Full
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Run
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Env
meta import VerifiedGarbage.Proof.Framework.TaintBatch
public import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.Gcm.Split
import VerifiedGarbage.Proof.Gcm.Ctr
import VerifiedGarbage.Proof.Gcm.Stream
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.AesGcm.X86_64.Mask
public import VerifiedGarbage.Impl.AesGcm.X86_64.BlocksTo
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.Covers
public import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.AesGcm.X86_64.Loops
import VerifiedGarbage.Proof.Cmac.Stream
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Spec.Aes
meta import VerifiedGarbage.Proof.Framework.X86_64.Frame
meta import VerifiedGarbage.Proof.Gcm.Split
meta import VerifiedGarbage.Proof.Gcm.Ctr
meta import VerifiedGarbage.Proof.Gcm.Stream
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Mask
meta import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Proof.Framework.Covers
meta import VerifiedGarbage.Proof.Framework.WriteBytes
meta import VerifiedGarbage.Proof.Cmac.Stream
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Spec.Aes
public import VerifiedGarbage.Proof.AesGcm.X86_64.Blocks.Stitch
import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.TacticTemplate
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Blocks.Stitch
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
meta import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
meta import VerifiedGarbage.Proof.Aes.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.TacticTemplate

/-! ### `AesGcm.X86_64.BlocksTo.Stitch`, which this module and modules that import it used -/

section

/-!
# AES-GCM on whole blocks out of place, x86-64: the first `16 ⌊n / 16⌋` blocks in one pass

Untrusted: everything here is checked by Lean. After the entry, if there are
at least 16 blocks, `r9` becomes `16 ⌊n / 16⌋` and `r11` the working space
(`split_ok`), which with the output in `r10` and the other arguments still in
their registers meets what the out-of-place interleaved loops need
(`spreTo_of`). The comparison of the count of blocks with 16
(`cmp16_ok`), or with the minimum the loops need (`cmpMinimum_ok`), sets
`CF` if there are fewer.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.BlocksTo

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.BlocksTo
open VG.Proof.Gcm.X86_64.Stitch (CtxMode SPreTo EPostTo StitchToOkM)
open VG.Spec.Gcm (Block blockAt blocksAt ctxCiph ctxH ctr32 ghashFrom inc32)

/-- The registers the entry leaves as they were. -/
def argRegs : List Reg := [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]

theorem contains_prefix (a : Addr) {k L : Nat} (h : k ≤ L) : (⟨a, L⟩ : Region).Contains a k := by
  simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; exact h

section
variable {aligned : Bool} {M : CtxMode} {s : State} (hp : BT M s)
include hp

/-- `r9 := 16 ⌊r9 / 16⌋` and `r11` at the powers. -/
theorem split_ok {s₁ : State} (h9 : s₁.gpr .r9 = s.gpr .r9) (h11 : s₁.gpr .r11 = S s) :
    WP isa (.block (([.mov .rax (.reg .r9), .alu .and .rax (imm 15), .alu .sub .r9 (.reg .rax)] : List Instr) ++
      Blocks.scratchSetup aligned)) s₁ fun s₃ =>
      s₃.gpr .r9 = BitVec.ofNat 64 (n s - n s % 16) ∧ s₃.gpr .r11 = S s + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s)) ∧
      (∀ r, r ≠ .rax → r ≠ .r9 → r ≠ .r11 → s₃.gpr r = s₁.gpr r) ∧
      s₃.mem = s₁.mem ∧ s₃.rd = s₁.rd ∧ s₃.wr = s₁.wr := by
  exact WP.mono (Blocks.split_ok (aligned := aligned) (s := s) h9) fun st ⟨a, b, c, d, e, f⟩ =>
    ⟨a, by rw [b, h11]; exact AlignedScratch.ptr_eq aligned (S s) hp.w_s, c, d, e, f⟩

omit hp in
/-- What the out-of-place loops need, from the arguments in their
registers, `r9 = 16 ⌊n / 16⌋`, the output in `r10` and the working space in
`r11`. -/
theorem spreTo_of {aliasOK compact : Bool} (hp : BT M s aliasOK compact) {q lo : Nat} {s₃ : State} (hq16 : lo ≤ q) (hqle : q ≤ n s) (h9 : s₃.gpr .r9 = BitVec.ofNat 64 q)
    (hg : ∀ r ∈ argRegs, s₃.gpr r = s.gpr r) (h10 : s₃.gpr .r10 = Dst s compact)
    (h11 : s₃.gpr .r11 = S s compact + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s compact))) (hrd : s₃.rd = s.rd)
    (hwr : s₃.wr = s.wr) (hf₃ : Frame [kR' s compact] s.mem s₃.mem) : SPreTo M s₃ lo := by
  obtain hn : n s < 2 ^ 64 := (s.gpr .r9).isLt
  obtain hq : (s₃.gpr .r9).toNat = q := by rw [h9, toNat_ofNat_of_lt (by omega_using [hqle, hn])]
  obtain hqn : 16 * q ≤ n s * 16 := by omega_using [hqle]
  obtain pd : Region.Sub ⟨Dst s compact, 16 * q⟩ (dR s compact) := Region.sub_prefix hqn
  obtain pr : Region.Sub ⟨Src s, 16 * q⟩ (srcR s) := Region.sub_prefix hqn
  obtain ps : Region.Sub ⟨S s compact + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s compact)), 1024⟩ (sR s compact) := Offset.sub_base _ (by have := AlignedScratch.offset_bounds aligned (S s compact); omega_using [this])
  have hws := hp.w_s
  obtain ts : (S s compact + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s compact))).toNat = (S s compact).toNat + AlignedScratch.offset aligned (S s compact) := by
    obtain ho := AlignedScratch.offset_bounds aligned (S s compact)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [ho] : AlignedScratch.offset aligned (S s compact) < 2^64), Nat.mod_eq_of_lt (by omega_using [hws, ho])]
  obtain ek : s₃.gpr .rdi = K s := hg _ (by simp [argRegs])
  obtain er : s₃.gpr .rsi = s.gpr .rsi := hg _ (by simp [argRegs])
  obtain ec : s₃.gpr .rdx = C s := hg _ (by simp [argRegs])
  obtain ey : s₃.gpr .rcx = Y s := hg _ (by simp [argRegs])
  obtain ed : s₃.gpr .r8 = Src s := hg _ (by simp [argRegs])
  have rd : s.rd = [kR M s, srcR s, aR s compact] := hp.rd
  have wr : s.wr = wR s compact := hp.wr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
  simp only [Gcm.X86_64.Stitch.nr, Gcm.X86_64.Stitch.nb, Gcm.X86_64.Stitch.kp,
    Gcm.X86_64.Stitch.cp, Gcm.X86_64.Stitch.yp, Gcm.X86_64.Stitch.sp, Gcm.X86_64.Stitch.op, Gcm.X86_64.Stitch.pp,
    Gcm.X86_64.Stitch.cR, Gcm.X86_64.Stitch.yR, Gcm.X86_64.Stitch.sR, Gcm.X86_64.Stitch.oR,
    Gcm.X86_64.Stitch.pR, ek, er, ec, ey, ed, h10, h11, hq, hrd, hwr]
  exacts [hp.rounds, by omega_using [hq16], ⟨kR M s, by rw [rd]; simp, Region.contains_self _ _⟩,
    ⟨cR s, by rw [wr]; simp, Region.contains_self _ _⟩, ⟨yR s, by rw [wr]; simp, Region.contains_self _ _⟩,
    ⟨srcR s, by rw [rd]; simp, contains_prefix _ hqn⟩, ⟨dR s compact, by rw [wr]; simp, contains_prefix _ hqn⟩,
    ⟨sR s compact, by rw [wr]; simp, Offset.contains_base _ (by have := AlignedScratch.offset_bounds aligned (S s compact); omega_using [this]) (by have := AlignedScratch.offset_bounds aligned (S s compact); omega_using [ts])⟩,
    hp.k_c, hp.k_y, hp.k_d.sub_right pd, hp.k_s.sub_right ps,
    hp.c_r.symm.sub_left pr, hp.y_r.symm.sub_left pr, hp.layout.imp_right (fun apart => (apart.sub_left pr).sub_right pd),
    (hp.r_s.sub_left pr).sub_right ps, hp.c_d.symm.sub_left pd, hp.y_d.symm.sub_left pd,
    (hp.d_s.sub_left pd).sub_right ps, hp.c_s.symm.sub_left ps, hp.y_s.symm.sub_left ps, hp.c_y,
    by have := hp.w_r; omega_using [hqle, this], by have := hp.w_d; omega_using [hqle, this], hp.w_k, by rw [ts]; have := AlignedScratch.offset_bounds aligned (S s compact); omega_using [hws, this],
    M.frame hf₃ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hp.k_s.sub_right kR'_sub) hp.w_k hp.ok]

omit hp in
/-- `Mid` after the out-of-place loops, from what they leave. -/
private theorem postToFacts {aliasOK compact : Bool} (hp : BT M s aliasOK compact) {q : Nat} {s₃ s₄ : State} (hqn : q ≤ n s) (h9 : s₃.gpr .r9 = BitVec.ofNat 64 q)
    (hg : ∀ r ∈ argRegs, s₃.gpr r = s.gpr r) (hcs : ∀ r ∈ calleeSaved, s₃.gpr r = s.gpr r)
    (h10 : s₃.gpr .r10 = Dst s compact) (h11 : s₃.gpr .r11 = S s compact + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s compact)))
    (hf₃ : Frame [kR' s compact] s.mem s₃.mem)
    (P : EPostTo s₃ s₄) : (∀ r ∈ calleeSaved, s₄.gpr r = s.gpr r) ∧
      Frame (wR s compact) s.mem s₄.mem ∧ blocksAt s₄.mem (Dst s compact) q = ct s q ∧
      blockAt s₄.mem (C s) = Nat.repeat inc32 q (cb s) ∧
      blockAt s₄.mem (Y s) = ghashFrom (hk s) (y₀ s) (ct s q) ∧
      (∀ k, Kept s k s₃.mem compact → Kept s k s₄.mem compact) := by
  obtain hn : n s < 2 ^ 64 := (s.gpr .r9).isLt
  have data := P.data
  have ctr := P.ctr
  have frame := P.frame
  have y := P.y
  obtain hq9 : (s₃.gpr .r9).toNat = q := by rw [h9, toNat_ofNat_of_lt (by omega_using [hqn, hn])]
  obtain ek : s₃.gpr .rdi = K s := hg _ (by simp [argRegs])
  obtain er : s₃.gpr .rsi = s.gpr .rsi := hg _ (by simp [argRegs])
  obtain ec : s₃.gpr .rdx = C s := hg _ (by simp [argRegs])
  obtain ey : s₃.gpr .rcx = Y s := hg _ (by simp [argRegs])
  obtain ed : s₃.gpr .r8 = Src s := hg _ (by simp [argRegs])
  simp only [Gcm.X86_64.Stitch.cR, Gcm.X86_64.Stitch.yR, Gcm.X86_64.Stitch.oR, Gcm.X86_64.Stitch.pR,
    Gcm.X86_64.Stitch.cp, Gcm.X86_64.Stitch.yp, Gcm.X86_64.Stitch.op, Gcm.X86_64.Stitch.pp,
    Gcm.X86_64.Stitch.nb, ec, ey, h10, h11, hq9] at frame
  simp only [Gcm.X86_64.Stitch.op, Gcm.X86_64.Stitch.sp, Gcm.X86_64.Stitch.nb, Gcm.X86_64.Stitch.cb,
    Gcm.X86_64.Stitch.cp, Gcm.X86_64.Stitch.ciph, Gcm.X86_64.Stitch.sch, Gcm.X86_64.Stitch.nr,
    Gcm.X86_64.Stitch.kp, ek, er, ec, ed, h10, hq9] at data
  simp only [Gcm.X86_64.Stitch.cp, Gcm.X86_64.Stitch.cb, Gcm.X86_64.Stitch.nb, ec, hq9] at ctr
  simp only [Gcm.X86_64.Stitch.yp, Gcm.X86_64.Stitch.hk, Gcm.X86_64.Stitch.y₀, Gcm.X86_64.Stitch.kp,
    Gcm.X86_64.Stitch.op, Gcm.X86_64.Stitch.nb, ey, ek, h10, hq9] at y
  obtain kd : ∀ r ∈ [kR' s compact], (kR M s).Disjoint r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hp.k_s.sub_right kR'_sub
  obtain hRb : 16 * (R s + 1) ≤ 256 := by rcases hp.rounds with h | h | h <;> simp only [R, h] <;> decide
  obtain eK : Spec.Aes.bytesAt s₃.mem (K s) (16 * (R s + 1)) = Spec.Aes.bytesAt s.mem (K s) (16 * (R s + 1)) :=
    bytesAt_frame hf₃ (fun r hr => (kd r hr).sub_left (Region.sub_prefix (Nat.le_trans hRb M.ge)))
      (by have := hp.w_k; have := M.ge; omega_using [hRb])
  obtain eH : blockAt s₃.mem (K s + 240) = hk s :=
    block_kR' hf₃ ((hp.k_s.sub_right kR'_sub).sub_left (Offset.sub_base (d := 240) _ (by have := M.ge; omega_using [this])))
  obtain eC : blockAt s₃.mem (C s) = cb s := block_kR' hf₃ (kR'_disj hp _ (by simp)).symm
  obtain eY : blockAt s₃.mem (Y s) = y₀ s := block_kR' hf₃ (kR'_disj hp _ (by simp)).symm
  obtain pr : Region.Sub ⟨Src s, 16 * q⟩ (srcR s) := Region.sub_prefix (by omega_using [hqn])
  obtain eS : blocksAt s₃.mem (Src s) q = blocksAt s.mem (Src s) q := blocksAt_frame hf₃ (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact (hp.r_s.sub_left pr).sub_right kR'_sub)
    (by have := hp.w_r; omega_using [hqn, this])
  rw [eK, eC, eS] at data
  rw [eC] at ctr
  rw [eH, eY, data] at y
  obtain pd : Region.Sub ⟨Dst s compact, 16 * q⟩ (dR s compact) := Region.sub_prefix (by omega_using [hqn])
  obtain sk : Region.Disjoint (kR' s compact) ⟨S s compact + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s compact)), 1024⟩ :=
    Offset.base_disjoint _ (by have := AlignedScratch.offset_bounds aligned (S s compact); omega_using [this]) (by have := hp.w_s; have := AlignedScratch.offset_bounds aligned (S s compact); omega_using [this])
  obtain fk : ∀ r ∈ [cR s, yR s, (⟨Dst s compact, 16 * q⟩ : Region), (⟨S s compact + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s compact)), 1024⟩ : Region)],
      (kR' s compact).Disjoint r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact kR'_disj hp _ (by simp)
    · exact kR'_disj hp _ (by simp)
    · exact (kR'_disj hp (dR s compact) (by simp)).sub_right pd
    · exact sk
  obtain fw : Frame (wR s compact) s.mem s₄.mem := by
    refine (frame_kR' hf₃).trans (frame.sub fun r hr => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨cR s, by simp, fun _ h => h⟩
    · exact ⟨yR s, by simp, fun _ h => h⟩
    · exact ⟨dR s compact, by simp, pd⟩
    · exact ⟨sR s compact, by simp, Offset.sub_base _ (by have := AlignedScratch.offset_bounds aligned (S s compact); omega_using [this])⟩
  refine ⟨?_, fw, data, ctr, y, fun _ h => h.frame frame fk⟩
  intro r hr
  have hr' : r ≠ .rax ∧ r ≠ .rdx ∧ r ≠ .r8 ∧ r ≠ .r9 ∧ r ≠ .r10 := by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [P.gpr r hr'.1 hr'.2.1 hr'.2.2.1 hr'.2.2.2.1 hr'.2.2.2.2]; exact hcs r hr

omit hp in
/-- `cmp r9, 16`. -/
theorem cmp16_ok {s₁ : State} (h9 : s₁.gpr .r9 = s.gpr .r9) :
    WP isa (.block [.alu .cmp .r9 (imm 16)]) s₁ fun s₂ => s₂.gpr = s₁.gpr ∧ s₂.mem = s₁.mem ∧
      s₂.rd = s₁.rd ∧ s₂.wr = s₁.wr ∧ s₂.cf = some (decide (n s < 16)) := by
  obtain e16 : BitVec.signExtend 64 (BitVec.ofNat 32 16) = 16 := by decide
  apply WP.of_runBlock
  simp only [imm, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, arithFlags, State.setFlags,
    isa, e16, h9, Option.bind_some, Option.some.injEq, exists_eq_left']
  simp

omit hp in
def minimumFor (minimum count : Nat) : Nat :=
  if minimum = 5 then (if count % 4 = 0 then 16 else 5) else minimum

omit hp in
theorem cmpMinimum_ok {minimum : Nat} (cut : (minimum = 2 ∨ minimum = 5) ∨ minimum = 16)
    {s₁ : State} (h9 : s₁.gpr .r9 = s.gpr .r9) :
    WP isa (compareCount minimum) s₁ fun s₂ => s₂.gpr = s₁.gpr ∧ s₂.mem = s₁.mem ∧
      s₂.rd = s₁.rd ∧ s₂.wr = s₁.wr ∧ s₂.cf = some (decide (n s < minimumFor minimum (n s))) := by
  rcases cut with (rfl | rfl) | rfl
  · have e : BitVec.signExtend 64 (BitVec.ofNat 32 2) = 2 := by decide
    change WP isa (.block [.alu .cmp .r9 (imm 2)]) s₁ _
    apply WP.of_runBlock
    simp only [imm, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, arithFlags, State.setFlags,
      isa, e, h9, Option.bind_some, Option.some.injEq, exists_eq_left']
    simp [minimumFor,n]
  · refine WP.seq (WP.mono (Blocks.test3_ok (s := s) h9) fun t ⟨g,m,rd,wr,z⟩ => ?_)
    refine WP.ite (decide (n s % 4 = 0)) (by simp only [eval,z]) (fun he => ?_) (fun he => ?_)
    · have hc : n s % 4 = 0 := by simpa using he
      exact WP.mono (cmp16_ok (s := s) (g ▸ h9)) fun _ ⟨g',m',rd',wr',f⟩ =>
        ⟨g'.trans g,m'.trans m,rd'.trans rd,wr'.trans wr,by simpa [minimumFor,hc] using f⟩
    · have hc : n s % 4 ≠ 0 := by simpa using he
      have e : BitVec.signExtend 64 (BitVec.ofNat 32 5) = 5 := by decide
      apply WP.of_runBlock
      simp only [imm, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, arithFlags, State.setFlags,
        isa, e, g, h9, m, rd, wr, Option.bind_some, Option.some.injEq, exists_eq_left']
      simp [minimumFor,hc,n]
  · exact cmp16_ok h9

end

end VG.Proof.AesGcm.X86_64.BlocksTo

end

end

/-! ### `AesGcm.X86_64.BlocksTo.Tail`, which this module and modules that import it used -/

section

/-! ### `AesGcm.X86_64.BlocksTo.Copy`, which this module and modules that import it used -/

section

/-!
# AES-GCM out of place on x86-64: copying blocks (`BlocksTo.copyBlocks`)

Untrusted: everything here is checked by Lean. `copyBlocks` copies `k ≥ 1`
blocks from `rsi` to `rdi`, 16 bytes at a time through `xmm0`, with the
index in `r10` and the blocks left in `rcx` (`copyBlocks_wp`); the buffers do
not overlap.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.BlocksTo

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.BlocksTo VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Proof.Cmac.Stream (bytesAt_append)

/-- What the loop needs of the state: `k` blocks at `Sp` to copy to `Dp`. -/
structure CopyPre (s : State) (Sp Dp : Addr) (k : Nat) : Prop where
  rsi : s.gpr .rsi = Sp
  rdi : s.gpr .rdi = Dp
  rcx : s.gpr .rcx = BitVec.ofNat 64 k
  pos : 1 ≤ k
  lt : 16 * k < 2 ^ 64
  rd : Covers [⟨Sp, 16 * k⟩] (s.rd ++ s.wr)
  wr : Covers [⟨Dp, 16 * k⟩] s.wr
  disj : (⟨Sp, 16 * k⟩ : Region).Disjoint ⟨Dp, 16 * k⟩

theorem copyStep_ok (s : State) {Sp Dp : Addr} {j w : Nat} (hs : s.gpr .rsi = Sp) (hd : s.gpr .rdi = Dp)
    (h10 : s.gpr .r10 = BitVec.ofNat 64 j) (hcx : s.gpr .rcx = BitVec.ofNat 64 w)
    (rq : InRegions (s.rd ++ s.wr) (Sp + BitVec.ofNat 64 j) 16) (wq : InRegions s.wr (Dp + BitVec.ofNat 64 j) 16) :
    ∃ s', runBlock isa [.movdquLoad .xmm0 srcB, .movdquStore dstB .xmm0, .alu .add .r10 (imm 16),
        .alu .sub .rcx (imm 1)] s = some s' ∧
      s'.mem = s.mem.writeW (Dp + BitVec.ofNat 64 j) (s.mem.readW (Sp + BitVec.ofNat 64 j) 128) ∧
      s'.gpr .r10 = BitVec.ofNat 64 j + 16 ∧ s'.gpr .rcx = BitVec.ofNat 64 w - 1 ∧
      s'.zf = some (BitVec.ofNat 64 w - 1 == 0) ∧
      (∀ r, r ≠ .r10 → r ≠ .rcx → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  have e₁ : s.gpr .rsi + s.gpr .r10 * BitVec.ofNat 64 1 + BitVec.ofInt 64 0 = Sp + BitVec.ofNat 64 j := by
    rw [hs, h10, BitVec.mul_one]; simp
  have e₂ : s.gpr .rdi + s.gpr .r10 * BitVec.ofNat 64 1 + BitVec.ofInt 64 0 = Dp + BitVec.ofNat 64 j := by
    rw [hd, h10, BitVec.mul_one]; simp
  refine ⟨_, by mrun [srcB, dstB, e₁, e₂, rq, wq], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mem_setReg, mem_arithFlags, mem_setXmm, xmm_setXmm', ite_true]
  · simp [gpr_setReg, gpr_setXmm, h10]
  · simp [gpr_setReg, gpr_setXmm, hcx]
  · simp [gpr_setReg, gpr_setXmm, hcx]
  · intro r h₁ h₂; simp [gpr_setReg, gpr_setXmm, h₁, h₂]
  all_goals rfl

/-- What the loop keeps: the first `j` bytes copied. -/
structure CInv (s t : State) (Sp Dp : Addr) (j : Nat) : Prop where
  r10 : t.gpr .r10 = BitVec.ofNat 64 j
  mem : t.mem = writeBytes s.mem Dp (bytesAt s.mem Sp j)
  keep : ∀ r, r ≠ .r10 → r ≠ .rcx → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr

/-- The block at `Sp + j` is not in the bytes copied so far. -/
theorem CInv.readW {s t : State} {Sp Dp : Addr} {j L : Nat} (h : CInv s t Sp Dp j)
    (hd : (⟨Sp, L⟩ : Region).Disjoint ⟨Dp, L⟩) (hj : j + 16 ≤ L) (hL : L < 2 ^ 64) :
    t.mem.readW (Sp + BitVec.ofNat 64 j) 128 = s.mem.readW (Sp + BitVec.ofNat 64 j) 128 := by
  refine Mem.readW_congr fun k hk => ?_
  rw [h.mem]
  refine (writeBytes_frame s.mem Dp (bytesAt s.mem Sp j) (R := ⟨Dp, j⟩)
    (by rw [Proof.Cmac.bytesAt_length]; exact Region.contains_self _ _)) _ fun r hr hcon => ?_
  simp only [List.mem_singleton] at hr; subst hr
  simp only [Offset.add_add] at hcon
  exact hd _ (Offset.contains_base Sp (show j + k + 1 ≤ L by omega_using [hj, hk]) (by omega_using [hj, hL, hk]))
    (Region.sub_prefix (show j ≤ L by omega_using [hj]) _ hcon)

theorem copyBlocks_wp (s : State) {Sp Dp : Addr} {k : Nat} (h : CopyPre s Sp Dp k) :
    WP isa copyBlocks s fun s' => s'.mem = writeBytes s.mem Dp (bytesAt s.mem Sp (16 * k)) ∧
      (∀ r, r ≠ .r10 → r ≠ .rcx → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain ⟨s₁, run₁, r10₁, g₁⟩ : ∃ s₁, runBlock isa [.alu32 .xor .r10 (.reg .r10)] s = some s₁ ∧
      s₁.gpr .r10 = BitVec.ofNat 64 0 ∧ s₁ = (arithFlags s (0#32) false false).setReg .r10 (BitVec.setWidth 64 (BitVec.ofNat 32 0)) :=
    ⟨_, by simp only [imm, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu32_xor_self, State.setReg32], by simp [gpr_setReg, gpr_arithFlags], rfl⟩
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  subst g₁
  have hL := h.lt
  refine WP.loop (M := isa) (c := .ne)
    (fun (w : Nat) (t : State) => ∃ i, w = k - i ∧ i < k ∧ CInv s t Sp Dp (16 * i) ∧
      t.gpr .rcx = BitVec.ofNat 64 (k - i)) ?_ (k - 0) _
    ⟨0, rfl, h.pos, ⟨r10₁, by simp [bytesAt, writeBytes_nil, mem_setReg, mem_arithFlags], fun r h₁ h₂ => by simp [gpr_setReg, gpr_arithFlags, h₁],
      rfl, rfl⟩, by simp [gpr_setReg, gpr_arithFlags, h.rcx]⟩
  rintro w t ⟨i, rfl, hi, ht, hcx⟩
  have hin : 16 * i + 16 ≤ 16 * k := by omega_using [hi]
  have cov (rs : List Region) (P : Addr) (hc : Covers [⟨P, 16 * k⟩] rs) : InRegions rs (P + BitVec.ofNat 64 (16 * i)) 16 :=
    hc _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base P hin (by omega_using [hL, hi])⟩
  obtain ⟨t', run', mem', r10', rcx', zf', g', rd', wr'⟩ := copyStep_ok t (Sp := Sp) (Dp := Dp) (j := 16 * i)
    (w := k - i) (by rw [ht.keep _ (by decide) (by decide), h.rsi]) (by rw [ht.keep _ (by decide) (by decide), h.rdi])
    ht.r10 hcx (by rw [ht.rd, ht.wr]; exact cov _ _ h.rd) (by rw [ht.wr]; exact cov _ _ h.wr)
  refine WP.of_runBlock ⟨t', run', ?_⟩
  have hb : (List.range 16).map (fun j => (s.mem.readW (Sp + BitVec.ofNat 64 (16 * i)) 128).extractLsb' (8 * j) 8) =
      bytesAt s.mem (Sp + BitVec.ofNat 64 (16 * i)) 16 := by
    simp only [bytesAt]
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range] at hj
    rw [← Mem.extractLsb'_read s.mem _ (n := 16) hj]
    rfl
  have hmem : t'.mem = writeBytes s.mem Dp (bytesAt s.mem Sp (16 * (i + 1))) := by
    rw [mem', ht.readW h.disj hin (by omega_using [hL]), ht.mem, writeW_eq_writeBytes, hb,
      show 16 * (i + 1) = 16 * i + 16 by omega_using [], bytesAt_append,
      ← writeBytes_append _ _ _ _ (by simp [Proof.Cmac.bytesAt_length]; omega_using [hL, hi]), Proof.Cmac.bytesAt_length]
  have hsub : BitVec.ofNat 64 (k - i) - 1 = BitVec.ofNat 64 (k - (i + 1)) := by
    rw [show k - i = (k - (i + 1)) + 1 by omega_using [hi], ← succ_ofNat, BitVec.add_sub_cancel]
  have hcx' : t'.gpr .rcx = BitVec.ofNat 64 (k - (i + 1)) := by rw [rcx', hsub]
  have hz : t'.zf = some (decide (i + 1 = k)) := by
    rw [zf', hsub]
    by_cases he : i + 1 = k
    · rw [he, Nat.sub_self]; simp
    · have : BitVec.ofNat 64 (k - (i + 1)) ≠ 0 := fun e => by
        have := congrArg BitVec.toNat e
        rw [toNat_ofNat_of_lt (by omega_using [hL])] at this; simp at this; omega_using [hi, he, this]
      rw [beq_eq_false_iff_ne.mpr this]; simp [he]
  have ht' : CInv s t' Sp Dp (16 * (i + 1)) :=
    ⟨by rw [r10', show 16 * (i + 1) = 16 * i + 16 by omega_using [], BitVec.ofNat_add]; rfl, hmem,
      fun r h₁ h₂ => by rw [g' r h₁ h₂, ht.keep r h₁ h₂], by rw [rd', ht.rd], by rw [wr', ht.wr]⟩
  by_cases he : i + 1 = k
  · left
    refine ⟨(maskBlocks_wp.eval_ne hz).trans (by simp [he]), ?_, ht'.keep, ht'.rd, ht'.wr⟩
    rw [ht'.mem, he]
  · right
    exact ⟨(maskBlocks_wp.eval_ne hz).trans (by simp [he]), k - (i + 1), by omega_using [hi], i + 1, rfl, by omega_using [hi, he], ht', hcx'⟩

end VG.Proof.AesGcm.X86_64.BlocksTo

end

end

/-!
# AES-GCM on whole blocks out of place, x86-64: the blocks left

Untrusted: everything here is checked by Lean. From `Mid s q q`, the
`n - q` blocks left, if any, are copied from the plaintext to the output
(`copyBlocks_wp`) and encrypted and hashed there by a call of
`vg_aes_gcm_encrypt_blocks` (`blkE_call`), with `scratch` pushed for it
(`tail_ok`). Counter mode and GHASH of the two parts make those of all the
blocks (`ctr32_append`, `ghashFrom_append`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.BlocksTo

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.BlocksTo VG.WriteBytes
open VG.Impl.AesGcm.X86_64.Blocks (argCtx argRounds argCtr argY argN)
open VG.Proof.Gcm.X86_64.Stitch (CtxMode SPreTo EPostTo)
open VG.Spec.Gcm (Block blockAt blocksAt ctxCiph ctxH ctr32 ghashFrom inc32 aesWith)

/-- What the function returns with. -/
def Done (s s' : State) (compact : Bool := false) : Prop :=
  gprPreserved s s' ∧ Proof.AesGcm.blocksPostAt (Dst s compact) s s'

section
variable {M : CtxMode} {s : State} (hp : BT M s)
include hp

omit hp in
/-- The output is not all of memory: the key context is apart from it. -/
theorem n16_lt {aliasOK compact : Bool} (hp : BT M s aliasOK compact) : n s * 16 < 2 ^ 64 := by
  have hw := hp.w_d
  refine Nat.lt_of_not_le fun hge => hp.k_d (K s) ?_ ?_
  · simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; have := M.ge; omega_arith
  · simp only [Region.Contains]
    have := (K s - Dst s compact).isLt
    omega_arith

omit hp in
/-- A piece that consumes the whole message can return directly. It only
loads the destination and scratch arguments before entering the fused loop. -/
theorem fusedWhole_ok {aliasOK compact : Bool} (hp : BT M s aliasOK compact) {aligned : Bool} {lo : Nat} {piece : Prog isa} (hlen : lo ≤ n s)
    (ok : ∀ t, SPreTo M t lo → WP isa piece t (EPostTo t)) :
    WP isa (.seq (.block (pointers compact ++ Blocks.scratchSetup aligned)) piece) s (fun t => Done s t compact) := by
  apply WP.seq
  rw [WP.block_append_iff]
  refine WP.mono (pointers_ok hp) fun t ⟨scr, dst, regs, mem, rd, wr⟩ => ?_
  refine WP.mono (Blocks.scratch_ok (aligned := aligned) t) fun u ⟨scr', regs', mem', rd', wr'⟩ => ?_
  have keep : ∀ r, r ≠ .r11 → r ≠ .r10 → u.gpr r = s.gpr r :=
    fun r a b => (regs' r a).trans (regs r a b)
  have args : ∀ r ∈ argRegs, u.gpr r = s.gpr r := by
    intro r hr
    simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact keep _ (by decide) (by decide)
  have saved : ∀ r ∈ calleeSaved, u.gpr r = s.gpr r := by
    intro r hr
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact keep _ (by decide) (by decide)
  have hn : u.gpr .r9 = BitVec.ofNat 64 (n s) := by
    rw [keep _ (by decide) (by decide)]; exact ((BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)).symm
  have out := (regs' .r10 (by decide)).trans dst
  have work : u.gpr .r11 = S s compact + BitVec.ofNat 64 (AlignedScratch.offset aligned (S s compact)) := by
    rw [scr', scr]; exact AlignedScratch.ptr_eq aligned _ hp.w_s
  have frame : Frame [kR' s compact] s.mem u.mem := by rw [mem', mem]; exact Frame.refl _ _
  refine WP.mono (ok u (spreTo_of hp hlen (Nat.le_refl _) hn args out work
    (rd'.trans rd) (wr'.trans wr) frame)) fun v post => ?_
  obtain ⟨saved', writes, data, ctr, y, _⟩ :=
    postToFacts hp (Nat.le_refl _) hn args saved out work frame post
  exact ⟨⟨saved', keep_r hp writes⟩, data, ctr, y⟩

omit hp in
/-- With nothing left, `Mid` is the end. -/
theorem done_of {aliasOK compact : Bool} (hp : BT M s aliasOK compact) {q : Nat} {st : State} (h : Mid s q q st compact) (h0 : n s - q = 0) : Done s st compact := by
  obtain hq : q = n s := by have := h.q_le; omega_arith
  subst hq
  exact ⟨⟨h.saved, keep_r hp h.frame⟩, h.data, h.ctr, h.y⟩

omit hp in
/-- `scratch` on the stack, at `Mid`. -/
theorem mid_S {aliasOK compact : Bool} (hp : BT M s aliasOK compact) {q k : Nat} {st : State} (h : Mid s q k st compact) :
    st.mem.readW (st.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 64 = S s compact ∧
      InRegions (st.rd ++ st.wr) (st.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 8 := by
  rw [h.rsp, h.rd, h.wr]
  cases compact
  · exact ⟨keep_a hp h.frame (i := 2) (by decide), a_in hp (i := 2) (by decide)⟩
  · exact ⟨keep_a hp h.frame (i := 0) (by decide), a_in hp (i := 0) (by decide)⟩

omit hp in
/-- The head of `tail`: `rcx` the number of blocks left, `ZF` if none. -/
theorem tailHead_ok {aliasOK compact : Bool} (hp : BT M s aliasOK compact) {q : Nat} {st : State} (h : Mid s q q st compact) :
    WP isa (.block [.mov .r11 (.mem (at_ .rsp (if compact then 8 else 24))), .mov .rcx (.mem (at_ .r11 argN)), .alu .test .rcx (.reg .rcx)])
      st fun st' => Mid s q q st' compact ∧ st'.zf = some (decide (n s - q = 0)) ∧
        st'.gpr .r11 = S s compact ∧ st'.gpr .rcx = BitVec.ofNat 64 (n s - q) ∧ st'.mem = st.mem := by
  obtain hn : n s < 2 ^ 64 := (s.gpr .r9).isLt
  obtain ⟨hS, a₂⟩ := mid_S hp h
  obtain r₆ : InRegions (st.rd ++ st.wr) (S s compact + BitVec.ofNat 64 40) 8 := by rw [h.rd, h.wr]; exact s_in' hp (by decide)
  obtain hz := and_self_beq (show n s - q < 2 ^ 64 by omega_arith)
  apply WP.of_runBlock
  refine ⟨_, by simp only [argN]; xrun [a₂, hS, r₆, h.kept.n], ?_, by simp only [zf_arithFlags, hz],
    by simp [gpr_setReg, gpr_arithFlags], by simp [gpr_setReg, gpr_arithFlags], by rfl⟩
  exact h.slots hp (by simp [gpr_setReg, gpr_arithFlags]) (fun r hr => by
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [gpr_setReg, gpr_arithFlags])
    h.kept (Frame.refl _ _) rfl rfl

omit hp in
/-- The stack below the stack pointer after the push, as the call sees it. -/
theorem pushed_tR {st : State} (hsp : st.gpr .rsp = SP s) :
    (⟨(pushed [.rax] st).gpr .rsp - 16, 24⟩ : Region) = tR s := by
  rw [pushed_rsp, hsp]
  show (⟨SP s - BitVec.ofNat 64 8 - 16, 24⟩ : Region) = ⟨SP s - BitVec.ofNat 64 24, 24⟩
  rw [← Offset.sub_add_eq]; rfl

end

end VG.Proof.AesGcm.X86_64.BlocksTo

end

end

/-! ### `AesGcm.X86_64.BlocksTo.CT`, which this module and modules that import it used -/

section

/-!
# AES-GCM on whole blocks out of place, x86-64: constant time

Untrusted: everything here is checked by Lean. Two runs from states with the
same public arguments go through the same pieces: each load of `scratch`
from the stack gives both the same pointer (`rel_r11`), after which the taint
analysis checks the piece from it and `rsp`; the interleaved loops are checked
from the arguments in their registers and the output in `r10`; the branch on
the blocks left agrees (`tailHead_ok`); and the copy and the call get the same
pointers and lengths (`blkE_rel`), from what correctness says of each run
(`rel_wp`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.BlocksTo

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.BlocksTo
open VG.Impl.AesGcm.X86_64.Blocks (argCtx argRounds argCtr argY argN)
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)

/-- `scratch`, loaded from the stack into `r11`. -/
theorem loadR11_ok {disp : Nat} {s : State} (hr : InRegions (s.rd ++ s.wr) (s.gpr .rsp + BitVec.ofNat 64 disp) 8) :
    WP isa (.block [.mov .r11 (.mem (at_ .rsp disp))]) s fun s' =>
      s'.gpr .r11 = s.mem.readW (s.gpr .rsp + BitVec.ofNat 64 disp) 64 ∧ ∀ r, r ≠ .r11 → s'.gpr r = s.gpr r := by
  refine WP.of_runBlock ⟨_, by xrun [hr], ?_, ?_⟩
  · simp [gpr_setReg]
  · intro r a; simp [gpr_setReg, a]

theorem loadR11_check (compact : Bool) : ∃ hc, (taint.check (Taint.ofRegs [.rsp]) (.block [.mov .r11 (.mem (at_ .rsp (if compact then 8 else 24)))]) hc).isSome =
    true := by cases compact <;> exact ⟨_, by taint_decide⟩

/-- A block that first loads `scratch` into `r11`, from states that agree on
`rs` (with `rsp`) and hold the same pointer there, checked from `r11` and
`rs`. -/
theorem rel_r11At (compact : Bool) {P : State → State → Prop} {l₀ l : List Instr}
    (hl : l₀ = ([.mov .r11 (.mem (at_ .rsp (if compact then 8 else 24)))] : List Instr) ++ l) (rs rs' : List Reg) (hrs : .rsp ∈ rs)
    (hag : ∀ s₁ s₂, P s₁ s₂ → ∀ r ∈ rs, s₁.gpr r = s₂.gpr r)
    (hS : ∀ s₁ s₂, P s₁ s₂ → s₁.mem.readW (s₁.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 64 =
      s₂.mem.readW (s₂.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 64 ∧
      InRegions (s₁.rd ++ s₁.wr) (s₁.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 8 ∧
      InRegions (s₂.rd ++ s₂.wr) (s₂.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 8)
    (hc : ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: rs)) (.block l) hc).map fun τ' =>
      (RegSet.ofList rs').subset τ'.regs && (!false || τ'.flags)) = some true) :
    RelCT isa P (.block l₀) fun s₁ s₂ => ∀ r ∈ rs', s₁.gpr r = s₂.gpr r := by
  subst hl
  have l₁ := RelCT.wpDep (rel_taint (P := P) [.rsp] (fun s₁ s₂ h r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hag _ _ h _ hrs) (loadR11_check compact))
    (F := fun (σ s' : State) => s'.gpr .r11 = σ.mem.readW (σ.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 64 ∧
      ∀ r, r ≠ .r11 → s'.gpr r = σ.gpr r)
    fun s₁ s₂ h => ⟨loadR11_ok (hS _ _ h).2.1, loadR11_ok (hS _ _ h).2.2⟩
  refine rel_block_split (RelCT.seq l₁ ((rel_regs (.r11 :: rs) rs' false (fun s₁ s₂ h r hr => ?_) hc).mono
    (fun _ _ h => h) fun _ _ h => h.1))
  obtain ⟨-, σ₁, σ₂, hσ, ⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ := h
  rcases List.mem_cons.mp hr with rfl | hr
  · rw [a₁, a₂]; exact (hS _ _ hσ).1
  · by_cases hx : r = .r11
    · subst hx; rw [a₁, a₂]; exact (hS _ _ hσ).1
    · rw [b₁ r hx, b₂ r hx]; exact hag _ _ hσ r hr

theorem rel_r11 {P : State → State → Prop} {l₀ l : List Instr}
    (hl : l₀ = ([.mov .r11 (.mem (at_ .rsp 24))] : List Instr) ++ l) (rs rs' : List Reg) (hrs : .rsp ∈ rs)
    (hag : ∀ s₁ s₂, P s₁ s₂ → ∀ r ∈ rs, s₁.gpr r = s₂.gpr r)
    (hS : ∀ s₁ s₂, P s₁ s₂ → s₁.mem.readW (s₁.gpr .rsp + BitVec.ofNat 64 24) 64 =
      s₂.mem.readW (s₂.gpr .rsp + BitVec.ofNat 64 24) 64 ∧
      InRegions (s₁.rd ++ s₁.wr) (s₁.gpr .rsp + BitVec.ofNat 64 24) 8 ∧
      InRegions (s₂.rd ++ s₂.wr) (s₂.gpr .rsp + BitVec.ofNat 64 24) 8)
    (hc : ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: rs)) (.block l) hc).map fun τ' =>
      (RegSet.ofList rs').subset τ'.regs && (!false || τ'.flags)) = some true) :
    RelCT isa P (.block l₀) fun s₁ s₂ => ∀ r ∈ rs', s₁.gpr r = s₂.gpr r := rel_r11At false hl rs rs' hrs hag hS hc

/-- The blocks of `tail`. -/
abbrev headB : List Instr :=
  [.mov .r11 (.mem (at_ .rsp 24)), .mov .rcx (.mem (at_ .r11 argN)), .alu .test .rcx (.reg .rcx)]
abbrev ptrsB : List Instr := [.mov .rsi (.mem (at_ .r11 argSrc)), .mov .rdi (.mem (at_ .r11 argDst))]
abbrev argsB : List Instr :=
  [.mov .r11 (.mem (at_ .rsp 24)), .mov .rdi (.mem (at_ .r11 argCtx)), .mov .rsi (.mem (at_ .r11 argRounds)),
    .mov .rdx (.mem (at_ .r11 argCtr)), .mov .rcx (.mem (at_ .r11 argY)), .mov .r8 (.mem (at_ .r11 argDst)),
    .mov .r9 (.mem (at_ .r11 argN)), .mov .rax (.reg .r11)]

theorem tail_eq (enc : Fn) : tail enc = .seq (.block headB) (.ite .e (.block [])
    (.seq (.block ptrsB) (.seq copyBlocks (.seq (.block argsB)
      (.frame (.push [.rax]) (.call enc.name enc.code) (.pop .rax 1)))))) := rfl

/-! ## Two runs -/

/-- What two entry states with the same public arguments share. -/
structure Pub (s₀ s₀' : State) (compact : Bool := false) : Prop where
  k : K s₀' = K s₀
  rsi : s₀'.gpr .rsi = s₀.gpr .rsi
  c : C s₀' = C s₀
  y : Y s₀' = Y s₀
  src : Src s₀' = Src s₀
  r9 : s₀'.gpr .r9 = s₀.gpr .r9
  sp : SP s₀' = SP s₀
  dst : Dst s₀' compact = Dst s₀ compact
  sc : S s₀' compact = S s₀ compact

theorem Pub.of {s₀ s₀' : State} (h : Proof.AesGcm.blocksToPub s₀ s₀') : Pub s₀ s₀' :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.1.symm,
    h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.symm⟩

theorem Pub.en {s₀ s₀' : State} {compact : Bool} (pb : Pub s₀ s₀' compact) : n s₀' = n s₀ := by simp only [n, pb.r9]
theorem Pub.eR {s₀ s₀' : State} {compact : Bool} (pb : Pub s₀ s₀' compact) : R s₀' = R s₀ := by simp only [R, pb.rsi]
theorem Pub.esq {s₀ s₀' : State} (pb : Pub s₀ s₀') (q : Nat) : sq s₀' q = sq s₀ q := by simp only [sq, pb.src]
theorem Pub.edq {s₀ s₀' : State} (pb : Pub s₀ s₀') (q : Nat) : dq s₀' q = dq s₀ q := by simp only [dq, pb.dst]

/-- The registers of the arguments, which the entry keeps. -/
def args : List Reg := [.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rsp]

theorem entry_check : ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: args)) (.block entry.tail) hc).map fun τ' =>
    (RegSet.ofList (.r11 :: args)).subset τ'.regs && (!false || τ'.flags)) = some true := ⟨_, by taint_decide⟩

theorem rest_check : ∃ hc, ((taint.check (Taint.ofRegs [.r11, .rsp]) (.block rest.tail) hc).map fun τ' =>
    (RegSet.ofList [Reg.rsp]).subset τ'.regs && (!false || τ'.flags)) = some true := ⟨_, by taint_decide⟩

theorem nil_check : ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: args)) (.block []) hc).map
    fun τ' => (RegSet.ofList [Reg.rsp]).subset τ'.regs && (!false || τ'.flags)) = some true := ⟨_, by taint_decide⟩

theorem tailHead_check : ∃ hc, ((taint.check (Taint.ofRegs [.r11, .rsp]) (.block headB.tail) hc).map fun τ' =>
    (RegSet.ofList [Reg.rsp]).subset τ'.regs && (!false || τ'.flags)) = some true := ⟨_, by taint_decide⟩

theorem ptrs_check : ∃ hc, (taint.check (Taint.ofRegs [.r11]) (.block ptrsB) hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem copy_check : ∃ hc, (taint.check (Taint.ofRegs [.rsi, .rdi, .rcx]) copyBlocks hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem args_check : ∃ hc, ((taint.check (Taint.ofRegs [.r11, .rsp]) (.block argsB.tail) hc).map fun τ' =>
    (RegSet.ofList [Reg.rsp]).subset τ'.regs && (!false || τ'.flags)) = some true := ⟨_, by taint_decide⟩

theorem empty_check : ∃ hc, (taint.check (Taint.ofRegs []) (.block []) hc).isSome = true := ⟨_, by taint_decide⟩

/-- What the entry leaves. -/
def EntryPost (s₀ s₁ : State) : Prop :=
  s₁.gpr .r11 = S s₀ ∧ s₁.gpr .r10 = Dst s₀ ∧ (∀ r, r ≠ .r11 → r ≠ .r10 → s₁.gpr r = s₀.gpr r) ∧
    Kept s₀ 0 s₁.mem ∧ Frame [kR' s₀] s₀.mem s₁.mem ∧ s₁.rd = s₀.rd ∧ s₁.wr = s₀.wr

section
variable {M : CtxMode} {s₀ s₀' : State} (hp : BT M s₀) (hp' : BT M s₀') (pb : Pub s₀ s₀')
include hp hp' pb

omit hp hp' pb in
/-- Loading `scratch` from the stack, in two runs at `Mid`. -/
theorem mid_hS {a b compact : Bool} (hp : BT M s₀ a compact) (hp' : BT M s₀' b compact) (pb : Pub s₀ s₀' compact) {q k q' k' : Nat} {s₁ s₂ : State} (h₁ : Mid s₀ q k s₁ compact) (h₂ : Mid s₀' q' k' s₂ compact) :
    s₁.mem.readW (s₁.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 64 = s₂.mem.readW (s₂.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 64 ∧
      InRegions (s₁.rd ++ s₁.wr) (s₁.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 8 ∧
      InRegions (s₂.rd ++ s₂.wr) (s₂.gpr .rsp + BitVec.ofNat 64 (if compact then 8 else 24)) 8 :=
  ⟨by rw [(mid_S hp h₁).1, (mid_S hp' h₂).1, pb.sc], (mid_S hp h₁).2, (mid_S hp' h₂).2⟩

omit hp hp' pb in
theorem mid_rsp {compact : Bool} (pb : Pub s₀ s₀' compact) {q k q' k' : Nat} {s₁ s₂ : State} (h₁ : Mid s₀ q k s₁ compact) (h₂ : Mid s₀' q' k' s₂ compact) :
    ∀ r ∈ [Reg.rsp], s₁.gpr r = s₂.gpr r := by
  intro r hr; simp only [List.mem_singleton] at hr; subst hr; rw [h₁.rsp, h₂.rsp, pb.sp]

/-- The entry, in two runs. -/
theorem entry_rel : RelCT isa (fun s₁ s₂ => s₁ = s₀ ∧ s₂ = s₀') (.block entry) fun s₁ s₂ =>
    (∀ r ∈ .r11 :: args, s₁.gpr r = s₂.gpr r) ∧ EntryPost s₀ s₁ ∧ EntryPost s₀' s₂ := by
  have ea : ∀ r ∈ args, s₀.gpr r = s₀'.gpr r := by
    intro r hr
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pb.k.symm, pb.rsi.symm, pb.c.symm, pb.y.symm, pb.src.symm, pb.r9.symm, pb.sp.symm]
  refine rel_wp (rel_r11 (l₀ := entry) (l := entry.tail) rfl args (.r11 :: args) (by simp [args])
    (fun _ _ h => by obtain ⟨rfl, rfl⟩ := h; exact ea) (fun _ _ h => by
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨pb.sc.symm, a_in hp (i := 2) (by decide), a_in hp' (i := 2) (by decide)⟩) entry_check)
    (fun _ _ h => h) (fun s h => by subst h; exact entry_ok hp) (fun s h => by subst h; exact entry_ok hp')

end

end VG.Proof.AesGcm.X86_64.BlocksTo

end

end

/-!
# AES-GCM on whole blocks out of place, x86-64: `Verified`

Untrusted: everything here is checked by Lean. Correctness and constant time
of `vg_aes_gcm_encrypt_blocks_to` calling any `vg_aes_gcm_encrypt_blocks` `B`
(with or without out-of-place interleaved loops `st`), its code's static
facts (no load of `mxcsr`, `rsp` kept, 24 bytes of stack), and the shared
contracts of `Spec/Gcm/OutOfPlace.lean`, for the key contexts of
`vg_aes_gcm_init` and `vg_aes_gcm_init_precomputed`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false
