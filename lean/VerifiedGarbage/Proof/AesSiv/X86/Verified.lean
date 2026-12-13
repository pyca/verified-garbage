module

public import VerifiedGarbage.Proof.AesSiv.Long
public import VerifiedGarbage.Proof.AesSiv.Scratch
public import VerifiedGarbage.Proof.AesSiv.X86.Dec
public import VerifiedGarbage.Proof.AesSiv.X86.Init
public import VerifiedGarbage.Proof.AesSiv.X86.S2v
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.AesGcm.X86.Loops
import VerifiedGarbage.Proof.AesGcm.X86.Top
import VerifiedGarbage.Proof.AesSiv.X86.Callee
import VerifiedGarbage.Proof.AesSiv.X86.Finish
import VerifiedGarbage.Proof.AesSiv.X86.FinishLong
import VerifiedGarbage.Proof.AesSiv.X86.Run
import VerifiedGarbage.Proof.CmacAes.X86.Verified
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.X86.StackScratch
meta import VerifiedGarbage.Proof.AesGcm.X86.Loops
meta import VerifiedGarbage.Proof.AesSiv.Long
meta import VerifiedGarbage.Proof.AesSiv.X86.Callee
meta import VerifiedGarbage.Proof.AesSiv.X86.Dec
meta import VerifiedGarbage.Proof.AesSiv.X86.Finish
meta import VerifiedGarbage.Proof.AesSiv.X86.FinishLong
meta import VerifiedGarbage.Proof.AesSiv.X86.Run
meta import VerifiedGarbage.Proof.AesSiv.X86.S2v
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.X86.RegUpd

/-!
# AES-SIV on x86: finishing S2V is constant time

Untrusted: everything here is checked by Lean. The taint analysis checks each
block from `ebp`; the registers that hold addresses computed from the
string's length (public) are pinned to their values where a block uses
them, and the calls are constant time by their contracts.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesSiv.X86

open VG VG.X86 VG.X86.RegUpd VG.Impl.AesSiv.X86 VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Proof.Aes.X86 (Ctr32Impl)
open VG.Impl.AesGcm.X86 (at_ imm slot zero4 copyLoop)
open VG.Proof.AesGcm.X86 (w64 toNat_ofNat32 slotv CT copyLoop_ct copyLoop_ok length_bytesAt)

/-- `copyN` of a public length, from public pointers. -/
theorem copyN_ct {I : State → Prop} {k : Nat} (hk : k < 2 ^ 32)
    (hr : ∀ s₁ s₂, I s₁ → I s₂ → ∀ r ∈ [Reg.edi, .edx, .ecx], s₁.gpr r = s₂.gpr r)
    (hc : ∀ s, I s → s.gpr .ecx = BitVec.ofNat 32 k) : CT I copyN := by
  refine CT.seq (J := fun s' => (∃ s, I s ∧ ∀ r, s'.gpr r = s.gpr r) ∧ s'.zf = some (decide (k = 0)))
    (CT.taint [.ecx] (pin1 fun s h => hc s h) (by taint_decide))
    (fun s hs => WP.of_runBlock ⟨_, by crun [hc s hs], ⟨s, hs, fun r => by cregs []⟩,
      by cmems [hc s hs]; rw [Proof.AesGcm.X86.and_self_beq32 hk]⟩) ?_
  refine CT.ite (decide (k = 0)) (fun s h => eval_e h.2) (fun _ => CT.nil) (fun _ => copyLoop_ct ?_)
  intro s₁ s₂ ⟨⟨t₁, i₁, e₁⟩, _⟩ ⟨⟨t₂, i₂, e₂⟩, _⟩ r hr'
  rw [e₁, e₂]; exact hr t₁ t₂ i₁ i₂ r hr'

/-! ## The short case -/

theorem shortTail_ct {C W SP : BitVec 32} (L : Lay C W SP) {R : Nat} {P : BitVec 32} {k : Nat}
    (hk16 : k < 16) {I : State → Prop} (hI : ∀ s, I s → CmacPre C W SP R P k s) : CT I shortTail := by
  refine CT.block_seq [.ebp] (pin_ebp fun s h => (hI s h).env.ebp) (by taint_decide)
    (fun s hs => shortA_ok L (hI s hs).env (hI s hs).str (hI s hs).slen) ?_
  refine CT.seq (J := fun s₂ => s₂.gpr .ebp = W ∧ Env C W SP s₂ ∧ slotv s₂.mem W slenO = BitVec.ofNat 32 k)
    (copyN_ct (k := k) (by omega_arith) (pin3 fun s ⟨_, _, _, di, dx, cx, _⟩ => ⟨di, dx, cx⟩)
      fun s ⟨_, _, _, _, _, cx, _⟩ => cx) (fun s₁ ⟨s, hs, m₁, di₁, dx₁, cx₁, bp₁, sp₁, rd₁, wr₁⟩ => ?_) ?_
  · have h := hI s hs
    have B := h.buf
    obtain E₁ : Env C W SP s₁ := ⟨bp₁, sp₁, h.env.perm.of_eq rd₁ wr₁⟩
    have hw := L.fw
    refine WP.mono (copyN_ok di₁ dx₁ cx₁ h.k32 B.wrap (by rw [L.nW (by decide)]; omega_arith)
      (by rw [rd₁, wr₁]; exact B.rd) (by rw [L.aW (by decide)]; exact E₁.perm.wC (by omega_arith))
      (by rw [L.aW (by decide)]; exact B.w.sub_right (Lay.wSub (by omega_arith)))) fun s₂ ⟨m₂, g₂, rd₂, wr₂⟩ => ?_
    obtain bp₂ : s₂.gpr .ebp = W := by rw [g₂ _ (by decide) (by decide) (by decide) (by decide), bp₁]
    refine ⟨bp₂, ⟨bp₂, by rw [g₂ _ (by decide) (by decide) (by decide) (by decide), sp₁], E₁.perm.of_eq rd₂ wr₂⟩, ?_⟩
    obtain f₁ : Frame [⟨w64 W + BitVec.ofNat 64 32, 32⟩] s.mem s₁.mem := by
      rw [m₁]
      exact ((Cmac.frame_store4 _ _ _ _ _).sub fun r hr => ⟨_, List.mem_singleton_self _, by
        simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub _ (by decide) (by decide)⟩).trans
        ((Cmac.frame_store4 _ _ _ _ _).sub fun r hr => ⟨_, List.mem_singleton_self _, by
        simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub _ (by decide) (by decide)⟩)
    obtain f₂ : Frame [⟨w64 W + BitVec.ofNat 64 32, 32⟩] s₁.mem s₂.mem := by
      rw [m₂, L.aW (by decide)]
      exact writeBytes_frame _ _ _ (by
        rw [length_bytesAt]; exact Offset.contains (w64 W) (d := 32) (n := k) (e := 32) (k := 32) (by omega_arith)
          (by omega_arith) (by omega_arith))
    exact ((f₁.trans f₂).readW (w := 32) (r := ⟨w64 W + BitVec.ofNat 64 slenO, 4⟩) (Region.contains_self _ _)
      (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact Lay.w_w (.inr (by decide)) (by decide) (by decide))
      (by decide)).trans h.slen
  · have e : ([.mov .edx (.reg .ebp), .alu .add .edx (slot slenO), .mov .eax (imm 0x80),
          .store8 (at_ .edx tailOff) .al,
          .mov .eax (slot dOff), .store (at_ .ebp dbOff) .eax, .mov .eax (slot (dOff + 4)),
          .store (at_ .ebp (dbOff + 4)) .eax, .mov .eax (slot (dOff + 8)), .store (at_ .ebp (dbOff + 8)) .eax,
          .mov .eax (slot (dOff + 12)), .store (at_ .ebp (dbOff + 12)) .eax] ++ dblAt dbOff ++
          [.mov .edx (.reg .ebp)] ++ xorInto dbOff tailOff : List Instr) =
        ([.mov .edx (.reg .ebp), .alu .add .edx (slot slenO)] : List Instr) ++
          ([.mov .eax (imm 0x80), .store8 (at_ .edx tailOff) .al,
          .mov .eax (slot dOff), .store (at_ .ebp dbOff) .eax, .mov .eax (slot (dOff + 4)),
          .store (at_ .ebp (dbOff + 4)) .eax, .mov .eax (slot (dOff + 8)), .store (at_ .ebp (dbOff + 8)) .eax,
          .mov .eax (slot (dOff + 12)), .store (at_ .ebp (dbOff + 12)) .eax] ++ dblAt dbOff ++
          [.mov .edx (.reg .ebp)] ++ xorInto dbOff tailOff) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [e]
    refine RelCT.block_append (CT.seq (J := fun s => s.gpr .ebp = W ∧ s.gpr .edx = W + BitVec.ofNat 32 k)
      (CT.taint [.ebp] (pin_ebp fun s h => h.1) (by taint_decide))
      (fun s ⟨bp, E, sl⟩ => WP.of_runBlock ⟨_, by crun [bp, L.aW, E.perm.wR, sl], by cregs [bp], by cregs [bp, sl]⟩)
      (CT.taint [.ebp, .edx] (pin2 fun s h => h) (by taint_decide)))

theorem shortMac_ct (v : Ctr32Impl) {C W SP : BitVec 32} (L : Lay C W SP) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) {out : Nat} (hout : out = 0 ∨ out = 112) {I : State → Prop}
    (hI : ∀ s, I s → Env C W SP s ∧ slotv s.mem W ctxO = C ∧ slotv s.mem W roundsO = BitVec.ofNat 32 R) :
    CT I (shortMac v.callee v.suffix out) := by
  have hyo : StOk out := by rcases hout with rfl | rfl <;> decide
  have dO : (⟨w64 W + BitVec.ofNat 64 32, 16⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 out, 16⟩ := by
    rcases hout with rfl | rfl <;> exact Lay.w_w (by decide) (by decide) (by decide)
  have fin : CT (fun s' => ∃ s, I s ∧ s'.mem = Cmac.zero4 s.mem (w64 W + BitVec.ofNat 64 out) ∧
      s'.gpr .eax = C ∧ s'.gpr .ecx = BitVec.ofNat 32 R ∧ s'.gpr .edx = W + BitVec.ofNat 32 out ∧
      s'.gpr .ebx = W + BitVec.ofNat 32 32 ∧ s'.gpr .esi = BitVec.ofNat 32 16 ∧
      s'.gpr .edi = W + BitVec.ofNat 32 256 ∧ s'.gpr .ebp = W ∧ s'.gpr .esp = SP ∧ s'.rd = s.rd ∧
      s'.wr = s.wr) (finCall v.callee v.suffix) :=
    finCall_ct v L hR (y := out) hyo (P := W + BitVec.ofNat 32 32) (l := 16) (Nat.le_refl _)
      fun s₂ ⟨s, hs, _, ax, cx, dx, bx, si, di, bp, sp, rd, wr⟩ =>
        have P₂ := (hI s hs).1.perm.of_eq rd wr
        ⟨⟨bp, sp, P₂⟩, srcW L P₂ (t := 32) (k := 16) (by decide), by rw [L.aW (o := 32) (by decide)]; exact dO,
          ax, cx, dx, bx, si, di⟩
  rcases hout with rfl | rfl
  all_goals
    refine CT.block_seq [.ebp] (pin_ebp fun s h => (hI s h).1.ebp) (by taint_decide)
      (fun s hs => macPre_ok L (hI s hs).1 (hI s hs).2.1 (hI s hs).2.2 (by decide)) ?_
    exact fin

/-! ## The long case -/

theorem kRound_ct {I : State → Prop} :
    CT I (.block [.mov .eax (.reg .ecx), .alu .sub .eax (imm 1), .alu .and .eax (imm 0xfffffff0),
      .alu .sub .eax (imm 16)]) :=
  CT.taint [] (fun _ _ _ _ r hr => by simp at hr) (by taint_decide)

theorem longTail_ct {C W SP : BitVec 32} (L : Lay C W SP) {R : Nat} {P : BitVec 32} {k : Nat}
    (h16 : 16 ≤ k) (hk32 : k < 2 ^ 32) {I : State → Prop} (hI : ∀ s, I s → CmacPre C W SP R P k s) :
    CT I longTail := by
  obtain hT := kOf_tail h16
  obtain hkk : 16 * kOf k ≤ k := by omega_arith
  refine CT.block_seq [.ebp] (pin_ebp fun s h => (hI s h).env.ebp) (by taint_decide)
    (fun s hs => cmp17_ok L (hI s hs).env (hI s hs).slen hk32) ?_
  refine CT.seq (J := fun s₂ => ∃ s, I s ∧ s₂.gpr .eax = BitVec.ofNat 32 (16 * kOf k) ∧
      s₂.gpr .ecx = BitVec.ofNat 32 k ∧ s₂.gpr .ebp = W ∧ s₂.gpr .esp = SP ∧ s₂.mem = s.mem ∧ s₂.rd = s.rd ∧
      s₂.wr = s.wr)
    (CT.ite (decide (k < 17)) (fun s ⟨_, _, _, _, cf, _⟩ => eval_b cf) (fun _ => CT.nil)
      (fun _ => kRound_ct))
    (fun s₁ ⟨s, hs, ax, cx, cf, bp, sp, m, rd, wr⟩ => WP.mono (kBranch_wp ax cx cf h16 hk32)
      fun s₂ ⟨ax₂, cx₂, g₂, m₂, rd₂, wr₂⟩ => ⟨s, hs, ax₂, cx₂, by rw [g₂ _ (by decide), bp],
        by rw [g₂ _ (by decide), sp], m₂.trans m, rd₂.trans rd, wr₂.trans wr⟩) ?_
  refine CT.block_seq [.ebp] (pin_ebp fun s ⟨_, _, _, _, bp, _⟩ => bp) (by taint_decide)
    (fun s₂ ⟨s, hs, ax, cx, bp, sp, m, rd, wr⟩ => tailArgs_ok L ⟨bp, sp, (hI s hs).env.perm.of_eq rd wr⟩
      (P := P) ax cx (by rw [m]; exact (hI s hs).str)) ?_
  refine CT.seq (J := fun s₄ => s₄.gpr .ebp = W ∧ Env C W SP s₄ ∧
      slotv s₄.mem W slenO = BitVec.ofNat 32 k ∧ slotv s₄.mem W nbO = BitVec.ofNat 32 (16 * kOf k))
    (copyLoop_ct (pin3 fun s ⟨_, _, _, di, cx, dx, _⟩ => ⟨di, dx, cx⟩))
    (fun s₃ ⟨s₂, ⟨s, hs, ax₂, cx₂, bp₂, sp₂, m₂, rd₂, wr₂⟩, m₃, di₃, cx₃, dx₃, bp₃, sp₃, rd₃, wr₃⟩ => ?_) ?_
  · have h := hI s hs
    have B := h.buf
    obtain E₃ : Env C W SP s₃ := ⟨bp₃, sp₃, h.env.perm.of_eq (by rw [rd₃, rd₂]) (by rw [wr₃, wr₂])⟩
    obtain hwk : P.toNat + 16 * kOf k < 2 ^ 32 := by have := B.wrap; omega_arith
    obtain B₃ : Buf W SP s₃ (P + BitVec.ofNat 32 (16 * kOf k)) (k - 16 * kOf k) :=
      (B.drop hkk hwk).of_eq (by rw [rd₃, rd₂]) (by rw [wr₃, wr₂])
    have hW := L.fw
    refine WP.mono (copyLoop_ok s₃ ⟨di₃, dx₃, by rw [cx₃, Proof.AesGcm.X86.ofNat_sub32 hkk hk32],
      by omega_arith, by omega_arith, B₃.wrap, by rw [L.nW (o := 32) (by decide)]; omega_arith, B₃.rd,
      by rw [L.aW (by decide)]; exact E₃.perm.wC (by omega_arith),
      by rw [L.aW (by decide)]; exact B₃.w.sub_right (Lay.wSub (by omega_arith))⟩) fun s₄ c₄ => ?_
    obtain bp₄ : s₄.gpr .ebp = W := by rw [c₄.other _ (by decide) (by decide) (by decide) (by decide), bp₃]
    obtain f₃₄ : Frame [⟨w64 W + BitVec.ofNat 64 32, 32⟩] s₃.mem s₄.mem := by
      rw [c₄.mem, L.aW (by decide)]
      exact writeBytes_frame _ _ _ (by
        rw [length_bytesAt]; exact Offset.contains (w64 W) (d := 32) (n := k - 16 * kOf k) (e := 32) (k := 32)
          (by omega_arith) (by omega_arith) (by omega_arith))
    obtain k₄ : ∀ o, 64 ≤ o → o + 4 ≤ 2576 → slotv s₄.mem W o = slotv s₃.mem W o := fun o h₁ h₂ =>
      f₃₄.readW (r := ⟨w64 W + BitVec.ofNat 64 o, 4⟩) (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact Lay.w_w (.inr (by omega_arith)) (by omega_arith) (by decide))
        (by decide)
    refine ⟨bp₄, ⟨bp₄, by rw [c₄.other _ (by decide) (by decide) (by decide) (by decide), sp₃],
      E₃.perm.of_eq c₄.rd c₄.wr⟩, ?_, ?_⟩
    · rw [k₄ _ (by decide) (by decide), m₃, slotv, Proof.AesGcm.X86.readW_writeW_off _ _ _ (by decide) (by decide)
        (by decide), m₂]
      exact h.slen
    · rw [k₄ _ (by decide) (by decide), m₃]; exact Mem.readW_writeW_self32 _ _ _
  · have e : ([.mov .edx (.reg .ebp), .alu .add .edx (slot slenO), .alu .sub .edx (slot nbO)] ++
          xorInto dOff (tailOff - 16) : List Instr) =
        ([.mov .edx (.reg .ebp), .alu .add .edx (slot slenO), .alu .sub .edx (slot nbO)] : List Instr) ++
          xorInto dOff (tailOff - 16) := rfl
    rw [e]
    refine RelCT.block_append (CT.seq (J := fun s => s.gpr .ebp = W ∧
        s.gpr .edx = W + BitVec.ofNat 32 k - BitVec.ofNat 32 (16 * kOf k))
      (CT.taint [.ebp] (pin_ebp fun s h => h.1) (by taint_decide))
      (fun s ⟨bp, E, sl, nb⟩ => WP.of_runBlock ⟨_, by crun [bp, L.aW, E.perm.wR, sl, nb], by cregs [bp],
        by cregs [bp, sl, nb]⟩)
      (CT.taint [.ebp, .edx] (pin2 fun s h => h) (by taint_decide)))

theorem jSet_ct {I : State → Prop} : CT I (.block [.mov .esi (imm 1)]) :=
  CT.taint [] (fun _ _ _ _ r hr => by simp at hr) (by taint_decide)

/-- What `longMac` keeps between its calls. -/
structure LMS (C W SP : BitVec 32) (R : Nat) (k : Nat) (s : State) : Prop where
  env : Env C W SP s
  ctx : slotv s.mem W ctxO = C
  rounds : slotv s.mem W roundsO = BitVec.ofNat 32 R
  slen : slotv s.mem W slenO = BitVec.ofNat 32 k
  nb : slotv s.mem W nbO = BitVec.ofNat 32 (16 * kOf k)

theorem LMS.of_slots {C W SP : BitVec 32} {R k : Nat} {s s' : State} (h : LMS C W SP R k s) (E : Env C W SP s')
    (hs : ∀ o, 176 ≤ o → o + 4 ≤ jO → slotv s'.mem W o = slotv s.mem W o) : LMS C W SP R k s' :=
  ⟨E, by rw [hs _ (by decide) (by decide)]; exact h.ctx, by rw [hs _ (by decide) (by decide)]; exact h.rounds,
    by rw [hs _ (by decide) (by decide)]; exact h.slen, by rw [hs _ (by decide) (by decide)]; exact h.nb⟩

theorem slot_zero4 {W : BitVec 32} {out : Nat} (hout : out = 0 ∨ out = 112) (m : Mem)
    {o : Nat} (h₁ : 176 ≤ o) (h₂ : o + 4 ≤ 256) :
    slotv (Cmac.zero4 m (w64 W + BitVec.ofNat 64 out)) W o = slotv m W o :=
  (Cmac.frame_store4 _ _ _ _ _).readW (r := ⟨w64 W + BitVec.ofNat 64 o, 4⟩) (Region.contains_self _ _)
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Lay.w_w (.inr (by omega_arith)) (by omega_arith) (by omega_arith))
    (by decide)

/-- `longMac`'s block before its final `mac` is constant time for both outputs. -/
theorem lm8_taint {out : Nat} (hout : out = 0 ∨ out = 112) :
    ∃ hc, (VG.X86.taint.check (τr [.ebp]) (.block (([.mov .eax (slot jO), .alu .add .eax (.reg .eax),
      .alu .add .eax (.reg .eax), .alu .add .eax (.reg .eax), .alu .add .eax (.reg .eax), .mov .esi (slot slenO),
      .alu .sub .esi (slot nbO), .alu .sub .esi (.reg .eax), .mov .ebx (.reg .ebp),
      .alu .add .ebx (imm tailOff), .alu .add .ebx (.reg .eax)] : List Instr) ++ macArgs out)) hc).isSome = true := by
  rcases hout with rfl | rfl <;> exact ⟨_, by taint_decide⟩

/-- `longMac`'s block before its last `mac` is constant time for both outputs. -/
theorem lm5_taint {out : Nat} (hout : out = 0 ∨ out = 112) :
    ∃ hc, (VG.X86.taint.check (τr [.ebp]) (.block (([.store (at_ .ebp jO) .esi, .mov .ebx (.reg .ebp),
      .alu .add .ebx (imm tailOff)] : List Instr) ++ macArgs out)) hc).isSome = true := by
  rcases hout with rfl | rfl <;> exact ⟨_, by taint_decide⟩

/-- `longMac`'s first block is constant time for both outputs. -/
theorem lm1_taint {out : Nat} (hout : out = 0 ∨ out = 112) :
    ∃ hc, (VG.X86.taint.check (τr [.ebp]) (.block (zero4 out ++
      ([.mov .esi (slot nbO), .shift .shr .esi 4, .mov .ebx (slot strO)] : List Instr) ++ macArgs out)) hc).isSome = true := by
  rcases hout with rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem longMac_ct (v : Ctr32Impl) {C W SP : BitVec 32} (L : Lay C W SP) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) {P : BitVec 32} {k : Nat} (h16 : 16 ≤ k) (hk32 : k < 2 ^ 32) {out : Nat}
    (hout : out = 0 ∨ out = 112) {I : State → Prop}
    (hI : ∀ s, I s → CmacPre C W SP R P k s ∧ slotv s.mem W nbO = BitVec.ofNat 32 (16 * kOf k)) :
    CT I (longMac v.callee v.suffix out) := by
  have hT := kOf_tail h16
  have hJ := jOf_rest h16
  have hj1 := jOf_le k
  have hkk : 16 * kOf k ≤ k := by omega_arith
  have hyo : StOk out := by rcases hout with rfl | rfl <;> decide
  have hout' := hout
  refine CT.block_seq [.ebp] (pin_ebp fun s h => (hI s h).1.env.ebp) (lm1_taint hout').choose_spec
    (fun s hs => lm1_ok (C := C) (R := R) (P := P) L (hI s hs).1.env (hI s hs).1.ctx (hI s hs).1.rounds
      (hI s hs).1.str (hI s hs).2 (by omega_arith) hout') ?_
  refine CT.seq (J := LMS C W SP R k)
    (updCall_ct v L hR hyo (Q := P) (n := kOf k) (by omega_arith)
      fun s₂ ⟨s, hs, _, ax, cx, dx, bx, si, di, bp, sp, rd, wr⟩ =>
        have B₂ : Buf W SP s₂ P (16 * kOf k) := ((hI s hs).1.buf.take hkk).of_eq rd wr
        ⟨⟨bp, sp, (hI s hs).1.env.perm.of_eq rd wr⟩, srcBuf B₂, B₂.w.sub_right (Lay.wSub (by rcases hout' with rfl | rfl <;> decide)),
          ax, cx, dx, bx, si, di⟩)
    (fun s₂ ⟨s, hs, m₂, ax, cx, dx, bx, si, di, bp, sp, rd, wr⟩ =>
      have B₂ : Buf W SP s₂ P (16 * kOf k) := ((hI s hs).1.buf.take hkk).of_eq rd wr
      WP.mono (updCall_ok v L ⟨bp, sp, (hI s hs).1.env.perm.of_eq rd wr⟩ hR hyo (srcBuf B₂)
        (B₂.w.sub_right (Lay.wSub (by rcases hout' with rfl | rfl <;> decide))) (by omega_arith) ax cx dx bx si di)
        fun s₃ ⟨E₃, _, _, _, f₃, _⟩ =>
          have hs' : ∀ o, 176 ≤ o → o + 4 ≤ 256 → slotv s₃.mem W o = slotv s.mem W o := fun o h₁ h₂ => by
            rw [slot_call L hout' f₃ h₁ h₂, m₂, slot_zero4 (W := W) hout' _ h₁ h₂]
          ⟨E₃, by rw [hs' _ (by decide) (by decide)]; exact (hI s hs).1.ctx,
            by rw [hs' _ (by decide) (by decide)]; exact (hI s hs).1.rounds,
            by rw [hs' _ (by decide) (by decide)]; exact (hI s hs).1.slen,
            by rw [hs' _ (by decide) (by decide)]; exact (hI s hs).2⟩) ?_
  refine CT.block_seq [.ebp] (pin_ebp fun s h => h.env.ebp) (by taint_decide)
    (fun s hs => cmp17s_ok L hs.env hs.slen hk32) ?_
  refine CT.seq (J := fun s₅ => LMS C W SP R k s₅ ∧ s₅.gpr .esi = BitVec.ofNat 32 (jOf k))
    (CT.ite (decide (k < 17)) (fun s ⟨_, _, _, cf, _⟩ => eval_b cf) (fun _ => CT.nil) (fun _ => jSet_ct))
    (fun s₄ ⟨s, hs, si, cf, g, m, rd, wr⟩ => WP.mono (jBranch_wp si cf)
      fun s₅ ⟨si₅, g₅, m₅, rd₅, wr₅⟩ =>
        ⟨hs.of_slots ⟨by rw [g₅ _ (by decide), g _ (by decide) (by decide), hs.env.ebp],
          by rw [g₅ _ (by decide), g _ (by decide) (by decide), hs.env.esp],
          hs.env.perm.of_eq (rd₅.trans rd) (wr₅.trans wr)⟩ fun o _ _ => by rw [m₅, m], si₅⟩) ?_
  refine CT.block_seq [.ebp] (pin_ebp fun s h => h.1.env.ebp) (lm5_taint hout').choose_spec
    (fun s hs => lm3_ok L hs.1.env hs.1.ctx hs.1.rounds hs.2) ?_
  refine CT.seq (J := fun s₇ => LMS C W SP R k s₇ ∧ slotv s₇.mem W jO = BitVec.ofNat 32 (jOf k))
    (updCall_ct v L hR hyo (Q := W + BitVec.ofNat 32 32) (n := jOf k) (by omega_arith)
      fun s₆ ⟨s, hs, _, ax, cx, dx, bx, si, di, bp, sp, rd, wr⟩ =>
        have P₆ := hs.1.env.perm.of_eq rd wr
        ⟨⟨bp, sp, P₆⟩, srcW L P₆ (t := 32) (k := 16 * jOf k) (by omega_arith),
          by rw [L.aW (o := 32) (by decide)]; exact Lay.w_w (by omega_arith) (by omega_arith) (by omega_arith),
          ax, cx, dx, bx, si, di⟩)
    (fun s₆ ⟨s, hs, m₆, ax, cx, dx, bx, si, di, bp, sp, rd, wr⟩ =>
      have P₆ := hs.1.env.perm.of_eq rd wr
      WP.mono (updCall_ok v L ⟨bp, sp, P₆⟩ hR hyo (n := jOf k) (srcW L P₆ (t := 32) (k := 16 * jOf k) (by omega_arith))
        (by rw [L.aW (o := 32) (by decide)]; exact Lay.w_w (by omega_arith) (by omega_arith) (by omega_arith)) (by omega_arith)
        ax cx dx bx si di)
        fun s₇ ⟨E₇, _, _, _, f₇, _⟩ =>
          ⟨hs.1.of_slots E₇ fun o h₁ h₂ => by
            rw [slot_call L hout' f₇ h₁ (by simp only [jO] at h₂; omega_arith), m₆, slotv,
              Proof.AesGcm.X86.readW_writeW_off _ _ _ (.inl h₂) (by simp only [jO] at h₂; omega_arith) (by decide)],
            by rw [slot_call L hout' f₇ (by decide) (by decide), m₆]; exact Mem.readW_writeW_self32 _ _ _⟩) ?_
  refine CT.block_seq [.ebp] (pin_ebp fun s h => h.1.env.ebp) (lm8_taint hout').choose_spec
    (fun s hs => lm5_ok L hs.1.env hs.1.ctx hs.1.rounds hs.2 hs.1.slen hs.1.nb hj1 (by omega_arith) hk32) ?_
  exact finCall_ct v L hR hyo (P := W + BitVec.ofNat 32 (32 + 16 * jOf k)) (l := k - 16 * kOf k - 16 * jOf k)
    (by omega_arith) fun s₈ ⟨s, hs, _, ax, cx, dx, bx, si, di, bp, sp, rd, wr⟩ =>
      have P₈ := hs.1.env.perm.of_eq rd wr
      ⟨⟨bp, sp, P₈⟩, srcW L P₈ (t := 32 + 16 * jOf k) (k := k - 16 * kOf k - 16 * jOf k) (by omega_arith),
        by rw [L.aW (by omega_arith)]; exact Lay.w_w (by omega_arith) (by omega_arith) (by omega_arith), ax, cx, dx, bx, si, di⟩

/-! ## The whole -/

/-- `finish out` is constant time from what it starts from. -/
theorem finish_ct (v : Ctr32Impl) {C W SP : BitVec 32} (L : Lay C W SP) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) {P : BitVec 32} {k : Nat} (hk32 : k < 2 ^ 32) {out : Nat}
    (hout : out = 0 ∨ out = 112) : CT (CmacPre C W SP R P k) (finish v.callee v.suffix out) := by
  refine CT.block_seq [.ebp] (pin_ebp fun s h => h.env.ebp) (by taint_decide)
    (fun s hs => cmp16_ok L hs.env hs.slen hk32) ?_
  obtain pre : ∀ s₁, (∃ s, CmacPre C W SP R P k s ∧ s₁.cf = some (decide (k < 16)) ∧
      (∀ r, r ≠ .ecx → s₁.gpr r = s.gpr r) ∧ s₁.mem = s.mem ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr) →
      CmacPre C W SP R P k s₁ := fun s₁ ⟨s, hs, _, g, m, rd, wr⟩ =>
    hs.of_eq (g _ (by decide)) (g _ (by decide)) m rd wr
  refine CT.ite (decide (k < 16)) (fun s ⟨_, _, cf, _⟩ => eval_b cf) (fun ht => ?_) (fun hf => ?_)
  · have hk16 := of_decide_eq_true ht
    refine CT.seq (J := fun s₂ => Env C W SP s₂ ∧ slotv s₂.mem W ctxO = C ∧
        slotv s₂.mem W roundsO = BitVec.ofNat 32 R) (shortTail_ct L hk16 pre)
      (fun s₁ h₁ => WP.mono (shortTail_ok L (pre s₁ h₁) hk16) fun s₂ ⟨E₂, _, _, f₂, _⟩ => ?_)
      (shortMac_ct v L hR hout fun s h => h)
    obtain h₁ := pre s₁ h₁
    obtain k₂ : ∀ o, 176 ≤ o → o + 4 ≤ 200 → slotv s₂.mem W o = slotv s₁.mem W o := fun o h₁ h₂ =>
      f₂.readW (r := ⟨w64 W + BitVec.ofNat 64 o, 4⟩) (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact Lay.w_w (.inr (by omega_arith)) (by omega_arith) (by decide)
        · exact Lay.w_w (.inr (by omega_arith)) (by omega_arith) (by decide)) (by decide)
    exact ⟨E₂, by rw [k₂ _ (by decide) (by decide)]; exact h₁.ctx, by rw [k₂ _ (by decide) (by decide)]; exact h₁.rounds⟩
  · have h16 : 16 ≤ k := by have := of_decide_eq_false hf; omega_arith
    refine CT.seq (J := fun s₂ => CmacPre C W SP R P k s₂ ∧ slotv s₂.mem W nbO = BitVec.ofNat 32 (16 * kOf k))
      (longTail_ct L h16 hk32 pre)
      (fun s₁ h₁ => WP.mono (longTail_ok L (pre s₁ h₁) h16) fun s₂ ⟨E₂, rd₂, wr₂, f₂, nb₂, _⟩ => ?_)
      (longMac_ct v L hR h16 hk32 hout fun s h => h)
    obtain h₁ := pre s₁ h₁
    obtain k₂ : ∀ o, 176 ≤ o → o + 4 ≤ 208 → slotv s₂.mem W o = slotv s₁.mem W o := fun o h₁ h₂ =>
      f₂.readW (r := ⟨w64 W + BitVec.ofNat 64 o, 4⟩) (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact Lay.w_w (.inr (by omega_arith)) (by omega_arith) (by decide)
        · exact Lay.w_w (.inl h₂) (by omega_arith) (by decide)) (by decide)
    exact ⟨⟨E₂, by rw [k₂ _ (by decide) (by decide)]; exact h₁.ctx, by rw [k₂ _ (by decide) (by decide)]; exact h₁.rounds,
      by rw [k₂ _ (by decide) (by decide)]; exact h₁.str, by rw [k₂ _ (by decide) (by decide)]; exact h₁.slen, h₁.k32,
      h₁.buf.of_eq rd₂ wr₂⟩, nb₂⟩

end VG.Proof.AesSiv.X86

end

/-! ### `AesSiv.X86.EncCT`, which only this module used -/

section

/-! ### `AesSiv.X86.CtrCT`, which only this module used -/

section

/-!
# AES-SIV on x86: CTR is constant time

Untrusted: everything here is checked by Lean. The branches of `ctr` are on
the length of the data, and the addresses on `ebp` and the data's address
(pinned where the XOR uses them); the calls of `vg_aes_ctr32_to` are constant
time by their contract.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesSiv.X86

open VG VG.X86 VG.X86.RegUpd VG.Impl.AesSiv.X86 VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Proof.Aes.X86 (Ctr32Impl)
open VG.Impl.AesGcm.X86 (at_ imm slot zero4 xorLoop)
open VG.Proof.AesGcm.X86 (w64 slotv CT xorLoop_ct)

/-- What CTR starts from, but the counter: the data and its slots. -/
structure CtrPre (C W SP : BitVec 32) (R : Nat) (D : BitVec 32) (n : Nat) (s : State) : Prop where
  env : Env C W SP s
  dat : Dat C W SP s D n
  n32 : n < 2 ^ 32
  ctx : slotv s.mem W ctxO = C
  rounds : slotv s.mem W roundsO = BitVec.ofNat 32 R
  data : slotv s.mem W dataO = D
  len : slotv s.mem W lenO = BitVec.ofNat 32 n

theorem ctrWhole_ct (v : Ctr32Impl) {C W SP : BitVec 32} (L : Lay C W SP) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) {D : BitVec 32} {n : Nat} :
    CT (CtrPre C W SP R D n) (ctrWhole v.callee) := by
  refine CT.block_seq [.ebp] (pin_ebp fun s h => h.env.ebp) (by taint_decide)
    (fun s hs => whole1_ok L hs.env hs.len hs.n32) ?_
  refine CT.ite (decide (n / 16 = 0)) (fun s ⟨_, _, _, zf, _⟩ => eval_e zf) (fun _ => CT.nil) (fun _ => ?_)
  refine CT.block_seq [.ebp] (pin_ebp fun s₁ ⟨s, hs, _, _, g, _⟩ => by rw [g _ (by decide), hs.env.ebp])
    (by taint_decide) (fun s₁ ⟨s, hs, _, _, g, m, rd, wr⟩ =>
      ctrArgs_ok (C := C) (R := R) (D := D) L ⟨by rw [g _ (by decide), hs.env.ebp],
        by rw [g _ (by decide), hs.env.esp], hs.env.perm.of_eq rd wr⟩
        (by rw [m]; exact hs.ctx) (by rw [m]; exact hs.rounds) (by rw [m]; exact hs.data)) ?_
  exact ctrCall_ct v L hR (c := cbOff) (by decide) (D := D) (n := n / 16)
    fun s₂ ⟨s₁, ⟨s, hs, di₁, _, g₁, _, rd₁, wr₁⟩, ax, cx, dx, bx, g₂, _, rd₂, wr₂⟩ =>
      ⟨⟨by rw [g₂ _ (by decide) (by decide) (by decide) (by decide), g₁ _ (by decide), hs.env.ebp],
        by rw [g₂ _ (by decide) (by decide) (by decide) (by decide), g₁ _ (by decide), hs.env.esp],
        hs.env.perm.of_eq (rd₂.trans rd₁) (wr₂.trans wr₁)⟩,
        (hs.dat.of_eq (rd₂.trans rd₁) (wr₂.trans wr₁)).dst (Nat.mul_div_le n 16) (by decide),
        ax, cx, dx, bx, by rw [g₂ _ (by decide) (by decide) (by decide) (by decide), di₁]⟩

theorem tailArgs_ct {W : BitVec 32} {I : State → Prop} (hI : ∀ s, I s → s.gpr .ebp = W) :
    CT I (.block (zero4 ksOff ++ ctrArgs ++ ([.mov .ebx (.reg .ebp), .alu .add .ebx (imm ksOff),
      .mov .edi (imm 1)] : List Instr))) :=
  CT.taint [.ebp] (pin_ebp hI) (by taint_decide)

theorem ctrTail_ct (v : Ctr32Impl) {C W SP : BitVec 32} (L : Lay C W SP) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) {D : BitVec 32} {n : Nat} :
    CT (CtrPre C W SP R D n) (ctrTail v.callee) := by
  refine CT.block_seq [.ebp] (pin_ebp fun s h => h.env.ebp) (by taint_decide)
    (fun s hs => tail1_ok L hs.env hs.len hs.n32) ?_
  refine CT.ite (decide (n % 16 = 0)) (fun s ⟨_, _, _, zf, _⟩ => eval_e zf) (fun _ => CT.nil) (fun _ => ?_)
  -- After the call: the data and its slots.
  have pre₁ : ∀ s₁, (∃ s, CtrPre C W SP R D n s ∧ s₁.gpr .ecx = BitVec.ofNat 32 (n % 16) ∧
      s₁.zf = some (decide (n % 16 = 0)) ∧ (∀ r, r ≠ .ecx → s₁.gpr r = s.gpr r) ∧ s₁.mem = s.mem ∧
      s₁.rd = s.rd ∧ s₁.wr = s.wr) → CtrPre C W SP R D n s₁ := fun s₁ ⟨s, hs, _, _, g, m, rd, wr⟩ =>
    ⟨⟨by rw [g _ (by decide), hs.env.ebp], by rw [g _ (by decide), hs.env.esp], hs.env.perm.of_eq rd wr⟩,
      hs.dat.of_eq rd wr, hs.n32, by rw [m]; exact hs.ctx, by rw [m]; exact hs.rounds, by rw [m]; exact hs.data,
      by rw [m]; exact hs.len⟩
  refine CT.seq (J := fun s₂ => ∃ s₁, CtrPre C W SP R D n s₁ ∧
      s₂.mem = Cmac.zero4 s₁.mem (w64 W + BitVec.ofNat 64 ksOff) ∧
      s₂.gpr .eax = C + BitVec.ofNat 32 272 ∧ s₂.gpr .ecx = BitVec.ofNat 32 R ∧
      s₂.gpr .edx = W + BitVec.ofNat 32 cbOff ∧ s₂.gpr .ebx = W + BitVec.ofNat 32 ksOff ∧
      s₂.gpr .edi = BitVec.ofNat 32 1 ∧ s₂.gpr .ebp = W ∧ s₂.gpr .esp = SP ∧ s₂.rd = s₁.rd ∧ s₂.wr = s₁.wr)
    (tailArgs_ct fun s₁ h₁ => (pre₁ s₁ h₁).env.ebp)
    (fun s₁ h₁ => let ⟨s₂, run₂, h₂⟩ := tailArgs_ok' (R := R) L (pre₁ s₁ h₁).env (pre₁ s₁ h₁).ctx (pre₁ s₁ h₁).rounds
      WP.of_runBlock ⟨s₂, run₂, s₁, pre₁ s₁ h₁, h₂⟩) ?_
  refine CT.seq (J := fun s₃ => CtrPre C W SP R D n s₃)
    (ctrCall_ct v L hR (c := cbOff) (by decide) (D := W + BitVec.ofNat 32 ksOff) (n := 1)
      fun s₂ ⟨s₁, h₁, _, ax, cx, dx, bx, di, bp, sp, rd, wr⟩ =>
        have P₂ := h₁.env.perm.of_eq rd wr
        ⟨⟨bp, sp, P₂⟩, dstW L P₂ (by decide) (by decide) (by decide), ax, cx, dx, bx, di⟩)
    (fun s₂ ⟨s₁, h₁, m₂, ax, cx, dx, bx, di, bp, sp, rd, wr⟩ =>
      have P₂ := h₁.env.perm.of_eq rd wr
      WP.mono (ctrCall_ok v L ⟨bp, sp, P₂⟩ hR (c := cbOff) (by decide) (n := 1)
        (dstW L P₂ (by decide) (by decide) (by decide)) ax cx dx bx di) fun s₃ ⟨E₃, rd₃, wr₃, _, f₃, _⟩ => by
        have f : Frame (ctrR W SP D n) s₁.mem s₃.mem := by
          refine (show Frame (ctrR W SP D n) s₁.mem s₂.mem by
            rw [m₂]; exact (Cmac.frame_store4 _ _ _ _ _).sub fun r hr => by
              simp only [List.mem_singleton] at hr; subst hr
              exact ⟨_, List.mem_cons_self .., Region.sub_prefix (by decide)⟩).trans ?_
          rw [L.aW (o := ksOff) (by decide)] at f₃
          exact f₃.sub fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl
            · exact ⟨_, List.mem_cons_self .., Offset.sub _ (by decide) (by decide)⟩
            · exact ⟨_, List.mem_cons_self .., Region.sub_prefix (by decide)⟩
            · exact ⟨_, by simp, fun _ h => h⟩
            · exact ⟨_, by simp, fun _ h => h⟩
        have sl := fun {o : Nat} (a : 112 ≤ o) (b : o + 4 ≤ 256) => ctrR_slot L h₁.dat f a b
        exact ⟨E₃, h₁.dat.of_eq (rd₃.trans rd) (wr₃.trans wr), h₁.n32,
          by rw [sl (by decide) (by decide)]; exact h₁.ctx, by rw [sl (by decide) (by decide)]; exact h₁.rounds,
          by rw [sl (by decide) (by decide)]; exact h₁.data, by rw [sl (by decide) (by decide)]; exact h₁.len⟩) ?_
  refine CT.block_seq [.ebp] (pin_ebp fun s h => h.env.ebp) (by taint_decide)
    (fun s hs => xorArgs_ok L hs.env hs.data hs.len hs.n32) ?_
  exact xorLoop_ct (pin3 fun s ⟨_, _, cx, dx, di, _⟩ => ⟨di, dx, cx⟩)

/-- `ctr` is constant time from the data and its slots, whatever the counter. -/
theorem ctr_ct (v : Ctr32Impl) {C W SP : BitVec 32} (L : Lay C W SP) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) {D : BitVec 32} {n : Nat} :
    CT (fun s => CtrPre C W SP R D n s ∧ Spec.Siv.beNat (bytesAt s.mem (w64 W + BitVec.ofNat 64 cbOff) 16) % 2 ^ 32 <
      2 ^ 31) (ctr v.callee) :=
  CT.seq (J := CtrPre C W SP R D n) ((ctrWhole_ct v L hR).mono fun _ h => h.1)
    (fun s ⟨h, hlow⟩ => WP.mono (ctrWhole_ok v L hR h.env h.dat h.n32 h.ctx h.rounds h.data h.len rfl (by have := h.n32; omega_using [hlow, this]))
      fun s₄ ⟨E₄, rd₄, wr₄, f₄, _⟩ =>
        have sl := fun {o : Nat} (h₁ : 112 ≤ o) (h₂ : o + 4 ≤ 256) => ctrR_slot L h.dat f₄ h₁ h₂
        ⟨E₄, h.dat.of_eq rd₄ wr₄, h.n32, by rw [sl (by decide) (by decide)]; exact h.ctx,
          by rw [sl (by decide) (by decide)]; exact h.rounds, by rw [sl (by decide) (by decide)]; exact h.data,
          by rw [sl (by decide) (by decide)]; exact h.len⟩)
    (ctrTail_ct v L hR)

end VG.Proof.AesSiv.X86

end

end

/-!
# AES-SIV on x86: `encrypt` and `decrypt` are constant time

Untrusted: everything here is checked by Lean. Two runs with the same
public arguments and the same descriptors of the components (`ETop`) leak
the same. The entry's block reads the stack arguments, which are public;
between the pieces, the correctness lemmas give each run the next piece's
invariant (from `Kept` since the entry); `decrypt` compares the IVs and
masks the data without a branch, so nothing it does depends on the result.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesSiv.X86

open VG VG.X86 VG.X86.RegUpd VG.Impl.AesSiv.X86
open VG.Spec.Aes (bytesAt)
open VG.Proof.Aes.X86 (Ctr32Impl)
open VG.Impl.AesGcm.X86 (at_ imm slot restore)
open VG.Proof.AesGcm.X86 (CT w64 slotv argA argsR argA_contains and_self_beq32)

/-- The entry, with the components' addresses and lengths `ca`, `cl`. -/
structure ETop (C W SP A D T : BitVec 32) (R N n : Nat) (ca : Nat → BitVec 32) (cl : Nat → Nat) (s : State) :
    Prop where
  pre : EPre C W SP A D T R N n s
  comps : ∀ j < N, compA s.mem A j = ca j ∧ compL s.mem A j = cl j

theorem sivEntry_ct {I : State → Prop} {W SP : BitVec 32}
    (h : ∀ s, I s → s.gpr .esp = SP ∧ arg s 7 = W ∧ Covers [argsR SP 8] (s.rd ++ s.wr) ∧
      SP.toNat + 4 + 4 * 8 ≤ 2 ^ 32) : CT I sivEntry := by
  refine CT.seq (J := fun s => s.gpr .eax = W ∧ s.gpr .esp = SP)
    (CT.taint [.esp] (pin1 fun s h' => (h s h').1) (by taint_decide)) (fun s hs => ?_)
    (CT.taint [.eax, .esp] (pin2 fun _ h => h) (by taint_decide))
  obtain ⟨hSP, hW, rA, fa⟩ := h s hs
  have i₀ : InRegions (s.rd ++ s.wr) (argA SP 7) 4 := rA _ _ ⟨_, List.mem_singleton_self _, argA_contains (by decide) fa⟩
  refine WP.of_runBlock ⟨_, by crun [hSP, i₀], ?_, ?_⟩
  · rw [gpr_setReg_self, ← hSP]; exact hW
  · rw [gpr_setReg_of_ne _ _ (by decide), hSP]

theorem dataStr_ct {I : State → Prop} {W : BitVec 32} (h : ∀ s, I s → s.gpr .ebp = W) :
    CT I (.block [.mov .eax (slot dataO), .store (at_ .ebp strO) .eax, .mov .eax (slot lenO),
      .store (at_ .ebp slenO) .eax]) :=
  CT.taint [.ebp] (pin_ebp h) (by taint_decide)

/-- `encS2v` is constant time. -/
theorem encS2v_ct (v : Ctr32Impl) {C W SP A D T : BitVec 32} {R N n : Nat} {ca : Nat → BitVec 32} {cl : Nat → Nat}
    (L : Lay C W SP) (hR : R = 10 ∨ R = 12 ∨ R = 14) (hN : N < 2 ^ 32) (hcl : ∀ j < N, cl j < 2 ^ 32) :
    CT (ETop C W SP A D T R N n ca cl) (encS2v v.callee v.suffix) := by
  refine CT.seq (J := fun s₁ => ∃ s, ETop C W SP A D T R N n ca cl s ∧ Entered s W s₁)
    (sivEntry_ct fun s hs => ⟨hs.pre.sp, hs.pre.a7, hs.pre.rA, hs.pre.fa⟩)
    (fun s hs => WP.mono (entry_wp hs.pre) fun s₁ en => ⟨s, hs, en⟩) ?_
  refine CT.seq (J := fun s₂ => ∃ s, ETop C W SP A D T R N n ca cl s ∧ AInv s C W SP A R N D n 0 s₂)
    ((start_ct v L hR).mono fun s₁ ⟨s, hs, en⟩ =>
      let K := (kept_of_entered hs.pre en).1
      ⟨K.env, K.slots.ctx, K.slots.rounds⟩)
    (fun s₁ ⟨s, hs, en⟩ => WP.mono (start_wp v hs.pre en) fun s₂ I => ⟨s, hs, I⟩) ?_
  refine CT.seq (J := fun s₃ => ∃ s, ETop C W SP A D T R N n ca cl s ∧ AInv s C W SP A R N D n N s₃)
    ((s2vAds_ct v L hR hN hcl).mono fun s₂ ⟨s, hs, I⟩ => ⟨s, D, n, hs.pre.ads, hs.comps, I⟩)
    (fun s₂ ⟨s, hs, I⟩ => WP.mono (s2vAds_ok v hs.pre.ads I) fun s₃ I' => ⟨s, hs, I'⟩) ?_
  exact dataStr_ct fun s₃ ⟨_, _, I⟩ => I.kept.env.ebp

/-- After `encS2v`. -/
abbrev EOut (C W SP A D T : BitVec 32) (R N n : Nat) (ca : Nat → BitVec 32) (cl : Nat → Nat) (s : State) : Prop :=
  ∃ s₀, ETop C W SP A D T R N n ca cl s₀ ∧ S2vOut C W SP A D R N n s₀ s

theorem encS2v_wp (v : Ctr32Impl) {C W SP A D T : BitVec 32} {R N n : Nat} {ca : Nat → BitVec 32} {cl : Nat → Nat}
    {s : State} (h : ETop C W SP A D T R N n ca cl s) :
    WP isa (encS2v v.callee v.suffix) s (EOut C W SP A D T R N n ca cl) :=
  WP.mono (encS2v_ok v h.pre) fun _ O => ⟨s, h, O⟩

/-- The pieces after `encS2v`: `Kept` since an entry, with the regions
`ext`. -/
abbrev EKept (C W SP A D T : BitVec 32) (R N n : Nat) (ca : Nat → BitVec 32) (cl : Nat → Nat) (ext : List Region)
    (s : State) : Prop :=
  ∃ s₀, ETop C W SP A D T R N n ca cl s₀ ∧ Kept s₀ C W SP R D n ext s

theorem EKept.ctrPre {C W SP A D T : BitVec 32} {R N n : Nat} {ca : Nat → BitVec 32} {cl : Nat → Nat}
    {ext : List Region} {s : State} (h : EKept C W SP A D T R N n ca cl ext s) : CtrPre C W SP R D n s :=
  let ⟨_, T, K⟩ := h
  ⟨K.env, T.pre.data.of_eq K.rd K.wr, T.pre.n32, K.slots.ctx, K.slots.rounds, K.slots.data, K.slots.len⟩

theorem counter_ct {I : State → Prop} {W : BitVec 32} (h : ∀ s, I s → s.gpr .ebp = W) :
    CT I (.block (counter 0)) :=
  CT.taint [.ebp] (pin_ebp h) (by taint_decide)

/-- The counter `Q` from the IV, and `Kept`: what CTR starts from. -/
theorem counter_wp {C W SP A D T : BitVec 32} {R N n : Nat} {ca : Nat → BitVec 32} {cl : Nat → Nat}
    {ext : List Region} (hext : ∀ r ∈ ext, r.Disjoint ⟨w64 W + BitVec.ofNat 64 128, 2448⟩) {s : State}
    (h : EKept C W SP A D T R N n ca cl ext s) :
    WP isa (.block (counter 0)) s fun s' => (EKept C W SP A D T R N n ca cl ext s' ∧
      Spec.Siv.beNat (bytesAt s'.mem (w64 W + BitVec.ofNat 64 cbOff) 16) % 2 ^ 32 < 2 ^ 31) ∧ s'.wr = s.wr := by
  obtain ⟨s₀, T, K⟩ := h
  have L := T.pre.ads.lay
  obtain ⟨s₃, run₃, m₃, bp₃, sp₃, rd₃, wr₃⟩ := counter_ok L K.env
  have E₃ : Env C W SP s₃ := ⟨bp₃, sp₃, K.env.perm.of_eq rd₃ wr₃⟩
  have f₃ : Frame [⟨w64 W + BitVec.ofNat 64 cbOff, 16⟩] s.mem s₃.mem := by
    rw [m₃]; exact Proof.Cmac.frame_store4 _ _ _ _ _
  refine WP.of_runBlock ⟨s₃, run₃, ⟨⟨s₀, T, K.step L hext E₃ rd₃ wr₃ f₃ counter_wR⟩, ?_⟩, wr₃⟩
  rw [m₃, counter_bytes]
  exact counter_low _

/-- `sivOut` is constant time: `siv`'s address, the stack argument 6, is the
same in both runs. -/
theorem sivOut_ct {C W SP T : BitVec 32} (L : Lay C W SP) {I : State → Prop}
    (h : ∀ s, I s → Env C W SP s ∧ s.mem.readW (argA SP 6) 32 = T ∧ InRegions (s.rd ++ s.wr) (argA SP 6) 4) :
    CT I sivOut := by
  refine CT.seq (J := fun s => s.gpr .edi = T)
    (CT.taint [.ebp, .esp] (pin2 fun s hs => ⟨(h s hs).1.ebp, (h s hs).1.esp⟩) (by taint_decide))
    (fun s hs => ?_) (CT.taint [.edi] (pin1 fun _ h => h) (by taint_decide))
  obtain ⟨E, hv, hin⟩ := h s hs
  exact WP.of_runBlock ⟨_, by crun [E.ebp, E.esp, L.aW, E.perm.wR, hin, hv], by cregs []⟩

/-- `sivIn` is constant time: `siv`'s address, the stack argument 6, is the
same in both runs. -/
theorem sivIn_ct {C W SP T : BitVec 32} {I : State → Prop}
    (h : ∀ s, I s → Env C W SP s ∧ s.mem.readW (argA SP 6) 32 = T ∧ InRegions (s.rd ++ s.wr) (argA SP 6) 4) :
    CT I sivIn := by
  refine CT.seq (J := fun s => s.gpr .edi = T ∧ s.gpr .ebp = W)
    (CT.taint [.esp] (pin1 fun s hs => (h s hs).1.esp) (by taint_decide))
    (fun s hs => ?_) (CT.taint [.edi, .ebp] (pin2 fun _ h => h) (by taint_decide))
  obtain ⟨E, hv, hin⟩ := h s hs
  exact WP.of_runBlock ⟨_, by crun [E.esp, hin, hv], by cregs [], by cregs [E.ebp]⟩

/-- `vg_aes_siv_encrypt` is constant time, with `siv` writable. -/
theorem encrypt_top_ct (v : Ctr32Impl) {C W SP A D T : BitVec 32} {R N n : Nat} {ca : Nat → BitVec 32}
    {cl : Nat → Nat} (z : State) (Tz : ETop C W SP A D T R N n ca cl z) :
    CT (fun s => ETop C W SP A D T R N n ca cl s ∧ Covers [⟨w64 T, 16⟩] s.wr) (encrypt v.callee v.suffix) := by
  have L := Tz.pre.ads.lay
  have hR := Tz.pre.ads.rounds
  have hcl : ∀ j < N, cl j < 2 ^ 32 := fun j hj => by rw [← (Tz.comps j hj).2]; exact BitVec.isLt _
  have hW16 : (⟨w64 W, 16⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 128, 2448⟩ := by
    simpa using Lay.w_w (W := W) (a := 0) (n := 16) (.inl (by decide)) (by decide) (by decide)
  have hext : ∀ r ∈ [(⟨w64 W, 16⟩ : Region)], r.Disjoint ⟨w64 W + BitVec.ofNat 64 128, 2448⟩ := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hW16
  have hDw : (⟨w64 D, n⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 128, 2448⟩ :=
    Tz.pre.data.buf.w.sub_right (Lay.wSub (by decide))
  have hext2 : ∀ r ∈ [(⟨w64 W, 16⟩ : Region), ⟨w64 D, n⟩], r.Disjoint ⟨w64 W + BitVec.ofNat 64 128, 2448⟩ :=
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hW16
      · exact hDw
  refine CT.seq (J := fun s => EOut C W SP A D T R N n ca cl s ∧ Covers [⟨w64 T, 16⟩] s.wr)
    ((encS2v_ct v L hR Tz.pre.ads.N32 hcl).mono fun s h => h.1)
    (fun s hs => WP.mono (encS2v_ok v hs.1.pre) fun s' O => ⟨⟨s, hs.1, O⟩, by rw [O.kept.wr]; exact hs.2⟩) ?_
  refine CT.seq (J := fun s => EKept C W SP A D T R N n ca cl [⟨w64 W, 16⟩] s ∧ Covers [⟨w64 T, 16⟩] s.wr)
    ((finish_ct v L hR Tz.pre.n32 (.inl rfl)).mono fun s ⟨⟨_, _, O⟩, _⟩ => O.pre)
    (fun s ⟨⟨s₀, T₀, O⟩, hc⟩ => WP.mono (finish_ok v L hR O.pre (out := 0) (.inl rfl)) fun s₂ F =>
      ⟨⟨s₀, T₀, (O.kept.widen _).step L (fun r hr => by
        simp only [List.nil_append, List.mem_singleton] at hr; subst hr; exact hW16)
        F.env F.rd F.wr F.frame (finR_wR (.inl ⟨rfl, by simp⟩))⟩, by rw [F.wr]; exact hc⟩) ?_
  refine CT.seq (J := fun s => (EKept C W SP A D T R N n ca cl [⟨w64 W, 16⟩] s ∧
      Spec.Siv.beNat (bytesAt s.mem (w64 W + BitVec.ofNat 64 cbOff) 16) % 2 ^ 32 < 2 ^ 31) ∧
      Covers [⟨w64 T, 16⟩] s.wr)
    (counter_ct fun s ⟨⟨_, _, K⟩, _⟩ => K.env.ebp)
    (fun s hs => WP.mono (counter_wp hext hs.1) fun s' ⟨p, e⟩ => ⟨p, by rw [e]; exact hs.2⟩) ?_
  refine CT.seq (J := fun s => EKept C W SP A D T R N n ca cl [⟨w64 W, 16⟩, ⟨w64 D, n⟩] s ∧
      Covers [⟨w64 T, 16⟩] s.wr)
    ((ctr_ct v L hR).mono fun s ⟨⟨h, low⟩, _⟩ => ⟨h.ctrPre, low⟩)
    (fun s ⟨⟨⟨s₀, T₀, K⟩, low⟩, hc⟩ =>
      let P := (show EKept C W SP A D T R N n ca cl [⟨w64 W, 16⟩] s from ⟨s₀, T₀, K⟩).ctrPre
      WP.mono (ctr_ok v L hR P.env P.dat P.n32 P.ctx P.rounds P.data P.len rfl low)
        fun _ ⟨E, rd, wr, f, _⟩ => ⟨⟨s₀, T₀, (K.widen _).step L hext2 E rd wr f (ctrR_wR (by simp))⟩,
          by rw [wr]; exact hc⟩) ?_
  have arg6 : ∀ s, EKept C W SP A D T R N n ca cl [⟨w64 W, 16⟩, ⟨w64 D, n⟩] s →
      s.mem.readW (argA SP 6) 32 = T ∧ InRegions (s.rd ++ s.wr) (argA SP 6) 4 := fun s ⟨_, T₀, K⟩ =>
    Kept.arg6 T₀.pre K fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact T₀.pre.aw.sub_right (Region.sub_prefix (by decide))
      · exact T₀.pre.ad
  refine CT.seq (J := fun s => s.gpr .ebp = W)
    (sivOut_ct L fun s hs => ⟨(match hs.1 with | ⟨_, _, K⟩ => K.env), arg6 s hs.1⟩) ?_ ?_
  · intro s ⟨⟨s₀, T₀, K⟩, hc⟩
    obtain ⟨v6, i6⟩ := arg6 s ⟨s₀, T₀, K⟩
    exact WP.mono (sivOut_ok L K.env i6 v6 hc T₀.pre.tfit) fun _ ⟨_, _, bp, _⟩ => bp
  exact CT.taint [.ebp] (pin_ebp fun _ h => h) (by taint_decide)

/-! ## `decrypt` -/

theorem maskTest_ok {C W SP : BitVec 32} {s : State} (L : Lay C W SP) (E : Env C W SP s) {n : Nat}
    (hlen : slotv s.mem W lenO = BitVec.ofNat 32 n) (hn32 : n < 2 ^ 32) :
    ∃ s₁, runBlock isa [.mov .ecx (slot lenO), .alu .test .ecx (.reg .ecx)] s = some s₁ ∧ s₁.mem = s.mem ∧
      s₁.gpr .ecx = BitVec.ofNat 32 n ∧ s₁.zf = some (decide (n = 0)) ∧ s₁.gpr .ebp = W ∧ s₁.gpr .esp = SP ∧
      s₁.rd = s.rd ∧ s₁.wr = s.wr := by
  refine ⟨_, by crun [E.ebp, L.aW, E.perm.wR, hlen], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · cregs [hlen]
  · cmems [hlen]; rw [and_self_beq32 hn32]
  · cregs [E.ebp]
  · cregs [E.esp]
  all_goals cmems []

theorem maskArgs_ok {C W SP : BitVec 32} {s₁ : State} (L : Lay C W SP) (E₁ : Env C W SP s₁) {D : BitVec 32} {n : Nat}
    (hd₁ : slotv s₁.mem W dataO = D) (cx₁ : s₁.gpr .ecx = BitVec.ofNat 32 n) :
    ∃ s₂, runBlock isa [.mov .ebx (imm 0), .alu .sub .ebx (slot okO), .mov .edi (slot dataO)] s₁ = some s₂ ∧
      s₂.gpr .edi = D ∧ s₂.gpr .ecx = BitVec.ofNat 32 n := by
  refine ⟨_, by crun [E₁.ebp, L.aW, E₁.perm.wR, hd₁], ?_, ?_⟩
  · cregs [hd₁]
  · cregs [cx₁]

theorem mask_ct {C W SP : BitVec 32} (L : Lay C W SP) {D : BitVec 32} {n : Nat} (hn32 : n < 2 ^ 32)
    {I : State → Prop}
    (h : ∀ s, I s → Env C W SP s ∧ slotv s.mem W dataO = D ∧ slotv s.mem W lenO = BitVec.ofNat 32 n) :
    CT I mask := by
  refine CT.block_seq [.ebp] (pin_ebp fun s hs => (h s hs).1.ebp) (by taint_decide)
    (fun s hs => maskTest_ok L (h s hs).1 (h s hs).2.2 hn32) ?_
  refine CT.ite (decide (n = 0)) (fun _ ⟨_, _, _, _, hzf, _⟩ => eval_e hzf) (fun _ => CT.nil) fun _ => ?_
  refine CT.block_seq [.ebp] (pin_ebp fun _ ⟨_, _, _, _, _, hbp, _⟩ => hbp) (by taint_decide)
    (fun s₁ ⟨s, hs, m₁, cx₁, _, bp₁, sp₁, rd₁, wr₁⟩ => maskArgs_ok L
      ⟨bp₁, sp₁, (h s hs).1.perm.of_eq rd₁ wr₁⟩ (by rw [m₁]; exact (h s hs).2.1) cx₁) ?_
  exact CT.taintS [.edi, .ecx] (pin2 fun _ ⟨_, _, hdi, hcx⟩ => ⟨hdi, hcx⟩) (by taint_decide)

theorem compare_ct {I : State → Prop} {W : BitVec 32} (h : ∀ s, I s → s.gpr .ebp = W) :
    CT I (.block compare) :=
  CT.taint [.ebp] (pin_ebp h) (by taint_decide)

/-- `vg_aes_siv_decrypt` is constant time. -/
theorem decrypt_top_ct (v : Ctr32Impl) {C W SP A D T : BitVec 32} {R N n : Nat} {ca : Nat → BitVec 32}
    {cl : Nat → Nat} (z : State) (Tz : ETop C W SP A D T R N n ca cl z) :
    CT (ETop C W SP A D T R N n ca cl) (decrypt v.callee v.suffix) := by
  have L := Tz.pre.ads.lay
  have hR := Tz.pre.ads.rounds
  have hcl : ∀ j < N, cl j < 2 ^ 32 := fun j hj => by rw [← (Tz.comps j hj).2]; exact BitVec.isLt _
  have hDw : (⟨w64 D, n⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 128, 2448⟩ :=
    Tz.pre.data.buf.w.sub_right (Lay.wSub (by decide))
  have hW16 : (⟨w64 W, 16⟩ : Region).Disjoint ⟨w64 W + BitVec.ofNat 64 128, 2448⟩ := by
    simpa using Lay.w_w (W := W) (a := 0) (n := 16) (.inl (by decide)) (by decide) (by decide)
  have hext1 : ∀ r ∈ [(⟨w64 W, 16⟩ : Region)], r.Disjoint ⟨w64 W + BitVec.ofNat 64 128, 2448⟩ := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hW16
  have hextD : ∀ r ∈ [(⟨w64 W, 16⟩ : Region), ⟨w64 D, n⟩], r.Disjoint ⟨w64 W + BitVec.ofNat 64 128, 2448⟩ :=
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hW16
      · exact hDw
  refine CT.seq (J := EOut C W SP A D T R N n ca cl) (encS2v_ct v L hR Tz.pre.ads.N32 hcl)
    (fun s hs => encS2v_wp v hs) ?_
  -- The received IV copied from `siv`.
  have arg6 : ∀ s, EOut C W SP A D T R N n ca cl s →
      s.mem.readW (argA SP 6) 32 = T ∧ InRegions (s.rd ++ s.wr) (argA SP 6) 4 := fun s ⟨_, T₀, O⟩ =>
    Kept.arg6 T₀.pre O.kept (by simp)
  refine CT.seq (J := EKept C W SP A D T R N n ca cl [⟨w64 W, 16⟩])
    (sivIn_ct fun s hs => ⟨(match hs with | ⟨_, _, O⟩ => O.kept.env), arg6 s hs⟩)
    (fun s ⟨s₀, T₀, O⟩ => by
      obtain ⟨v6, i6⟩ := arg6 s ⟨s₀, T₀, O⟩
      exact WP.mono (sivIn_ok L O.kept.env i6 v6 (by rw [O.kept.rd, O.kept.wr]; exact T₀.pre.t_rd) T₀.pre.tfit)
        fun _ ⟨_, fIn, bp, sp, rd, wr⟩ => ⟨s₀, T₀, (O.kept.widen _).step L hext1
          ⟨bp, sp, O.kept.env.perm.of_eq rd wr⟩ rd wr fIn (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            exact .inr ⟨⟨w64 W, 16⟩, by simp, Offset.sub_base (k := 16) _ (by decide)⟩)⟩) ?_
  -- CTR.
  refine CT.seq (J := fun s => EKept C W SP A D T R N n ca cl [⟨w64 W, 16⟩] s ∧
      Spec.Siv.beNat (bytesAt s.mem (w64 W + BitVec.ofNat 64 cbOff) 16) % 2 ^ 32 < 2 ^ 31)
    (counter_ct fun s ⟨_, _, K⟩ => K.env.ebp)
    (fun s hs => WP.mono (counter_wp hext1 hs) fun _ h => h.1) ?_
  refine CT.seq (J := EKept C W SP A D T R N n ca cl [⟨w64 W, 16⟩, ⟨w64 D, n⟩])
    ((ctr_ct v L hR).mono fun s ⟨h, low⟩ => ⟨h.ctrPre, low⟩)
    (fun s ⟨⟨s₀, T₀, K⟩, low⟩ =>
      let P := (show EKept C W SP A D T R N n ca cl [⟨w64 W, 16⟩] s from ⟨s₀, T₀, K⟩).ctrPre
      WP.mono (ctr_ok v L hR P.env P.dat P.n32 P.ctx P.rounds P.data P.len rfl low)
        fun _ ⟨E, rd, wr, f, _⟩ => ⟨s₀, T₀, (K.widen _).step L hextD E rd wr f (ctrR_wR (by simp))⟩) ?_
  -- S2V's end with the plaintext.
  refine CT.seq (J := fun s => EKept C W SP A D T R N n ca cl [⟨w64 W, 16⟩, ⟨w64 D, n⟩] s ∧ CmacPre C W SP R D n s)
    (dataStr_ct fun s ⟨_, _, K⟩ => K.env.ebp)
    (fun s ⟨s₀, T, K⟩ => by
      obtain ⟨s₄, run₄, P₄, K₄, _⟩ := dataStr_pre L K hextD (T.pre.data.buf.of_eq K.rd K.wr) T.pre.n32
      exact WP.of_runBlock ⟨s₄, run₄, ⟨s₀, T, K₄⟩, P₄⟩) ?_
  refine CT.seq (J := EKept C W SP A D T R N n ca cl [⟨w64 W, 16⟩, ⟨w64 D, n⟩])
    ((finish_ct v L hR Tz.pre.n32 (.inr rfl)).mono fun s h => h.2)
    (fun s ⟨⟨s₀, T, K⟩, P⟩ => WP.mono (finish_ok v L hR P (out := tOff) (.inr rfl)) fun _ F =>
      ⟨s₀, T, K.step L hextD F.env F.rd F.wr F.frame (finR_wR (.inr rfl))⟩) ?_
  -- The comparison and the mask.
  refine CT.seq (J := fun s => EKept C W SP A D T R N n ca cl [⟨w64 W, 16⟩, ⟨w64 D, n⟩] s ∧
      ∃ c : Bool, slotv s.mem W okO = if c then 1 else 0)
    (compare_ct fun s ⟨_, _, K⟩ => K.env.ebp)
    (fun s ⟨s₀, T, K⟩ => by
      obtain ⟨s₆, run₆, m₆, g₆, rd₆, wr₆⟩ := compare_ok L K.env
      have E₆ : Env C W SP s₆ := K.env.keep (g₆ _ (by decide) (by decide)) (g₆ _ (by decide) (by decide)) rd₆ wr₆
      have f₆ : Frame [⟨w64 W + BitVec.ofNat 64 okO, 4⟩] s.mem s₆.mem := by
        rw [m₆]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
      refine WP.of_runBlock ⟨s₆, run₆, ⟨s₀, T, K.step L hextD E₆ rd₆ wr₆ f₆ fun r hr => ?_⟩,
        decide (bytesAt s.mem (w64 W) 16 = bytesAt s.mem (w64 W + BitVec.ofNat 64 tOff) 16), ?_⟩
      · simp only [List.mem_singleton] at hr; subst hr
        exact .inl ⟨wS W, by simp, sub_wS (by decide) (by decide)⟩
      · rw [m₆, ← okVal_eq]; exact Mem.readW_writeW_self32 _ _ _) ?_
  refine CT.seq (J := fun s => s.gpr .ebp = W)
    (mask_ct L Tz.pre.n32 fun s ⟨⟨_, _, K⟩, _⟩ => ⟨K.env, K.slots.data, K.slots.len⟩)
    (fun s ⟨⟨s₀, T, K⟩, c, hc⟩ => WP.mono (mask_ok L K.env K.slots.data K.slots.len T.pre.n32
      (T.pre.data.buf.of_eq K.rd K.wr) (by rw [K.wr]; exact T.pre.data.wr) hc) fun _ ⟨E, _⟩ => E.ebp) ?_
  exact CT.taint [.ebp] (pin_ebp fun _ h => h) (by taint_decide)

end VG.Proof.AesSiv.X86

end

end

@[expose] public section

namespace VG.Proof.AesSiv.X86

open VG VG.X86 VG.Impl.AesSiv.X86
open VG.Proof.AesGcm.X86 (w64 ofNat_toNat32 argsR)

theorem filter_true' (l : List Region) : l.filter (fun _ => true) = l := List.filter_eq_self.mpr (by simp)

theorem filter_false' (l : List Region) : l.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)

theorem filterMap_some' {β : Type} (f : Region → β) (l : List Region) :
    l.filterMap (fun x => some (f x)) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem filterMap_none' {β : Type} (l : List Region) : l.filterMap (fun _ => (none : Option β)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem cov_mem {r : Region} {ts : List Region} (h : r ∈ ts) : Covers [r] ts := by
  intro a n ⟨x, hx, hc⟩
  simp only [List.mem_singleton] at hx; subst hx; exact ⟨x, h, hc⟩

theorem below_eq60 {SP : BitVec 32} (h : 60 ≤ SP.toNat) : below SP 60 = ⟨w64 SP - BitVec.ofNat 64 60, 60⟩ := by
  simp only [below, Region.mk.injEq, and_true]
  exact VG.X86.Taint.sub_setWidth h

/-- The entry's public values, from the shared contracts' precondition. -/
abbrev ETopS (s : State) : Prop :=
  ETop (arg s 0) (arg s 7) (s.gpr .esp) (arg s 2) (arg s 4) (arg s 6) (arg s 1).toNat (arg s 3).toNat
    (arg s 5).toNat (compA s.mem (arg s 2)) (compL s.mem (arg s 2)) s

set_option linter.unusedSimpArgs false in
/-- The precondition of `encrypt`'s shared contract with the working space:
the entry's invariant, and `siv` writable and apart from the data. -/
theorem encPre_of {s : State} (h : (Proof.AesSiv.encryptScratchContract X86.abi 60).pre s) :
    ETopS s ∧ Covers [⟨w64 (arg s 6), 16⟩] s.wr ∧
      (⟨w64 (arg s 6), 16⟩ : Region).Disjoint ⟨w64 (arg s 4), (arg s 5).toNat⟩ := by
  sig_pre [Proof.AesSiv.encryptScratchContract, Proof.AesSiv.encryptScratchSig, Spec.Siv.encryptPre, X86.abi,
    X86.argSlots, X86.argVal, X86.argBytes] at h
  sig_split h
  simp only [List.map_append, List.filter_append, List.filter_map, List.map_map, List.filterMap_append,
    List.filterMap_map, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, Function.comp_def,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, List.map_id', Sig.conj_cons,
    Sig.conj_append, Sig.conj_map, Bool.cond_false, Bool.cond_true, List.filterMap_cons, List.filterMap_nil,
    List.append_nil, Sig.conj, List.append_eq, filter_true', filter_false', filterMap_some', filterMap_none',
    List.filter_map] at *
  rename_i sp56 fa cd cT rc rd rT rw fc fd fT fw hrd hwr hc1 hc2 hc3
  obtain ⟨cW, ⟨-, cA⟩, dT, dW, dDesc, ⟨dL, dA⟩, tW, -, ⟨-, -⟩, wDesc, ⟨wL, wA⟩, ⟨-, descA⟩, -⟩ := hc1
  obtain ⟨retDesc, ⟨retL, retA⟩, sC, sD, sT, sW, sDesc, sL, sA⟩ := hc2
  obtain ⟨descFit, lFit⟩ := hc3
  have bE := below_eq60 sp56
  have inRd {r : Region} (hr : r ∈ s.rd) : r ∈ s.rd ++ s.wr := List.mem_append_left _ hr
  have inWr {r : Region} (hr : r ∈ s.wr) : r ∈ s.rd ++ s.wr := List.mem_append_right _ hr
  have mC : (⟨w64 (arg s 0), 512⟩ : Region) ∈ s.rd := by rw [hrd]; exact List.mem_cons_self
  have mA : (⟨w64 (arg s 2), 8 * (arg s 3).toNat⟩ : Region) ∈ s.rd := by
    rw [hrd, Nat.mul_comm]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have mD : (⟨w64 (arg s 4), (arg s 5).toNat⟩ : Region) ∈ s.wr := by rw [hwr]; exact List.mem_cons_self
  have mT : (⟨w64 (arg s 6), 16⟩ : Region) ∈ s.wr := by
    rw [hwr]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have mW : (⟨w64 (arg s 7), 2576⟩ : Region) ∈ s.wr := by
    rw [hwr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have mR : (⟨argAddr s 0, 32⟩ : Region) ∈ s.wr := by rw [hwr]; simp
  have L : Lay (arg s 0) (arg s 7) (s.gpr .esp) := ⟨fc, fw, sp56, cW, by rw [bE]; exact sC, by rw [bE]; exact sW⟩
  refine ⟨⟨⟨⟨L, h, ⟨cov_mem (inRd mA), by rw [Nat.mul_comm]; exact descFit,
      by rw [Nat.mul_comm]; exact wDesc.symm, by rw [bE, Nat.mul_comm]; exact sDesc⟩, fun i hi => ?_, BitVec.isLt _⟩,
    ⟨⟨cov_mem (inWr mD), fd, dW, by rw [bE]; exact sD⟩, cov_mem mD, cd⟩,
    ⟨cov_mem (inRd mC), cov_mem mW⟩, rfl, rfl, (ofNat_toNat32 _).symm, rfl, (ofNat_toNat32 _).symm, rfl,
    (ofNat_toNat32 _).symm, rfl, rfl, by rw [Proof.AesGcm.X86.argsR_eq]; exact cov_mem (inWr mR),
    by rw [Proof.AesGcm.X86.argsR_eq]; exact wA.symm, by rw [Proof.AesGcm.X86.argsR_eq]; exact dA.symm,
    by rw [bE, Proof.AesGcm.X86.argsR_eq]; exact sA, by omega_using [fa], rw, rd, rT, BitVec.isLt _, fT, cov_mem (inWr mT),
    tW, by rw [bE]; exact sT⟩, fun j hj => ⟨rfl, rfl⟩⟩, cov_mem mT, dT.symm⟩
  have hm := comp_mem s.mem (arg s 2) hi
  exact ⟨cov_mem (inRd (by rw [hrd]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))),
    by have := lFit _ hm; rwa [Proof.AesGcm.X86.toNat_w64] at this, (wL _ hm).symm, by rw [bE]; exact sL _ hm⟩

set_option linter.unusedSimpArgs false in
/-- The precondition of `decrypt`'s shared contract with the working space:
the entry's invariant. -/
theorem decPre_of {s : State} (h : (Proof.AesSiv.decryptScratchContract X86.abi 60).pre s) : ETopS s := by
  sig_pre [Proof.AesSiv.decryptScratchContract, Proof.AesSiv.decryptScratchSig, Spec.Siv.decryptPre, X86.abi,
    X86.argSlots, X86.argVal, X86.argBytes] at h
  sig_split h
  simp only [List.map_append, List.filter_append, List.filter_map, List.map_map, List.filterMap_append,
    List.filterMap_map, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, Function.comp_def,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, List.map_id', Sig.conj_cons,
    Sig.conj_append, Sig.conj_map, Bool.cond_false, Bool.cond_true, List.filterMap_cons, List.filterMap_nil,
    List.append_nil, Sig.conj, List.append_eq, filter_true', filter_false', filterMap_some', filterMap_none',
    List.filter_map] at *
  rename_i sp56 fa cd rc rd rT rw fc fd fT fw hrd hwr hc1 hc2 hc3
  obtain ⟨cW, ⟨-, cA⟩, -, dW, dDesc, ⟨dL, dA⟩, tW, ⟨-, -⟩, wDesc, ⟨wL, wA⟩, ⟨-, descA⟩, -⟩ := hc1
  obtain ⟨retDesc, ⟨retL, retA⟩, sC, sD, sT, sW, sDesc, sL, sA⟩ := hc2
  obtain ⟨descFit, lFit⟩ := hc3
  have bE := below_eq60 sp56
  have inRd {r : Region} (hr : r ∈ s.rd) : r ∈ s.rd ++ s.wr := List.mem_append_left _ hr
  have inWr {r : Region} (hr : r ∈ s.wr) : r ∈ s.rd ++ s.wr := List.mem_append_right _ hr
  have mC : (⟨w64 (arg s 0), 512⟩ : Region) ∈ s.rd := by rw [hrd]; exact List.mem_cons_self
  have mT : (⟨w64 (arg s 6), 16⟩ : Region) ∈ s.rd := by
    rw [hrd]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have mA : (⟨w64 (arg s 2), 8 * (arg s 3).toNat⟩ : Region) ∈ s.rd := by
    rw [hrd, Nat.mul_comm]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have mD : (⟨w64 (arg s 4), (arg s 5).toNat⟩ : Region) ∈ s.wr := by rw [hwr]; exact List.mem_cons_self
  have mW : (⟨w64 (arg s 7), 2576⟩ : Region) ∈ s.wr := by
    rw [hwr]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have mR : (⟨argAddr s 0, 32⟩ : Region) ∈ s.wr := by rw [hwr]; simp
  have L : Lay (arg s 0) (arg s 7) (s.gpr .esp) := ⟨fc, fw, sp56, cW, by rw [bE]; exact sC, by rw [bE]; exact sW⟩
  refine ⟨⟨⟨L, h, ⟨cov_mem (inRd mA), by rw [Nat.mul_comm]; exact descFit,
      by rw [Nat.mul_comm]; exact wDesc.symm, by rw [bE, Nat.mul_comm]; exact sDesc⟩, fun i hi => ?_, BitVec.isLt _⟩,
    ⟨⟨cov_mem (inWr mD), fd, dW, by rw [bE]; exact sD⟩, cov_mem mD, cd⟩,
    ⟨cov_mem (inRd mC), cov_mem mW⟩, rfl, rfl, (ofNat_toNat32 _).symm, rfl, (ofNat_toNat32 _).symm, rfl,
    (ofNat_toNat32 _).symm, rfl, rfl, by rw [Proof.AesGcm.X86.argsR_eq]; exact cov_mem (inWr mR),
    by rw [Proof.AesGcm.X86.argsR_eq]; exact wA.symm, by rw [Proof.AesGcm.X86.argsR_eq]; exact dA.symm,
    by rw [bE, Proof.AesGcm.X86.argsR_eq]; exact sA, by omega_using [fa], rw, rd, rT, BitVec.isLt _, fT, cov_mem (inRd mT),
    tW, by rw [bE]; exact sT⟩, fun j hj => ⟨rfl, rfl⟩⟩
  have hm := comp_mem s.mem (arg s 2) hi
  exact ⟨cov_mem (inRd (by rw [hrd]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hm)))),
    by have := lFit _ hm; rwa [Proof.AesGcm.X86.toNat_w64] at this, (wL _ hm).symm, by rw [bE]; exact sL _ hm⟩

/-- Descriptors whose bytes are the same in two memories list the same
components. -/
theorem comp_eq {m₁ m₂ : Mem} {A : BitVec 32} {N : Nat}
    (h : ∀ i < N * 8, m₁ (w64 A + BitVec.ofNat 64 i) = m₂ (w64 A + BitVec.ofNat 64 i)) {j : Nat} (hj : j < N) :
    compA m₂ A j = compA m₁ A j ∧ compL m₂ A j = compL m₁ A j := by
  have r {d : Nat} (hd : d + 4 ≤ N * 8) : m₂.readW (w64 A + BitVec.ofNat 64 d) 32 =
      m₁.readW (w64 A + BitVec.ofNat 64 d) 32 := by
    have e := Mem.read_congr (m := m₂) (m' := m₁) (a := w64 A + BitVec.ofNat 64 d) (n := 32 / 8)
      fun k hk => by rw [Offset.add_add]; exact (h _ (by omega_using [hd, hk])).symm
    simp only [Mem.readW, e]
  exact ⟨r (by omega_using [hj]), by simp only [compL]; rw [r (by omega_using [hj])]⟩

/-- What two runs of `encrypt` or `decrypt` agree on: the stack pointer, the
arguments and the descriptors. -/
def EncPub (s₁ s₂ : State) : Prop :=
  (s₁.gpr .esp = s₂.gpr .esp ∧ arg s₁ 0 = arg s₂ 0 ∧ arg s₁ 1 = arg s₂ 1 ∧ arg s₁ 2 = arg s₂ 2 ∧
    arg s₁ 3 = arg s₂ 3 ∧ arg s₁ 4 = arg s₂ 4 ∧ arg s₁ 5 = arg s₂ 5 ∧ arg s₁ 6 = arg s₂ 6 ∧ arg s₁ 7 = arg s₂ 7) ∧
  ∀ i < (arg s₁ 3).toNat * 8, s₁.mem (w64 (arg s₁ 2) + BitVec.ofNat 64 i) =
    s₂.mem (w64 (arg s₁ 2) + BitVec.ofNat 64 i)

/-- The second run's entry invariant, with the first run's public values. -/
theorem encPre_pub {X : BitVec 32 → State → Prop} {s₁ s₂ : State} (E : ETopS s₂) (hX : X (arg s₂ 6) s₂)
    (hq : EncPub s₁ s₂) :
    ETop (arg s₁ 0) (arg s₁ 7) (s₁.gpr .esp) (arg s₁ 2) (arg s₁ 4) (arg s₁ 6) (arg s₁ 1).toNat (arg s₁ 3).toNat
      (arg s₁ 5).toNat (compA s₁.mem (arg s₁ 2)) (compL s₁.mem (arg s₁ 2)) s₂ ∧ X (arg s₁ 6) s₂ := by
  obtain ⟨⟨q0, q1, q2, q3, q4, q5, q6, q7, q8⟩, hd⟩ := hq
  refine ⟨⟨?_, fun j hj => comp_eq hd hj⟩, by rw [q7]; exact hX⟩
  rw [q0, q1, q2, q3, q4, q5, q6, q7, q8]
  exact E.pre

/-- A state satisfying the precondition of `vg_aes_siv_encrypt` and
`vg_aes_siv_decrypt`: the key context at `0x1000`, 10 rounds, no associated
data (descriptors at `0x2000`), no data (at `0x3000`), `siv` at `0x5000` and
`work` at `0x4000`, as stack arguments at `0x8004`. -/
def encSat (rd wr : List Region) : State where
  gpr r := match r with | .esp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 0x8005 then 0x10 else if a = 0x8008 then 10 else if a = 0x800d then 0x20
    else if a = 0x8015 then 0x30 else if a = 0x801d then 0x50 else if a = 0x8021 then 0x40 else 0
  rd := rd
  wr := wr

theorem encSat_args (rd wr : List Region) : arg (encSat rd wr) 0 = 0x1000 ∧ arg (encSat rd wr) 1 = 10 ∧
    arg (encSat rd wr) 2 = 0x2000 ∧ arg (encSat rd wr) 3 = 0 ∧ arg (encSat rd wr) 4 = 0x3000 ∧
    arg (encSat rd wr) 5 = 0 ∧ arg (encSat rd wr) 6 = 0x5000 ∧ arg (encSat rd wr) 7 = 0x4000 ∧
    argAddr (encSat rd wr) 0 = 0x8004 := by
  have h : arg (encSat [] []) 0 = 0x1000 ∧ arg (encSat [] []) 1 = 10 ∧ arg (encSat [] []) 2 = 0x2000 ∧
      arg (encSat [] []) 3 = 0 ∧ arg (encSat [] []) 4 = 0x3000 ∧ arg (encSat [] []) 5 = 0 ∧
      arg (encSat [] []) 6 = 0x5000 ∧ arg (encSat [] []) 7 = 0x4000 ∧ argAddr (encSat [] []) 0 = 0x8004 := by
    decide
  exact h

theorem encSat_pre : ∃ s, (Proof.AesSiv.encryptScratchContract X86.abi 60).pre s := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, e⟩ := encSat_args [⟨0x1000, 512⟩, ⟨0x2000, 0⟩]
    [⟨0x3000, 0⟩, ⟨0x5000, 16⟩, ⟨0x4000, 2576⟩, ⟨0x8004, 32⟩]
  have esp : (encSat [⟨0x1000, 512⟩, ⟨0x2000, 0⟩]
    [⟨0x3000, 0⟩, ⟨0x5000, 16⟩, ⟨0x4000, 2576⟩, ⟨0x8004, 32⟩]).gpr .esp = 0x8000 := rfl
  sig_implies_sat [Proof.AesSiv.encryptScratchContract, Proof.AesSiv.encryptScratchSig, Spec.Siv.encryptPre,
    X86.abi, X86.argSlots, X86.argVal, X86.argBytes] [a0, a1, a2, a3, a4, a5, a6, a7, e, esp]
    using encSat [⟨0x1000, 512⟩, ⟨0x2000, 0⟩] [⟨0x3000, 0⟩, ⟨0x5000, 16⟩, ⟨0x4000, 2576⟩, ⟨0x8004, 32⟩]

theorem decSat_pre : ∃ s, (Proof.AesSiv.decryptScratchContract X86.abi 60).pre s := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, e⟩ := encSat_args [⟨0x1000, 512⟩, ⟨0x5000, 16⟩, ⟨0x2000, 0⟩]
    [⟨0x3000, 0⟩, ⟨0x4000, 2576⟩, ⟨0x8004, 32⟩]
  have esp : (encSat [⟨0x1000, 512⟩, ⟨0x5000, 16⟩, ⟨0x2000, 0⟩]
    [⟨0x3000, 0⟩, ⟨0x4000, 2576⟩, ⟨0x8004, 32⟩]).gpr .esp = 0x8000 := rfl
  sig_implies_sat [Proof.AesSiv.decryptScratchContract, Proof.AesSiv.decryptScratchSig, Spec.Siv.decryptPre,
    Spec.Siv.decryptLeak, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] [a0, a1, a2, a3, a4, a5, a6, a7, e, esp]
    using encSat [⟨0x1000, 512⟩, ⟨0x5000, 16⟩, ⟨0x2000, 0⟩] [⟨0x3000, 0⟩, ⟨0x4000, 2576⟩, ⟨0x8004, 32⟩]

theorem noEsp_of {c : Prog isa} (h : NoSp c) :
    c.allInstrs (fun i => !Taint.clobbers i .esp) = true := by
  rw [Code.allInstrs_eq]
  exact List.all_eq_true.mpr fun i hi => by simp [h i hi]

variable (v : Proof.Aes.X86.Ctr32Impl)

theorem encrypt_verified :
    Verified X86.target (encrypt v.callee v.suffix) (Proof.AesSiv.encryptScratchContract X86.abi 60) := by
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, encSat_pre⟩
  · obtain ⟨E, hTw, hTd⟩ := encPre_of hs
    obtain ⟨t, s', he, hq⟩ := encrypt_wp v E.pre hTw hTd
    refine ⟨t, s', he, hq.1, ?_⟩
    sig_post [Proof.AesSiv.encryptScratchContract, Proof.AesSiv.encryptScratchSig, Proof.AesSiv.encryptRoundsPost,
      X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    exact fun _ => hq.2
  · sig_pub [Proof.AesSiv.encryptScratchContract, Proof.AesSiv.encryptScratchSig, X86.abi, X86.argSlots,
      X86.argVal, X86.argBytes] at hp
    sig_split hp
    rename_i q0 q1 q2 q3 q4 q5 q6 q7 q8
    obtain ⟨E₁, W₁, -⟩ := encPre_of h₁
    obtain ⟨E₂, W₂, -⟩ := encPre_of h₂
    exact (encrypt_top_ct v s₁ E₁ _ _ _ _ _ _
      ⟨⟨E₁, W₁⟩, encPre_pub (X := fun T s => Covers [⟨w64 T, 16⟩] s.wr) E₂ W₂
        ⟨⟨q0, q1, q2, q3, q4, q5, q6, q7, q8⟩, hp⟩⟩ e₁ e₂).1

/-- The return value: the low word of `edx:eax`. -/
theorem setWidth_ret (a b : BitVec 32) : (a ++ b).setWidth 32 = b := BitVec.setWidth_append_eq_right

theorem decrypt_verified :
    Verified X86.target (decrypt v.callee v.suffix) (Proof.AesSiv.decryptScratchContract X86.abi 60) := by
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, decSat_pre⟩
  · obtain ⟨t, s', he, hq⟩ := decrypt_wp v (decPre_of hs).pre
    refine ⟨t, s', he, hq.1, ?_⟩
    sig_post [Proof.AesSiv.decryptScratchContract, Proof.AesSiv.decryptScratchSig, Proof.AesSiv.decryptRoundsPost,
      X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    rw [setWidth_ret]
    exact fun _ => hq.2
  · sig_pub [Proof.AesSiv.decryptScratchContract, Proof.AesSiv.decryptScratchSig, Spec.Siv.decryptLeak, X86.abi,
      X86.argSlots, X86.argVal, X86.argBytes] at hp
    sig_split hp
    rename_i q0 _ q1 q2 q3 q4 q5 q6 q7 q8
    exact (decrypt_top_ct v s₁ (decPre_of h₁) _ _ _ _ _ _
      ⟨decPre_of h₁, (encPre_pub (X := fun _ _ => True) (decPre_of h₂) trivial
        ⟨⟨q0, q1, q2, q3, q4, q5, q6, q7, q8⟩, hp⟩).1⟩ e₁ e₂).1

/-! ## The working space on the stack -/

theorem encrypt_noEsp : (encrypt v.callee v.suffix).allInstrs (fun i => !Taint.clobbers i .esp) = true := by
  simp only [encrypt, encS2v, sivEntry, Impl.AesGcm.X86.entry, start, s2vAds, cmacOf, cmacPre, updCall, finCall,
    Impl.CmacAes.Stream.X86.call6, finish, shortTail, copyN, shortMac, longTail, longMac, ctr, ctrWhole, ctrTail,
    ctrCall, sivOut, Code.allInstrs, noEsp_of (Proof.CmacAes.X86.update_nosp v),
    noEsp_of (Proof.CmacAes.X86.finalize_nosp v), noEsp_of v.nosp]
  decide +kernel

theorem decrypt_noEsp : (decrypt v.callee v.suffix).allInstrs (fun i => !Taint.clobbers i .esp) = true := by
  simp only [decrypt, encS2v, sivEntry, Impl.AesGcm.X86.entry, start, s2vAds, cmacOf, cmacPre, updCall, finCall,
    Impl.CmacAes.Stream.X86.call6, finish, shortTail, copyN, shortMac, longTail, longMac, ctr, ctrWhole, ctrTail,
    ctrCall, mask, sivIn, Code.allInstrs, noEsp_of (Proof.CmacAes.X86.update_nosp v),
    noEsp_of (Proof.CmacAes.X86.finalize_nosp v), noEsp_of v.nosp]
  decide +kernel

theorem encrypt_stackUse : stackUse (encrypt v.callee v.suffix) ≤ 60 := by
  have h := Proof.CmacAes.X86.update_stack v
  simp only [encrypt, encS2v, sivEntry, Impl.AesGcm.X86.entry, start, s2vAds, cmacOf, cmacPre, updCall, finCall,
    Impl.CmacAes.Stream.X86.call6, finish, shortTail, copyN, shortMac, longTail, longMac, ctr, ctrWhole, ctrTail,
    ctrCall, sivOut, stackUse, Proof.CmacAes.X86.finalize_stack v, v.stack]
  generalize stackUse (Impl.CmacAes.X86.update v.callee) = x at h ⊢
  revert x
  decide +kernel

theorem decrypt_stackUse : stackUse (decrypt v.callee v.suffix) ≤ 60 := by
  have h := Proof.CmacAes.X86.update_stack v
  simp only [decrypt, encS2v, sivEntry, Impl.AesGcm.X86.entry, start, s2vAds, cmacOf, cmacPre, updCall, finCall,
    Impl.CmacAes.Stream.X86.call6, finish, shortTail, copyN, shortMac, longTail, longMac, ctr, ctrWhole, ctrTail,
    ctrCall, mask, sivIn, stackUse, Proof.CmacAes.X86.finalize_stack v, v.stack]
  generalize stackUse (Impl.CmacAes.X86.update v.callee) = x at h ⊢
  revert x
  decide +kernel

theorem encFrameSat_pre : ∃ s, (Proof.AesSiv.encryptRoundsContract X86.abi 2672).pre s := by
  implies_sat [Proof.AesSiv.encryptRoundsContract, Spec.Siv.encryptSig, Spec.Siv.encryptPre, Proof.AesSiv.encryptRoundsPost,
    X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    [encSat, X86.arg, X86.argAddr, Mem.readW, Mem.read]
    using encSat [⟨0x1000, 512⟩, ⟨0x2000, 0⟩] [⟨0x3000, 0⟩, ⟨0x5000, 16⟩, ⟨0x8004, 28⟩]

theorem decFrameSat_pre : ∃ s, (Proof.AesSiv.decryptRoundsContract X86.abi 2672).pre s := by
  implies_sat [Proof.AesSiv.decryptRoundsContract, Spec.Siv.decryptSig, Spec.Siv.decryptPre, Proof.AesSiv.decryptRoundsPost,
    Spec.Siv.decryptLeak, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    [encSat, X86.arg, X86.argAddr, Mem.readW, Mem.read]
    using encSat [⟨0x1000, 512⟩, ⟨0x5000, 16⟩, ⟨0x2000, 0⟩] [⟨0x3000, 0⟩, ⟨0x8004, 28⟩]

/-- `encrypt` in a frame of 2612 bytes: the return address, the seven
argument slots, the working space's address and its 2576 bytes. -/
theorem encrypt_framed :
    Verified X86.target (Impl.StackScratch.X86.withStackScratch 2612 7 (encrypt v.callee v.suffix))
      (Proof.AesSiv.encryptRoundsContract X86.abi 2672) :=
  X86.Verified.stackScratchL (sig := Spec.Siv.encryptSig) (nm := "work") (e := .u64) (n := 322)
    (pre := Spec.Siv.encryptPre X86.abi.ptrBits) (post := Proof.AesSiv.encryptRoundsPost X86.abi.ptrBits)
    (wa := true) (stack := 60) (bytes := 2612) (encrypt_verified v) (by decide) (encrypt_noEsp v)
    (encrypt_stackUse v) (Proof.AesSiv.encryptPre_local _) (Proof.AesSiv.encryptPost_local _) (fun vs m m₁ m₂ r hl _ => Proof.AesSiv.encryptPostOut_local _ vs m m₁ m₂ r hl) encFrameSat_pre

/-- `decrypt` in a frame of 2612 bytes, as `encrypt`. -/
theorem decrypt_framed :
    Verified X86.target (Impl.StackScratch.X86.withStackScratch 2612 7 (decrypt v.callee v.suffix))
      (Proof.AesSiv.decryptRoundsContract X86.abi 2672) :=
  X86.Verified.stackScratchL (sig := Spec.Siv.decryptSig) (nm := "work") (e := .u64) (n := 322)
    (pre := Spec.Siv.decryptPre X86.abi.ptrBits) (post := Proof.AesSiv.decryptRoundsPost X86.abi.ptrBits)
    (wa := true) (stack := 60) (leak := some (Spec.Siv.decryptLeak X86.abi.ptrBits)) (bytes := 2612)
    (decrypt_verified v) (by decide) (decrypt_noEsp v) (decrypt_stackUse v) (Proof.AesSiv.decryptPre_local _)
    (Proof.AesSiv.decryptPost_local _) (fun vs m m₁ m₂ r hl _ => Proof.AesSiv.decryptPostOut_local _ vs m m₁ m₂ r hl) decFrameSat_pre (hleak := Proof.AesSiv.decryptLeak_local _)

/-! ## `vg_aes_siv_init` -/

/-- The regions of `initX86`: the key and the stack arguments read-only. -/
def initRd (s : State) : List Region := [⟨w64 (arg s 0), (arg s 1).toNat⟩, ⟨argAddr s 0, 16⟩]
def initWr (s : State) : List Region := [⟨w64 (arg s 2), 512⟩, ⟨w64 (arg s 3), 2560⟩]

theorem initPre_of {s : State} (h : (Proof.AesSiv.initScratchContract X86.abi 52).pre s) :
    initX86.pre (s.withRegions (initRd s) (initWr s)) ∧ s.rd = [⟨w64 (arg s 0), (arg s 1).toNat⟩] ∧
      s.wr = [⟨w64 (arg s 2), 512⟩, ⟨w64 (arg s 3), 2560⟩, ⟨argAddr s 0, 16⟩] := by
  sig_pre [Proof.AesSiv.initScratchContract, Proof.AesSiv.initScratchSig, Spec.Siv.initPre, X86.abi, X86.argSlots,
    X86.argVal, X86.argBytes] at h
  sig_split h
  rename_i sp48 fa hrd hwr kc ks ka cs ca sa rk rc rs ra stk stc sts sta fk fc fs
  exact ⟨⟨rfl, rfl, kc, ks, ka, cs, ca, sa, rk, rc, rs, ra, stk, stc, sts, sta, fk, fc, fs, sp48, (by omega_using [fa] : (s.gpr .esp).toNat + 20 ≤ 2 ^ 32), h⟩,
    hrd, hwr⟩

/-- A state satisfying `vg_aes_siv_init`'s precondition: a key of 32 bytes
at `0x1000`, the context at `0x2000` and the scratch buffer at `0x4000`, as
stack arguments at `0x8004`. -/
def initSat : State where
  gpr r := match r with | .esp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 0x8005 then 0x10 else if a = 0x8008 then 32 else if a = 0x800d then 0x20
    else if a = 0x8011 then 0x40 else 0
  rd := [⟨0x1000, 32⟩]
  wr := [⟨0x2000, 512⟩, ⟨0x4000, 2560⟩, ⟨0x8004, 16⟩]

theorem initSat_pre : ∃ s, (Proof.AesSiv.initScratchContract X86.abi 52).pre s := by
  have a0 : arg initSat 0 = 0x1000 := by decide
  have a1 : arg initSat 1 = 32 := by decide
  have a2 : arg initSat 2 = 0x2000 := by decide
  have a3 : arg initSat 3 = 0x4000 := by decide
  have e : argAddr initSat 0 = 0x8004 := by decide
  have esp : initSat.gpr .esp = 0x8000 := rfl
  sig_implies_sat [Proof.AesSiv.initScratchContract, Proof.AesSiv.initScratchSig, Spec.Siv.initPre,
    Spec.Siv.initPost, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] [a0, a1, a2, a3, e, esp] using initSat

theorem init_verified :
    Verified X86.target (initCore v.expand v.callee v.suffix) (Proof.AesSiv.initScratchContract X86.abi 52) := by
  refine X86.Verified.narrowTo (k := initX86)
    ⟨fun s hs => init_wp v hs, init_ct v, initSat_pre.elim fun s hs => ⟨_, (initPre_of hs).1⟩⟩
    initRd initWr (fun s hs => (initPre_of hs).1) (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs hq => ?_)
    (fun s₁ s₂ h₁ h₂ hp => ?_) initSat_pre
  · obtain ⟨-, hrd, hwr⟩ := initPre_of hs
    rw [hrd, hwr]
    exact Covers.of_mem fun r hr => by
      simp only [initRd, initWr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp
  · obtain ⟨-, -, hwr⟩ := initPre_of hs
    rw [hwr]
    exact Covers.of_mem fun r hr => by
      simp only [initWr, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp
  · sig_post [Proof.AesSiv.initScratchContract, Proof.AesSiv.initScratchSig, Spec.Siv.initPost, X86.abi,
      X86.argSlots, X86.argVal, X86.argBytes]
    exact hq
  · sig_pub [Proof.AesSiv.initScratchContract, Proof.AesSiv.initScratchSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes] at hp
    sig_split hp
    rename_i q0 q1 q2 q3
    refine ⟨q0, fun i hi => ?_⟩
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact q1
    · exact q2
    · exact q3
    · exact hp

theorem init_noEsp : (initCore v.expand v.callee v.suffix).allInstrs (fun i => !Taint.clobbers i .esp) = true := by
  simp only [initCore, Impl.CmacAes.Stream.X86.call4, Code.allInstrs, noEsp_of v.expandNosp,
    noEsp_of (Proof.CmacAes.X86.subkeys_nosp v)]
  decide +kernel

theorem init_stackUse : stackUse (initCore v.expand v.callee v.suffix) ≤ 52 := by
  simp only [initCore, Impl.CmacAes.Stream.X86.call4, stackUse, v.expandStack, Proof.CmacAes.X86.subkeys_stack v]
  decide +kernel

/-- A state satisfying `vg_aes_siv_init`'s precondition, without the
working space. -/
def initFrameSat : State := { initSat with rd := [⟨0x1000, 32⟩], wr := [⟨0x2000, 512⟩, ⟨0x8004, 12⟩] }

theorem initFrameSat_pre : ∃ s, (Spec.Siv.initContract X86.abi 2632).pre s := by
  implies_sat [Spec.Siv.initContract, Spec.Siv.initSig, Spec.Siv.initPre, Spec.Siv.initPost,
    X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    [initFrameSat, initSat, X86.arg, X86.argAddr, Mem.readW, Mem.read] using initFrameSat

/-- `initCore` in a frame of 2580 bytes: the return address, the three
argument slots and the 2560 bytes of working space. -/
theorem init_framed :
    Verified X86.target (Impl.StackScratch.X86.withStackScratch 2580 3 (initCore v.expand v.callee v.suffix))
      (Spec.Siv.initContract X86.abi 2632) :=
  X86.Verified.stackScratch (sig := Spec.Siv.initSig) (nm := "scratch") (e := .u64) (n := 320)
    (pre := Spec.Siv.initPre X86.abi.ptrBits) (post := Spec.Siv.initPost X86.abi.ptrBits)
    (wa := true) (stack := 52) (bytes := 2580) (init_verified v) (by decide) (init_noEsp v)
    (init_stackUse v) (Proof.AesSiv.initPre_local _) (Proof.AesSiv.initPost_local _) (fun vs m m₁ m₂ r hl _ => Proof.AesSiv.initPostOut_local _ vs m m₁ m₂ r hl) initFrameSat_pre

/-! ## The stack pointer -/

theorem init_spSafe : (initCore v.expand v.callee v.suffix).all (fun i => !isa.writesSp i) = true := by
  simp only [initCore, Impl.CmacAes.Stream.X86.call4, Code.all, v.expandSpSafe, Proof.CmacAes.X86.subkeys_spSafe v,
    Bool.and_true]
  decide +kernel

theorem encrypt_spSafe : (encrypt v.callee v.suffix).all (fun i => !isa.writesSp i) = true := by
  simp only [encrypt, encS2v, sivEntry, Impl.AesGcm.X86.entry, start, s2vAds, cmacOf, cmacPre, updCall, finCall,
    Impl.CmacAes.Stream.X86.call6, finish, shortTail, copyN, shortMac, longTail, longMac, ctr, ctrWhole, ctrTail,
    ctrCall, sivOut, Code.all, Proof.CmacAes.X86.update_spSafe v, Proof.CmacAes.X86.finalize_spSafe v, v.spSafe,
    Bool.and_true]
  decide +kernel

theorem decrypt_spSafe : (decrypt v.callee v.suffix).all (fun i => !isa.writesSp i) = true := by
  simp only [decrypt, encS2v, sivEntry, Impl.AesGcm.X86.entry, start, s2vAds, cmacOf, cmacPre, updCall, finCall,
    Impl.CmacAes.Stream.X86.call6, finish, shortTail, copyN, shortMac, longTail, longMac, ctr, ctrWhole, ctrTail,
    ctrCall, mask, sivIn, Code.all, Proof.CmacAes.X86.update_spSafe v, Proof.CmacAes.X86.finalize_spSafe v, v.spSafe,
    Bool.and_true]
  decide +kernel

end VG.Proof.AesSiv.X86
