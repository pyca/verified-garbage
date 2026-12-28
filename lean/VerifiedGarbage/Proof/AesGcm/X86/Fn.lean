module
public import VerifiedGarbage.Proof.AesGcm.X86.CtrCall

import VerifiedGarbage.Proof.AesGcm.X86.Absorb
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Aes.X86.AesNi.Lit
import VerifiedGarbage.Proof.Aes.X86.VariantProof
import VerifiedGarbage.Proof.Framework.RegionsSub

/-!
# AES-GCM on x86: what every function does

Untrusted: everything here is checked by Lean. Each function takes `W`
from its stack arguments, saves our caller's `ebx, esi, edi` at
`W + 128` (`save_ok`; no instruction writes `ebp`), copies arguments to their slots in `W` (`keeps_ok`)
and in the end restores the registers (`exit_ok`); the pieces it runs in
between never write `W + 128` to `W + 240` (`keptR`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86

open VG VG.X86 VG.X86.RegUpd VG.Impl.AesGcm.X86 VG.WriteBytes
open VG.Spec.Aes (bytesAt)

variable {N : Nat}

/-- The address of the stack argument `i` on entry, with `esp = SP`. -/
abbrev argA (SP : BitVec 32) (i : Nat) : Addr := w64 (SP + BitVec.ofNat 32 (4 + 4 * i))

/-- The `n` stack arguments on entry. -/
abbrev argsR (SP : BitVec 32) (n : Nat) : Region := ⟨w64 (SP + BitVec.ofNat 32 4), 4 * n⟩

theorem argA_eq {SP : BitVec 32} {n i : Nat} (hi : i < n) (hf : SP.toNat + 4 + 4 * n ≤ 2 ^ 32) :
    argA SP i = w64 (SP + BitVec.ofNat 32 4) + BitVec.ofNat 64 (4 * i) := by
  rw [argA, ← add_ofNat_assoc32]
  exact w64_add (by rw [toNat_add32 (by omega_using [hi, hf])]; omega_using [hi, hf])

theorem argA_sub {SP : BitVec 32} {n i : Nat} (hi : i < n) (hf : SP.toNat + 4 + 4 * n ≤ 2 ^ 32) :
    Region.Sub ⟨argA SP i, 4⟩ (argsR SP n) := by
  rw [argA_eq hi hf]; exact Offset.sub_base _ (by omega_using [hi])

theorem argA_contains {SP : BitVec 32} {n i : Nat} (hi : i < n) (hf : SP.toNat + 4 + 4 * n ≤ 2 ^ 32) :
    (argsR SP n).Contains (argA SP i) 4 := by
  rw [argA_eq hi hf]; exact Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi, hf])

/-- Where `saveAt` puts our caller's registers. -/
def SavedAt (m : Mem) (W : BitVec 32) (s₀ : State) : Prop :=
  slotv m W 128 = s₀.gpr .ebx ∧ slotv m W 132 = s₀.gpr .esi ∧ slotv m W 136 = s₀.gpr .edi

/-- The saved registers' slots. -/
abbrev savedR (W : BitVec 32) : Region := ⟨w64 W + BitVec.ofNat 64 128, 16⟩

theorem SavedAt.frame {m m' : Mem} {W : BitVec 32} {s₀ : State} (h : SavedAt m W s₀) {rs : List Region}
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, (savedR W).Disjoint r) : SavedAt m' W s₀ := by
  have k : ∀ {o}, 128 ≤ o → o + 4 ≤ 144 → slotv m' W o = slotv m W o := fun h₁ h₂ =>
    slot_frame hf fun r hr => (hd r hr).sub_left (Offset.sub _ (by omega_using [h₁]) (by omega_using [h₂]))
  exact ⟨by rw [k (by decide) (by decide)]; exact h.1, by rw [k (by decide) (by decide)]; exact h.2.1,
    by rw [k (by decide) (by decide)]; exact h.2.2⟩

theorem SavedAt.frameK {m m' : Mem} {W : BitVec 32} {s₀ : State} (h : SavedAt m W s₀) {rs : List Region}
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, (keptR W).Disjoint r) : SavedAt m' W s₀ :=
  h.frame hf fun r hr => (hd r hr).sub_left (Offset.sub _ (by decide) (by decide))

/-- The registers saved, and `esi := W`. -/
theorem save_ok (s : State) {W : BitVec 32} (ha : s.gpr .eax = W) (hw : Covers [⟨w64 W, N⟩] s.wr)
    (fw : W.toNat + N ≤ 2 ^ 32) (hN : 768 ≤ N := by wbig) :
    ∃ s', runBlock isa saveAt s = some s' ∧ s'.gpr .esi = W ∧ (∀ r, r ≠ .esi → s'.gpr r = s.gpr r) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ SavedAt s'.mem W s ∧
      Frame [⟨w64 W + BitVec.ofNat 64 128, 16⟩] s.mem s'.mem := by
  have aW : ∀ {o}, o < 768 → w64 (W + BitVec.ofNat 32 o) = w64 W + BitVec.ofNat 64 o :=
    fun ho => w64_add (by omega_using [fw, ho, hN])
  have wIn : ∀ {o}, o + 4 ≤ 768 → InRegions s.wr (w64 W + BitVec.ofNat 64 o) 4 :=
    fun ho => in_off hw (Nat.le_trans ho hN) (by omega_using [fw])
  refine ⟨_, by xrun [saveAt, ha, aW, wIn], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · regs [ha]
  · intro r hr; simp only [gpr_setMem, gpr_setReg_of_ne _ _ hr]
  · simp only [rd_setMem, rd_setReg]
  · simp only [wr_setMem, wr_setReg]
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [slotv_eq]; mems [])
  · have c : ∀ d, 128 ≤ d → d + 4 ≤ 144 →
        (⟨w64 W + BitVec.ofNat 64 128, 16⟩ : Region).Contains (w64 W + BitVec.ofNat 64 d) 4 :=
      fun d h₁ h₂ => Offset.contains _ h₁ (by omega_using [h₂]) (by omega_using [])
    simp only [mem_setMem, gpr_setMem, mem_setReg]
    exact (((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (c 128 (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (c 132 (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (c 136 (by decide) (by decide))

/-- What the copies of stack arguments into `W` need. -/
structure KeepEnv (N : Nat) (W SP : BitVec 32) (n : Nat) (s : State) : Prop where
  esi : s.gpr .esi = W
  esp : s.gpr .esp = SP
  wW : Covers [⟨w64 W, N⟩] s.wr
  rA : Covers [argsR SP n] (s.rd ++ s.wr)
  aw : (argsR SP n).Disjoint ⟨w64 W, N⟩
  fa : SP.toNat + 4 + 4 * n ≤ 2 ^ 32
  fw : W.toNat + N ≤ 2 ^ 32
  big : 768 ≤ N

macro_rules | `(tactic| wbig) => `(tactic| exact KeepEnv.big (by assumption))
macro_rules | `(tactic| wlt) => `(tactic| exact lt_of_fw (KeepEnv.fw (by assumption)))

theorem KeepEnv.keep {W SP : BitVec 32} {n : Nat} {s s' : State} (h : KeepEnv N W SP n s)
    (hbp : s'.gpr .esi = s.gpr .esi) (hsp : s'.gpr .esp = s.gpr .esp) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) :
    KeepEnv N W SP n s' :=
  ⟨by rw [hbp, h.esi], by rw [hsp, h.esp], by rw [hwr]; exact h.wW, by rw [hrd, hwr]; exact h.rA, h.aw, h.fa, h.fw, h.big⟩

theorem KeepEnv.argIn {W SP : BitVec 32} {n : Nat} {s : State} (h : KeepEnv N W SP n s) {i : Nat} (hi : i < n) :
    InRegions (s.rd ++ s.wr) (argA SP i) 4 :=
  h.rA _ _ ⟨_, List.mem_singleton_self _, argA_contains hi h.fa⟩

/-- Read a single ABI word into a workspace slot. The input may be above a private frame. -/
theorem keep_readable {W SP : BitVec 32} {s : State} {i o : Nat}
    (esp : s.gpr .esp = SP) (ebp : s.gpr .esi = W) (fw : W.toNat + N ≤ 2^32)
    (hw : Covers [⟨w64 W,N⟩] s.wr) (rIn : InRegions (s.rd ++ s.wr) (argA SP i) 4)
    (ho : o + 4 ≤ N) :
    ∃ s', runBlock isa (keep i o) s = some s' ∧
      s'.mem = s.mem.writeW (w64 W + BitVec.ofNat 64 o) (s.mem.readW (argA SP i) 32) ∧
      (∀ r, r ≠ .eax → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  have aW : w64 (W + BitVec.ofNat 32 o) = w64 W + BitVec.ofNat 64 o := w64_add (by omega_using [ho, fw])
  have wIn : InRegions s.wr (w64 W + BitVec.ofNat 64 o) 4 := in_off hw ho (by omega_using [fw])
  refine ⟨_, by xrun [keep, esp, ebp, aW, wIn, rIn], ?_, ?_, ?_, ?_⟩
  · mems []
  · intro r hr; simp only [gpr_setMem, gpr_setReg_of_ne _ _ hr]
  all_goals rfl

/-- The slot of `p`'s copy. -/
abbrev keepR (W : BitVec 32) (p : Nat × Nat) : Region := ⟨w64 W + BitVec.ofNat 64 p.2, 4⟩

/-- The copies of the arguments `ps` (argument, offset): each slot holds its argument. -/
theorem keeps_at {W SP : BitVec 32} (index : Nat → Nat) {n : Nat} (ps : List (Nat × Nat))
    (hps : ∀ p ∈ ps, p.1 < n ∧ p.2 + 4 ≤ 768 ∧ p.2 % 4 = 0) (hnd : (ps.map (·.2)).Nodup)
    {s : State} (esp : s.gpr .esp = SP) (ebp : s.gpr .esi = W)
    (wW : Covers [⟨w64 W, N⟩] s.wr) (fw : W.toNat + N ≤ 2^32)
    (big : 768 ≤ N) (readable : ∀ i < n, InRegions (s.rd ++ s.wr) (argA SP (index i)) 4)
    (separate : ∀ i < n, (⟨argA SP (index i), 4⟩ : Region).Disjoint ⟨w64 W, N⟩) :
    ∃ s', runBlock isa (ps.flatMap fun p => keep (index p.1) p.2) s = some s' ∧
      (∀ p ∈ ps, slotv s'.mem W p.2 = s.mem.readW (argA SP (index p.1)) 32) ∧
      Frame (ps.map (keepR W)) s.mem s'.mem ∧
      (∀ r, r ≠ .eax → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  induction ps generalizing s with
  | nil => exact ⟨s, rfl, fun _ h => by simp at h, Frame.refl _ _, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    obtain ⟨hp1, hp2, hp4⟩ := hps p (List.mem_cons_self ..)
    obtain ⟨s₁, run₁, m₁, g₁, rd₁, wr₁⟩ := keep_readable esp ebp fw wW (readable p.1 hp1) (Nat.le_trans hp2 big)
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨s', run', sl, fr, g', rd', wr'⟩ :=
      ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) hnd'.2 ((g₁ _ (by decide)).trans esp) ((g₁ _ (by decide)).trans ebp)
        (wr₁ ▸ wW) (by simpa only [rd₁, wr₁] using readable)
    have writeFrame : Frame [keepR W p] s.mem s₁.mem := by
      rw [m₁]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
    have argS : ∀ q ∈ ps, s₁.mem.readW (argA SP (index q.1)) 32 = s.mem.readW (argA SP (index q.1)) 32 := fun q hq => by
      have := hps q (List.mem_cons_of_mem _ hq)
      exact writeFrame.readW (r := ⟨argA SP (index q.1), 4⟩) (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact (separate q.1 this.1).sub_right (Lay.wSub hp2 big)) (by decide)
    refine ⟨s', runBlock_app_of run₁ run', fun q hq => ?_, ?_, fun r hr => by rw [g' r hr, g₁ r hr],
      by rw [rd', rd₁], by rw [wr', wr₁]⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · rw [slotv_eq, fr.readW (r := keepR W q) (Region.contains_self _ _) (fun r hr => ?_) (by decide), m₁,
          Mem.readW_writeW_self32]
        simp only [List.mem_map] at hr
        obtain ⟨q', hq', rfl⟩ := hr
        have ne : q'.2 ≠ q.2 := fun e => hnd'.1 (List.mem_map.mpr ⟨q', hq', e⟩)
        have := hps q' (List.mem_cons_of_mem _ hq')
        exact Lay.w_w (by omega_using [hp4, ne, this]) (by omega_using [hp2]) (by omega_using [this])
      · rw [sl q hq, argS q hq]
    · exact (writeFrame.mono (by simp)).trans (fr.mono (fun r hr => List.mem_cons_of_mem _ hr))

/-- The copies of the arguments `ps` (argument, offset): each slot holds its argument. -/
theorem keeps_ok {W SP : BitVec 32} {n : Nat} (ps : List (Nat × Nat))
    (hps : ∀ p ∈ ps, p.1 < n ∧ p.2 + 4 ≤ 768 ∧ p.2 % 4 = 0) (hnd : (ps.map (·.2)).Nodup)
    {s : State} (h : KeepEnv N W SP n s) :
    ∃ s', runBlock isa (ps.flatMap fun p => keep p.1 p.2) s = some s' ∧
      (∀ p ∈ ps, slotv s'.mem W p.2 = s.mem.readW (argA SP p.1) 32) ∧
      Frame (ps.map (keepR W)) s.mem s'.mem ∧
      (∀ r, r ≠ .eax → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr :=
  keeps_at id ps hps hnd h.esp h.esi h.wW h.fw h.big (fun _ hi => h.argIn hi)
    (fun _ hi => h.aw.sub_left (argA_sub hi h.fa))

/-- The end of every function: our caller's registers restored, with `ebp`,
which no instruction writes, as it was. -/
theorem exit_ok {s s₀ : State} {W : BitVec 32} (hbp : s.gpr .esi = W) (hsp : s.gpr .esp = s₀.gpr .esp)
    (hr : Covers [⟨w64 W, N⟩] (s.rd ++ s.wr)) (fw : W.toNat + N ≤ 2 ^ 32) (hs : SavedAt s.mem W s₀)
    (hret : s.mem.readW (w64 (s₀.gpr .esp)) 32 = s₀.mem.readW (w64 (s₀.gpr .esp)) 32)
    (hN : 768 ≤ N := by wbig) :
    WP isa (.block restore) s fun s' => (s'.gpr .ebp = s₀.gpr .ebp → abiPreserved s₀ s') ∧ s'.mem = s.mem ∧
      s'.gpr .eax = s.gpr .eax ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  have aW : ∀ {o}, o < 768 → w64 (W + BitVec.ofNat 32 o) = w64 W + BitVec.ofNat 64 o :=
    fun ho => w64_add (by omega_using [fw, ho, hN])
  have rIn : ∀ {o}, o + 4 ≤ 768 → InRegions (s.rd ++ s.wr) (w64 W + BitVec.ofNat 64 o) 4 :=
    fun ho => in_off hr (Nat.le_trans ho hN) (by omega_using [fw])
  obtain ⟨e₁, e₂, e₃⟩ := hs
  simp only [slotv_eq] at e₁ e₂ e₃
  refine WP.of_runBlock ⟨_, by xrun [restore, hbp, aW, rIn], fun hfp => ⟨fun r hr => ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · regs [e₁]
    · regs [e₂]
    · regs [e₃]
    · exact hfp
    · regs [hsp]
  · simp only [mem_setReg]; exact hret
  · mems []
  · regs []
  · mems []
  · mems []

/-- After the entry's copies: what the rest of the entry block starts from. -/
structure Entered (N : Nat) (s : State) (W : BitVec 32) (nA : Nat) (ps : List (Nat × Nat)) (s₂ : State) : Prop where
  esi : s₂.gpr .esi = W
  esp : s₂.gpr .esp = s.gpr .esp
  ebx : s₂.gpr .ebx = s.gpr .ebx
  edi : s₂.gpr .edi = s.gpr .edi
  rd : s₂.rd = s.rd
  wr : s₂.wr = s.wr
  saved : SavedAt s₂.mem W s
  slots : ∀ p ∈ ps, slotv s₂.mem W p.2 = arg s p.1
  args : ∀ i < nA, s₂.mem.readW (argA (s.gpr .esp) i) 32 = arg s i
  frame : Frame [⟨w64 W + BitVec.ofNat 64 128, N - 128⟩] s.mem s₂.mem

/-- The entry: `W` from the stack argument `w`, the registers saved, the
arguments `ps` copied (the streaming state's address among them, to
`stP`), then `tail`. -/
theorem entry_ok {s : State} {w nA : Nat} (ps : List (Nat × Nat)) (tail : List Instr)
    {W : BitVec 32} (hw : w < nA)
    (hps : ∀ p ∈ ps, p.1 < nA ∧ 144 ≤ p.2 ∧ p.2 + 4 ≤ 768 ∧ p.2 % 4 = 0) (hnd : (ps.map (·.2)).Nodup)
    (hW : arg s w = W) (wW : Covers [⟨w64 W, N⟩] s.wr)
    (rA : Covers [argsR (s.gpr .esp) nA] (s.rd ++ s.wr)) (aw : (argsR (s.gpr .esp) nA).Disjoint ⟨w64 W, N⟩)
    (fa : (s.gpr .esp).toNat + 4 + 4 * nA ≤ 2 ^ 32) (fw : W.toNat + N ≤ 2 ^ 32)
    {Q : State → Prop} (ht : ∀ s₂, Entered N s W nA ps s₂ → ∃ s₃, runBlock isa tail s₂ = some s₃ ∧ Q s₃)
    (hN : 768 ≤ N := by wbig) :
    WP isa (entry w (ps.flatMap (fun p => keep p.1 p.2) ++ tail)) s Q := by
  generalize hSP : s.gpr .esp = SP at rA aw fa
  have argIn : ∀ {t : State}, t.rd = s.rd → t.wr = s.wr → ∀ {i}, i < nA → InRegions (t.rd ++ t.wr) (argA SP i) 4 :=
    fun hrd hwr _ hi => by rw [hrd, hwr]; exact rA _ _ ⟨_, List.mem_singleton_self _, argA_contains hi fa⟩
  have i₀ := argIn rfl rfl hw
  have aW : (argsR SP nA).Disjoint ⟨w64 W, N⟩ := aw
  refine WP.seq (WP.of_runBlock ⟨_, by xrun [hSP, i₀], ?_⟩)
  have hax : (s.setReg .eax (s.mem.readW (argA SP w) 32)).gpr .eax = W := by
    rw [gpr_setReg_self, ← hSP]; exact hW
  let s₀ := s.setReg .eax (s.mem.readW (argA SP w) 32)
  try rewrite [show s.setReg .eax (s.mem.readW (argA SP w) 32) = s₀ from rfl] at *
  have hs₀ : s₀ = s.setReg .eax (s.mem.readW (argA SP w) 32) := rfl
  obtain ⟨s₁, run₁, bp₁, g₁, rd₁, wr₁, sv₁, f₁⟩ := save_ok s₀ hax (by rw [hs₀]; exact wW) fw
  have sp₁ : s₁.gpr .esp = SP := by rw [g₁ _ (by decide), hs₀, gpr_setReg_of_ne _ _ (by decide), hSP]
  have f₁' : Frame [⟨w64 W + BitVec.ofNat 64 128, 16⟩] s.mem s₁.mem := f₁
  have hA₁ : ∀ i < nA, s₁.mem.readW (argA SP i) 32 = arg s i := fun i hi => by
    rw [f₁'.readW (r := ⟨argA SP i, 4⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (aW.sub_left (argA_sub hi fa)).sub_right (Lay.wSub (by decide))) (by decide)]
    rw [arg, argAddr, hSP]
  have ke : KeepEnv N W SP nA s₁ := ⟨bp₁, sp₁, by rw [wr₁]; exact wW, by rw [rd₁, wr₁]; exact rA, aW, fa, fw, hN⟩
  obtain ⟨s₃, run₃, sl₃, f₃, g₃, rd₃, wr₃⟩ := keeps_ok ps (fun p hp => ⟨(hps p hp).1, (hps p hp).2.2⟩) hnd ke
  -- The arguments are apart from `W`, so the stores keep them.
  have argW : ∀ {i}, i < nA → ∀ r ∈ [(⟨w64 W + BitVec.ofNat 64 128, N - 128⟩ : Region)],
      (⟨argA SP i, 4⟩ : Region).Disjoint r := fun hi r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact (aW.sub_left (argA_sub hi fa)).sub_right Lay.loSub
  have f₃' : Frame [⟨w64 W + BitVec.ofNat 64 128, N - 128⟩] s.mem s₃.mem := by
    refine (f₁'.sub fun r hr => ?_).trans (f₃.sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Lay.loIn (by decide) (by decide)⟩
    · simp only [List.mem_map] at hr
      obtain ⟨p, hp, rfl⟩ := hr
      have := hps p hp
      exact ⟨_, List.mem_singleton_self _, Lay.loIn (by omega_using [this]) (by omega_using [this])⟩
  have hargs : ∀ i < nA, s₃.mem.readW (argA SP i) 32 = arg s i := fun i hi =>
    (f₃'.readW (r := ⟨argA SP i, 4⟩) (Region.contains_self _ _) (argW hi) (by decide)).trans (by
      rw [arg, argAddr, hSP])
  have hsv : SavedAt s₃.mem W s := by
    have := sv₁.frame f₃ fun r hr => by
      simp only [List.mem_map] at hr
      obtain ⟨p, hp, rfl⟩ := hr
      have := hps p hp
      exact Lay.w_w (.inl (by omega_using [this])) (by decide) (by omega_using [this])
    obtain ⟨a, b, c⟩ := this
    refine ⟨a.trans ?_, b.trans ?_, c.trans ?_⟩ <;>
      simp only [hs₀, gpr_setReg_of_ne _ _ (by decide : Reg.ebx ≠ .eax), gpr_setReg_of_ne _ _ (by decide : Reg.esi ≠ .eax),
        gpr_setReg_of_ne _ _ (by decide : Reg.edi ≠ .eax)]
  obtain ⟨s₄, run₄, q⟩ := ht s₃ ⟨by rw [g₃ _ (by decide), bp₁],
    by rw [g₃ _ (by decide), sp₁, hSP],
    by rw [g₃ _ (by decide), g₁ _ (by decide), hs₀, gpr_setReg_of_ne _ _ (by decide)],
    by rw [g₃ _ (by decide), g₁ _ (by decide), hs₀, gpr_setReg_of_ne _ _ (by decide)],
    by rw [rd₃, rd₁]; rfl, by rw [wr₃, wr₁]; rfl, hsv,
    fun p hp => by rw [sl₃ p hp]; exact hA₁ p.1 (hps p hp).1, by rw [hSP]; exact hargs, f₃'⟩
  exact WP.of_runBlock ⟨s₄, runBlock_app_of run₁ (runBlock_app_of run₃ run₄), q⟩


/-! ## `ebp`

No instruction of the functions, or of the ones they call (`Ctr32Impl.fp`,
`GhashImpl.fp`), writes `ebp`, so each returns with its caller's. -/

section
variable (vg : GcmImpl)

theorem ctr_fp : vg.ctr.callee.code.all (fun i => !Taint.clobbers i .ebp) = true := vg.ctr.fp
theorem expand_fp : vg.ctr.expand.code.all (fun i => !Taint.clobbers i .ebp) = true := vg.ctr.expandFp
theorem gh_fp : vg.gh.fn.code.all (fun i => !Taint.clobbers i .ebp) = true := vg.gh.fp

theorem init_fp : noFp (init vg.callees) = true := by
  simp only [noFp, absorb, absorbHead, absorbWhole, crypt, cryptTail, cryptWhole, ctrCall, finTag, firstFlush, flush, ghCall, ghash1, init, j0, j0hash, keyCall, lens, oneAad, oneCrypt, oneTag, streamAad, streamDecrypt, streamEncrypt, streamFinish, streamInit, streamVerify, tag, textAbsorb, tagOut, «open», openBody, «seal», Code.all, GcmImpl.callees, ctr_fp vg, expand_fp vg, gh_fp vg,
    Bool.true_and, Bool.and_true]
  decide +kernel

theorem streamInit_fp : noFp (streamInit vg.callees) = true := by
  simp only [noFp, absorb, absorbHead, absorbWhole, crypt, cryptTail, cryptWhole, ctrCall, finTag, firstFlush, flush, ghCall, ghash1, init, j0, j0hash, keyCall, lens, oneAad, oneCrypt, oneTag, streamAad, streamDecrypt, streamEncrypt, streamFinish, streamInit, streamVerify, tag, textAbsorb, tagOut, «open», openBody, «seal», Code.all, GcmImpl.callees, ctr_fp vg, expand_fp vg, gh_fp vg,
    Bool.true_and, Bool.and_true]
  decide +kernel

theorem streamAad_fp : noFp (streamAad vg.callees) = true := by
  simp only [noFp, absorb, absorbHead, absorbWhole, crypt, cryptTail, cryptWhole, ctrCall, finTag, firstFlush, flush, ghCall, ghash1, init, j0, j0hash, keyCall, lens, oneAad, oneCrypt, oneTag, streamAad, streamDecrypt, streamEncrypt, streamFinish, streamInit, streamVerify, tag, textAbsorb, tagOut, «open», openBody, «seal», Code.all, GcmImpl.callees, ctr_fp vg, expand_fp vg, gh_fp vg,
    Bool.true_and, Bool.and_true]
  decide +kernel

theorem streamEncrypt_fp : noFp (streamEncrypt vg.callees) = true := by
  simp only [noFp, absorb, absorbHead, absorbWhole, crypt, cryptTail, cryptWhole, ctrCall, finTag, firstFlush, flush, ghCall, ghash1, init, j0, j0hash, keyCall, lens, oneAad, oneCrypt, oneTag, streamAad, streamDecrypt, streamEncrypt, streamFinish, streamInit, streamVerify, tag, textAbsorb, tagOut, «open», openBody, «seal», Code.all, GcmImpl.callees, ctr_fp vg, expand_fp vg, gh_fp vg,
    Bool.true_and, Bool.and_true]
  decide +kernel

theorem streamDecrypt_fp : noFp (streamDecrypt vg.callees) = true := by
  simp only [noFp, absorb, absorbHead, absorbWhole, crypt, cryptTail, cryptWhole, ctrCall, finTag, firstFlush, flush, ghCall, ghash1, init, j0, j0hash, keyCall, lens, oneAad, oneCrypt, oneTag, streamAad, streamDecrypt, streamEncrypt, streamFinish, streamInit, streamVerify, tag, textAbsorb, tagOut, «open», openBody, «seal», Code.all, GcmImpl.callees, ctr_fp vg, expand_fp vg, gh_fp vg,
    Bool.true_and, Bool.and_true]
  decide +kernel

theorem streamFinish_fp : noFp (streamFinish vg.callees) = true := by
  simp only [noFp, absorb, absorbHead, absorbWhole, crypt, cryptTail, cryptWhole, ctrCall, finTag, firstFlush, flush, ghCall, ghash1, init, j0, j0hash, keyCall, lens, oneAad, oneCrypt, oneTag, streamAad, streamDecrypt, streamEncrypt, streamFinish, streamInit, streamVerify, tag, textAbsorb, tagOut, «open», openBody, «seal», Code.all, GcmImpl.callees, ctr_fp vg, expand_fp vg, gh_fp vg,
    Bool.true_and, Bool.and_true]
  decide +kernel

theorem streamVerify_fp : noFp (streamVerify vg.callees) = true := by
  simp only [noFp, absorb, absorbHead, absorbWhole, crypt, cryptTail, cryptWhole, ctrCall, finTag, firstFlush, flush, ghCall, ghash1, init, j0, j0hash, keyCall, lens, oneAad, oneCrypt, oneTag, streamAad, streamDecrypt, streamEncrypt, streamFinish, streamInit, streamVerify, tag, textAbsorb, tagOut, «open», openBody, «seal», Code.all, GcmImpl.callees, ctr_fp vg, expand_fp vg, gh_fp vg,
    Bool.true_and, Bool.and_true]
  decide +kernel

theorem open_fp : noFp («open» vg.callees) = true := by
  simp only [noFp, absorb, absorbHead, absorbWhole, crypt, cryptTail, cryptWhole, ctrCall, finTag, firstFlush, flush, ghCall, ghash1, init, j0, j0hash, keyCall, lens, oneAad, oneCrypt, oneTag, streamAad, streamDecrypt, streamEncrypt, streamFinish, streamInit, streamVerify, tag, textAbsorb, tagOut, «open», openBody, «seal», Code.all, GcmImpl.callees, ctr_fp vg, expand_fp vg, gh_fp vg,
    Bool.true_and, Bool.and_true]
  decide +kernel

end

end VG.Proof.AesGcm.X86
