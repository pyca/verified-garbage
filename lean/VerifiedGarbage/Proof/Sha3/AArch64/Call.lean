module

public import VerifiedGarbage.Proof.Sha3.AArch64.Variant
public import VerifiedGarbage.Proof.Framework.AArch64.Spill
import VerifiedGarbage.Proof.Sha3.Stream
public import VerifiedGarbage.Proof.Framework.AArch64.Call
public import VerifiedGarbage.Proof.Framework.AArch64.FramedRun
public import VerifiedGarbage.Proof.Framework.AArch64.StackScratch
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Contract

@[expose] public section

section

/-!
# SHA-3 on AArch64: calling the permutation, and saving registers
-/

namespace VG.Proof.Sha3.AArch64

open VG VG.AArch64 VG.Impl.Sha3.AArch64
open VG.Spec.Sha3 (stateAt keccakF)

theorem preserved_x0_x1 : ∀ r ∈ preserved, r ≠ .x0 ∧ r ≠ .x1 := by decide

/-- `WP.callV`, for a callee with frames: its frames use at most `D` bytes
below the stack pointer, where memory may also change. -/
theorem callVD {name : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    {s : State} {rd wr : List Region} (hpre : k.pre (s.callEntry.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) {D : Nat}
    (hd : 16 * c.aarch64Depth ≤ D) (hD : D < 2 ^ 64) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → Frame (wr ++ [below s.sp D]) s.mem s'.mem →
      (∀ r ∈ preserved, r ≠ .x30 → s'.gpr r = s.gpr r) →
      (∀ r ∈ VG.AArch64.preservedV, (s'.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64) →
      k.post (s.callEntry.withRegions rd wr) (s'.withRegions rd wr) → Q s') :
    WP isa (.call name c) s Q := by
  obtain ⟨t, s₁, he, habi, hpost⟩ := hv _ hpre
  obtain ⟨hr, hwr, -⟩ := Exec.rdwr he
  have hf := Frame.below_mono (Exec.frameSp he (Nat.lt_of_le_of_lt hd hD)) hd hD
  simp only [State.withRegions_rd, State.withRegions_wr, State.withRegions_mem, State.withRegions_sp,
    State.callEntry_mem, State.callEntry_sp] at hr hwr hf
  have he' := Exec.widen he (rd := s.rd) (wr := s.wr) (by simpa using hc) (by simpa using hw)
  have e₀ : (s.callEntry.withRegions rd wr).withRegions s.rd s.wr = s.callEntry := rfl
  rw [e₀] at he'
  have h30 : s₁.gpr .x30 = s.callEntry.gpr .x30 := habi.1 .x30 (by simp [preserved])
  have hret : isa.ret s.callEntry (s₁.withRegions s.rd s.wr) = some (s₁.withRegions s.rd s.wr) := by
    simp only [isa, ret, State.withRegions_gpr, h30, ite_true]
  refine ⟨_, _, Exec.call (call_callEntry s) he' hret, hQ _ rfl rfl ?_ hf ?_ ?_ ?_⟩
  · simp only [State.withRegions_sp]; exact habi.2.1
  · intro r hr' h30'
    have hl : r ∉ linkRegs := preserved_not_link r hr' h30'
    simp only [State.withRegions_gpr]
    rw [habi.1 r hr', State.withRegions_gpr, State.callEntry_gpr s hl]
  · exact habi.2.2
  · have : (s₁.withRegions s.rd s.wr).withRegions rd wr = s₁ := by
      rw [State.withRegions_withRegions, ← hr, ← hwr]; rfl
    rw [this]; exact hpost


/-- `WP.callFV`, for a callee whose frames use at most `D` bytes below the
stack pointer. -/
theorem callFVle {name : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    {s : State} {rd wr : List Region} (hpre : k.pre (s.callEntry.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) {D : Nat} {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → Frame (wr ++ [below s.sp D]) s.mem s'.mem →
      (∀ r ∈ preserved, r ≠ .x30 → s'.gpr r = s.gpr r) →
      (∀ r ∈ VG.AArch64.preservedV, (s'.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64) →
      k.post (s.callEntry.withRegions rd wr) (s'.withRegions rd wr) → Q s')
    (hd : 16 * c.aarch64Depth ≤ D) (hD : D < 2 ^ 64 := by decide) :
    WP isa (.call name c) s Q :=
  callVD hv hpre hc hw hd hD hQ

/-- Inside a frame of 16 bytes, 48 of the 64 bytes below the stack pointer
are left for the permutation's. -/
theorem sp_inner {sp : Addr} (h : 64 ≤ sp.toNat) : 48 ≤ (sp - 16).toNat := by
  rw [BitVec.toNat_sub]
  show 48 ≤ (2 ^ 64 - 16 + sp.toNat) % 2 ^ 64
  omega

/-- Calling `vg_keccak_f1600` on the state at `x0`, with scratch space at
`x1`: the callee-saved registers other than `x30` are kept, and memory
changes only in the state, the scratch space and the 48 bytes below the
stack pointer, the callee's frames. -/
theorem call_ok (v : Permutation) {s : State} {st scr : Addr} (h0 : s.gpr .x0 = st) (h1 : s.gpr .x1 = scr)
    (d₁ : Region.Disjoint ⟨st, 200⟩ ⟨scr, 512⟩) (hsp : 48 ≤ s.sp.toNat)
    (k₁ : Region.Disjoint ⟨st, 200⟩ ⟨s.sp - 48, 48⟩) (k₂ : Region.Disjoint ⟨scr, 512⟩ ⟨s.sp - 48, 48⟩)
    (hw : Covers [⟨st, 200⟩, ⟨scr, 512⟩] s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      (∀ r ∈ preserved, r ≠ .x30 → s'.gpr r = s.gpr r) →
      (∀ r ∈ preservedV, (s'.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64) →
      Frame [⟨st, 200⟩, ⟨scr, 512⟩, ⟨s.sp - 48, 48⟩] s.mem s'.mem →
      stateAt s'.mem st = keccakF (stateAt s.mem st) → Q s') :
    WP isa (.call v.callee.name v.callee.code) s Q := by
  have c0 : s.callEntry.gpr .x0 = st := (State.callEntry_gpr _ (by decide)).trans h0
  have c1 : s.callEntry.gpr .x1 = scr := (State.callEntry_gpr _ (by decide)).trans h1
  refine callVD (k := Proof.Sha3.permuteAArch64) v.ok
    (rd := []) (wr := [⟨st, 200⟩, ⟨scr, 512⟩]) ?_ ?_ hw (D := 48) (by have := v.depth; omega) (by decide) ?_
  · simp only [Proof.Sha3.permuteAArch64, State.withRegions_gpr, State.withRegions_rd,
      State.withRegions_wr, State.withRegions_sp, State.callEntry_sp, c0, c1]
    exact ⟨trivial, trivial, d₁, hsp, k₁, k₂⟩
  · intro a n h
    obtain ⟨r, hr, hc⟩ := hw a n (by simpa using h)
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  · intro s' hrd hwr hsp' hf hcs hv hpost
    simp only [Proof.Sha3.permuteAArch64, State.withRegions_gpr, State.withRegions_mem, c0] at hpost
    exact hQ s' hrd hwr hsp' hcs hv hf (by rw [hpost]; rfl)

/-- `permuteAt`: calling `vg_keccak_f1600` on the state at `x19`, with
scratch space at `x20`. -/
theorem permuteAt_ok (v : Permutation) {s : State} {st scr : Addr} (h19 : s.gpr .x19 = st) (h20 : s.gpr .x20 = scr)
    (d₁ : Region.Disjoint ⟨st, 200⟩ ⟨scr, 512⟩) (hsp : 48 ≤ s.sp.toNat)
    (k₁ : Region.Disjoint ⟨st, 200⟩ ⟨s.sp - 48, 48⟩) (k₂ : Region.Disjoint ⟨scr, 512⟩ ⟨s.sp - 48, 48⟩)
    (hw : Covers [⟨st, 200⟩, ⟨scr, 512⟩] s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      (∀ r ∈ preserved, r ≠ .x30 → s'.gpr r = s.gpr r) →
      (∀ r ∈ preservedV, (s'.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64) →
      Frame [⟨st, 200⟩, ⟨scr, 512⟩, ⟨s.sp - 48, 48⟩] s.mem s'.mem →
      stateAt s'.mem st = keccakF (stateAt s.mem st) → Q s') :
    WP isa (Impl.Sha3.AArch64.Stream.permuteAtWith v.callee) s Q := by
  unfold Impl.Sha3.AArch64.Stream.permuteAtWith
  refine WP.seq (wp_mov fun s₁ u₁ => wp_mov fun s₂ u₂ => wp_nil ?_)
  have m₂ : s₂.mem = s.mem := by rw [u₂.mem, u₁.mem]
  refine call_ok v (st := st) (scr := scr) (by rw [u₂.other _ (by decide), u₁.gpr, h19])
    (by rw [u₂.gpr, u₁.other _ (by decide), h20]) d₁ (by rw [u₂.sp, u₁.sp]; exact hsp)
    (by rw [u₂.sp, u₁.sp]; exact k₁) (by rw [u₂.sp, u₁.sp]; exact k₂) (by rw [u₂.wr, u₁.wr]; exact hw)
    fun s' rd' wr' sp' cs' vc' f' e' => ?_
  refine hQ s' (by rw [rd', u₂.rd, u₁.rd]) (by rw [wr', u₂.wr, u₁.wr]) (by rw [sp', u₂.sp, u₁.sp])
    (fun r hr h30 => ?_) (fun r hr => by rw [vc' r hr, u₂.vec, u₁.vec]) (by rw [← m₂, show s.sp = s₂.sp by rw [u₂.sp, u₁.sp]]; exact f') (by rw [e', m₂])
  rw [cs' r hr h30, u₂.other _ (preserved_x0_x1 r hr).2, u₁.other _ (preserved_x0_x1 r hr).1]

/-! ## Saving the caller's registers -/


/-- The `k`th callee-saved register saved in the scratch space. -/
def sv (k : Nat) : Reg := (VG.Impl.Sha3.AArch64.Stream.saved.getD k (.x0, 0)).1

/-- Where it is saved. -/
abbrev slot (scr : Addr) (k : Nat) : Addr := scr + BitVec.ofNat 64 (512 + 8 * k)

/-- The registers `m` saves at `scr` are those of `g`. -/
def Saved (scr : Addr) (g : Reg → BitVec 64) (m : Mem) : Prop :=
  ∀ k < 6, m.readW (slot scr k) 64 = g (sv k)

/-- The saved registers lie in the scratch space, past the permutation's. -/
theorem slot_sub (scr : Addr) {k : Nat} (hk : k < 6) : Region.Sub ⟨slot scr k, 8⟩ ⟨scr, 640⟩ :=
  sub_offset (by omega_using [hk]) (by omega_using [hk])

theorem slot_scr (scr : Addr) {k : Nat} (hk : k < 6) :
    Region.Disjoint ⟨slot scr k, 8⟩ ⟨scr, 512⟩ := Offset.disjoint_base scr (by omega_using []) (by omega_using [hk])

theorem Saved.frame {scr : Addr} {g : Reg → BitVec 64} {m m' : Mem} (h : Saved scr g m) {rs : List Region}
    (hf : Frame rs m m') (hd : ∀ k < 6, ∀ r ∈ rs, Region.Disjoint ⟨slot scr k, 8⟩ r) : Saved scr g m' :=
  fun k hk => by
    rw [hf.readW (Region.contains_self _ _) (hd k hk) (by decide)]
    exact h k hk

/-- Writes to the state, to the permutation's scratch space and to the
stack `stk` keep the saved registers. -/
theorem Saved.permute {st scr : Addr} {stk : Region} {g : Reg → BitVec 64} {m m' : Mem} (h : Saved scr g m)
    (hd : Region.Disjoint ⟨st, 200⟩ ⟨scr, 640⟩) (hs : Region.Disjoint stk ⟨scr, 640⟩)
    (hf : Frame [⟨st, 200⟩, ⟨scr, 512⟩, stk] m m') :
    Saved scr g m' :=
  h.frame hf fun k hk r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hd.symm.sub_left (slot_sub scr hk)
    · exact slot_scr scr hk
    · exact hs.symm.sub_left (slot_sub scr hk)

theorem saved_mem : ∀ k < 6, (sv k, 512 + 8 * k) ∈ VG.Impl.Sha3.AArch64.Stream.saved := by decide

theorem saved_idx : ∀ p ∈ VG.Impl.Sha3.AArch64.Stream.saved, ∃ k < 6, p = (sv k, 512 + 8 * k) := by
  decide

theorem Saved.of_spill {scr : Addr} {g : Reg → BitVec 64} {m : Mem}
    (h : Spill.Saved scr g VG.Impl.Sha3.AArch64.Stream.saved m) : Saved scr g m :=
  fun k hk => h (sv k, 512 + 8 * k) (saved_mem k hk)

theorem Saved.spill {scr : Addr} {g : Reg → BitVec 64} {m : Mem} (h : Saved scr g m) :
    Spill.Saved scr g VG.Impl.Sha3.AArch64.Stream.saved m := fun p hp => by
  obtain ⟨k, hk, rfl⟩ := saved_idx p hp
  exact h k hk

/-- Saving `x19`–`x24` in the scratch space at `x5`. -/
theorem saves_ok {s₀ : State} (hin : ∀ k < 6, InRegions s₀.wr (slot (s₀.gpr .x5) k) 8) :
    WP isa (.block (VG.Impl.Sha3.AArch64.Stream.save .x5)) s₀ fun s =>
      s.gpr = s₀.gpr ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ s.sp = s₀.sp ∧
      Frame [⟨s₀.gpr .x5, 640⟩] s₀.mem s.mem ∧ s.v = s₀.v ∧ Saved (s₀.gpr .x5) s₀.gpr s.mem := by
  rw [← List.append_nil (VG.Impl.Sha3.AArch64.Stream.save .x5)]
  exact Spill.save_ok (b := .x5) (by decide) (fun p hp => by
      obtain ⟨k, hk, rfl⟩ := saved_idx p hp; exact hin k hk)
    (WP.block_nil ⟨rfl, rfl, rfl, rfl, Spill.saveMem_frame_base (by decide) (by decide) _ _ _, rfl,
      .of_spill (Spill.saveMem_saved (by decide) _ _ _)⟩)

/-- The order of the restores: `x20`, the base, last. -/
abbrev restored : List (Reg × Nat) :=
  [(.x19, 512), (.x21, 528), (.x22, 536), (.x23, 544), (.x24, 552), (.x20, 520)]

/-- Restoring `x19`–`x24` from the scratch space at `x20`. -/
theorem restores_ok {s₁ : State} {scr : Addr} (h20 : s₁.gpr .x20 = scr)
    (hin : ∀ k < 6, InRegions (s₁.rd ++ s₁.wr) (slot scr k) 8) {g : Reg → BitVec 64}
    (hsv : Saved scr g s₁.mem) :
    WP isa (.block VG.Impl.Sha3.AArch64.Stream.restore) s₁ fun s =>
      s.gpr .x0 = s₁.gpr .x0 ∧ s.sp = s₁.sp ∧ s.mem = s₁.mem ∧ s.rd = s₁.rd ∧ s.wr = s₁.wr ∧ s.v = s₁.v ∧
      (∀ r, (∀ k < 6, r ≠ sv k) → s.gpr r = s₁.gpr r) ∧ ∀ k < 6, s.gpr (sv k) = g (sv k) := by
  have e : VG.Impl.Sha3.AArch64.Stream.restore = Spill.restoreCode .x20 restored := by decide
  rw [e]
  refine WP.mono (Spill.restore_wp h20 (by decide) (by decide) (fun p hp => by
      obtain ⟨k, hk, rfl⟩ := saved_idx p (by revert p; decide); exact hin k hk)
    (hsv.spill.sub (by decide))) fun s h => ?_
  have h := h.perm (l' := VG.Impl.Sha3.AArch64.Stream.saved) (by decide) (by decide)
  refine ⟨h.other _ (by decide), h.sp, h.mem, h.rd, h.wr, h.v, fun r hr => h.other r fun hm => ?_,
    fun k hk => h.gpr (sv k, 512 + 8 * k) (saved_mem k hk)⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  obtain ⟨k, hk, rfl⟩ := saved_idx p hp
  exact hr k hk rfl

/-! ## The frame saving `x30` -/

/-- Registers that no instruction writes keep their values, as a postcondition. -/
theorem WP.gprs {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s Q) {rs : List Reg}
    (hc : ∀ r ∈ rs, ∀ i ∈ instrs c, clobbers i r = false)
    (hn : c.noCalls = true ∨ ∀ r ∈ rs, r ∉ linkRegs :=
      by first | exact .inr (by decide) | exact .inl (by decide +kernel)) :
    WP isa c s fun s' => Q s' ∧ ∀ r ∈ rs, s'.gpr r = s.gpr r := by
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, hq, fun r hr => Exec.gpr (hc r hr) he (hn.imp id fun h => h r hr)⟩

/-- The callee-saved registers our code never touches (but for `x30`, which
our calls change and the frame restores). -/
def untouched : List Reg := [.x25, .x26, .x27, .x28]

theorem untouched_ne_sv : ∀ r ∈ untouched, ∀ k < 6, r ≠ sv k := by decide

/-- A register of `untouched` is not `d`, for any `d` not in it (decided). -/
theorem ne_of_untouched {r : Reg} (h : r ∈ untouched) {d : Reg}
    (hd : d ∉ untouched := by decide) : r ≠ d :=
  fun e => hd (e ▸ h)

/-- A register of `untouched` is in any list that has them all (decided). -/
theorem mem_of_untouched {r : Reg} (h : r ∈ untouched) {l : List Reg}
    (hl : ∀ r ∈ untouched, r ∈ l := by decide) : r ∈ l :=
  hl r h

/-- The callee-saved registers but `x30` are saved or untouched. -/
theorem preserved_cases : ∀ r ∈ preserved, r ≠ .x30 → (∃ k < 6, sv k = r) ∨ r ∈ untouched := by
  decide

/-- The state code in the frame `linkFrame` runs from: `s`, with the stack pointer
at the frame, a frame pointer `p` and the memory `m`. -/
def entered (s : State) (p : BitVec 64) (m : Mem) : State :=
  { s with sp := s.sp - 16, gpr := fun r => if r = .x29 then p else s.gpr r, mem := m }

/-- The state `linkFrame` returns in, called from `s`, when its code ends in `u`. -/
structure Left (s u s' : State) : Prop where
  sp : s'.sp = s.sp
  v : s'.v = u.v
  gpr : ∀ r, r ≠ .x29 → r ≠ .x30 → s'.gpr r = u.gpr r
  link : s'.gpr .x30 = s.gpr .x30
  mem : Frame [⟨s.sp - 16, 16⟩] u.mem s'.mem

/-- `linkFrame fr c` establishes what `c` does in the frame. -/
theorem WP.linkFrame {fr : Impl.Frame.AArch64.Frames} {c : Prog isa} {s : State} {Q : State → Prop} (hsp : 16 ≤ s.sp.toNat)
    (hd : ∀ R ∈ s.rd ++ s.wr, Region.Disjoint ⟨s.sp - 16, 16⟩ R)
    (h : ∀ p m, Frame [⟨s.sp - 16, 16⟩] s.mem m → WP isa c (entered s p m) fun u => ∀ s', Left s u s' → Q s')
    (hn : 16 * c.aarch64Depth + 16 < 2 ^ 64) :
    WP isa (Impl.Sha3.AArch64.Stream.linkFrame fr c) s Q := by
  cases fr with
  | rust =>
    refine WP.framed hsp hd (WP.mono (h _ _ fun _ _ => rfl)
      fun u hu m f => hu _ ⟨rfl, rfl, fun r h₁ h₂ => ?_, rfl, f⟩)
    simp only [framedEnd, h₁, h₂, ite_false]
  | go =>
    have e : ∀ m, entered s (s.gpr .x29) m = { s with sp := s.sp - 16, mem := m } := fun m => by
      have : (fun r => if r = .x29 then s.gpr .x29 else s.gpr r) = s.gpr := funext fun r => by
        split
        · next h => rw [h]
        · rfl
      rw [entered, this]
    refine WP.saving hsp (fun R hR => hd R (List.mem_append_right _ hR))
      (WP.mono (e _ ▸ h _ _ fun x hx => ?_)
        fun u hu m k f => hu _ ⟨rfl, rfl, fun r _ h₂ => ?_, ?_, f⟩) hn
    · exact Mem.write_apply fun h => hx _ (List.mem_singleton_self _) (by simp only [Region.Contains]; omega_using [h])
    · simp only [State.write, h₂, ite_false]
    · simp [State.write]

/-- A callee-saved register is not the frame pointer. -/
theorem preserved_ne_fp : ∀ r ∈ preserved, r ≠ .x29 := by decide

/-- The callee-saved registers are kept in `linkFrame`, if its code keeps them but `x30`. -/
theorem Left.kept {s u s' : State} {p : BitVec 64} {m : Mem} (h : Left s u s')
    (hk : ∀ r ∈ preserved, r ≠ .x30 → u.gpr r = (entered s p m).gpr r) : ∀ r ∈ preserved, s'.gpr r = s.gpr r := by
  intro r hr
  by_cases h30 : r = .x30
  · rw [h30, h.link]
  · rw [h.gpr r (preserved_ne_fp r hr) h30, hk r hr h30]
    exact ite_eq_right (preserved_ne_fp r hr)

theorem bytesAt_congr {mem mem' : Mem} {p : Addr} {n : Nat}
    (h : ∀ i < n, mem' (p + BitVec.ofNat 64 i) = mem (p + BitVec.ofNat 64 i)) :
    Spec.Sha3.bytesAt mem' p n = Spec.Sha3.bytesAt mem p n := by
  simp only [Spec.Sha3.bytesAt]
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

end VG.Proof.Sha3.AArch64

end
