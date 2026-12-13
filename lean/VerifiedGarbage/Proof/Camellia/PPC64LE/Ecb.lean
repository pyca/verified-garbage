module

public import VerifiedGarbage.Proof.Camellia.PPC64LE.Group
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# Camellia's table of subkeys on PPC64LE

What `vg_camellia_prepare_keys` runs (`Proof/Camellia/PPC64LE/ModeCore.lean`):
`prologue_ok` saves the callee-saved registers and sets the masks, and
`keys_wp` builds the table of subkeys for 18 or 24 rounds in the order
`dir` uses them.
-/

@[expose] public section

namespace VG.Proof.Camellia.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.StraightK VG.Impl.Camellia.PPC64LE
open VG.Impl.Aes.PPC64LE (q sb t0 t1 kp movR ldS stS)

/-- The specification's direction. -/
def specDir : Dir → Spec.Camellia.Direction
  | .encrypt => .encrypt
  | .decrypt => .decrypt

/-- The order of the subkeys in the table, for each direction. -/
def permOf (dir : Dir) : Nat → Nat → Nat := Proof.Camellia.dirPerm (specDir dir)

/-- The subkeys the loop bitslices, for `g` groups. -/
def cntOf : Dir → Nat → Nat
  | .encrypt, g => 8 * g + 2
  | .decrypt, g => 8 * g - 2

/-- How far `groupConsts` moves `r3`. -/
def r3Of : Dir → Nat → Nat
  | .encrypt, _ => 0
  | .decrypt, g => 64 * g

theorem groupConsts_ok (dir : Dir) {g : Nat} (hg : g = 3 ∨ g = 4) (s : State) :
    ∃ s', runBlock isa (groupConsts dir g) s = some s' ∧
      s'.gpr .r7 = s.gpr sb + BitVec.ofNat 64 (8 * keySlot + 512 * g) ∧
      s'.gpr t1 = BitVec.ofNat 64 (cntOf dir g) ∧ s'.gpr .r3 = s.gpr .r3 + BitVec.ofNat 64 (r3Of dir g) ∧
      (∀ r, r ≠ .r7 → r ≠ t1 → r ≠ .r3 → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
      s'.wr = s.wr := by
  obtain ⟨s₂, e₁₂, r7₂, o₁₂, m₂, rd₂, wr₂⟩ := addI_ok s .r7 sb (imm := 8 * keySlot + 512 * g)
    (by rw [keySlot_eq]; omega_using [hg])
  cases dir
  · obtain ⟨s₃, e₃, t₃, o₃, m₃, rd₃, wr₃⟩ := li_ok s₂ t1 (v := 8 * g + 2) (by omega_using [hg])
    refine ⟨s₃, by rw [groupConsts, runBlock_append', endAddr, e₁₂, Option.bind_some, e₃],
      by rw [o₃ _ (by decide), r7₂], t₃, by rw [o₃ _ (by decide), o₁₂ _ (by decide)]; simp [r3Of],
      fun r h1 h2 _ => by rw [o₃ r h2, o₁₂ r h1], by rw [m₃, m₂], by rw [rd₃, rd₂],
      by rw [wr₃, wr₂]⟩
  · obtain ⟨s₃, e₃, r₃, o₃, m₃, rd₃, wr₃⟩ := addI_ok s₂ .r3 .r3 (imm := 64 * g) (by omega_using [hg])
    obtain ⟨s₄, e₄, t₄, o₄, m₄, rd₄, wr₄⟩ := li_ok s₃ t1 (v := 8 * g - 2) (by omega_using [hg])
    refine ⟨s₄, by
      rw [groupConsts, runBlock_append', endAddr, e₁₂, Option.bind_some,
        show ([Instr.addi .r3 .r3 (64 * g), .li t1 (8 * g - 2)] : List Instr) =
          [.addi .r3 .r3 (64 * g)] ++ [.li t1 (8 * g - 2)] from rfl,
        runBlock_append', e₃, Option.bind_some, e₄],
      by rw [o₄ _ (by decide), o₃ _ (by decide), r7₂], t₄,
      by rw [o₄ _ (by decide), r₃, o₁₂ _ (by decide)]; rfl,
      fun r h1 h2 h3 => by rw [o₄ r h2, o₃ r h3, o₁₂ r h1], by rw [m₄, m₃, m₂], by rw [rd₄, rd₃, rd₂],
      by rw [wr₄, wr₃, wr₂]⟩

/-- `KeysPost` from the state after `groupConsts`, which wrote only `r7`, `t1` and `r3`. -/
theorem KeysPost.of_consts {s₀ s₁ s : State} {b sched : Addr} {g : Nat} {perm : Nat → Nat}
    (h : KeysPost s₁ b sched g perm s) (hm : s₁.mem = s₀.mem) (hrd : s₁.rd = s₀.rd) (hwr : s₁.wr = s₀.wr)
    (ho : ∀ r, r ≠ .r7 → r ≠ t1 → r ≠ .r3 → s₁.gpr r = s₀.gpr r) : KeysPost s₀ b sched g perm s :=
  ⟨h.pre, fun i hi => hm ▸ h.ent i hi, h.masks, hm ▸ h.frame,
    fun r h1 h2 h3 h4 => by rw [h.regs r h1 h2 h3 h4, ho r h4 (fun h => h1 (by subst h; decide)) h3],
    h.rd.trans hrd, h.wr.trans hwr⟩

theorem keys_wp (dir : Dir) {s₀ : State} {b sched : Addr} {g : Nat} (hg : g = 3 ∨ g = 4)
    (hz : isa.eval (.zero .d t0) s₀ = some (decide (g = 3)))
    (hk : KeyPre s₀ b sched) (hr3 : s₀.gpr .r3 = sched) (hm : MasksOk s₀) :
    WP isa (keys dir) s₀ fun s => KeysPost s₀ b sched g (permOf dir g) s ∧
      s.gpr .r7 = b + BitVec.ofNat 64 (8 * keySlot + 512 * g) := by
  unfold keys
  refine WP.seq (WP.mono (M := isa) (Q := fun s₁ =>
      s₁.gpr .r7 = s₀.gpr sb + BitVec.ofNat 64 (8 * keySlot + 512 * g) ∧
      s₁.gpr t1 = BitVec.ofNat 64 (cntOf dir g) ∧ s₁.gpr .r3 = s₀.gpr .r3 + BitVec.ofNat 64 (r3Of dir g) ∧
      (∀ r, r ≠ .r7 → r ≠ t1 → r ≠ .r3 → s₁.gpr r = s₀.gpr r) ∧ s₁.mem = s₀.mem ∧ s₁.rd = s₀.rd ∧
      s₁.wr = s₀.wr)
    (WP.ite (decide (g = 3)) hz (fun h => ?_) (fun h => ?_)) fun s₁ h₁ => ?_)
  · obtain rfl : g = 3 := by simpa using h
    obtain ⟨s', e', h'⟩ := groupConsts_ok dir hg s₀
    exact WP.of_runBlock ⟨s', e', h'⟩
  · obtain rfl : g = 4 := by simp at h; omega_using [hg, h]
    obtain ⟨s', e', h'⟩ := groupConsts_ok dir hg s₀
    exact WP.of_runBlock ⟨s', e', h'⟩
  obtain ⟨r7₁, t₁, r3₁, o₁, m₁, rd₁, wr₁⟩ := h₁
  have hk₁ : KeyPre s₁ b sched := hk.congr (o₁ _ (by decide) (by decide) (by decide)) rd₁ wr₁
  have hm₁ : MasksOk s₁ := fun kv hkv => by
    show s₁.mem.readW (wordAddr (s₁.gpr sb) kv.1) 64 = kv.2
    rw [m₁, o₁ _ (by decide) (by decide) (by decide)]; exact hm kv hkv
  have r7 : s₁.gpr .r7 = b + BitVec.ofNat 64 (8 * keySlot + 512 * g) := by rw [r7₁, hk.base]
  cases dir
  · exact WP.mono (encKeys_wp hg hk₁ (by rw [r3₁, hr3]; simp [r3Of]) t₁ hm₁) fun s ⟨h, h4⟩ =>
      ⟨h.of_consts m₁ rd₁ wr₁ o₁, h4.trans r7⟩
  · exact WP.mono (decKeys_wp hg hk₁ (by rw [r3₁, hr3]; simp only [r3Of]; congr 2; omega_using []) t₁ hm₁)
      fun s ⟨h, h4⟩ => ⟨h.of_consts m₁ rd₁ wr₁ o₁, h4.trans r7⟩

theorem sreg_ne (i : Nat) (hi : i < 18) : sreg i ≠ sb := by
  revert i; decide

theorem prologue_ok {s₀ : State} {a : Reg} {b : Addr} (hb : s₀.gpr a = b) (hw : (⟨b, 8 * slots⟩ : Region) ∈ s₀.wr) :
    ∃ s, runBlock isa (([movR sb a] : List Instr) ++ saveRegs ++ setSlots layerMasks ++
        ([.subi t0 .r4 18] : List Instr)) s₀ = some s ∧
      s.gpr sb = b ∧ (∀ r, r ≠ sb → r ≠ t0 → s.gpr r = s₀.gpr r) ∧
      Saved s₀ b s.mem ∧ MasksOk s ∧ s.gpr t0 = s₀.gpr .r4 - BitVec.ofNat 64 18 ∧
      Frame [⟨b, 8 * keySlot⟩, savedRegion b] s₀.mem s.mem ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr := by
  obtain ⟨s₁, e₁, r₁, o₁, m₁, rd₁, wr₁⟩ := movR_ok s₀ sb a
  have hb₁ : s₁.gpr sb = b := by rw [r₁, hb]
  obtain ⟨s₂, e₂, sv₂, g₂, rd₂, wr₂, f₂, -⟩ := save_ok (b := b) (by rw [wr₁]; exact hw) hb₁
  obtain ⟨s₃, e₃, v₃, g₃, rd₃, wr₃, f₃⟩ := setSlots_ok (b := b) (by rw [wr₂, wr₁]; exact hw) (by rw [g₂, hb₁])
  obtain ⟨s₄, e₄, t₄, o₄, m₄, rd₄, wr₄⟩ := subI_ok s₃ t0 .r4 (imm := 18) (by decide)
  have hfit : ∀ i < 18, savedSlot + i < 2 ^ 58 := fun i hi => by rw [savedSlot_eq]; omega_using [hi]
  refine ⟨s₄, by
    rw [runBlock_append', runBlock_append', runBlock_append', e₁, Option.bind_some, e₂, Option.bind_some,
      e₃, Option.bind_some, e₄],
    by rw [o₄ _ (by decide), g₃ _ (by decide), g₂, hb₁],
    fun r h1 h2 => by rw [o₄ r h2, g₃ r h2, g₂, o₁ r h1], fun i hi => ?_, fun kv hkv => ?_,
    by rw [t₄, g₃ _ (by decide), g₂, o₁ _ (by decide)], ?_,
    by rw [rd₄, rd₃, rd₂, rd₁], by rw [wr₄, wr₃, wr₂, wr₁]⟩
  · rw [m₄, ← o₁ _ (sreg_ne i hi), ← sv₂ i hi]
    refine f₃.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_singleton] at hr; subst hr
    exact VG.Offset.disjoint_base b (d := 8 * (savedSlot + i)) (by rw [keySlot_eq, savedSlot_eq]; omega_using [])
      (by rw [savedSlot_eq]; omega_using [hi])
  · show s₄.mem.readW (wordAddr (s₄.gpr sb) kv.1) 64 = kv.2
    rw [m₄, o₄ _ (by decide)]; exact v₃ kv hkv
  · rw [m₄, ← m₁]
    refine (f₂.mono fun r hr => ?_).trans (f₃.mono fun r hr => ?_) <;>
      (simp only [List.mem_singleton] at hr; subst hr; simp)

end VG.Proof.Camellia.PPC64LE
