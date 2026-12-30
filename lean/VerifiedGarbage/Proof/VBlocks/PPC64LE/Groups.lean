module

public import VerifiedGarbage.Proof.VBlocks.PPC64LE.Blocks
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset

/-!
# The blocks of several groups on PPC64LE

`loadGroups_run` and `storeGroups_run`: up to sixteen blocks of a buffer to
the groups' registers and back (`Impl/VBlocks/PPC64LE.lean`).
-/

@[expose] public section

namespace VG.Proof.VBlocks.PPC64LE

open VG VG.PPC64LE
open VG.Impl.VBlocks.PPC64LE

/-- The registers of the words of the first `n` groups. -/
def xs (n : Nat) : List VSR := (List.range n).flatMap gregs

theorem xs_succ (n : Nat) : xs (n + 1) = xs n ++ gregs n := by
  simp only [xs, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem gregs_sep : ∀ i < 4, ∀ j < 4, i = j ∨ ∀ x ∈ gregs i, x ∉ gregs j := by decide

theorem gregs_apart : ∀ j < 4, ∀ x ∈ gregs j, x ∉ bch ∧ x ∉ ctlRegs := by decide

theorem mem_gregs (j : Nat) : ∀ w < 4, xr (4 * j + w) ∈ gregs j := fun w hw => by
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl | rfl <;> simp [gregs]

theorem ctl_bch : ∀ x ∈ ctlRegs, x ∉ bch := by decide

/-- Block `k` of group `j` at `o` is in the region of the `n` groups. -/
theorem group_in {rs : List Region} {b : Addr} {o n j k : Nat} (h : (∀ i < 4 * n, InRegions rs (b + BitVec.ofNat 64 (o + 16 * i)) 16))
    (hj : j < n) (hk : k < 4) : InRegions rs (b + BitVec.ofNat 64 (blockOff o j k)) 16 := h (4 * j + k) (by omega)

theorem loadGroups_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) (o : Nat) (s : State) (h : Ctls s.readX) : ∀ n ≤ 4,
    o + 64 * n ≤ 2 ^ 15 → (∀ i < 4 * n, InRegions (s.rd ++ s.wr) (s.gpr base + BitVec.ofNat 64 (o + 16 * i)) 16) →
    ∃ t, runBlock isa (loadGroups base o n) s = some t ∧ Same [.r11] (xs n ++ bch) s t ∧ t.mem = s.mem ∧
      ∀ j < n, ∀ e < 4, ∀ w < 4, lane t.readX j e w =
        rev32 (s.mem.readW (s.gpr base + BitVec.ofNat 64 (blockOff o j e) + BitVec.ofNat 64 (4 * w)) 32) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => ⟨s, rfl, .refl _ _ s, rfl, fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    intro hn ho hr
    obtain ⟨a, ea, sa, ma, va⟩ := ih (by omega) (by omega) fun i hi => hr i (by omega)
    have r3 : a.gpr base = s.gpr base := sa.gpr _ (by simpa using hb.2)
    have ctl : ∀ x ∈ ctlRegs, x ∉ xs n ++ bch := fun x hx hm => by
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨j, hj, hm⟩ := List.mem_flatMap.mp hm
        exact (gregs_apart j (by have := List.mem_range.mp hj; omega) x hm).2 hx
      · exact ctl_bch x hx hm
    obtain ⟨b, eb, sb, mb, vb⟩ := loadGroup_run hb (blockOff o n) (j := n) (by omega) a (h.congr fun x hx => sa.vec x (ctl x hx))
      (fun k hk => by unfold blockOff; omega) (fun k hk => by
        rw [r3, sa.rd, sa.wr]; exact group_in hr (by omega) hk)
    refine ⟨b, ?_, (sa.imp (fun _ h => h) fun x hx => ?_).trans (sb.imp (fun _ h => h) fun x hx => ?_), mb.trans ma,
      fun j hj e he w hw => ?_⟩
    · rw [loadGroups, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact run_append ea eb
    · rw [xs_succ]; simp only [List.mem_append] at hx ⊢
      exact hx.elim (fun h => .inl (.inl h)) .inr
    · rw [xs_succ]; simp only [List.mem_append] at hx ⊢
      exact hx.elim (fun h => .inl (.inr h)) .inr
    · by_cases ej : j = n
      · subst ej; rw [vb e he w hw, ma, r3]
      · rw [lane, sb.vec _ fun hm => ?_]
        · exact va j (by omega) e he w hw
        · have hx := mem_gregs j w hw
          rcases List.mem_append.mp hm with hm | hm
          · exact (gregs_sep j (by omega) n (by omega)).resolve_left ej _ hx hm
          · exact (gregs_apart j (by omega) _ hx).1 hm

theorem storeBlocks_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) {o j : Nat} {s : State} (h : Ctls s.readX)
    (ho : o + 64 * j + 64 ≤ 2 ^ 15) (hw : ∀ k < 4, InRegions s.wr (s.gpr base + BitVec.ofNat 64 (blockOff o j k)) 16)
    {z : Nat → Nat → BitVec 32} (hz : Turned s.readX z) : ∀ n ≤ 4,
    ∃ t, runBlock isa ((List.range n).flatMap fun k => storeBlock base (blockOff o j k) k) s = some t ∧
      Same [.r11] [.v .v16] s t ∧ Frame [⟨s.gpr base + BitVec.ofNat 64 (o + 64 * j), 16 * n⟩] s.mem t.mem ∧
      ∀ k < n, ∀ i < 4, t.mem.readW (s.gpr base + BitVec.ofNat 64 (blockOff o j k) + BitVec.ofNat 64 (4 * i)) 32 = rev32 (z k i) := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨s, rfl, .refl _ _ s, .refl _ _, fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨a, ea, sa, fa, va⟩ := ih (by omega)
    have r3 : a.gpr base = s.gpr base := sa.gpr _ (by simpa using hb.2)
    have za : Turned a.readX z := fun e he i hi => by
      rw [sa.vec _ (by split <;> decide), sa.vec _ (by split <;> decide)]; exact hz e he i hi
    obtain ⟨b, eb, sb, fb, vb⟩ := storeBlock_run hb (off := blockOff o j n) (k := n) (by omega)
      (h.congr fun x hx => sa.vec x fun hm => by rw [List.mem_singleton.mp hm] at hx; exact absurd hx (by decide)) za
      (by unfold blockOff; omega) (by rw [r3, sa.wr]; exact hw n (by omega))
    rw [r3] at fb vb
    refine ⟨b, ?_, sa.trans sb, ?_, fun k hk i hi => ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact run_append ea eb
    · refine (fa.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩).trans (fb.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩)
      · rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by omega)
      · rw [List.mem_singleton.mp hr, blockOff]; exact VG.Offset.sub _ (by omega) (by omega)
    · by_cases e : k = n
      · subst e; exact vb i hi
      · rw [← va k (by omega) i hi]
        unfold blockOff at fb ⊢
        rw [VG.Offset.add_add]
        exact fb.readW (Region.contains_self _ _) (fun r hr => by
          rw [List.mem_singleton.mp hr]; exact VG.Offset.disjoint _ (by omega) (by omega) (by omega)) (by decide)

theorem storeGroups_run {base : Reg} (hb : base ≠ .r0 ∧ base ≠ .r11) (o : Nat) (w : Nat → Nat) (hw4 : ∀ i < 4, w i < 4) (s : State)
    (h : Ctls s.readX) : ∀ n ≤ 4,
    o + 64 * n ≤ 2 ^ 15 → (∀ i < 4 * n, InRegions s.wr (s.gpr base + BitVec.ofNat 64 (o + 16 * i)) 16) →
    ∃ t, runBlock isa (storeGroups base o w n) s = some t ∧ Same [.r11] bch s t ∧
      Frame [⟨s.gpr base + BitVec.ofNat 64 o, 64 * n⟩] s.mem t.mem ∧
      ∀ j < n, ∀ k < 4, ∀ i < 4,
        t.mem.readW (s.gpr base + BitVec.ofNat 64 (blockOff o j k) + BitVec.ofNat 64 (4 * i)) 32 =
          rev32 (lane s.readX j k (w i)) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => ⟨s, rfl, .refl _ _ s, .refl _ _, fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    intro hn ho hr
    obtain ⟨a, ea, sa, fa, va⟩ := ih (by omega) (by omega) fun i hi => hr i (by omega)
    have ca := h.congr fun x hx => sa.vec x (ctl_bch x hx)
    obtain ⟨b, eb, sb, mb, zb⟩ := (turnGroup_run ca (j := n) (by omega) (w := w) hw4).same
    have r3 : b.gpr base = s.gpr base := (sb.gpr _ List.not_mem_nil).trans (sa.gpr _ (by simpa using hb.2))
    obtain ⟨c, ec, sc, fc, vc⟩ := storeBlocks_run hb (o := o) (j := n) (ca.congr fun x hx => sb.vec x (ctl_bch x hx))
      (by omega) (fun k hk => by rw [r3, sb.wr, sa.wr]; exact group_in hr (by omega) hk) zb 4 (by decide)
    rw [r3, mb] at fc
    rw [r3] at vc
    refine ⟨c, ?_, sa.trans ((sb.imp nil_sub fun _ h => h).trans (sc.imp (fun _ h => h) (by decide))), ?_,
      fun j hj k hk i hi => ?_⟩
    · rw [storeGroups, List.range_succ (n := n), List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact run_append ea (run_append eb ec)
    · refine (fa.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩).trans (fc.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩)
      · rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by omega)
      · rw [List.mem_singleton.mp hr]; exact VG.Offset.sub _ (by omega) (by omega)
    · by_cases e : j = n
      · subst e
        rw [vc k hk i hi, lane, sa.vec _ (xr_bch _ (by have := hw4 i hi; omega)).1, lane]
      · rw [← va j (by omega) k hk i hi]
        unfold blockOff
        rw [VG.Offset.add_add]
        exact fc.readW (Region.contains_self _ _) (fun r hr => by
          rw [List.mem_singleton.mp hr]; exact VG.Offset.disjoint _ (by omega) (by omega) (by omega)) (by decide)

end VG.Proof.VBlocks.PPC64LE
