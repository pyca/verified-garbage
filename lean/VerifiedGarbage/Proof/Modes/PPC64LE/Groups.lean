module
-- separate module: Triple DES's modes alone use it, and the other ciphers' only `Wide.lean`

public import VerifiedGarbage.Proof.Modes.PPC64LE.Wide
import VerifiedGarbage.Proof.Modes.StepsChained
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms

/-!
# Block cipher modes on PPC64LE, groups of any number of blocks

`Core.seqGroupsWith` (`Impl/Modes/PPC64LE/Wide.lean`) on a core with blocks
of 8 bytes.

`pass_wp`: a pass over a group's `g` blocks takes each doubleword of the data
and of the buffer, and the chaining value, by the function `φ` of its code
(`BlkOk`), one block after the other (`Words`). For the codes of `Blk` those
doublewords are, byte for byte, what the operations of the mode
`Mode.widen g` leave (`cbcPre_words` and its like), so that a group is a step
that computes `group 8 g F` (`group_wp`), as in `loopWide_wp`.

`groups_ok`: the groups, then `rest` on the blocks left (`StepsOk`), each
group by `group_start` and `groups_rest`. `cbcDecGroupsWith_wp` and
`cfbDecGroupsWith_wp` have the conclusions of `cbcDecWideWith_wp` and
`cfbDecWideWith_wp`.
-/

@[expose] public section

namespace VG.Proof.Modes.PPC64LE

open VG VG.PPC64LE VG.Impl.Modes VG.Impl.Modes.PPC64LE
open VG.Spec.Aes (bytesAt)

variable {c : Core}

/-! ## A block -/

/-- What a pass does to a block: from the doublewords of the data and of the
buffer and the chaining value, the new ones. -/
abbrev BlkFn := BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 × BitVec 64 × BitVec 64

/-- The code `blk` does `φ` to the block at `r4` and `r6`, with the chaining
value in `r7`. -/
def BlkOk (blk : List Instr) (φ : BlkFn) : Prop :=
  ∀ {s : State} {D E : Addr} {is : List Instr} {Q : State → Prop}, s.gpr .r4 = D → s.gpr .r6 = E →
    InRegions s.wr D 8 → InRegions s.wr E 8 → Region.Disjoint ⟨D, 8⟩ ⟨E, 8⟩ →
    (∀ s', s'.mem.readW D 64 = (φ (s.mem.readW D 64) (s.mem.readW E 64) (s.gpr .r7)).1 →
      s'.mem.readW E 64 = (φ (s.mem.readW D 64) (s.mem.readW E 64) (s.gpr .r7)).2.1 →
      s'.gpr .r7 = (φ (s.mem.readW D 64) (s.mem.readW E 64) (s.gpr .r7)).2.2 →
      (∀ r, r ≠ .r7 → r ≠ .r8 → r ≠ .r10 → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr →
      Frame [⟨D, 8⟩, ⟨E, 8⟩] s.mem s'.mem → WP isa (.block is) s' Q) →
    WP isa (.block (blk ++ is)) s Q

theorem inRd {s : State} {a : Addr} (h : InRegions s.wr a 8) : InRegions (s.rd ++ s.wr) a 8 := by
  obtain ⟨r, hr, hc⟩ := h
  exact ⟨r, List.mem_append_right _ hr, hc⟩

theorem frame_at (m : Mem) (a : Addr) (v : BitVec 64) : Frame [⟨a, 8⟩] m (m.writeW a v) :=
  (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)

theorem readW_other {m : Mem} {a b : Addr} (v : BitVec 64) (h : Region.Disjoint ⟨a, 8⟩ ⟨b, 8⟩) :
    (m.writeW b v).readW a 64 = m.readW a 64 :=
  (frame_at m b v).readW (r := ⟨a, 8⟩) (Region.contains_self _ _)
    (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact h) (by decide)

theorem frame_fst {m : Mem} {a b : Addr} (v : BitVec 64) : Frame [⟨a, 8⟩, ⟨b, 8⟩] m (m.writeW a v) :=
  (frame_at m a v).mono fun _ hr => by obtain rfl := List.mem_singleton.mp hr; exact List.mem_cons_self

theorem frame_snd {m : Mem} {a b : Addr} (v : BitVec 64) : Frame [⟨a, 8⟩, ⟨b, 8⟩] m (m.writeW b v) :=
  (frame_at m b v).mono fun _ hr => by
    obtain rfl := List.mem_singleton.mp hr; exact List.mem_cons_of_mem _ List.mem_cons_self

def cbcPreFn : BlkFn := fun d _ p => (d, d, p)
def cbcPostFn : BlkFn := fun d b p => (b ^^^ p, b, d)
def cfbPreFn : BlkFn := fun d _ p => (d, p, d)
def cfbPostFn : BlkFn := fun d b p => (d ^^^ b, b, p)

theorem add_zero64 (x : Addr) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

theorem cbcPre_ok : BlkOk Blk.cbcPre cbcPreFn := by
  intro s D E is Q hD hE wD wE dis k
  refine wp_ld (a := D) (by decide) (by decide) (by rw [hD, add_zero64]) (inRd wD) fun s₁ u₁ => ?_
  refine wp_std (a := E) (by decide) (by decide) (by rw [u₁.other _ (by decide), hE, add_zero64])
    (by rw [u₁.wr]; exact wE) fun s₂ u₂ => ?_
  have m₂ : s₂.mem = s.mem.writeW E (s.mem.readW D 64) := by rw [u₂.mem, u₁.gpr, u₁.mem]
  exact k s₂ (by rw [m₂]; exact readW_other _ dis) (by rw [m₂]; exact Mem.readW_writeW_self64 _ _ _)
    (by rw [u₂.gpr, u₁.other _ (by decide)]; rfl) (fun r _ h8 _ => by rw [u₂.gpr, u₁.other r h8])
    (by rw [u₂.rd, u₁.rd]) (by rw [u₂.wr, u₁.wr]) (by rw [m₂]; exact frame_snd _)

theorem cbcPost_ok : BlkOk Blk.cbcPost cbcPostFn := by
  intro s D E is Q hD hE wD wE dis k
  refine wp_ld (a := E) (by decide) (by decide) (by rw [hE, add_zero64]) (inRd wE) fun s₁ u₁ => ?_
  refine wp_xor fun s₂ u₂ => ?_
  refine wp_ld (a := D) (by decide) (by decide)
    (by rw [u₂.other _ (by decide), u₁.other _ (by decide), hD, add_zero64])
    (by rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact inRd wD) fun s₃ u₃ => ?_
  refine wp_std (a := D) (by decide) (by decide)
    (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hD, add_zero64])
    (by rw [u₃.wr, u₂.wr, u₁.wr]; exact wD) fun s₄ u₄ => ?_
  have m₄ : s₄.mem = s.mem.writeW D (s.mem.readW E 64 ^^^ s.gpr .r7) := by
    rw [u₄.mem, u₃.other _ (by decide), u₂.gpr, u₁.gpr, u₁.other _ (by decide), u₃.mem, u₂.mem, u₁.mem]
  exact k s₄ (by rw [m₄]; exact Mem.readW_writeW_self64 _ _ _) (by rw [m₄]; exact readW_other _ dis.symm)
    (by rw [u₄.gpr, u₃.gpr, u₂.mem, u₁.mem]; rfl)
    (fun r h7 h8 _ => by rw [u₄.gpr, u₃.other r h7, u₂.other r h8, u₁.other r h8])
    (by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd]) (by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr]) (by rw [m₄]; exact frame_fst _)

theorem cfbPre_ok : BlkOk Blk.cfbPre cfbPreFn := by
  intro s D E is Q hD hE wD wE dis k
  refine wp_std (a := E) (by decide) (by decide) (by rw [hE, add_zero64]) wE fun s₁ u₁ => ?_
  refine wp_ld (a := D) (by decide) (by decide) (by rw [u₁.gpr, hD, add_zero64])
    (by rw [u₁.rd, u₁.wr]; exact inRd wD) fun s₂ u₂ => ?_
  have m₂ : s₂.mem = s.mem.writeW E (s.gpr .r7) := by rw [u₂.mem, u₁.mem]
  exact k s₂ (by rw [m₂]; exact readW_other _ dis) (by rw [m₂]; exact Mem.readW_writeW_self64 _ _ _)
    (by rw [u₂.gpr, u₁.mem]; exact readW_other _ dis) (fun r h7 _ _ => by rw [u₂.other r h7, u₁.gpr])
    (by rw [u₂.rd, u₁.rd]) (by rw [u₂.wr, u₁.wr]) (by rw [m₂]; exact frame_snd _)

theorem cfbPost_ok : BlkOk Blk.cfbPost cfbPostFn := by
  intro s D E is Q hD hE wD wE dis k
  refine wp_ld (a := D) (by decide) (by decide) (by rw [hD, add_zero64]) (inRd wD) fun s₁ u₁ => ?_
  refine wp_ld (a := E) (by decide) (by decide) (by rw [u₁.other _ (by decide), hE, add_zero64])
    (by rw [u₁.rd, u₁.wr]; exact inRd wE) fun s₂ u₂ => ?_
  refine wp_xor fun s₃ u₃ => ?_
  refine wp_std (a := D) (by decide) (by decide)
    (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hD, add_zero64])
    (by rw [u₃.wr, u₂.wr, u₁.wr]; exact wD) fun s₄ u₄ => ?_
  have m₄ : s₄.mem = s.mem.writeW D (s.mem.readW D 64 ^^^ s.mem.readW E 64) := by
    rw [u₄.mem, u₃.gpr, u₂.gpr, u₂.other _ (by decide), u₁.gpr, u₃.mem, u₂.mem, u₁.mem]
  exact k s₄ (by rw [m₄]; exact Mem.readW_writeW_self64 _ _ _) (by rw [m₄]; exact readW_other _ dis.symm)
    (by rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]; rfl)
    (fun r _ h8 h10 => by rw [u₄.gpr, u₃.other r h8, u₂.other r h10, u₁.other r h8])
    (by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd]) (by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr]) (by rw [m₄]; exact frame_fst _)

/-! ## The blocks of a group -/

/-- The chaining value before block `t` of the data `d` and the buffer `b`. -/
def chain (φ : BlkFn) (d b : Nat → BitVec 64) (p : BitVec 64) : Nat → BitVec 64
  | 0 => p
  | t + 1 => (φ (d t) (b t) (chain φ d b p t)).2.2

/-- Doubleword `t` at `p`. -/
abbrev dw (m : Mem) (p : Addr) (t : Nat) : BitVec 64 := m.readW (p + BitVec.ofNat 64 (8 * t)) 64

/-- After `j` of the `g` blocks at `D` and `E` from `s₁`. -/
structure BlksInv (φ : BlkFn) (s₁ : State) (D E : Addr) (g j : Nat) (s : State) : Prop where
  r4 : s.gpr .r4 = D + BitVec.ofNat 64 (8 * j)
  r6 : s.gpr .r6 = E + BitVec.ofNat 64 (8 * j)
  r7 : s.gpr .r7 = chain φ (dw s₁.mem D) (dw s₁.mem E) (s₁.gpr .r7) j
  r9 : s.gpr .r9 = BitVec.ofNat 64 (g - j)
  other : ∀ r, r ≠ .r4 → r ≠ .r6 → r ≠ .r7 → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → s.gpr r = s₁.gpr r
  rd : s.rd = s₁.rd
  wr : s.wr = s₁.wr
  dat : ∀ t < g, dw s.mem D t = if t < j then
    (φ (dw s₁.mem D t) (dw s₁.mem E t) (chain φ (dw s₁.mem D) (dw s₁.mem E) (s₁.gpr .r7) t)).1 else dw s₁.mem D t
  buf : ∀ t < g, dw s.mem E t = if t < j then
    (φ (dw s₁.mem D t) (dw s₁.mem E t) (chain φ (dw s₁.mem D) (dw s₁.mem E) (s₁.gpr .r7) t)).2.1 else dw s₁.mem E t
  frame : Frame [⟨D, 8 * g⟩, ⟨E, 8 * g⟩] s₁.mem s.mem

/-- The loop over a group's blocks. -/
theorem blks_wp {blk : List Instr} {φ : BlkFn} (hblk : BlkOk blk φ) {s₁ : State} {D E : Addr} {g : Nat}
    (hg : 0 < g) (hg32 : 8 * g < 2 ^ 32) (h4 : s₁.gpr .r4 = D) (h6 : s₁.gpr .r6 = E)
    (h9 : s₁.gpr .r9 = BitVec.ofNat 64 g)
    (wD : ∀ t < g, InRegions s₁.wr (D + BitVec.ofNat 64 (8 * t)) 8)
    (wE : ∀ t < g, InRegions s₁.wr (E + BitVec.ofNat 64 (8 * t)) 8)
    (dis : Region.Disjoint ⟨D, 8 * g⟩ ⟨E, 8 * g⟩) :
    WP isa (.loop (.block (blk ++ ([.addi .r4 .r4 8, .addi .r6 .r6 8, .subi .r9 .r9 1] : List Instr))) (.nonzero .d .r9)) s₁
      (BlksInv φ s₁ D E g g) := by
  have h0 : BlksInv φ s₁ D E g 0 s₁ :=
    ⟨by rw [h4, Nat.mul_zero, add_zero64], by rw [h6, Nat.mul_zero, add_zero64], rfl, by rw [h9, Nat.sub_zero],
      fun _ _ _ _ _ _ _ => rfl, rfl, rfl, fun _ _ => (ite_eq_right (Nat.not_lt_zero _)).symm,
      fun _ _ => (ite_eq_right (Nat.not_lt_zero _)).symm, Frame.refl _ _⟩
  refine WP.loop (M := isa) (fun (m : Nat) (t : State) => ∃ j, m = g - j ∧ j < g ∧ BlksInv φ s₁ D E g j t)
    ?_ g s₁ ⟨0, by omega_using [], hg, h0⟩
  rintro _ s ⟨j, rfl, hj, h⟩
  have sub (p : Addr) {t : Nat} (ht : t < g) : Region.Sub ⟨p + BitVec.ofNat 64 (8 * t), 8⟩ ⟨p, 8 * g⟩ :=
    VG.Offset.sub_base _ (by omega_using [ht])
  have dDE {t u : Nat} (ht : t < g) (hu : u < g) :
      Region.Disjoint ⟨D + BitVec.ofNat 64 (8 * t), 8⟩ ⟨E + BitVec.ofNat 64 (8 * u), 8⟩ :=
    (dis.sub_left (sub D ht)).sub_right (sub E hu)
  have dne (p : Addr) {t : Nat} (ht : t < g) (hne : t ≠ j) :
      Region.Disjoint ⟨p + BitVec.ofNat 64 (8 * t), 8⟩ ⟨p + BitVec.ofNat 64 (8 * j), 8⟩ :=
    VG.Offset.disjoint p (by omega_using [hne]) (by omega_using [ht, hg32]) (by omega_using [hj, hg32])
  refine hblk h.r4 h.r6 (by rw [h.wr]; exact wD j hj) (by rw [h.wr]; exact wE j hj) (dDE hj hj)
    fun s₂ d₂ b₂ p₂ g₂ rd₂ wr₂ f₂ => ?_
  refine wp_addi (by decide) (by decide) fun s₃ u₃ => wp_addi (by decide) (by decide) fun s₄ u₄ =>
    wp_subi (by decide) (by decide) fun s₅ u₅ => wp_nil ?_
  have m₅ : s₅.mem = s₂.mem := by rw [u₅.mem, u₄.mem, u₃.mem]
  have ed : dw s.mem D j = dw s₁.mem D j := by rw [h.dat j hj, ite_eq_right (Nat.lt_irrefl _)]
  have eb : dw s.mem E j = dw s₁.mem E j := by rw [h.buf j hj, ite_eq_right (Nat.lt_irrefl _)]
  rw [show s.mem.readW (D + BitVec.ofNat 64 (8 * j)) 64 = _ from ed,
    show s.mem.readW (E + BitVec.ofNat 64 (8 * j)) 64 = _ from eb, h.r7] at d₂ b₂ p₂
  have h' : BlksInv φ s₁ D E g (j + 1) s₅ := by
    refine ⟨?_, ?_, ?_, ?_, fun r h4 h6 h7 h8 h9 h10 => ?_, by rw [u₅.rd, u₄.rd, u₃.rd, rd₂, h.rd],
      by rw [u₅.wr, u₄.wr, u₃.wr, wr₂, h.wr], fun t ht => ?_, fun t ht => ?_, ?_⟩
    · rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, g₂ _ (by decide) (by decide) (by decide), h.r4,
        VG.Offset.add_add, Nat.mul_succ]
    · rw [u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), g₂ _ (by decide) (by decide) (by decide), h.r6,
        VG.Offset.add_add, Nat.mul_succ]
    · rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), p₂]; rfl
    · rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), g₂ _ (by decide) (by decide) (by decide), h.r9,
        ofNat_pred64 (by omega_using [hj]), Nat.sub_sub]
    · rw [u₅.other r h9, u₄.other r h6, u₃.other r h4, g₂ r h7 h8 h10, h.other r h4 h6 h7 h8 h9 h10]
    · rw [m₅]
      by_cases e : t = j
      · subst e; rw [ite_eq_left (Nat.lt_succ_self _)]; exact d₂
      · have e₂ : dw s₂.mem D t = dw s.mem D t := f₂.readW (Region.contains_self _ _) (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact dne D ht e
          · exact dDE ht hj) (by decide)
        rw [e₂, h.dat t ht]
        by_cases hl : t < j
        · rw [ite_eq_left hl, ite_eq_left (Nat.lt_succ_of_lt hl)]
        · rw [ite_eq_right hl, ite_eq_right (by omega_using [hl, e])]
    · rw [m₅]
      by_cases e : t = j
      · subst e; rw [ite_eq_left (Nat.lt_succ_self _)]; exact b₂
      · have e₂ : dw s₂.mem E t = dw s.mem E t := f₂.readW (Region.contains_self _ _) (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact (dDE hj ht).symm
          · exact dne E ht e) (by decide)
        rw [e₂, h.buf t ht]
        by_cases hl : t < j
        · rw [ite_eq_left hl, ite_eq_left (Nat.lt_succ_of_lt hl)]
        · rw [ite_eq_right hl, ite_eq_right (by omega_using [hl, e])]
    · rw [m₅]
      refine h.frame.trans (f₂.sub fun r hr => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, List.mem_cons_self, sub D hj⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, sub E hj⟩
  have e := eval_nonzero_ofNat' s₅ .r9 (k := g - (j + 1)) (by omega_using [hg32]) h'.r9
  by_cases he : j + 1 = g
  · left; exact ⟨by rw [e]; simp [he], he ▸ h'⟩
  · right
    exact ⟨by rw [e]; simp; omega_using [hj, he], g - (j + 1), by omega_using [hj], j + 1, rfl, by omega_using [hj, he], h'⟩

/-! ## A pass -/

/-- What a pass over the `g` blocks of the areas at `A` does to memory. -/
structure Words (φ : BlkFn) (A : Loc → Addr) (g : Nat) (m m' : Mem) : Prop where
  dat : ∀ t < g, dw m' (A .dat) t = (φ (dw m (A .dat) t) (dw m (A .buf) t)
    (chain φ (dw m (A .dat)) (dw m (A .buf)) (dw m (A .chn) 0) t)).1
  buf : ∀ t < g, dw m' (A .buf) t = (φ (dw m (A .dat) t) (dw m (A .buf) t)
    (chain φ (dw m (A .dat)) (dw m (A .buf)) (dw m (A .chn) 0) t)).2.1
  chn : dw m' (A .chn) 0 = chain φ (dw m (A .dat)) (dw m (A .buf)) (dw m (A .chn) 0) g

theorem groupCount_wp {lg r : Nat} (hlg : lg < 15) (hr : r < 2 ^ 64) {s : State}
    (h30 : s.gpr .r30 = BitVec.ofNat 64 r) :
    WP isa (Core.groupCount lg) s fun s' => s'.gpr .r9 = BitVec.ofNat 64 (min (2 ^ lg) r) ∧
      (∀ x, x ≠ .r8 → x ≠ .r9 → s'.gpr x = s.gpr x) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine WP.seq (wp_lsr (by omega_using [hlg]) fun s₁ u₁ => wp_nil ?_)
  have h8 : s₁.gpr .r8 = BitVec.ofNat 64 (r / 2 ^ lg) := by rw [u₁.gpr, h30, ushiftRight_ofNat hr]
  have hp : 0 < 2 ^ lg := Nat.two_pow_pos lg
  refine WP.ite _ (eval_zero_ofNat s₁ .r8 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hr) h8) (fun h => ?_) fun h => ?_
  · have hlt : r < 2 ^ lg := (Nat.div_eq_zero_iff_lt hp).mp (of_decide_eq_true h)
    refine wp_mr fun s₂ u₂ => wp_nil ⟨?_, fun x h8 h9 => by rw [u₂.other x h9, u₁.other x h8],
      by rw [u₂.mem, u₁.mem], by rw [u₂.rd, u₁.rd], by rw [u₂.wr, u₁.wr]⟩
    rw [u₂.gpr, u₁.other _ (by decide), h30, Nat.min_eq_right (Nat.le_of_lt hlt)]
  · have hge : 2 ^ lg ≤ r := Nat.le_of_not_lt fun hlt =>
      of_decide_eq_false h ((Nat.div_eq_zero_iff_lt hp).mpr hlt)
    refine wp_li (Nat.pow_lt_pow_right (by decide) hlg) fun s₂ u₂ => wp_nil ⟨?_,
      fun x h8 h9 => by rw [u₂.other x h9, u₁.other x h8], by rw [u₂.mem, u₁.mem], by rw [u₂.rd, u₁.rd],
      by rw [u₂.wr, u₁.wr]⟩
    rw [u₂.gpr, Nat.min_eq_left hge]

/-- The code before a pass's blocks changes `r30` to `h` of it and of the
number of blocks. -/
def FirstOk (first : List Instr) (h : BitVec 64 → BitVec 64 → BitVec 64) : Prop :=
  ∀ {s : State} {is : List Instr} {Q : State → Prop},
    (∀ s', s'.gpr .r30 = h (s.gpr .r30) (s.gpr .r9) → (∀ x, x ≠ .r30 → s'.gpr x = s.gpr x) → s'.mem = s.mem →
      s'.rd = s.rd → s'.wr = s.wr → WP isa (.block is) s' Q) → WP isa (.block (first ++ is)) s Q

theorem firstOk_nil : FirstOk [] fun x _ => x := fun k => k _ rfl (fun _ _ => rfl) rfl rfl rfl

theorem firstOk_sub : FirstOk [.sub .r30 .r30 .r9] fun x y => x - y := fun k =>
  wp_sub fun _ u => k _ u.gpr u.other u.mem u.rd u.wr

theorem pass_wp {first blk last : List Instr} {φ : BlkFn} {h : BitVec 64 → BitVec 64 → BitVec 64} {lg r g : Nat}
    (hfirst : FirstOk first h) (hblk : BlkOk blk φ) (hlg : lg < 15) (hr : r < 2 ^ 64) (hg0 : 0 < g)
    (hg : g = min (2 ^ lg) r) {s : State} (h30 : s.gpr .r30 = BitVec.ofNat 64 r) {len : Loc → Nat} {A : Loc → Addr}
    (hA : AreasOk c s len A allLocs) (hld : len .dat = 8 * g) (hlb : len .buf = 8 * g) (hlc : len .chn = 8)
    {Q : State → Prop}
    (k : ∀ s', Words φ A g s.mem s'.mem →
      (∀ x, x ≠ .r4 → x ≠ .r6 → x ≠ .r7 → x ≠ .r8 → x ≠ .r9 → x ≠ .r10 → x ≠ .r30 → s'.gpr x = s.gpr x) →
      s'.gpr .r30 = h (s.gpr .r30) (BitVec.ofNat 64 g) → s'.gpr .r4 = A .dat + BitVec.ofNat 64 (8 * g) →
      s'.rd = s.rd → s'.wr = s.wr → Frame (areaRegions len A allLocs) s.mem s'.mem →
      WP isa (.block last) s' Q) :
    WP isa (c.pass lg first blk last) s Q := by
  have hdf := hA.fit .dat
  rw [hld] at hdf
  have eD := hA.ea .dat 0 (by rw [hld]; omega_using [hg0])
  have eE := hA.ea .buf 0 (by rw [hlb]; omega_using [hg0])
  have eC := hA.ea .chn 0 (by rw [hlc]; decide)
  have dE := hA.disp .buf 0 (by rw [hlb]; omega_using [hg0])
  have dC := hA.disp .chn 0 (by rw [hlc]; decide)
  simp only [Core.loc, Nat.add_zero, add_zero64] at eD eE eC dE dC
  have dDE := hA.apart .dat .buf (by decide)
  have dCD := hA.apart .chn .dat (by decide)
  have dCE := hA.apart .chn .buf (by decide)
  rw [hld, hlb] at dDE
  rw [hlc, hld] at dCD
  rw [hlc, hlb] at dCE
  have wA (l : Loc) (hl : len l = 8 * g) : ∀ t < g, InRegions s.wr (A l + BitVec.ofNat 64 (8 * t)) 8 :=
    fun t ht => hA.wr l (mem_allLocs l) _ 8 (by decide) (by rw [hl]; omega_using [ht])
  have wC : InRegions s.wr (A .chn) 8 := by
    have := hA.wr .chn (mem_allLocs _) 0 8 (by decide) (Nat.le_of_eq hlc.symm)
    rwa [add_zero64] at this
  refine WP.seq (WP.mono (groupCount_wp hlg hr h30) fun s₁ ⟨h9, g₁, m₁, rd₁, wr₁⟩ => ?_)
  rw [← hg] at h9
  refine WP.seq (hfirst fun s₂ h₂ g₂ m₂ rd₂ wr₂ => ?_)
  refine wp_ld (a := A .chn) (by decide) ⟨dC, by omega_using []⟩
    (by rw [g₂ _ (by decide), g₁ _ (by decide) (by decide)]; exact eC)
    (by rw [rd₂, wr₂, rd₁, wr₁]; exact inRd wC) fun s₃ u₃ => ?_
  refine wp_mr fun s₄ u₄ => wp_addi (by decide) dE fun s₅ u₅ => wp_nil ?_
  have m₅ : s₅.mem = s.mem := by rw [u₅.mem, u₄.mem, u₃.mem, m₂, m₁]
  have wr₅ : s₅.wr = s.wr := by rw [u₅.wr, u₄.wr, u₃.wr, wr₂, wr₁]
  have rd₅ : s₅.rd = s.rd := by rw [u₅.rd, u₄.rd, u₃.rd, rd₂, rd₁]
  have g₅ : ∀ x, x ≠ .r4 → x ≠ .r6 → x ≠ .r7 → x ≠ .r8 → x ≠ .r9 → x ≠ .r30 → s₅.gpr x = s.gpr x :=
    fun x h4 h6 h7 h8 h9 h30 => by
      rw [u₅.other x h6, u₄.other x h4, u₃.other x h7, g₂ x h30, g₁ x h8 h9]
  have r7₅ : s₅.gpr .r7 = dw s.mem (A .chn) 0 := by
    rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, m₂, m₁]
    show _ = s.mem.readW (A .chn + BitVec.ofNat 64 0) 64
    rw [add_zero64]
  refine WP.seq (WP.mono (blks_wp hblk hg0 hdf (D := A .dat) (E := A .buf)
    (by rw [u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), g₂ _ (by decide), g₁ _ (by decide) (by decide)]
        exact eD)
    (by rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), g₂ _ (by decide), g₁ _ (by decide) (by decide)]
        exact eE)
    (by rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), g₂ _ (by decide), h9])
    (by rw [wr₅]; exact wA .dat hld) (by rw [wr₅]; exact wA .buf hlb) dDE) fun s₆ h₆ => ?_)
  refine wp_std (a := A .chn) (by decide) ⟨dC, by omega_using []⟩
    (by rw [h₆.other _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          g₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact eC)
    (by rw [h₆.wr, wr₅]; exact wC) fun s₇ u₇ => ?_
  have h7 := h₆.r7
  have hdat := h₆.dat
  have hbuf := h₆.buf
  have hfr := h₆.frame
  rw [r7₅, m₅] at h7 hdat hbuf
  rw [m₅] at hfr
  have sub (p : Addr) {t : Nat} (ht : t < g) : Region.Sub ⟨p + BitVec.ofNat 64 (8 * t), 8⟩ ⟨p, 8 * g⟩ :=
    VG.Offset.sub_base _ (by omega_using [ht])
  refine k s₇ ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩ (fun x h4 h6 h7 h8 h9 h10 h30 => by
      rw [u₇.gpr, h₆.other x h4 h6 h7 h8 h9 h10, g₅ x h4 h6 h7 h8 h9 h30]) ?_ (by rw [u₇.gpr, h₆.r4])
    (by rw [u₇.rd, h₆.rd, rd₅]) (by rw [u₇.wr, h₆.wr, wr₅]) ?_
  · rw [u₇.mem]
    exact (readW_other _ (dCD.symm.sub_left (sub _ ht))).trans ((hdat t ht).trans (ite_eq_left ht))
  · rw [u₇.mem]
    exact (readW_other _ (dCE.symm.sub_left (sub _ ht))).trans ((hbuf t ht).trans (ite_eq_left ht))
  · rw [u₇.mem, ← h7]
    show (Mem.writeW _ _ _).readW (A .chn + BitVec.ofNat 64 0) 64 = _
    rw [add_zero64]; exact Mem.readW_writeW_self64 _ _ _
  · rw [u₇.gpr, h₆.other _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), h₂, h9, g₁ _ (by decide) (by decide)]
  · rw [u₇.mem]
    refine (hfr.sub fun r hr => ?_).trans ((frame_at _ _ _).sub fun r hr => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, List.mem_map.mpr ⟨.dat, mem_allLocs _, rfl⟩, by rw [hld]; exact fun _ h => h⟩
      · exact ⟨_, List.mem_map.mpr ⟨.buf, mem_allLocs _, rfl⟩, by rw [hlb]; exact fun _ h => h⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact ⟨_, List.mem_map.mpr ⟨.chn, mem_allLocs _, rfl⟩, by rw [hlc]; exact fun _ h => h⟩

/-! ## The modes' passes, byte for byte -/

/-- Byte `u` of doubleword `t` of area `l`. -/
theorem cont_word (A : Loc → Addr) (m : Mem) (l : Loc) (t : Nat) {u : Nat} (hu : u < 8) :
    cont A m l (8 * t + u) = (dw m (A l) t).extractLsb' (8 * u) 8 := by
  simp only [cont]
  rw [← VG.Offset.add_add, ← Mem.extractLsb'_read m _ (n := 8) hu]
  rfl

theorem byte_xor64 (u v : BitVec 64) (t : Nat) :
    (u ^^^ v).extractLsb' (8 * t) 8 = u.extractLsb' (8 * t) 8 ^^^ v.extractLsb' (8 * t) 8 := by
  ext j hj
  simp

/-- When the next chaining value is the data's block, the chaining value
before a block is the one `prevB` reads. -/
theorem chain_byte {φ : BlkFn} (hφ : ∀ d b p, (φ d b p).2.2 = d) {bw : Nat} (hbw : 4 * bw = 8) (A : Loc → Addr)
    (m : Mem) (t : Nat) {u : Nat} (hu : u < 8) :
    (chain φ (dw m (A .dat)) (dw m (A .buf)) (dw m (A .chn) 0) t).extractLsb' (8 * u) 8 =
      prevB bw (cont A m) (8 * t + u) := by
  simp only [prevB, hbw]
  cases t with
  | zero => rw [ite_eq_left (by omega_using [hu]), cont_word A m .chn 0 hu]; rfl
  | succ t =>
    rw [ite_eq_right (by omega_using []), show 8 * (t + 1) + u - 8 = 8 * t + u by omega_using [],
      cont_word A m .dat t hu, chain, hφ]

theorem chain_const {φ : BlkFn} (hφ : ∀ d b p, (φ d b p).2.2 = p) (d b : Nat → BitVec 64) (p : BitVec 64) :
    ∀ t, chain φ d b p t = p
  | 0 => rfl
  | t + 1 => by rw [chain, hφ, chain_const hφ d b p t]

/-- Each byte of the first `8 g` is one of a doubleword's. -/
theorem split8 {i g : Nat} (hi : i < 8 * g) : ∃ t u, i = 8 * t + u ∧ t < g ∧ u < 8 :=
  ⟨i / 8, i % 8, (Nat.div_add_mod i 8).symm, Nat.div_lt_of_lt_mul hi, Nat.mod_lt _ (by decide)⟩

section
variable {bw g : Nat} {A : Loc → Addr} {m m' : Mem} {len : Loc → Nat}

theorem cbcPre_words (hbw : 4 * bw = 8) (hld : len .dat = 8 * g) (hlb : len .buf = 8 * g) (hlc : len .chn = 8)
    (h : Words cbcPreFn A g m m') :
    Agree len (cont A m') (applyOps (Mode.cbcDecWide bw g).pre (cont A m)) := by
  intro l i hi
  rw [cbcDecWide_pre, hbw]
  cases l
  · rw [hld] at hi
    obtain ⟨t, u, rfl, ht, hu⟩ := split8 hi
    rw [ite_eq_right (by simp), cont_word _ _ _ _ hu, cont_word _ _ _ _ hu, h.dat t ht]; rfl
  · rw [hlc] at hi
    have e := h.chn
    rw [chain_const (fun _ _ _ => rfl)] at e
    have e0 := cont_word A m' .chn 0 hi
    rw [e, ← cont_word A m .chn 0 hi] at e0
    rw [ite_eq_right (by simp)]
    simpa using e0
  · rw [hlb] at hi
    rw [ite_eq_left ⟨rfl, hi⟩]
    obtain ⟨t, u, rfl, ht, hu⟩ := split8 hi
    rw [cont_word _ _ _ _ hu, cont_word _ _ _ _ hu, h.buf t ht]; rfl

/-- The last chaining value, when it is the data's last block. -/
theorem last_byte {φ : BlkFn} (hφ : ∀ d b p, (φ d b p).2.2 = d) (h : Words φ A g m m') {i : Nat} (hi : i < 8) :
    cont A m' .chn i = if g = 0 then cont A m .chn i else cont A m .dat (8 * g - 8 + i) := by
  have e0 := cont_word A m' .chn 0 hi
  rw [Nat.mul_zero, Nat.zero_add, h.chn] at e0
  rw [e0, chain_byte (bw := 2) hφ rfl A m g hi, prevB]
  by_cases hg : g = 0
  · subst hg; rw [ite_eq_left (by omega_using [hi]), ite_eq_left rfl, Nat.mul_zero, Nat.zero_add]
  · rw [ite_eq_right (by omega_using [hg]), ite_eq_right hg]; congr 1; omega_using [hg]

theorem cbcPost_words (hbw : 4 * bw = 8) (hld : len .dat = 8 * g) (hlc : len .chn = 8)
    (h : Words cbcPostFn A g m m') : ∀ l ≠ .buf, ∀ i < len l,
    cont A m' l i = applyOps (Mode.cbcDecWide bw g).post (cont A m) l i := by
  intro l hl i hi
  rw [cbcDecWide_post]
  cases l
  · rw [hld] at hi
    simp only [cbcPost, hbw]
    rw [ite_eq_left hi]
    obtain ⟨t, u, rfl, ht, hu⟩ := split8 hi
    rw [← chain_byte (φ := cbcPostFn) (fun _ _ _ => rfl) hbw A m t hu, cont_word _ _ _ _ hu, cont_word _ _ _ _ hu,
      h.dat t ht, ← byte_xor64]
    rfl
  · rw [hlc] at hi
    simp only [cbcPost, hbw]
    rw [ite_eq_left hi]; exact last_byte (fun _ _ _ => rfl) h hi
  · exact absurd rfl hl

theorem cfbPre_words (hbw : 4 * bw = 8) (hld : len .dat = 8 * g) (hlb : len .buf = 8 * g) (hlc : len .chn = 8)
    (h : Words cfbPreFn A g m m') :
    Agree len (cont A m') (applyOps (Mode.cfbDecWide bw g).pre (cont A m)) := by
  intro l i hi
  rw [cfbDecWide_pre]
  cases l <;> simp only [cfbPre, hbw]
  · rw [hld] at hi
    obtain ⟨t, u, rfl, ht, hu⟩ := split8 hi
    rw [cont_word _ _ _ _ hu, cont_word _ _ _ _ hu, h.dat t ht]; rfl
  · rw [hlc] at hi
    rw [ite_eq_left hi]; exact last_byte (fun _ _ _ => rfl) h hi
  · rw [hlb] at hi
    rw [ite_eq_left hi]
    obtain ⟨t, u, rfl, ht, hu⟩ := split8 hi
    rw [← chain_byte (φ := cfbPreFn) (fun _ _ _ => rfl) hbw A m t hu, cont_word _ _ _ _ hu, h.buf t ht]
    rfl

theorem cfbPost_words (hbw : 4 * bw = 8) (hld : len .dat = 8 * g) (hlc : len .chn = 8)
    (h : Words cfbPostFn A g m m') : ∀ l ≠ .buf, ∀ i < len l,
    cont A m' l i = applyOps (Mode.cfbDecWide bw g).post (cont A m) l i := by
  intro l hl i hi
  rw [cfbDecWide_post]
  cases l <;> simp only [cfbPost, hbw]
  · rw [hld] at hi
    rw [ite_eq_left hi]
    obtain ⟨t, u, rfl, ht, hu⟩ := split8 hi
    rw [cont_word _ _ _ _ hu, cont_word _ _ _ _ hu, cont_word _ _ _ _ hu, h.dat t ht, ← byte_xor64]
    rfl
  · rw [hlc] at hi
    have e := h.chn
    rw [chain_const (fun _ _ _ => rfl)] at e
    have e0 := cont_word A m' .chn 0 hi
    rw [e, ← cont_word A m .chn 0 hi] at e0
    simpa using e0
  · exact absurd rfl hl

end

/-! ## A group -/

theorem kept_pass : ∀ r ∈ kept, r ≠ .r4 ∧ r ≠ .r6 ∧ r ≠ .r7 ∧ r ≠ .r8 ∧ r ≠ .r9 ∧ r ≠ .r10 := by decide

/-- What the codes `pre` and `post` need, to do on groups of `g` blocks of 8
bytes what the mode `Mw` does, which computes `group 8 g F`. -/
structure GroupOk (cs : CoreSpec c) (k : cs.Key) (pre post : List Instr) (F : StepFn) (Mw : Nat → Mode) :
    Prop where
  bw : 4 * c.bw = 8
  pre : ∃ φ, BlkOk pre φ ∧ ∀ {g A m m'} {len : Loc → Nat}, len .dat = 8 * g → len .buf = 8 * g → len .chn = 8 →
    Words φ A g m m' → Agree len (cont A m') (applyOps (Mw g).pre (cont A m))
  post : ∃ φ, BlkOk post φ ∧ ∀ {g A m m'} {len : Loc → Nat}, len .dat = 8 * g → len .buf = 8 * g → len .chn = 8 →
    (∀ o ∈ (Mw g).post, o.InBounds len) ∧
      (Words φ A g m m' → ∀ l ≠ .buf, ∀ i < len l, cont A m' l i = applyOps (Mw g).post (cont A m) l i)
  step : ∀ g, (Mw g).step = g * 8
  comp : ∀ g ≤ c.G, ∃ ciphB, ComputesB (Mw g) 8 (8 * g) ciphB (group 8 g F) ∧
    BufCipher c (cs.cipher k) ciphB (8 * g)

section
variable (cs : CoreSpec c) {F : StepFn} {s₀ : State} {B D : Addr} {W : List Region} {n₀ g lg small : Nat}
  {k : cs.Key} {c0 : List Byte} {xs : List (List Byte)} {pre post : List Instr} {Mw : Nat → Mode}

theorem group_wp (ho : GroupOk cs k pre post F Mw) (hlg : lg < 15) (hsm : small < 64)
    (hF : Fixed c s₀ B D 1 (g * 8) (8 * g) W n₀ g) (hg0 : 0 < g) (hg : g = min (2 ^ lg) n₀) (hG : g ≤ c.G)
    (hxs : xs.length = 1) {s : State} (hI : Inv cs s₀ B D 1 (g * 8) W n₀ g k (group 8 g F) c0 xs 0 s) :
    WP isa (c.groupBody pre post lg small) s fun s' =>
      Inv cs s₀ B D 1 (g * 8) W n₀ g k (group 8 g F) c0 xs 1 s' ∧ GroupsLeft small s' := by
  obtain ⟨hbw, ⟨φ₁, hblk₁, hw₁⟩, ⟨φ₂, hblk₂, hw₂⟩, hstep, hcomp⟩ := ho
  obtain ⟨ciphB, hC, hB⟩ := hcomp g hG
  have hR := regs hF (j := 0) (by decide)
  have hld : lens c (g * 8) (8 * g) .dat = 8 * g := Nat.mul_comm _ _
  have hlb : lens c (g * 8) (8 * g) .buf = 8 * g := rfl
  have hlc : lens c (g * 8) (8 * g) .chn = 8 := hbw
  have h30 : s.gpr .r30 = BitVec.ofNat 64 n₀ := by rw [hI.np, Nat.mul_zero, Nat.sub_zero]
  have hA := areasOk hF (j := 0) (by decide) hI.b hI.dp hI.wr
  -- Before the core.
  refine WP.seq (WP.mono (Q := Mid cs s₀ B D (g * 8) (8 * g) W 0 k s
    (applyOps (Mw g).pre (cont (areas c B D (g * 8) 0) s.mem))) ?_ fun s₂ h₂ => ?_)
  · refine VG.PPC64LE.WP.of_syms (pass_wp (h := fun x _ => x) firstOk_nil hblk₁ hlg hF.nFit hg0 hg h30 hA hld hlb hlc
      fun s₂ w₂ g₂ n₂ _ rd₂ wr₂ f₂ => wp_nil fun sy₂ => ?_)
    have kp : ∀ r ∈ kept, s₂.gpr r = s.gpr r := fun r hr => by
      by_cases e : r = .r30
      · subst e; exact n₂
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := kept_pass r hr
        exact g₂ r h1 h2 h3 h4 h5 h6 e
    exact ⟨by rw [g₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
              exact hI.b,
      kp, by rw [rd₂, hI.rd], by rw [wr₂, hI.wr],
      cs.ready_frame hI.ready (fun r hr _ _ _ => kp r hr) rd₂ wr₂ sy₂ f₂ hR.areasW hR.areasCore,
      hw₁ hld hlb hlc w₂, f₂.sub hR.areasFine⟩
  -- The core, and after it.
  refine WP.seq (WP.mono (crypt_step cs hF hB (by decide) h₂) fun s₃ h₃ => ?_)
  have dp₃ : s₃.gpr .r31 = D + BitVec.ofNat 64 (g * 8 * 0) := by rw [h₃.kept _ (mem_kept (by simp)), hI.dp]
  have np₃ : s₃.gpr .r30 = BitVec.ofNat 64 n₀ := by rw [h₃.kept _ (mem_kept (by simp)), h30]
  have hA₃ := areasOk hF (j := 0) (by decide) h₃.b dp₃ h₃.wr
  refine VG.PPC64LE.WP.of_syms (pass_wp (h := fun x y => x - y) firstOk_sub hblk₂ hlg hF.nFit hg0 hg np₃ hA₃ hld hlb hlc
    fun s₄ w₄ g₄ n₄ r4₄ rd₄ wr₄ f₄ => ?_)
  refine wp_mr fun s₅ u₅ => wp_lsr hsm fun s₆ u₆ => wp_nil fun sy₆ => ⟨?_, ?_⟩
  · have m₆ : s₆.mem = s₄.mem := by rw [u₆.mem, u₅.mem]
    obtain ⟨hib, hwd⟩ := hw₂ (A := areas c B D (g * 8) 0) (m := s₃.mem) (m' := s₄.mem) hld hlb hlc
    have hag := applyOps_agree hib h₃.agree
    obtain ⟨hc1, hc2⟩ := hC (cont (areas c B D (g * 8) 0) s.mem)
    rw [hstep] at hc1 hc2
    have rdE (l : Loc) (hl : l ≠ .buf) (n : Nat) (hn : n ≤ lens c (g * 8) (8 * g) l) :
        rd (cont (areas c B D (g * 8) 0) s₆.mem) l n =
          rd (stepA (Mw g) (8 * g) ciphB (cont (areas c B D (g * 8) 0) s.mem)) l n := by
      rw [m₆]
      refine List.map_congr_left fun i hi => ?_
      have hi := Nat.lt_of_lt_of_le (List.mem_range.mp hi) hn
      exact (hwd w₄ l hl i hi).trans (hag l i hi)
    refine inv_next cs hF hxs (by decide) hI h₃ (fun r hr h30 h31 => ?_) ?_ (by rw [u₆.rd, u₅.rd, rd₄])
      (by rw [u₆.wr, u₅.wr, wr₄]) sy₆ ?_ ?_ (by rw [m₆]; exact f₄) ?_ ?_
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := kept_pass r hr
      rw [u₆.other r h4, u₅.other r h31, g₄ r h1 h2 h3 h4 h5 h6 h30]
    · rw [u₆.other _ (by decide), u₅.other _ (by decide),
        g₄ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rw [u₆.other _ (by decide), u₅.gpr, r4₄, dp₃, Nat.mul_comm g 8]; rfl
    · rw [u₆.other _ (by decide), u₅.other _ (by decide), n₄]
    · rw [hbw]; exact (rdE .dat (by decide) (g * 8) (Nat.le_refl _)).trans hc1
    · rw [hbw]; exact (rdE .chn (by decide) 8 (Nat.le_of_eq hlc.symm)).trans hc2
  · simp only [GroupsLeft, u₆.gpr, u₆.other _ (show Reg.r30 ≠ .r8 by decide)]

/-- The groups, then `rest` on the blocks they leave. -/
theorem groups_ok {Mn : Mode} (hMn : Mn.step = 8) (ho : GroupOk cs k pre post F Mw) (hlg : lg < 12)
    (hsm : small < 64) (hG : 2 ^ lg ≤ c.G) (hFb : Blockwise F 8 8) {rest : Prog isa}
    (hrest : StepsOk cs Mn F k rest) :
    StepsOk cs Mn F k (.seq (c.groups pre post lg small) rest) := by
  intro s₂ B D n W iv xs hFx hI
  rw [hMn] at hFx hI
  have hbw := ho.bw
  -- `m` blocks are left, and doing them does all.
  let Left (m : Nat) (t : State) : Prop := ∃ D' iv' xn, Fixed c t B D' m 8 (4 * c.bw) W m 1 ∧
    Inv cs t B D' m 8 W m 1 k F iv' xn 0 t ∧
    ∀ s₄, Done (c := c) t B D' m 8 F iv' xn s₄ → Done (c := c) s₂ B D n 8 F iv xs s₄
  -- Whether a group is left.
  have ev : ∀ {m : Nat} {t : State}, Left m t → GroupsLeft small t →
      t.gpr .r8 = BitVec.ofNat 64 (m / 2 ^ small) ∧ m / 2 ^ small < 2 ^ 64 := fun {m t} h hl => by
    obtain ⟨D', iv', xn, hF', hI', -⟩ := h
    refine ⟨?_, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hF'.nFit⟩
    rw [hl, hI'.np, Nat.mul_zero, Nat.sub_zero, ushiftRight_ofNat hF'.nFit]
  refine WP.seq (WP.mono (Q := fun t => ∃ m, Left m t) ?_ fun s₃ ⟨m, D', iv', xn, hF', hI', hd⟩ => ?_)
  case refine_2 =>
    rw [← hMn] at hF' hI' hd
    exact WP.mono (hrest hF' hI') hd
  refine WP.seq (VG.PPC64LE.WP.of_syms (wp_lsr hsm fun s₁ u₁ => wp_nil fun sy₁ => ?_))
  have g₁ : ∀ r ∈ kept, s₁.gpr r = s₂.gpr r := fun r hr => u₁.other r (kept_ne r hr).1
  have hL₁ : Left n s₁ := by
    refine ⟨D, iv, xs, ⟨⟨by rw [u₁.wr]; exact hFx.scr.wr, hFx.scr.fit⟩, by rw [u₁.wr]; exact hFx.dataW, hFx.dataFit,
      hFx.dataScr, hFx.nFit, hFx.cnt, hFx.dec, hFx.step, hFx.buf, hFx.dataIn, hFx.scrIn, hFx.layout⟩,
      ⟨by rw [u₁.other _ (by decide)]; exact hI.b, fun _ _ _ _ => rfl, rfl, rfl,
        by rw [u₁.other _ (by decide)]; exact hI.dp, by rw [u₁.other _ (by decide)]; exact hI.np,
        cs.ready_frame hI.ready (fun r hr _ _ _ => g₁ r hr) u₁.rd u₁.wr sy₁ (rs := []) (by rw [u₁.mem]; exact Frame.refl _ _)
          (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil),
        by rw [u₁.mem]; exact hI.data, by rw [u₁.mem]; exact hI.chn, Frame.refl _ _⟩, fun s₄ d => ?_⟩
    exact ⟨d.b, fun r hr h3 h2 => by rw [d.keep r hr h3 h2, g₁ r hr], by rw [d.rd, u₁.rd], by rw [d.wr, u₁.wr],
      d.data, d.chn, by rw [← u₁.mem]; exact d.frame⟩
  have hl₁ : GroupsLeft small s₁ := by
    simp only [GroupsLeft, u₁.gpr, u₁.other _ (show Reg.r30 ≠ .r8 by decide)]
  obtain ⟨e8, elt⟩ := ev hL₁ hl₁
  refine WP.ite _ (eval_zero_ofNat _ _ elt e8) (fun _ => wp_nil ⟨n, hL₁⟩) fun hne => ?_
  have hp : 0 < 2 ^ small := Nat.two_pow_pos small
  refine WP.loop (M := isa) (fun (m : Nat) (t : State) => m / 2 ^ small ≠ 0 ∧ Left m t)
    ?_ n s₁ ⟨of_decide_eq_false hne, hL₁⟩
  rintro m t ⟨hm, D', iv', xn, hF', hI', hd⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hm (by rw [h, Nat.zero_div])
  have h2 : 2 ^ lg ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega_using [hlg])
  have hg0 : 0 < min (2 ^ lg) m := Nat.lt_min.mpr ⟨Nat.two_pow_pos lg, hm0⟩
  have hgG : min (2 ^ lg) m ≤ c.G := Nat.le_trans (Nat.min_le_left _ _) hG
  have hgm : min (2 ^ lg) m * 1 ≤ m := by rw [Nat.mul_one]; exact Nat.min_le_right _ _
  have hg11 : min (2 ^ lg) m ≤ 2 ^ 11 := Nat.le_trans (Nat.min_le_left _ _) h2
  generalize hg : min (2 ^ lg) m = g at hg0 hgG hgm hg11
  obtain ⟨hFw, hIw⟩ := group_start cs (q := 1) hF' hI' hg0 hgG (by omega_using [hg11]) (by omega_using [hg11]) hgm
  rw [hbw] at hFw
  refine WP.mono (group_wp cs ho (by omega_using [hlg]) hsm hFw hg0 hg.symm hgG (chunksAt_length _ _ _ _) hIw)
    fun t' ⟨h', hl'⟩ => ?_
  obtain ⟨D'', iv'', xn', hF'', hI'', hd'⟩ := groups_rest cs hF' hI' (by rw [hbw]; exact hFb) hgm rfl h'
  have hL' : Left (m - g * 1) t' := ⟨D'', iv'', xn', hF'', hI'', fun s₄ d => hd s₄ (hd' s₄ d)⟩
  obtain ⟨e8', elt'⟩ := ev hL' hl'
  have e := eval_nonzero_ofNat' _ _ elt' e8'
  by_cases he : (m - g * 1) / 2 ^ small = 0
  · left; exact ⟨e.trans (congrArg some (decide_eq_false (not_not_intro he))), _, hL'⟩
  · right; exact ⟨e.trans (congrArg some (decide_eq_true he)), m - g * 1, by omega_using [hg0, hm0], he, hL'⟩

end

/-! ## The modes -/

section
variable (cs : CoreSpec c) {s₀ : State} {k : cs.Key} {lg small : Nat}

theorem cbcDec_groupOk (hbw : 4 * c.bw = 8) :
    GroupOk cs k Blk.cbcPre Blk.cbcPost (cbcDecF (cs.cipher k)) (Mode.cbcDecWide c.bw) := by
  refine ⟨hbw, ⟨_, cbcPre_ok, fun hd hb hc h => cbcPre_words hbw hd hb hc h⟩,
    ⟨_, cbcPost_ok, fun {g _ _ _ _} hd hb hc => ⟨?_, fun h => cbcPost_words hbw hd hc h⟩⟩,
    fun g => by show g * (4 * c.bw) = _; rw [hbw],
    fun g hg => ⟨blocksCipher 8 g (cs.cipher k), ?_, ?_⟩⟩
  · exact (cbcDecWide_inBounds (bw := c.bw) g (by rw [hbw, hd])
      (by rw [hbw, hb]) (by rw [hbw, hc])).2
  · have h := cbcDecWide_computes (cs.cipher_len k) g
    rw [hbw] at h; exact h
  · have h := bufCipher_blocks (ciph := cs.cipher k) hg
    rw [hbw] at h; exact h

theorem cfbDec_groupOk (hbw : 4 * c.bw = 8) :
    GroupOk cs k Blk.cfbPre Blk.cfbPost (cfbDecF (cs.cipher k)) (Mode.cfbDecWide c.bw) := by
  refine ⟨hbw, ⟨_, cfbPre_ok, fun hd hb hc h => cfbPre_words hbw hd hb hc h⟩,
    ⟨_, cfbPost_ok, fun {g _ _ _ _} hd hb hc => ⟨?_, fun h => cfbPost_words hbw hd hc h⟩⟩,
    fun g => by show g * (4 * c.bw) = _; rw [hbw],
    fun g hg => ⟨blocksCipher 8 g (cs.cipher k), ?_, ?_⟩⟩
  · exact (cfbDecWide_inBounds (bw := c.bw) g (by rw [hbw, hd])
      (by rw [hbw, hb]) (by rw [hbw, hc])).2
  · have h := cfbDecWide_computes (cs.cipher_len k) g
    rw [hbw] at h; exact h
  · have h := bufCipher_blocks (ciph := cs.cipher k) hg
    rw [hbw] at h; exact h

/-- CBC decryption, by groups of at most `2 ^ lg` blocks, then the fewer than
`2 ^ small` left by `one`. -/
theorem cbcDecGroupsWith_wp {one : Prog isa} (hone : OneOk cs one) (hbw : 4 * c.bw = 8) (hlg : lg < 12)
    (hsm : small < 64) (hG : 2 ^ lg ≤ c.G)
    (hp : SeqPre c (Mode.cbcDecChained c.bw) s₀) (hk : cs.KeyArgs s₀ (wrs0 c (Mode.cbcDecChained c.bw) s₀) k) :
    WP isa (c.seqGroupsWith one Blk.cbcPre Blk.cbcPost lg small (Mode.cbcDecChained c.bw)) s₀ fun s' =>
      abiPreserved s₀ s' ∧
      chunksAt (4 * c.bw) s'.mem (Dp s₀) (N s₀) = Spec.Cbc.decrypt (cs.cipher k) (iv0 c s₀) (blocks0 (c := c) s₀) ∧
      bytesAt s'.mem (P s₀) (4 * c.bw) = Spec.Cbc.next (iv0 c s₀) (blocks0 (c := c) s₀) ∧
      Changes c (Mode.cbcDecChained c.bw) s₀ s' :=
  WP.mono (seqWith_changes_wp cs hp (fun _ hFx hI => groups_ok cs hbw (cbcDec_groupOk cs hbw) hlg hsm hG
      (hbw ▸ cbcDecF_blockwise (cs.cipher_len k)) (cbcDecOne_ok cs hone) hFx hI) hk) fun s' ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2.trans (by rw [decrypt_run]; rfl), by rw [h3 rfl, decrypt_run_next]; rfl, h4⟩

/-- CFB decryption, by groups of at most `2 ^ lg` blocks, then the fewer than
`2 ^ small` left by `one`. -/
theorem cfbDecGroupsWith_wp {one : Prog isa} (hone : OneOk cs one) (hbw : 4 * c.bw = 8) (hlg : lg < 12)
    (hsm : small < 64) (hG : 2 ^ lg ≤ c.G)
    (hp : SeqPre c (Mode.cfbDecEarly c.bw) s₀) (hk : cs.KeyArgs s₀ (wrs0 c (Mode.cfbDecEarly c.bw) s₀) k) :
    WP isa (c.seqGroupsWith one Blk.cfbPre Blk.cfbPost lg small (Mode.cfbDecEarly c.bw)) s₀ fun s' =>
      abiPreserved s₀ s' ∧
      chunksAt (4 * c.bw) s'.mem (Dp s₀) (N s₀) = Spec.Cfb.decrypt (cs.cipher k) (iv0 c s₀) (blocks0 (c := c) s₀) ∧
      bytesAt s'.mem (P s₀) (4 * c.bw) = Spec.Cbc.next (iv0 c s₀) (blocks0 (c := c) s₀) ∧
      Changes c (Mode.cfbDecEarly c.bw) s₀ s' :=
  WP.mono (seqWith_changes_wp cs hp (fun _ hFx hI => groups_ok cs hbw (cfbDec_groupOk cs hbw) hlg hsm hG
      (hbw ▸ cfbDecF_blockwise (cs.cipher_len k)) (cfbDecOne_ok cs hone) hFx hI) hk) fun s' ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2.trans (by rw [(cfbDec_run _ _ _).1]; rfl), by rw [h3 rfl, (cfbDec_run _ _ _).2]; rfl, h4⟩

end

end VG.Proof.Modes.PPC64LE
