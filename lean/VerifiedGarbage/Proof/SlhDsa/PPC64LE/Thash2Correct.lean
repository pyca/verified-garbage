module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Correct
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Blocks
import VerifiedGarbage.Proof.Sha3.PPC64LE.X2Lit
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.Sha3.PPC64LE.X2Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit

-- separate module: it builds in parallel with the constant-time checks (`Thash4CT`) and `thash4`'s callers.

/-!
# SLH-DSA on PPC64LE: `thash2`, correctness

`Thash4.thash2 n`, `thash4`'s code with its first pair of states alone,
from a state satisfying `Thash4Pre shakeFam n` ends with outputs 0 and 1
`SHAKE256` of their messages, the calling convention's registers and the
return address kept, and memory changed only in those outputs and the first
`workUsed` bytes of `work` (`correct`): it meets `thash1Contract`. The proof
is `thash4`'s (`Proof/SlhDsa/PPC64LE/Thash4Correct.lean`), whose lemmas
about a pair and about the four states it reuses: the first pair's two
states (`St2`) are four states with the third and fourth those in memory
(`st4_of_st2`), which the code never writes.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Thash2

open VG VG.PPC64LE
open VG.Impl.SlhDsa.PPC64LE.Thash4
open VG.Proof.SlhDsa.PPC64LE.Thash4
open VG.Proof.Sha3 (byteOf xorAt xorByte Rep rep_nil getElem!_eq stateX2At)
open VG.Proof.X25519.PPC64LE (Upd Mupd wp_add wp_xor wp_li wp_addi wp_subi wp_lsl eval_zero eval_nonzero)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_ld wp_std wp_mov)
open VG.Spec.Sha3 (bytesAt keccakF)
open VG.Proof.SlhDsa (finalState)
open VG.Proof.SlhDsa.PPC64LE (Thash4Pre msg outAt thash4Changes workUsed)

/-! ## The first pair's states -/

/-- States 0 and 1 of the four at `p`. -/
def St2 (m : Mem) (p : Addr) (A : Nat → KState) : Prop :=
  ∀ i < 25, ∀ k < 2, m.readW (la p i k) 64 = (A k)[i]!

/-- State `k` of the four at `p`, as it is in memory. -/
def memSt (m : Mem) (p : Addr) (k : Nat) : KState := Vector.ofFn fun i => m.readW (la p i k) 64

/-- The first pair's states, and the second pair's as they are in memory. -/
abbrev ext (m : Mem) (p : Addr) (A : Nat → KState) (k : Nat) : KState := if k < 2 then A k else memSt m p k

theorem st4_of_st2 {m : Mem} {p : Addr} {A : Nat → KState} (h : St2 m p A) : St4 m p (ext m p A) :=
  fun i hi k hk => by
    by_cases c : k < 2
    · simp only [ext, c, ite_true]; exact h i hi k c
    · simp only [ext, c, ite_false, memSt, getElem!_eq _ hi, Vector.getElem_ofFn]

theorem st2_of_st4 {m : Mem} {p : Addr} {A B : Nat → KState} (h : St4 m p A) (e : ∀ k < 2, A k = B k) :
    St2 m p B := fun i hi k hk => by rw [← e k hk]; exact h i hi k (by omega_using [hk])

theorem st2_congr {m : Mem} {p : Addr} {A B : Nat → KState} (h : St2 m p A) (e : ∀ k < 2, A k = B k) :
    St2 m p B := fun i hi k hk => by rw [← e k hk]; exact h i hi k hk

theorem st2_of_bytes {m : Mem} {p : Addr} {A : Nat → KState}
    (h : ∀ k < 2, ∀ q < 200, m (ba p k q) = byteOf (A k) q) : St2 m p A := fun i hi k hk =>
  lane_ext fun j hj => by
    rw [← byte_readW _ _ hj, la_byte _ hj, h k hk _ (by omega_using [hi, hj]),
      Proof.Sha3.byteOf_eq _ hi hj, getElem!_eq _ hi]

/-- Memory that frames `rs` keeps the first pair's states at `p` if none of
`rs` meets them. -/
theorem st2_frame {m m' : Mem} {p : Addr} {A : Nat → KState} (h : St2 m p A) {rs : List Region}
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint ⟨p, 400⟩ r) : St2 m' p A := fun i hi k hk => by
  rw [← h i hi k hk]
  exact readW_frame hf fun r hr => (hd r hr).sub_left (Offset.sub_base p (by
    have := lo_lt hi (show k < 4 by omega_using [hk]); simp only [lo] at this ⊢; omega_using [hk, hi]))

theorem st2_x2 {m : Mem} {p : Addr} {A : Nat → KState} (h : St2 m p A) {j : Nat} (hj : j < 2) :
    stateX2At m p j = A j := by
  have e := st4_x2 (st4_of_st2 h) (q := 0) (by decide) hj
  rw [Nat.mul_zero, BitVec.add_zero] at e
  rw [e]; simp only [ext, show 2 * 0 + j = j by omega_using [], hj, ite_true]

theorem st2_of_x2 {m : Mem} {p : Addr} {A : Nat → KState} (h : ∀ j < 2, stateX2At m p j = A j) : St2 m p A := by
  intro i hi k hk
  rw [← h k hk, Proof.Sha3.PPC64LE.X2.stateX2_get _ _ hi]
  show m.readW (p + BitVec.ofNat 64 (lo i k)) 64 = _
  exact congrArg (fun x => m.readW (p + BitVec.ofNat 64 x) 64) (by unfold lo; omega_using [hk])

variable {n : Nat} {σ : State}

/-! ## The invariant of the loop -/

/-- After `w` doublewords of messages 0 and 1. -/
structure Inv (σ : State) (w : Nat) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  wreg : s.gpr .r21 = W σ
  ptr : ∀ k < 4, s.gpr (lanePtr k) = laneP σ k
  pos : s.gpr .r26 = BitVec.ofNat 64 (8 * w)
  left : s.gpr .r27 = BitVec.ofNat 64 (L σ - 8 * w)
  row : s.gpr .r28 = W σ + BitVec.ofNat 64 (16 * (w % 17))
  cnt : s.gpr .r29 = BitVec.ofNat 64 (17 - w % 17)
  st : St2 s.mem (W σ) (fun k => Rep 136 ((msg σ k).take (8 * w)))
  frame : Frame (wk σ) σ.mem s.mem
  sv : ∀ p ∈ saved, s.mem.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1
  slr : s.mem.readW (W σ + BitVec.ofNat 64 oLr) 64 = σ.lr
  keep : ∀ r ∈ kept, s.gpr r = σ.gpr r

/-! ## The prologue -/

theorem pro2_eq : pro2 = save ++ (([mov .r21 .r7, mov .r22 .r3, .add .r23 .r22 .r4, .add .r24 .r23 .r4,
    .add .r25 .r24 .r4, .li .r26 0, mov .r27 .r5, mov .r28 .r21, .li .r29 17] : List Instr) ++
    (.li .r9 0 :: (List.range 50).map fun i => .store .d .r9 .r21 (8 * i))) := by
  simp only [pro2, zero2, List.append_assoc]

theorem pro_ok (hp : Thash4Pre shakeFam n σ) : WP isa (.block pro2) σ (Inv σ 0) := by
  have hW := work_fit' hp
  rw [pro2_eq, save_eq, List.append_assoc]
  refine WP.block_append ?_
  refine wp_mflr fun s₁ u₁ => wp_std (a := W σ + BitVec.ofNat 64 oLr) (by decide) (by decide)
    (by rw [u₁.other _ (by decide)]) (by rw [u₁.wr]; exact wr_work hp rfl (by decide)) fun s₂ m₂ => wp_nil ?_
  have e2 : ∀ r, r ≠ .r0 → s₂.gpr r = σ.gpr r := fun r h => by rw [m₂.gpr, u₁.other _ h]
  have mem₂ : s₂.mem = σ.mem.writeW (W σ + BitVec.ofNat 64 oLr) σ.lr := by rw [m₂.mem, u₁.gpr, u₁.mem]
  rw [WP.block_append_iff]
  refine WP.mono (saves_ok hp 9 (Nat.le_refl _) s₂ (e2 _ (by decide)) (by rw [m₂.wr, u₁.wr]))
    fun s₃ ⟨g₃, r₃, w₃, p₃, b₃, f₃⟩ => ?_
  have e3 : ∀ r, r ≠ .r0 → s₃.gpr r = σ.gpr r := fun r h => by rw [g₃, e2 _ h]
  rw [WP.block_append_iff]
  refine wp_mov (by decide) fun s₄ u₄ => ?_
  have a21 : s₄.gpr .r21 = W σ := by rw [u₄.gpr, e3 _ (by decide)]
  refine wp_mov (by decide) fun s₅ u₅ => ?_
  have a22 : s₅.gpr .r22 = laneP σ 0 := by rw [u₅.gpr, u₄.other _ (by decide), e3 _ (by decide), laneP_zero]
  refine wp_add fun s₆ u₆ => ?_
  have a23 : s₆.gpr .r23 = laneP σ 1 := by
    rw [u₆.gpr, a22, u₅.other _ (by decide), u₄.other _ (by decide), e3 _ (by decide), laneP_succ (σ := σ) 0]
  refine wp_add fun s₇ u₇ => ?_
  have a24 : s₇.gpr .r24 = laneP σ 2 := by
    rw [u₇.gpr, a23, u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), e3 _ (by decide),
      laneP_succ (σ := σ) 1]
  refine wp_add fun s₈ u₈ => ?_
  have a25 : s₈.gpr .r25 = laneP σ 3 := by
    rw [u₈.gpr, a24, u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), e3 _ (by decide), laneP_succ (σ := σ) 2]
  refine wp_li (by decide) fun s₉ u₉ => wp_mov (by decide) fun s₁₀ u₁₀ => wp_mov (by decide) fun s₁₁ u₁₁ =>
    wp_li (by decide) fun s₁₂ u₁₂ => wp_nil ?_
  have k9 : ∀ r, r ≠ .r26 → r ≠ .r27 → r ≠ .r28 → r ≠ .r29 → s₁₂.gpr r = s₈.gpr r := fun r h26 h27 h28 h29 => by
    rw [u₁₂.other _ h29, u₁₁.other _ h28, u₁₀.other _ h27, u₉.other _ h26]
  have k3 : ∀ r, r ≠ .r21 → r ≠ .r22 → r ≠ .r23 → r ≠ .r24 → r ≠ .r25 → s₈.gpr r = s₃.gpr r :=
    fun r h21 h22 h23 h24 h25 => by
      rw [u₈.other _ h25, u₇.other _ h24, u₆.other _ h23, u₅.other _ h22, u₄.other _ h21]
  have m₁₂ : s₁₂.mem = s₃.mem := by
    rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem]
  have rd₁₂ : s₁₂.rd = σ.rd := by
    rw [u₁₂.rd, u₁₁.rd, u₁₀.rd, u₉.rd, u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, r₃, m₂.rd, u₁.rd]
  have wr₁₂ : s₁₂.wr = σ.wr := by
    rw [u₁₂.wr, u₁₁.wr, u₁₀.wr, u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, w₃, m₂.wr, u₁.wr]
  have sp₁₂ : s₁₂.sp = σ.sp := by
    rw [u₁₂.sp, u₁₁.sp, u₁₀.sp, u₉.sp, u₈.sp, u₇.sp, u₆.sp, u₅.sp, u₄.sp, p₃, m₂.sp, u₁.sp]
  have x21 : s₁₂.gpr .r21 = W σ := by
    rw [k9 _ (by decide) (by decide) (by decide) (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
      u₆.other _ (by decide), u₅.other _ (by decide), a21]
  refine wp_li (by decide) fun s₁₃ u₁₃ => ?_
  refine WP.mono (zeros_ok hp 50 (by decide) s₁₃ (by rw [u₁₃.other _ (by decide), x21])
    (by rw [u₁₃.wr, wr₁₂]) u₁₃.gpr) fun t ⟨gt, rt, wt, pt, bt, ft⟩ => ?_
  have gT : ∀ r, r ≠ .r9 → t.gpr r = s₁₂.gpr r := fun r h => by rw [gt, u₁₃.other _ h]
  have fz : Frame [⟨W σ, 800⟩] s₃.mem t.mem := by rw [← m₁₂, ← u₁₃.mem]; exact ft
  have d8 : ∀ {d : Nat}, 800 ≤ d → d + 8 ≤ 1024 → ∀ r ∈ [(⟨W σ, 800⟩ : Region)],
      Region.Disjoint ⟨W σ + BitVec.ofNat 64 d, 8⟩ r := fun h1 h2 r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint_base _ h1 (by omega_using [h2, hW])
  refine ⟨by rw [rt, u₁₃.rd, rd₁₂], by rw [wt, u₁₃.wr, wr₁₂], by rw [pt, u₁₃.sp, sp₁₂],
    by rw [gT _ (by decide), x21], fun k hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp' => ?_, ?_, fun r hr => ?_⟩
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega_using [hk]) with rfl | rfl | rfl | rfl
    · show t.gpr .r22 = _; rw [gT _ (by decide), k9 _ (by decide) (by decide) (by decide) (by decide),
        u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), a22]
    · show t.gpr .r23 = _; rw [gT _ (by decide), k9 _ (by decide) (by decide) (by decide) (by decide),
        u₈.other _ (by decide), u₇.other _ (by decide), a23]
    · show t.gpr .r24 = _; rw [gT _ (by decide), k9 _ (by decide) (by decide) (by decide) (by decide),
        u₈.other _ (by decide), a24]
    · show t.gpr .r25 = _; rw [gT _ (by decide), k9 _ (by decide) (by decide) (by decide) (by decide), a25]
  · rw [gT _ (by decide), u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.gpr]
  · rw [gT _ (by decide), u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.gpr, u₉.other _ (by decide),
      k3 _ (by decide) (by decide) (by decide) (by decide) (by decide), e3 _ (by decide)]
    simp
  · rw [gT _ (by decide), u₁₂.other _ (by decide), u₁₁.gpr, u₁₀.other _ (by decide), u₉.other _ (by decide),
      u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), a21]
    simp
  · rw [gT _ (by decide), u₁₂.gpr]
  · refine st2_of_bytes fun k hk q hq => ?_
    rw [bt _ (by have := ba_lt (show k < 4 by omega_using [hk]) hq; simp only [lo] at this ⊢; omega_using [this, hk, hq])]
    simp [rep_nil, byteOf_zero]
  · refine Frame.trans (m₂ := s₂.mem) ?_ (Frame.trans (m₂ := s₃.mem) ?_ ?_)
    · rw [mem₂]
      exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _
        (Offset.contains_base _ (by decide) (by decide))
    · exact f₃.sub fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by decide)⟩
    · exact fz.sub fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by decide)⟩
  · obtain ⟨i, hi, rfl⟩ := mem_saved hp'
    rw [readW_frame fz (d8 (by simp only [oSave]; omega_using []) (by simp only [oSave]; omega_using [hi])),
      b₃ i hi, e2 _ (sreg_ne0 i hi)]
  · rw [readW_frame fz (d8 (by decide) (by decide)), readW_frame f₃ fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint _ (.inr (by decide)) (by decide) (by decide),
      mem₂, Mem.readW_writeW_self64]
  · rw [gT _ (kept_ne hr (by decide)), k9 _ (kept_ne hr (by decide)) (kept_ne hr (by decide))
      (kept_ne hr (by decide)) (kept_ne hr (by decide)), k3 _ (kept_ne hr (by decide)) (kept_ne hr (by decide))
      (kept_ne hr (by decide)) (kept_ne hr (by decide)) (kept_ne hr (by decide)), e3 _ (kept_ne hr (by decide))]

/-! ## A row -/

/-- After a row of the loop from `Inv σ w`. -/
structure RowPost (σ : State) (w : Nat) (t : State) : Prop where
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  sp : t.sp = σ.sp
  wreg : t.gpr .r21 = W σ
  ptr : ∀ k < 4, t.gpr (lanePtr k) = laneP σ k
  pos : t.gpr .r26 = BitVec.ofNat 64 (8 * (w + 1))
  left : t.gpr .r27 = BitVec.ofNat 64 (L σ - 8 * (w + 1))
  row : t.gpr .r28 = W σ + BitVec.ofNat 64 (16 * (w % 17) + 16)
  cnt : t.gpr .r29 = BitVec.ofNat 64 (16 - w % 17)
  st : St2 t.mem (W σ) (fun k => xorAt (Rep 136 ((msg σ k).take (8 * w))) (8 * (w % 17)) (chunk8 σ k w))
  frame : Frame (wk σ) σ.mem t.mem
  sv : ∀ p ∈ saved, t.mem.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1
  slr : t.mem.readW (W σ + BitVec.ofNat 64 oLr) 64 = σ.lr
  keep : ∀ r ∈ kept, t.gpr r = σ.gpr r

theorem row2_eq : row2 = xorPair 0 ++ ([.addi .r26 .r26 8, .addi .r28 .r28 16,
    .subi .r27 .r27 8, .subi .r29 .r29 1] : List Instr) := rfl

theorem row_ok (hp : Thash4Pre shakeFam n σ) {w : Nat} (hw : w + 1 ≤ nw σ) {s : State} (hI : Inv σ w s) :
    WP isa (.block row2) s (RowPost σ w) := by
  have hL := len_eq hp
  have hw8 : 8 * w + 8 ≤ L σ := by omega_using [hL, hw]
  have hr : w % 17 < 17 := Nat.mod_lt _ (by decide)
  rw [row2_eq]
  refine WP.block_append (WP.mono (pair_ok hp (p := 0) (by decide) hw8 hr hI.wr hI.row hI.ptr hI.pos
    (st4_of_st2 hI.st) hI.frame) fun t₁ ⟨g₁, r₁, w₁, p₁, l₁, f₁⟩ => ?_)
  have g : ∀ r, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .r12 → t₁.gpr r = s.gpr r := g₁
  refine wp_addi (by decide) (by decide) fun u₄ v₄ => wp_addi (by decide) (by decide) fun u₅ v₅ =>
    wp_subi (by decide) (by decide) fun u₆ v₆ => wp_subi (by decide) (by decide) fun u₇ v₇ => wp_nil ?_
  have hm : u₇.mem = t₁.mem := by rw [v₇.mem, v₆.mem, v₅.mem, v₄.mem]
  have fT : Frame [⟨W σ, 800⟩] s.mem u₇.mem := by rw [hm]; exact f₁
  have gk : ∀ r, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .r12 → r ≠ .r26 → r ≠ .r27 → r ≠ .r28 → r ≠ .r29 →
      u₇.gpr r = s.gpr r := fun r h9 h10 h11 h12 h26 h27 h28 h29 => by
    rw [v₇.other _ h29, v₆.other _ h27, v₅.other _ h28, v₄.other _ h26, g _ h9 h10 h11 h12]
  refine ⟨by rw [v₇.rd, v₆.rd, v₅.rd, v₄.rd, r₁, hI.rd], by rw [v₇.wr, v₆.wr, v₅.wr, v₄.wr, w₁, hI.wr],
    by rw [v₇.sp, v₆.sp, v₅.sp, v₄.sp, p₁, hI.sp], ?_, fun k hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun r hr' => ?_⟩
  · rw [gk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hI.wreg]
  · obtain ⟨h9, h10, h11, h12, h26, h27, h28, h29, -⟩ := lanePtr_ne hk
    rw [gk _ h9 h10 h11 h12 h26 h27 h28 h29, hI.ptr k hk]
  · rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.other _ (by decide), v₄.gpr,
      g _ (by decide) (by decide) (by decide) (by decide), hI.pos, ← BitVec.ofNat_add, Nat.mul_succ]
  · rw [v₇.other _ (by decide), v₆.gpr, v₅.other _ (by decide), v₄.other _ (by decide),
      g _ (by decide) (by decide) (by decide) (by decide), hI.left, Proof.Sha3.sub_ofNat (by omega_using [hw8])]
    congr 1
  · rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.gpr, v₄.other _ (by decide),
      g _ (by decide) (by decide) (by decide) (by decide), hI.row, addOf]
  · rw [v₇.gpr, v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide),
      g _ (by decide) (by decide) (by decide) (by decide), hI.cnt, Proof.Sha3.sub_ofNat (by omega_using [hr])]
    congr 1; omega_using []
  · rw [hm]
    refine st2_of_st4 l₁ fun k hk => ?_
    rcases (show k = 0 ∨ k = 1 by omega_using [hk]) with rfl | rfl <;> simp [ext]
  · exact hI.frame.trans (frame800 fT)
  · exact sv_frame hp (frame800_928 fT) hI.sv
  · exact slr_frame hp (frame800_928 fT) hI.slr
  · rw [gk _ (kept_ne hr' (by decide)) (kept_ne hr' (by decide)) (kept_ne hr' (by decide)) (kept_ne hr' (by decide))
      (kept_ne hr' (by decide)) (kept_ne hr' (by decide)) (kept_ne hr' (by decide)) (kept_ne hr' (by decide)),
      hI.keep r hr']

/-! ## The permutation -/

/-- The first pair permuted, one call of the two-way permutation. -/
theorem perm_ok (hp : Thash4Pre shakeFam n σ) {u : State} (hwr : u.wr = σ.wr) (h21 : u.gpr .r21 = W σ)
    {X : Nat → KState} (hst : St2 u.mem (W σ) X) :
    WP isa (permAt 0) u fun v => St2 v.mem (W σ) (fun k => keccakF (X k)) ∧ Frame [⟨W σ, 928⟩] u.mem v.mem ∧
      v.rd = u.rd ∧ v.wr = u.wr ∧ v.sp = u.sp ∧ (∀ r ∈ preserved, v.gpr r = u.gpr r) := by
  show WP isa (permAt (400 * 0)) u _
  refine permAt_ok hp (q := 0) (by decide) hwr h21 fun v r₁ w₁ p₁ f₁ g₁ x₁ => ⟨?_, ?_, r₁, w₁, p₁, g₁⟩
  · refine st2_of_x2 fun j hj => ?_
    have e := x₁ j hj
    rw [Nat.mul_zero, BitVec.add_zero] at e
    rw [e, st2_x2 hst hj]
  · refine f₁.sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rcases hr with rfl | rfl
    · exact Offset.sub_base _ (by decide)
    · exact Offset.sub_base (n := 128) _ (by decide)

/-! ## The loop -/

theorem body_ok (hp : Thash4Pre shakeFam n σ) {w : Nat} (hw : w + 1 ≤ nw σ) {s : State} (hI : Inv σ w s) :
    WP isa body2 s (Inv σ (w + 1)) := by
  have hL := len_eq hp
  have hw8 : 8 * w + 8 ≤ L σ := by omega_using [hL, hw]
  have hr : w % 17 < 17 := Nat.mod_lt _ (by decide)
  unfold body2
  refine WP.seq (WP.mono (row_ok hp hw hI) fun t ht => ?_)
  refine WP.ite (decide (w % 17 = 16)) (by
      rw [show isa.eval (.zero .d .r29) t = _ from eval_zero t .r29, ht.cnt, Proof.Sha3.ofNat_beq_zero (by omega_using [hr])]
      congr 1; simp only [decide_eq_decide]; omega_using [hr]) (fun hb => ?_) (fun hb => ?_)
  · have h16 : w % 17 = 16 := of_decide_eq_true hb
    unfold permuteKeep2
    refine WP.seq (WP.mono (perm_ok hp ht.wr ht.wreg ht.st) fun v ⟨lv, fv, rv, wv, pv, gv⟩ => ?_)
    refine wp_mov (by decide) fun v₁ u₁ => wp_li (by decide) fun v₂ u₂ => wp_nil ?_
    have g : ∀ r, r ≠ .r28 → r ≠ .r29 → r ∈ preserved → v₂.gpr r = t.gpr r := fun r h28 h29 hv => by
      rw [u₂.other _ h29, u₁.other _ h28, gv r hv]
    refine ⟨by rw [u₂.rd, u₁.rd, rv, ht.rd], by rw [u₂.wr, u₁.wr, wv, ht.wr], by rw [u₂.sp, u₁.sp, pv, ht.sp],
      by rw [g _ (by decide) (by decide) (by decide), ht.wreg], fun k hk => ?_,
      by rw [g _ (by decide) (by decide) (by decide), ht.pos], ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr' => ?_⟩
    · obtain ⟨-, -, -, -, -, -, h28, h29, -, -, -, -, hv⟩ := lanePtr_ne hk
      rw [g _ h28 h29 hv, ht.ptr k hk]
    · rw [g _ (by decide) (by decide) (by decide), ht.left]
    · rw [u₂.other _ (by decide), u₁.gpr, gv _ (by decide), ht.wreg, show 16 * ((w + 1) % 17) = 0 by omega_using [h16]]
      simp
    · rw [u₂.gpr, show (w + 1) % 17 = 0 by omega_using [h16]]
    · rw [u₂.mem, u₁.mem]
      exact st2_congr lv fun k _ => by rw [rep_step hw8 k, ite_eq_left h16]
    · rw [u₂.mem, u₁.mem]; exact ht.frame.trans (frame928 fv)
    · rw [u₂.mem, u₁.mem]; exact sv_frame hp fv ht.sv
    · rw [u₂.mem, u₁.mem]; exact slr_frame hp fv ht.slr
    · rw [g _ (kept_ne hr' (by decide)) (kept_ne hr' (by decide)) (kept_pres r hr'), ht.keep r hr']
  · have h16 : ¬ w % 17 = 16 := fun h => by simp [h] at hb
    refine wp_nil ⟨ht.rd, ht.wr, ht.sp, ht.wreg, ht.ptr, ht.pos, ht.left, ?_, ?_, ?_, ht.frame, ht.sv, ht.slr,
      ht.keep⟩
    · rw [ht.row, show 16 * ((w + 1) % 17) = 16 * (w % 17) + 16 by omega_using [h16]]
    · rw [ht.cnt, show 17 - (w + 1) % 17 = 16 - w % 17 by omega_using [h16, hr]]
    · exact st2_congr ht.st fun k _ => by rw [rep_step hw8 k, ite_eq_right h16]

theorem loop_ok (hp : Thash4Pre shakeFam n σ) {s : State} (hI : Inv σ 0 s) :
    WP isa (.loop body2 (.nonzero .d .r27)) s (Inv σ (nw σ)) := by
  have hL := len_eq hp
  have h0 : 0 < L σ := hp.len_pos
  have hpos : 1 ≤ nw σ := by omega_using [h0, hL]
  refine WP.loop (M := isa) (Q := Inv σ (nw σ))
    (fun (m : Nat) (t : State) => ∃ w, m = nw σ - w ∧ w + 1 ≤ nw σ ∧ Inv σ w t) ?_ (nw σ) s ⟨0, rfl, hpos, hI⟩
  rintro m t ⟨w, rfl, hw, hIw⟩
  refine WP.mono (body_ok hp hw hIw) fun t' h1 => ?_
  have hlt : L σ - 8 * (w + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (σ.gpr .r5).isLt
  have ev : isa.eval (.nonzero .d .r27) t' = some (decide (w + 1 ≠ nw σ)) := by
    rw [show isa.eval (.nonzero .d .r27) t' = _ from eval_nonzero t' .r27, h1.left]
    have := Proof.Sha3.ofNat_beq_zero hlt
    simp only [bne, this]
    congr 1; rw [← decide_not]; simp only [decide_eq_decide]; omega_using [hL, hw]
  by_cases e : w + 1 = nw σ
  · exact Or.inl ⟨by rw [ev]; simp [e], e ▸ h1⟩
  · exact Or.inr ⟨by rw [ev]; simp [e], _, by omega_using [hw, e], w + 1, rfl, by omega_using [hw, e], h1⟩

/-! ## The padding -/

theorem pad2_eq : pad2 = .li .r10 0x1f :: ((List.range 2).flatMap fun k => padL .r28 (lo 0 k)) ++
    .li .r10 0x80 :: .lsl .r10 .r10 56 :: ((List.range 2).flatMap fun k => padL .r21 (lo 16 k)) := rfl

/-- After the padding. -/
structure PadPost (σ : State) (t : State) : Prop where
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  sp : t.sp = σ.sp
  wreg : t.gpr .r21 = W σ
  ptr : ∀ k < 4, t.gpr (lanePtr k) = laneP σ k
  st : St2 t.mem (W σ) (fun k => padded (msg σ k))
  frame : Frame (wk σ) σ.mem t.mem
  sv : ∀ p ∈ saved, t.mem.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1
  slr : t.mem.readW (W σ + BitVec.ofNat 64 oLr) 64 = σ.lr
  keep : ∀ r ∈ kept, t.gpr r = σ.gpr r

theorem pad_ok (hp : Thash4Pre shakeFam n σ) {s : State} (hI : Inv σ (nw σ) s) :
    WP isa (.block pad2) s (PadPost σ) := by
  have hL := len_eq hp
  have hr : nw σ % 17 < 17 := Nat.mod_lt _ (by decide)
  have htake : ∀ k, (msg σ k).take (8 * nw σ) = msg σ k := fun k => by
    rw [List.take_of_length_le (by rw [length_msg]; omega_using [hL])]
  rw [pad2_eq]
  refine wp_li (by decide) fun s₁ u₁ => ?_
  refine WP.block_append (WP.mono (padAll_ok hp (b := .r28) (by decide) (by decide) (off := fun k => lo 0 k)
    (r := nw σ % 17) (d₀ := 0) (by omega_using [hr]) (by decide) bytes_1f (fun k hk => lo_ok 0 (by decide) k hk)
    2 (by decide) s₁ (ext s₁.mem (W σ) fun k => Rep 136 ((msg σ k).take (8 * nw σ))) u₁.gpr (by rw [u₁.wr, hI.wr]) (fun k hk => by
      rw [u₁.other _ (by decide), hI.row, addOf, la, show lo (nw σ % 17) k = 16 * (nw σ % 17) + lo 0 k by
        unfold lo; omega_using []]) (st4_of_st2 (by rw [u₁.mem]; exact hI.st)))
    fun t₁ ⟨l₁, g₁, r₁, w₁, p₁, f₁⟩ => ?_)
  refine wp_li (by decide) fun s₂ u₂ => wp_lsl (by decide) fun s₃ u₃ => ?_
  refine WP.mono (padAll_ok hp (b := .r21) (by decide) (by decide) (off := fun k => lo 16 k) (r := 16) (d₀ := 7)
    (by decide) (by decide) bytes_80 (fun k hk => lo_ok 16 (by decide) k hk) 2 (by decide) s₃
    (fun k => if k < 2 then xorByte (ext s₁.mem (W σ) (fun k => Rep 136 ((msg σ k).take (8 * nw σ))) k)
      (8 * (nw σ % 17) + 0) 0x1f else ext s₁.mem (W σ) (fun k => Rep 136 ((msg σ k).take (8 * nw σ))) k)
    (by rw [u₃.gpr, u₂.gpr]) (by rw [u₃.wr, u₂.wr, w₁, u₁.wr, hI.wr]) (fun k hk => by
      rw [u₃.other _ (by decide), u₂.other _ (by decide), g₁ _ (by decide), u₁.other _ (by decide), hI.wreg])
    (by rw [u₃.mem, u₂.mem]; exact l₁))
    fun t₂ ⟨l₂, g₂, r₂, w₂, p₂, f₂⟩ => ?_
  have g : ∀ r, r ≠ .r9 → r ≠ .r10 → t₂.gpr r = s.gpr r := fun r h9 h10 => by
    rw [g₂ _ h9, u₃.other _ h10, u₂.other _ h10, g₁ _ h9, u₁.other _ h10]
  have fT : Frame [⟨W σ, 800⟩] s.mem t₂.mem := by
    rw [u₁.mem] at f₁; rw [u₃.mem, u₂.mem] at f₂; exact f₁.trans f₂
  refine ⟨by rw [r₂, u₃.rd, u₂.rd, r₁, u₁.rd, hI.rd], by rw [w₂, u₃.wr, u₂.wr, w₁, u₁.wr, hI.wr],
    by rw [p₂, u₃.sp, u₂.sp, p₁, u₁.sp, hI.sp], by rw [g _ (by decide) (by decide), hI.wreg], fun k hk => ?_, ?_,
    hI.frame.trans (frame800 fT), sv_frame hp (frame800_928 fT) hI.sv, slr_frame hp (frame800_928 fT) hI.slr,
    fun r hr' => by rw [g _ (kept_ne hr' (by decide)) (kept_ne hr' (by decide)), hI.keep r hr']⟩
  · obtain ⟨h9, h10, -⟩ := lanePtr_ne hk
    rw [g _ h9 h10, hI.ptr k hk]
  · refine st2_of_st4 l₂ fun k hk => ?_
    simp only [ext, hk, ite_true]
    rw [htake, padded, length_msg, hL, show 8 * 16 + 7 = 135 from rfl,
      show 8 * nw σ % 136 = 8 * (nw σ % 17) + 0 by omega_using []]

/-! ## Correctness -/

theorem final_eq (n : Nat) : extractPair n 0 ++ restore =
    extractPair n 0 ++ (([.load .d .r0 .r21 oLr, .mtlr .r0] : List Instr) ++
    (((List.range 8).map fun i => .load .d (sreg (i + 1)) .r21 (oSave + 8 * (i + 1))) ++
    ([.load .d .r21 .r21 oSave] : List Instr))) := by
  rw [restore_eq]

theorem correct (hp : Thash4Pre shakeFam n σ) (hn : n ≤ 32) (hn8 : n % 8 = 0) :
    WP isa (thash2 n) σ fun s' => abiPreserved σ s' ∧ (thash1Contract shakeFam n).post σ s' := by
  unfold thash2
  refine WP.seq (WP.mono (pro_ok hp) fun s₁ h₁ => WP.seq (WP.mono (loop_ok hp h₁) fun s₂ h₂ =>
    WP.seq (WP.mono (pad_ok hp h₂) fun s₃ h₃ => WP.seq ?_)))
  refine WP.mono (perm_ok hp h₃.wr h₃.wreg h₃.st) fun s₄ ⟨l₄, f₄, r₄, w₄, p₄, g₄⟩ => ?_
  rw [final_eq]
  have ptr₄ : ∀ k < 4, s₄.gpr (lanePtr k) = laneP σ k := fun k hk => by
    rw [g₄ _ (lanePtr_ne hk).2.2.2.2.2.2.2.2.2.2.2.2, h₃.ptr k hk]
  have x21₄ : s₄.gpr .r21 = W σ := by rw [g₄ _ (by decide), h₃.wreg]
  have wr₄ : s₄.wr = σ.wr := by rw [w₄, h₃.wr]
  refine WP.block_append (WP.mono (extractPair_ok hp hn hn8 (p := 0) (by decide) (n / 8) (Nat.le_refl _) s₄ x21₄
    ptr₄ wr₄ (st4_of_st2 l₄)) fun s₆ ⟨g₆, r₆, w₆, p₆, o₆, o₆', f₆⟩ => ?_)
  have g₆' : ∀ g, g ≠ .r9 → g ≠ .r10 → s₆.gpr g = s₄.gpr g := g₆
  have rd6 : ∀ {d : Nat}, d + 8 ≤ 1024 → s₆.mem.readW (W σ + BitVec.ofNat 64 d) 64 =
      s₄.mem.readW (W σ + BitVec.ofNat 64 d) 64 := fun hd => readW_outs hp hd (.inl f₆)
  have sv₆ : ∀ i < 9, s₆.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = σ.gpr (sreg i) := fun i hi => by
    rw [rd6 (by simp only [oSave]; omega_using [hi])]
    exact sv_frame hp f₄ h₃.sv (sreg i, oSave + 8 * i) (by rw [saved_eq]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  have slr₆ : s₆.mem.readW (W σ + BitVec.ofNat 64 oLr) 64 = σ.lr := by
    rw [rd6 (by decide)]; exact slr_frame hp f₄ h₃.slr
  have x21₆ : s₆.gpr .r21 = W σ := by rw [g₆' _ (by decide) (by decide), x21₄]
  have wr₆ : s₆.wr = σ.wr := by rw [w₆, wr₄]
  refine WP.block_append (wp_ldL (a := W σ + BitVec.ofNat 64 oLr) (by decide) (by decide) (by rw [x21₆])
    (rw_work hp wr₆ (d := oLr) (k := 8) (by decide)) fun s₇ u₇ _ => wp_mtlr fun s₈ e₁ e₂ e₃ e₄ e₅ e₆ => wp_nil ?_)
  have lr₈ : s₈.lr = σ.lr := by rw [e₆, u₇.gpr, slr₆]
  refine WP.block_append (WP.mono (restores_ok hp 8 (Nat.le_refl _) s₈ (by rw [e₁, u₇.other _ (by decide), x21₆])
    (by rw [e₄, u₇.wr, wr₆]) (by rw [e₂, u₇.mem]; exact sv₆)) fun s₉ ⟨a₉, k₉, m₉, r₉, w₉, p₉, l₉⟩ => ?_)
  refine wp_ldL (a := W σ + BitVec.ofNat 64 oSave) (by decide) (by decide)
    (by rw [k₉ _ fun i hi e => sreg_ne i hi e.symm, e₁, u₇.other _ (by decide), x21₆])
    (by rw [r₉, w₉, e₃, e₄, u₇.rd, u₇.wr, r₆, r₄, h₃.rd, wr₆]; exact rw_work hp rfl (d := oSave) (k := 8) (by decide))
    fun s₁₀ u₁₀ lr₁₀ => wp_nil ?_
  have hm : s₁₀.mem = s₆.mem := by rw [u₁₀.mem, m₉, e₂, u₇.mem]
  -- the registers
  have kg : ∀ g, g ≠ .r9 → g ≠ .r10 → g ≠ .r21 → g ≠ .r0 → (∀ i < 8, g ≠ sreg (i + 1)) → g ∈ preserved →
      s₁₀.gpr g = s₃.gpr g := fun g h9 h10 h21 h0 hs hv => by
    rw [u₁₀.other _ h21, k₉ _ hs, e₁, u₇.other _ h0, g₆' _ h9 h10, g₄ _ hv]
  have kk : ∀ r ∈ kept, s₁₀.gpr r = σ.gpr r := fun r hr => by
    have hs : ∀ i < 8, r ≠ sreg (i + 1) := fun i hi e => by
      subst e; revert hr; revert i; decide
    rw [kg _ (kept_ne hr (by decide)) (kept_ne hr (by decide)) (kept_ne hr (by decide)) (kept_ne hr (by decide))
      hs (kept_pres r hr), h₃.keep r hr]
  refine ⟨⟨fun r hr => ?_, by rw [u₁₀.sp, p₉, e₅, u₇.sp, p₆, p₄, h₃.sp], by rw [lr₁₀, l₉, lr₈]⟩, fun _ => ?_, ?_⟩
  · simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact kk _ (by decide)
    · exact kk _ (by decide)
    · exact kk _ (by decide)
    · exact kk _ (by decide)
    · exact kk _ (by decide)
    · exact kk _ (by decide)
    · exact kk _ (by decide)
    · exact kk _ (by decide)
    · rw [u₁₀.gpr, m₉, e₂, u₇.mem]; exact sv₆ 0 (by decide)
    · rw [u₁₀.other _ (by decide)]; exact a₉ 0 (by decide)
    · rw [u₁₀.other _ (by decide)]; exact a₉ 1 (by decide)
    · rw [u₁₀.other _ (by decide)]; exact a₉ 2 (by decide)
    · rw [u₁₀.other _ (by decide)]; exact a₉ 3 (by decide)
    · rw [u₁₀.other _ (by decide)]; exact a₉ 4 (by decide)
    · rw [u₁₀.other _ (by decide)]; exact a₉ 5 (by decide)
    · rw [u₁₀.other _ (by decide)]; exact a₉ 6 (by decide)
    · rw [u₁₀.other _ (by decide)]; exact a₉ 7 (by decide)
    · exact kk _ (by decide)
    · exact kk _ (by decide)
  · rw [hm]
    exact bytes_out hp hn o₆ hn8 _ (by show (if 0 < 2 then _ else _) = _; rw [ite_eq_left (by decide)]; rfl)
  · rw [hm]
    have sub : ∀ (rs : List Region), (∀ r ∈ rs, r ∈ thash4Changes n σ) → ∀ {m m'}, Frame rs m m' →
        Frame (thash4Changes n σ) m m' := fun rs h _ _ f => f.mono h
    have wkm : ∀ r ∈ wk σ, r ∈ thash4Changes n σ := fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact List.mem_append_right _ List.mem_cons_self
    refine (sub _ wkm h₃.frame).trans ((sub _ wkm (frame928 f₄)).trans (sub _ ?_ f₆))
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact List.mem_append_left _ (out_mem (by decide))
    · exact List.mem_append_left _ (out_mem (by decide))

end VG.Proof.SlhDsa.PPC64LE.Thash2
