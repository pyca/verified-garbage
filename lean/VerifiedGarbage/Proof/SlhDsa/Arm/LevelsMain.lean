module

public import VerifiedGarbage.Proof.Framework.Arm.CodeFp
meta import VerifiedGarbage.Proof.Framework.Arm.CodeFp
public import VerifiedGarbage.Proof.SlhDsa.Arm.LevelsHeight
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas

-- separate module: `LevelsCT` runs the taint analysis, which needs a `meta import` of each of its imports;
-- keeping the correctness proofs here keeps them out of that.

/-!
# SLH-DSA on ARMv7: `levels` meets its contract

As on AArch64 (`Proof/SlhDsa/AArch64/LevelsMain.lean`): the loop of the
heights (`heights_ok`), the restore of the caller's registers, and the whole
function (`levels_correct`): from a state satisfying `levelsContract`'s
precondition, it returns in a state satisfying its postcondition, keeping
what the calling convention keeps.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Levels

open VG VG.Arm VG.Arm.Steps VG.Proof.SlhDsa.Arm.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm

variable {p : Params} {σ : State} {S AU : BitVec 32} {c h z₀ : Nat} {pkSeed a16 : List Byte}

/-! ## The heights -/

theorem pow_eq_one {k : Nat} : 2 ^ k = 1 ↔ k = 0 := by
  constructor
  · intro e; rcases Nat.eq_zero_or_pos k with h | h
    · exact h
    · have := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp h); omega_using [this, e]
  · intro e; rw [e]

theorem heights_ok (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) (T : Thash4Impl p.family p.n) (name : String)
    {u : State} (hI : HI hE 0 u) :
    WP isa (.loop (Tree.heightBody ⟨p.n, p.len⟩ name T.code) .ne) u (HI hE h) := by
  have h1 := hE.h_pos
  refine WP.loop (M := isa) (Inv := fun m v => ∃ r, m = h - r ∧ r < h ∧ HI hE r v) (fun m v hv => ?_) h u
    ⟨0, by omega_using [], by omega_using [h1], hI⟩
  obtain ⟨r, rfl, hr, hv⟩ := hv
  refine WP.mono (height_ok hE hz T name hr hv) fun v' ⟨hv', hz'⟩ => ?_
  by_cases e : r + 1 = h
  · subst e
    exact Or.inl ⟨by show some (!v'.z) = _; rw [hz', decide_eq_true (pow_eq_one.mpr (by omega_using []))]; rfl, hv'⟩
  · exact Or.inr ⟨by
      show some (!v'.z) = _
      rw [hz', decide_eq_false (fun h' => e (by have := pow_eq_one.mp h'; omega_using [this, hr]))]; rfl,
      h - (r + 1), by omega_using [hr, e], r + 1, rfl, by omega_using [hr, e], hv'⟩

/-! ## The epilogue -/

theorem restore_ok (hE : Entry p σ S AU c h z₀ pkSeed a16) {t : State} (hb : Base hE t) {Q : State → Prop}
    (k : ∀ t', t'.mem = t.mem → t'.sp = t.sp → (∀ r ∈ preserved, r ≠ .r11 → t'.gpr r = σ.gpr r) → Q t') :
    WP isa (.block (restoreRegs 3 Tree.saved)) t Q := by
  have hfit := hE.scr_fit
  have hlen : Tree.saved.length = 8 := rfl
  refine WP.mono (restoreRegsAt_ok (s := t) (o := 1216) (rs := Tree.saved) (by decide) (by decide)
    (by rw [hb.r4, hlen]; omega_using [hfit]) (by rw [hb.r4, hb.rd, hb.wr, hlen]; exact hE.inScr' rfl (by decide)))
    fun t' rp => k t' rp.mem rp.keep.sp fun r hr h11 => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show r ∈ Tree.saved by revert r; decide)
  rw [rp.regs i hi, hb.r4, ← at'_add, show 1216 + 4 * i = Layout.oSave 3 i from (oSave3_eq i).symm,
    hb.saved i (by rw [hlen] at hi; exact hi), saved_getD hi]

/-! ## The whole function -/

theorem getD_nodesAt (m : Mem) (a : Addr) {i : Nat} (hi : i < c) :
    (nodesAt p m a c).getD i [] = bytesAt m (a + BitVec.ofNat 64 (i * p.n)) p.n := by
  simp [nodesAt, List.getD_eq_getElem?_getD, hi]

/-- The heights' invariant at the first height, from the state after the alignment. -/
theorem hi0 (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) {u : State} (hs : SH hE z₀ u) : HI hE 0 u := by
  have hn := hz.n32
  have hcnt := hE.cnt
  refine ⟨hs.base, by rw [hs.r6, Nat.zero_mul]; exact (BitVec.add_zero AU).symm, by rw [hs.r7, Nat.add_zero],
    by rw [hs.r8, Nat.sub_zero, hcnt], by rw [hs.r10, Nat.add_zero], by rw [hs.r5, Nat.add_zero],
    by rw [Nat.add_zero]; exact hs.v5, fun i hi => ?_, fun r' hr' => ?_⟩
  · have hic : i < c := by rw [hcnt]; omega_using [hi]
    have hf₁ := node_fit hE (i := i) (by omega_using [hic])
    rw [bytesAt_frame hs.fr (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx
        exact dscr (Or.inr (by rw [oN_eq]; omega_using [])) (by omega_using [hf₁]) (by decide)) (by omega_using [hn]),
      up, upNodes, L0, getD_nodesAt _ _ hic, ofNat_add']
  · rw [ite_eq_right (Nat.not_lt_zero _)]
    exact bytesAt_frame hs.fr (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      exact hE.dAU (path_le (p := p) hr') (by rw [oSigTmp_eq]; decide)) (by omega_using [hn])

/-- What `levels` does, from the entry state `σ`. -/
structure LevelsPost (hE : Entry p σ S AU c h z₀ pkSeed a16) (t : State) : Prop where
  cs : ∀ r ∈ preserved, r ≠ .r11 → t.gpr r = σ.gpr r
  sp : t.sp = σ.sp
  frame : Frame (lch p S AU c h) σ.mem t.mem
  env : Env p t.mem S pkSeed a16
  top : bytesAt t.mem (at' S Layout.oN) p.n = (up p σ S c z₀ pkSeed a16 h).getD 0 []
  auth : ∀ r < h, bytesAt t.mem (State.addr AU + BitVec.ofNat 64 (r * p.n)) p.n =
    xorB (oldA p σ AU r) (pick p.n (up p σ S c z₀ pkSeed a16 r) (capB σ S / 2 ^ (z₀ + r)) (idxA σ S) (z₀ + r))

theorem levels_wp (hE : Entry p σ S AU c h z₀ pkSeed a16) (hz : NFam p) (T : Thash4Impl p.family p.n) (name : String) :
    WP isa (Tree.levels ⟨p.n, p.len⟩ name T.code) σ (LevelsPost hE) := by
  refine WP.seq (WP.mono (pro_ok hE) fun t₁ h₁ => ?_)
  refine WP.seq (WP.mono (align_ok hE h₁) fun t₂ h₂ => ?_)
  refine WP.seq (WP.mono (heights_ok hE hz T name (hi0 hE hz h₂)) fun t₃ h₃ => ?_)
  refine restore_ok hE h₃.base fun t₄ m₄ sp₄ cs₄ => ⟨cs₄, by rw [sp₄]; exact h₃.base.sp,
    by rw [m₄]; exact h₃.base.frame, by rw [m₄]; exact h₃.base.env hz, ?_, fun r hr => ?_⟩
  · have := h₃.nodes 0 (by rw [Nat.sub_self]; decide)
    rw [Nat.zero_mul, Nat.add_zero] at this
    rw [m₄]; exact this
  · rw [m₄, h₃.auth r hr, ite_eq_left hr]

/-- The entry facts of a state of the precondition. -/
theorem entry_of {s : State} (h : (levelsContract p).pre s) :
    ∃ pkSeed a16, Entry p s (s.gpr .r0) (s.gpr .r3) (s.gpr .r1).toNat (heightsOf s) (s.gpr .r2).toNat pkSeed a16 := by
  obtain ⟨hreg, ⟨pkSeed, a16, henv⟩, h1, hle, hcnt, hcap, v0, v1, v4⟩ := h
  exact ⟨pkSeed, a16, rfl, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq],
    rfl, hreg, henv, h1, hle, hcnt, hcap, v0, v1, v4⟩

/-- `levels` writes `r11` only if `thash4` does. -/
theorem levels_fp (L : Layout) (name : String) {t4 : Prog isa} (h : noFp t4 = true) :
    noFp (Tree.levels L name t4) = true := by
  code_fp

/-- The first part of `Verified`: from every state of the precondition,
`levels` returns, keeping what the calling convention keeps, in a state of
the postcondition. -/
theorem levels_correct (hz : NFam p) (T : Thash4Impl p.family p.n) (name : String) :
    ∀ s, (levelsContract p).pre s → ∃ t s', Exec isa (Tree.levels ⟨p.n, p.len⟩ name T.code) s t s' ∧
      abiPreserved s s' ∧ (levelsContract p).post s s' := by
  intro s hpre
  obtain ⟨pkSeed, a16, hE⟩ := entry_of hpre
  obtain ⟨t, s', he, q⟩ := levels_wp hE hz T name
  refine ⟨t, s', he, ⟨regs_fp q.cs (Exec.fp (levels_fp _ name T.fp) he), q.sp⟩, ?_⟩
  intro pkSeed' a16' henv'
  have e₁ : pkSeed' = pkSeed := by rw [← henv'.seedA 0 (by decide), hE.env.seedA 0 (by decide)]
  have e₂ : a16' = a16 := by rw [← henv'.adrsA 0 (by decide), hE.env.adrsA 0 (by decide)]
  subst e₁ e₂
  exact ⟨q.env, q.top, fun r hr => q.auth r hr, q.frame⟩

end VG.Proof.SlhDsa.Arm.Levels
