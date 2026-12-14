module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.LevelsHeight
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas

-- separate module: `LevelsCT` runs the taint analysis, which needs a `meta import` of each of its imports;
-- keeping the correctness proofs here keeps them out of that.

/-!
# SLH-DSA on PPC64LE: `levels` meets its contract

As on AArch64 (`Proof/SlhDsa/AArch64/LevelsMain.lean`): the loop of the
heights (`heights_ok`), the restore of the caller's registers and return
address, and the whole
function (`levels_correct`): from a state satisfying `levelsContract`'s
precondition, it returns in a state satisfying its postcondition, keeping
what the calling convention keeps.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Levels

open VG VG.PPC64LE VG.Proof.SlhDsa.PPC64LE.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE

variable {p : Params} {σ : State} {S AU : Addr} {idx c h z₀ : Nat} {pkSeed a16 : List Byte}

/-! ## The heights -/

theorem pow_eq_one {k : Nat} : 2 ^ k = 1 ↔ k = 0 := by
  constructor
  · intro e; rcases Nat.eq_zero_or_pos k with h | h
    · exact h
    · have := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp h); omega_using [this, e]
  · intro e; rw [e]

theorem heights_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String)
    {u : State} (hI : HI hE 0 u) :
    WP isa (.loop (Tree.heightBody ⟨p.n, p.len⟩ name T.code) (.nonzero .d .r9)) u (HI hE h) := by
  have hh := hE.h_le
  have h1 := hE.h_pos
  refine WP.loop (M := isa) (Inv := fun m v => ∃ r, m = h - r ∧ r < h ∧ HI hE r v) (fun m v hv => ?_) h u
    ⟨0, by omega_using [], by omega_using [h1], hI⟩
  obtain ⟨r, rfl, hr, hv⟩ := hv
  refine WP.mono (height_ok hE hz T name hr hv) fun v' ⟨hv', h9⟩ => ?_
  have hp : 2 ^ (h - (r + 1)) < 2 ^ 64 := by
    have := pow_lt (h := h) (r := r + 1) (by omega_using [hh]); omega_using [this]
  have ev := eval_nz h9 hp (by decide)
  by_cases e : r + 1 = h
  · subst e
    exact Or.inl ⟨by rw [ev, decide_eq_true (pow_eq_one.mpr (by omega_using []))]; rfl, hv'⟩
  · exact Or.inr ⟨by rw [ev, decide_eq_false (fun h' => e (by have := pow_eq_one.mp h'; omega_using [this, hr]))]; rfl,
      h - (r + 1), by omega_using [hr, e], r + 1, rfl, by omega_using [hr, e], hv'⟩

/-! ## The epilogue -/

theorem restore_eq3 : restoreRegs 3 Tree.saved = restoreRegsAt 1408 Tree.saved ++ [] := (List.append_nil _).symm

theorem saved_of : ∀ r ∈ preserved, r ∉ KR → r ∈ Tree.saved := by decide

theorem restore_ok (hE : Entry p σ S AU idx c h z₀ pkSeed a16) {t : State} (hb : Base hE t) {Q : State → Prop}
    (k : ∀ t', t'.mem = t.mem → t'.sp = t.sp → t'.lr = σ.lr → (∀ r ∈ preserved, t'.gpr r = σ.gpr r) → Q t') :
    WP isa (.block (restoreRegs 3 Tree.saved)) t Q := by
  rw [restore_eq3]
  refine restoreRegsAt_ok (by decide) ⟨by decide, by decide⟩
    (by rw [hb.r19]; exact hE.inScr' hb.wr (by decide)) fun t' o' hlr hv => ?_
  rw [hb.r19] at hlr hv
  refine WP.block_nil (k t' o'.mem o'.sp ?_ fun r hr => ?_)
  · rw [hlr]
    have := hb.saved 9 (by decide)
    rw [sv, ite_eq_right (by decide)] at this
    exact this
  · by_cases hk : r ∈ KR
    · rw [o'.gpr r (fun h' => absurd h' ((by decide : ∀ x ∈ KR, x ∉ Reg.r0 :: Tree.saved) r hk)), hb.keep r hk]
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (saved_of r hr hk)
      rw [hv i hi]
      have h9 : i < 9 := by have : Tree.saved.length = 9 := rfl; omega_using [hi, this]
      have := hb.saved i (by omega_using [h9])
      rw [sv, ite_eq_left h9, ← saved_getD hi] at this
      exact this

/-! ## The whole function -/

theorem getD_nodesAt (m : Mem) (a : Addr) {i : Nat} (hi : i < c) :
    (nodesAt p m a c).getD i [] = bytesAt m (a + BitVec.ofNat 64 (i * p.n)) p.n := by
  simp [nodesAt, List.getD_eq_getElem?_getD, hi]

/-- The heights' invariant at the first height, from the state after the alignment. -/
theorem hi0 (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p) {u : State} (hs : SH hE z₀ u) : HI hE 0 u := by
  have hn := hz.n32
  have hcnt := hE.cnt
  have hfit := hE.nodes_fit
  refine ⟨hs.base, by rw [hs.r21, Nat.zero_mul, add0], by rw [hs.r22, Nat.add_zero], by rw [hs.r23, Nat.sub_zero, hcnt],
    by rw [hs.r25, Nat.add_zero], by rw [hs.r26, Nat.add_zero], by rw [hs.r27, Nat.add_zero], fun i hi => ?_, fun r' hr' => ?_⟩
  · have hic : i < c := by rw [hcnt]; omega_using [hi]
    have hf₁ := node_fit hE (i := i) (by omega_using [hic])
    rw [bytesAt_frame hs.fr (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx
        exact dscr (Or.inr (by rw [oN_eq]; omega_using [])) (by omega_using [hf₁]) (by decide)) (by omega_using [hn]),
      up, upNodes, L0, getD_nodesAt _ _ hic, ofNat_add']
  · rw [ite_eq_right (Nat.not_lt_zero _)]
    have hl : r' * p.n + p.n ≤ h * p.n := by
      have := Nat.mul_le_mul_right p.n (show r' + 1 ≤ h by omega_using [hr']); rwa [Nat.succ_mul] at this
    exact bytesAt_frame hs.fr (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      exact hE.dAU hl (by rw [oSigTmp_eq]; decide)) (by omega_using [hn])

/-- What `levels` does, from the entry state `σ`. -/
structure LevelsPost (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (t : State) : Prop where
  cs : ∀ r ∈ preserved, t.gpr r = σ.gpr r
  sp : t.sp = σ.sp
  lr : t.lr = σ.lr
  frame : Frame (lch p S AU c h σ.sp) σ.mem t.mem
  env : Env p t.mem S pkSeed a16
  top : bytesAt t.mem (at' S Layout.oN) p.n = (up p σ S c z₀ pkSeed a16 h).getD 0 []
  auth : ∀ r < h, bytesAt t.mem (AU + BitVec.ofNat 64 (r * p.n)) p.n =
    xorB (oldA p σ AU r) (pick p.n (up p σ S c z₀ pkSeed a16 r) (capB σ S / 2 ^ (z₀ + r)) idx (z₀ + r))

theorem levels_wp (hE : Entry p σ S AU idx c h z₀ pkSeed a16) (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) :
    WP isa (Tree.levels ⟨p.n, p.len⟩ name T.code) σ (LevelsPost hE) := by
  refine WP.seq (WP.mono (pro_ok hE) fun t₁ h₁ => ?_)
  refine WP.seq (WP.mono (align_ok hE h₁) fun t₂ h₂ => ?_)
  refine WP.seq (WP.mono (heights_ok hE hz T name (hi0 hE hz h₂)) fun t₃ h₃ => ?_)
  refine restore_ok hE h₃.base fun t₄ m₄ sp₄ lr₄ cs₄ => ⟨cs₄, by rw [sp₄]; exact h₃.base.sp, lr₄,
    by rw [m₄]; exact h₃.base.frame, by rw [m₄]; exact h₃.base.env hz, ?_, fun r hr => ?_⟩
  · have := h₃.nodes 0 (by rw [Nat.sub_self]; decide)
    rw [Nat.zero_mul, Nat.add_zero] at this
    rw [m₄]; exact this
  · rw [m₄, h₃.auth r hr, ite_eq_left hr]

/-- The entry facts of a state of the precondition. -/
theorem entry_of {s : State} (h : (levelsContract p).pre s) :
    ∃ pkSeed a16, Entry p s (s.gpr .r3) (s.gpr .r7) (s.gpr .r8).toNat (s.gpr .r5).toNat (heightsOf s) (s.gpr .r6).toNat
      pkSeed a16 := by
  obtain ⟨hreg, ⟨pkSeed, a16, henv⟩, hr4, h1, hle, hcnt, hcap, hidx, v0, v1, v2, v3⟩ := h
  exact ⟨pkSeed, a16, rfl, hr4, by simp, by simp, rfl, by simp, hreg, henv, h1, hle, hcnt, hcap, hidx, v0, v1, v2, v3⟩

/-- The first part of `Verified`: from every state of the precondition,
`levels` returns, keeping what the calling convention keeps, in a state of
the postcondition. -/
theorem levels_correct (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) :
    ∀ s, (levelsContract p).pre s → ∃ t s', Exec isa (Tree.levels ⟨p.n, p.len⟩ name T.code) s t s' ∧
      abiPreserved s s' ∧ (levelsContract p).post s s' := by
  intro s hpre
  obtain ⟨pkSeed, a16, hE⟩ := entry_of hpre
  have hr4 := hE.r4
  obtain ⟨t, s', he, q⟩ := levels_wp hE hz T name
  refine ⟨t, s', he, ⟨q.cs, q.sp, q.lr⟩, ?_⟩
  intro pkSeed' a16' henv'
  have e₁ : pkSeed' = pkSeed := by rw [← henv'.seedA 0 (by decide), hE.env.seedA 0 (by decide)]
  have e₂ : a16' = a16 := by rw [← henv'.adrsA 0 (by decide), hE.env.adrsA 0 (by decide)]
  subst e₁ e₂
  refine ⟨q.env, ?_, fun r hr => ?_, ?_⟩
  · rw [hr4]; exact q.top
  · rw [q.auth r hr, hr4]
  · rw [hr4]; exact q.frame

end VG.Proof.SlhDsa.PPC64LE.Levels
