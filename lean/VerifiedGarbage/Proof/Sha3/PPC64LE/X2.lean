module

public import VerifiedGarbage.Proof.Sha3.PPC64LE.X2Round
public import VerifiedGarbage.Proof.Sha3.X2Contract
public import VerifiedGarbage.TCB.PPC64LE.Target
public import VerifiedGarbage.Proof.Framework.PPC64LE.Spill
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Interleave
import VerifiedGarbage.Proof.Framework.PPC64LE.VWords
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Sha3.RcLit
import VerifiedGarbage.Proof.Sha3.PPC64LE.X2Lit
public import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Sha3.PPC64LE.X2Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.Sha3.PPC64LE.X2

/-!
# Keccak-f[1600] on two interleaved states on PPC64LE

`vg_keccak_f1600_x2` (`Impl/Sha3/PPC64LE/X2.lean`) meets `x2K`: each round's
θ, ρ, π and χ by the kernel's evaluation of its code (`X2Round.lean`), ι by
the round constants' table, twelve iterations of two rounds, and the lanes
loaded from and stored to the interleaved states.
-/

@[expose] public section

namespace VG.Proof.Sha3.PPC64LE.X2

open VG VG.PPC64LE VG.Proof.Sha3.Forms
open VG.Impl.Sha3.PPC64LE.X2
open VG.Spec.Sha3 (keccakF rnd RC)
open VG.Proof.Sha3 (stateX2At)

/-! ## ι -/

theorem rcWords_get : ∀ k < 24, rcWords.getD (2 * k) 0 = RC (23 - k) ∧ rcWords.getD (2 * k + 1) 0 = RC (23 - k) ∧
    2 * k + 2 ≤ rcWords.length := by
  lit_decide

theorem homes_ne : ∀ i < 25, home i ≠ .v .v16 ∧ (i ≠ 0 → home i ≠ .f .vs0) := by decide

theorem home0 : home 0 = .f .vs0 := rfl

theorem iota_ok {s : State} {A B : Spec.Sha3.State} {k : Nat} (hk : k < 24) (hp : Pairs s (core A) (core B))
    (h7 : s.gpr .r7 = s.syms rcSym) (h8 : s.gpr .r8 = BitVec.ofNat 64 (16 * k)) :
    ∃ s', runBlock isa iota s = some s' ∧ Pairs s' (rnd A (23 - k)) (rnd B (23 - k)) ∧ OnlyX s s' := by
  obtain ⟨g0, g1, gl⟩ := rcWords_get k hk
  have hto : (s.gpr .r8).toNat = 16 * k := by rw [h8, BitVec.toNat_ofNat]; omega
  have e₁ : exec (.lxvd2xTbl .v16 .r7 .r8 rcSym rcWords) s =
      some (s.writeX (.v .v16) (RC (23 - k) ++ RC (23 - k))) := by
    have hcond : Reg.r7 ≠ Reg.r0 ∧ s.gpr .r7 = s.syms rcSym ∧ 16 * k % 8 = 0 ∧ 16 * k / 8 + 2 ≤ rcWords.length :=
      ⟨by decide, h7, by omega, by rw [show 16 * k / 8 = 2 * k by omega]; exact gl⟩
    simp only [exec, hto]
    split
    · rw [show 16 * k / 8 = 2 * k by omega, g0, g1]; rfl
    · exact absurd hcond ‹_›
  let s₁ := s.writeX (.v .v16) (RC (23 - k) ++ RC (23 - k))
  refine ⟨s₁.writeX (home 0) (lres s₁ .xor (home 0) (.v .v16)), ?_, fun i hi => ?_,
    (OnlyX.writeX ..).trans (OnlyX.writeX ..)⟩
  · simp only [iota, xx, home0, runBlock_cons, e₁, runStep_some, exec_xx, runBlock_nil]; rfl
  · obtain ⟨n16, n0⟩ := homes_ne i hi
    have r₁ : ∀ x, x ≠ .v .v16 → s₁.readX x = s.readX x := fun x hx => by
      simp only [s₁, readX_writeX, hx, ite_false]
    rw [Forms.rnd_core A _ hi, Forms.rnd_core B _ hi]
    by_cases h0 : i = 0
    · subst h0
      simp only [ite_true, readX_writeX, lres, home0, ite_true]
      rw [r₁ _ (by decide)]
      simp only [s₁, readX_writeX, ite_true, vdword_xor, vdword_append0, vdword_append1]
      rw [← home0, (hp 0 (by decide)).1, (hp 0 (by decide)).2]
      exact ⟨rfl, rfl⟩
    · simp only [h0, ite_false, readX_writeX, home0, n0 h0, r₁ _ n16]
      exact hp i hi

/-! ## A round, and the loop -/

/-- The first `j` rounds. -/
def iterR (j : Nat) (A : Spec.Sha3.State) : Spec.Sha3.State := (List.range j).foldl rnd A

theorem iterR_succ (j : Nat) (A : Spec.Sha3.State) : iterR (j + 1) A = rnd (iterR j A) j := by
  simp only [iterR, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem write_write_only {s t u : State} {d : Reg} {x y : BitVec 64}
    (ht : OnlyX (s.write d x) t) (hu : OnlyX (t.write d y) u) : OnlyX (s.write d y) u := by
  obtain ⟨v, f, rfl⟩ := ht
  obtain ⟨v', f', rfl⟩ := hu
  refine ⟨v', f', ?_⟩
  simp only [State.write, State.mk.injEq, and_true]
  funext r
  by_cases h : r = d <;> simp [h]

theorem cfg_r8 : (∀ p ∈ cfg.bases, p.1 ≠ .r8) ∧ cfg.offs.lookup .r8 = none := by decide

theorem CfgOk.write8 {s : State} (hc : CfgOk cfg s) (x : BitVec 64) : CfgOk cfg (s.write .r8 x) := by
  obtain ⟨hb, ho⟩ := hc
  have u := Upd.write s .r8 x
  refine ⟨fun p hp => ?_, fun b o hl => ?_⟩
  · rw [u.other _ (cfg_r8.1 p hp)]; exact hb p hp
  · have hb8 : b ≠ .r8 := by rintro rfl; rw [cfg_r8.2] at hl; cases hl
    rw [u.other _ hb8]; exact ho b o hl

/-- Where the loop is: the state on entry with `r8` at `x`, and other
vector-scalar registers. -/
def At (s₀ : State) (x : BitVec 64) (t : State) : Prop := OnlyX (s₀.write .r8 x) t

theorem At.trans {s₀ t u : State} {x : BitVec 64} (h : At s₀ x t) (o : OnlyX t u) : At s₀ x u :=
  OnlyX.trans h o

theorem At.gpr {s₀ t : State} {x : BitVec 64} (h : At s₀ x t) (r : Reg) (hr : r ≠ .r8) :
    t.gpr r = s₀.gpr r := by
  obtain ⟨v, f, rfl⟩ := h; exact (Upd.write s₀ .r8 x).other r hr

theorem At.gpr8 {s₀ t : State} {x : BitVec 64} (h : At s₀ x t) : t.gpr .r8 = x := by
  obtain ⟨v, f, rfl⟩ := h; exact (Upd.write s₀ .r8 x).gpr

theorem At.cfg {s₀ t : State} {x : BitVec 64} (h : At s₀ x t) (hc : CfgOk cfg s₀) : CfgOk cfg t :=
  (hc.write8 x).only h

theorem At.syms {s₀ t : State} {x : BitVec 64} (h : At s₀ x t) : t.syms = s₀.syms := by
  obtain ⟨v, f, rfl⟩ := h; rfl

theorem sub16 {j : Nat} (hj : j < 24) :
    BitVec.ofNat 64 (16 * (24 - j)) - BitVec.ofNat 64 16 = BitVec.ofNat 64 (16 * (23 - j)) := by
  rw [show 16 * (24 - j) = 16 * (23 - j) + 16 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem round_step {s₀ t : State} {A B : Spec.Sha3.State} {j : Nat} (hj : j < 24) (hc : CfgOk cfg s₀)
    (h7 : s₀.gpr .r7 = s₀.syms rcSym) (ht : At s₀ (BitVec.ofNat 64 (16 * (24 - j))) t)
    (hp : Pairs t A B) :
    ∃ t', runBlock isa round t = some t' ∧ At s₀ (BitVec.ofNat 64 (16 * (23 - j))) t' ∧
      Pairs t' (rnd A j) (rnd B j) := by
  let t₀ := t.write .r8 (BitVec.ofNat 64 (16 * (23 - j)))
  have e₀ : exec (.subi .r8 .r8 16) t = some t₀ := by
    rw [exec_subi (by decide) (by decide), ht.gpr8, sub16 hj]
  have a₀ : At s₀ (BitVec.ofNat 64 (16 * (23 - j))) t₀ := write_write_only ht (OnlyX.refl _)
  obtain ⟨t₁, r₁, p₁, o₁⟩ := round_ok core_ok (a₀.cfg hc) (A := A) (B := B) hp
  have a₁ : At s₀ _ t₁ := a₀.trans o₁
  obtain ⟨t₂, r₂, p₂, o₂⟩ := iota_ok (k := 23 - j) (by omega) p₁
    (by rw [a₁.gpr _ (by decide), a₁.syms, h7]) a₁.gpr8
  rw [show 23 - (23 - j) = j by omega] at p₂
  refine ⟨t₂, ?_, a₁.trans o₂, p₂⟩
  rw [round, runBlock_cons, e₀, runStep_some, Interleave.runBlock_append, r₁, Option.bind_some, r₂]

theorem body_step {s₀ t : State} {A B : Spec.Sha3.State} {j : Nat} (hj : j < 12) (hc : CfgOk cfg s₀)
    (h7 : s₀.gpr .r7 = s₀.syms rcSym) (ht : At s₀ (BitVec.ofNat 64 (16 * (24 - 2 * j))) t)
    (hp : Pairs t (iterR (2 * j) A) (iterR (2 * j) B)) :
    ∃ t', runBlock isa (round ++ round) t = some t' ∧
      At s₀ (BitVec.ofNat 64 (16 * (24 - 2 * (j + 1)))) t' ∧
      Pairs t' (iterR (2 * (j + 1)) A) (iterR (2 * (j + 1)) B) := by
  obtain ⟨t₁, r₁, a₁, p₁⟩ := round_step (by omega) hc h7 ht hp
  rw [show 23 - 2 * j = 24 - (2 * j + 1) by omega] at a₁
  obtain ⟨t₂, r₂, a₂, p₂⟩ := round_step (by omega) hc h7 a₁ p₁
  rw [show 23 - (2 * j + 1) = 24 - 2 * (j + 1) by omega] at a₂
  rw [← iterR_succ, ← iterR_succ, ← iterR_succ, ← iterR_succ, show 2 * j + 1 + 1 = 2 * (j + 1) by omega] at p₂
  exact ⟨t₂, by rw [Interleave.runBlock_append, r₁, Option.bind_some, r₂], a₂, p₂⟩

theorem loop_ok {s₀ t : State} {A B : Spec.Sha3.State} (hc : CfgOk cfg s₀)
    (h7 : s₀.gpr .r7 = s₀.syms rcSym) (ht : At s₀ (BitVec.ofNat 64 384) t) (hp : Pairs t A B) :
    WP isa (.loop (.block (round ++ round)) (.nonzero .d .r8)) t
      (fun u => At s₀ (BitVec.ofNat 64 0) u ∧ Pairs u (keccakF A) (keccakF B)) := by
  have h0 : At s₀ (BitVec.ofNat 64 (16 * (24 - 2 * 0))) t ∧ Pairs t (iterR (2 * 0) A) (iterR (2 * 0) B) :=
    ⟨ht, hp⟩
  refine WP.loop (M := isa) (fun (m : Nat) (u : State) => ∃ j, m = 12 - j ∧ j < 12 ∧
    At s₀ (BitVec.ofNat 64 (16 * (24 - 2 * j))) u ∧ Pairs u (iterR (2 * j) A) (iterR (2 * j) B))
    ?_ 12 t ⟨0, rfl, by decide, h0⟩
  rintro m u ⟨j, rfl, hj, hu, hpu⟩
  obtain ⟨u', r, a, p⟩ := body_step hj hc h7 hu hpu
  refine WP.of_runBlock ⟨u', r, ?_⟩
  have he := eval_nonzero_ofNat' u' .r8 (k := 16 * (24 - 2 * (j + 1))) (by omega) a.gpr8
  by_cases hl : j + 1 = 12
  · refine Or.inl ⟨by rw [he]; simp only [hl]; decide, ?_⟩
    rw [hl] at a p; exact ⟨a, p⟩
  · refine Or.inr ⟨by rw [he, decide_eq_true (by omega : 16 * (24 - 2 * (j + 1)) ≠ 0)], 12 - (j + 1), by omega, j + 1, rfl,
      by omega, a, p⟩

/-! ## The lanes in memory -/

/-- Doubleword `k` of a `lxvd2x` of `[a, a + 16)` is the `u64` at `a + 8 k`. -/
theorem vdword_load (m : Mem) (a : Addr) {k : Nat} (hk : k < 2) :
    vdword (swapDwords (m.read a 16)) k = m.readW (a + BitVec.ofNat 64 (8 * k)) 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  simp only [vdword, Mem.readW, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hr, decide_true,
    Bool.true_and]
  rw [getLsbD_swap _ (by omega), getLsbD_read _ _ (by split <;> omega),
    getLsbD_read _ _ (show r < 8 * (64 / 8) by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simp only [show ¬ 64 * (1 - 0) + r < 64 by omega, ite_false]
    exact congr (congrArg BitVec.getLsbD (congrArg (fun b => m (a + BitVec.ofNat 64 b)) (by omega))) (by omega)
  · simp only [show 64 * (1 - 1) + r < 64 by omega, ite_true]
    exact congr (congrArg BitVec.getLsbD (congrArg (fun b => m (a + BitVec.ofNat 64 b)) (by omega))) (by omega)

/-- The `u64` at `a + 8 k` after a `stxvd2x` of `x` to `[a, a + 16)` is its
doubleword `k`. -/
theorem readW_store64 (m : Mem) (a : Addr) (x : BitVec 128) {k : Nat} (hk : k < 2) :
    (m.write a 16 (swapDwords x)).readW (a + BitVec.ofNat 64 (8 * k)) 64 = vdword x k := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  simp only [Mem.readW, BitVec.getLsbD_setWidth, hr, decide_true, Bool.true_and]
  rw [getLsbD_read _ _ (show r < 8 * (64 / 8) by omega)]
  simp only [Mem.write]
  rw [show a + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 (r / 8) - a = BitVec.ofNat 64 (8 * k + r / 8) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Offset.add_sub_cancel_left]]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [show 8 * k + r / 8 < 16 by omega, ite_true, BitVec.getLsbD_extractLsb', show r % 8 < 8 by omega,
    decide_true, Bool.true_and, vdword, hr]
  rw [getLsbD_swap _ (by omega)]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simp only [show 8 * (8 * 0 + r / 8) + r % 8 < 64 by omega, ite_true]
    exact congrArg _ (by omega)
  · simp only [show ¬ 8 * (8 * 1 + r / 8) + r % 8 < 64 by omega, ite_false]
    exact congrArg _ (by omega)

theorem stateX2_get (m : Mem) (p : Addr) {k i : Nat} (hi : i < 25) :
    (stateX2At m p k)[i]! = m.readW (p + BitVec.ofNat 64 (16 * i + 8 * k)) 64 := by
  rw [getElem!_eq _ hi]
  simp only [stateX2At, Vector.getElem_ofFn]
  rw [show 8 * (2 * i + k) = 16 * i + 8 * k by omega]

theorem lane_addr (p : Addr) (i k : Nat) :
    p + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 (8 * k) = p + BitVec.ofNat 64 (16 * i + 8 * k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem readW_write_sep {m : Mem} {a b : Addr} {k : Nat} {v : BitVec (8 * k)} (h : Mem.Sep a 8 b k) :
    (m.write b k v).readW a 64 = m.readW a 64 := by
  unfold Mem.readW; rw [show 64 / 8 = 8 from rfl, Mem.read_write_sep h (by decide)]

/-! ## A lane in and out -/

theorem home_inj : ∀ i < 25, ∀ j < 25, home i = home j → i = j := by decide

theorem tmp_ne : ∀ i < 25, ∀ j < 25, home j ≠ .v (tmp i) := by decide

theorem base_ne : ∀ i < 25, (laneAt i).1 ≠ .r0 := by decide

theorem writeV_eq (s : State) (r : VReg) (x : BitVec 128) : s.writeV r x = s.writeX (.v r) x := rfl

theorem lres_or (s : State) (x : VSR) : lres s .or x x = s.readX x := BitVec.or_self

theorem loadLane_run {t : State} {i : Nat} (hi : i < 25) {a : Addr}
    (ha : t.gpr (laneAt i).1 + t.gpr (laneAt i).2 = a) (hin : InRegions (t.rd ++ t.wr) a 16) :
    ∃ t', runBlock isa (loadLane i) t = some t' ∧ OnlyX t t' ∧
      t'.readX (home i) = swapDwords (t.mem.read a 16) ∧
      ∀ j < 25, j ≠ i → t'.readX (home j) = t.readX (home j) := by
  have hb0 := base_ne i hi
  have hne : ∀ j < 25, j ≠ i → home j ≠ home i := fun j hj hji e => hji (home_inj j hj i hi e)
  cases hh : home i with
  | v r =>
    have e := exec_lxvd2x r _ _ t hb0 (by rw [ha]; exact hin)
    rw [ha, writeV_eq] at e
    refine ⟨t.writeX (.v r) (swapDwords (t.mem.read a 16)), ?_, OnlyX.writeX .., by simp only [readX_writeX, ↓reduceIte],
      fun j hj hji => ?_⟩
    · simp only [loadLane, hh, runBlock_cons, e, runStep_some, runBlock_nil]
    · have := hne j hj hji; rw [hh] at this
      simp only [readX_writeX, this, ite_false]
  | f r =>
    have e := exec_lxvd2x (tmp i) _ _ t hb0 (by rw [ha]; exact hin)
    rw [ha, writeV_eq] at e
    let t₁ := t.writeX (.v (tmp i)) (swapDwords (t.mem.read a 16))
    refine ⟨t₁.writeX (.f r) (lres t₁ .or (.v (tmp i)) (.v (tmp i))), ?_,
      (OnlyX.writeX ..).trans (OnlyX.writeX ..), ?_, fun j hj hji => ?_⟩
    · simp only [loadLane, hh, xx, runBlock_cons, e, runStep_some, exec_xx, runBlock_nil]; rfl
    · simp only [readX_writeX, ite_true, lres_or, t₁]
    · have h1 := hne j hj hji; rw [hh] at h1
      simp only [readX_writeX, h1, tmp_ne i hi j hj, ite_false, t₁]

theorem storeLane_run {t : State} {i : Nat} (hi : i < 25) {a : Addr}
    (ha : t.gpr (laneAt i).1 + t.gpr (laneAt i).2 = a) (hin : InRegions t.wr a 16) :
    ∃ t', runBlock isa (storeLane i) t = some t' ∧
      OnlyX { t with mem := t.mem.write a 16 (swapDwords (t.readX (home i))) } t' ∧
      ∀ j < 25, t'.readX (home j) = t.readX (home j) := by
  have hb0 := base_ne i hi
  cases hh : home i with
  | v r =>
    have e := exec_stxvd2x r _ _ t hb0 (by rw [ha]; exact hin)
    rw [ha] at e
    refine ⟨_, ?_, OnlyX.refl _, fun j _ => rfl⟩
    simp only [storeLane, hh, runBlock_cons, e, runStep_some, runBlock_nil]; rfl
  | f r =>
    let t₁ := t.writeX (.v (tmp i)) (lres t .or (.f r) (.f r))
    have ha₁ : t₁.gpr (laneAt i).1 + t₁.gpr (laneAt i).2 = a := ha
    have e := exec_stxvd2x (tmp i) _ _ t₁ hb0 (by rw [ha₁]; exact hin)
    rw [ha₁] at e
    have hv : t₁.vpr (tmp i) = t.readX (.f r) := by
      show (t₁.readX (.v (tmp i))) = _
      simp only [t₁, readX_writeX, ↓reduceIte, lres_or]
    refine ⟨{ t₁ with mem := t₁.mem.write a 16 (swapDwords (t₁.vpr (tmp i))) }, ?_, ⟨t₁.vpr, t.fsr, ?_⟩,
      fun j hj => ?_⟩
    · simp only [storeLane, hh, xx, runBlock_cons, exec_xx, runStep_some]
      change runStep isa (exec _ t₁) [] = _
      rw [e, runStep_some, runBlock_nil]
    · rw [hv]; rfl
    · show t₁.readX (home j) = _
      simp only [t₁, readX_writeX, tmp_ne i hi j hj, ite_false]

/-- The bases and offsets of the lanes' addresses. -/
structure Addrs (p : Addr) (t : State) : Prop where
  r3 : t.gpr .r3 = p
  r5 : t.gpr .r5 = p + BitVec.ofNat 64 192
  r6 : t.gpr .r6 = p + BitVec.ofNat 64 384
  off : ∀ k < 12, t.gpr (offReg k) = BitVec.ofNat 64 (16 * k)

theorem Addrs.only {p : Addr} {t t' : State} (h : Addrs p t) (o : OnlyX t t') : Addrs p t' := by
  obtain ⟨v, f, rfl⟩ := o; exact ⟨h.r3, h.r5, h.r6, h.off⟩

theorem Addrs.lane {p : Addr} {t : State} (h : Addrs p t) {i : Nat} (hi : i < 25) :
    t.gpr (laneAt i).1 + t.gpr (laneAt i).2 = p + BitVec.ofNat 64 (16 * i) := by
  by_cases h1 : i < 12
  · simp only [laneAt, h1, ite_true]; rw [h.r3, h.off i h1]
  · by_cases h2 : i < 24
    · simp only [laneAt, h1, h2, ite_true, ite_false]
      rw [h.r5, h.off (i - 12) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
        show 192 + 16 * (i - 12) = 16 * i by omega]
    · simp only [laneAt, h1, h2, ite_false]
      rw [h.r6, h.off 0 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add, show i = 24 by omega]

theorem OnlyX.gpr {s t : State} (o : OnlyX s t) : t.gpr = s.gpr := by obtain ⟨v, f, rfl⟩ := o; rfl
theorem OnlyX.mem {s t : State} (o : OnlyX s t) : t.mem = s.mem := by obtain ⟨v, f, rfl⟩ := o; rfl
theorem OnlyX.rd {s t : State} (o : OnlyX s t) : t.rd = s.rd := by obtain ⟨v, f, rfl⟩ := o; rfl
theorem OnlyX.wr {s t : State} (o : OnlyX s t) : t.wr = s.wr := by obtain ⟨v, f, rfl⟩ := o; rfl

theorem Addrs.gpr {p : Addr} {t t' : State} (h : Addrs p t) (e : t'.gpr = t.gpr) : Addrs p t' :=
  ⟨by rw [e, h.r3], by rw [e, h.r5], by rw [e, h.r6], fun k hk => by rw [e, h.off k hk]⟩

theorem range_flatMap_succ {α : Type} (f : Nat → List α) (n : Nat) :
    (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
  simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem loadsN_run {t : State} {p : Addr} (ha : Addrs p t)
    (hin : ∀ i < 25, InRegions (t.rd ++ t.wr) (p + BitVec.ofNat 64 (16 * i)) 16) :
    ∀ n ≤ 25, ∃ t', runBlock isa ((List.range n).flatMap loadLane) t = some t' ∧ OnlyX t t' ∧
      ∀ i < n, t'.readX (home i) = swapDwords (t.mem.read (p + BitVec.ofNat 64 (16 * i)) 16)
  | 0, _ => ⟨t, rfl, OnlyX.refl _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, hn => by
    obtain ⟨t₁, r₁, o₁, h₁⟩ := loadsN_run ha hin n (by omega)
    obtain ⟨t₂, r₂, o₂, h₂, k₂⟩ := loadLane_run (t := t₁) (i := n) (by omega) ((ha.gpr o₁.gpr).lane (by omega))
      (by rw [o₁.rd, o₁.wr]; exact hin n (by omega))
    refine ⟨t₂, ?_, o₁.trans o₂, fun i hi => ?_⟩
    · rw [range_flatMap_succ, Interleave.runBlock_append, r₁, Option.bind_some, r₂]
    · by_cases hin' : i = n
      · subst hin'; rw [h₂, o₁.mem]
      · rw [k₂ i (by omega) hin', h₁ i (by omega)]

theorem loads_run {t : State} {p : Addr} (ha : Addrs p t)
    (hin : ∀ i < 25, InRegions (t.rd ++ t.wr) (p + BitVec.ofNat 64 (16 * i)) 16) :
    ∃ t', runBlock isa loads t = some t' ∧ OnlyX t t' ∧
      Pairs t' (stateX2At t.mem p 0) (stateX2At t.mem p 1) := by
  obtain ⟨t', r, o, h⟩ := loadsN_run ha hin 25 (Nat.le_refl _)
  refine ⟨t', r, o, fun i hi => ?_⟩
  rw [h i hi, vdword_load _ _ (by decide), vdword_load _ _ (by decide), stateX2_get _ _ hi, stateX2_get _ _ hi,
    lane_addr, lane_addr]
  exact ⟨rfl, rfl⟩

theorem storesN_run {u : State} {p : Addr} (ha : Addrs p u)
    (hin : ∀ i < 25, InRegions u.wr (p + BitVec.ofNat 64 (16 * i)) 16) :
    ∀ n ≤ 25, ∃ u', runBlock isa ((List.range n).flatMap storeLane) u = some u' ∧
      OnlyX { u with mem := u'.mem } u' ∧
      (∀ i < n, ∀ k < 2, u'.mem.readW (p + BitVec.ofNat 64 (16 * i + 8 * k)) 64 = vdword (u.readX (home i)) k) ∧
      (∀ a : Addr, Region.Disjoint ⟨a, 8⟩ ⟨p, 400⟩ → u'.mem.readW a 64 = u.mem.readW a 64) ∧
      ∀ j < 25, u'.readX (home j) = u.readX (home j)
  | 0, _ => ⟨u, rfl, OnlyX.refl _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl⟩
  | n + 1, hn => by
    obtain ⟨u₁, r₁, o₁, h₁, f₁, k₁⟩ := storesN_run ha hin n (by omega)
    obtain ⟨u₂, r₂, o₂, k₂⟩ := storeLane_run (t := u₁) (i := n) (by omega) ((ha.gpr o₁.gpr).lane (by omega))
      (by rw [o₁.wr]; exact hin n (by omega))
    have hm₂ := o₂.mem
    have hsep : ∀ {a : Addr}, Region.Disjoint ⟨a, 8⟩ ⟨p, 400⟩ → Mem.Sep a 8 (p + BitVec.ofNat 64 (16 * n)) 16 :=
      fun h => h.sep (Region.contains_self _ _) (Offset.contains_base p (by omega) (by omega))
    refine ⟨u₂, ?_, ?_, fun i hi k hk => ?_, fun a ha' => ?_, fun j hj => ?_⟩
    · rw [range_flatMap_succ, Interleave.runBlock_append, r₁, Option.bind_some, r₂]
    · obtain ⟨v, f, e₁⟩ := o₁
      obtain ⟨v', f', e₂⟩ := o₂
      exact ⟨v', f', by rw [e₂, e₁]⟩
    · rw [hm₂]
      by_cases hin' : i = n
      · subst hin'
        rw [← lane_addr, readW_store64 _ _ _ hk, k₁ i (by omega)]
      · rw [readW_write_sep (Offset.sep p (by omega) (by omega) (by omega)), h₁ i (by omega) k hk]
    · rw [hm₂, readW_write_sep (hsep ha'), f₁ a ha']
    · rw [k₂ j hj, k₁ j hj]

/-! ## The contract, in registers -/

/-- The states. -/
def pairR (p : Addr) : Region := ⟨p, 400⟩

/-- The working space. -/
def scrR (q : Addr) : Region := ⟨q, 128⟩

def x2K : Contract isa where
  pre s := s.rd = [] ∧ s.wr = [pairR (s.gpr .r3), scrR (s.gpr .r4)] ∧ (pairR (s.gpr .r3)).Disjoint (scrR (s.gpr .r4))
  post s s' := stateX2At s'.mem (s.gpr .r3) 0 = keccakF (stateX2At s.mem (s.gpr .r3) 0) ∧
    stateX2At s'.mem (s.gpr .r3) 1 = keccakF (stateX2At s.mem (s.gpr .r3) 1)
  pub s₁ s₂ := s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.sp = s₂.sp

/-! ## Entering -/

/-- Only the general registers differ. -/
def OnlyG (s t : State) : Prop := ∃ g, t = { s with gpr := g }

theorem OnlyG.write (s : State) (d : Reg) (x : BitVec 64) : OnlyG s (s.write d x) := ⟨_, rfl⟩

theorem OnlyG.trans {s t u : State} : OnlyG s t → OnlyG t u → OnlyG s u := by
  rintro ⟨g, rfl⟩ ⟨g', rfl⟩; exact ⟨g', rfl⟩

theorem offReg_inj : ∀ j < 12, ∀ k < 12, offReg j = offReg k → j = k := by decide

theorem offsetsN_run (t : State) : ∀ n ≤ 12, ∃ t',
    runBlock isa ((List.range n).map fun k => .li (offReg k) (16 * k)) t = some t' ∧ OnlyG t t' ∧
      (∀ k < n, t'.gpr (offReg k) = BitVec.ofNat 64 (16 * k)) ∧
      ∀ r, (∀ k < n, r ≠ offReg k) → t'.gpr r = t.gpr r
  | 0, _ => ⟨t, rfl, ⟨t.gpr, rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | n + 1, hn => by
    obtain ⟨t₁, r₁, o₁, h₁, k₁⟩ := offsetsN_run t n (by omega)
    have u := Upd.write t₁ (offReg n) (BitVec.ofNat 64 (16 * n))
    refine ⟨t₁.write (offReg n) (BitVec.ofNat 64 (16 * n)), ?_, o₁.trans (OnlyG.write ..), fun k hk => ?_,
      fun r hr => ?_⟩
    · rw [List.range_succ, List.map_append, Interleave.runBlock_append, r₁, Option.bind_some, List.map_cons,
        List.map_nil, runBlock_cons, exec_li (by omega), runStep_some, runBlock_nil]
    · by_cases e : k = n
      · subst e; exact u.gpr
      · rw [u.other _ (fun h => e (offReg_inj k (by omega) n (by omega) h)), h₁ k (by omega)]
    · rw [u.other _ (hr n (by omega)), k₁ r (fun k hk => hr k (by omega))]

theorem lookup_mem {l : List (Reg × Nat)} {b : Reg} {o : Nat} (h : l.lookup b = some o) : (b, o) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨a, c⟩ := x
    by_cases hb : b = a
    · subst hb; simp only [List.lookup, beq_self_eq_true] at h; cases h; exact List.mem_cons_self
    · have hb' : (b == a) = false := beq_eq_false_iff_ne.mpr hb
      simp only [List.lookup, hb'] at h; exact List.mem_cons_of_mem _ (ih h)

theorem cfgOk_of {t : State} (h5 : t.gpr .r5 = t.syms rotSymA) (h6 : t.gpr .r6 = t.syms rotSymB)
    (ho : ∀ k < 12, t.gpr (offReg k) = BitVec.ofNat 64 (16 * k)) : CfgOk cfg t := by
  refine ⟨fun q hq => ?_, fun b o hl => ?_⟩
  · simp only [cfg, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact h5
    · exact h6
  · obtain ⟨k, hk, e⟩ := List.mem_map.mp (lookup_mem hl)
    cases e; exact ho k (List.mem_range.mp hk)

theorem tables_run (t : State) : ∃ t', runBlock isa tables t = some t' ∧
    t'.gpr .r5 = t.syms rotSymA ∧ t'.gpr .r6 = t.syms rotSymB ∧ t'.gpr .r7 = t.syms rcSym ∧
    t'.gpr .r8 = BitVec.ofNat 64 384 ∧
    (∀ r, r ≠ .r5 → r ≠ .r6 → r ≠ .r7 → r ≠ .r8 → t'.gpr r = t.gpr r) ∧
    t'.lr = t.lr ∧ t'.syms = t.syms ∧ t'.mem = t.mem ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧
    ∀ x, t'.readX x = t.readX x := by
  simp only [tables, runBlock_cons, exec_mflr, exec_adrSym (show Reg.r5 ≠ .r0 by decide),
    exec_adrSym (show Reg.r6 ≠ .r0 by decide), exec_adrSym (show Reg.r7 ≠ .r0 by decide), exec_mtlr,
    exec_li (show 384 < 2 ^ 15 by decide), runStep_some, runBlock_nil, Option.some.injEq, exists_eq_left']
  refine ⟨rfl, rfl, rfl, rfl, fun r h5 h6 h7 h8 => ?_, ?_, rfl, rfl, rfl, rfl, rfl, fun x => ?_⟩
  · simp only [State.write, h5, h6, h7, h8, ite_false]
  · simp only [State.write, reduceCtorEq, ↓reduceIte]
  · cases x <;> rfl

theorem stateX2_frame {m m' : Mem} {p : Addr} {rs : List Region} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, (pairR p).Disjoint r) {k : Nat} (hk : k < 2) : stateX2At m' p k = stateX2At m p k := by
  apply Vector.ext; intro i hi
  simp only [stateX2At, Vector.getElem_ofFn]
  exact hf.readW (Offset.contains_base p (by omega) (by omega)) hd (by decide)

theorem OnlyG.facts {s t : State} (o : OnlyG s t) :
    t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.lr = s.lr ∧ t.syms = s.syms ∧
      ∀ x, t.readX x = s.readX x := by
  obtain ⟨g, rfl⟩ := o; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun x => by cases x <;> rfl⟩

theorem OnlyX.facts {s t : State} (o : OnlyX s t) :
    t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.lr = s.lr ∧ t.syms = s.syms := by
  obtain ⟨v, f, rfl⟩ := o; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem bases_run (t : State) : runBlock isa bases t =
    some ((t.write .r5 (t.gpr .r3 + BitVec.ofNat 64 192)).write .r6 (t.gpr .r3 + BitVec.ofNat 64 384)) := by
  simp only [bases, runBlock_cons, exec_addi (show Reg.r3 ≠ .r0 by decide) (show 192 < 2 ^ 15 by decide),
    exec_addi (show Reg.r3 ≠ .r0 by decide) (show 384 < 2 ^ 15 by decide), runStep_some, runBlock_nil]
  rfl

/-- The facts the code's registers keep, about the registers that are not
`r5`–`r8` or the offsets'. -/
theorem regs_ok : (∀ k < 12, offReg k ≠ .r3 ∧ offReg k ≠ .r4 ∧ offReg k ≠ .r5 ∧ offReg k ≠ .r6 ∧
      offReg k ≠ .r7 ∧ offReg k ≠ .r8) ∧
    ∀ r ∈ preserved, r ∉ slots.map Prod.fst → (∀ k < 12, r ≠ offReg k) ∧ r ≠ .r5 ∧ r ≠ .r6 ∧ r ≠ .r7 ∧
      r ≠ .r8 := by decide

theorem slots_ok : (∀ q ∈ slots, q.2 % 8 = 0 ∧ q.2 < 32768) ∧ (∀ q ∈ slots, q.2 + 8 ≤ 56) ∧ Spill.Fits slots ∧
    Spill.Restorable .r4 slots := by decide

/-- What the code holds after entering. -/
structure Entered (s t : State) : Prop where
  cfg : CfgOk cfg t
  r7 : t.gpr .r7 = t.syms rcSym
  r8 : t.gpr .r8 = BitVec.ofNat 64 384
  r3 : t.gpr .r3 = s.gpr .r3
  r4 : t.gpr .r4 = s.gpr .r4
  off : ∀ k < 12, t.gpr (offReg k) = BitVec.ofNat 64 (16 * k)
  keep : ∀ r ∈ preserved, r ∉ slots.map Prod.fst → t.gpr r = s.gpr r
  sp : t.sp = s.sp
  lr : t.lr = s.lr
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  mem : t.mem = Spill.saveMem s.mem (s.gpr .r4) s.gpr slots
  pairs : Pairs t (stateX2At s.mem (s.gpr .r3) 0) (stateX2At s.mem (s.gpr .r3) 1)

theorem enter_ok (s : State) (hp : x2K.pre s) : WP isa (.block enter) s (Entered s) := by
  obtain ⟨_, hwr, hdis⟩ := hp
  obtain ⟨so, sb, sf, _⟩ := slots_ok
  obtain ⟨ro, rp⟩ := regs_ok
  rw [enter, WP.block_append_iff, show saves = Spill.saveCode .r4 slots from rfl]
  refine WP.mono (Spill.save_wp (by decide) so fun q hq =>
    ⟨scrR (s.gpr .r4), by rw [hwr]; simp, Offset.contains_base _ (by have := sb q hq; omega) (by
      have := sb q hq; omega)⟩) fun s₁ h₁ => ?_
  apply WP.of_runBlock
  obtain ⟨s₂, r₂, o₂, g₂, k₂⟩ := offsetsN_run s₁ 12 (Nat.le_refl _)
  obtain ⟨m₂, rd₂, wr₂, sp₂, lr₂, sy₂, x₂⟩ := o₂.facts
  let s₃ := (s₂.write .r5 (s₂.gpr .r3 + BitVec.ofNat 64 192)).write .r6 (s₂.gpr .r3 + BitVec.ofNat 64 384)
  have u₃₅ := Upd.write s₂ .r5 (s₂.gpr .r3 + BitVec.ofNat 64 192)
  have u₃₆ := Upd.write (s₂.write .r5 (s₂.gpr .r3 + BitVec.ofNat 64 192)) .r6 (s₂.gpr .r3 + BitVec.ofNat 64 384)
  have g₃ : ∀ r, r ≠ .r5 → r ≠ .r6 → s₃.gpr r = s₂.gpr r := fun r h5 h6 => by
    rw [u₃₆.other r h6, u₃₅.other r h5]
  have p₂ : s₂.gpr .r3 = s.gpr .r3 := by
    rw [k₂ .r3 fun k hk => (ro k hk).1.symm, h₁.gpr]
  have ha₃ : Addrs (s.gpr .r3) s₃ := ⟨by rw [g₃ _ (by decide) (by decide), p₂],
    by rw [u₃₆.other _ (by decide), u₃₅.gpr, p₂], by rw [u₃₆.gpr, p₂],
    fun k hk => by rw [g₃ _ (ro k hk).2.2.1 (ro k hk).2.2.2.1, g₂ k hk]⟩
  have wr₃ : s₃.wr = s.wr := by rw [show s₃.wr = s₂.wr from rfl, wr₂, h₁.wr]
  have rd₃ : s₃.rd = s.rd := by rw [show s₃.rd = s₂.rd from rfl, rd₂, h₁.rd]
  obtain ⟨s₄, r₄, o₄, h₄⟩ := loads_run ha₃ fun i hi =>
    ⟨pairR (s.gpr .r3), by rw [rd₃, wr₃, hwr]; simp, Offset.contains_base _ (by omega) (by omega)⟩
  obtain ⟨gp₄, m₄, rd₄, wr₄, sp₄, lr₄, sy₄⟩ := o₄.facts
  obtain ⟨s₅, r₅, t5, t6, t7, t8, tg, tlr, tsy, tm, trd, twr, tsp, tx⟩ := tables_run s₄
  have mem₃ : s₃.mem = Spill.saveMem s.mem (s.gpr .r4) s.gpr slots := by
    rw [show s₃.mem = s₂.mem from rfl, m₂, h₁.mem]
  have g₅ : ∀ r, r ≠ .r5 → r ≠ .r6 → r ≠ .r7 → r ≠ .r8 → s₅.gpr r = s₂.gpr r := fun r h5 h6 h7 h8 => by
    rw [tg r h5 h6 h7 h8, gp₄, g₃ r h5 h6]
  have off₅ : ∀ k < 12, s₅.gpr (offReg k) = BitVec.ofNat 64 (16 * k) := fun k hk => by
    obtain ⟨_, _, a5, a6, a7, a8⟩ := ro k hk
    rw [g₅ _ a5 a6 a7 a8, g₂ k hk]
  refine ⟨s₅, ?_, ⟨cfgOk_of (by rw [t5, tsy]) (by rw [t6, tsy]) off₅, by rw [t7, tsy], t8, ?_, ?_, off₅,
    fun r hr hs => ?_, ?_, ?_, by rw [trd, rd₄, rd₃], by rw [twr, wr₄, wr₃], by rw [tm, m₄, mem₃], ?_⟩⟩
  · have e : runBlock isa (loads ++ tables) s₃ = some s₅ := by
      rw [Interleave.runBlock_append, r₄, Option.bind_some, r₅]
    rw [Interleave.runBlock_append,
      show offsets = (List.range 12).map (fun k => Instr.li (offReg k) (16 * k)) from rfl, r₂, Option.bind_some,
      Interleave.runBlock_append, bases_run, Option.bind_some]
    exact e
  · rw [g₅ _ (by decide) (by decide) (by decide) (by decide), p₂]
  · rw [g₅ _ (by decide) (by decide) (by decide) (by decide), k₂ .r4 fun k hk => (ro k hk).2.1.symm, h₁.gpr]
  · obtain ⟨ho, a5, a6, a7, a8⟩ := rp r hr hs
    rw [g₅ r a5 a6 a7 a8, k₂ r ho, h₁.gpr]
  · rw [tsp, sp₄, show s₃.sp = s₂.sp from rfl, sp₂, h₁.sp]
  · rw [tlr, lr₄, show s₃.lr = s₂.lr from rfl, lr₂, h₁.lr]
  · have fr := Spill.saveMem_frame_base (l := slots) (n := 56) (fun q hq => sb q hq) (by decide) s.mem (s.gpr .r4) s.gpr
    have hd : ∀ r ∈ [(⟨s.gpr .r4, 56⟩ : Region)], (pairR (s.gpr .r3)).Disjoint r := fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact hdis.sub_right (Region.sub_prefix (by decide))
    intro i hi
    rw [tx, ← stateX2_frame fr hd (k := 0) (by decide), ← stateX2_frame fr hd (k := 1) (by decide), ← mem₃]
    exact h₄ i hi

/-! ## Leaving -/

theorem readX_write (s : State) (d : Reg) (x : BitVec 64) (v : VSR) : (s.write d x).readX v = s.readX v := by
  cases v <;> rfl

theorem exit_ok {s t₀ u : State} {A B : Spec.Sha3.State} (hpre : x2K.pre s) (he : Entered s t₀)
    (hu : At t₀ (BitVec.ofNat 64 0) u) (hp : Pairs u A B) :
    WP isa (.block exit) u fun v => abiPreserved s v ∧
      stateX2At v.mem (s.gpr .r3) 0 = A ∧ stateX2At v.mem (s.gpr .r3) 1 = B := by
  obtain ⟨_, hwr, hdis⟩ := hpre
  obtain ⟨so, sb, sf, sr⟩ := slots_ok
  obtain ⟨ro, rp⟩ := regs_ok
  obtain ⟨ug, um, urd, uwr, usp, ulr, _⟩ := hu.facts
  have ug' : ∀ r, r ≠ .r8 → u.gpr r = t₀.gpr r := fun r hr => hu.gpr r hr
  let p := s.gpr .r3
  let q := s.gpr .r4
  let u₁ := (u.write .r5 (u.gpr .r3 + BitVec.ofNat 64 192)).write .r6 (u.gpr .r3 + BitVec.ofNat 64 384)
  have u₁₅ := Upd.write u .r5 (u.gpr .r3 + BitVec.ofNat 64 192)
  have u₁₆ := Upd.write (u.write .r5 (u.gpr .r3 + BitVec.ofNat 64 192)) .r6 (u.gpr .r3 + BitVec.ofNat 64 384)
  have g₁ : ∀ r, r ≠ .r5 → r ≠ .r6 → u₁.gpr r = u.gpr r := fun r h5 h6 => by
    rw [u₁₆.other r h6, u₁₅.other r h5]
  have p₁ : u.gpr .r3 = p := by rw [ug' _ (by decide), he.r3]
  have ha₁ : Addrs p u₁ := ⟨by rw [g₁ _ (by decide) (by decide), p₁],
    by rw [u₁₆.other _ (by decide), u₁₅.gpr, p₁], by rw [u₁₆.gpr, p₁],
    fun k hk => by
      obtain ⟨_, _, a5, a6, _, a8⟩ := ro k hk
      rw [g₁ _ a5 a6, ug' _ a8, he.off k hk]⟩
  have wr₁ : u₁.wr = s.wr := by rw [show u₁.wr = u.wr from rfl, uwr, show (t₀.write .r8 _).wr = t₀.wr from rfl, he.wr]
  obtain ⟨u₂, r₂, o₂, h₂, f₂, _⟩ := storesN_run ha₁ (fun i hi =>
    ⟨pairR p, by rw [wr₁, hwr]; exact List.mem_cons_self, Offset.contains_base _ (by omega) (by omega)⟩) 25
    (Nat.le_refl _)
  obtain ⟨gp₂, _, rd₂, wr₂, sp₂, lr₂, _⟩ := o₂.facts
  have mem₁ : u₁.mem = Spill.saveMem s.mem q s.gpr slots := by
    rw [show u₁.mem = u.mem from rfl, um, show (t₀.write .r8 _).mem = t₀.mem from rfl, he.mem]
  have hsv : Spill.Saved q s.gpr slots u₂.mem := fun pr hpr => by
    rw [f₂ _ ((hdis.symm.sub_left (Offset.sub_base q (n := 8) (k := 128) (by have := sb pr hpr; omega)))),
      mem₁]
    exact Spill.saveMem_saved sf _ _ _ pr hpr
  rw [exit, WP.block_append_iff]
  refine WP.of_runBlock ⟨u₁, bases_run u, ?_⟩
  rw [WP.block_append_iff]
  refine WP.of_runBlock ⟨u₂, r₂, ?_⟩
  rw [show restores = Spill.restoreCode .r4 slots from rfl]
  have r4₂ : u₂.gpr .r4 = q := by
    rw [gp₂, show ({ u₁ with mem := u₂.mem } : State).gpr = u₁.gpr from rfl, g₁ _ (by decide) (by decide),
      ug' _ (by decide), he.r4]
  refine WP.mono (Spill.restore_wp (by decide) r4₂ so sr (fun pr hpr =>
    ⟨scrR q, List.mem_append_right _ (by rw [wr₂.trans wr₁, hwr]; exact List.mem_cons_of_mem _ List.mem_cons_self),
      Offset.contains_base _ (by have := sb pr hpr; omega) (by have := sb pr hpr; omega)⟩) hsv) fun v hv => ?_
  refine ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_, ?_⟩
  · by_cases hs : r ∈ slots.map Prod.fst
    · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hs
      exact hv.gpr pr hpr
    · obtain ⟨_, a5, a6, _, a8⟩ := rp r hr hs
      rw [hv.other r hs, gp₂, show ({ u₁ with mem := u₂.mem } : State).gpr = u₁.gpr from rfl, g₁ r a5 a6,
        ug' r a8, he.keep r hr hs]
  · rw [hv.sp, sp₂, show ({ u₁ with mem := u₂.mem } : State).sp = u.sp from rfl, usp,
      show (t₀.write .r8 _).sp = t₀.sp from rfl, he.sp]
  · rw [hv.lr, lr₂, show ({ u₁ with mem := u₂.mem } : State).lr = u.lr from rfl, ulr,
      show (t₀.write .r8 _).lr = t₀.lr from rfl, he.lr]
  · apply Vector.ext; intro i hi
    rw [← getElem!_eq _ hi, ← getElem!_eq _ hi, stateX2_get _ _ hi, hv.mem, h₂ i hi 0 (by decide),
      readX_write, readX_write]
    exact (hp i hi).1
  · apply Vector.ext; intro i hi
    rw [← getElem!_eq _ hi, ← getElem!_eq _ hi, stateX2_get _ _ hi, hv.mem, h₂ i hi 1 (by decide),
      readX_write, readX_write]
    exact (hp i hi).2

/-! ## The function -/

theorem write_self {t : State} {d : Reg} {x : BitVec 64} (h : t.gpr d = x) : t.write d x = t := by
  have e : (fun r => if r = d then x else t.gpr r) = t.gpr := funext fun r => by
    by_cases hr : r = d
    · subst hr; simp only [ite_true, h]
    · simp only [hr, ite_false]
  simp only [State.write, e]

theorem code_ok (s : State) (hp : x2K.pre s) :
    WP isa code s fun t => abiPreserved s t ∧ x2K.post s t :=
  WP.seq (WP.mono (enter_ok s hp) fun t₀ he => WP.seq (WP.mono
    (loop_ok he.cfg he.r7 (by rw [At, write_self he.r8]; exact OnlyX.refl _) he.pairs)
    fun _ hu => exit_ok hp he hu.1 hu.2))

theorem code_ct : ConstantTime isa x2K.pre x2K.pub code :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4])
    (fun _ _ _ _ hp => ⟨hp.2.2, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hp.1
      · exact hp.2.1⟩) (by taint_decide)

/-- A state the contract allows. -/
def sat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | _ => 0
  lr := 0
  sp := 0x4000
  mem _ := 0
  rd := []
  wr := [⟨0x1000, 400⟩, ⟨0x2000, 128⟩]

theorem verified : Verified PPC64LE.target code (Proof.Sha3.permuteX2Contract PPC64LE.abi) :=
  Verified.of_correct (T := PPC64LE.target) (k := x2K) code_ok code_ct (by
    contract_implies [Proof.Sha3.permuteX2Contract, Proof.Sha3.permuteX2Sig, x2K, pairR, scrR, PPC64LE.abi,
      PPC64LE.argRegs] [sat] using sat)

end VG.Proof.Sha3.PPC64LE.X2
