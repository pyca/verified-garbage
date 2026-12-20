module

public import VerifiedGarbage.Proof.Sha3.Arm.Permute
public import VerifiedGarbage.Impl.Sha3.Arm.Out
import VerifiedGarbage.Proof.Sha3.Arm.OutCheck
import VerifiedGarbage.Proof.Sha3.Arm.OutLit
import VerifiedGarbage.Proof.Sha3.Arm.Round
import VerifiedGarbage.Proof.Sha3.Lanes
import VerifiedGarbage.Proof.Sha512.Arm.Rounds
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Sha3.Arm.Permute
meta import VerifiedGarbage.Impl.Sha3.Arm.Out
meta import VerifiedGarbage.Proof.Sha3.Arm.OutCheck
meta import VerifiedGarbage.Proof.Sha3.Arm.OutLit
meta import VerifiedGarbage.Proof.Sha3.Arm.Round
meta import VerifiedGarbage.Proof.Sha3.Lanes
meta import VerifiedGarbage.Proof.Sha512.Arm.Rounds
meta import VerifiedGarbage.Proof.Framework.Arm.Call
meta import VerifiedGarbage.Proof.Framework.Arm.RelCT
meta import VerifiedGarbage.Proof.Framework.Arm.Exec
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.Lit

/-!
# Keccak-f[1600] on ARMv7: the permutation of a single block, for a short output

`permRateOut k` (`Impl/Sha3/Arm/Out.lean`) saves the callee-saved registers
as `vg_keccak_f1600` does, interleaves lanes 0 to 16 of the state and stores
zero for the others (`enterRate_ok`), runs the rounds, brings back the first
`k` lanes (`leaveOut_ok`) and restores the registers (`rateOut_correct`).
When lanes 17 to 24 are zero (`Cap`) and the round constants are in the
scratch space (`RCs`), its first `k` lanes are those of the permuted state,
and it keeps the round constants (`rateOutArm`).

`permOut k`, the same without `enterRate`, runs the rounds on whatever
state is interleaved in the scratch space (`Stored`, which any memory holds
of some state, `stored_any`, and of one only, `Stored.unique`): its first
`k` lanes are those of the permuted state when the round constants are in
the scratch space (`out_correct`, `outArm`).

Its constant time, and that it returns, hold from `vg_keccak_f1600`'s
precondition alone (`permRegions`), whatever the state and the scratch space
hold: the rounds run from any round constants (`rounds_any`, where each
pair of words is the halves of some lane, `half_surj`). A caller that cannot
show its precondition in a constant-time analysis, which knows nothing of
memory but what is public, relates two runs of a call of it by
`permRegions` (`RelCT.call`), as SLH-DSA's `thash4` does.
-/

@[expose] public section

namespace VG.Proof.Sha3.Arm

open VG VG.Arm VG.Impl.Sha3.Arm
open VG.Arm.Straight (wordAddr Ok Cfg)
open VG.Spec.Sha3 (stateAt keccakF rnd RC)
open VG.Proof.Sha512.Arm (rd64 A A_eq contains_A readW64 mem_rd rd64_frame)
open VG.Proof.MdStream.Arm (Upd Mupd wp_add wp_sub wp_ldr wp_str wp_cmp op2_reg op2_imm eval_ne
  sub_beq readW_writeW_save)
open VG.Proof.Sha3 (outState_eq foldl_succ off_disjoint sub_offset add_zero')

/-! ## The rounds, from any round constants -/

/-- Any two words are the halves of a lane. -/
theorem half_surj (a b : BitVec 32) : ∃ v : Lane, half 0 v = a ∧ half 1 v = b := by
  let L : List Bool := (List.range 64).map fun i => if i % 2 = 0 then a.getLsbD (i / 2) else b.getLsbD (i / 2)
  have hL : L.length = 64 := by simp [L]
  refine ⟨(BitVec.ofBoolListLE L).cast hL, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · rw [getLsbD_half, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
    simp only [hi, decide_true, Bool.true_and, L, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show 2 * i + 0 < 64 by omega_arith), Option.map_some, Option.getD_some,
      show (2 * i + 0) % 2 = 0 by omega_arith, ite_true, show (2 * i + 0) / 2 = i by omega_arith]
  · rw [getLsbD_half, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
    simp only [hi, decide_true, Bool.true_and, L, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show 2 * i + 1 < 64 by omega_arith), Option.map_some, Option.getD_some,
      show (2 * i + 1) % 2 = 1 by omega_arith, show (2 * i + 1) / 2 = i by omega_arith]
    rfl

/-- The loop's invariant, before round `r`, when nothing is known of the
round constants: some state is interleaved where the round reads. -/
structure LInvA (s₀ : State) (M : Mem) (r : Nat) (s : State) : Prop where
  r0 : s.gpr .r0 = stp s₀
  r1 : s.gpr .r1 = scp s₀
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  ptr : s.mem.readW (A (scp s₀) rcPtr) 32 = rcp s₀ r
  state : ∃ K, Stored s.mem (cur s₀ r) K
  kept : ∀ d, 396 ≤ d → d + 4 ≤ 512 → s.mem.readW (A (scp s₀) d) 32 = M.readW (A (scp s₀) d) 32

theorem round_stepA {s₀ : State} (hp : Pre s₀) {M : Mem} {r : Nat} (hr : r < 24)
    {src dst : Reg}
    (hc : Straight.checkN Bitslice.Anf.anf32 (cfg src dst) atoms (roundCore src dst) env₀ post = true)
    (hsd : (src = .r0 ∧ dst = .r1) ∨ (src = .r1 ∧ dst = .r0)) {s : State} (hL : LInvA s₀ M r s)
    (h0 : s.gpr src = cur s₀ r) (hd : s.gpr dst = oth s₀ r) :
    WP isa (.block (round src dst)) s (LInvA s₀ M (r + 1)) := by
  have hD : oth s₀ r = stp s₀ ∨ oth s₀ r = scp s₀ := by
    rcases hsd with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inr (hd.symm.trans hL.r1)
    · exact .inl (hd.symm.trans hL.r0)
  have hok : Ok (cfg src dst) s := by
    rcases hsd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp.ok_sc hL.wr hL.r0 hL.r1 rfl rfl (by decide) (by decide)
    · exact hp.ok_st hL.wr hL.r0 hL.r1
  have E : Env s.wr (oth s₀ r) (scp s₀) (rcp s₀ r) := hL.wr ▸ hp.env_of hD hr
  obtain ⟨K, hK⟩ := hL.state
  obtain ⟨rc, hrc0, hrc1⟩ := half_surj (s.mem.readW (A (rcp s₀ r) 0) 32) (s.mem.readW (A (rcp s₀ r) 4) 32)
  refine WP.mono (round_ok hc hsd (K := K) (rc := rc) s hok E hd hL.r1
    (by rw [h0]; exact hK) hL.ptr ⟨hrc0.symm, hrc1.symm⟩) fun s' ⟨hl, hf, hptr, hq, hrd, hwr, hsp⟩ => ?_
  refine ⟨by rw [hq .r0 (by simp), hL.r0], by rw [hq .r1 (by simp), hL.r1], hrd.trans hL.rd,
    hwr.trans hL.wr, hsp.trans hL.sp, by rw [hptr, rcp_succ], ⟨_, by rw [cur_succ]; exact hl⟩,
    fun d hd hd' => (hp.keep_round hD hf (by omega_arith) hd' (.inr hd)).trans (hL.kept d hd hd')⟩

theorem body_okA {s₀ : State} (hp : Pre s₀) {M : Mem} {t : Nat} (ht : t < 12) {s : State}
    (hL : LInvA s₀ M (2 * t) s) :
    WP isa (.block body) s fun s' =>
      (eval .ne s' = some false ∧ LInvA s₀ M 24 s') ∨
      (eval .ne s' = some true ∧ t + 1 < 12 ∧ LInvA s₀ M (2 * (t + 1)) s') := by
  unfold body
  rw [WP.block_append_iff]
  refine WP.mono (round_stepA hp (r := 2 * t) (by omega_arith) coreA_ok (.inr ⟨rfl, rfl⟩) hL
    (by rw [hL.r1, (cur_even s₀ t).1]) (by rw [hL.r0, (cur_even s₀ t).2])) fun s₁ h₁ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (round_stepA hp (r := 2 * t + 1) (by omega_arith) coreB_ok (.inl ⟨rfl, rfl⟩) h₁
    (by rw [h₁.r0, (cur_odd s₀ t).1]) (by rw [h₁.r1, (cur_odd s₀ t).2])) fun s₂ h₂ => ?_
  have h₂' : LInvA s₀ M (2 * (t + 1)) s₂ := by
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega_arith]; exact h₂
  refine wp_ldr (a := A (scp s₀) rcPtr) (by decide) (by rw [h₂.r1])
    (by rw [h₂.rd, h₂.wr]; exact mem_rd (hp.scr_in (by decide))) fun s₃ u₃ => ?_
  refine wp_sub (op2_reg _ _) fun s₄ u₄ => wp_cmp (op2_imm (by decide)) fun s₅ u₅ hz => WP.block_nil ?_
  have hT : s₄.gpr T = BitVec.ofNat 32 (216 + 16 * t) := by
    rw [u₄.gpr, u₃.gpr, u₃.other .r1 (by decide), h₂'.ptr, h₂.r1]
    show scp s₀ + _ - scp s₀ = _
    rw [BitVec.add_comm, BitVec.add_sub_cancel, show 200 + 8 * (2 * (t + 1)) = 216 + 16 * t by omega_arith]
  rw [hT, show (392 : BitVec 32) = BitVec.ofNat 32 392 from rfl,
    VG.Proof.MdStream.Arm.sub_beq (by omega_arith) (by omega_arith)] at hz
  have hs₅ : LInvA s₀ M (2 * (t + 1)) s₅ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [u₅.gpr, u₄.other .r0 (by decide), u₃.other .r0 (by decide), h₂'.r0]
    · rw [u₅.gpr, u₄.other .r1 (by decide), u₃.other .r1 (by decide), h₂'.r1]
    · rw [u₅.rd, u₄.rd, u₃.rd, h₂'.rd]
    · rw [u₅.wr, u₄.wr, u₃.wr, h₂'.wr]
    · rw [u₅.sp, u₄.sp, u₃.sp, h₂'.sp]
    · rw [u₅.mem, u₄.mem, u₃.mem, h₂'.ptr]
    · rw [u₅.mem, u₄.mem, u₃.mem]; exact h₂'.state
    · rw [u₅.mem, u₄.mem, u₃.mem]; exact h₂'.kept
  by_cases hlast : t + 1 = 12
  · refine .inl ⟨by rw [eval_ne, hz, decide_eq_true (by omega_arith)]; rfl, ?_⟩
    rw [show 24 = 2 * (t + 1) by omega_arith]; exact hs₅
  · exact .inr ⟨by rw [eval_ne, hz, decide_eq_false (by omega_arith)]; rfl, by omega_arith, hs₅⟩

/-- The rounds, from some state interleaved in the scratch space and
whatever its round constants: they return, keep `lr`, leave some state
interleaved in the scratch space, and keep the words where the callee-saved
registers are saved. -/
theorem rounds_any {s₀ : State} (hp : Pre s₀) {K : KState} (hK : Stored s₀.mem (scp s₀) K) :
    WP isa rounds s₀ fun s' => s'.gpr .lr = s₀.gpr .lr ∧ (∃ K', Stored s'.mem (scp s₀) K') ∧
      ∀ d, 396 ≤ d → d + 4 ≤ 432 → s'.mem.readW (A (scp s₀) d) 32 = s₀.mem.readW (A (scp s₀) d) 32 := by
  have fC := hp.fitC
  unfold rounds
  refine WP.seq ?_
  refine wp_str (a := A (scp s₀) lrSave) (by decide) rfl (hp.scr_in (by decide)) fun s₁ u₁ => ?_
  refine wp_add (op2_imm (by decide)) fun s₂ u₂ => ?_
  refine wp_str (a := A (scp s₀) rcPtr) (by decide) (by rw [u₂.other .r1 (by decide), u₁.gpr])
    (by rw [u₂.wr, u₁.wr]; exact hp.scr_in (by decide)) fun s₃ u₃ => WP.block_nil ?_
  have hm : s₃.mem = (s₀.mem.writeW (A (scp s₀) lrSave) (s₀.gpr .lr)).writeW (A (scp s₀) rcPtr) (rcp s₀ 0) := by
    rw [u₃.mem, u₂.mem, u₁.mem, u₂.gpr, u₁.gpr]; rfl
  have keep : ∀ d, d + 4 ≤ 512 → d + 4 ≤ 392 ∨ 396 ≤ d → d + 4 ≤ 432 ∨ 436 ≤ d →
      s₃.mem.readW (A (scp s₀) d) 32 = s₀.mem.readW (A (scp s₀) d) 32 := fun d hd' h₁ h₂ => by
    rw [hm, readW_writeW_A _ fC _ hd' (by decide) (by simp only [rcPtr]; omega_arith),
      readW_writeW_A _ fC _ hd' (by decide) (by simp only [lrSave]; omega_arith)]
  have hlr : s₃.mem.readW (A (scp s₀) lrSave) 32 = s₀.gpr .lr := by
    rw [hm, readW_writeW_A _ fC _ (by decide) (by decide) (by decide), Mem.readW_writeW_self32]
  have h₀ : LInvA s₀ s₃.mem 0 s₃ := by
    refine ⟨by rw [u₃.gpr, u₂.other .r0 (by decide), u₁.gpr], by rw [u₃.gpr, u₂.other .r1 (by decide), u₁.gpr],
      by rw [u₃.rd, u₂.rd, u₁.rd], by rw [u₃.wr, u₂.wr, u₁.wr], by rw [u₃.sp, u₂.sp, u₁.sp],
      by rw [hm, Mem.readW_writeW_self32], ⟨K, fun j hj h hh => ?_⟩, fun _ _ _ => rfl⟩
    have hc : cur s₀ 0 = scp s₀ := by simp [cur]
    rw [hc, wordAddr_eq, keep _ (by omega_arith) (.inl (by omega_arith)) (.inl (by omega_arith)), ← wordAddr_eq]
    exact hK j hj h hh
  refine WP.seq (WP.mono (Q := LInvA s₀ s₃.mem 24) ?_ fun s₄ h₄ => ?_)
  · let Inv : Nat → State → Prop := fun n s => ∃ t, n = 12 - t ∧ t < 12 ∧ LInvA s₀ s₃.mem (2 * t) s
    refine WP.loop (M := isa) Inv (fun n s ⟨t, hn, ht, hL⟩ => ?_) 12 s₃ ⟨0, rfl, by omega_arith, h₀⟩
    refine WP.mono (body_okA hp ht hL) fun s' h => ?_
    rcases h with ⟨he, hL'⟩ | ⟨he, ht', hL'⟩
    · exact .inl ⟨he, hL'⟩
    · exact .inr ⟨he, 12 - (t + 1), by omega_arith, t + 1, rfl, ht', hL'⟩
  have hc : cur s₀ 24 = scp s₀ := by simp [cur]
  refine wp_ldr (a := A (scp s₀) lrSave) (by decide) (by rw [h₄.r1])
    (by rw [h₄.rd, h₄.wr]; exact mem_rd (hp.scr_in (by decide))) fun s₅ u₅ => WP.block_nil ?_
  obtain ⟨K', hK'⟩ := h₄.state
  refine ⟨by rw [u₅.gpr, h₄.kept _ (by decide) (by decide), hlr], ⟨K', by rw [u₅.mem, ← hc]; exact hK'⟩,
    fun d hd hd' => by
      rw [u₅.mem, h₄.kept d hd (by omega_arith), keep d (by omega_arith) (.inr hd) (.inl hd')]⟩

section
variable {s : State} {st scr : BitVec 32} (h0 : s.gpr .r0 = st) (h1 : s.gpr .r1 = scr)
  (fS : st.toNat + 200 ≤ 2 ^ 32) (fC : scr.toNat + 512 ≤ 2 ^ 32)
  (d₁ : Region.Disjoint (regR st 200) (regR scr 512))
  (hw : Covers [regR st 200, regR scr 512] s.wr) {Q : State → Prop}
include h0 h1 fS fC d₁ hw

/-- Calling the rounds on some state interleaved in the scratch space at
`r1`, whatever its round constants. -/
theorem rounds_callA {K : KState} (hK : Stored s.mem scr K)
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → s'.gpr .r0 = st → s'.gpr .r1 = scr →
      Frame [regR st 200, regR scr 512] s.mem s'.mem → (∃ K', Stored s'.mem scr K') →
      (∀ d, 396 ≤ d → d + 4 ≤ 432 → s'.mem.readW (A scr d) 32 = s.mem.readW (A scr d) 32) → Q s') :
    WP isa roundsCall s Q := by
  have c0 : s.callEntry.gpr .r0 = st := (State.callEntry_gpr _ (by decide)).trans h0
  have c1 : s.callEntry.gpr .r1 = scr := (State.callEntry_gpr _ (by decide)).trans h1
  refine call_kept (pre := fun t => Pre t ∧ Stored t.mem (scp t) K)
    (post := fun t t' => (∃ K', Stored t'.mem (scp t) K') ∧
      ∀ d, 396 ≤ d → d + 4 ≤ 432 → t'.mem.readW (A (scp t) d) 32 = t.mem.readW (A (scp t) d) 32)
    (fun t ht => WP.mono (rounds_any ht.1 ht.2) fun _ h => ⟨h.1, h.2⟩) ⟨pre_entry h0 h1 fS fC d₁, ?_⟩
    (covers_all hw) hw (fun s' hrd hwr hsp hf hg hpost => ?_) rfl
  · show Stored s.mem (s.callEntry.gpr .r1) K
    rw [c1]; exact hK
  have hpost' : (∃ K', Stored s'.mem (s.callEntry.gpr .r1) K') ∧
      ∀ d, 396 ≤ d → d + 4 ≤ 432 →
        s'.mem.readW (A (s.callEntry.gpr .r1) d) 32 = s.mem.readW (A (s.callEntry.gpr .r1) d) 32 := hpost
  rw [c1] at hpost'
  exact hQ s' hrd hwr hsp (by rw [hg _ (fun i hi => permute_r0 i (mem_rounds hi)) (by decide), h0])
    (by rw [hg _ (fun i hi => permute_r1 i (mem_rounds hi)) (by decide), h1]) hf hpost'.1 hpost'.2

end

/-! ## The function -/

/-- Lanes 17 to 24, past SHAKE256's rate, are zero. -/
def Cap (K : KState) : Prop := ∀ j, 17 ≤ j → j < 25 → K[j]! = 0

/-- The state `enterRate` interleaves: lanes 0 to 16 of `K`, and zero. -/
def rateState (K : KState) : KState := Vector.ofFn fun i : Fin 25 => if i.val < 17 then K[i] else 0

theorem rateState_cap {K : KState} (h : Cap K) : rateState K = K := by
  apply Vector.ext; intro i hi
  simp only [rateState, Vector.getElem_ofFn]
  split
  · rfl
  · rename_i h'
    have := h i (by omega_arith) hi
    rw [getElem!_pos K i hi] at this
    exact this.symm

theorem stored_rate {m m' : Mem} {b st : BitVec 32} (hfit : st.toNat + 200 ≤ 2 ^ 32)
    (h : ∀ j < 25, ∀ h < 2, m'.readW (wordAddr b (2 * j + h)) 32 =
      stw (if j < 17 then m.readW (wordAddr st (2 * j + 1)) 32 ++ m.readW (wordAddr st (2 * j)) 32 else 0) j h) :
    Stored m' b (rateState (stateAt m (State.addr st))) := by
  intro j hj h' hh
  rw [h j hj h' hh, getElem!_pos _ j hj]
  simp only [rateState, Vector.getElem_ofFn]
  split
  · rw [Fin.getElem_fin, stateAt_get hfit m hj, ← lane_words]
  · rfl

/-- Saving registers above the round constants keeps the words below. -/
theorem saveMemA_keep {b : BitVec 32} (hfit : b.toNat + 512 ≤ 2 ^ 32) (g : Reg → BitVec 32) :
    ∀ (l : List (Reg × Nat)) (m : Mem), (∀ p ∈ l, 396 ≤ p.2 ∧ p.2 + 4 ≤ 512) →
      ∀ d, d + 4 ≤ 396 → (saveMemA m b g l).readW (A b d) 32 = m.readW (A b d) 32
  | [], _, _, _, _ => rfl
  | p :: l, m, hl, d, hd => by
    have hp := hl p (List.mem_cons_self ..)
    rw [saveMemA, saveMemA_keep hfit g l _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) d hd,
      readW_writeW_A _ hfit _ (by omega_arith) hp.2 (.inl (by omega_arith))]

/-- What the rounds leave, whether or not the round constants are there. -/
structure Mid (s₀ : State) (K : KState) (s₂ s₃ : State) : Prop where
  rd : s₃.rd = s₂.rd
  wr : s₃.wr = s₂.wr
  sp : s₃.sp = s₂.sp
  r0 : s₃.gpr .r0 = stp s₀
  r1 : s₃.gpr .r1 = scp s₀
  kept : ∀ d, 396 ≤ d → d + 4 ≤ 432 → s₃.mem.readW (A (scp s₀) d) 32 = s₂.mem.readW (A (scp s₀) d) 32
  st : ∃ K', Stored s₃.mem (scp s₀) K' ∧ (RCs (scp s₀) s₀.mem → K' = keccakF K ∧ RCs (scp s₀) s₃.mem)

/-- `permRateOut k`: it keeps the callee-saved registers; with lanes 17 to
24 zero and the round constants in the scratch space, its first `k` lanes
are those of the permuted state; it keeps the round constants. -/
theorem rateOut_correct {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) {s₀ : State} (hp : Pre s₀) :
    WP isa (permRateOut k) s₀ fun s' =>
      (∀ r ∈ preserved, s'.gpr r = s₀.gpr r) ∧
      (Cap (A₀ s₀) → RCs (scp s₀) s₀.mem →
        ∀ j < k, (stateAt s'.mem (State.addr (stp s₀)))[j]! = (keccakF (A₀ s₀))[j]!) ∧
      (RCs (scp s₀) s₀.mem → RCs (scp s₀) s'.mem) := by
  have fC := hp.fitC
  have fS := hp.fitS
  have hk8 : 8 * k ≤ 32 := by rcases hk with rfl | rfl | rfl <;> decide
  unfold permRateOut
  refine WP.seq ?_
  rw [← List.append_nil (saved.map _)]
  refine saveA_ok saved s₀ _ (fun p hp' => ⟨(saved_ok p hp').2.1, hp.scr_in (by have := saved_ok p hp'; omega)⟩)
    fun s₁ g₁ rd₁ wr₁ sp₁ m₁ => WP.block_nil ?_
  have f₁ : Frame [regR (scp s₀) 512] s₀.mem s₁.mem := by
    rw [m₁]; exact saveMemA_frame fC _ _ _ (fun p hp' => by have := saved_ok p hp'; omega)
  have hA : stateAt s₁.mem (State.addr (stp s₀)) = A₀ s₀ :=
    stateAt_eq fS fun j hj => by
      rw [rd64_frame f₁ (fun r hr => by simp at hr; subst hr; exact hp.disj) fS (by omega_arith),
        ← stateAt_get fS _ hj]
      exact (getElem!_pos _ j hj).symm
  have g0 : s₁.gpr .r0 = stp s₀ := by rw [g₁]
  have g1 : s₁.gpr .r1 = scp s₀ := by rw [g₁]
  -- `enterRate`
  refine WP.seq ?_
  obtain ⟨s₂, hs₂, hst₂, rd₂, wr₂, sp₂, r0₂, r1₂, f₂⟩ :=
    enterRate_ok (hp.ok_sc (c := cfg .r0 .r1) wr₁ g0 g1 rfl rfl (by decide) (by decide))
  refine WP.of_runBlock ⟨s₂, hs₂, ?_⟩
  rw [g0, g1] at hst₂
  rw [g1] at f₂ r1₂
  rw [g0] at r0₂
  have hS₂ : Stored s₂.mem (scp s₀) (rateState (A₀ s₀)) := by rw [← hA]; exact stored_rate fS hst₂
  have k₂ : ∀ d, 200 ≤ d → d + 4 ≤ 512 → s₂.mem.readW (A (scp s₀) d) 32 = s₁.mem.readW (A (scp s₀) d) 32 :=
    fun d hd hd' => f₂.readW (Region.contains_self _ _)
      (by simpa using hp.off_scr (d := d) (n := 4) (k := 200) hd hd' (by decide)) (by decide)
  have rc₂ : RCs (scp s₀) s₀.mem → RCs (scp s₀) s₂.mem := fun h => h.keep fun d hd hd' => by
    rw [k₂ d hd (by omega_arith), m₁]
    exact saveMemA_keep fC _ saved _ (fun p hp' => by have := saved_ok p hp'; omega) d (by omega_arith)
  have hw₂ : Covers [regR (stp s₀) 200, regR (scp s₀) 512] s₂.wr := by
    rw [wr₂, wr₁, hp.wr]; exact covers_of (N := 512) (Nat.le_refl _) (by simp) (by simp)
  -- the rounds
  refine WP.seq (WP.mono (Q := Mid s₀ (rateState (A₀ s₀)) s₂) ?_ fun s₃ h₃ => ?_)
  · by_cases ha : RCs (scp s₀) s₀.mem
    · exact rounds_call r0₂ r1₂ fS fC hp.disj hw₂ hS₂ (rc₂ ha)
        fun s' rd wr sp r0 r1 _ hst hrc kept => ⟨rd, wr, sp, r0, r1, kept, _, hst, fun _ => ⟨rfl, hrc⟩⟩
    · exact rounds_callA r0₂ r1₂ fS fC hp.disj hw₂ hS₂
        fun s' rd wr sp r0 r1 _ ⟨K', hK'⟩ kept => ⟨rd, wr, sp, r0, r1, kept, K', hK', fun h => absurd h ha⟩
  obtain ⟨K', hK', hK'v⟩ := h₃.st
  -- `leaveOut`
  refine WP.seq ?_
  have hok₃ : Ok (cfgC .r0 k) s₃ :=
    ok_of (c := cfgC .r0 k) (lb := 200) (le := 512) h₃.r0 h₃.r1
      (by rw [h₃.wr, wr₂, wr₁, hp.wr]; simp) (by rw [h₃.wr, wr₂, wr₁, hp.wr]; simp) fS fC
      (by show 4 * (2 * k) ≤ 200; omega_arith) (by show 4 * 50 ≤ 512; decide) hp.disj
  obtain ⟨s₄, hs₄, hl₄, rd₄, wr₄, sp₄, r0₄, r1₄, f₄⟩ := leaveOut_ok hk hok₃ (by rw [h₃.r1]; exact hK')
  refine WP.of_runBlock ⟨s₄, hs₄, ?_⟩
  rw [h₃.r0] at hl₄ f₄
  rw [h₃.r1] at r1₄
  have f₄' : Frame [regR (stp s₀) 200] s₃.mem s₄.mem := f₄.sub fun r hr => ⟨_, List.mem_singleton_self _, by
    rw [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by omega_arith)⟩
  have k₄ : ∀ d, d + 4 ≤ 512 → s₄.mem.readW (A (scp s₀) d) 32 = s₃.mem.readW (A (scp s₀) d) 32 :=
    fun d hd => f₄'.readW (Region.contains_self _ _) (by simpa using hp.off_st (d := d) (n := 4) hd (by decide))
      (by decide)
  -- the registers
  rw [show restore = saved.map (fun p => Instr.ldr p.1 .r1 p.2) ++ [] by rw [List.append_nil]; rfl]
  refine restoreA_ok saved s₄ _ (by decide) (fun p hp' => ⟨(saved_ok p hp').1, (saved_ok p hp').2.1, ?_⟩)
    fun s' ho _ hm => WP.block_nil ⟨fun r hr => ?_, fun hcap ha j hj => ?_, fun ha => ?_⟩
  · rw [rd₄, wr₄, h₃.rd, h₃.wr, rd₂, wr₂, rd₁, wr₁, r1₄]
    exact mem_rd (hp.scr_in (by have := saved_ok p hp'; omega))
  · obtain ⟨p, hp', rfl⟩ := preserved_saved r hr
    obtain ⟨-, -, a, b⟩ := saved_ok p hp'
    rw [ho p hp', r1₄, k₄ _ (by omega_arith), h₃.kept _ a b, k₂ _ (by omega_arith) (by omega_arith), m₁]
    exact saveMemA_saved _ fC _ p hp'
  · obtain ⟨e, -⟩ := hK'v ha
    rw [hm, getElem!_pos _ j (by omega_arith), stateAt_get fS _ (by omega_arith), ← lane_words, hl₄ j hj, e,
      rateState_cap hcap]
  · obtain ⟨-, h₃rc⟩ := hK'v ha
    rw [hm]
    exact h₃rc.keep fun d _ hd' => k₄ d (by omega_arith)

/-! ## The rounds and the output alone -/

/-- Any memory holds some state, interleaved. -/
theorem stored_any (m : Mem) (b : BitVec 32) : ∃ K, Stored m b K := by
  have key : ∀ (v : Lane) (w : BitVec 32) (j h : Nat), half h v = w.rotateRight (rot j h) → w = stw v j h :=
    fun v w j h e => by
      rw [stw, e, ror_ror]
      exact (ror_of_mod (by have := rot_lt j h; simp only [sub32]; omega_arith) _).symm
  have hl : ∀ j : Fin 25, ∃ v : Lane, ∀ h < 2, m.readW (wordAddr b (2 * j.val + h)) 32 = stw v j.val h := by
    intro j
    obtain ⟨v, h0, h1⟩ := half_surj ((m.readW (wordAddr b (2 * j.val + 0)) 32).rotateRight (rot j.val 0))
      ((m.readW (wordAddr b (2 * j.val + 1)) 32).rotateRight (rot j.val 1))
    refine ⟨v, fun h hh => ?_⟩
    rcases (show h = 0 ∨ h = 1 by omega_arith) with rfl | rfl
    exacts [key _ _ _ _ h0, key _ _ _ _ h1]
  refine ⟨Vector.ofFn fun j => Classical.choose (hl j), fun j hj h hh => ?_⟩
  rw [getElem!_pos _ j hj, Vector.getElem_ofFn]
  exact Classical.choose_spec (hl ⟨j, hj⟩) h hh

/-- The words of an interleaved state determine it. -/
theorem Stored.unique {m : Mem} {b : BitVec 32} {K K' : KState} (h₁ : Stored m b K) (h₂ : Stored m b K') :
    K = K' := by
  apply Vector.ext; intro j hj
  apply BitVec.eq_of_getLsbD_eq; intro q hq
  have e : ∀ h < 2, half h K[j]! = half h K'[j]! := fun h hh => by
    rw [← stw_ror K[j]! j h, ← stw_ror K'[j]! j h, ← h₁ j hj h hh, ← h₂ j hj h hh]
  have := congrArg (fun x : BitVec 32 => x.getLsbD (q / 2)) (e (q % 2) (Nat.mod_lt _ (by decide)))
  simp only [getLsbD_half, show q / 2 < 32 by omega_arith, decide_true, Bool.true_and,
    show 2 * (q / 2) + q % 2 = q by omega_arith] at this
  rwa [getElem!_pos K j hj, getElem!_pos K' j hj] at this

/-- What the rounds leave, from a state interleaved in the scratch space,
with the round constants there or not. -/
structure MidO (s₀ : State) (s₂ s₃ : State) : Prop where
  rd : s₃.rd = s₂.rd
  wr : s₃.wr = s₂.wr
  sp : s₃.sp = s₂.sp
  r0 : s₃.gpr .r0 = stp s₀
  r1 : s₃.gpr .r1 = scp s₀
  kept : ∀ d, 396 ≤ d → d + 4 ≤ 432 → s₃.mem.readW (A (scp s₀) d) 32 = s₂.mem.readW (A (scp s₀) d) 32
  st : ∃ K', Stored s₃.mem (scp s₀) K' ∧
    ∀ K, Stored s₀.mem (scp s₀) K → RCs (scp s₀) s₀.mem → K' = keccakF K ∧ RCs (scp s₀) s₃.mem

/-- `permOut k`: it keeps the callee-saved registers; with the state `K`
interleaved in the scratch space and the round constants there, its first
`k` lanes are those of `keccakF K`; it keeps the round constants. -/
theorem out_correct {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) {s₀ : State} (hp : Pre s₀) :
    WP isa (permOut k) s₀ fun s' =>
      (∀ r ∈ preserved, s'.gpr r = s₀.gpr r) ∧
      (∀ K, Stored s₀.mem (scp s₀) K → RCs (scp s₀) s₀.mem →
        ∀ j < k, (stateAt s'.mem (State.addr (stp s₀)))[j]! = (keccakF K)[j]!) ∧
      (RCs (scp s₀) s₀.mem → RCs (scp s₀) s'.mem) := by
  have fC := hp.fitC
  have fS := hp.fitS
  unfold permOut
  refine WP.seq ?_
  rw [← List.append_nil (saved.map _)]
  refine saveA_ok saved s₀ _ (fun p hp' => ⟨(saved_ok p hp').2.1, hp.scr_in (by have := saved_ok p hp'; omega)⟩)
    fun s₁ g₁ rd₁ wr₁ sp₁ m₁ => WP.block_nil ?_
  have g0 : s₁.gpr .r0 = stp s₀ := by rw [g₁]
  have g1 : s₁.gpr .r1 = scp s₀ := by rw [g₁]
  have k₁ : ∀ d, d + 4 ≤ 396 → s₁.mem.readW (A (scp s₀) d) 32 = s₀.mem.readW (A (scp s₀) d) 32 := fun d hd => by
    rw [m₁]; exact saveMemA_keep fC _ saved _ (fun p hp' => by have := saved_ok p hp'; omega) d hd
  have st₁ : ∀ K, Stored s₀.mem (scp s₀) K → Stored s₁.mem (scp s₀) K := fun K hK j hj h hh => by
    rw [wordAddr_eq, k₁ _ (by omega_arith), ← wordAddr_eq]; exact hK j hj h hh
  have rc₁ : RCs (scp s₀) s₀.mem → RCs (scp s₀) s₁.mem := fun h => h.keep fun d hd hd' => k₁ d (by omega_arith)
  have hw₁ : Covers [regR (stp s₀) 200, regR (scp s₀) 512] s₁.wr := by
    rw [wr₁, hp.wr]; exact covers_of (N := 512) (Nat.le_refl _) (by simp) (by simp)
  -- the rounds
  refine WP.seq (WP.mono (Q := MidO s₀ s₁) ?_ fun s₃ h₃ => ?_)
  · by_cases ha : ∃ K, Stored s₀.mem (scp s₀) K ∧ RCs (scp s₀) s₀.mem
    · obtain ⟨K, hK, hrc⟩ := ha
      exact rounds_call g0 g1 fS fC hp.disj hw₁ (st₁ K hK) (rc₁ hrc)
        fun s' rd wr sp r0 r1 _ hst hrc' kept => ⟨rd, wr, sp, r0, r1, kept, _, hst, fun K' hK' _ => ⟨by
          rw [Stored.unique hK' hK], hrc'⟩⟩
    · obtain ⟨K, hK⟩ := stored_any s₁.mem (scp s₀)
      exact rounds_callA g0 g1 fS fC hp.disj hw₁ hK
        fun s' rd wr sp r0 r1 _ ⟨K', hK'⟩ kept => ⟨rd, wr, sp, r0, r1, kept, K', hK',
          fun K'' h₁ h₂ => absurd ⟨K'', h₁, h₂⟩ ha⟩
  obtain ⟨K', hK', hK'v⟩ := h₃.st
  -- `leaveOut`
  refine WP.seq ?_
  have hok₃ : Ok (cfgC .r0 k) s₃ :=
    ok_of (c := cfgC .r0 k) (lb := 200) (le := 512) h₃.r0 h₃.r1
      (by rw [h₃.wr, wr₁, hp.wr]; simp) (by rw [h₃.wr, wr₁, hp.wr]; simp) fS fC
      (by show 4 * (2 * k) ≤ 200; omega_arith) (by show 4 * 50 ≤ 512; decide) hp.disj
  obtain ⟨s₄, hs₄, hl₄, rd₄, wr₄, sp₄, r0₄, r1₄, f₄⟩ := leaveOut_ok hk hok₃ (by rw [h₃.r1]; exact hK')
  refine WP.of_runBlock ⟨s₄, hs₄, ?_⟩
  rw [h₃.r0] at hl₄ f₄
  rw [h₃.r1] at r1₄
  have f₄' : Frame [regR (stp s₀) 200] s₃.mem s₄.mem := f₄.sub fun r hr => ⟨_, List.mem_singleton_self _, by
    rw [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by omega_arith)⟩
  have k₄ : ∀ d, d + 4 ≤ 512 → s₄.mem.readW (A (scp s₀) d) 32 = s₃.mem.readW (A (scp s₀) d) 32 :=
    fun d hd => f₄'.readW (Region.contains_self _ _) (by simpa using hp.off_st (d := d) (n := 4) hd (by decide))
      (by decide)
  -- the registers
  rw [show restore = saved.map (fun p => Instr.ldr p.1 .r1 p.2) ++ [] by rw [List.append_nil]; rfl]
  refine restoreA_ok saved s₄ _ (by decide) (fun p hp' => ⟨(saved_ok p hp').1, (saved_ok p hp').2.1, ?_⟩)
    fun s' ho _ hm => WP.block_nil ⟨fun r hr => ?_, fun K hK ha j hj => ?_, fun ha => ?_⟩
  · rw [rd₄, wr₄, h₃.rd, h₃.wr, rd₁, wr₁, r1₄]
    exact mem_rd (hp.scr_in (by have := saved_ok p hp'; omega))
  · obtain ⟨p, hp', rfl⟩ := preserved_saved r hr
    obtain ⟨-, -, a, b⟩ := saved_ok p hp'
    rw [ho p hp', r1₄, k₄ _ (by omega_arith), h₃.kept _ a b, m₁]
    exact saveMemA_saved _ fC _ p hp'
  · obtain ⟨e, -⟩ := hK'v K hK ha
    rw [hm, getElem!_pos _ j (by omega_arith), stateAt_get fS _ (by omega_arith), ← lane_words, hl₄ j hj, e]
  · obtain ⟨K, hK⟩ := stored_any s₀.mem (scp s₀)
    obtain ⟨-, h₃rc⟩ := hK'v K hK ha
    rw [hm]
    exact h₃rc.keep fun d _ hd' => k₄ d (by omega_arith)

/-! ## Its contracts, and its calls -/

/-- The contract of `vg_keccak_f1600_rate_out{k}` (`permRateOut k`):
`vg_keccak_f1600`'s (`Proof.Sha3.permuteArm`) for a state whose lanes 17 to
24 are zero, with the round constants in the scratch space; its first `k`
lanes are those of the permuted state, and the round constants are kept. -/
def rateOutArm (k : Nat) : Contract Arm.isa where
  pre s := Proof.Sha3.permuteArm.pre s ∧ Cap (stateAt s.mem (State.addr (s.gpr .r0))) ∧ RCs (s.gpr .r1) s.mem
  post s s' := (∀ j < k, (stateAt s'.mem (State.addr (s.gpr .r0)))[j]! =
      (keccakF (stateAt s.mem (State.addr (s.gpr .r0))))[j]!) ∧ RCs (s.gpr .r1) s'.mem
  pub := Proof.Sha3.permuteArm.pub

/-- What returning and constant time are proven from: `vg_keccak_f1600`'s
precondition alone. -/
def permRegions : Contract Arm.isa where
  pre := Proof.Sha3.permuteArm.pre
  post _ _ := True
  pub := Proof.Sha3.permuteArm.pub

theorem rateOut_hv {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) : ∀ s, (rateOutArm k).pre s →
    ∃ t s', Exec isa (permRateOut k) s t s' ∧ abiPreserved s s' ∧ (rateOutArm k).post s s' := by
  intro s ⟨hs, hc, hr⟩
  obtain ⟨t, s', he, h₁, h₂, h₃⟩ := rateOut_correct hk (pre_of s hs)
  exact ⟨t, s', he, ⟨h₁, Exec.sp he⟩, h₂ hc hr, h₃ hr⟩

theorem rateOut_hvR {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) : ∀ s, permRegions.pre s →
    ∃ t s', Exec isa (permRateOut k) s t s' ∧ abiPreserved s s' ∧ permRegions.post s s' := by
  intro s hs
  obtain ⟨t, s', he, h₁, -, -⟩ := rateOut_correct hk (pre_of s hs)
  exact ⟨t, s', he, ⟨h₁, Exec.sp he⟩, trivial⟩

theorem permute_hvR : ∀ s, permRegions.pre s →
    ∃ t s', Exec isa permute s t s' ∧ abiPreserved s s' ∧ permRegions.post s s' := fun s hs =>
  let ⟨t, s', he, h₁, _⟩ := permute_verified.1 s hs
  ⟨t, s', he, h₁, trivial⟩

theorem permute_ctR : ConstantTime isa permRegions.pre permRegions.pub permute := permute_verified.2.1

theorem rateOut2_ct : ConstantTime isa permRegions.pre permRegions.pub (permRateOut 2) :=
  VG.Taint.constantTime (A := VG.Arm.taint) τ₀ (fun _ _ h₁ h₂ hp => agree₀ h₁ h₂ hp) (by taint_decide)

theorem rateOut3_ct : ConstantTime isa permRegions.pre permRegions.pub (permRateOut 3) :=
  VG.Taint.constantTime (A := VG.Arm.taint) τ₀ (fun _ _ h₁ h₂ hp => agree₀ h₁ h₂ hp) (by taint_decide)

theorem rateOut4_ct : ConstantTime isa permRegions.pre permRegions.pub (permRateOut 4) :=
  VG.Taint.constantTime (A := VG.Arm.taint) τ₀ (fun _ _ h₁ h₂ hp => agree₀ h₁ h₂ hp) (by taint_decide)

/-- `permRateOut k` is constant time: only the pointers affect its timing. -/
theorem rateOut_ct {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) :
    ConstantTime isa permRegions.pre permRegions.pub (permRateOut k) := by
  rcases hk with rfl | rfl | rfl
  exacts [rateOut2_ct, rateOut3_ct, rateOut4_ct]

theorem rateOut_noFrames {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) : (permRateOut k).noFrames = true := by
  rcases hk with rfl | rfl | rfl <;> lit_decide

/-- It writes neither `r0` nor `r1`. -/
theorem rateOut_keeps {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) :
    ((instrs (permRateOut k)).all fun i => !clobbers i .r0 && !clobbers i .r1) = true := by
  rw [← Code.allInstrs_eq]
  rcases hk with rfl | rfl | rfl <;> lit_decide

theorem rateOut_r0 {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) : ∀ i ∈ instrs (permRateOut k), clobbers i .r0 = false :=
  fun i hi => by
    have h := List.all_eq_true.mp (rateOut_keeps hk) i hi
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1

theorem rateOut_r1 {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) : ∀ i ∈ instrs (permRateOut k), clobbers i .r1 = false :=
  fun i hi => by
    have h := List.all_eq_true.mp (rateOut_keeps hk) i hi
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.2

/-- Calling `vg_keccak_f1600_rate_out{k}` on the state at `r0`, whose lanes
17 to 24 are zero, with scratch space at `r1` that holds the round
constants: the callee-saved registers other than `lr`, and `r0` and `r1`,
are kept, the first `k` lanes are those of the permuted state, and the round
constants are kept. -/
theorem rateOutCall_ok {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) {s : State} {st scr : BitVec 32}
    (h0 : s.gpr .r0 = st) (h1 : s.gpr .r1 = scr)
    (fS : st.toNat + 200 ≤ 2 ^ 32) (fC : scr.toNat + 512 ≤ 2 ^ 32)
    (d₁ : Region.Disjoint (regR st 200) (regR scr 512))
    (hw : Covers [regR st 200, regR scr 512] s.wr) (hcap : Cap (stateAt s.mem (State.addr st)))
    (hrc : RCs scr s.mem) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      (∀ r ∈ preserved, r ≠ .lr → s'.gpr r = s.gpr r) → s'.gpr .r0 = st → s'.gpr .r1 = scr →
      Frame [regR st 200, regR scr 512] s.mem s'.mem →
      (∀ j < k, (stateAt s'.mem (State.addr st))[j]! = (keccakF (stateAt s.mem (State.addr st)))[j]!) →
      RCs scr s'.mem → Q s') :
    WP isa (rateOutCall k) s Q := by
  have c0 : s.callEntry.gpr .r0 = st := (State.callEntry_gpr _ (by decide)).trans h0
  have c1 : s.callEntry.gpr .r1 = scr := (State.callEntry_gpr _ (by decide)).trans h1
  refine WP.callCalls (k := rateOutArm k) (rateOut_hv hk)
    (rd := []) (wr := [regR st 200, regR scr 512]) ?_ ?_ hw ?_ (rateOut_noFrames hk)
  · simp only [rateOutArm, Proof.Sha3.permuteArm, State.withRegions_gpr, State.withRegions_rd,
      State.withRegions_wr, State.withRegions_mem, State.callEntry_mem, c0, c1]
    exact ⟨⟨trivial, trivial, d₁, fS, fC⟩, hcap, hrc⟩
  · intro a n h
    obtain ⟨r, hr, hc⟩ := hw a n (by simpa using h)
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  · intro s' hrd hwr hsp hf hcs hg hpost
    simp only [rateOutArm, State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem, c0, c1] at hpost
    exact hQ s' hrd hwr hsp hcs (by rw [hg _ (rateOut_r0 hk) (by decide), h0])
      (by rw [hg _ (rateOut_r1 hk) (by decide), h1]) hf hpost.1 hpost.2

/-! ## The rounds and the output alone: contracts and calls -/

/-- The contract of `vg_keccak_f1600_rounds_out{k}` (`permOut k`):
`vg_keccak_f1600`'s regions, with the round constants in the scratch space;
for the state `K` interleaved in the scratch space, its first `k` lanes are
those of `keccakF K`, and the round constants are kept. -/
def outArm (k : Nat) : Contract Arm.isa where
  pre s := Proof.Sha3.permuteArm.pre s ∧ RCs (s.gpr .r1) s.mem
  post s s' := (∀ K, Stored s.mem (s.gpr .r1) K →
      ∀ j < k, (stateAt s'.mem (State.addr (s.gpr .r0)))[j]! = (keccakF K)[j]!) ∧ RCs (s.gpr .r1) s'.mem
  pub := Proof.Sha3.permuteArm.pub

theorem out_hv {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) : ∀ s, (outArm k).pre s →
    ∃ t s', Exec isa (permOut k) s t s' ∧ abiPreserved s s' ∧ (outArm k).post s s' := by
  intro s ⟨hs, hr⟩
  obtain ⟨t, s', he, h₁, h₂, h₃⟩ := out_correct hk (pre_of s hs)
  exact ⟨t, s', he, ⟨h₁, Exec.sp he⟩, fun K hK => h₂ K hK hr, h₃ hr⟩

theorem out_hvR {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) : ∀ s, permRegions.pre s →
    ∃ t s', Exec isa (permOut k) s t s' ∧ abiPreserved s s' ∧ permRegions.post s s' := by
  intro s hs
  obtain ⟨t, s', he, h₁, -, -⟩ := out_correct hk (pre_of s hs)
  exact ⟨t, s', he, ⟨h₁, Exec.sp he⟩, trivial⟩

theorem out2_ct : ConstantTime isa permRegions.pre permRegions.pub (permOut 2) :=
  VG.Taint.constantTime (A := VG.Arm.taint) τ₀ (fun _ _ h₁ h₂ hp => agree₀ h₁ h₂ hp) (by taint_decide)

theorem out3_ct : ConstantTime isa permRegions.pre permRegions.pub (permOut 3) :=
  VG.Taint.constantTime (A := VG.Arm.taint) τ₀ (fun _ _ h₁ h₂ hp => agree₀ h₁ h₂ hp) (by taint_decide)

theorem out4_ct : ConstantTime isa permRegions.pre permRegions.pub (permOut 4) :=
  VG.Taint.constantTime (A := VG.Arm.taint) τ₀ (fun _ _ h₁ h₂ hp => agree₀ h₁ h₂ hp) (by taint_decide)

/-- `permOut k` is constant time: only the pointers affect its timing. -/
theorem out_ct {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) :
    ConstantTime isa permRegions.pre permRegions.pub (permOut k) := by
  rcases hk with rfl | rfl | rfl
  exacts [out2_ct, out3_ct, out4_ct]

theorem out_noFrames {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) : (permOut k).noFrames = true := by
  rcases hk with rfl | rfl | rfl <;> lit_decide

/-- It writes neither `r0` nor `r1`. -/
theorem out_keeps {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) :
    ((instrs (permOut k)).all fun i => !clobbers i .r0 && !clobbers i .r1) = true := by
  rw [← Code.allInstrs_eq]
  rcases hk with rfl | rfl | rfl <;> lit_decide

theorem out_r0 {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) : ∀ i ∈ instrs (permOut k), clobbers i .r0 = false :=
  fun i hi => by
    have h := List.all_eq_true.mp (out_keeps hk) i hi
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1

theorem out_r1 {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) : ∀ i ∈ instrs (permOut k), clobbers i .r1 = false :=
  fun i hi => by
    have h := List.all_eq_true.mp (out_keeps hk) i hi
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.2

/-- Calling `vg_keccak_f1600_rounds_out{k}` with the state `K` interleaved
in the scratch space at `r1`, which holds the round constants, and the
state's space at `r0`: the callee-saved registers other than `lr`, and `r0`
and `r1`, are kept, the first `k` lanes at `r0` are those of `keccakF K`,
and the round constants are kept. -/
theorem outCall_ok {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) {s : State} {st scr : BitVec 32}
    (h0 : s.gpr .r0 = st) (h1 : s.gpr .r1 = scr)
    (fS : st.toNat + 200 ≤ 2 ^ 32) (fC : scr.toNat + 512 ≤ 2 ^ 32)
    (d₁ : Region.Disjoint (regR st 200) (regR scr 512))
    (hw : Covers [regR st 200, regR scr 512] s.wr) {K : KState} (hK : Stored s.mem scr K)
    (hrc : RCs scr s.mem) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      (∀ r ∈ preserved, r ≠ .lr → s'.gpr r = s.gpr r) → s'.gpr .r0 = st → s'.gpr .r1 = scr →
      Frame [regR st 200, regR scr 512] s.mem s'.mem →
      (∀ j < k, (stateAt s'.mem (State.addr st))[j]! = (keccakF K)[j]!) →
      RCs scr s'.mem → Q s') :
    WP isa (outCall k) s Q := by
  have c0 : s.callEntry.gpr .r0 = st := (State.callEntry_gpr _ (by decide)).trans h0
  have c1 : s.callEntry.gpr .r1 = scr := (State.callEntry_gpr _ (by decide)).trans h1
  refine WP.callCalls (k := outArm k) (out_hv hk)
    (rd := []) (wr := [regR st 200, regR scr 512]) ?_ ?_ hw ?_ (out_noFrames hk)
  · simp only [outArm, Proof.Sha3.permuteArm, State.withRegions_gpr, State.withRegions_rd,
      State.withRegions_wr, State.withRegions_mem, State.callEntry_mem, c0, c1]
    exact ⟨⟨trivial, trivial, d₁, fS, fC⟩, hrc⟩
  · intro a n h
    obtain ⟨r, hr, hc⟩ := hw a n (by simpa using h)
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  · intro s' hrd hwr hsp hf hcs hg hpost
    simp only [outArm, State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem, c0, c1] at hpost
    exact hQ s' hrd hwr hsp hcs (by rw [hg _ (out_r0 hk) (by decide), h0])
      (by rw [hg _ (out_r1 hk) (by decide), h1]) hf (hpost.1 K hK) hpost.2

end VG.Proof.Sha3.Arm
