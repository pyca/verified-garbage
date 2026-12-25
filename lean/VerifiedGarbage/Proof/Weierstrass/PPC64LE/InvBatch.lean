module
-- separate module: the inverse's proof is split in a chain of modules, so that a change rebuilds only the modules after it

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.InvWords
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.InvSpec
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Divstep.State
import VerifiedGarbage.Proof.Divstep.Batch
import VerifiedGarbage.Proof.Divstep.Packed
import VerifiedGarbage.Proof.Bignum.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import VerifiedGarbage.Proof.Divstep.Tc

/-!
# Inversion by divsteps on PPC64LE: a batch

The slots of the inversion (`InvLay`), the state of the divsteps in memory
(`IInv`), a batch's `60` divsteps on the low words (`words_ok`), and a batch:
the divsteps, then `f`, `g`, `a`, `b` updated by their matrix, as
`Divstep.batchS` (`batch_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE

open VG VG.PPC64LE VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Inv VG.Proof.Mont.PPC64LE
open VG.Proof.Bignum.PPC64LE (Keep WP.keep)
open VG.Proof.Mont (word off Outside wordsVal)
open VG.Proof.Weierstrass (Unch)

/-- The slots, from the table and the own working space. -/
theorem slots (P : InvCfg) :
    P.L = P.M.n + 1 ∧ P.sF = P.tbl ∧ P.sG = P.tbl + 8 * P.M.n + 8 ∧ P.sA = P.tbl + 16 * P.M.n + 16 ∧
      P.sB = P.tbl + 24 * P.M.n + 24 ∧ P.sNF = P.tbl + 32 * P.M.n + 32 ∧ P.sNG = P.tbl + 40 * P.M.n + 40 ∧
      P.sT = P.wk ∧ P.sM = P.wk + 8 * P.M.n + 16 ∧ P.sE = P.wk + 8 * P.M.n + 48 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩ <;>
    simp only [InvCfg.L, InvCfg.sG, InvCfg.sA, InvCfg.sB, InvCfg.sNF, InvCfg.sNG, InvCfg.sM, InvCfg.sE] <;> omega

/-- The state of the divsteps in memory: `E = ~d` at `sE`, `f`, `g`, `a`, `b`
(two's complement, `n + 1` words). -/
structure IInv (P : InvCfg) (base : Addr) (I : Divstep.IState) (s : State) : Prop where
  d : word s.mem base P.sE = ~~~BitVec.ofInt 64 I.d
  f : (wordsVal s.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = I.f % ((2 ^ (64 * P.L) : Nat) : Int)
  g : (wordsVal s.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = I.g % ((2 ^ (64 * P.L) : Nat) : Int)
  a : (wordsVal s.mem base P.sA P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = I.a % ((2 ^ (64 * P.L) : Nat) : Int)
  b : (wordsVal s.mem base P.sB P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = I.b % ((2 ^ (64 * P.L) : Nat) : Int)

/-- The low word of numbers of `L` words congruent modulo `2^(64 L)`. -/
theorem low_cong {L : Nat} (hL : 1 ≤ L) {m : Mem} {base : Addr} {d : Nat} {x : Int}
    (h : (wordsVal m base d L : Int) % ((2 ^ (64 * L) : Nat) : Int) = x % ((2 ^ (64 * L) : Nat) : Int)) :
    ((word m base d).toNat : Int) % 2 ^ 64 = x % 2 ^ 64 := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  obtain hdvd : ((2 : Int) ^ 64) ∣ ((2 ^ (64 * (k + 1)) : Nat) : Int) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_dvd_pow 2 (by omega)
  obtain low : ((word m base d).toNat : Int) % 2 ^ 64 = (wordsVal m base d (k + 1) : Int) % 2 ^ 64 := by
    rw [wordsVal]; push_cast; rw [Int.add_mul_emod_self_left]
  rw [low, ← Int.emod_emod_of_dvd _ hdvd, h, Int.emod_emod_of_dvd _ hdvd]

/-- `omega` on the slots and the layout, named `eL` … `eE`, `n2`, `htbl`, `hwk`, `hsm`. -/
macro "slot_omega" : tactic =>
  `(tactic| ((try simp only [eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE] at *); omega))

/-- A batch's start: the low words of `f`, `g` at `[sT]`, `[sT + 8]`, and `r11 = E`. -/
theorem batchStart_ok {P : InvCfg} {s : State} {base : Addr} {size : Nat} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hF4 : P.sF % 4 = 0) (hG4 : P.sG % 4 = 0) (hT4 : P.sT % 4 = 0)
    (hE4 : P.sE % 4 = 0) (hF : P.sF + 8 ≤ size) (hG : P.sG + 8 ≤ size) (hT : P.sT + 16 ≤ size)
    (hE : P.sE + 8 ≤ size) :
    WP isa (.block P.batchStart) s fun t =>
      (t.mem = (s.mem.writeW (off base P.sT) (word s.mem base P.sF)).writeW (off base (P.sT + 8))
          (word (s.mem.writeW (off base P.sT) (word s.mem base P.sF)) base P.sG) ∧
        t.gpr .r11 = word t.mem base P.sE) ∧ Keep [.r4, .r11] s t := by
  refine WP.keep [.r4, .r11] ?_ rfl
  have a1 : (P.sT + 8) % 4 = 0 := by omega
  have b1 : P.sT + 8 + 8 ≤ size := by omega
  have b0 : P.sT + 8 ≤ size := by omega
  wsrun [InvCfg.batchStart, copy, ldw (base := base) (size := size), stw (base := base) (size := size), hs, h3,
    hF4, hG4, hT4, hE4, hF, hG, hE, a1, b0, b1]

/-- The identity matrix at `[m]`, through `r4`. -/
theorem ident_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {m : Nat} (hm4 : m % 4 = 0) (hm : m + 32 ≤ size) :
    WP isa (.block [.li .r4 1, .store .d .r4 wb m, .store .d .r4 wb (m + 24), .li .r4 0,
      .store .d .r4 wb (m + 8), .store .d .r4 wb (m + 16)]) s fun t =>
      t.mem = (((s.mem.writeW (off base m) (BitVec.ofNat 64 1)).writeW (off base (m + 24)) (BitVec.ofNat 64 1)).writeW
        (off base (m + 8)) (BitVec.ofNat 64 0)).writeW (off base (m + 16)) (BitVec.ofNat 64 0) ∧ Keep [.r4] s t := by
  refine WP.keep [.r4] ?_ rfl
  have a1 : (m + 24) % 4 = 0 := by omega
  have a2 : (m + 8) % 4 = 0 := by omega
  have a3 : (m + 16) % 4 = 0 := by omega
  have b0 : m + 8 ≤ size := by omega
  have b1 : m + 24 + 8 ≤ size := by omega
  have b2 : m + 8 + 8 ≤ size := by omega
  have b3 : m + 16 + 8 ≤ size := by omega
  wsrun [stw (base := base) (size := size), hs, h3, hm4, a1, a2, a3, b0, b1, b2, b3, exec_li]

/-- A batch's start: the chunks' state before the first, from the low words of
`f`, `g`, `E`, and the identity at `[sM]`. -/
theorem wordsStart_ok {P : InvCfg} {base : Addr} {size : Nat} (hL : InvLay P size) {s : State}
    (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0) {I : Divstep.IState} (hI : IInv P base I s) :
    WP isa (.block P.wordsStart) s fun t =>
      (ChunkAt base P.sT P.sM 64 false (Divstep.MSt.init I.d I.f I.g) t ∧
        Outside base P.wk (8 * (P.M.n + 7)) s.mem t.mem) ∧ Keep [.r4, .r11] s t := by
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have hsm := hs.small
  have t4 := hL.tbl4; have w4 := hL.wk4; have tw := hL.tbl_wk
  rw [InvCfg.wordsStart, WP.block_append_iff]
  refine WP.mono (batchStart_ok hs h3 (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)) fun s₁ ⟨⟨m₁, r₁⟩, k₁⟩ => ?_
  obtain hs₁ : Ws s₁ base size := k₁.kp.ws hs
  obtain h3₁ : s₁.gpr .r3 = off base 0 := by rw [k₁.gpr .r3 (by decide), h3]
  obtain O₁ : Outside base P.sT 16 s.mem s₁.mem := by
    rw [m₁]
    exact ((Proof.Mont.writeW_outside (d := P.sT) _ _ _ (by slot_omega)).mono (le_refl _) (by omega)).trans
      ((Proof.Mont.writeW_outside (d := P.sT + 8) _ _ _ (by slot_omega)).mono (by omega) (by omega))
  refine WP.mono (ident_ok hs₁ h3₁ (m := P.sM) (by slot_omega) (by slot_omega)) fun t ⟨mt, kt⟩ => ?_
  -- Words apart from the matrix's are `s₁`'s.
  have apart : ∀ d, d + 8 ≤ P.sM → word t.mem base d = word s₁.mem base d := fun d hd => by
    rw [mt, word_apart _ _ _ (by omega) (by slot_omega) (by slot_omega),
      word_apart _ _ _ (by omega) (by slot_omega) (by slot_omega),
      word_apart _ _ _ (by omega) (by slot_omega) (by slot_omega),
      word_apart _ _ _ (by omega) (by slot_omega) (by slot_omega)]
  have OM : Outside base P.sM 32 s₁.mem t.mem := by
    rw [mt]
    exact ((((Proof.Mont.writeW_outside (d := P.sM) _ _ _ (by slot_omega)).mono (le_refl _) (by omega)).trans
      ((Proof.Mont.writeW_outside (d := P.sM + 24) _ _ _ (by slot_omega)).mono (by omega) (by omega))).trans
      ((Proof.Mont.writeW_outside (d := P.sM + 8) _ _ _ (by slot_omega)).mono (by omega) (by omega))).trans
      ((Proof.Mont.writeW_outside (d := P.sM + 16) _ _ _ (by slot_omega)).mono (by omega) (by omega))
  refine ⟨⟨⟨?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_, ?_⟩⟩, ?_⟩,
    k₁.trans' (kt.mono (by decide))⟩
  · rw [kt.gpr _ (by decide), r₁, O₁.word (by slot_omega) (by slot_omega), hI.d]; rfl
  · rw [apart P.sT (by slot_omega), m₁, word_apart _ _ _ (by omega) (by slot_omega) (by slot_omega),
      Proof.Mont.word_writeW_self]
    exact low_cong (by omega) hI.f
  · rw [apart (P.sT + 8) (by slot_omega), m₁, Proof.Mont.word_writeW_self,
      word_apart _ _ _ (by slot_omega) (by slot_omega) (by slot_omega)]
    exact low_cong (by omega) hI.g
  · rw [mt, word_apart _ _ _ (by omega) (by slot_omega) (by slot_omega),
      word_apart _ _ _ (by omega) (by slot_omega) (by slot_omega),
      word_apart _ _ _ (by omega) (by slot_omega) (by slot_omega), Proof.Mont.word_writeW_self]; rfl
  · rw [mt, word_apart _ _ _ (by omega) (by slot_omega) (by slot_omega), Proof.Mont.word_writeW_self]; rfl
  · rw [mt, Proof.Mont.word_writeW_self]; rfl
  · rw [mt, word_apart _ _ _ (by omega) (by slot_omega) (by slot_omega),
      word_apart _ _ _ (by omega) (by slot_omega) (by slot_omega), Proof.Mont.word_writeW_self]; rfl
  · exact (O₁.mono (by slot_omega) (by slot_omega)).trans (OM.mono (by slot_omega) (by slot_omega))

/-- `r0 = r31 mod 4`, as a number. -/
theorem and3 (k : Nat) : BitVec.ofNat 64 k &&& BitVec.ofNat 64 3 = BitVec.ofNat 64 (k % 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (3 % 2 ^ 64 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A chunk of the loop: `15` divsteps from chunk `i`'s state, the count less one, and
`r0` the count modulo `4`. -/
theorem chunkBody_ok {P : InvCfg} {base : Addr} {size : Nat} (hL : InvLay P size) {s : State}
    (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0) {T : Divstep.MSt} (hf : T.f % 2 = 1)
    (hd : |T.d| + 30 < 2 ^ 62) {i c : Nat} (hi : i < 4) (hc : 1 ≤ c) (hc' : c < 2 ^ 15)
    (hI : ChunkAt base P.sT P.sM (64 - 15 * i) false T s) (h31 : s.gpr .r31 = BitVec.ofNat 64 c) :
    WP isa (.block P.chunkBody) s fun t =>
      (ChunkAt base P.sT P.sM (64 - 15 * (i + 1)) false (Divstep.msteps 15 T) t ∧
        t.gpr .r31 = BitVec.ofNat 64 (c - 1) ∧ t.gpr .r0 = BitVec.ofNat 64 ((c - 1) % 4) ∧
        Outside base P.sT (P.sM + 32 - P.sT) s.mem t.mem) ∧ Keep (chunkRegs ++ ([.r31] : List Reg)) s t := by
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have hsm := hs.small
  have t4 := hL.tbl4; have w4 := hL.wk4; have tw := hL.tbl_wk
  rw [InvCfg.chunkBody, WP.block_append_iff]
  refine WP.mono (pchunk_ok hs h3 (n := 15) (K := 64 - 15 * i) (first := false) (last := false)
    ⟨by decide, by decide⟩ ⟨by omega, by omega⟩ (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)
    hf (by push_cast; linarith) hI) fun s₁ ⟨d₁, u₁, v₁, q₁, r₁, w₁, k₁, o₁⟩ => ?_
  obtain hs₁ : Ws s₁ base size := k₁.kp.ws hs
  obtain ⟨f₁, g₁⟩ := w₁ rfl
  obtain c₁ : s₁.gpr .r31 = BitVec.ofNat 64 c := by rw [k₁.gpr _ (by decide), h31]
  refine wp_step (exec_subi (by decide) (by decide)) ?_
  refine wp_step (exec_li (by decide)) ?_
  refine wp_step exec_logic (WP.block_nil ⟨⟨⟨?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_, ?_⟩⟩,
    ?_, ?_, o₁⟩, ?_⟩)
  · simp only [write_gpr, show Reg.r11 ≠ Reg.r0 by decide, show Reg.r11 ≠ Reg.r31 by decide, ite_false]; exact d₁
  · simp only [write_mem]; rw [show 64 - 15 * (i + 1) = 64 - 15 * i - 15 by omega]; exact f₁
  · simp only [write_mem]; rw [show 64 - 15 * (i + 1) = 64 - 15 * i - 15 by omega]; exact g₁
  · simp only [write_mem]; exact u₁
  · simp only [write_mem]; exact v₁
  · simp only [write_mem]; exact q₁
  · simp only [write_mem]; exact r₁
  · simp only [write_gpr, show Reg.r31 ≠ Reg.r0 by decide, ite_false, ite_true, c₁]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · simp only [write_gpr, show Reg.r31 ≠ Reg.r0 by decide, ite_false, ite_true, c₁]
    rw [show BitVec.ofNat 64 c - BitVec.ofNat 64 1 = BitVec.ofNat 64 (c - 1) from by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega, and3]
  · exact (k₁.mono (by decide)).trans' (((Keep.write _ _ _).mono (by decide)).trans'
      (((Keep.write _ _ _).mono (by decide)).trans' ((Keep.write _ _ _).mono (by decide))))

/-- The chunks of a batch: four of `15` divsteps, from the batch's start, its
count `r31 = 4 j`. -/
theorem chunks_ok {P : InvCfg} {base : Addr} {size : Nat} (hL : InvLay P size) {T0 : Divstep.MSt}
    (hf : T0.f % 2 = 1) (hd : |T0.d| ≤ 2 ^ 30) {j : Nat} (hj : 1 ≤ j) (hj' : 4 * j < 2 ^ 15) :
    ∀ k s, k ≤ 4 → 1 ≤ k → Ws s base size → s.gpr .r3 = off base 0 →
      ChunkAt base P.sT P.sM (64 - 15 * (4 - k)) false (Divstep.msteps (15 * (4 - k)) T0) s →
      s.gpr .r31 = BitVec.ofNat 64 (4 * j - (4 - k)) →
      WP isa (.loop (.block P.chunkBody) (.nonzero .d .r0)) s fun t =>
        (ChunkAt base P.sT P.sM 4 false (Divstep.msteps 60 T0) t ∧
          t.gpr .r31 = BitVec.ofNat 64 (4 * j - 4) ∧ Outside base P.sT (P.sM + 32 - P.sT) s.mem t.mem) ∧
        Keep (chunkRegs ++ ([.r31] : List Reg)) s t := by
  refine fun k s hk hk1 hs h3 hI h31 => WP.loop (M := isa) (fun m s' => ∃ k', m = k' ∧ k' ≤ 4 ∧ 1 ≤ k' ∧
      Ws s' base size ∧ s'.gpr .r3 = off base 0 ∧
      ChunkAt base P.sT P.sM (64 - 15 * (4 - k')) false (Divstep.msteps (15 * (4 - k')) T0) s' ∧
      s'.gpr .r31 = BitVec.ofNat 64 (4 * j - (4 - k')) ∧ Outside base P.sT (P.sM + 32 - P.sT) s.mem s'.mem ∧
      Keep (chunkRegs ++ ([.r31] : List Reg)) s s') ?_ k s ⟨k, rfl, hk, hk1, hs, h3, hI, h31, Outside.refl _ _ _ _, Keep.refl _ _⟩
  rintro m s' ⟨k', hm, hk', hk1', hs', h3', hI', h31', O', K'⟩
  subst m
  obtain odd := Divstep.msteps_f_odd (t := T0) hf (15 * (4 - k'))
  obtain dd : |(Divstep.msteps (15 * (4 - k')) T0).d| ≤ |T0.d| + 2 * (15 * (4 - k') : Nat) := by
    have := Divstep.msteps_d T0 (15 * (4 - k')); push_cast at this ⊢; linarith
  refine WP.mono (chunkBody_ok hL hs' h3' odd (by
      have : ((15 * (4 - k') : Nat) : Int) ≤ 60 := by exact_mod_cast (show 15 * (4 - k') ≤ 60 by omega)
      linarith) (i := 4 - k') (c := 4 * j - (4 - k')) (by omega) (by omega) (by omega) hI' h31')
    fun t ⟨⟨It, ct, rt, Ot⟩, Kt⟩ => ?_
  rw [← Divstep.msteps_add] at It
  have he := eval_nonzero_ofNat' t .r0 (k := (4 * j - (4 - k') - 1) % 4) (by omega) rt
  by_cases hk0 : k' = 1
  · subst hk0
    refine .inl ⟨by rw [he]; simp; omega, ?_⟩
    refine ⟨⟨?_, ?_, O'.trans Ot⟩, K'.trans' Kt⟩
    · simpa using It
    · rw [ct]; congr 1
  · refine .inr ⟨by rw [he]; simp; omega, k' - 1, by omega, k' - 1, rfl, by omega, by omega, Kt.kp.ws hs',
      by rw [Kt.gpr _ (by decide), h3'], ?_, ?_, O'.trans Ot, K'.trans' Kt⟩
    · rw [show 15 * (4 - (k' - 1)) = 15 * (4 - k') + 15 by omega,
        show 64 - (15 * (4 - k') + 15) = 64 - 15 * (4 - k' + 1) by omega]
      exact It
    · rw [ct]; congr 1; omega

/-- A coefficient of a batch's matrix is below `2^62` in magnitude. -/
theorem coef_natAbs {u : Int} (h : |u| ≤ 2 ^ 60) : (BitVec.ofInt 64 u).toInt.natAbs ≤ 2 ^ 62 := by
  rw [toInt_small60 h]
  have := Int.natCast_natAbs u
  rw [abs_le] at h
  omega

/-- `[dst] = y / 2^60` modulo `2^(64 L)`, for `[src] ≡ y` with `|y| < 2^(64 L - 1)`
a multiple of `2^60`. -/
theorem shrM_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {dst src L : Nat} (hd4 : dst % 4 = 0) (hs4 : src % 4 = 0) (hL : 1 ≤ L)
    (hsrc : src + 8 * L ≤ size) (hdst : dst + 8 * L ≤ size) (hsep : dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst) {y z : Int}
    (hy : (wordsVal s.mem base src L : Int) % ((2 ^ (64 * L) : Nat) : Int) = y % ((2 ^ (64 * L) : Nat) : Int))
    (hy1 : -((2 ^ (64 * (L - 1)) * 2 ^ 63 : Nat) : Int) ≤ y) (hy2 : y < ((2 ^ (64 * (L - 1)) * 2 ^ 63 : Nat) : Int))
    (hz : y = 2 ^ 60 * z) :
    WP isa (.block (shr60 dst src L)) s fun t =>
      ((wordsVal t.mem base dst L : Int) % ((2 ^ (64 * L) : Nat) : Int) = z % ((2 ^ (64 * L) : Nat) : Int) ∧
        Outside base dst (8 * L) s.mem t.mem) ∧ Keep [.r0, .r4, .r5] s t := by
  refine WP.mono (shr60_ok hs h3 hd4 hs4 hL hsrc hdst hsep) fun t ⟨⟨e, O⟩, k⟩ => ⟨⟨?_, O⟩, k⟩
  obtain ⟨j, rfl⟩ : ∃ j, L = j + 1 := ⟨L - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hy1 hy2 ⊢
  obtain hQ : 2 ^ (64 * (j + 1)) = 2 * (2 ^ (64 * j) * 2 ^ 63) := by
    rw [Proof.Mont.pow64_succ, show (2 : Nat) ^ 64 = 2 * 2 ^ 63 from rfl]; ring
  rw [VG.Proof.Weierstrass.sext, Nat.add_sub_cancel, VG.Proof.Weierstrass.sgnW_top, hQ] at e
  rw [hQ] at hy ⊢
  exact shr_nat60 (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    (by have := Proof.Mont.wordsVal_lt s.mem base src (j + 1); rw [hQ] at this; exact this) hy hy1 hy2 hz e

/-- Half a batch's update of `f`, `g`: `[dst] = ([w] f + [w'] g) / 2^60` (`L` words, signed). -/
theorem fHalf_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {w w' T x y dst L : Nat} {u v : Int} (hu : word s.mem base w = BitVec.ofInt 64 u)
    (hv : word s.mem base w' = BitVec.ofInt 64 v) (huv : |u| + |v| ≤ 2 ^ 60) (hL : 1 ≤ L)
    (hw4 : w % 4 = 0) (hw'4 : w' % 4 = 0) (hT4 : T % 4 = 0) (hx4 : x % 4 = 0) (hy4 : y % 4 = 0) (hd4 : dst % 4 = 0)
    (hw : w + 8 ≤ size) (hw' : w' + 8 ≤ size) (hx : x + 8 * L ≤ size) (hy : y + 8 * L ≤ size)
    (hT : T + 8 * L ≤ size) (hd : dst + 8 * L ≤ size)
    (hTx : T + 8 * L ≤ x ∨ x + 8 * L ≤ T) (hTy : T + 8 * L ≤ y ∨ y + 8 * L ≤ T)
    (hdT : dst + 8 * L ≤ T ∨ T + 8 * L ≤ dst) {p : Nat} {f g : Int}
    (hf : (wordsVal s.mem base x L : Int) % ((2 ^ (64 * L) : Nat) : Int) = f % ((2 ^ (64 * L) : Nat) : Int))
    (hg : (wordsVal s.mem base y L : Int) % ((2 ^ (64 * L) : Nat) : Int) = g % ((2 ^ (64 * L) : Nat) : Int))
    (hfb : |f| ≤ p) (hgb : |g| ≤ p) (hp : p < 2 ^ (64 * (L - 1))) (hdiv : 2 ^ 60 ∣ u * f + v * g) :
    WP isa (.block (linR w w' T x y L L ++ shr60 dst T L)) s fun t =>
      ((wordsVal t.mem base dst L : Int) % ((2 ^ (64 * L) : Nat) : Int) =
        ((u * f + v * g) / 2 ^ 60) % ((2 ^ (64 * L) : Nat) : Int) ∧
        Unch base [(T, 8 * L), (dst, 8 * L)] s.mem t.mem) ∧ Keep [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10] s t := by
  have hsm := hs.small
  obtain bu : |u| ≤ 2 ^ 60 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) huv
  obtain bv : |v| ≤ 2 ^ 60 := le_trans (le_add_of_nonneg_left (abs_nonneg _)) huv
  rw [WP.block_append_iff]
  refine WP.mono (linR_ok hs h3 (k := L) (K := L) (le_refl _) (by omega) hw4 hw'4 hT4 hx4 hy4 hw hw' hx hy hT hTx hTy
    (by rw [hu]; exact coef_natAbs bu) (by rw [hv]; exact coef_natAbs bv)) fun s₁ ⟨⟨e₁, O₁⟩, k₁⟩ => ?_
  rw [hu, hv, toInt_small60 bu, toInt_small60 bv, Divstep.cong_comb hf hg] at e₁
  obtain ⟨b1, b2⟩ := comb_range60 (A := 2 ^ (64 * (L - 1))) huv hfb hgb hp
  refine WP.mono (shrM_ok (k₁.kp.ws hs) (by rw [k₁.gpr .r3 (by decide), h3]) (dst := dst) (src := T) hd4 hT4 hL hT hd
    hdT e₁ b1 b2 (Int.mul_ediv_cancel' hdiv).symm) fun t ⟨⟨e, O⟩, k⟩ =>
      ⟨⟨e, O₁.unch.trans O.unch⟩, k₁.trans' (k.mono (by decide))⟩

/-- Half a batch's update of `a`, `b`: `[dst] = mredRaw ([w] a + [w'] b)` (`n + 1` words, signed). -/
theorem abHalf_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {M : Impl.Mont.Mod} {p : Nat} (hM : Proof.Mont.ModOkW M size p s.mem base)
    {w w' T x y dst : Nat} {u v : Int} (hu : word s.mem base w = BitVec.ofInt 64 u)
    (hv : word s.mem base w' = BitVec.ofInt 64 v) (huv : |u| + |v| ≤ 2 ^ 60)
    (hw4 : w % 4 = 0) (hw'4 : w' % 4 = 0) (hT4 : T % 4 = 0) (hx4 : x % 4 = 0) (hy4 : y % 4 = 0) (hd4 : dst % 4 = 0)
    (hm4 : M.mo % 4 = 0) (hw : w + 8 ≤ size) (hw' : w' + 8 ≤ size) (hx : x + 8 * (M.n + 1) ≤ size)
    (hy : y + 8 * (M.n + 1) ≤ size) (hT : T + 8 * (M.n + 2) ≤ size) (hd : dst + 8 * (M.n + 1) ≤ size)
    (hTx : T + 8 * (M.n + 2) ≤ x ∨ x + 8 * (M.n + 1) ≤ T) (hTy : T + 8 * (M.n + 2) ≤ y ∨ y + 8 * (M.n + 1) ≤ T)
    (hdT : dst + 8 * (M.n + 1) ≤ T ∨ T + 8 * (M.n + 2) ≤ dst)
    (hTm : T + 8 * (M.n + 2) ≤ M.mo ∨ M.mo + 8 * M.n ≤ T) {a b : Int}
    (ha : (wordsVal s.mem base x (M.n + 1) : Int) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) =
      a % ((2 ^ (64 * (M.n + 1)) : Nat) : Int))
    (hb : (wordsVal s.mem base y (M.n + 1) : Int) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) =
      b % ((2 ^ (64 * (M.n + 1)) : Nat) : Int))
    (ha0 : |a| ≤ 2 * p) (hb0 : |b| ≤ 2 * p) :
    WP isa (.block (linR w w' T x y (M.n + 1) (M.n + 1) ++ mredS M dst T)) s fun t =>
      ((wordsVal t.mem base dst (M.n + 1) : Int) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) =
        Divstep.mredRaw p M.minv.toNat (u * a + v * b) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) ∧
        Unch base [(T, 8 * (M.n + 2)), (dst, 8 * (M.n + 1))] s.mem t.mem) ∧
        Keep [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10] s t := by
  have hsm := hs.small
  obtain bu : |u| ≤ 2 ^ 60 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) huv
  obtain bv : |v| ≤ 2 ^ 60 := le_trans (le_add_of_nonneg_left (abs_nonneg _)) huv
  rw [WP.block_append_iff]
  refine WP.mono (linR_ok hs h3 (k := M.n + 1) (K := M.n + 1) (le_refl _) (by omega) hw4 hw'4 hT4 hx4 hy4 hw hw' hx hy
    (by omega) (by omega) (by omega)
    (by rw [hu]; exact coef_natAbs bu) (by rw [hv]; exact coef_natAbs bv)) fun s₁ ⟨⟨e₁, O₁⟩, k₁⟩ => ?_
  rw [hu, hv, toInt_small60 bu, toInt_small60 bv, Divstep.cong_comb ha hb] at e₁
  obtain hM₁ := hM.unch O₁.unch (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega) hs.nowrap
  obtain hT' : |u * a + v * b| ≤ 2 ^ 63 * (p : Int) := by
    have := comb_le60 huv ha0 hb0
    obtain hp0 : (0 : Int) ≤ p := Int.natCast_nonneg _
    exact le_trans this (by linarith)
  refine WP.mono (mredS_ok (k₁.kp.ws hs) (by rw [k₁.gpr .r3 (by decide), h3]) hM₁ hd4 hT4 hm4 hT hd hTm hdT hT' e₁)
    fun t ⟨⟨e, O⟩, k⟩ => ⟨⟨e, ?_⟩, k₁.trans' (k.mono (by decide))⟩
  refine Unch.cover (O₁.unch.trans O) ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, exists_eq_or_imp, exists_eq_left]
  omega

/-- A batch's update of `f`, `g`, by the matrix at `[sM]`. -/
theorem fgUpd_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hp : p < 2 ^ (64 * P.M.n)) {u v q r f g : Int}
    (hU : word s.mem base P.sM = BitVec.ofInt 64 u) (hV : word s.mem base (P.sM + 8) = BitVec.ofInt 64 v)
    (hQ : word s.mem base (P.sM + 16) = BitVec.ofInt 64 q) (hR : word s.mem base (P.sM + 24) = BitVec.ofInt 64 r)
    (huv : |u| + |v| ≤ 2 ^ 60) (hqr : |q| + |r| ≤ 2 ^ 60)
    (hF : (wordsVal s.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = f % ((2 ^ (64 * P.L) : Nat) : Int))
    (hG : (wordsVal s.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = g % ((2 ^ (64 * P.L) : Nat) : Int))
    (hf : |f| ≤ p) (hg : |g| ≤ p) (hdf : 2 ^ 60 ∣ u * f + v * g) (hdg : 2 ^ 60 ∣ q * f + r * g) :
    WP isa (.block P.fgUpdate) s fun t =>
      ((wordsVal t.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        ((u * f + v * g) / 2 ^ 60) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      (wordsVal t.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        ((q * f + r * g) / 2 ^ 60) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      Unch base [(P.sF, 16 * P.L), (P.sNF, 16 * P.L), (P.sT, 8 * P.L)] s.mem t.mem) ∧
      Keep [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10] s t := by
  have hsm := hs.small
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have t4 := hL.tbl4; have w4 := hL.wk4
  have tw := hL.tbl_wk
  obtain hp' : p < 2 ^ (64 * (P.L - 1)) := by rw [eL, Nat.add_sub_cancel]; exact hp
  rw [InvCfg.fgUpdate, show ∀ (a b c d e f : List Instr), a ++ b ++ c ++ d ++ e ++ f = (a ++ b) ++ ((c ++ d) ++ (e ++ f))
    from fun _ _ _ _ _ _ => by simp only [List.append_assoc], WP.block_append_iff]
  refine WP.mono (fHalf_ok hs h3 hU hV huv (L := P.L) (T := P.sT) (x := P.sF) (y := P.sG) (dst := P.sNF) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) hF hG hf hg hp' hdf) fun s₁ ⟨⟨e₁, U₁⟩, k₁⟩ => ?_
  obtain hs₁ : Ws s₁ base size := k₁.kp.ws hs
  obtain h3₁ : s₁.gpr .r3 = off base 0 := by rw [k₁.gpr .r3 (by decide), h3]
  obtain rd : ∀ d, (∀ w ∈ [(P.sT, 8 * P.L), (P.sNF, 8 * P.L)], d + 8 ≤ w.1 ∨ w.1 + w.2 ≤ d) → d + 8 ≤ size →
      word s₁.mem base d = word s.mem base d := fun d hd hd' => U₁.word hd (by omega)
  obtain rF : wordsVal s₁.mem base P.sF P.L = wordsVal s.mem base P.sF P.L :=
    U₁.wordsVal (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)
  obtain rG : wordsVal s₁.mem base P.sG P.L = wordsVal s.mem base P.sG P.L :=
    U₁.wordsVal (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)
  rw [WP.block_append_iff]
  refine WP.mono (fHalf_ok hs₁ h3₁ (w := P.sM + 16) (w' := P.sM + 24)
    (by rw [rd _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)]; exact hQ)
    (by rw [rd _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)]; exact hR) hqr (L := P.L) (T := P.sT) (x := P.sF) (y := P.sG) (dst := P.sNG)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by rw [rF]; exact hF) (by rw [rG]; exact hG) hf hg hp' hdg)
    fun s₂ ⟨⟨e₂, U₂⟩, k₂⟩ => ?_
  obtain hs₂ : Ws s₂ base size := k₂.kp.ws hs₁
  obtain h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr .r3 (by decide), h3₁]
  obtain rNF : wordsVal s₂.mem base P.sNF P.L = wordsVal s₁.mem base P.sNF P.L :=
    U₂.wordsVal (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok P.L hs₂ h3₂ (o := P.sF) (a := P.sNF) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega)) fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain rNG : wordsVal s₃.mem base P.sNG P.L = wordsVal s₂.mem base P.sNG P.L :=
    O₃.wordsVal (by slot_omega) (by slot_omega)
  refine WP.mono (copy_ok P.L (k₃.ws hs₂) (k₃.at h3₂) (o := P.sG) (a := P.sNG) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega)) fun t ⟨e₄, k₄, O₄⟩ => ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [O₄.wordsVal (by slot_omega) (by slot_omega), e₃, rNF]; exact e₁
  · rw [e₄, rNG]; exact e₂
  · refine Unch.cover (((U₁.trans U₂).trans O₃.unch).trans O₄.unch) ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, exists_eq_or_imp, exists_eq_left]
    slot_omega
  · exact ((k₁.trans' k₂).trans' (k₃.keep.mono (by decide))).trans' (k₄.keep.mono (by decide))

/-- A batch's update of `a`, `b`, by the matrix at `[sM]`. -/
theorem abUpd_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hM : Proof.Mont.ModOkW P.M size p s.mem base) {u v q r a b : Int}
    (hU : word s.mem base P.sM = BitVec.ofInt 64 u) (hV : word s.mem base (P.sM + 8) = BitVec.ofInt 64 v)
    (hQ : word s.mem base (P.sM + 16) = BitVec.ofInt 64 q) (hR : word s.mem base (P.sM + 24) = BitVec.ofInt 64 r)
    (huv : |u| + |v| ≤ 2 ^ 60) (hqr : |q| + |r| ≤ 2 ^ 60)
    (hA : (wordsVal s.mem base P.sA P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = a % ((2 ^ (64 * P.L) : Nat) : Int))
    (hB : (wordsVal s.mem base P.sB P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = b % ((2 ^ (64 * P.L) : Nat) : Int))
    (ha : |a| ≤ 2 * p) (hb : |b| ≤ 2 * p) :
    WP isa (.block P.abUpdate) s fun t =>
      ((wordsVal t.mem base P.sA P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        Divstep.mredRaw p P.M.minv.toNat (u * a + v * b) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      (wordsVal t.mem base P.sB P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        Divstep.mredRaw p P.M.minv.toNat (q * a + r * b) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      Unch base [(P.sA, 16 * P.L), (P.sNF, 8 * P.L), (P.sT, 8 * (P.M.n + 2))] s.mem t.mem) ∧
      Keep [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10] s t := by
  have hsm := hs.small
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have t4 := hL.tbl4; have w4 := hL.wk4
  have tw := hL.tbl_wk; have mt := hL.mo_tbl; have mw := hL.mo_wk; have m4 := hL.mo4; have hmo := hL.mo
  rw [InvCfg.abUpdate, show ∀ (a b c d e : List Instr), a ++ b ++ c ++ d ++ e = (a ++ b) ++ ((c ++ d) ++ e)
    from fun _ _ _ _ _ => by simp only [List.append_assoc], WP.block_append_iff]
  refine WP.mono (abHalf_ok hs h3 hM hU hV huv (T := P.sT) (x := P.sA) (y := P.sB) (dst := P.sNF) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) m4 (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) hA hB ha hb) fun s₁ ⟨⟨e₁, U₁⟩, k₁⟩ => ?_
  obtain hs₁ : Ws s₁ base size := k₁.kp.ws hs
  obtain h3₁ : s₁.gpr .r3 = off base 0 := by rw [k₁.gpr .r3 (by decide), h3]
  obtain hM₁ := hM.unch U₁ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega) hn
  obtain rd : ∀ d, (∀ w ∈ [(P.sT, 8 * (P.M.n + 2)), (P.sNF, 8 * (P.M.n + 1))], d + 8 ≤ w.1 ∨ w.1 + w.2 ≤ d) →
      d + 8 ≤ size → word s₁.mem base d = word s.mem base d := fun d hd hd' => U₁.word hd (by omega)
  obtain rA : wordsVal s₁.mem base P.sA (P.M.n + 1) = wordsVal s.mem base P.sA (P.M.n + 1) :=
    U₁.wordsVal (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)
  obtain rB : wordsVal s₁.mem base P.sB (P.M.n + 1) = wordsVal s.mem base P.sB (P.M.n + 1) :=
    U₁.wordsVal (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)
  rw [eL] at hA hB
  rw [WP.block_append_iff]
  refine WP.mono (abHalf_ok hs₁ h3₁ hM₁ (w := P.sM + 16) (w' := P.sM + 24)
    (by rw [rd _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)]; exact hQ)
    (by rw [rd _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)]; exact hR) hqr (T := P.sT) (x := P.sA) (y := P.sB) (dst := P.sB)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) m4 (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by rw [rA]; exact hA) (by rw [rB]; exact hB) ha hb)
    fun s₂ ⟨⟨e₂, U₂⟩, k₂⟩ => ?_
  obtain hs₂ : Ws s₂ base size := k₂.kp.ws hs₁
  obtain h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr .r3 (by decide), h3₁]
  obtain rNF : wordsVal s₂.mem base P.sNF (P.M.n + 1) = wordsVal s₁.mem base P.sNF (P.M.n + 1) :=
    U₂.wordsVal (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; slot_omega)
      (by slot_omega)
  refine WP.mono (copy_ok P.L hs₂ h3₂ (o := P.sA) (a := P.sNF) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega)) fun t ⟨e₃, k₃, O₃⟩ => ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [e₃, eL, rNF]; exact e₁
  · rw [eL, O₃.wordsVal (by slot_omega) (by slot_omega)]; exact e₂
  · refine Unch.cover ((U₁.trans U₂).trans O₃.unch) ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, exists_eq_or_imp, exists_eq_left]
    slot_omega
  · exact (k₁.trans' k₂).trans' (k₃.keep.mono (by decide))

/-- `omega` on a frame's list of regions, from the slots. -/
macro "cover_omega" : tactic =>
  `(tactic| (simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]; slot_omega))

/-- The registers a batch writes. -/
abbrev batchRegs : List Reg := [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12, .r31]

/-- A batch: `60` divsteps, `f`, `g`, `a`, `b` updated as `Divstep.batchS`,
the count of chunks `r31` less four. -/
theorem batch_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hM : Proof.Mont.ModOkW P.M size p s.mem base) {I : Divstep.IState}
    (hI : IInv P base I s) (hd : |I.d| ≤ 2 ^ 30) (hf1 : I.f % 2 = 1) (hf : |I.f| ≤ p) (hg : |I.g| ≤ p)
    (ha : |I.a| ≤ 2 * p) (hb : |I.b| ≤ 2 * p) {j : Nat} (hj : 1 ≤ j) (hj' : 4 * j < 2 ^ 15)
    (hc : s.gpr .r31 = BitVec.ofNat 64 (4 * j)) :
    WP isa P.batch s fun t =>
      (IInv P base (Divstep.batchS 60 p P.M.minv.toNat I) t ∧ t.gpr .r31 = BitVec.ofNat 64 (4 * j - 4) ∧
        Unch base [(P.tbl, 48 * P.L), (P.wk, 8 * (P.M.n + 7))] s.mem t.mem) ∧ Keep batchRegs s t := by
  have hsm := hs.small
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have t4 := hL.tbl4; have w4 := hL.wk4
  have tw := hL.tbl_wk; have mt := hL.mo_tbl; have mw := hL.mo_wk; have hmo := hL.mo
  obtain hp : p < 2 ^ (64 * P.M.n) := hM.val ▸ Proof.Mont.wordsVal_lt _ _ _ _
  obtain ⟨buv, bqr⟩ := Divstep.msteps_bnd I.d I.f I.g 60
  obtain ⟨mf, mg⟩ := Divstep.msteps_mat (d := I.d) (g := I.g) hf1 60
  rw [InvCfg.batch]
  refine WP.seq (WP.mono (wordsStart_ok hL hs h3 hI) fun s₁ ⟨⟨C₁, O₁⟩, k₁⟩ => ?_)
  obtain hs₁ : Ws s₁ base size := k₁.kp.ws hs
  obtain h3₁ : s₁.gpr .r3 = off base 0 := by rw [k₁.gpr .r3 (by decide), h3]
  refine WP.seq (WP.mono (chunks_ok hL (T0 := Divstep.MSt.init I.d I.f I.g) hf1 hd hj hj' 4 s₁ le_rfl (by decide)
    hs₁ h3₁ (by exact C₁) (by rw [k₁.gpr _ (by decide), hc]; congr 1))
    fun s₂ ⟨⟨C₂, c₂, O₂⟩, k₂⟩ => ?_)
  obtain hs₂ : Ws s₂ base size := k₂.kp.ws hs₁
  obtain h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr .r3 (by decide), h3₁]
  obtain ⟨hU₂, hV₂, hQ₂, hR₂⟩ := C₂.mat rfl
  have e4 : P.sE % 4 = 0 := by slot_omega
  have e8 : P.sE + 8 ≤ size := by slot_omega
  rw [List.singleton_append]
  refine wp_step (stw hs₂ h3₂ e4 e8) ?_
  generalize hS : wm s₂ (s₂.mem.writeW (off base P.sE) (s₂.gpr .r11)) = s₃
  obtain m₃ : s₃.mem = s₂.mem.writeW (off base P.sE) (s₂.gpr .r11) := by rw [← hS]; rfl
  obtain k₃' : Keep [] s₂ s₃ := by rw [← hS]; exact ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  obtain hs₃' : Ws s₃ base size := k₃'.kp.ws hs₂
  obtain h3₃' : s₃.gpr .r3 = off base 0 := by rw [k₃'.gpr .r3 (by decide), h3₂]
  have sap : ∀ d, d + 8 ≤ P.sE ∨ P.sE + 8 ≤ d → d + 8 ≤ size → word s₃.mem base d = word s₂.mem base d :=
    fun d hd hd' => by rw [m₃]; exact word_apart _ _ _ hd (by omega) (by omega)
  have hD : word s₃.mem base P.sE = ~~~BitVec.ofInt 64 (Divstep.msteps 60 (Divstep.MSt.init I.d I.f I.g)).d := by
    rw [m₃, Proof.Mont.word_writeW_self]; exact C₂.d
  have hU : word s₃.mem base P.sM = BitVec.ofInt 64 (Divstep.msteps 60 (Divstep.MSt.init I.d I.f I.g)).u := by
    rw [sap _ (by slot_omega) (by slot_omega)]; exact hU₂
  have hV : word s₃.mem base (P.sM + 8) = BitVec.ofInt 64 (Divstep.msteps 60 (Divstep.MSt.init I.d I.f I.g)).v := by
    rw [sap _ (by slot_omega) (by slot_omega)]; exact hV₂
  have hQ : word s₃.mem base (P.sM + 16) = BitVec.ofInt 64 (Divstep.msteps 60 (Divstep.MSt.init I.d I.f I.g)).q := by
    rw [sap _ (by slot_omega) (by slot_omega)]; exact hQ₂
  have hR : word s₃.mem base (P.sM + 24) = BitVec.ofInt 64 (Divstep.msteps 60 (Divstep.MSt.init I.d I.f I.g)).r := by
    rw [sap _ (by slot_omega) (by slot_omega)]; exact hR₂
  obtain O₃ : Outside base P.wk (8 * (P.M.n + 7)) s.mem s₃.mem :=
    (O₁.trans (O₂.mono (by slot_omega) (by slot_omega))).trans (by
      rw [m₃]; exact (Proof.Mont.writeW_outside (d := P.sE) _ _ _ (by slot_omega)).mono (by slot_omega) (by slot_omega))
  obtain hM₂ := hM.unch O₃.unch (by cover_omega) hn
  change WP isa (.block (P.fgUpdate ++ P.abUpdate)) s₃ _
  rw [WP.block_append_iff]
  refine WP.mono (fgUpd_ok hL hs₃' h3₃' hp hU hV hQ hR buv bqr
    (by rw [O₃.wordsVal (by slot_omega) (by slot_omega)]; exact hI.f)
    (by rw [O₃.wordsVal (by slot_omega) (by slot_omega)]; exact hI.g) hf hg ⟨_, mf.symm⟩ ⟨_, mg.symm⟩)
    fun s₄ ⟨⟨eF₄, eG₄, U₄⟩, k₄⟩ => ?_
  obtain hs₄ : Ws s₄ base size := k₄.kp.ws hs₃'
  obtain h3₄ : s₄.gpr .r3 = off base 0 := by rw [k₄.gpr .r3 (by decide), h3₃']
  obtain hM₄ := hM₂.unch U₄ (by cover_omega) hn
  refine WP.mono (abUpd_ok hL hs₄ h3₄ hM₄
    (by rw [U₄.word (by cover_omega) (by slot_omega)]; exact hU)
    (by rw [U₄.word (by cover_omega) (by slot_omega)]; exact hV)
    (by rw [U₄.word (by cover_omega) (by slot_omega)]; exact hQ)
    (by rw [U₄.word (by cover_omega) (by slot_omega)]; exact hR) buv bqr
    (by rw [U₄.wordsVal (by cover_omega) (by slot_omega), O₃.wordsVal (by slot_omega) (by slot_omega)]; exact hI.a)
    (by rw [U₄.wordsVal (by cover_omega) (by slot_omega), O₃.wordsVal (by slot_omega) (by slot_omega)]; exact hI.b)
    ha hb) fun t ⟨⟨eA₅, eB₅, U₅⟩, k₅⟩ => ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · simp only [Divstep.batchS]
    rw [U₅.word (by cover_omega) (by slot_omega), U₄.word (by cover_omega) (by slot_omega)]; exact hD
  · simp only [Divstep.batchS]
    rw [U₅.wordsVal (by cover_omega) (by slot_omega)]; exact eF₄
  · simp only [Divstep.batchS]
    rw [U₅.wordsVal (by cover_omega) (by slot_omega)]; exact eG₄
  · simp only [Divstep.batchS]; exact eA₅
  · simp only [Divstep.batchS]; exact eB₅
  · rw [k₅.gpr _ (by decide), k₄.gpr _ (by decide), k₃'.gpr _ (by decide), c₂]
  · exact Unch.cover ((O₃.unch.trans U₄).trans U₅) (by cover_omega)
  · exact ((((k₁.mono (by decide)).trans' (k₂.mono (by decide))).trans' (k₃'.mono (by decide))).trans'
      (k₄.mono (by decide))).trans' (k₅.mono (by decide))

end VG.Proof.Weierstrass.PPC64LE
