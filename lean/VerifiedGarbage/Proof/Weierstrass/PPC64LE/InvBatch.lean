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
import VerifiedGarbage.Proof.Framework.PPC64LE.CallOf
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
(`IInv`), a batch's `60` divsteps on the low words (`divs_ok`), and a batch:
the divsteps, then `f`, `g`, `a`, `b` updated by their matrix, as
`Divstep.batchS` (`batch_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE

open VG VG.PPC64LE VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Inv VG.Proof.Mont.PPC64LE
open VG.Proof.Bignum.PPC64LE (Keep WP.keep)
open VG.Proof.Mont (word off Outside wordsVal)
open VG.Proof.Weierstrass (Unch)
open VG.Proof.Weierstrass.PPC64LE.Mont (fnClob)

/-- The slots, from the table and the own working space. -/
theorem slots (P : InvCfg) :
    P.L = P.M.n + 1 ∧ P.sF = P.tbl ∧ P.sG = P.tbl + 8 * P.M.n + 8 ∧ P.sA = P.tbl + 16 * P.M.n + 16 ∧
      P.sB = P.tbl + 24 * P.M.n + 24 ∧ P.sNF = P.tbl + 32 * P.M.n + 32 ∧ P.sNG = P.tbl + 40 * P.M.n + 40 ∧
      P.sT = P.wk ∧ P.sM = P.ck + 16 ∧ P.sE = P.ck + 48 ∧ P.sW = P.ck ∧ P.sMo = P.wk + 8 * P.M.n + 16 ∧
      P.sMi = P.wk + 16 * P.M.n + 16 ∧ P.sLr = P.wk + 16 * P.M.n + 24 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    simp only [InvCfg.L, InvCfg.sG, InvCfg.sA, InvCfg.sB, InvCfg.sNF, InvCfg.sNG, InvCfg.sMo, InvCfg.sMi,
      InvCfg.sLr] <;> omega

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

/-- `omega` on the slots and the layout, named `eL` … `eR`, `n2`, `htbl`, `hwk`, `hck`, `hsm`. -/
macro "slot_omega" : tactic =>
  `(tactic| ((try simp only [eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE, eW, eO, eI, eR] at *); omega))

/-- `omega` on a frame's list of regions, from the slots. -/
macro "cover_omega" : tactic =>
  `(tactic| (simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]; slot_omega))

/-! ## Calls -/

/-- What a call changes besides its callee: the registers the linkage may. -/
theorem callEntry_rk (s : State) : Rk linkRegs s s.callEntry :=
  ⟨fun _ hr => State.callEntry_gpr s hr, rfl, rfl, rfl⟩

theorem _root_.VG.Proof.Weierstrass.PPC64LE.Rk.wsz {rs : List Reg} {s s' : State} (h : Rk rs s s') {base : Addr}
    {size : Nat} (hs : Ws s base size) : Ws s' base size :=
  ⟨by rw [h.wr]; exact hs.wr, hs.small⟩

theorem _root_.VG.Proof.Bignum.PPC64LE.Keep.rk {rs rs' : List Reg} {s s' : State} (h : Keep rs s s')
    (hs : ∀ r ∈ rs, r ∈ rs' := by decide) : Rk rs' s s' := h.kp.rk hs

/-- A call of code that keeps the link register, proven from the call's entry. -/
theorem callKeep {name : String} {c : Prog isa} {rs rs' : List Reg} {s : State} {Q : State → Prop}
    (h : WP isa c s.callEntry fun t => Q t ∧ Keep rs s.callEntry t) (hr : ∀ r ∈ rs ++ linkRegs, r ∈ rs' := by decide) :
    WP isa (.call name c) s fun t => Q t ∧ Rk rs' s t :=
  WP.callOf (WP.mono h fun _ ⟨q, k⟩ => ⟨k.lr, q,
    ((callEntry_rk s).mono fun r h => hr r (List.mem_append_right _ h)).trans
      (k.rk fun r h => hr r (List.mem_append_left _ h))⟩)

/-! ## The divsteps -/

/-- A batch's start: the low words of `f`, `g` at `[sW]`, `[sW + 8]`. -/
theorem lowWords_ok {P : InvCfg} {base : Addr} {size : Nat} (hL : InvLay P size) {s : State}
    (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0) :
    WP isa (.block P.lowWords) s fun t =>
      (word t.mem base P.sW = word s.mem base P.sF ∧ word t.mem base (P.sW + 8) = word s.mem base P.sG ∧
        Outside base P.sW 16 s.mem t.mem) ∧ Keep [.r4] s t := by
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE, eW, eO, eI, eR⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have hck := hL.ck; have c4 := hL.ck4; have hsm := hs.small
  have t4 := hL.tbl4; have tw := hL.tbl_wk
  have one : ∀ (m : Mem) (d : Nat), wordsVal m base d 1 = (word m base d).toNat := fun m d => by
    simp only [wordsVal, Nat.mul_zero, Nat.add_zero]
  rw [InvCfg.lowWords, WP.block_append_iff]
  refine WP.mono (copy_ok 1 hs h3 (o := P.sW) (a := P.sF) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega)) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  refine WP.mono (copy_ok 1 (k₁.ws hs) (k₁.at h3) (o := P.sW + 8) (a := P.sG) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega)) fun t ⟨e₂, k₂, O₂⟩ => ⟨⟨?_, ?_, ?_⟩, (k₁.trans k₂).keep⟩
  · rw [O₂.word (by slot_omega) (by slot_omega)]
    exact BitVec.eq_of_toNat_eq (by rw [one, one] at e₁; exact e₁)
  · rw [one, one, O₁.word (by slot_omega) (by slot_omega)] at e₂
    exact BitVec.eq_of_toNat_eq e₂
  · exact (O₁.mono (by omega) (by omega)).trans (O₂.mono (by omega) (by omega))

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

/-- The divsteps' start: the chunks' state before the first, from the low words of
`f`, `g`, `E`, and the identity at `[sM]`. -/
theorem divsStart_ok {P : InvCfg} {base : Addr} {size : Nat} (hL : InvLay P size) {s : State}
    (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0) {d f g : Int}
    (hE : word s.mem base P.sE = ~~~BitVec.ofInt 64 d)
    (hf : ((word s.mem base P.sW).toNat : Int) % 2 ^ 64 = f % 2 ^ 64)
    (hg : ((word s.mem base (P.sW + 8)).toNat : Int) % 2 ^ 64 = g % 2 ^ 64) :
    WP isa (.block P.divsStart) s fun t =>
      (ChunkAt base P.sW P.sM 64 false (Divstep.MSt.init d f g) t ∧
        Outside base P.sM 32 s.mem t.mem) ∧ Keep [.r4, .r11] s t := by
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE, eW, eO, eI, eR⟩ := slots P
  have hck := hL.ck; have c4 := hL.ck4; have hsm := hs.small
  refine wp_step (ldw hs h3 (d := P.sE) (by slot_omega) (by slot_omega)) ?_
  generalize hS : s.write .r11 (word s.mem base P.sE) = s₁
  obtain r₁ : s₁.gpr .r11 = word s.mem base P.sE := by rw [← hS]; simp only [write_gpr, ite_true]
  obtain m₁ : s₁.mem = s.mem := by rw [← hS]; rfl
  obtain k₁ : Keep [.r11] s s₁ := by rw [← hS]; exact Keep.write _ _ _
  refine WP.mono (ident_ok (k₁.kp.ws hs) (by rw [k₁.gpr .r3 (by decide), h3]) (m := P.sM) (by slot_omega)
    (by slot_omega)) fun t ⟨mt, kt⟩ => ?_
  rw [m₁] at mt
  have OM : Outside base P.sM 32 s.mem t.mem := by
    rw [mt]
    exact ((((Proof.Mont.writeW_outside (d := P.sM) _ _ _ (by slot_omega)).mono (le_refl _) (by omega)).trans
      ((Proof.Mont.writeW_outside (d := P.sM + 24) _ _ _ (by slot_omega)).mono (by omega) (by omega))).trans
      ((Proof.Mont.writeW_outside (d := P.sM + 8) _ _ _ (by slot_omega)).mono (by omega) (by omega))).trans
      ((Proof.Mont.writeW_outside (d := P.sM + 16) _ _ _ (by slot_omega)).mono (by omega) (by omega))
  refine ⟨⟨⟨?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_, ?_⟩⟩, OM⟩,
    (k₁.mono (by decide)).trans' (kt.mono (by decide))⟩
  · rw [kt.gpr _ (by decide), r₁, hE]; rfl
  · rw [OM.word (by slot_omega) (by slot_omega)]; exact hf
  · rw [OM.word (by slot_omega) (by slot_omega)]; exact hg
  · rw [mt, word_apart _ _ _ (by omega) (by slot_omega) (by slot_omega),
      word_apart _ _ _ (by omega) (by slot_omega) (by slot_omega),
      word_apart _ _ _ (by omega) (by slot_omega) (by slot_omega), Proof.Mont.word_writeW_self]; rfl
  · rw [mt, word_apart _ _ _ (by omega) (by slot_omega) (by slot_omega), Proof.Mont.word_writeW_self]; rfl
  · rw [mt, Proof.Mont.word_writeW_self]; rfl
  · rw [mt, word_apart _ _ _ (by omega) (by slot_omega) (by slot_omega),
      word_apart _ _ _ (by omega) (by slot_omega) (by slot_omega), Proof.Mont.word_writeW_self]; rfl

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
    (hI : ChunkAt base P.sW P.sM (64 - 15 * i) false T s) (h31 : s.gpr .r31 = BitVec.ofNat 64 c) :
    WP isa (.block P.chunkBody) s fun t =>
      (ChunkAt base P.sW P.sM (64 - 15 * (i + 1)) false (Divstep.msteps 15 T) t ∧
        t.gpr .r31 = BitVec.ofNat 64 (c - 1) ∧ t.gpr .r0 = BitVec.ofNat 64 ((c - 1) % 4) ∧
        Outside base P.sW (P.sM + 32 - P.sW) s.mem t.mem) ∧ Keep (chunkRegs ++ ([.r31] : List Reg)) s t := by
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE, eW, eO, eI, eR⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have hck := hL.ck; have c4 := hL.ck4; have hsm := hs.small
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
      ChunkAt base P.sW P.sM (64 - 15 * (4 - k)) false (Divstep.msteps (15 * (4 - k)) T0) s →
      s.gpr .r31 = BitVec.ofNat 64 (4 * j - (4 - k)) →
      WP isa (.loop (.block P.chunkBody) (.nonzero .d .r0)) s fun t =>
        (ChunkAt base P.sW P.sM 4 false (Divstep.msteps 60 T0) t ∧
          t.gpr .r31 = BitVec.ofNat 64 (4 * j - 4) ∧ Outside base P.sW (P.sM + 32 - P.sW) s.mem t.mem) ∧
        Keep (chunkRegs ++ ([.r31] : List Reg)) s t := by
  refine fun k s hk hk1 hs h3 hI h31 => WP.loop (M := isa) (fun m s' => ∃ k', m = k' ∧ k' ≤ 4 ∧ 1 ≤ k' ∧
      Ws s' base size ∧ s'.gpr .r3 = off base 0 ∧
      ChunkAt base P.sW P.sM (64 - 15 * (4 - k')) false (Divstep.msteps (15 * (4 - k')) T0) s' ∧
      s'.gpr .r31 = BitVec.ofNat 64 (4 * j - (4 - k')) ∧ Outside base P.sW (P.sM + 32 - P.sW) s.mem s'.mem ∧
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

/-- A batch's divsteps: their matrix at `[sM]`, `E`, and the count of chunks less four. -/
theorem divs_ok {P : InvCfg} {base : Addr} {size : Nat} (hL : InvLay P size) {s : State}
    (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0) {d f g : Int}
    (hE : word s.mem base P.sE = ~~~BitVec.ofInt 64 d)
    (hf : ((word s.mem base P.sW).toNat : Int) % 2 ^ 64 = f % 2 ^ 64)
    (hg : ((word s.mem base (P.sW + 8)).toNat : Int) % 2 ^ 64 = g % 2 ^ 64)
    (hf1 : f % 2 = 1) (hd : |d| ≤ 2 ^ 30) {j : Nat} (hj : 1 ≤ j) (hj' : 4 * j < 2 ^ 15)
    (hc : s.gpr .r31 = BitVec.ofNat 64 (4 * j)) :
    WP isa (.call "vg_ec_inv_divsteps" P.divsFn) s fun t =>
      (word t.mem base P.sE = ~~~BitVec.ofInt 64 (Divstep.msteps 60 (Divstep.MSt.init d f g)).d ∧
        (word t.mem base P.sM = BitVec.ofInt 64 (Divstep.msteps 60 (Divstep.MSt.init d f g)).u ∧
        word t.mem base (P.sM + 8) = BitVec.ofInt 64 (Divstep.msteps 60 (Divstep.MSt.init d f g)).v ∧
        word t.mem base (P.sM + 16) = BitVec.ofInt 64 (Divstep.msteps 60 (Divstep.MSt.init d f g)).q ∧
        word t.mem base (P.sM + 24) = BitVec.ofInt 64 (Divstep.msteps 60 (Divstep.MSt.init d f g)).r) ∧
        t.gpr .r31 = BitVec.ofNat 64 (4 * j - 4) ∧ Outside base P.ck 56 s.mem t.mem) ∧ Rk powClob s t := by
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE, eW, eO, eI, eR⟩ := slots P
  have hck := hL.ck; have c4 := hL.ck4; have hsm := hs.small
  refine callKeep (rs := chunkRegs ++ ([.r31, .r4, .r11] : List Reg)) ?_
  have K₀ := callEntry_rk s
  obtain hs₀ : Ws s.callEntry base size := K₀.wsz hs
  obtain h3₀ : s.callEntry.gpr .r3 = off base 0 := by rw [K₀.gpr _ (by decide), h3]
  obtain c₀ : s.callEntry.gpr .r31 = BitVec.ofNat 64 (4 * j) := by rw [K₀.gpr _ (by decide), hc]
  rw [InvCfg.divsFn]
  refine WP.seq (WP.mono (divsStart_ok hL hs₀ h3₀ hE hf hg) fun s₁ ⟨⟨C₁, O₁⟩, k₁⟩ => ?_)
  obtain hs₁ : Ws s₁ base size := k₁.kp.ws hs₀
  obtain h3₁ : s₁.gpr .r3 = off base 0 := by rw [k₁.gpr .r3 (by decide), h3₀]
  refine WP.seq (WP.mono (chunks_ok hL (T0 := Divstep.MSt.init d f g) hf1 hd hj hj' 4 s₁ le_rfl (by decide)
    hs₁ h3₁ (by exact C₁) (by rw [k₁.gpr _ (by decide), c₀]; congr 1))
    fun s₂ ⟨⟨C₂, c₂, O₂⟩, k₂⟩ => ?_)
  obtain hs₂ : Ws s₂ base size := k₂.kp.ws hs₁
  obtain h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr .r3 (by decide), h3₁]
  obtain ⟨hU₂, hV₂, hQ₂, hR₂⟩ := C₂.mat rfl
  refine wp_step (stw hs₂ h3₂ (d := P.sE) (by slot_omega) (by slot_omega)) (WP.block_nil ?_)
  have O₃ : Outside base P.sE 8 s₂.mem (s₂.mem.writeW (off base P.sE) (s₂.gpr .r11)) :=
    Proof.Mont.writeW_outside _ _ _ (by slot_omega)
  refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_⟩, c₂, ?_⟩, ?_⟩
  · exact (Proof.Mont.word_writeW_self _ _ _ _).trans C₂.d
  · exact (O₃.word (by slot_omega) (by slot_omega)).trans hU₂
  · exact (O₃.word (by slot_omega) (by slot_omega)).trans hV₂
  · exact (O₃.word (by slot_omega) (by slot_omega)).trans hQ₂
  · exact (O₃.word (by slot_omega) (by slot_omega)).trans hR₂
  · exact ((O₁.mono (by slot_omega) (by slot_omega)).trans (O₂.mono (by slot_omega) (by slot_omega))).trans
      (O₃.mono (by slot_omega) (by slot_omega))
  · exact ((k₁.mono (by decide)).trans' (k₂.mono (by decide))).trans' ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

/-! ## The updates -/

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

/-- `[sT] = u x + v y` for row `i` of the matrix at `[sM]` and the pair of
numbers `j`: `f`, `g` or `a`, `b`. -/
theorem lin_ok {P : InvCfg} {base : Addr} {size : Nat} (hL : InvLay P size) {s : State} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) {i j : Nat} (hi : i ≤ 1) (hj : j = 0 ∨ j = 1) {u v x y : Int}
    (hu : word s.mem base (P.sM + 16 * i) = BitVec.ofInt 64 u)
    (hv : word s.mem base (P.sM + 16 * i + 8) = BitVec.ofInt 64 v) (huv : |u| + |v| ≤ 2 ^ 60)
    (hx : (wordsVal s.mem base (P.sF + 16 * P.L * j) P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
      x % ((2 ^ (64 * P.L) : Nat) : Int))
    (hy : (wordsVal s.mem base (P.sG + 16 * P.L * j) P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
      y % ((2 ^ (64 * P.L) : Nat) : Int)) :
    WP isa (P.lin i j) s fun t =>
      ((wordsVal t.mem base P.sT P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        (u * x + v * y) % ((2 ^ (64 * P.L) : Nat) : Int) ∧ Outside base P.sT (8 * P.L) s.mem t.mem) ∧
        Rk fnClob s t := by
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE, eW, eO, eI, eR⟩ := slots P
  have n2 := hL.n2; have n10 := hL.n10; have htbl := hL.tbl; have hwk := hL.wk; have hck := hL.ck; have c4 := hL.ck4
  have hsm := hs.small; have t4 := hL.tbl4; have w4 := hL.wk4; have tw := hL.tbl_wk
  obtain ⟨Y, hY, hY'⟩ : ∃ Y, 16 * P.L * j = Y ∧ (Y = 0 ∨ Y = 16 * P.L) := by
    rcases hj with rfl | rfl
    · exact ⟨0, by omega, .inl rfl⟩
    · exact ⟨_, by omega, .inr rfl⟩
  rw [InvCfg.lin, hY]
  rw [hY] at hx hy
  obtain bu : |u| ≤ 2 ^ 60 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) huv
  obtain bv : |v| ≤ 2 ^ 60 := le_trans (le_add_of_nonneg_left (abs_nonneg _)) huv
  have h₁ : WP isa (.block [.addi .r9 wb (16 * i), .addi .r10 wb Y]) s fun t =>
      t.gpr .r9 = off base (16 * i) ∧ t.gpr .r10 = off base Y ∧ t.mem = s.mem ∧ Kp [.r9, .r10] s t := by
    refine wp_step (exec_addi (by decide) (by omega)) ?_
    refine wp_step (exec_addi (by decide) (by slot_omega)) (WP.block_nil ⟨?_, ?_, rfl,
      (Kp.write _ _ (by decide)).trans (Kp.write _ _ (by decide))⟩)
    · simp only [write_gpr, show Reg.r9 ≠ Reg.r10 by decide, ite_false, ite_true, h3, off_add, Nat.zero_add]
    · simp only [write_gpr, show Reg.r3 ≠ Reg.r9 by decide, ite_false, ite_true, h3, off_add, Nat.zero_add]
  refine WP.seq (WP.mono h₁ fun s₁ ⟨r9, r10, m₁, k₁⟩ => ?_)
  refine WP.mono (callKeep (rs := [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12]) (rs' := fnClob)
    (Q := fun t => (wordsVal t.mem base P.sT P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        (u * x + v * y) % ((2 ^ (64 * P.L) : Nat) : Int) ∧ Outside base P.sT (8 * P.L) s.mem t.mem) ?_)
    fun t ⟨q, k⟩ => ⟨q, (k₁.rk).trans k⟩
  have K₀ := callEntry_rk s₁
  obtain hs₀ : Ws s₁.callEntry base size := K₀.wsz (k₁.ws hs)
  rw [InvCfg.linFn, WP.block_append_iff]
  have h₂ : WP isa (.block [mov .r11 .r9, mov .r12 .r10]) s₁.callEntry fun t =>
      t.gpr .r11 = off base (16 * i) ∧ t.gpr .r12 = off base Y ∧ t.mem = s.mem ∧ Kp [.r11, .r12] s₁.callEntry t := by
    refine wp_step exec_logic ?_
    refine wp_step exec_logic (WP.block_nil ⟨?_, ?_, ?_,
      (Kp.write _ _ (by decide)).trans (Kp.write _ _ (by decide))⟩)
    · simp only [write_gpr, show Reg.r11 ≠ Reg.r12 by decide, ite_false, ite_true, BitVec.or_self]
      rw [K₀.gpr _ (by decide), r9]
    · simp only [write_gpr, show Reg.r10 ≠ Reg.r11 by decide, ite_false, ite_true, BitVec.or_self]
      rw [K₀.gpr _ (by decide), r10]
    · simp only [write_mem]; exact m₁
  refine WP.mono h₂ fun s₂ ⟨r11, r12, m₂, k₂⟩ => ?_
  have h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.g, K₀.gpr _ (by decide), k₁.g, h3]
  have eu : word s₂.mem base (16 * i + P.sM) = BitVec.ofInt 64 u := by rw [m₂, Nat.add_comm]; exact hu
  have ev : word s₂.mem base (16 * i + (P.sM + 8)) = BitVec.ofInt 64 v := by
    rw [m₂, show 16 * i + (P.sM + 8) = P.sM + 16 * i + 8 by omega]; exact hv
  refine WP.mono (linR_ok (k₂.ws hs₀) h3₂ r11 r12 (w := P.sM) (w' := P.sM + 8) (T := P.sT) (x := P.sF) (y := P.sG)
    (k := P.L) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)
    (by rw [eu]; exact coef_natAbs bu) (by rw [ev]; exact coef_natAbs bv)) fun t ⟨⟨e, O⟩, k⟩ =>
      ⟨⟨?_, by rw [m₂] at O; exact O⟩, (k₂.keep.mono (by decide)).trans' (k.mono (by decide))⟩
  rw [eu, ev, toInt_small60 bu, toInt_small60 bv, m₂, Nat.add_comm Y, Nat.add_comm Y, Divstep.cong_comb hx hy] at e
  exact e

/-- What the shared function has at fixed places, which its updates keep: the modulus and `-m⁻¹`. -/
structure ModAt (P : InvCfg) (size p : Nat) (m : Mem) (base : Addr) : Prop where
  ok : Proof.Mont.ModOkW P.Mi size p m base
  inv : word m base P.sMi = P.M.minv

/-- What a batch writes. -/
abbrev batW (P : InvCfg) : List (Nat × Nat) := [(P.tbl, 48 * P.L), (P.wk, 8 * (P.M.n + 2)), (P.ck, 56)]

theorem ModAt.unch {P : InvCfg} {size p : Nat} {m m' : Mem} {base : Addr} (h : ModAt P size p m base)
    (hL : InvLay P size) (hU : Unch base (batW P) m m') (hn : base.toNat + size ≤ 2 ^ 64) : ModAt P size p m' base := by
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE, eW, eO, eI, eR⟩ := slots P
  have htbl := hL.tbl; have hwk := hL.wk; have hck := hL.ck; have tw := hL.tbl_wk
  refine ⟨h.ok.unch hU ?_ hn, ?_⟩
  · show ∀ w ∈ batW P, P.sMo + 8 * P.M.n ≤ w.1 ∨ w.1 + w.2 ≤ P.sMo
    cover_omega
  · rw [hU.word (by cover_omega) (by slot_omega)]; exact h.inv

/-- `[sT + 8] = mredRaw [sT]`. -/
theorem mredCall_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hM : ModAt P size p s.mem base) {T : Int} (hT : |T| ≤ 2 ^ 63 * p)
    (hW : (wordsVal s.mem base P.sT P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = T % ((2 ^ (64 * P.L) : Nat) : Int)) :
    WP isa (.call (P.name "_mred") P.mredFn) s fun t =>
      ((wordsVal t.mem base (P.sT + 8) P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        Divstep.mredRaw p P.M.minv.toNat T % ((2 ^ (64 * P.L) : Nat) : Int) ∧
        Outside base P.sT (8 * (P.M.n + 2)) s.mem t.mem) ∧ Rk fnClob s t := by
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE, eW, eO, eI, eR⟩ := slots P
  have hwk := hL.wk; have hck := hL.ck; have w4 := hL.wk4
  refine callKeep (rs := [.r0, .r4, .r5, .r6, .r7]) ?_
  have K₀ := callEntry_rk s
  exact mredS_ok (K₀.wsz hs) (by rw [K₀.gpr _ (by decide), h3]) hM.ok (mi := P.sMi) (t := P.sT) hM.inv (by slot_omega)
    (by slot_omega) (show P.sMo % 4 = 0 by slot_omega) (show P.sT + 8 * (P.M.n + 2) ≤ size by slot_omega)
    (by slot_omega) (show P.sT + 8 * (P.M.n + 2) ≤ P.sMo ∨ P.sMo + 8 * P.M.n ≤ P.sT by slot_omega) hT hW

/-- A batch's update of `f`, `g`, by the matrix at `[sM]`. -/
theorem fgUpd_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hp : p < 2 ^ (64 * P.M.n)) {u v q r f g : Int}
    (hU : word s.mem base P.sM = BitVec.ofInt 64 u) (hV : word s.mem base (P.sM + 8) = BitVec.ofInt 64 v)
    (hQ : word s.mem base (P.sM + 16) = BitVec.ofInt 64 q) (hR : word s.mem base (P.sM + 24) = BitVec.ofInt 64 r)
    (huv : |u| + |v| ≤ 2 ^ 60) (hqr : |q| + |r| ≤ 2 ^ 60)
    (hF : (wordsVal s.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = f % ((2 ^ (64 * P.L) : Nat) : Int))
    (hG : (wordsVal s.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = g % ((2 ^ (64 * P.L) : Nat) : Int))
    (hf : |f| ≤ p) (hg : |g| ≤ p) (hdf : 2 ^ 60 ∣ u * f + v * g) (hdg : 2 ^ 60 ∣ q * f + r * g) :
    WP isa P.fgUpdate s fun t =>
      ((wordsVal t.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        ((u * f + v * g) / 2 ^ 60) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      (wordsVal t.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        ((q * f + r * g) / 2 ^ 60) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      Unch base [(P.sF, 16 * P.L), (P.sNF, 16 * P.L), (P.sT, 8 * P.L)] s.mem t.mem) ∧ Rk fnClob s t := by
  have hsm := hs.small
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE, eW, eO, eI, eR⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have hck := hL.ck; have c4 := hL.ck4; have t4 := hL.tbl4
  have w4 := hL.wk4; have tw := hL.tbl_wk
  obtain hp' : p < 2 ^ (64 * (P.L - 1)) := by rw [eL, Nat.add_sub_cancel]; exact hp
  obtain ⟨b1, b2⟩ := comb_range60 (A := 2 ^ (64 * (P.L - 1))) huv hf hg hp'
  obtain ⟨b3, b4⟩ := comb_range60 (A := 2 ^ (64 * (P.L - 1))) hqr hf hg hp'
  rw [InvCfg.fgUpdate]
  refine WP.seq (WP.mono (lin_ok hL hs h3 (i := 0) (j := 0) (by decide) (.inl rfl) hU hV huv hF hG)
    fun s₁ ⟨⟨e₁, O₁⟩, k₁⟩ => ?_)
  obtain hs₁ : Ws s₁ base size := k₁.wsz hs
  obtain h3₁ : s₁.gpr .r3 = off base 0 := by rw [k₁.gpr .r3 (by decide), h3]
  refine WP.seq (WP.mono (shrM_ok hs₁ h3₁ (dst := P.sNF) (src := P.sT) (L := P.L) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) e₁ b1 b2 (Int.mul_ediv_cancel' hdf).symm)
    fun s₂ ⟨⟨e₂, O₂⟩, k₂⟩ => ?_)
  obtain hs₂ : Ws s₂ base size := k₂.kp.ws hs₁
  obtain h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr .r3 (by decide), h3₁]
  obtain U₂ := O₁.unch.trans O₂.unch
  refine WP.seq (WP.mono (lin_ok hL hs₂ h3₂ (x := f) (y := g) (i := 1) (j := 0) (by decide) (.inl rfl)
    (by rw [U₂.word (by cover_omega) (by slot_omega)]; exact hQ)
    (by rw [U₂.word (by cover_omega) (by slot_omega)]; exact hR) hqr
    (by rw [U₂.wordsVal (by cover_omega) (by slot_omega)]; exact hF)
    (by rw [U₂.wordsVal (by cover_omega) (by slot_omega)]; exact hG)) fun s₃ ⟨⟨e₃, O₃⟩, k₃⟩ => ?_)
  obtain hs₃ : Ws s₃ base size := k₃.wsz hs₂
  obtain h3₃ : s₃.gpr .r3 = off base 0 := by rw [k₃.gpr .r3 (by decide), h3₂]
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (shrM_ok hs₃ h3₃ (dst := P.sNG) (src := P.sT) (L := P.L) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega) e₃ b3 b4 (Int.mul_ediv_cancel' hdg).symm)
    fun s₄ ⟨⟨e₄, O₄⟩, k₄⟩ => ?_
  obtain hs₄ : Ws s₄ base size := k₄.kp.ws hs₃
  obtain h3₄ : s₄.gpr .r3 = off base 0 := by rw [k₄.gpr .r3 (by decide), h3₃]
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok P.L hs₄ h3₄ (o := P.sF) (a := P.sNF) (by slot_omega) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega)) fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  refine WP.mono (copy_ok P.L (k₅.ws hs₄) (k₅.at h3₄) (o := P.sG) (a := P.sNG) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega)) fun t ⟨e₆, k₆, O₆⟩ => ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [O₆.wordsVal (by slot_omega) (by slot_omega), e₅, O₄.wordsVal (by slot_omega) (by slot_omega),
      O₃.wordsVal (by slot_omega) (by slot_omega)]; exact e₂
  · rw [e₆, O₅.wordsVal (by slot_omega) (by slot_omega)]; exact e₄
  · exact Unch.cover ((((U₂.trans O₃.unch).trans O₄.unch).trans O₅.unch).trans O₆.unch) (by cover_omega)
  · exact ((((k₁.trans k₂.rk).trans k₃).trans k₄.rk).trans k₅.rk).trans k₆.rk

/-- A batch's update of `a`, `b`, by the matrix at `[sM]`. -/
theorem abUpd_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hM : ModAt P size p s.mem base) {u v q r a b : Int}
    (hU : word s.mem base P.sM = BitVec.ofInt 64 u) (hV : word s.mem base (P.sM + 8) = BitVec.ofInt 64 v)
    (hQ : word s.mem base (P.sM + 16) = BitVec.ofInt 64 q) (hR : word s.mem base (P.sM + 24) = BitVec.ofInt 64 r)
    (huv : |u| + |v| ≤ 2 ^ 60) (hqr : |q| + |r| ≤ 2 ^ 60)
    (hA : (wordsVal s.mem base P.sA P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = a % ((2 ^ (64 * P.L) : Nat) : Int))
    (hB : (wordsVal s.mem base P.sB P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = b % ((2 ^ (64 * P.L) : Nat) : Int))
    (ha : |a| ≤ 2 * p) (hb : |b| ≤ 2 * p) :
    WP isa P.abUpdate s fun t =>
      ((wordsVal t.mem base P.sA P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        Divstep.mredRaw p P.M.minv.toNat (u * a + v * b) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      (wordsVal t.mem base P.sB P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        Divstep.mredRaw p P.M.minv.toNat (q * a + r * b) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      Unch base [(P.sA, 24 * P.L), (P.sT, 8 * (P.M.n + 2))] s.mem t.mem) ∧ Rk fnClob s t := by
  have hsm := hs.small
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE, eW, eO, eI, eR⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have hck := hL.ck; have c4 := hL.ck4; have t4 := hL.tbl4
  have w4 := hL.wk4; have tw := hL.tbl_wk
  have iA : P.sF + 16 * P.L * 1 = P.sA := by slot_omega
  have iB : P.sG + 16 * P.L * 1 = P.sB := by slot_omega
  have bnd : ∀ {u v : Int}, |u| + |v| ≤ 2 ^ 60 → |u * a + v * b| ≤ 2 ^ 63 * (p : Int) := fun huv => by
    have := comb_le60 huv ha hb
    obtain hp0 : (0 : Int) ≤ p := Int.natCast_nonneg _
    exact le_trans this (by linarith)
  rw [InvCfg.abUpdate]
  refine WP.seq (WP.mono (lin_ok hL hs h3 (x := a) (y := b) (i := 0) (j := 1) (by decide) (.inr rfl) hU hV huv
    (by rw [iA]; exact hA) (by rw [iB]; exact hB)) fun s₁ ⟨⟨e₁, O₁⟩, k₁⟩ => ?_)
  obtain hs₁ : Ws s₁ base size := k₁.wsz hs
  obtain h3₁ : s₁.gpr .r3 = off base 0 := by rw [k₁.gpr .r3 (by decide), h3]
  have M₁ := hM.unch hL (O₁.unch.cover (by cover_omega)) hn
  refine WP.seq (WP.mono (mredCall_ok hL hs₁ h3₁ M₁ (bnd huv) e₁) fun s₂ ⟨⟨e₂, O₂⟩, k₂⟩ => ?_)
  obtain hs₂ : Ws s₂ base size := k₂.wsz hs₁
  obtain h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr .r3 (by decide), h3₁]
  refine WP.seq (WP.mono (copy_ok P.L hs₂ h3₂ (o := P.sNF) (a := P.sT + 8) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega)) fun s₃ ⟨e₃, k₃, O₃⟩ => ?_)
  obtain hs₃ : Ws s₃ base size := k₃.ws hs₂
  obtain h3₃ : s₃.gpr .r3 = off base 0 := k₃.at h3₂
  obtain U₃ := (O₁.unch.trans O₂.unch).trans O₃.unch
  refine WP.seq (WP.mono (lin_ok hL hs₃ h3₃ (x := a) (y := b) (i := 1) (j := 1) (by decide) (.inr rfl)
    (by rw [U₃.word (by cover_omega) (by slot_omega)]; exact hQ)
    (by rw [U₃.word (by cover_omega) (by slot_omega)]; exact hR) hqr
    (by rw [iA, U₃.wordsVal (by cover_omega) (by slot_omega)]; exact hA)
    (by rw [iB, U₃.wordsVal (by cover_omega) (by slot_omega)]; exact hB)) fun s₄ ⟨⟨e₄, O₄⟩, k₄⟩ => ?_)
  obtain hs₄ : Ws s₄ base size := k₄.wsz hs₃
  obtain h3₄ : s₄.gpr .r3 = off base 0 := by rw [k₄.gpr .r3 (by decide), h3₃]
  have M₄ := hM.unch hL ((U₃.trans O₄.unch).cover (by cover_omega)) hn
  refine WP.seq (WP.mono (mredCall_ok hL hs₄ h3₄ M₄ (bnd hqr) e₄) fun s₅ ⟨⟨e₅, O₅⟩, k₅⟩ => ?_)
  obtain hs₅ : Ws s₅ base size := k₅.wsz hs₄
  obtain h3₅ : s₅.gpr .r3 = off base 0 := by rw [k₅.gpr .r3 (by decide), h3₄]
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok P.L hs₅ h3₅ (o := P.sB) (a := P.sT + 8) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega)) fun s₆ ⟨e₆, k₆, O₆⟩ => ?_
  refine WP.mono (copy_ok P.L (k₆.ws hs₅) (k₆.at h3₅) (o := P.sA) (a := P.sNF) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega)) fun t ⟨e₇, k₇, O₇⟩ => ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [e₇, O₆.wordsVal (by slot_omega) (by slot_omega), O₅.wordsVal (by slot_omega) (by slot_omega),
      O₄.wordsVal (by slot_omega) (by slot_omega), e₃]; exact e₂
  · rw [O₇.wordsVal (by slot_omega) (by slot_omega), e₆]; exact e₅
  · exact Unch.cover ((((U₃.trans O₄.unch).trans O₅.unch).trans O₆.unch).trans O₇.unch) (by cover_omega)
  · exact (((((k₁.trans k₂).trans k₃.rk).trans k₄).trans k₅).trans k₆.rk).trans k₇.rk

/-- A batch: `60` divsteps, `f`, `g`, `a`, `b` updated as `Divstep.batchS`,
the count of chunks `r31` less four. -/
theorem batch_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hM : ModAt P size p s.mem base) {I : Divstep.IState}
    (hI : IInv P base I s) (hd : |I.d| ≤ 2 ^ 30) (hf1 : I.f % 2 = 1) (hf : |I.f| ≤ p) (hg : |I.g| ≤ p)
    (ha : |I.a| ≤ 2 * p) (hb : |I.b| ≤ 2 * p) {j : Nat} (hj : 1 ≤ j) (hj' : 4 * j < 2 ^ 15)
    (hc : s.gpr .r31 = BitVec.ofNat 64 (4 * j)) :
    WP isa P.batch s fun t =>
      (IInv P base (Divstep.batchS 60 p P.M.minv.toNat I) t ∧ t.gpr .r31 = BitVec.ofNat 64 (4 * j - 4) ∧
        Unch base (batW P) s.mem t.mem) ∧ Rk powClob s t := by
  have hsm := hs.small
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE, eW, eO, eI, eR⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have hck := hL.ck; have c4 := hL.ck4; have t4 := hL.tbl4
  have w4 := hL.wk4; have tw := hL.tbl_wk
  obtain hp : p < 2 ^ (64 * P.M.n) := hM.ok.val ▸ Proof.Mont.wordsVal_lt _ _ _ _
  obtain ⟨buv, bqr⟩ := Divstep.msteps_bnd I.d I.f I.g 60
  obtain ⟨mf, mg⟩ := Divstep.msteps_mat (d := I.d) (g := I.g) hf1 60
  rw [InvCfg.batch]
  refine WP.seq (WP.mono (lowWords_ok hL hs h3) fun s₁ ⟨⟨f₁, g₁, O₁⟩, k₁⟩ => ?_)
  obtain hs₁ : Ws s₁ base size := k₁.kp.ws hs
  obtain h3₁ : s₁.gpr .r3 = off base 0 := by rw [k₁.gpr .r3 (by decide), h3]
  refine WP.seq (WP.mono (divs_ok hL hs₁ h3₁ (d := I.d) (f := I.f) (g := I.g)
    (by rw [O₁.word (by slot_omega) (by slot_omega)]; exact hI.d)
    (by rw [f₁]; exact low_cong (by omega) hI.f) (by rw [g₁]; exact low_cong (by omega) hI.g) hf1 hd hj hj'
    (by rw [k₁.gpr _ (by decide), hc])) fun s₃ ⟨⟨hD, ⟨hU, hV, hQ, hR⟩, c₃, O₂⟩, k₃⟩ => ?_)
  obtain hs₃ : Ws s₃ base size := k₃.wsz hs₁
  obtain h3₃ : s₃.gpr .r3 = off base 0 := by rw [k₃.gpr .r3 (by decide), h3₁]
  obtain U₃ := O₁.unch.trans O₂.unch
  refine WP.seq (WP.mono (fgUpd_ok hL hs₃ h3₃ hp hU hV hQ hR buv bqr
    (by rw [U₃.wordsVal (by cover_omega) (by slot_omega)]; exact hI.f)
    (by rw [U₃.wordsVal (by cover_omega) (by slot_omega)]; exact hI.g) hf hg ⟨_, mf.symm⟩ ⟨_, mg.symm⟩)
    fun s₄ ⟨⟨eF₄, eG₄, U₄⟩, k₄⟩ => ?_)
  obtain hs₄ : Ws s₄ base size := k₄.wsz hs₃
  obtain h3₄ : s₄.gpr .r3 = off base 0 := by rw [k₄.gpr .r3 (by decide), h3₃]
  obtain hM₄ := hM.unch hL ((U₃.trans U₄).cover (by cover_omega)) hn
  refine WP.mono (abUpd_ok hL hs₄ h3₄ hM₄
    (by rw [U₄.word (by cover_omega) (by slot_omega)]; exact hU)
    (by rw [U₄.word (by cover_omega) (by slot_omega)]; exact hV)
    (by rw [U₄.word (by cover_omega) (by slot_omega)]; exact hQ)
    (by rw [U₄.word (by cover_omega) (by slot_omega)]; exact hR) buv bqr
    (by rw [U₄.wordsVal (by cover_omega) (by slot_omega), U₃.wordsVal (by cover_omega) (by slot_omega)]; exact hI.a)
    (by rw [U₄.wordsVal (by cover_omega) (by slot_omega), U₃.wordsVal (by cover_omega) (by slot_omega)]; exact hI.b)
    ha hb) fun t ⟨⟨eA₅, eB₅, U₅⟩, k₅⟩ => ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · simp only [Divstep.batchS]
    rw [U₅.word (by cover_omega) (by slot_omega), U₄.word (by cover_omega) (by slot_omega)]; exact hD
  · simp only [Divstep.batchS]
    rw [U₅.wordsVal (by cover_omega) (by slot_omega)]; exact eF₄
  · simp only [Divstep.batchS]
    rw [U₅.wordsVal (by cover_omega) (by slot_omega)]; exact eG₄
  · simp only [Divstep.batchS]; exact eA₅
  · simp only [Divstep.batchS]; exact eB₅
  · rw [k₅.gpr _ (by decide), k₄.gpr _ (by decide), c₃]
  · exact Unch.cover ((U₃.trans U₄).trans U₅) (by cover_omega)
  · exact ((k₁.rk.trans k₃).trans (k₄.mono (by decide))).trans (k₅.mono (by decide))

end VG.Proof.Weierstrass.PPC64LE
