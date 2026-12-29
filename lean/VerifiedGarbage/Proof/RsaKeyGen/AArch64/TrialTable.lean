module
public import VerifiedGarbage.Impl.RsaKeyGen.AArch64.Candidate
public import VerifiedGarbage.Proof.Bignum.AArch64.Run

import VerifiedGarbage.Proof.RsaKeyGen.AArch64.Base
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.RsaKeyGen.Table
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.RsaKeyGen.Primes
meta import VerifiedGarbage.Impl.RsaKeyGen.AArch64.Candidate
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.RsaKeyGen.Table

/-!
# A candidate on AArch64: the table of small primes

The writer's operations (`tabOps`) make the words `simTab` computes
(`tabOps_ok`), which are the table's (`simTab_eq`, evaluated).
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.AArch64

open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64
open VG.Impl.RsaKeyGen VG.Impl.RsaKeyGen.AArch64.Candidate
open VG.Proof.Bignum VG.Proof.Bignum.AArch64
open VG.Proof.MlKem.AArch64 (Keep)

/-- `movz` and three `movk` of the 16-bit pieces of `W` build `W`. -/
theorem movk_word (W : Nat) :
    ((BitVec.setWidth 64 (BitVec.ofNat 16 W) <<< (16 * 0) &&& ~~~((65535 : BitVec 64) <<< (16 * 1)) |||
              BitVec.setWidth 64 (BitVec.ofNat 16 (W / 2 ^ 16)) <<< (16 * 1)) &&&
            ~~~((65535 : BitVec 64) <<< (16 * 2)) |||
          BitVec.setWidth 64 (BitVec.ofNat 16 (W / 2 ^ 32)) <<< (16 * 2)) &&&
        ~~~((65535 : BitVec 64) <<< (16 * 3)) |||
      BitVec.setWidth 64 (BitVec.ofNat 16 (W / 2 ^ 48)) <<< (16 * 3) =
    BitVec.ofNat 64 W := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have e : ∀ m : Nat, m < 64 → (65535 : BitVec 64).getLsbD m = decide (m < 16) := by decide
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow, hk, decide_true, Bool.true_and]
  rw [e (k - 16 * 1) (by omega_using [hk]), e (k - 16 * 2) (by omega_using [hk]), e (k - 16 * 3) (by omega_using [hk])]
  simp only [Nat.reduceMul, Nat.sub_zero]
  rcases (show k < 16 ∨ (16 ≤ k ∧ k < 32) ∨ (32 ≤ k ∧ k < 48) ∨ 48 ≤ k by omega_using []) with h | h | h | h <;>
    simp (disch := omega_arith) only [decide_eq_true, decide_eq_false, Nat.sub_add_cancel, Bool.not_true,
      Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or]

/-- A word of the table, from the lanes of the entry before it and the constant's nibbles. -/
def wordOf (b c : BitVec 64) : BitVec 64 := b + ((c &&& BitVec.ofNat 64 tabMask) + BitVec.ofNat 64 tabOnes) * BitVec.ofNat 64 tabTwos
/-- The lanes of the word's last entry. -/
def baseOf (b c : BitVec 64) : BitVec 64 :=
  b + (((c &&& BitVec.ofNat 64 tabMask) + BitVec.ofNat 64 tabOnes) * BitVec.ofNat 64 tabTwos) >>> 48 * BitVec.ofNat 64 tabOnes

/-- `n` words of a constant, the lanes after them and what is left of the constant. -/
def leafSim : Nat → BitVec 64 → BitVec 64 → List (BitVec 64) × BitVec 64 × BitVec 64
  | 0, b, c => ([], b, c)
  | n + 1, b, c => let r := leafSim n b c
    (r.1 ++ [wordOf r.2.1 r.2.2], baseOf r.2.1 r.2.2, r.2.2 >>> 4)

theorem leafSim_length : ∀ (n : Nat) (b c : BitVec 64), (leafSim n b c).1.length = n
  | 0, _, _ => rfl
  | n + 1, b, c => by simp only [leafSim, List.length_append, leafSim_length n b c]; rfl

/-- The words and the lanes after an operation. -/
def simStep : List (BitVec 64) × BitVec 64 → TabOp → List (BitVec 64) × BitVec 64
  | q, .words c => (q.1 ++ (leafSim 4 q.2 (BitVec.ofNat 64 c)).1, (leafSim 4 q.2 (BitVec.ofNat 64 c)).2.1)
  | q, .back k p => (q.1.take (q.1.length - k), BitVec.ofNat 64 p * BitVec.ofNat 64 tabOnes)
  | q, .raw w => (q.1 ++ [BitVec.ofNat 64 w], q.2)

/-- The words after the operations. -/
def simTab (ops : List TabOp) (L : List (BitVec 64)) (b : BitVec 64) : List (BitVec 64) := (ops.foldl simStep (L, b)).1

theorem simTab_cons {op : TabOp} {r : List TabOp} {L L' : List (BitVec 64)} {b b' : BitVec 64} (h : simStep (L, b) op = (L', b')) :
    simTab (op :: r) L b = simTab r L' b' := by
  unfold simTab
  rw [List.foldl_cons, h]

/-- The operations stay in the table, and their counts and entries fit. -/
def simLen : List TabOp → Nat → Bool
  | [], _ => true
  | .words _ :: r, n => decide (n + 4 ≤ 256) && simLen r (n + 4)
  | .back k p :: r, n => decide (k ≤ n ∧ k < 256 ∧ p < 65536) && simLen r (n - k)
  | .raw _ :: r, n => decide (n + 1 ≤ 256) && simLen r (n + 1)

/-- The registers the writer changes. -/
abbrev tabRegs : List Reg := [.x2, .x3, .x4, .x5, .x6, .x7, .x8, .x10, .x13, .x15, .x16, .x17]

/-- The registers hold the masks. -/
structure TabMasks (s : State) : Prop where
  h7 : s.gpr .x7 = BitVec.ofNat 64 tabMask
  h8 : s.gpr .x8 = BitVec.ofNat 64 tabOnes
  h10 : s.gpr .x10 = BitVec.ofNat 64 tabTwos

/-- The words `L` are at `T`, and nothing else has changed. -/
def TabAt (B : Addr) (T : Nat) (m : Mem) (L : List (BitVec 64)) (m' : Mem) : Prop :=
  (∀ i (h : i < L.length), word m' B (T + 8 * i) = L[i]) ∧ Outside B T 2048 m m'

theorem TabAt.push {B : Addr} {T Z : Nat} {m m' : Mem} {L : List (BitVec 64)} (h : TabAt B T m L m')
    (hb : B.toNat + Z ≤ 2 ^ 64) (hT : T + 2048 ≤ Z) (hL : L.length < 256) (w : BitVec 64) :
    TabAt B T m (L ++ [w]) (m'.writeW (off B (T + 8 * L.length)) w) := by
  refine ⟨fun i hi => ?_, fun x hx => ?_⟩
  · rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · rw [(writeW_outside m' B _ (by omega_using [hT, hL, hb])).word (by omega_arith) (by omega_arith), h.1 i hi',
        List.getElem_append_left hi']
    · rw [word_writeW_self, List.getElem_append_right (Nat.le_refl _)]
      simp
  · rw [writeW_outside m' B _ (by omega_using [hT, hL, hb]) x (by omega_using [hx, hL])]
    exact h.2 x hx

theorem TabAt.take {B : Addr} {T : Nat} {m m' : Mem} {L : List (BitVec 64)} (h : TabAt B T m L m') (n : Nat) :
    TabAt B T m (L.take n) m' := by
  refine ⟨fun i hi => ?_, h.2⟩
  rw [List.length_take] at hi
  rw [List.getElem_take]
  exact h.1 i (by omega_using [hi])

theorem tabConst_ok (s : State) (r : Reg) (W : Nat) :
    WP isa (.block (tabConst r W)) s fun t => t.gpr r = BitVec.ofNat 64 W ∧ t.mem = s.mem ∧ Keep [r] s t := by
  unfold tabConst
  have h : WP isa (.block [.movz .x r (BitVec.ofNat 16 W) 0, .movk .x r (BitVec.ofNat 16 (W / 2 ^ 16)) 1,
      .movk .x r (BitVec.ofNat 16 (W / 2 ^ 32)) 2, .movk .x r (BitVec.ofNat 16 (W / 2 ^ 48)) 3]) s fun t =>
      t.gpr r = BitVec.ofNat 64 W ∧ t.mem = s.mem := by
    brun [exec_movz_x' (show 0 < 4 by decide), exec_movk_x (show 1 < 4 by decide), exec_movk_x (show 2 < 4 by decide),
      exec_movk_x (show 3 < 4 by decide), movk_word]
  exact WP.mono (WP.keep [r] h (by cases r <;> rfl) rfl (by cases r <;> rfl)) fun t ⟨⟨a, b⟩, k⟩ => ⟨a, b, k⟩

/-- `tabStore n`: word `n` of the table to `[x9 + 8 n]`. -/
theorem tabStore_ok {t : State} {B : Addr} {Z T n : Nat} (hs : Scr t B Z) (h9 : t.gpr .x9 = off B T)
    (hT : T + 8 * n + 8 ≤ Z) (hn : n < 256) :
    WP isa (.block (tabStore n)) t fun t' =>
      t'.mem = t.mem.writeW (off B (T + 8 * n)) (BitVec.ofNat 64 (tabWord n)) ∧ Keep [.x3] t t' := by
  have hst : InRegions t.wr (off B (T + 8 * n)) 8 := hs.st hT
  have ho : 8 * n % 8 = 0 ∧ 8 * n < 32768 := ⟨Nat.mul_mod_right _ _, by omega_using [hn]⟩
  unfold tabStore
  rw [WP.block_append_iff]
  refine WP.mono (tabConst_ok t .x3 (tabWord n)) fun a ⟨a3, am, ka⟩ => ?_
  have a9 : a.gpr .x9 = off B T := (ka.gpr .x9 (by decide)).trans h9
  have hsa : InRegions a.wr (off B (T + 8 * n)) 8 := by rw [ka.wr]; exact hst
  refine WP.mono (WP.keep [.x3] (s := a) (Q := fun z => z.mem = a.mem.writeW (off B (T + 8 * n)) (a.gpr .x3))
    (by brun [a9, ho, hsa]) rfl rfl rfl) fun z ⟨zm, kz⟩ => ⟨by rw [zm, a3, am], (ka.trans kz).mono (by decide)⟩

/-- The first `n` words of the table at `T` (in `x9`). -/
theorem tabWrites_ok {s : State} {B : Addr} {Z T : Nat} (hs : Scr s B Z) (hT : T + 2048 ≤ Z)
    (h9 : s.gpr .x9 = off B T) : ∀ n ≤ 256,
    WP isa (.block ((List.range n).flatMap tabStore)) s fun t =>
      (∀ i < n, word t.mem B (T + 8 * i) = BitVec.ofNat 64 (tabWord i)) ∧ Outside B T (8 * n) s.mem t.mem ∧
      Keep [.x3] s t
  | 0, _ => WP.block_nil ⟨fun i hi => absurd hi (by omega_using []), Outside.refl _ _ _ _, Keep.refl _ _⟩
  | n + 1, hn => by
    have hb := hs.nowrap
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (tabWrites_ok hs hT h9 n (by omega_using [hn])) fun t ⟨hv, ho, k⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine WP.mono (tabStore_ok (hs.congr k.wr) ((k.gpr .x9 (by decide)).trans h9) (by omega_using [hT, hn]) (by omega_using [hn]))
      fun t' ⟨hm, k'⟩ => ⟨fun i hi => ?_, ?_, (k.trans k').mono (by decide)⟩
    · rw [hm]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [(writeW_outside t.mem B _ (by omega_using [hT, hn, hb])).word (by omega_arith) (by omega_arith)]; exact hv i hi
      · exact word_writeW_self _ _ _ _
    · rw [hm]
      intro x hx
      rw [writeW_outside t.mem B _ (by omega_using [hT, hn, hb]) x (by omega_using [hx])]
      exact ho x (by omega_using [hx])

/-- One word. -/
theorem tabWordStep_ok {s : State} {B : Addr} {Z P i : Nat} (hs : Scr s B Z) (h2 : s.gpr .x2 = off B P)
    (hP : P + 8 * i + 8 ≤ Z) (hi : i < 4) (hM : TabMasks s) :
    WP isa (.block (tabStep i)) s fun t =>
      t.mem = s.mem.writeW (off B (P + 8 * i)) (wordOf (s.gpr .x5) (s.gpr .x3)) ∧
      t.gpr .x5 = baseOf (s.gpr .x5) (s.gpr .x3) ∧ t.gpr .x3 = s.gpr .x3 >>> 4 ∧ Keep [.x3, .x5, .x6, .x13] s t := by
  obtain ⟨m7, m8, m10⟩ := hM
  rw [show tabStep i = ([.logic .and .x .x6 .x3 .x7, .lsr .x .x3 .x3 4, .add .x .x6 .x6 .x8, .mul .x .x6 .x6 .x10] : List Instr) ++
    ([.lsr .x .x13 .x6 48, .mul .x .x13 .x13 .x8, .add .x .x6 .x5 .x6, st .x6 .x2 (8 * i), .add .x .x5 .x5 .x13] : List Instr)
    from rfl, WP.block_append_iff]
  have h₁ : WP isa (.block [.logic .and .x .x6 .x3 .x7, .lsr .x .x3 .x3 4, .add .x .x6 .x6 .x8, .mul .x .x6 .x6 .x10]) s fun t =>
      t.gpr .x6 = ((s.gpr .x3 &&& s.gpr .x7) + s.gpr .x8) * s.gpr .x10 ∧ t.gpr .x3 = s.gpr .x3 >>> 4 ∧ t.mem = s.mem := by
    brun [show (4 : Nat) < Size.x.bits by decide]
  refine WP.mono (WP.keep [.x3, .x6] h₁ rfl rfl rfl) fun t ⟨⟨t6, t3, tm⟩, k⟩ => ?_
  have hst : InRegions t.wr (off B (P + 8 * i)) 8 := (hs.congr k.wr).st hP
  have ho : 8 * i % 8 = 0 ∧ 8 * i < 32768 := ⟨Nat.mul_mod_right _ _, by omega_using [hi]⟩
  have t2 : t.gpr .x2 = off B P := (k.gpr .x2 (by decide)).trans h2
  have h₂ : WP isa (.block [.lsr .x .x13 .x6 48, .mul .x .x13 .x13 .x8, .add .x .x6 .x5 .x6, st .x6 .x2 (8 * i),
      .add .x .x5 .x5 .x13]) t fun z =>
      z.mem = t.mem.writeW (off B (P + 8 * i)) (t.gpr .x5 + t.gpr .x6) ∧
      z.gpr .x5 = t.gpr .x5 + t.gpr .x6 >>> 48 * t.gpr .x8 ∧ z.gpr .x3 = t.gpr .x3 := by
    brun [t2, ho, hst, show (48 : Nat) < Size.x.bits by decide]
  refine WP.mono (WP.keep [.x5, .x6, .x13] h₂ rfl rfl rfl) fun z ⟨⟨zm, z5, z3⟩, k'⟩ => ⟨?_, ?_, z3.trans t3, (k.trans k').mono (by decide)⟩
  · rw [zm, tm, t6, k.gpr .x5 (by decide), m7, m8, m10, wordOf]
  · rw [z5, t6, k.gpr .x5 (by decide), k.gpr .x8 (by decide), m7, m8, m10, baseOf]

/-- `n` words. -/
theorem tabWordSteps_ok {s : State} {B : Addr} {Z T : Nat} {m : Mem} {L : List (BitVec 64)} (hs : Scr s B Z) (hT : T + 2048 ≤ Z)
    (h2 : s.gpr .x2 = off B (T + 8 * L.length)) (hL : L.length + 4 ≤ 256) (hM : TabMasks s) (h : TabAt B T m L s.mem) :
    ∀ n ≤ 4, WP isa (.block ((List.range n).flatMap tabStep)) s fun t =>
      TabAt B T m (L ++ (leafSim n (s.gpr .x5) (s.gpr .x3)).1) t.mem ∧
      t.gpr .x5 = (leafSim n (s.gpr .x5) (s.gpr .x3)).2.1 ∧ t.gpr .x3 = (leafSim n (s.gpr .x5) (s.gpr .x3)).2.2 ∧
      Keep [.x3, .x5, .x6, .x13] s t
  | 0, _ => WP.block_nil ⟨by rw [leafSim, List.append_nil]; exact h, rfl, rfl, Keep.refl _ _⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (tabWordSteps_ok hs hT h2 hL hM h n (by omega_using [hn])) fun t ⟨ht, t5, t3, k⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine WP.mono (tabWordStep_ok (hs.congr k.wr) ((k.gpr .x2 (by decide)).trans h2) (by omega_using [hT, hL, hn]) (by omega_using [hn])
      ⟨(k.gpr .x7 (by decide)).trans hM.h7, (k.gpr .x8 (by decide)).trans hM.h8, (k.gpr .x10 (by decide)).trans hM.h10⟩)
      fun t' ⟨hm, e5, e3, k'⟩ => ⟨?_, ?_, ?_, (k.trans k').mono (by decide)⟩
    · rw [hm, t5, t3]
      have len : (L ++ (leafSim n (s.gpr .x5) (s.gpr .x3)).1).length = L.length + n := by
        rw [List.length_append, leafSim_length]
      have := ht.push hs.nowrap hT (by omega_using [len, hL, hn]) (wordOf (leafSim n (s.gpr .x5) (s.gpr .x3)).2.1 (leafSim n (s.gpr .x5) (s.gpr .x3)).2.2)
      rw [len, show T + 8 * (L.length + n) = T + 8 * L.length + 8 * n by omega_using []] at this
      rw [leafSim, ← List.append_assoc]; exact this
    · rw [e5, t5, t3, leafSim]
    · rw [e3, t3, leafSim]

/-- A call of the function of four words. -/
theorem tabLeafCall_ok {s : State} {B : Addr} {Z T : Nat} {m : Mem} {L : List (BitVec 64)} (hs : Scr s B Z) (hT : T + 2048 ≤ Z)
    (h2 : s.gpr .x2 = off B (T + 8 * L.length)) (hL : L.length + 4 ≤ 256) (hM : TabMasks s) (h : TabAt B T m L s.mem) :
    WP isa (.call "vg_prime_table_words" (.block tabLeaf)) s fun t =>
      TabAt B T m (L ++ (leafSim 4 (s.gpr .x5) (s.gpr .x3)).1) t.mem ∧
      t.gpr .x5 = (leafSim 4 (s.gpr .x5) (s.gpr .x3)).2.1 ∧ t.gpr .x2 = off B (T + 8 * (L.length + 4)) ∧
      Keep [.x2, .x3, .x5, .x6, .x13, .x16, .x17, .x30] s t := by
  have ke : Keep linkRegs s s.callEntry :=
    ⟨fun r hr => State.callEntry_gpr s hr, rfl, rfl, rfl, fun _ _ => rfl⟩
  have e : ∀ r ∈ [Reg.x2, .x3, .x5, .x7, .x8, .x10], s.callEntry.gpr r = s.gpr r := fun r hr => ke.gpr r (by
    revert r; decide)
  have body : WP isa (.block tabLeaf) s.callEntry fun t =>
      TabAt B T m (L ++ (leafSim 4 (s.gpr .x5) (s.gpr .x3)).1) t.mem ∧
      t.gpr .x5 = (leafSim 4 (s.gpr .x5) (s.gpr .x3)).2.1 ∧ t.gpr .x2 = off B (T + 8 * (L.length + 4)) ∧
      Keep [.x2, .x3, .x5, .x6, .x13] s.callEntry t := by
    rw [tabLeaf, WP.block_append_iff]
    refine WP.mono (tabWordSteps_ok (hs.congr ke.wr) hT ((e .x2 (by simp)).trans h2) hL
      ⟨(e .x7 (by simp)).trans hM.h7, (e .x8 (by simp)).trans hM.h8, (e .x10 (by simp)).trans hM.h10⟩ h 4 (Nat.le_refl _))
      fun t ⟨ht, t5, _, k⟩ => ?_
    rw [e .x5 (by simp), e .x3 (by simp)] at ht t5
    have t2 : t.gpr .x2 = off B (T + 8 * L.length) := (k.gpr .x2 (by decide)).trans ((e .x2 (by simp)).trans h2)
    refine WP.mono (WP.keep [.x2] (s := t) (Q := fun z => z.gpr .x2 = off B (T + 8 * L.length + 32) ∧ z.mem = t.mem ∧ z.gpr .x5 = t.gpr .x5)
      (by brun [t2]) rfl rfl rfl) fun z ⟨⟨z2, zm, z5⟩, kz⟩ => ⟨by rw [zm]; exact ht, z5.trans t5, ?_, (k.trans kz).mono (by decide)⟩
    rw [z2]; exact congrArg _ (by omega_using [])
  obtain ⟨tr, t, et, ht, t5, t2, kt⟩ := body
  have ret : isa.ret s.callEntry t = some t := by
    simp only [isa, VG.AArch64.ret, kt.gpr .x30 (by decide), ite_true]
  exact ⟨_, t, Exec.call (call_callEntry s) et ret, ht, t5, t2, (ke.trans kt).mono (by decide)⟩

/-- The operations. -/
theorem tabOps_ok {B : Addr} {Z T : Nat} {m : Mem} (hT : T + 2048 ≤ Z) : ∀ (ops : List TabOp) {s : State}
    {L : List (BitVec 64)}, Scr s B Z → s.gpr .x2 = off B (T + 8 * L.length) → TabMasks s → TabAt B T m L s.mem →
    simLen ops L.length = true →
    WP isa (seqs (ops.map tabOp)) s fun t => TabAt B T m (simTab ops L (s.gpr .x5)) t.mem ∧
      Keep [.x2, .x3, .x5, .x6, .x13, .x16, .x17, .x30] s t := by
  intro ops
  induction ops with
  | nil => intro s L hs _ _ h _; exact WP.block_nil ⟨h, Keep.refl _ _⟩
  | cons op r ih =>
    intro s L hs h2 hM h hl
    have one : ∀ {L' : List (BitVec 64)} {b : BitVec 64}, simStep (L, s.gpr .x5) op = (L', b) →
        simLen r L'.length = true →
        WP isa (tabOp op) s (fun t => TabAt B T m L' t.mem ∧ t.gpr .x5 = b ∧ t.gpr .x2 = off B (T + 8 * L'.length) ∧
          Keep [.x2, .x3, .x5, .x6, .x13, .x16, .x17, .x30] s t) →
        WP isa (seqs ((op :: r).map tabOp)) s fun t => TabAt B T m (simTab (op :: r) L (s.gpr .x5)) t.mem ∧
          Keep [.x2, .x3, .x5, .x6, .x13, .x16, .x17, .x30] s t := by
      intro L' b hsim hlen w
      rw [simTab_cons hsim]
      have next : ∀ t, (TabAt B T m L' t.mem ∧ t.gpr .x5 = b ∧ t.gpr .x2 = off B (T + 8 * L'.length) ∧
          Keep [.x2, .x3, .x5, .x6, .x13, .x16, .x17, .x30] s t) → WP isa (seqs (r.map tabOp)) t fun z =>
          TabAt B T m (simTab r L' b) z.mem ∧ Keep [.x2, .x3, .x5, .x6, .x13, .x16, .x17, .x30] s z := by
        intro t ⟨ht, t5, t2, k⟩
        have := ih (hs.congr k.wr) t2
          ⟨(k.gpr .x7 (by decide)).trans hM.h7, (k.gpr .x8 (by decide)).trans hM.h8, (k.gpr .x10 (by decide)).trans hM.h10⟩ ht hlen
        rw [t5] at this
        exact WP.mono this fun z ⟨hz, kz⟩ => ⟨hz, (k.trans kz).mono (by decide)⟩
      cases r with
      | nil =>
        refine WP.mono w fun t ht => ?_
        exact ⟨ht.1, ht.2.2.2⟩
      | cons op' r' => exact WP.seq (WP.mono w next)
    cases op with
    | words c =>
      simp only [simLen, Bool.and_eq_true, decide_eq_true_eq] at hl
      have len : (L ++ (leafSim 4 (s.gpr .x5) (BitVec.ofNat 64 c)).1).length = L.length + 4 := by
        rw [List.length_append, leafSim_length]
      refine one (L' := L ++ (leafSim 4 (s.gpr .x5) (BitVec.ofNat 64 c)).1) (b := (leafSim 4 (s.gpr .x5) (BitVec.ofNat 64 c)).2.1)
        (by unfold simStep; rfl) (by rw [len]; exact hl.2) ?_
      refine WP.seq (WP.mono (tabConst_ok s .x3 c) fun a ⟨a3, am, ka⟩ => ?_)
      have a5 : a.gpr .x5 = s.gpr .x5 := ka.gpr .x5 (by decide)
      refine WP.mono (tabLeafCall_ok (hs.congr ka.wr) hT ((ka.gpr .x2 (by decide)).trans h2) hl.1
        ⟨(ka.gpr .x7 (by decide)).trans hM.h7, (ka.gpr .x8 (by decide)).trans hM.h8, (ka.gpr .x10 (by decide)).trans hM.h10⟩
        (am ▸ h)) fun t ⟨ht, t5, t2, k⟩ => ?_
      rw [a3, a5] at ht t5
      exact ⟨ht, t5, by rw [t2, len], (ka.trans k).mono (by decide)⟩
    | back k p =>
      simp only [simLen, Bool.and_eq_true, decide_eq_true_eq] at hl
      have len : (L.take (L.length - k)).length = L.length - k := by rw [List.length_take]; omega_using []
      refine one (L' := L.take (L.length - k)) (b := BitVec.ofNat 64 p * BitVec.ofNat 64 tabOnes)
        (by unfold simStep; rfl) (by rw [len]; exact hl.2) ?_
      have m8 := hM.h8
      have w : WP isa (.block [.subImm .x .x2 .x2 (8 * k), movi .x5 p, .mul .x .x5 .x5 .x8]) s fun t =>
          t.gpr .x2 = s.gpr .x2 - BitVec.ofNat 64 (8 * k) ∧ t.gpr .x5 = BitVec.setWidth 64 (BitVec.ofNat 16 p) * s.gpr .x8 ∧
          t.mem = s.mem := by
        brun [show 8 * k < 4096 by omega_using [hl.1.2.1]]
      refine WP.mono (WP.keep [.x2, .x5] w rfl rfl rfl) fun t ⟨⟨t2, t5, tm⟩, kt⟩ =>
        ⟨by rw [tm]; exact h.take _, ?_, ?_, kt.mono (by decide)⟩
      · have hp : BitVec.setWidth 64 (BitVec.ofNat 16 p) = BitVec.ofNat 64 p := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          omega_using [hl.1.2.2]
        rw [t5, m8, hp]
      · rw [t2, h2, len]
        apply BitVec.eq_of_toNat_eq
        simp only [off, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        have := hl.1.1
        have hb := hs.nowrap
        omega_using [this, hT, hb]
    | raw w =>
      simp only [simLen, Bool.and_eq_true, decide_eq_true_eq] at hl
      refine one (L' := L ++ [BitVec.ofNat 64 w]) (b := s.gpr .x5) (by unfold simStep; rfl) (by rw [List.length_append, List.length_singleton]; exact hl.2) ?_
      unfold tabOp
      rw [WP.block_append_iff]
      refine WP.mono (tabConst_ok s .x3 w) fun a ⟨a3, am, ka⟩ => ?_
      have a2 : a.gpr .x2 = off B (T + 8 * L.length) := (ka.gpr .x2 (by decide)).trans h2
      have hst : InRegions a.wr (off B (T + 8 * L.length)) 8 := (hs.congr ka.wr).st (by omega_using [hT, hl.1])
      have w' : WP isa (.block [st .x3 .x2, next .x2]) a fun t =>
          t.mem = a.mem.writeW (off B (T + 8 * L.length)) (a.gpr .x3) ∧ t.gpr .x2 = off B (T + 8 * L.length + 8) ∧
          t.gpr .x5 = a.gpr .x5 := by
        brun [a2, hst]
      refine WP.mono (WP.keep [.x2] w' rfl rfl rfl) fun t ⟨⟨tm, t2, t5⟩, kt⟩ =>
        ⟨?_, t5.trans (ka.gpr .x5 (by decide)), ?_, (ka.trans kt).mono (by decide)⟩
      · rw [tm, a3, am]; exact h.push hs.nowrap hT (by omega_using [hl.1]) _
      · rw [t2, List.length_append, List.length_singleton]; exact congrArg _ (by omega_using [])

/-- The table's entries in one number, the first the least significant. -/
def tabPack : Nat := slots.foldr (fun x a => x + 65536 * a) 0

materialize_value tabPack

/-- Entry `i` of it. -/
noncomputable def packEntry (i : Nat) : Nat := Nat.mod (Nat.div tabPack.lit (Nat.pow 2 (Nat.mul 16 i))) 65536

theorem slots_pack : slots = (List.range 1024).map packEntry := by
  unfold slots packEntry; rw [primes.lit_eq]; decide +kernel

theorem digit_eq_zero {a n i : Nat} (h : a < Nat.pow 2 (Nat.mul 16 n)) (hi : n ≤ i) :
    Nat.mod (Nat.div a (Nat.pow 2 (Nat.mul 16 i))) 65536 = 0 := by
  have := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 16 hi))
  exact congrArg (Nat.mod · 65536) (Nat.div_eq_of_lt this)

theorem tabPack_lt : tabPack.lit < Nat.pow 2 (Nat.mul 16 1024) :=
  Nat.le_of_ble_eq_true (by kernel_rfl)

theorem tabEntry_pack : tabEntry = packEntry := by
  funext i
  unfold tabEntry
  rw [slots_pack, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < 1024
  · rw [List.getElem?_range hi]; rfl
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega_using [hi])]
    exact (digit_eq_zero tabPack_lt (Nat.le_of_not_lt hi)).symm

/-! The literals of the operations and of the code read the table from the number. -/

noncomputable abbrev _root_.VG.Impl.RsaKeyGen.tabEntry.lit : Nat → Nat := packEntry
theorem _root_.VG.Impl.RsaKeyGen.tabEntry.lit_eq : tabEntry = tabEntry.lit := tabEntry_pack

/-- Word `i` of the table. -/
noncomputable def packWord (i : Nat) : Nat :=
  packEntry (4 * i) + packEntry (4 * i + 1) * 2 ^ 16 + packEntry (4 * i + 2) * 2 ^ 32 + packEntry (4 * i + 3) * 2 ^ 48

theorem tabWord_pack (i : Nat) : tabWord i = packWord i := by unfold tabWord packWord; rw [tabEntry_pack]

/-- The one word that `tabOps` has written out, a literal of its own: comparing it with `tabWord` unfolded, the kernel
would evaluate both. -/
noncomputable def rawWord.lit : Nat := packWord 127
theorem rawWord.lit_eq : tabWord 127 = rawWord.lit := tabWord_pack 127

meta section
deriving instance Lean.ToExpr for TabOp
end

materialize_value tabOps
materialize_code tabWrite

theorem simLen_ok : simLen tabOps 0 = true := by lit_decide

theorem simTab_eq : simTab tabOps [] (BitVec.ofNat 64 tabOnes) =
    (List.range 256).map fun i => BitVec.ofNat 64 (tabWord i) := by
  unfold tabWord
  rw [tabEntry_pack]
  lit_decide

/-- The table at `T` (in `x9`). -/
theorem tabWrite_ok {s : State} {B : Addr} {Z T : Nat} (hs : Scr s B Z) (hT : T + 2048 ≤ Z)
    (h9 : s.gpr .x9 = off B T) :
    WP isa tabWrite s fun t =>
      (∀ i < 256, word t.mem B (T + 8 * i) = BitVec.ofNat 64 (tabWord i)) ∧ Outside B T 2048 s.mem t.mem ∧
      Keep [.x2, .x3, .x5, .x6, .x7, .x8, .x10, .x13, .x15, .x16, .x17] s t := by
  unfold tabWrite
  refine WP.seq ?_
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (WP.keep [.x2, .x15] (s := s) (Q := fun a => a.gpr .x2 = s.gpr .x9 ∧ a.gpr .x15 = s.gpr .x30 ∧ a.mem = s.mem)
    (by brun []) rfl rfl rfl) fun a ⟨⟨a2, a15, am⟩, ka⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (tabConst_ok a .x7 _) fun b ⟨b7, bm, kb⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (tabConst_ok b .x8 _) fun c ⟨c8, cm, kc⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (tabConst_ok c .x10 _) fun d ⟨d10, dm, kd⟩ => ?_
  refine WP.mono (WP.keep [.x5] (s := d) (Q := fun z => z.gpr .x5 = d.gpr .x8 ∧ z.mem = d.mem)
    (by brun []) rfl rfl rfl) fun z ⟨⟨z5, zm⟩, kz⟩ => ?_
  have k := (((ka.trans kb).trans kc).trans kd).trans kz
  have z8 : z.gpr .x8 = BitVec.ofNat 64 tabOnes := by
    rw [kz.gpr .x8 (by decide), kd.gpr .x8 (by decide), c8]
  have hm : z.mem = s.mem := by rw [zm, dm, cm, bm, am]
  refine WP.seq (WP.mono (tabOps_ok (m := s.mem) hT tabOps (s := z) (L := []) (hs.congr k.wr) ?_ ⟨?_, z8, ?_⟩
    ⟨fun i hi => absurd hi (Nat.not_lt_zero _), by rw [hm]; exact Outside.refl _ _ _ _⟩ simLen_ok) fun t ⟨ht, kt⟩ => ?_)
  · rw [kz.gpr .x2 (by decide), kd.gpr .x2 (by decide), kc.gpr .x2 (by decide), kb.gpr .x2 (by decide), a2, h9, List.length_nil, Nat.mul_zero, Nat.add_zero]
  · rw [kz.gpr .x7 (by decide), kd.gpr .x7 (by decide), kc.gpr .x7 (by decide), b7]
  · rw [kz.gpr .x10 (by decide), d10]
  · rw [z5, kd.gpr .x8 (by decide), c8, simTab_eq] at ht
    refine WP.mono (WP.keep [.x30] (s := t) (Q := fun y => y.gpr .x30 = t.gpr .x15 ∧ y.mem = t.mem)
      (by brun []) rfl rfl rfl) fun y ⟨⟨y30, ym⟩, ky⟩ => ?_
    have K := (k.trans kt).trans ky
    refine ⟨fun i hi => ?_, by rw [ym]; exact ht.2, ⟨fun r hr => ?_, K.rd, K.wr, K.sp, K.vcs⟩⟩
    · rw [ym, ht.1 i (by rw [List.length_map, List.length_range]; exact hi), List.getElem_map, List.getElem_range]
    · by_cases heq : r = .x30
      · subst r
        rw [y30, kt.gpr .x15 (by decide), kz.gpr .x15 (by decide), kd.gpr .x15 (by decide), kc.gpr .x15 (by decide),
          kb.gpr .x15 (by decide), a15]
      · exact K.gpr r (by simp_all)

/-- Calling the same table writer. The return address is restored; the
additional scratch registers are already scratch in every caller. -/
theorem tabWriteShared_ok {s : State} {B : Addr} {Z T : Nat} (hs : Scr s B Z) (hT : T + 2048 ≤ Z)
    (h9 : s.gpr .x9 = off B T) :
    WP isa tabWriteShared s fun t =>
      (∀ i < 256, word t.mem B (T + 8 * i) = BitVec.ofNat 64 (tabWord i)) ∧ Outside B T 2048 s.mem t.mem ∧
      Keep tabRegs s t := by
  unfold tabWriteShared
  refine WP.seq (WP.mono (WP.keep [.x4] (s := s)
    (Q := fun a => a.gpr .x4 = s.gpr .x30 ∧ a.mem = s.mem) (by brun []) rfl rfl rfl)
    fun a ⟨⟨ha, hm⟩, ka⟩ => ?_)
  have ke : Keep linkRegs a a.callEntry :=
    ⟨fun r hr => State.callEntry_gpr a hr, rfl, rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨tr, b, eb, htab, ho, kb⟩ := tabWrite_ok (hs.congr (ke.wr.trans ka.wr)) hT
    ((ke.gpr .x9 (by decide)).trans ((ka.gpr .x9 (by decide)).trans h9))
  have ret : isa.ret a.callEntry b = some b := by
    simp only [isa, VG.AArch64.ret, kb.gpr .x30 (by decide), ite_true]
  refine WP.seq (show WP isa (.call "vg_prime_table_write" tabWrite) a _ from
    ⟨_, b, Exec.call (call_callEntry a) eb ret, ?_⟩)
  refine WP.mono (WP.keep [.x30] (s := b)
    (Q := fun t => t.gpr .x30 = b.gpr .x4 ∧ t.mem = b.mem) (by brun []) rfl rfl rfl)
    fun t ⟨⟨ht, hmt⟩, kt⟩ => ?_
  have k := ((ka.trans ke).trans kb).trans kt
  refine ⟨fun i hi => by rw [hmt]; exact htab i hi, ?_, ⟨fun r hr => ?_, k.rd, k.wr, k.sp, k.vcs⟩⟩
  · rw [hmt]
    simpa only [State.callEntry_mem, hm] using ho
  · by_cases heq : r = .x30
    · subst r
      rw [ht, kb.gpr .x4 (by decide), ke.gpr .x4 (by decide), ha]
    · have links : ∀ r, r ∉ (tabRegs : List Reg) → r ≠ .x30 → r ∉ linkRegs := by
        intro r; cases r <;> decide
      rw [kt.gpr r (by simpa using heq), kb.gpr r (by simp_all), ke.gpr r (links r hr heq), ka.gpr r (by simp_all)]

end VG.Proof.RsaKeyGen.AArch64
