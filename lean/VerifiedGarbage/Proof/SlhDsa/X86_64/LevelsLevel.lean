module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsLane
public import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsCorrect
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA (SHAKE) on x86-64: `levels`, a group of four nodes

`levelLanes`: the lanes `A` set up for the nodes `j` to `j + 3` of height
`z + 1`, each lane `PK.seed ‖ ADRS ‖ node 2(j+k) ‖ node 2(j+k)+1` (`lanes_ok`,
`laneBytes`).
-/

-- separate module: the lanes and outputs of a group, built in parallel with `LevelsScan`.

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Levels

open VG VG.X86_64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.Tree
open VG.Proof.Sha3.X86_64 (Upd ea_at wp_mov wp_movm wp_addi)

/-- What `levelLanes` does: lane `k` gets the fields `ty`, `kp`, `z` and
`x + k` and the `2n` bytes from `b + 2nk`. -/
structure LanesPost (n : Nat) (S : Addr) (s s' : State) (b ty kp z x : Nat) : Prop where
  gpr : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → s'.gpr g = s.gpr g
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  ty : ∀ k < 4, ∀ i < 4, s'.mem (at' S (Layout.laneA k + n + 16 + i)) = (toByte ty 4).getD i 0
  kp : ∀ k < 4, ∀ i < 4, s'.mem (at' S (Layout.laneA k + n + 20 + i)) = (toByte kp 4).getD i 0
  z : ∀ k < 4, ∀ i < 4, s'.mem (at' S (Layout.laneA k + n + 24 + i)) = (toByte z 4).getD i 0
  x : ∀ k < 4, ∀ i < 4, s'.mem (at' S (Layout.laneA k + n + 28 + i)) = (toByte (x + k) 4).getD i 0
  msg : ∀ k < 4, ∀ i < 2 * n, s'.mem (at' S (Layout.laneA k + n + 32 + i)) = s.mem (at' S (b + 2 * n * k + i))
  frame : Frame ((List.range 4).map fun k => (⟨at' S (Layout.laneA k + n + 16), 16 + 2 * n⟩ : Region)) s.mem s'.mem

theorem laneA_le (k : Nat) (hk : k < 4) : 3296 ≤ Layout.laneA k ∧ Layout.laneA k + 128 ≤ 3808 := by
  simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega_using [hk]

/-- A byte of `scratch` outside the lanes' fields and messages. -/
theorem lanes_byte {n : Nat} (hn32 : n ≤ 32) {S : Addr} {m m' : Mem}
    (hf : Frame ((List.range 4).map fun k => (⟨at' S (Layout.laneA k + n + 16), 16 + 2 * n⟩ : Region)) m m') {q : Nat}
    (hq : q < 2 ^ 16) (h : q < 3296 ∨ 3808 ≤ q) : m' (at' S q) = m (at' S q) := by
  have e := hf.bytes (R := ⟨at' S q, 1⟩) (fun r hr => by
      simp only [List.mem_map, List.mem_range] at hr
      obtain ⟨k, hk, rfl⟩ := hr
      have := laneA_le k hk
      exact disj_scr S (by omega_using [h, this, hn32]) (by omega_using [hq]) (by omega_using [this, hn32]))
    (by show 1 ≤ 2 ^ 64; decide) (show 0 < 1 by decide)
  simpa using e

/-- The loop over the four lanes, from `r10 = z`, `rcx = c`, `r9 = j`, `rsi = S + b` and `r11 = S`. -/
theorem lanes_loop {p : Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {S : Addr} {z c j b : Nat} {V7 V8 : BitVec 64}
    {s : State} (hbx : s.gpr .rbx = S) (h10 : s.gpr .r10 = BitVec.ofNat 64 z) (hz : z < 2 ^ 32)
    (hcx : s.gpr .rcx = BitVec.ofNat 64 c) (h9 : s.gpr .r9 = BitVec.ofNat 64 j) (hj4 : j % 4 = 0)
    (hx : c + j + 4 < 2 ^ 32) (hsi : s.gpr .rsi = at' S b) (h11 : s.gpr .r11 = S)
    (hb : 3808 ≤ b) (hb' : b + 8 * p.n ≤ 2 ^ 16)
    (h7 : s.mem.readW (at' S (Layout.oVar 4 7)) 64 = V7) (h8 : s.mem.readW (at' S (Layout.oVar 4 8)) 64 = V8)
    (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ s.wr) :
    WP isa (Impl.SlhDsa.X86_64.Wots.laneLoop (nodeLane ⟨p.n, p.len⟩)) s
      fun s' => LanesPost p.n S s s' b V7.toNat V8.toNat z (c + j) := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hl : ∀ k, Layout.laneA k = 3296 + 128 * k := fun _ => rfl
  have v : ∀ i, Layout.oVar 4 i = 2960 + 8 * i := fun _ => rfl
  let I : Nat → State → Prop := fun k u =>
    (∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rsi → g ≠ .r9 → g ≠ .r11 → u.gpr g = s.gpr g) ∧ u.rd = s.rd ∧ u.wr = s.wr ∧
    u.gpr .rsi = at' S (b + 2 * p.n * k) ∧ u.gpr .r11 = at' S (128 * k) ∧
    (∀ k' < k, (∀ i < 4, u.mem (at' S (Layout.laneA k' + p.n + 16 + i)) = (toByte V7.toNat 4).getD i 0) ∧
      (∀ i < 4, u.mem (at' S (Layout.laneA k' + p.n + 20 + i)) = (toByte V8.toNat 4).getD i 0) ∧
      (∀ i < 4, u.mem (at' S (Layout.laneA k' + p.n + 24 + i)) = (toByte z 4).getD i 0) ∧
      (∀ i < 4, u.mem (at' S (Layout.laneA k' + p.n + 28 + i)) = (toByte (c + j + k') 4).getD i 0) ∧
      ∀ i < 2 * p.n, u.mem (at' S (Layout.laneA k' + p.n + 32 + i)) = s.mem (at' S (b + 2 * p.n * k' + i))) ∧
    Frame ((List.range 4).map fun k => (⟨at' S (Layout.laneA k + p.n + 16), 16 + 2 * p.n⟩ : Region)) s.mem u.mem
  refine WP.mono (laneLoop_ok (I := I) hj4 (by omega_using [hx]) ⟨fun _ _ _ _ _ _ => rfl, rfl, rfl, hsi,
      by rw [h11]; exact scr0 S, fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩ h9
    (fun k t t' ⟨g, r, w, si, r11, f, fr⟩ m' r' w' g' => ⟨fun x h1 h2 h3 h4 h5 => by rw [g' _ h1 h4, g _ h1 h2 h3 h4 h5],
      by rw [r', r], by rw [w', w], by rw [g' _ (by decide) (by decide), si], by rw [g' _ (by decide) (by decide), r11],
      by rw [m']; exact f, by rw [m']; exact fr⟩)
    fun k hk t ⟨g, r, w, si, r11, f, fr⟩ h9 => ?_)
    fun t ⟨⟨g, r, w, _, _, f, fr⟩, _⟩ => ⟨fun x h1 _ h3 h4 h5 _ h7 => g x h1 h3 h4 h5 h7, r, w, fun k hk => (f k hk).1,
      fun k hk => (f k hk).2.1, fun k hk => (f k hk).2.2.1, fun k hk => (f k hk).2.2.2.1, fun k hk => (f k hk).2.2.2.2, fr⟩
  have hk3 := Nat.mul_le_mul_left (2 * p.n) (show k ≤ 3 by omega_using [hk])
  have kv : ∀ i < 9, t.mem.readW (at' S (Layout.oVar 4 i)) 64 = s.mem.readW (at' S (Layout.oVar 4 i)) 64 := fun i hi =>
    Mem.readW_congr fun q hq => by
      rw [add_add, v]; exact lanes_byte hn32 fr (by omega_using [hi, hq]) (.inl (by omega_using [hi, hq]))
  refine WP.mono (lane_ok (c := c) (q := j + k) (V7 := V7) (V8 := V8) hn hk (by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide), hbx]) r11
    (by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide), h10]) hz
    (by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide), hcx]) h9 (by omega_using [hx, hk]) si
    (by omega_using [hb]) (by omega_using [hb', hk3]) (by rw [kv 7 (by decide), h7]) (by rw [kv 8 (by decide), h8])
    (by rw [w]; exact hw)) fun t' ⟨l, r11'⟩ => ⟨⟨fun x h1 h2 h3 h4 h5 => by rw [l.gpr _ h1 h2 h3 h5, g _ h1 h2 h3 h4 h5],
      by rw [l.rd, r], by rw [l.wr, w], by rw [l.rsi, Nat.mul_succ, Nat.add_assoc b], r11', fun k' hk' => ?_, ?_⟩,
      by rw [l.gpr _ (by decide) (by decide) (by decide) (by decide), h9]⟩
  · by_cases e : k' = k
    · subst e
      refine ⟨l.ty, l.kp, l.z, by rw [Nat.add_assoc c]; exact l.x, fun i hi => ?_⟩
      rw [l.msg i hi]
      exact lanes_byte hn32 fr (by omega_using [hb', hk3, hi]) (.inr (by omega_using [hb]))
    · -- an earlier lane
      have hlt : k' < k := by omega_using [hk', e]
      have kb : ∀ q, q < Layout.laneA k' + 128 → t'.mem (at' S q) = t.mem (at' S q) := fun q hq => by
        rw [hl] at hq
        have e := l.frame.bytes (R := ⟨at' S q, 1⟩) (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;>
              exact disj_scr S (.inl (by rw [hl]; omega_using [hq, hlt])) (by omega_using [hq, hlt, hk])
                (by rw [hl]; omega_using [hk, hn32])) (by show 1 ≤ 2 ^ 64; decide) (show 0 < 1 by decide)
        simpa using e
      obtain ⟨a1, a2, a3, a4, a5⟩ := f k' hlt
      exact ⟨fun i hi => by rw [kb _ (by omega_using [hi, hn32]), a1 i hi], fun i hi => by rw [kb _ (by omega_using [hi, hn32]), a2 i hi],
        fun i hi => by rw [kb _ (by omega_using [hi, hn32]), a3 i hi], fun i hi => by rw [kb _ (by omega_using [hi, hn32]), a4 i hi],
        fun i hi => by rw [kb _ (by omega_using [hi, hn32]), a5 i hi]⟩
  · refine fr.trans (l.frame.sub fun r hr => ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, ?_⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Offset.sub S (by omega_using []) (by omega_using [])

/-- `levelInit`: `r10 = z + 1`, `rcx = ⌊V6 / 2^(z+1)⌋`, `r9 = j`,
`rsi = S + no + 2jn` and `r11 = S`, before the loop. -/
theorem lanes_init {p : Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {S : Addr} {no z j : Nat} {V6 : BitVec 64}
    {t : State} {Q : State → Prop} (hbx : t.gpr .rbx = S) (h12 : t.gpr .r12 = at' S no)
    (h14 : t.gpr .r14 = BitVec.ofNat 64 z) (hbp : t.gpr .r13 = BitVec.ofNat 64 j) (hz : z < 14)
    (h6 : t.mem.readW (at' S (Layout.oVar 4 6)) 64 = V6) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr)
    (k : ∀ s, s.mem = t.mem → s.rd = t.rd → s.wr = t.wr →
      (∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → s.gpr g = t.gpr g) →
      s.gpr .r10 = BitVec.ofNat 64 (z + 1) → s.gpr .rcx = BitVec.ofNat 64 (V6.toNat / 2 ^ (z + 1)) →
      s.gpr .r9 = BitVec.ofNat 64 j → s.gpr .rsi = at' S (no + 2 * j * p.n) → s.gpr .r11 = S → Q s) :
    WP isa (.block (levelInit ⟨p.n, p.len⟩)) t Q := by
  simp only [levelInit, List.cons_append, List.nil_append]
  refine wp_mov fun s₁ u₁ => mulN_ok hn (by decide) fun s₂ g₂ o₂ m₂ r₂ w₂ => wp_add fun s₃ u₃ => wp_add fun s₄ u₄ =>
    wp_mov fun s₅ u₅ => wp_addi fun s₆ u₆ => ?_
  have k₆ : ∀ g, g ≠ .rcx → g ≠ .rsi → g ≠ .r10 → s₆.gpr g = t.gpr g := fun g h1 h2 h3 => by
    rw [u₆.other _ h3, u₅.other _ h3, u₄.other _ h2, u₃.other _ h2, o₂ _ h2 h1, u₁.other _ h2]
  have m₆ : s₆.mem = t.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, m₂, u₁.mem]
  have r₆ : s₆.rd = t.rd := by rw [u₆.rd, u₅.rd, u₄.rd, u₃.rd, r₂, u₁.rd]
  have w₆ : s₆.wr = t.wr := by rw [u₆.wr, u₅.wr, u₄.wr, u₃.wr, w₂, u₁.wr]
  refine wp_movm (a := at' S (Layout.oVar 4 6)) (by rw [var, ea_at, k₆ _ (by decide) (by decide) (by decide), hbx])
    (by rw [r₆, w₆]; exact in_scr' hw (by decide)) fun s₇ u₇ => wp_mov fun s₈ u₈ => wp_shrcl fun s₉ u₉ =>
    wp_mov fun s₁₀ u₁₀ => wp_mov fun s₁₁ u₁₁ => wp_mov fun s₁₂ u₁₂ => WP.block_nil ?_
  have r12₃ : s₃.gpr .r12 = at' S no := by
    rw [u₃.other _ (by decide), o₂ _ (by decide) (by decide), u₁.other _ (by decide), h12]
  have hsi : s₁₂.gpr .rsi = at' S (no + 2 * j * p.n) := by
    rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide),
      u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, r12₃,
      u₃.gpr, g₂, u₁.gpr, hbp, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, at', at',
      show no + 2 * j * p.n = (j * p.n + j * p.n) + no by rw [Nat.mul_assoc]; omega_using [],
      BitVec.ofNat_add (j * p.n + j * p.n) no]
    ac_rfl
  have a6 : s₆.gpr .r10 = BitVec.ofNat 64 (z + 1) := by
    rw [u₆.gpr, u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), o₂ _ (by decide) (by decide),
      u₁.other _ (by decide), h14, BitVec.ofNat_add]; rfl
  have hc : s₁₀.gpr .rcx = BitVec.ofNat 64 (V6.toNat / 2 ^ (z + 1)) := by
    rw [u₁₀.gpr, u₉.gpr, u₈.other _ (by decide), u₈.gpr, u₇.gpr, u₇.other _ (by decide), a6, m₆, h6, BitVec.toNat_ofNat,
      show (z + 1) % 2 ^ 64 % 64 = z + 1 by omega_using [hz]]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) V6.isLt)]
  have k₁₀ : ∀ g, g ≠ .rcx → g ≠ .rdx → s₁₀.gpr g = s₆.gpr g := fun g h1 h2 => by
    rw [u₁₀.other _ h1, u₉.other _ h2, u₈.other _ h1, u₇.other _ h2]
  exact k s₁₂ (by rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, m₆])
    (by rw [u₁₂.rd, u₁₁.rd, u₁₀.rd, u₉.rd, u₈.rd, u₇.rd, r₆]) (by rw [u₁₂.wr, u₁₁.wr, u₁₀.wr, u₉.wr, u₈.wr, u₇.wr, w₆])
    (fun g h1 h2 h3 h4 h5 h6 => by rw [u₁₂.other _ h6, u₁₁.other _ h4, k₁₀ _ h1 h2, k₆ _ h1 h3 h5])
    (by rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), k₁₀ _ (by decide) (by decide), a6])
    (by rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), hc])
    (by rw [u₁₂.other _ (by decide), u₁₁.gpr, k₁₀ _ (by decide) (by decide), k₆ _ (by decide) (by decide) (by decide), hbp])
    hsi (by rw [u₁₂.gpr, u₁₁.other _ (by decide), k₁₀ _ (by decide) (by decide), k₆ _ (by decide) (by decide) (by decide), hbx])

/-- `levelLanes` from the group's `j` (`r13`), at height `z` (`r14`), with the
nodes at `S + no` (`r12`) and the parameters `V6`, `V7`, `V8` in frame 4. -/
theorem lanes_ok {p : Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {S : Addr} {no z j : Nat} {V6 V7 V8 : BitVec 64}
    {t : State} (hbx : t.gpr .rbx = S) (h12 : t.gpr .r12 = at' S no) (h14 : t.gpr .r14 = BitVec.ofNat 64 z)
    (hbp : t.gpr .r13 = BitVec.ofNat 64 j) (hz : z < 14) (hj4 : j % 4 = 0) (hj : j < 2 ^ 14) (hno : 3808 ≤ no)
    (hno' : no + 2 * j * p.n + 8 * p.n ≤ 2 ^ 16)
    (h6 : t.mem.readW (at' S (Layout.oVar 4 6)) 64 = V6) (h7 : t.mem.readW (at' S (Layout.oVar 4 7)) 64 = V7)
    (h8 : t.mem.readW (at' S (Layout.oVar 4 8)) 64 = V8) (hV6 : V6.toNat < 2 ^ 32)
    (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr) :
    WP isa (levelLanes ⟨p.n, p.len⟩) t fun t' =>
      LanesPost p.n S t t' (no + 2 * j * p.n) V7.toNat V8.toNat (z + 1) (V6.toNat / 2 ^ (z + 1) + j) := by
  refine WP.seq (lanes_init hn hbx h12 h14 hbp hz h6 hw fun s hm hrd hwr hgo h10 hcx h9 hsi h11 => ?_)
  have hx : V6.toNat / 2 ^ (z + 1) + j + 4 < 2 ^ 32 := by
    have : V6.toNat / 2 ^ (z + 1) ≤ V6.toNat / 2 := Nat.div_le_div_left (a := V6.toNat)
      (Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega_using []))) (by decide : 0 < 2)
    omega_using [this, hV6, hj]
  refine WP.mono (lanes_loop hn (V7 := V7) (V8 := V8)
    (by rw [hgo _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hbx])
    h10 (by omega_using [hz]) hcx h9 hj4 hx hsi h11 (by omega_using [hno]) hno' (by rw [hm, h7]) (by rw [hm, h8])
    (by rw [hwr]; exact hw)) fun t' l => ?_
  exact ⟨fun g h1 h2 h3 h4 h5 h6 h7 => by rw [l.gpr g h1 h2 h3 h4 h5 h6 h7, hgo g h2 h3 h4 h5 h6 h7],
    by rw [l.rd, hrd], by rw [l.wr, hwr], l.ty, l.kp, l.z, l.x, fun k hk i hi => by rw [l.msg k hk i hi, hm],
    by rw [← hm]; exact l.frame⟩

/-! ## The outputs -/

/-- What `levelOut` does: the four outputs copied to the nodes `j` to `j + 3`
at `S + no`, `r13` advanced by 4 and compared with the count `P` (`r15`). -/
structure OutPost (n : Nat) (S : Addr) (s s' : State) (no j P : Nat) : Prop where
  gpr : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .r9 → g ≠ .r11 → g ≠ .r13 → s'.gpr g = s.gpr g
  bp : s'.gpr .r13 = BitVec.ofNat 64 (j + 4)
  cf : s'.cf = some (decide (j + 4 < P))
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  out : ∀ k < 4, ∀ i < n, s'.mem (at' S (no + (j + k) * n + i)) = s.mem (at' S (Layout.laneA k + n + 32 + i))
  frame : Frame [⟨at' S (no + j * n), 4 * n⟩] s.mem s'.mem

theorem out_ok {p : Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {S : Addr} {no j P : Nat} {t : State}
    (hbx : t.gpr .rbx = S) (h12 : t.gpr .r12 = at' S no) (hbp : t.gpr .r13 = BitVec.ofNat 64 j)
    (h15 : t.gpr .r15 = BitVec.ofNat 64 P) (hj4 : j % 4 = 0) (hj : j < 2 ^ 16) (hP : P < 2 ^ 64) (hno : 3808 ≤ no)
    (hno' : no + (j + 4) * p.n ≤ 2 ^ 16) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr) :
    WP isa (levelOut ⟨p.n, p.len⟩) t fun t' => OutPost p.n S t t' no j P := by
  have hjn : no + j * p.n + 4 * p.n ≤ 2 ^ 16 := by rw [Nat.add_mul] at hno'; omega_using [hno']
  have hjk : ∀ k, no + (j + k) * p.n = no + j * p.n + p.n * k := fun k => by
    rw [Nat.add_mul, Nat.mul_comm k]; omega_using []
  simp only [levelOut, List.nil_append, List.cons_append, Layout.msgOff]
  refine WP.seq (wp_mov fun s₁ u₁ => mulN_ok hn (by decide) fun s₂ g₂ o₂ m₂ r₂ w₂ => wp_add fun s₃ u₃ =>
    wp_mov fun s₄ u₄ => wp_mov fun s₅ u₅ => WP.block_nil (WP.seq (WP.mono (copyOut_ok hn (S := S) (a := no + j * p.n) (d := 0) rfl
      hj4 (by omega_using [hj]) ?_ ?_ ?_ (by rw [u₅.wr, u₄.wr, u₃.wr, w₂, u₁.wr]; exact hw) (by omega_using [hno])
      hjn) fun u ⟨g, r, w, h9, f, fr⟩ => ?_)))
  · rw [u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), o₂ _ (by decide) (by decide), u₁.other _ (by decide), hbp]
  · rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, o₂ .r12 (by decide) (by decide), u₁.other .r12 (by decide),
      h12, g₂, u₁.gpr, hbp, ← BitVec.ofNat_mul, at', at', Nat.add_comm no, BitVec.ofNat_add (j * p.n) no]
    ac_rfl
  · rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), o₂ _ (by decide) (by decide), u₁.other _ (by decide), hbx]
  -- the next group
  have hm : s₅.mem = t.mem := by rw [u₅.mem, u₄.mem, u₃.mem, m₂, u₁.mem]
  have g' : ∀ x, x ≠ .rax → x ≠ .rcx → x ≠ .rdx → x ≠ .r9 → x ≠ .r11 → u.gpr x = t.gpr x := fun x h1 h2 h3 h4 h5 => by
    rw [g _ h1 h3 h4 h5, u₅.other _ h5, u₄.other _ h4, u₃.other _ h3, o₂ _ h3 h2, u₁.other _ h3]
  refine wp_mov fun v₁ e₁ => wp_cmpr fun v₂ g₂' m₂' r₂' w₂' _ cf₂ => WP.block_nil ?_
  refine ⟨fun x h1 h2 h3 h4 h5 h6 => by rw [g₂', e₁.other _ h6, g' _ h1 h2 h3 h4 h5], by rw [g₂', e₁.gpr, h9], ?_,
    by rw [r₂', e₁.rd, r, u₅.rd, u₄.rd, u₃.rd, r₂, u₁.rd], by rw [w₂', e₁.wr, w, u₅.wr, u₄.wr, u₃.wr, w₂, u₁.wr],
    fun k hk i hi => by rw [m₂', e₁.mem, hjk, ← hm]; exact f k hk i hi, by rw [m₂', e₁.mem, ← hm]; exact fr⟩
  rw [cf₂, e₁.gpr, h9, e₁.other _ (by decide), g' _ (by decide) (by decide) (by decide) (by decide) (by decide), h15,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hj]), Nat.mod_eq_of_lt hP]

/-! ## A lane's message -/

/-- Lane `k` after `levelLanes`: `PK.seed ‖ ADRS ‖` the `2n` bytes from `b + 2nk`. -/
theorem lane_bytes {p : Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {S : Addr} {t t₁ : State}
    {pkSeed a16 : List Byte} {b ty kp z x k : Nat} (hE : Env p t.mem S pkSeed a16) (ha : a16.length = 16)
    (l : LanesPost p.n S t t₁ b ty kp z x) (hk : k < 4) :
    bytesAt t₁.mem (at' S (Layout.laneA k)) (3 * p.n + 32) =
      pkSeed ++ nodeAdrs a16 ty kp z (x + k) ++ bytesAt t.mem (at' S (b + 2 * p.n * k)) (2 * p.n) := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hl : ∀ k, Layout.laneA k = 3296 + 128 * k := fun _ => rfl
  have hpk : pkSeed.length = p.n := by rw [← hE.seedA k hk]; simp [bytesAt]
  have hkeep : ∀ i < p.n + 16, t₁.mem (at' S (Layout.laneA k + i)) = t.mem (at' S (Layout.laneA k + i)) :=
    fun i hi => by
      have e := l.frame.bytes (R := ⟨at' S (Layout.laneA k + i), 1⟩) (fun r hr => by
          simp only [List.mem_map, List.mem_range] at hr
          obtain ⟨k', hk', rfl⟩ := hr
          refine disj_scr S ?_ (by rw [hl]; omega_using [hk, hi, hn32]) (by rw [hl]; omega_using [hk', hn32])
          rw [hl, hl]
          rcases Nat.lt_trichotomy k k' with h | h | h
          · exact .inl (by omega_using [h, hi, hn32])
          · exact .inl (by omega_using [h, hi])
          · exact .inr (by omega_using [h, hn32]))
        (by show 1 ≤ 2 ^ 64; decide) (show 0 < 1 by decide)
      simpa using e
  have ad : ∀ i c, Layout.laneA k + i = c → at' S (Layout.laneA k) + BitVec.ofNat 64 i = at' S c := fun i c h => by
    rw [add_add, h]
  refine bytesAt_eq (by simp only [List.length_append, hpk, length_nodeAdrs ha, bytesAt, List.length_map,
    List.length_range]; omega_using []) fun i hi => ?_
  rw [Proof.SlhDsa.getD_append, Proof.SlhDsa.getD_append]
  simp only [List.length_append, hpk, length_nodeAdrs ha]
  by_cases h1 : i < p.n
  · rw [ite_eq_left (by omega_using [h1]), ite_eq_left h1, ← hE.seedA k hk, getD_bytesAt _ _ h1, ad i _ rfl,
      hkeep i (by omega_using [h1]), at']
  rw [ite_eq_right h1]
  by_cases h2 : i < p.n + 32
  · rw [ite_eq_left h2, getD_nodeAdrs ha _ _ _ _ _ (by omega_using [h2])]
    by_cases h3 : i - p.n < 16
    · rw [ite_eq_left h3, ← hE.adrsA k hk, getD_bytesAt _ _ h3, ad i _ rfl, hkeep i (by omega_using [h3]), add_add,
        show Layout.laneA k + p.n + (i - p.n) = Layout.laneA k + i by omega_using [h1]]
    rw [ite_eq_right h3]
    by_cases h4 : i - p.n < 20
    · rw [ite_eq_left h4, ad i (Layout.laneA k + p.n + 16 + (i - p.n - 16)) (by omega_using [h1, h3]),
        l.ty k hk _ (by omega_using [h3, h4])]
    rw [ite_eq_right h4]
    by_cases h5 : i - p.n < 24
    · rw [ite_eq_left h5, ad i (Layout.laneA k + p.n + 20 + (i - p.n - 20)) (by omega_using [h1, h4]),
        l.kp k hk _ (by omega_using [h4, h5])]
    rw [ite_eq_right h5]
    by_cases h6 : i - p.n < 28
    · rw [ite_eq_left h6, ad i (Layout.laneA k + p.n + 24 + (i - p.n - 24)) (by omega_using [h1, h5]),
        l.z k hk _ (by omega_using [h5, h6])]
    rw [ite_eq_right h6, ad i (Layout.laneA k + p.n + 28 + (i - p.n - 28)) (by omega_using [h1, h6]),
      l.x k hk _ (by omega_using [h6, h2])]
  · rw [ite_eq_right h2, getD_bytesAt _ _ (by omega_using [hi, h2]), ad i (Layout.laneA k + p.n + 32 + (i - (p.n + 32)))
      (by omega_using [h1, h2]), l.msg k hk _ (by omega_using [hi, h2]), add_add]

end VG.Proof.SlhDsa.X86_64.Levels
