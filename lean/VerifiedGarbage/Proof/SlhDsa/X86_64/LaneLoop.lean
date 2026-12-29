module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsBase
public import VerifiedGarbage.Proof.SlhDsa.X86_64.Contracts
import VerifiedGarbage.Proof.SlhDsa.X86_64.CountLoop
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

-- separate module: shared by the proofs of `wotsLeaves4`, `levels` and `forsSign`, which build in parallel.

/-!
# SLH-DSA on x86-64: loops over the four lanes

`Wots.laneLoop` from an invariant of the lanes done (`laneLoop_ok`), and that
such code keeps MXCSR; the loop that copies the lanes' outputs (`copyOut_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64

open VG VG.X86_64
open VG.Impl.SlhDsa.X86_64
open VG.Proof.Sha3.X86_64 (Upd WP.cons wp_mov wp_addi)

/-- `and d, imm32`, with ZF. -/
theorem wp_andiz {d : Reg} {v : BitVec 32} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', Upd s s' d (s.gpr d &&& v.signExtend 64) → s'.zf = some ((s.gpr d &&& v.signExtend 64) == 0) →
      WP isa (.block is) s' Q) :
    WP isa (.block (.alu .and d (.imm v) :: is)) s Q :=
  WP.cons rfl (k _ (Upd.flags _ _ _ _ _ _) rfl)

/-- `and` with 3 is zero for a multiple of 4. -/
theorem and3_zf {x : Nat} (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x &&& BitVec.signExtend 64 (3 : BitVec 32) == 0) = decide (x % 4 = 0) := by
  have h4 : x % 4 < 2 ^ 64 := by omega_using []
  have e : BitVec.ofNat 64 x &&& BitVec.signExtend 64 (3 : BitVec 32) = BitVec.ofNat 64 (x % 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [show BitVec.signExtend 64 (3 : BitVec 32) = BitVec.ofNat 64 3 from by decide, BitVec.toNat_and,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt h4]
    exact Nat.and_two_pow_sub_one_eq_mod x 2
  rw [e]
  by_cases h : x % 4 = 0
  · rw [h]; rfl
  · rw [decide_eq_false h]
    refine beq_eq_false_iff_ne.mpr fun c => h ?_
    have := congrArg BitVec.toNat c
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4] at this

theorem sx1 : BitVec.signExtend 64 (1 : BitVec 32) = BitVec.ofNat 64 1 := by decide

/-- The loop over the four lanes (`Wots.laneLoop`), `r9` from the multiple `j` of 4, from an
invariant `I` of the lanes done that says nothing of `rax`, `r9` and the flags. -/
theorem laneLoop_ok {c : List Instr} {I : Nat → State → Prop} {j : Nat} (h4 : j % 4 = 0) (hj : j + 4 < 2 ^ 32)
    {s : State} (h0 : I 0 s) (h9 : s.gpr .r9 = BitVec.ofNat 64 j)
    (hI : ∀ k t t', I k t → t'.mem = t.mem → t'.rd = t.rd → t'.wr = t.wr →
      (∀ g, g ≠ .rax → g ≠ .r9 → t'.gpr g = t.gpr g) → I k t')
    (hc : ∀ k < 4, ∀ t, I k t → t.gpr .r9 = BitVec.ofNat 64 (j + k) →
      WP isa (.block c) t fun t' => I (k + 1) t' ∧ t'.gpr .r9 = BitVec.ofNat 64 (j + k)) :
    WP isa (Wots.laneLoop c) s fun t => I 4 t ∧ t.gpr .r9 = BitVec.ofNat 64 (j + 4) := by
  refine count_wp (I := fun k t => I k t ∧ t.gpr .r9 = BitVec.ofNat 64 (j + k)) (N := 4)
    (fun k hk t ⟨ht, h9⟩ => ?_) (by decide) ⟨h0, h9⟩
  refine WP.block_append (WP.mono (hc k hk t ht h9) fun t₁ ⟨h₁, h9₁⟩ => ?_)
  refine wp_addi fun t₂ u₂ => wp_mov fun t₃ u₃ => wp_andiz fun t₄ u₄ z => WP.block_nil ⟨⟨hI _ t₁ t₄ h₁
    (by rw [u₄.mem, u₃.mem, u₂.mem]) (by rw [u₄.rd, u₃.rd, u₂.rd]) (by rw [u₄.wr, u₃.wr, u₂.wr])
    fun g a b => by rw [u₄.other g a, u₃.other g a, u₂.other g b], ?_⟩, ?_⟩
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, h9₁, sx1, ← BitVec.ofNat_add]; rfl
  · rw [z, u₃.gpr, u₂.gpr, h9₁, sx1, ← BitVec.ofNat_add, and3_zf (by omega_using [hj, hk])]
    exact congrArg some (decide_eq_decide.mpr ⟨fun h => by omega_using [h, h4, hk], fun h => by omega_using [h, h4]⟩)

/-- Code that never loads MXCSR keeps it. -/
theorem wp_mxP {c : Prog isa} (h : c.allInstrs (fun i => !loadsMxcsr i) = true) {s : State} {Q : State → Prop}
    (hw : WP isa c s fun t => t.mxcsr = s.mxcsr → Q t) : WP isa c s Q :=
  WP.mono_mx h hw fun _ h₁ h₂ => h₁ h₂

theorem nm_laneLoop {c : List Instr} (h : c.all (fun i => !loadsMxcsr i) = true) :
    (Wots.laneLoop c).allInstrs (fun i => !loadsMxcsr i) = true := by
  simp only [Code.allInstrs_eq, Wots.laneLoop, instrs, List.all_append, h]; rfl

/-- `r` to the next lane of `A`. -/
theorem nextA_at {S : Addr} {k : Nat} :
    at' S (128 * k) + BitVec.signExtend 64 (BitVec.ofNat 32 Layout.strideA) = at' S (128 * (k + 1)) := by
  rw [show BitVec.signExtend 64 (BitVec.ofNat 32 Layout.strideA) = BitVec.ofNat 64 128 from by decide, at', at',
    Levels.add_add, Nat.mul_succ]

/-- A byte of `scratch` outside the one region a frame changes. -/
theorem Levels.frame_byte {S : Addr} {o l q : Nat} {m m' : Mem} (hf : Frame [⟨at' S o, l⟩] m m')
    (hq : q < o ∨ o + l ≤ q) (h₁ : o + l ≤ 2 ^ 16) (h₂ : q < 2 ^ 16) : m' (at' S q) = m (at' S q) := by
  have e := hf.bytes (R := ⟨at' S q, 1⟩) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint S (by omega_using [hq]) (by omega_using [h₂]) (by omega_using [h₁]))
    (by show 1 ≤ 2 ^ 64; decide) (show 0 < 1 by decide)
  simpa using e

/-- The loop that copies the four lanes' outputs, `n` bytes each, to `S + o` (`o = a + d`, `S + a` in `rdx`). -/
theorem copyOut_ok {n : Nat} (hn : n = 16 ∨ n = 24 ∨ n = 32) {S : Addr} {a d o j : Nat} (e : a + d = o) (h4 : j % 4 = 0)
    (hj : j + 4 < 2 ^ 32) {t : State} (h9 : t.gpr .r9 = BitVec.ofNat 64 j) (hdx : t.gpr .rdx = at' S a)
    (h11 : t.gpr .r11 = S) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr) (ho : 3808 ≤ o) (ho' : o + 4 * n ≤ 2 ^ 16) :
    WP isa (Wots.laneLoop (copyWords .rdx d .r11 (Layout.laneA 0 + (n + 32)) (n / 8) ++
        ([.alu .add .rdx (.imm (BitVec.ofNat 32 n)), Wots.nextA .r11] : List Instr))) t fun t' =>
      (∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .r9 → g ≠ .r11 → t'.gpr g = t.gpr g) ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧
      t'.gpr .r9 = BitVec.ofNat 64 (j + 4) ∧
      (∀ k < 4, ∀ i < n, t'.mem (at' S (o + n * k + i)) = t.mem (at' S (Layout.laneA k + n + 32 + i))) ∧
      Frame [⟨at' S o, 4 * n⟩] t.mem t'.mem := by
  have hn32 : n ≤ 32 := by omega_using [hn]
  have h8 : 8 * (n / 8) = n := by omega_using [hn]
  have hl : ∀ k, Layout.laneA k = 3296 + 128 * k := fun _ => rfl
  let I : Nat → State → Prop := fun k u =>
    (∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .r9 → g ≠ .r11 → u.gpr g = t.gpr g) ∧ u.rd = t.rd ∧ u.wr = t.wr ∧
    u.gpr .rdx = at' S (a + n * k) ∧ u.gpr .r11 = at' S (128 * k) ∧
    (∀ k' < k, ∀ i < n, u.mem (at' S (o + n * k' + i)) = t.mem (at' S (Layout.laneA k' + n + 32 + i))) ∧
    Frame [⟨at' S o, 4 * n⟩] t.mem u.mem
  refine WP.mono (laneLoop_ok (I := I) h4 hj ⟨fun _ _ _ _ _ => rfl, rfl, rfl, hdx, by rw [h11]; exact (BitVec.add_zero S).symm,
      fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩ h9
    (fun k v v' ⟨g, r, w, dx, r11, f, fr⟩ m' r' w' g' => ⟨fun x h1 h2 h3 h4 => by rw [g' _ h1 h3, g _ h1 h2 h3 h4],
      by rw [r', r], by rw [w', w], by rw [g' _ (by decide) (by decide), dx], by rw [g' _ (by decide) (by decide), r11],
      by rw [m']; exact f, by rw [m']; exact fr⟩)
    fun k hk u ⟨g, r, w, dx, r11, f, fr⟩ h9 => ?_) fun u ⟨⟨g, r, w, _, _, f, fr⟩, h9⟩ => ⟨g, r, w, h9, f, fr⟩
  have hd : n * k + n ≤ 4 * n := by
    have := Nat.mul_le_mul_left n (show k ≤ 3 by omega_using [hk]); omega_using [this]
  have eo : a + n * k + d = o + n * k := by omega_using [e]
  refine WP.block_append (WP.mono (Levels.copy_ok (a := a + n * k) (b := 128 * k) (d₁ := Layout.laneA 0 + (n + 32))
    (d₂ := d) (by decide) (by decide) _ u dx r11 (by rw [w]; exact hw) (by rw [hl]; omega_using [h8, hn32, hk])
    (by omega_using [h8, hd, ho', eo]) (.inl (by rw [hl]; omega_using [h8, hn32, hk, ho, eo])))
    fun v ⟨g', r', w', c', f'⟩ => ?_)
  rw [h8, eo] at c' f'
  refine wp_addi fun v₁ e₁ => wp_addi fun v₂ e₂ => WP.block_nil ⟨⟨fun x h1 h2 h3 h4 => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [e₂.other _ h4, e₁.other _ h2, g' _ h1, g _ h1 h2 h3 h4]
  · rw [e₂.rd, e₁.rd, r', r]
  · rw [e₂.wr, e₁.wr, w', w]
  · rw [e₂.other _ (by decide), e₁.gpr, g' _ (by decide), dx, Levels.sx_ofNat (by omega_using [hn32]), Levels.add_add,
      Nat.mul_succ, Nat.add_assoc a]
  · rw [e₂.gpr, e₁.other _ (by decide), g' _ (by decide), r11, nextA_at]
  · intro k' hk' i hi
    rw [e₂.mem, e₁.mem]
    by_cases e : k' = k
    · subst e
      refine (c' i hi).trans ?_
      rw [show 128 * k' + (Layout.laneA 0 + (n + 32)) + i = Layout.laneA k' + n + 32 + i by rw [hl, hl]; omega_using []]
      exact Levels.frame_byte fr (.inl (by rw [hl]; omega_using [hk, hi, hn32, ho])) ho'
        (by rw [hl]; omega_using [hk, hi, hn32])
    · have h' := Nat.mul_le_mul_left n (show k' + 1 ≤ k by omega_using [hk', e])
      rw [Nat.mul_succ] at h'
      rw [Levels.frame_byte f' (.inl (by omega_using [h', hi])) (by omega_using [hd, ho'])
        (by omega_using [h', hi, hd, ho']), f k' (by omega_using [hk', e]) i hi]
  · rw [e₂.mem, e₁.mem]
    exact fr.trans (f'.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.sub S (by omega_using []) (by omega_using [hd])⟩)
  · rw [e₂.other _ (by decide), e₁.other _ (by decide), g' _ (by decide), h9]

end VG.Proof.SlhDsa.X86_64
