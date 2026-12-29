module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsBase
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# SLH-DSA on x86-64: zeroing a buffer

What `zeroLoop` does (`zeroLoop_ok`): the words are zero, and nothing else
changes but `rcx`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Levels

open VG VG.X86_64
open VG.Impl.SlhDsa.X86_64 (zeroLoop)
open VG.Proof.Sha3.X86_64 (Upd WP.cons wp_mov32i)

/-- `sub r64, imm`, with ZF. -/
theorem wp_subz {is : List Instr} {s : State} {Q : State → Prop} {d : Reg} {v : BitVec 32}
    (k : ∀ s', Upd s s' d (s.gpr d - v.signExtend 64) → s'.zf = some (s.gpr d - v.signExtend 64 == 0) →
      WP isa (.block is) s' Q) :
    WP isa (.block (.alu .sub d (.imm v) :: is)) s Q :=
  WP.cons rfl (k _ (Upd.flags _ _ _ _ _ _) rfl)

/-- `mov [m], r64`, which keeps ZF. -/
theorem wp_storez {is : List Instr} {s : State} {Q : State → Prop} {m : MemOp} {r : Reg} {a : Addr}
    (ha : s.ea m = a) (hout : InRegions s.wr a 8)
    (k : ∀ s', s'.gpr = s.gpr → s'.mem = s.mem.writeW a (s.gpr r) → s'.rd = s.rd → s'.wr = s.wr →
      s'.zf = s.zf → WP isa (.block is) s' Q) :
    WP isa (.block (.store m r :: is)) s Q := by
  refine WP.cons (s' := { s with mem := s.mem.writeW a (s.gpr r) }) ?_ (k _ rfl rfl rfl rfl rfl)
  simp [reduceExec, State.store64, ha, hout]

theorem zeroLoop_nm (b : Reg) (w : Nat) : (zeroLoop b w).allInstrs (fun i => !loadsMxcsr i) = true := by
  simp [zeroLoop, Code.allInstrs_eq, instrs, loadsMxcsr]

theorem zeroLoop_nosp {b : Reg} (w : Nat) : NoSp (zeroLoop b w) := fun i hi => by
  simp only [zeroLoop, instrs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl <;> rfl

theorem zeroLoop_depth (b : Reg) (w : Nat) : (zeroLoop b w).depth = 0 := by simp [zeroLoop, Code.depth]

/-- `zeroLoop` on `w` words of the writable buffer `⟨G, X⟩`, `d` bytes into it. -/
theorem zeroLoop_ok {b : Reg} (hb : b ≠ .rcx) {G A : Addr} {X d w : Nat} {s : State} (hA : A = G + BitVec.ofNat 64 d)
    (hba : s.gpr b = A) (hax : s.gpr .rax = 0) (hw0 : 0 < w) (hw : 8 * w < 2 ^ 31) (hwr : (⟨G, X⟩ : Region) ∈ s.wr)
    (hX : d + 8 * w ≤ X) (hf : G.toNat + X ≤ 2 ^ 64) :
    WP isa (zeroLoop b w) s fun t => (∀ g, g ≠ .rcx → t.gpr g = s.gpr g) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      t.mxcsr = s.mxcsr ∧ (∀ i < 8 * w, t.mem (A + BitVec.ofNat 64 i) = 0) ∧ Frame [⟨A, 8 * w⟩] s.mem t.mem := by
  refine WP.mono_mx (zeroLoop_nm b w) (Q := fun t => t.mxcsr = s.mxcsr → _) ?_ fun _ h hm => h hm
  unfold zeroLoop
  refine WP.seq (wp_mov32i fun u₀ e₀ => WP.block_nil ?_)
  let Inv : Nat → State → Prop := fun j t => 0 < j ∧ j ≤ w ∧ t.gpr .rcx = BitVec.ofNat 64 (8 * j) ∧
    (∀ g, g ≠ .rcx → t.gpr g = s.gpr g) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
    (∀ i, 8 * j ≤ i → i < 8 * w → t.mem (A + BitVec.ofNat 64 i) = 0) ∧ Frame [⟨A, 8 * w⟩] s.mem t.mem
  refine WP.loop (M := isa) Inv (fun j t hI => ?_) w u₀ ⟨hw0, Nat.le_refl _, ?_, e₀.other, e₀.rd, e₀.wr,
    fun i h₁ h₂ => absurd h₂ (by omega_using [h₁]), by rw [e₀.mem]; exact Frame.refl _ _⟩
  rotate_left
  · rw [e₀.gpr]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega_using [hw]
  obtain ⟨hj0, hjw, hcx, hg, hrd, hwr', hz, hfr⟩ := hI
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega_using [hj0]⟩
  have e8 : BitVec.ofNat 64 (8 * (k + 1)) - BitVec.signExtend 64 (8 : BitVec 32) = BitVec.ofNat 64 (8 * k) := by
    rw [show BitVec.signExtend 64 (8 : BitVec 32) = BitVec.ofNat 64 8 by decide, show 8 * (k + 1) = 8 * k + 8 by
      omega_using [], ← BitVec.ofNat_add_ofNat]
    exact BitVec.add_sub_cancel _ _
  refine wp_subz fun u₁ e₁ z₁ => ?_
  rw [hcx, e8] at z₁
  have hcx₁ : u₁.gpr .rcx = BitVec.ofNat 64 (8 * k) := by rw [e₁.gpr, hcx, e8]
  refine wp_storez (a := A + BitVec.ofNat 64 (8 * k)) ?_ ?_ fun u₂ g₂ m₂ r₂ w₂ z₂ => WP.block_nil ?_
  · simp only [State.ea]
    rw [hcx₁, e₁.other _ hb, hg _ hb, hba]
    simp
  · rw [e₁.wr, hwr']
    exact ⟨_, hwr, by rw [hA, add_add]; exact Offset.contains_base G (by omega_using [hX, hjw]) (by omega_using [hX, hjw, hf])⟩
  have hA64 : 8 * w ≤ 2 ^ 64 := by omega_using [hw]
  have hax₁ : u₁.gpr .rax = 0 := by rw [e₁.other _ (by decide), hg _ (by decide), hax]
  have hg₂ : ∀ g, g ≠ .rcx → u₂.gpr g = s.gpr g := fun g h => by rw [g₂, e₁.other _ h, hg _ h]
  have hz₂ : ∀ i, 8 * k ≤ i → i < 8 * w → u₂.mem (A + BitVec.ofNat 64 i) = 0 := fun i h₁ h₂ => by
    rw [m₂, byte_write8' _ _ (by omega_using [hjw, hw]) (by omega_using [h₂, hw]), hax₁]
    split
    · simp
    · rename_i h; rw [e₁.mem]; exact hz i (by omega_using [h, h₁]) h₂
  have hf₂ : Frame [⟨A, 8 * w⟩] s.mem u₂.mem := by
    rw [m₂, e₁.mem]
    exact hfr.writeW (List.mem_singleton_self _) _ (Offset.contains_base A (by omega_using [hjw]) (by omega_using [hjw, hw]))
  have hzf : u₂.zf = some (decide (k = 0)) := by
    rw [z₂, z₁]; congr 1
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hjw, hw])] at this
      simp at this; omega_using [this]
    · rintro rfl; rfl
  by_cases hk : k = 0
  · subst hk
    exact .inl ⟨by show u₂.zf.map (!·) = _; rw [hzf]; rfl, fun hm => ⟨hg₂, by rw [r₂, e₁.rd, hrd], by rw [w₂, e₁.wr, hwr'],
      hm, fun i hi => hz₂ i (by omega_using []) hi, hf₂⟩⟩
  · exact .inr ⟨by show u₂.zf.map (!·) = _; rw [hzf]; simp [hk], k, by omega_using [], by omega_using [hk], by omega_using [hjw],
      by rw [g₂, hcx₁], hg₂, by rw [r₂, e₁.rd, hrd], by rw [w₂, e₁.wr, hwr'], hz₂, hf₂⟩

end VG.Proof.SlhDsa.X86_64.Levels
