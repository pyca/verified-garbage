module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4AvxCorrect
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Thash4Base
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Steps
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsBase
import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyChainsSha2Group
import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsBlocks
import VerifiedGarbage.Proof.SlhDsa.X86_64.ZeroLoop

-- separate module: it builds in parallel with the constant-time checks (`Thash4BaseCT`).

/-!
# SLH-DSA on x86-64: the baseline `thash4`, correctness

`Thash4Base.thash4 n` from a state satisfying `Thash4Pre shakeFam n 8` ends with
each output `SHAKE256` of its message and the callee-saved registers kept
(`correct`). A pass of its loop does a lane (`lane_ok`): from the start of
the pass, only the state, the permutation's working space and the stack below
the stack pointer change (`Keeps`) until the output is written. After `w`
words the state is that of the message's first `8 w` bytes (`Abs`,
`word_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Thash4Base

open VG VG.X86_64 VG.X86_64.Steps
open VG.Impl.SlhDsa.X86_64.Thash4Base
open VG.Impl.Sha3.X86_64 (at_)
open VG.Proof.Sha3.X86_64.X4 (KState)
open VG.Proof.Sha3 (byteOf byteOf_stateAt xorAt byteOf_xorAt ext_bytes Rep rep_nil)
open VG.Spec.Sha3 (stateAt keccakF bytesAt)
open VG.Proof.SlhDsa (finalState)
open VG.Proof.SlhDsa.X86_64 (shakeFam Thash4Pre msg outAt thash4Changes workLen ea_at' sx_ofNat add_ofNat)
open VG.Proof.SlhDsa.X86_64.Thash4Avx

variable {n : Nat} {σ : State}

/-! ## The state -/

/-- Word `i` of the state at `p` XORed with a word of the bytes `bs`. -/
theorem stateAt_xorWord (m : Mem) (p : Addr) {i : Nat} (hi : i < 25) {x : BitVec 64} {bs : List Byte} (hbs : bs.length = 8)
    (hx : ∀ d < 8, x.extractLsb' (8 * d) 8 = bs.getD d 0) :
    stateAt (m.writeW (p + BitVec.ofNat 64 (8 * i)) (x ^^^ m.readW (p + BitVec.ofNat 64 (8 * i)) 64)) p =
      xorAt (stateAt m p) (8 * i) bs := by
  refine ext_bytes fun q hq => ?_
  rw [byteOf_xorAt _ _ _ hq, byteOf_stateAt _ _ hq, byteOf_stateAt _ _ hq, hbs]
  by_cases h : 8 * i ≤ q ∧ q < 8 * i + 8
  · rw [ite_eq_left h, show p + BitVec.ofNat 64 q = p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 (q - 8 * i) by
        rw [add_ofNat, show 8 * i + (q - 8 * i) = q by omega],
      writeW_byte _ _ _ (by omega) (by decide), BitVec.extractLsb'_xor, byte_readW _ _ (by omega), hx _ (by omega),
      BitVec.xor_comm]
  · rw [ite_eq_right h, writeW_byte_off _ _ _ _ (by
      rw [Offset.sub_toNat' _ (by omega) (by omega)]; split <;> omega)]

/-! ## Facts through the code -/

/-- What holds between the lanes. -/
structure Base (n : Nat) (σ : State) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  di : s.gpr .rdi = W σ
  si : s.gpr .rsi = W σ + BitVec.ofNat 64 oKs
  r13 : s.gpr .r13 = σ.gpr .rsi
  r14 : s.gpr .r14 = σ.gpr .rdx
  sp : s.gpr .rsp = σ.gpr .rsp
  bp : s.gpr .rbp = σ.gpr .rbp
  saved : ∀ i < 5, s.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = σ.gpr (saved.getD i .rbx)
  frame : Frame (thash4Changes n 8 σ) σ.mem s.mem

/-- The messages from lane `d` on are as on entry. -/
def LanesFrom (σ : State) (d : Nat) (s : State) : Prop :=
  ∀ k, d ≤ k → k < 4 → ∀ j < L σ, s.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j)

/-- The outputs before `d` are written. -/
def Done (n : Nat) (σ : State) (d : Nat) (s : State) : Prop :=
  ∀ k < d, bytesAt s.mem (outAt σ k) n = Spec.Sha3.shake256 (msg σ k) n

/-- What a lane changes before its output. -/
abbrev laneW (σ : State) : List Region := [⟨W σ, 712⟩, below (σ.gpr .rsp) 8]

/-- From the start of a lane's pass, `s₀`, to its output. -/
structure Keeps (σ s₀ s : State) : Prop where
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  gpr : ∀ r ∈ ([.rdi, .rsi, .rsp, .rbp, .rbx, .r12, .r13, .r14] : List Reg), s.gpr r = s₀.gpr r
  frame : Frame (laneW σ) s₀.mem s.mem

theorem laneW_changes : ∀ r ∈ laneW σ, ∃ r' ∈ thash4Changes n 8 σ, Region.Sub r r' := fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨⟨W σ, 1600⟩, by simp [thash4Changes], sub_pre _ (by decide)⟩
  · exact ⟨_, by simp [thash4Changes], fun _ h => h⟩

/-- The lanes do not meet what a lane's pass changes before its output. -/
theorem lanes_laneW (hp : Thash4Pre shakeFam n 8 σ) : ∀ r ∈ laneW σ, Region.Disjoint (lanesR σ) r := fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hp.lanes_work.sub_right (sub_pre _ (by decide))
  · exact hp.stk_lanes.symm

theorem lane_contains (hp : Thash4Pre shakeFam n 8 σ) {k j w : Nat} (hk : k < 4) (hj : j + w ≤ str σ) (hw : 0 < w) :
    (lanesR σ).Contains (laneP σ k + BitVec.ofNat 64 j) w := by
  have h := kstr_le (σ := σ) hk
  have := str_lt hp
  rw [laneP_off]
  exact Offset.contains_base _ (by omega) (by omega)

theorem saved_frame {m m' : Mem} {rs : List Region} (h : Frame rs m m')
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨W σ + BitVec.ofNat 64 oSave, 40⟩ r) {i : Nat} (hi : i < 5) :
    m'.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = m.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 :=
  readW_frame h fun r hr => (hd r hr).sub_left (by rw [← add_ofNat]; exact sub_off _ (by omega))

theorem saved_laneW (hp : Thash4Pre shakeFam n 8 σ) : ∀ r ∈ laneW σ, Region.Disjoint ⟨W σ + BitVec.ofNat 64 oSave, 40⟩ r :=
  fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact disj_base _ (by decide) (by decide)
    · exact (hp.stk_work.sub_right (sub_off _ (by decide))).symm

/-- Lane `j` does not meet the output of another. -/
theorem lane_out_disj (hp : Thash4Pre shakeFam n 8 σ) {k j : Nat} (hk : k < 4) (hj : j < 4) (hne : k ≠ j) :
    Region.Disjoint ⟨outAt σ k, n⟩ ⟨laneP σ j, str σ⟩ := by
  have hoff : n + 32 + n ≤ str σ := hp.out_fit
  have h₁ := kstr_le (σ := σ) hk
  have h₂ := kstr_le (σ := σ) hj
  have hs := str_lt hp
  rw [outAt_eq hp.out_eq]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := Nat.mul_le_mul_right (str σ) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    exact Offset.disjoint _ (.inl (by omega)) (by omega) (by omega)
  · have := Nat.mul_le_mul_right (str σ) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    exact Offset.disjoint _ (.inr (by omega)) (by omega) (by omega)

/-! ## The permutation -/

theorem permute_ok (hp : Thash4Pre shakeFam n 8 σ) {s₀ s : State} (b : Base n σ s₀) (h : Keeps σ s₀ s) {Q : State → Prop}
    (hQ : ∀ t, Keeps σ s₀ t → t.gpr .r15 = s.gpr .r15 → stateAt t.mem (W σ) = keccakF (stateAt s.mem (W σ)) → Q t) :
    WP isa permute s Q := by
  have hdi : s.gpr .rdi = W σ := by rw [h.gpr _ (by decide), b.di]
  have hsi : s.gpr .rsi = W σ + BitVec.ofNat 64 oKs := by rw [h.gpr _ (by decide), b.si]
  have hsp : s.gpr .rsp = σ.gpr .rsp := by rw [h.gpr _ (by decide), b.sp]
  have o : oKs = 200 := rfl
  refine Proof.Sha3.X86_64.call_ok .scalar hdi hsi (disj_base _ (by decide) (by decide)).symm
    (by rw [hsp]; exact hp.stk_work.sub_right (sub_pre _ (by decide)))
    (by rw [hsp]; exact hp.stk_work.sub_right (sub_off _ (by decide))) ?_ fun t r w c f e di si => ?_
  · rw [h.wr, b.wr, hp.wr]
    refine Covers.of_sub fun r hr => ⟨⟨W σ, workLen⟩, by simp, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨0, by simp, by simp [workLen]⟩
    · exact ⟨oKs, rfl, by simp [workLen, o]⟩
  · refine hQ t ⟨by rw [r, h.rd], by rw [w, h.wr], fun r hr => ?_, h.frame.trans (f.sub fun r hr => ?_)⟩ (c _ (by decide)) e
    · rw [← h.gpr r hr]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [di, hdi]
      · rw [si, hsi]
      all_goals exact c _ (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨_, .head _, sub_pre _ (by decide)⟩
      · exact ⟨_, .head _, sub_off _ (by decide)⟩
      · exact ⟨_, .tail _ (.head _), by rw [hsp]; exact fun _ h => h⟩

/-! ## The message -/

/-- After `w` words of message `k`. -/
structure Abs (σ s₀ : State) (k w : Nat) (s : State) : Prop where
  keeps : Keeps σ s₀ s
  pos : s.gpr .r15 = BitVec.ofNat 64 (8 * w)
  cx : s.gpr .rcx = BitVec.ofNat 64 (8 * (w % 17))
  st : stateAt s.mem (W σ) = Rep 136 ((msg σ k).take (8 * w))

theorem ea_blockAt {s : State} {r : Nat} (hd : s.gpr .rdi = W σ) (hc : s.gpr .rcx = BitVec.ofNat 64 (8 * r)) :
    s.ea blockAt = W σ + BitVec.ofNat 64 (8 * r) := by
  simp [State.ea, blockAt, hd, hc]

theorem Keeps.write {s₀ s t : State} (h : Keeps σ s₀ s) (hg : ∀ r ∈ ([.rdi, .rsi, .rsp, .rbp, .rbx, .r12, .r13, .r14] : List Reg),
    t.gpr r = s.gpr r) (hr : t.rd = s.rd) (hw : t.wr = s.wr) {o : Nat} (ho : o + 8 ≤ 712) {v : BitVec 64}
    (hm : t.mem = s.mem.writeW (W σ + BitVec.ofNat 64 o) v) : Keeps σ s₀ t :=
  ⟨by rw [hr, h.rd], by rw [hw, h.wr], fun r m => by rw [hg r m, h.gpr r m], by
    rw [hm]; exact h.frame.writeW (.head _) _ (Offset.contains_base _ (by omega) (by omega))⟩

theorem Keeps.upd {s₀ s t : State} (h : Keeps σ s₀ s) (hg : ∀ r ∈ ([.rdi, .rsi, .rsp, .rbp, .rbx, .r12, .r13, .r14] : List Reg),
    t.gpr r = s.gpr r) (hr : t.rd = s.rd) (hw : t.wr = s.wr) (hm : t.mem = s.mem) : Keeps σ s₀ t :=
  ⟨by rw [hr, h.rd], by rw [hw, h.wr], fun r m => by rw [hg r m, h.gpr r m], by rw [hm]; exact h.frame⟩

theorem word_ok (hp : Thash4Pre shakeFam n 8 σ) {s₀ : State} (b : Base n σ s₀) {k : Nat} (hk : k < 4)
    (h12 : s₀.gpr .r12 = laneP σ k) (hl : LanesFrom σ k s₀) {w : Nat} (hw : w < nw σ) {s : State} (h : Abs σ s₀ k w s) :
    WP isa word s fun t => Abs σ s₀ k (w + 1) t ∧ t.zf = some (decide (w + 1 = nw σ)) := by
  have hL := len_eq hp
  have hle : L σ ≤ str σ := hp.len_le
  have hlt : L σ < 2 ^ 64 := (σ.gpr .rdx).isLt
  have hr : w % 17 < 17 := Nat.mod_lt _ (by decide)
  have hdi : s.gpr .rdi = W σ := by rw [h.keeps.gpr _ (by decide), b.di]
  have hwr : s.wr = σ.wr := by rw [h.keeps.wr, b.wr]
  refine WP.seq (wp_movm (a := laneP σ k + BitVec.ofNat 64 (8 * w)) (by
    simp [State.ea, h.keeps.gpr _ (by decide : Reg.r12 ∈ _), h12, h.pos]) (rd_lane hp hwr hk (by omega)) fun s₁ u₁ => ?_)
  refine Proof.Sha3.X86_64.wp_xorm (a := W σ + BitVec.ofNat 64 (8 * (w % 17)))
    (ea_blockAt (by rw [u₁.other _ (by decide), hdi]) (by rw [u₁.other _ (by decide), h.cx]))
    (by rw [u₁.rd, u₁.wr]; exact rw_work hp hwr (by simp only [workLen]; omega)) fun s₂ u₂ => ?_
  refine wp_store (a := W σ + BitVec.ofNat 64 (8 * (w % 17)))
    (ea_blockAt (by rw [u₂.other _ (by decide), u₁.other _ (by decide), hdi])
      (by rw [u₂.other _ (by decide), u₁.other _ (by decide), h.cx]))
    (by rw [u₂.wr, u₁.wr]; exact wr_work hp hwr (by simp only [workLen]; omega)) fun s₃ u₃ => ?_
  refine wp_addi fun s₄ u₄ => wp_addi fun s₅ u₅ => wp_cmpi fun s₆ g₆ m₆ r₆ w₆ z₆ => WP.block_nil ?_
  have hm : s₆.mem = s.mem.writeW (W σ + BitVec.ofNat 64 (8 * (w % 17)))
      (s.mem.readW (laneP σ k + BitVec.ofNat 64 (8 * w)) 64 ^^^ s.mem.readW (W σ + BitVec.ofNat 64 (8 * (w % 17))) 64) := by
    rw [m₆, u₅.mem, u₄.mem, u₃.mem, u₂.gpr, u₁.gpr, u₂.mem, u₁.mem]
  have g : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r15 → s₆.gpr r = s.gpr r := fun r h₁ h₂ h₃ => by
    rw [g₆, u₅.other _ h₂, u₄.other _ h₃, u₃.gpr, u₂.other _ h₁, u₁.other _ h₁]
  have h15 : s₆.gpr .r15 = BitVec.ofNat 64 (8 * (w + 1)) := by
    rw [g₆, u₅.other _ (by decide), u₄.gpr, u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), h.pos,
      show BitVec.signExtend 64 (8 : BitVec 32) = BitVec.ofNat 64 8 by decide, ← BitVec.ofNat_add, Nat.mul_succ]
  have hcx : s₅.gpr .rcx = BitVec.ofNat 64 (8 * (w % 17) + 8) := by
    rw [u₅.gpr, u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), h.cx,
      show BitVec.signExtend 64 (8 : BitVec 32) = BitVec.ofNat 64 8 by decide, ← BitVec.ofNat_add]
  have k₆ : Keeps σ s₀ s₆ := h.keeps.write (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact g _ (by decide) (by decide) (by decide))
    (by rw [r₆, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd]) (by rw [w₆, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]) (by omega) hm
  have st₆ : stateAt s₆.mem (W σ) = xorAt (Rep 136 ((msg σ k).take (8 * w))) (8 * (w % 17)) (chunk8 σ k w) := by
    rw [hm, stateAt_xorWord _ _ (by omega) (length_chunk8 (σ := σ) k (w := w) (by omega)) fun d hd => ?_, h.st]
    rw [byte_readW _ _ (by omega), chunk8_getD _ _ hd, msg_byte _ (by omega), add_ofNat, ← hl k (Nat.le_refl _) hk _ (by omega)]
    exact h.keeps.frame _ fun r hr hc => lanes_laneW hp r hr _ (lane_contains hp hk (by omega) (by decide)) hc
  have z : s₆.zf = some (decide (w % 17 = 16)) := by
    rw [z₆, hcx, show BitVec.signExtend 64 (136 : BitVec 32) = BitVec.ofNat 64 136 by decide,
      Proof.Sha3.sub_beq (by omega) (by decide)]
    congr 1; simp only [decide_eq_decide]; omega
  have fin : ∀ {t : State}, Abs σ s₀ k (w + 1) t → WP isa (.block [.alu .cmp .r15 (.reg .r14)]) t fun t' =>
      Abs σ s₀ k (w + 1) t' ∧ t'.zf = some (decide (w + 1 = nw σ)) := fun {t} a =>
    wp_cmp fun t' g m r w' _ _ z => WP.block_nil ⟨⟨a.keeps.upd (fun r _ => by rw [g]) r w' m, by rw [g, a.pos], by rw [g, a.cx],
      by rw [m, a.st]⟩, by
      rw [z, a.pos, a.keeps.gpr _ (by decide), b.r14, Proof.Sha3.sub_beq_zero (by omega)]
      congr 1; simp only [decide_eq_decide]; show 8 * (w + 1) = L σ ↔ _; omega⟩
  refine WP.seq (WP.mono (WP.ite _ (eval_ne4 z) (fun c => ?_) (fun c => ?_)) fun t a => fin a)
  · have c : ¬ w % 17 = 16 := by simpa using c
    exact WP.block_nil ⟨k₆, h15, by rw [g₆, hcx, show 8 * ((w + 1) % 17) = 8 * (w % 17) + 8 by omega],
      by rw [st₆, rep_step (by omega), ite_eq_right c]⟩
  · have c : w % 17 = 16 := by simpa using c
    refine WP.seq (permute_ok hp b k₆ fun t kt h15t st => wp_mov32i fun t' u => WP.block_nil ?_)
    refine ⟨kt.upd (fun r hr => u.other _ fun e => by subst e; revert hr; decide) u.rd u.wr u.mem,
      by rw [u.other _ (by decide), h15t, h15], by rw [u.gpr, show 8 * ((w + 1) % 17) = 0 by omega]; rfl,
      by rw [u.mem, st, st₆, rep_step (by omega), ite_eq_left c]⟩

/-! ## A lane -/

theorem pad_ok (hp : Thash4Pre shakeFam n 8 σ) {s₀ : State} (b : Base n σ s₀) {k : Nat} {s : State}
    (h : Abs σ s₀ k (nw σ) s) :
    WP isa (.block pad) s fun t => Keeps σ s₀ t ∧
      stateAt t.mem (W σ) = padState (Rep 136 ((msg σ k).take (8 * nw σ))) (nw σ % 17) := by
  have hr : nw σ % 17 < 17 := Nat.mod_lt _ (by decide)
  have hdi : s.gpr .rdi = W σ := by rw [h.keeps.gpr _ (by decide), b.di]
  have hwr : s.wr = σ.wr := by rw [h.keeps.wr, b.wr]
  refine wp_mov32i fun s₁ u₁ => ?_
  refine Proof.Sha3.X86_64.wp_xorm (a := W σ + BitVec.ofNat 64 (8 * (nw σ % 17)))
    (ea_blockAt (by rw [u₁.other _ (by decide), hdi]) (by rw [u₁.other _ (by decide), h.cx]))
    (by rw [u₁.rd, u₁.wr]; exact rw_work hp hwr (by simp only [workLen]; omega)) fun s₂ u₂ => ?_
  refine wp_store (a := W σ + BitVec.ofNat 64 (8 * (nw σ % 17)))
    (ea_blockAt (by rw [u₂.other _ (by decide), u₁.other _ (by decide), hdi])
      (by rw [u₂.other _ (by decide), u₁.other _ (by decide), h.cx]))
    (by rw [u₂.wr, u₁.wr]; exact wr_work hp hwr (by simp only [workLen]; omega)) fun s₃ u₃ => ?_
  have g₃ : ∀ r, r ≠ .rax → s₃.gpr r = s.gpr r := fun r h => by rw [u₃.gpr, u₂.other _ h, u₁.other _ h]
  have keep : ∀ {t : State}, (∀ r, r ≠ .rax → t.gpr r = s.gpr r) →
      ∀ r ∈ ([.rdi, .rsi, .rsp, .rbp, .rbx, .r12, .r13, .r14] : List Reg), t.gpr r = s.gpr r := fun g r hr =>
    g r fun e => by subst e; revert hr; decide
  have w₃ : s₃.wr = σ.wr := by rw [u₃.wr, u₂.wr, u₁.wr, hwr]
  have hm₃ : s₃.mem = s.mem.writeW (W σ + BitVec.ofNat 64 (8 * (nw σ % 17)))
      (0x1f ^^^ s.mem.readW (W σ + BitVec.ofNat 64 (8 * (nw σ % 17))) 64) := by
    rw [u₃.mem, u₂.gpr, u₁.gpr, u₂.mem, u₁.mem]; rfl
  have k₃ : Keeps σ s₀ s₃ := h.keeps.write (keep g₃) (by rw [u₃.rd, u₂.rd, u₁.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr]) (by omega) hm₃
  refine Proof.Sha3.X86_64.wp_movi64 fun s₄ u₄ => ?_
  refine Proof.Sha3.X86_64.wp_xorm (a := W σ + BitVec.ofNat 64 (8 * 16)) (by rw [ea_at', u₄.other _ (by decide), g₃ _ (by decide), hdi])
    (by rw [u₄.rd, u₄.wr]; exact rw_work hp w₃ (by decide)) fun s₅ u₅ => ?_
  refine wp_store (a := W σ + BitVec.ofNat 64 (8 * 16))
    (by rw [ea_at', u₅.other _ (by decide), u₄.other _ (by decide), g₃ _ (by decide), hdi])
    (by rw [u₅.wr, u₄.wr]; exact wr_work hp w₃ (by decide)) fun s₆ u₆ => WP.block_nil ?_
  have hm₆ : s₆.mem = s₃.mem.writeW (W σ + BitVec.ofNat 64 (8 * 16))
      (0x8000000000000000 ^^^ s₃.mem.readW (W σ + BitVec.ofNat 64 (8 * 16)) 64) := by
    rw [u₆.mem, u₅.gpr, u₄.gpr, u₅.mem, u₄.mem]
  refine ⟨k₃.write (fun r hr => ?_) (by rw [u₆.rd, u₅.rd, u₄.rd]) (by rw [u₆.wr, u₅.wr, u₄.wr]) (by decide) hm₆, ?_⟩
  · have e : r ≠ .rax := fun e => by subst e; revert hr; decide
    rw [u₆.gpr, u₅.other _ e, u₄.other _ e]
  · rw [hm₆, stateAt_xorWord _ _ (by decide) (bs := [0, 0, 0, 0, 0, 0, 0, 0x80]) rfl Proof.SlhDsa.X86_64.bytes_0x80, hm₃,
      stateAt_xorWord _ _ (by omega) (bs := [0x1f, 0, 0, 0, 0, 0, 0, 0]) rfl Proof.SlhDsa.X86_64.bytes_0x1f, h.st,
      Proof.SlhDsa.X86_64.xorAt_hi, Proof.SlhDsa.X86_64.xorAt_lo]

/-- A lane, `k`, and `rest` after it. -/
theorem lane_ok (hp : Thash4Pre shakeFam n 8 σ) (hn : n % 8 = 0) (hn' : n ≤ 136) {k : Nat} (hk : k < 4) {s : State}
    (b : Base n σ s) (h12 : s.gpr .r12 = laneP σ k) (hl : LanesFrom σ k s) (hd : Done n σ k s) {rest : List Instr}
    {Q : State → Prop}
    (hQ : ∀ t, Base n σ t → t.gpr .r12 = laneP σ k → t.gpr .rbx = s.gpr .rbx → LanesFrom σ (k + 1) t → Done n σ (k + 1) t →
      WP isa (.block rest) t Q) : WP isa (lane n rest) s Q := by
  have hL := len_eq hp
  have hpos : 0 < L σ := hp.len_pos
  have hoff : n + 32 + n ≤ str σ := hp.out_fit
  have hW := hp.work_fit
  have k0 : Keeps σ s s := ⟨rfl, rfl, fun _ _ => rfl, Frame.refl _ _⟩
  have regs : ∀ r ∈ ([.rdi, .rsi, .rsp, .rbp, .rbx, .r12, .r13, .r14] : List Reg), r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .r15 := by decide
  -- the state zeroed
  refine WP.seq (wp_mov32i fun s₁ u₁ => WP.block_nil ?_)
  refine WP.seq (WP.mono (Levels.zeroLoop_ok (b := .rdi) (by decide) (G := W σ) (X := workLen) (d := 0) (w := 25)
    (A := W σ) (by simp) (by rw [u₁.other _ (by decide), b.di]) (by rw [u₁.gpr]; rfl) (by decide) (by decide)
    (by rw [u₁.wr, b.wr, hp.wr]; simp) (by decide) hW) fun s₂ ⟨g₂, r₂, w₂, _, z₂, f₂⟩ => ?_)
  refine WP.seq (wp_mov32i fun s₃ u₃ => wp_mov32i fun s₄ u₄ => WP.block_nil ?_)
  have a₀ : Abs σ s k 0 s₄ := by
    refine ⟨⟨by rw [u₄.rd, u₃.rd, r₂, u₁.rd], by rw [u₄.wr, u₃.wr, w₂, u₁.wr], fun r hr => ?_, ?_⟩, ?_, ?_, ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := regs r hr
      rw [u₄.other _ h₂, u₃.other _ h₃, g₂ _ h₂, u₁.other _ h₁]
    · rw [u₄.mem, u₃.mem, ← u₁.mem]
      exact f₂.sub fun r hr => ⟨_, .head _, by
        simp only [List.mem_singleton] at hr; subst hr; exact sub_pre _ (by decide)⟩
    · rw [u₄.other _ (by decide), u₃.gpr]; rfl
    · rw [u₄.gpr]; rfl
    · refine ext_bytes fun q hq => ?_
      rw [byteOf_stateAt _ _ hq, u₄.mem, u₃.mem, z₂ q hq]
      simp [rep_nil, byteOf_zero]
  -- the message
  refine WP.seq (WP.mono (WotsSha2.Ver.count_wp (I := Abs σ s k) (N := nw σ) (n := 0)
    (fun w hw t a => word_ok hp b hk h12 hl hw a) (by omega) a₀) fun s₅ a₅ => ?_)
  refine WP.seq (WP.mono (pad_ok hp b a₅) fun s₆ ⟨k₆, st₆⟩ => ?_)
  refine WP.seq (permute_ok hp b k₆ fun t kt _ st => ?_)
  rw [st₆, final_eq hp k] at st
  -- the output
  have tdi : t.gpr .rdi = W σ := by rw [kt.gpr _ (by decide), b.di]
  have t12 : t.gpr .r12 = laneP σ k := by rw [kt.gpr _ (by decide), h12]
  have twr : t.wr = σ.wr := by rw [kt.wr, b.wr]
  have h8 : 8 * (n / 8) = n := by omega
  have hout : t.gpr .r12 + BitVec.ofNat 64 (n + 32) = outAt σ k := by rw [t12, outAt_lane hp]
  have hlst := str_lt hp
  refine WP.block_append (WP.mono (copyWords_ok (s := t) (t := .r12) (src := .rdi) (by decide) (by decide)
    (d₂ := n + 32) (d₁ := 0) (w := n / 8) (fun j hj => ?_) (fun j hj => ?_) ?_ (by omega) (by omega)) fun v c => ?_)
  · rw [t12, twr, hp.wr]
    exact ⟨lanesR σ, by simp, lane_contains hp hk (by omega) (by decide)⟩
  · rw [tdi]; exact rw_work hp twr (by simp only [workLen]; omega)
  · rw [hout, tdi, h8]
    exact (out_work hp hk).sub_right (sub_off _ (by simp only [workLen]; omega))
  rw [hout, tdi, h8, BitVec.add_zero] at c
  have hg : ∀ r, r ≠ .rax → v.gpr r = t.gpr r := c.gpr
  have lk : ∀ j < 4, k ≠ j → ∀ i < str σ, v.mem (laneP σ j + BitVec.ofNat 64 i) = t.mem (laneP σ j + BitVec.ofNat 64 i) :=
    fun j hj hne i hi => c.frame _ fun r hr hc => by
      simp only [List.mem_singleton] at hr; subst hr
      exact lane_out_disj hp hk hj hne _ hc (Offset.contains_base _ (by omega) (by omega))
  have b' : Base n σ v := ⟨by rw [c.rd, kt.rd, b.rd], by rw [c.wr, twr], by rw [hg _ (by decide), tdi],
    by rw [hg _ (by decide), kt.gpr _ (by decide), b.si], by rw [hg _ (by decide), kt.gpr _ (by decide), b.r13],
    by rw [hg _ (by decide), kt.gpr _ (by decide), b.r14], by rw [hg _ (by decide), kt.gpr _ (by decide), b.sp],
    by rw [hg _ (by decide), kt.gpr _ (by decide), b.bp], fun i hi => by
      rw [saved_frame c.frame (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ((out_work hp hk).sub_right (sub_off _ (by decide))).symm) hi, saved_frame kt.frame (saved_laneW hp) hi,
        b.saved i hi],
    b.frame.trans ((kt.frame.sub laneW_changes).trans (c.frame.sub fun r hr => ⟨r, by
      simp only [List.mem_singleton] at hr; subst hr
      simp only [thash4Changes, List.mem_append, List.mem_map, List.mem_range]; exact .inl ⟨k, hk, rfl⟩, fun _ h => h⟩))⟩
  refine hQ v b' (by rw [hg _ (by decide), t12]) (by rw [hg _ (by decide), kt.gpr _ (by decide)]) (fun j hj hj4 i hi => ?_)
    fun j hj => ?_
  · have hle : L σ ≤ str σ := hp.len_le
    rw [lk j hj4 (by omega) i (by omega), ← hl j (by omega) hj4 i hi]
    exact kt.frame _ fun r hr hc => lanes_laneW hp r hr _ (lane_contains hp hj4 (by omega) (by decide)) hc
  · by_cases e : j = k
    · subst e
      refine Proof.SlhDsa.shake256_ext hn' (Proof.Sha3.bytesAt_length _ _ _) fun i hi => ?_
      simp only [bytesAt, List.getElem_map, List.getElem_range]
      rw [c.bytes i hi, ← st, byteOf_stateAt _ _ (by omega)]
    · have hj4 : j < 4 := by omega
      rw [← hd j (by omega)]
      simp only [bytesAt, outAt_lane hp]
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.mp hi
      rw [add_ofNat (laneP σ j), lk j hj4 (fun h => e h.symm) _ (by omega)]
      exact kt.frame _ fun r hr hc => lanes_laneW hp r hr _ (lane_contains hp hj4 (by omega) (by decide)) hc

/-! ## The prologue and the epilogue -/

theorem saves_ok (hp : Thash4Pre shakeFam n 8 σ) : ∀ i ≤ 5,
    WP isa (.block ((List.range i).map fun i => .store (at_ .r8 (oSave + 8 * i)) (saved.getD i .rbx))) σ
      (fun t => t.gpr = σ.gpr ∧ t.rd = σ.rd ∧ t.wr = σ.wr ∧
        (∀ i' < i, t.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i')) 64 = σ.gpr (saved.getD i' .rbx)) ∧
        Frame [⟨W σ + BitVec.ofNat 64 oSave, 40⟩] σ.mem t.mem) := by
  have o : oSave = 712 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun t ⟨g, r, w, b, f⟩ => ?_)
    refine wp_store (a := W σ + BitVec.ofNat 64 (oSave + 8 * i)) (by rw [ea_at', g])
      (by rw [w]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun t₁ u₁ => WP.block_nil ?_
    refine ⟨by rw [u₁.gpr, g], by rw [u₁.rd, r], by rw [u₁.wr, w], fun i' hi' => ?_, ?_⟩
    · rw [u₁.mem, g]
      by_cases c : i' < i
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide), b i' c]
      · obtain rfl : i' = i := by omega
        rw [Mem.readW_writeW_self64]
    · rw [u₁.mem]
      exact f.writeW (List.mem_singleton_self _) _ (Offset.contains _ (by omega) (by omega) (by omega))

theorem pro_ok (hp : Thash4Pre shakeFam n 8 σ) :
    WP isa (.block pro) σ fun t => Base n σ t ∧ t.gpr .r12 = laneP σ 0 ∧ t.gpr .rbx = 0 ∧ LanesFrom σ 0 t ∧ Done n σ 0 t := by
  have hle : L σ ≤ str σ := hp.len_le
  refine WP.block_append (WP.mono (saves_ok hp 5 (Nat.le_refl _)) fun t ⟨g, r, w, b, f⟩ => ?_)
  refine wp_mov32i fun t₁ u₁ => wp_mov fun t₂ u₂ => wp_mov fun t₃ u₃ => wp_mov fun t₄ u₄ =>
    wp_mov fun t₅ u₅ => wp_mov fun t₆ u₆ => wp_addi fun t₇ u₇ => WP.block_nil ?_
  have hm : t₇.mem = t.mem := by rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have k : ∀ r, r ≠ .rbx → r ≠ .r12 → r ≠ .r13 → r ≠ .r14 → r ≠ .rdi → r ≠ .rsi → t₇.gpr r = σ.gpr r :=
    fun r h₁ h₂ h₃ h₄ h₅ h₆ => by
      rw [u₇.other _ h₆, u₆.other _ h₆, u₅.other _ h₅, u₄.other _ h₄, u₃.other _ h₃, u₂.other _ h₂, u₁.other _ h₁, g]
  refine ⟨⟨by rw [u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, r],
    by rw [u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, w],
    by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), g],
    by rw [u₇.gpr, u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), g, sx_ofNat (by decide)],
    by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), g],
    by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr,
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), g],
    k _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    k _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [hm]; exact b, by
      rw [hm]; exact f.sub fun r hr => ⟨⟨W σ, 1600⟩, by simp [thash4Changes], by
        simp only [List.mem_singleton] at hr; subst hr; exact sub_off _ (by decide)⟩⟩, ?_, ?_, fun k _ hk j hj => ?_,
    fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), g, laneP_zero]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]; rfl
  · rw [hm]
    exact f _ fun r hr hc => by
      simp only [List.mem_singleton] at hr; subst hr
      exact hp.lanes_work _ (lane_contains hp hk (by omega) (by decide)) (sub_off _ (by decide) _ hc)

/-- The first `i` registers, restored. -/
theorem restores_ok (hp : Thash4Pre shakeFam n 8 σ) {t : State} (hb : Base n σ t) : ∀ i ≤ 5,
    WP isa (.block ((List.range i).map fun i => .mov (saved.getD i .rbx) (.mem (at_ .rdi (oSave + 8 * i))))) t
      (fun u => u.mem = t.mem ∧ u.rd = t.rd ∧ u.wr = t.wr ∧ (∀ j < i, u.gpr (saved.getD j .rbx) = σ.gpr (saved.getD j .rbx)) ∧
        ∀ r, r ∉ saved → u.gpr r = t.gpr r) := by
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨rfl, rfl, rfl, fun j h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun u ⟨m, r, w, g, k⟩ => ?_)
    refine wp_movm (by rw [ea_at', k _ (by decide), hb.di])
      (rw_work hp (by rw [w, hb.wr]) (by simp only [oSave, workLen]; omega)) fun v e => WP.block_nil ?_
    have ne : ∀ a < 5, ∀ b < 5, a ≠ b → saved.getD a .rbx ≠ saved.getD b .rbx := by decide
    have mem : ∀ a < 5, saved.getD a .rbx ∈ saved := by decide
    refine ⟨by rw [e.mem, m], by rw [e.rd, r], by rw [e.wr, w], fun j h => ?_, fun r' hr => ?_⟩
    · by_cases c : j = i
      · subst c; rw [e.gpr, m, hb.saved _ (by omega)]
      · rw [e.other _ (ne _ (by omega) _ (by omega) c), g j (by omega)]
    · rw [e.other r' fun h => hr (by rw [h]; exact mem _ (by omega)), k r' hr]

theorem epi_ok (hp : Thash4Pre shakeFam n 8 σ) {t : State} (hb : Base n σ t) :
    WP isa (.block epi) t (fun u => u.mem = t.mem ∧ ∀ r ∈ calleeSaved, u.gpr r = σ.gpr r) :=
  WP.mono (restores_ok hp hb 5 (Nat.le_refl _)) fun u ⟨m, _, _, g, k⟩ => ⟨m, fun r hr => by
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact g 0 (by decide)
    · rw [k _ (by decide), hb.bp]
    · rw [k _ (by decide), hb.sp]
    · exact g 1 (by decide)
    · exact g 2 (by decide)
    · exact g 3 (by decide)
    · exact g 4 (by decide)⟩

/-! ## `thash4` -/

/-- `thash4 n` writes each output, and changes only the outputs, `work` but
its table and the 8 bytes below the stack pointer, and keeps the callee-saved
registers. -/
theorem correct (hp : Thash4Pre shakeFam n 8 σ) (hn : n % 8 = 0) (hn' : n ≤ 136) :
    WP isa (thash4 n) σ (fun s' =>
      (∀ k < 4, bytesAt s'.mem (outAt σ k) n = Spec.Sha3.shake256 (msg σ k) n) ∧
      Frame (thash4Changes n 8 σ) σ.mem s'.mem ∧ ∀ r ∈ calleeSaved, s'.gpr r = σ.gpr r) := by
  let I (k : Nat) (t : State) : Prop :=
    Base n σ t ∧ t.gpr .r12 = laneP σ k ∧ t.gpr .rbx = BitVec.ofNat 64 k ∧ LanesFrom σ k t ∧ Done n σ k t
  have base : ∀ {t u : State}, Base n σ t → (∀ r, r ≠ .r12 → r ≠ .rbx → u.gpr r = t.gpr r) → u.mem = t.mem → u.rd = t.rd →
      u.wr = t.wr → Base n σ u := fun b g m r w =>
    ⟨r.trans b.rd, w.trans b.wr, (g _ (by decide) (by decide)).trans b.di, (g _ (by decide) (by decide)).trans b.si,
      (g _ (by decide) (by decide)).trans b.r13, (g _ (by decide) (by decide)).trans b.r14,
      (g _ (by decide) (by decide)).trans b.sp, (g _ (by decide) (by decide)).trans b.bp,
      by rw [m]; exact b.saved, by rw [m]; exact b.frame⟩
  refine WP.seq (WP.mono (pro_ok hp) fun t₀ ⟨b₀, h₀, c₀, l₀, d₀⟩ => ?_)
  refine WP.seq (WP.mono (WotsSha2.Ver.count_wp (I := I) (N := 4) (n := 0) (fun k hk s ⟨b, h, c, l, d⟩ => ?_) (by decide)
    ⟨b₀, h₀, c₀, l₀, d₀⟩) fun t₂ ⟨b₂, _, _, _, d₂⟩ => ?_)
  · refine lane_ok hp hn hn' hk b h l d fun t bt ht ct lt dt => ?_
    refine wp_add fun v e => wp_addi fun w f => wp_cmpi fun x gx mx rx wx zx => WP.block_nil ?_
    have mm : x.mem = t.mem := by rw [mx, f.mem, e.mem]
    have hc : w.gpr .rbx = BitVec.ofNat 64 (k + 1) := by
      rw [f.gpr, e.other _ (by decide), ct, c, BitVec.ofNat_add]; rfl
    refine ⟨⟨base bt (fun r h₁ h₂ => by rw [gx, f.other r h₂, e.other r h₁]) mm (by rw [rx, f.rd, e.rd]) (by rw [wx, f.wr, e.wr]),
      by rw [gx, f.other _ (by decide), e.gpr, ht, bt.r13, laneP_succ], by rw [gx, hc], by rw [LanesFrom, mm]; exact lt,
      by rw [Done, mm]; exact dt⟩, ?_⟩
    rw [zx, hc]
    exact (by decide : ∀ k < 4, some (BitVec.ofNat 64 (k + 1) - BitVec.signExtend 64 (4 : BitVec 32) == 0) = some (decide (k + 1 = 4))) k hk
  · exact WP.mono (epi_ok hp b₂) fun t₅ ⟨m₅, c₅⟩ => ⟨by rw [m₅]; exact d₂, by rw [m₅]; exact b₂.frame, c₅⟩

end VG.Proof.SlhDsa.X86_64.Thash4Base
