module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4AvxCorrect
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Thash4Base
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Steps
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.ResidueKeep
import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.MlDsa.X86_64.CalleeLit

-- separate module: it builds in parallel with the constant-time checks (`Thash4BaseCT`).

/-!
# SLH-DSA on x86-64: the baseline `thash4`, correctness

`Thash4Base.thash4 n` from a state satisfying `Thash4Pre shakeFam n 8` ends with
each output `SHAKE256` of its message and the callee-saved registers kept
(`correct`), by `Thash4Avx.correctWith`: its states are zeroed by scalar
stores (`zeroOk_S`), and `permute4S` permutes them one at a time
(`permOk_S`), each copied to `work[800..1000)` (`gather_ok`), permuted there
by the scalar Keccak-f[1600] (`Proof.Sha3.X86_64.call_ok`) and copied back
(`scatter_ok`), with `r9`–`r11` and the three slots kept in `xmm8`–`xmm13`,
which the scalar permutation does not write.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Thash4Base

open VG VG.X86_64
open VG.Impl.SlhDsa.X86_64.Thash4Base
open VG.Impl.Sha3.X86_64 (at_)
open VG.Proof.Sha3.X86_64.X4 (Lanes4 la KState)
open VG.Spec.Sha3 (stateAt keccakF bytesAt)
open VG.Proof.SlhDsa.X86_64 (shakeFam Thash4Pre msg outAt thash4Changes workLen ea_at' sx_ofNat add_ofNat)
open VG.Proof.SlhDsa.X86_64.Thash4Avx (W cs_ne wr_work rw_work sub_off sub_pre disj_base lanes4_frame lanes4_congr
  ZeroOk PermOk correctWith tailOk_nil)

variable {n stk : Nat} {σ : State}

/-! ## Memory -/

/-- Byte `j < 8` of the word at `a`. -/
theorem byte_readW (m : Mem) (a : Addr) {j : Nat} (hj : j < 8) :
    m (a + BitVec.ofNat 64 j) = (m.readW a 64).extractLsb' (8 * j) 8 := by
  rw [← Mem.extractLsb'_read m a (n := 8) hj]
  simp only [Mem.readW]
  rfl

/-- A word stored again with the value it had in `m`. -/
theorem frame_restore {rs : List Region} {m m' : Mem} (h : Frame rs m m') (a : Addr) :
    Frame rs m (m'.writeW a (m.readW a 64)) := by
  intro x hx
  by_cases c : (x - a).toNat < 8
  · have e : a + BitVec.ofNat 64 (x - a).toNat = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [← e, byte_readW (m'.writeW a (m.readW a 64)) a c, Mem.readW_writeW_self64, ← byte_readW m a c]
  · exact (Mem.write_apply (n := 8) c).trans (h x hx)

theorem stateAt_of {m : Mem} {p : Addr} {A : KState}
    (h : ∀ i < 25, m.readW (p + BitVec.ofNat 64 (8 * i)) 64 = A[i]!) : stateAt m p = A := by
  apply Vector.ext; intro i hi
  rw [stateAt, Vector.getElem_ofFn, h i hi, Proof.Sha3.getElem!_eq _ hi]

theorem getElem!_stateAt (m : Mem) (p : Addr) {i : Nat} (hi : i < 25) :
    (stateAt m p)[i]! = m.readW (p + BitVec.ofNat 64 (8 * i)) 64 := by
  rw [Proof.Sha3.getElem!_eq _ hi, stateAt, Vector.getElem_ofFn]

theorem extract_movq (v : BitVec 64) : ((0 : BitVec 64) ++ v).extractLsb' 0 64 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem lanes4_writeW {m : Mem} {p a : Addr} {A : Nat → KState} (h : Lanes4 m p A)
    (hd : Region.Disjoint ⟨p, 800⟩ ⟨a, 8⟩) (v : BitVec 64) : Lanes4 (m.writeW a v) p A :=
  lanes4_frame h (Frame.writeW (Frame.refl [⟨a, 8⟩] m) (List.mem_singleton_self _) v
    (by simp [Region.Contains])) fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hd

/-! ## Steps -/

theorem wp_movqx {s : State} {x : XReg} {r : Reg} {is : List Instr} {Q : State → Prop}
    (k : WP isa (.block is) (s.setXmm x ((0 : BitVec 64) ++ s.gpr r)) Q) :
    WP isa (.block (.xop (.movq x r) :: is)) s Q :=
  Steps.WP.cons rfl k

theorem wp_movqr {s : State} {d : Reg} {x : XReg} {is : List Instr} {Q : State → Prop}
    (k : WP isa (.block is) (s.setReg d ((s.xmm x).extractLsb' 0 64)) Q) :
    WP isa (.block (.movqR d x :: is)) s Q :=
  Steps.WP.cons rfl k

theorem wp_movm' {s : State} {d : Reg} {m : MemOp} {a : Addr} {is : List Instr} {Q : State → Prop}
    (ha : s.ea m = a) (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : WP isa (.block is) (s.setReg d (s.mem.readW a 64)) Q) : WP isa (.block (.mov d (.mem m) :: is)) s Q := by
  refine Steps.WP.cons (s' := s.setReg d (s.mem.readW a 64)) ?_ k
  simp [exec, readSrc, State.load64, ha, hin]

theorem wp_store' {s : State} {m : MemOp} {r : Reg} {a : Addr} {is : List Instr} {Q : State → Prop}
    (ha : s.ea m = a) (hout : InRegions s.wr a 8)
    (k : WP isa (.block is) { s with mem := s.mem.writeW a (s.gpr r) } Q) : WP isa (.block (.store m r :: is)) s Q :=
  Steps.WP.cons (by simp [exec, State.store64, ha, hout]) k

/-- A postcondition of code that writes no vector register keeps them. -/
theorem wp_xmm_keep {c : Prog isa} (hc : ∀ i ∈ instrs c, Impl.Scrub.X86_64.writesVec i = false) {s : State}
    {Q : State → Prop} (h : WP isa c s Q) : WP isa c s fun s' => Q s' ∧ s'.xmm = s.xmm := by
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, hq, Residue.Exec.xmmKeep hc he⟩

/-! ## Zeroing the states -/

theorem zeros_ok (hp : Thash4Pre shakeFam n stk σ) : ∀ j ≤ 100, ∀ t : State, t.gpr .r8 = W σ → t.wr = σ.wr →
    t.gpr .rax = 0 →
    WP isa (.block ((List.range j).map fun i => .store (at_ .r8 (8 * i)) .rax)) t (fun t' => t'.gpr = t.gpr ∧
      t'.rd = t.rd ∧ t'.wr = t.wr ∧ (∀ i < j, t'.mem.readW (W σ + BitVec.ofNat 64 (8 * i)) 64 = 0) ∧
      Frame [⟨W σ, 800⟩] t.mem t'.mem) := by
  intro j
  induction j with
  | zero => intro _ t _ _ _; exact WP.block_nil ⟨rfl, rfl, rfl, fun i hi => absurd hi (by omega_using []), Frame.refl _ _⟩
  | succ j ih =>
    intro hj t h8 hw h0
    rw [List.range_succ, List.map_append]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t h8 hw h0) fun t₁ ⟨g₁, r₁, w₁, b₁, f₁⟩ => ?_)
    refine Proof.Sha3.X86_64.wp_store (a := W σ + BitVec.ofNat 64 (8 * j)) (by rw [ea_at', g₁, h8])
      (wr_work hp (by rw [w₁, hw]) (by simp only [workLen]; omega_using [hj])) fun t₂ g₂ m₂ r₂ w₂ => WP.block_nil ?_
    refine ⟨by rw [g₂, g₁], by rw [r₂, r₁], by rw [w₂, w₁], fun i hi => ?_, ?_⟩
    · rw [m₂, g₁, h0]
      by_cases c : i < j
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [c]) (by omega_using [hj, c]) (by omega_using [hj]))
          (by decide), b₁ i c]
      · obtain rfl : i = j := by omega_using [hi, c]
        rw [Mem.readW_writeW_self64]
    · rw [m₂]
      exact f₁.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj]))

theorem zeroOk_S (hp : Thash4Pre shakeFam n stk σ) : ZeroOk zeroS σ :=
  Steps.wp_mov32i fun s₁ u₁ => WP.mono (zeros_ok hp 100 (by decide) s₁ (by rw [u₁.other _ (by decide)])
    (by rw [u₁.wr]) (by rw [u₁.gpr]; rfl)) fun s₂ ⟨g₂, r₂, w₂, b₂, f₂⟩ =>
    ⟨fun r h => by rw [g₂, u₁.other _ h], by rw [r₂, u₁.rd], by rw [w₂, u₁.wr], fun q hq => by
      rw [show W σ + BitVec.ofNat 64 q = W σ + BitVec.ofNat 64 (8 * (q / 8)) + BitVec.ofNat 64 (q % 8) by
          rw [add_ofNat, Nat.div_add_mod], byte_readW s₂.mem _ (Nat.mod_lt q (by decide)), b₂ _ (by omega_using [hq])]
      simp, by rw [← u₁.mem]; exact f₂⟩

/-! ## Copying words within `work` -/

/-- The words at `ms i` copied to `md i`, for `i < j`, through `rax`. -/
abbrev copy (ms md : Nat → MemOp) (j : Nat) : List Instr :=
  (List.range j).flatMap fun i => [.mov .rax (.mem (ms i)), .store (md i) .rax]

/-- The words at `src i` copied to `dst i` in `work`, where `ms i` and `md i`
address them from `r8` at `work` and `rcx` at `c`. -/
theorem copy_ok (hp : Thash4Pre shakeFam n stk σ) {ms md : Nat → MemOp} {src dst : Nat → Nat} {D : Region}
    {c : BitVec 64}
    (hms : ∀ i < 25, ∀ s : State, s.gpr .r8 = W σ → s.gpr .rcx = c → s.ea (ms i) = W σ + BitVec.ofNat 64 (src i))
    (hmd : ∀ i < 25, ∀ s : State, s.gpr .r8 = W σ → s.gpr .rcx = c → s.ea (md i) = W σ + BitVec.ofNat 64 (dst i))
    (hs : ∀ i < 25, src i + 8 ≤ workLen) (hd : ∀ i < 25, dst i + 8 ≤ workLen)
    (hsd : ∀ i < 25, ∀ i' < 25, dst i + 8 ≤ src i' ∨ src i' + 8 ≤ dst i)
    (hdd : ∀ i < 25, ∀ i' < i, dst i' + 8 ≤ dst i ∨ dst i + 8 ≤ dst i')
    (hD : ∀ i < 25, D.Contains (W σ + BitVec.ofNat 64 (dst i)) 8) :
    ∀ j ≤ 25, ∀ t : State, t.gpr .r8 = W σ → t.gpr .rcx = c → t.wr = σ.wr →
      WP isa (.block (copy ms md j)) t fun t' => (∀ g, g ≠ .rax → t'.gpr g = t.gpr g) ∧ t'.rd = t.rd ∧
        t'.wr = t.wr ∧
        (∀ i < j, t'.mem.readW (W σ + BitVec.ofNat 64 (dst i)) 64 = t.mem.readW (W σ + BitVec.ofNat 64 (src i)) 64) ∧
        (∀ e, e + 8 ≤ workLen → (∀ i < j, dst i + 8 ≤ e ∨ e + 8 ≤ dst i) →
          t'.mem.readW (W σ + BitVec.ofNat 64 e) 64 = t.mem.readW (W σ + BitVec.ofNat 64 e) 64) ∧
        Frame [D] t.mem t'.mem := by
  have sep : ∀ {d e : Nat}, d + 8 ≤ workLen → e + 8 ≤ workLen → (d + 8 ≤ e ∨ e + 8 ≤ d) →
      Mem.Sep (W σ + BitVec.ofNat 64 d) 8 (W σ + BitVec.ofNat 64 e) 8 := fun hd he h =>
    Offset.sep _ h (by simp only [workLen] at hd; omega_using [hd]) (by simp only [workLen] at he; omega_using [he])
  intro j
  induction j with
  | zero =>
    intro _ t _ _ _
    exact WP.block_nil ⟨fun _ _ => rfl, rfl, rfl, fun i hi => absurd hi (by omega_using []), fun _ _ _ => rfl,
      Frame.refl _ _⟩
  | succ j ih =>
    intro hj t h8 hc hw
    rw [copy, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t h8 hc hw) fun t₁ ⟨g₁, r₁, w₁, c₁, e₁, f₁⟩ => ?_)
    have hj' : j < 25 := by omega_using [hj]
    refine Steps.wp_movm (a := W σ + BitVec.ofNat 64 (src j))
      (hms j hj' t₁ (by rw [g₁ _ (by decide), h8]) (by rw [g₁ _ (by decide), hc]))
      (rw_work hp (by rw [w₁, hw]) (hs j hj')) fun t₂ u₂ => ?_
    refine Proof.Sha3.X86_64.wp_store (a := W σ + BitVec.ofNat 64 (dst j))
      (hmd j hj' t₂ (by rw [u₂.other _ (by decide), g₁ _ (by decide), h8])
        (by rw [u₂.other _ (by decide), g₁ _ (by decide), hc]))
      (wr_work hp (by rw [u₂.wr, w₁, hw]) (hd j hj')) fun t₃ g₃ m₃ r₃ w₃ => WP.block_nil ?_
    have hsj : t₁.mem.readW (W σ + BitVec.ofNat 64 (src j)) 64 = t.mem.readW (W σ + BitVec.ofNat 64 (src j)) 64 :=
      e₁ _ (hs j hj') fun i hi => hsd i (by omega_using [hi, hj]) j hj'
    have hm₃ : t₃.mem =
        t₁.mem.writeW (W σ + BitVec.ofNat 64 (dst j)) (t.mem.readW (W σ + BitVec.ofNat 64 (src j)) 64) := by
      rw [m₃, u₂.gpr, u₂.mem, hsj]
    refine ⟨fun g h => by rw [g₃, u₂.other _ h, g₁ _ h], by rw [r₃, u₂.rd, r₁], by rw [w₃, u₂.wr, w₁],
      fun i hi => ?_, fun e he hd' => ?_, ?_⟩
    · rw [hm₃]
      by_cases c : i < j
      · rw [Mem.readW_writeW_sep (sep (hd i (by omega_using [c, hj])) (hd j hj') (hdd j hj' i c)) (by decide),
          c₁ i c]
      · obtain rfl : i = j := by omega_using [hi, c]
        rw [Mem.readW_writeW_self64]
    · rw [hm₃, Mem.readW_writeW_sep (sep he (hd j hj') (hd' j (by omega_using [])).symm) (by decide),
        e₁ e he fun i hi => hd' i (by omega_using [hi])]
    · rw [hm₃]
      exact f₁.writeW (List.mem_singleton_self _) _ (hD j hj')

/-- Word `i` of state `k`, with `rcx` at `8 k`. -/
theorem ea_lane {s : State} {k : Nat} (h8 : s.gpr .r8 = W σ) (hc : s.gpr .rcx = BitVec.ofNat 64 (8 * k)) (i : Nat) :
    s.ea (Impl.SlhDsa.X86_64.Thash4.rowLane (4 * i)) = W σ + BitVec.ofNat 64 (32 * i + 8 * k) := by
  rw [ea_rowLane, h8, hc, add_ofNat, show 8 * k + 8 * (4 * i) = 32 * i + 8 * k by omega_using []]

/-- State `k` copied to `work[800..1000)`. -/
theorem gather_ok (hp : Thash4Pre shakeFam n stk σ) {k : Nat} (hk : k < 4) {t : State} (h8 : t.gpr .r8 = W σ)
    (hc : t.gpr .rcx = BitVec.ofNat 64 (8 * k))
    (hw : t.wr = σ.wr) {Y : Nat → KState} (hl : Lanes4 t.mem (W σ) Y) :
    WP isa (.block gather) t fun t' => (∀ g, g ≠ .rax → t'.gpr g = t.gpr g) ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧
      stateAt t'.mem (W σ + BitVec.ofNat 64 800) = Y k ∧
      Frame [⟨W σ + BitVec.ofNat 64 800, 200⟩] t.mem t'.mem :=
  WP.mono (copy_ok hp (ms := fun i => Impl.SlhDsa.X86_64.Thash4.rowLane (4 * i)) (md := fun i => at_ .r8 (800 + 8 * i))
      (src := fun i => 32 * i + 8 * k) (dst := fun i => 800 + 8 * i)
      (fun i _ s h8 hc => ea_lane h8 hc i) (fun i _ s h8 _ => by rw [ea_at', h8])
      (fun i hi => by simp only [workLen]; omega_using [hi, hk]) (fun i hi => by simp only [workLen]; omega_using [hi])
      (fun i hi i' hi' => by omega_using [hi, hi', hk]) (fun i _ i' hi' => by omega_using [hi'])
      (fun i hi => by
        rw [← add_ofNat]; exact Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))
      25 (by decide) t h8 hc hw)
    fun t' ⟨g, r, w, c, _, f⟩ => ⟨g, r, w, stateAt_of fun i hi => by
      rw [add_ofNat]; exact (c i hi).trans (hl i hi k hk), f⟩

/-- `work[800..1000)` copied to state `k`. -/
theorem scatter_ok (hp : Thash4Pre shakeFam n stk σ) {k : Nat} (hk : k < 4) {t : State} (h8 : t.gpr .r8 = W σ)
    (hc : t.gpr .rcx = BitVec.ofNat 64 (8 * k))
    (hw : t.wr = σ.wr) {Y : Nat → KState} (hl : Lanes4 t.mem (W σ) Y) {B : KState}
    (hB : stateAt t.mem (W σ + BitVec.ofNat 64 800) = B) :
    WP isa (.block scatter) t fun t' => (∀ g, g ≠ .rax → t'.gpr g = t.gpr g) ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧
      Lanes4 t'.mem (W σ) (fun j => if j = k then B else Y j) ∧ Frame [⟨W σ, 800⟩] t.mem t'.mem := by
  refine WP.mono (copy_ok hp (ms := fun i => at_ .r8 (800 + 8 * i)) (md := fun i => Impl.SlhDsa.X86_64.Thash4.rowLane (4 * i))
      (src := fun i => 800 + 8 * i) (dst := fun i => 32 * i + 8 * k)
      (fun i _ s h8 _ => by rw [ea_at', h8]) (fun i _ s h8 hc => ea_lane h8 hc i)
      (fun i hi => by simp only [workLen]; omega_using [hi]) (fun i hi => by simp only [workLen]; omega_using [hi, hk])
      (fun i hi i' hi' => by omega_using [hi, hi', hk]) (fun i _ i' hi' => by omega_using [hi'])
      (fun i hi => Offset.contains_base _ (by omega_using [hi, hk]) (by omega_using [hi, hk]))
      25 (by decide) t h8 hc hw) fun t' ⟨g, r, w, c, e, f⟩ => ⟨g, r, w, fun i hi k' hk' => ?_, f⟩
  by_cases h : k' = k
  · subst h
    have e : (fun j => if j = k' then B else Y j) k' = B := by simp
    rw [e, ← hB, getElem!_stateAt _ _ hi, add_ofNat]
    exact c i hi
  · have e' : (fun j => if j = k then B else Y j) k' = Y k' := by simp [h]
    rw [e']
    exact (e _ (by simp only [workLen]; omega_using [hi, hk']) fun i' hi' => by omega_using [hi', hi, hk, hk', h]).trans
      (hl i hi k' hk')

/-! ## The permutation -/

theorem permute_noVec : ∀ i ∈ instrs Impl.Sha3.X86_64.permute, Impl.Scrub.X86_64.writesVec i = false := by
  have h : ((instrs Impl.Sha3.X86_64.permute).all fun i => !Impl.Scrub.X86_64.writesVec i) = true := by
    rw [← Code.allInstrs_eq]; lit_decide
  intro i hi
  simpa using List.all_eq_true.mp h i hi

theorem gather_noVec : ∀ i ∈ gather, Impl.Scrub.X86_64.writesVec i = false := by
  intro i hi
  simp only [gather, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
  obtain ⟨_, _, rfl | rfl⟩ := hi <;> rfl

theorem tail_noVec : ∀ i ∈ (([.movqR .rcx .xmm14, .mov .r8 (.reg .rdi), .alu .sub .r8 (.imm (BitVec.ofNat 32 800))] : List Instr) ++
    scatter ++ ([.alu .add .rcx (.imm 8), .alu .cmp .rcx (.imm 32)] : List Instr) : List Instr),
    Impl.Scrub.X86_64.writesVec i = false := by
  intro i hi
  simp only [scatter, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with ((rfl | rfl | rfl) | ⟨_, _, rfl | rfl⟩) | rfl | rfl <;> rfl

open RegUpd in
/-- The call's arguments: the state at `work[800..1000)`, the scratch at
`work[1000..)`. -/
theorem args_ok {s : State} :
    WP isa (.block [.mov .rdi (.reg .r8), .alu .add .rdi (.imm (BitVec.ofNat 32 800)), .mov .rsi (.reg .r8),
      .alu .add .rsi (.imm (BitVec.ofNat 32 1000))]) s fun s' =>
      (s'.gpr .rdi = s.gpr .r8 + BitVec.ofNat 64 800 ∧ s'.gpr .rsi = s.gpr .r8 + BitVec.ofNat 64 1000 ∧
        (∀ g, g ≠ .rdi → g ≠ .rsi → s'.gpr g = s.gpr g) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr) ∧
      s'.xmm = s.xmm := by
  refine wp_xmm_keep (fun i hi => ?_) ?_
  · simp only [instrs, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  refine Steps.wp_mov fun t₂ v₂ => Steps.wp_addi fun t₃ v₃ => Steps.wp_mov fun t₄ v₄ =>
    Steps.wp_addi fun t₅ v₅ => WP.block_nil ⟨?_, ?_, fun g h₁ h₂ => ?_, by rw [v₅.mem, v₄.mem, v₃.mem, v₂.mem],
      by rw [v₅.rd, v₄.rd, v₃.rd, v₂.rd], by rw [v₅.wr, v₄.wr, v₃.wr, v₂.wr]⟩
  · rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.gpr, v₂.gpr, sx_ofNat (by decide)]
  · rw [v₅.gpr, v₄.gpr, v₃.other _ (by decide), v₂.other _ (by decide), sx_ofNat (by decide)]
  · rw [v₅.other _ h₂, v₄.other _ h₂, v₃.other _ h₁, v₂.other _ h₁]

/-- What a pass of the loop over the states does to state `k`. -/
structure OneOk (σ : State) (k : Nat) (Y : Nat → KState) (t t' : State) : Prop where
  rd : t'.rd = t.rd
  wr : t'.wr = t.wr
  r8 : t'.gpr .r8 = W σ
  cx : t'.gpr .rcx = BitVec.ofNat 64 (8 * (k + 1))
  zf : t'.zf = some (decide (k + 1 = 4))
  cs : ∀ g ∈ calleeSaved, t'.gpr g = t.gpr g
  lanes : Lanes4 t'.mem (W σ) (fun j => if j = k then keccakF (Y k) else Y j)
  frame : Frame [⟨W σ, 1600⟩, below (σ.gpr .rsp) 8] t.mem t'.mem

open RegUpd in
/-- State `k` permuted, the others kept, by a call of the scalar
permutation, and `rcx` moved to the next state. -/
theorem permOne_ok (hp : Thash4Pre shakeFam n 8 σ) {k : Nat} (hk : k < 4) {t : State} (hw : t.wr = σ.wr)
    (hsp : t.gpr .rsp = σ.gpr .rsp) (h8 : t.gpr .r8 = W σ) (hc : t.gpr .rcx = BitVec.ofNat 64 (8 * k))
    {Y : Nat → KState} (hl : Lanes4 t.mem (W σ) Y) :
    WP isa permOne t fun t' => OneOk σ k Y t t' ∧ ∀ x, x ≠ .xmm14 → t'.xmm x = t.xmm x := by
  have hW := hp.work_fit
  simp only [permOne, oSt, oKs]
  refine WP.seq (WP.block_append (WP.mono (wp_xmm_keep (c := .block gather) (fun i hi => gather_noVec i hi) (gather_ok hp hk h8 hc hw hl))
    fun t₁ ⟨⟨g₁, r₁, w₁, s₁, f₁⟩, x₁⟩ => ?_))
  refine WP.block_append (l₁ := [_, _, _, _]) (l₂ := [_]) (WP.mono args_ok fun t₅ ⟨⟨a₅, b₅, g₅, m₅', r₅, w₅'⟩, x₅⟩ =>
    wp_movqx (WP.block_nil ?_))
  generalize ht₅' : t₅.setXmm .xmm14 ((0 : BitVec 64) ++ t₅.gpr .rcx) = t₅'
  have hdi : t₅'.gpr .rdi = W σ + BitVec.ofNat 64 800 := by
    rw [← ht₅', gpr_setXmm, a₅, g₁ _ (by decide), h8]
  have hsi : t₅'.gpr .rsi = W σ + BitVec.ofNat 64 1000 := by
    rw [← ht₅', gpr_setXmm, b₅, g₁ _ (by decide), h8]
  have g₅' : ∀ g, g ≠ .rdi → g ≠ .rsi → g ≠ .rax → t₅'.gpr g = t.gpr g := fun g h₁ h₂ h₃ => by
    rw [← ht₅', gpr_setXmm, g₅ g h₁ h₂, g₁ g h₃]
  have hsp₅ : t₅'.gpr .rsp = σ.gpr .rsp := by rw [g₅' _ (by decide) (by decide) (by decide), hsp]
  have cs₅ : ∀ g ∈ calleeSaved, t₅'.gpr g = t.gpr g := fun g hg => by
    have h := cs_ne hg
    exact g₅' g h.2.2.2.2.1 h.2.2.2.1 h.1
  have m₅ : t₅'.mem = t₁.mem := by rw [← ht₅', mem_setXmm, m₅']
  have w₅ : t₅'.wr = σ.wr := by rw [← ht₅', wr_setXmm, w₅', w₁, hw]
  have rd₅ : t₅'.rd = t.rd := by rw [← ht₅', rd_setXmm, r₅, r₁]
  have x14 : t₅'.xmm .xmm14 = (0 : BitVec 64) ++ BitVec.ofNat 64 (8 * k) := by
    rw [← ht₅', xmm_setXmm_self, g₅ _ (by decide) (by decide), g₁ _ (by decide), hc]
  have xo : ∀ x, x ≠ .xmm14 → t₅'.xmm x = t.xmm x := fun x hx => by
    rw [← ht₅', xmm_setXmm_of_ne (h := hx), x₅, x₁]
  have hstk : ∀ {d l : Nat}, d + l ≤ workLen → (below (t₅'.gpr .rsp) 8).Disjoint ⟨W σ + BitVec.ofNat 64 d, l⟩ :=
    fun h => by rw [hsp₅]; exact hp.stk_work.sub_right (sub_off _ h)
  have hlw : ∀ {d l : Nat}, 800 ≤ d → d + l ≤ workLen → Region.Disjoint ⟨W σ, 800⟩ ⟨W σ + BitVec.ofNat 64 d, l⟩ :=
    fun h h' => (disj_base _ h (by simp only [workLen] at h' hW; omega_using [h', hW])).symm
  have hl₁ : Lanes4 t₁.mem (W σ) Y := lanes4_frame hl f₁ fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hlw (by decide) (by decide)
  refine WP.seq (WP.mono (wp_xmm_keep (c := .call "vg_keccak_f1600" Impl.Sha3.X86_64.permute) (fun i hi => permute_noVec i hi)
    (Proof.Sha3.X86_64.call_ok .scalar hdi hsi (Offset.disjoint _ (Or.inl (by decide)) (by decide) (by decide))
      (hstk (by decide)) (hstk (by decide)) ?_ (Q := fun t₆ => t₆.rd = t₅'.rd ∧ t₆.wr = t₅'.wr ∧
        (∀ r ∈ calleeSaved, t₆.gpr r = t₅'.gpr r) ∧
        Frame [⟨W σ + BitVec.ofNat 64 800, 200⟩, ⟨W σ + BitVec.ofNat 64 1000, 512⟩, below (t₅'.gpr .rsp) 8] t₅'.mem t₆.mem ∧
        stateAt t₆.mem (W σ + BitVec.ofNat 64 800) = keccakF (stateAt t₅'.mem (W σ + BitVec.ofNat 64 800)) ∧
        t₆.gpr .rdi = W σ + BitVec.ofNat 64 800)
      fun t₆ r₆ w₆ c₆ f₆ st₆ di₆ _ => ⟨r₆, w₆, c₆, f₆, st₆, di₆⟩))
    fun t₆ ⟨⟨r₆, w₆, c₆, f₆, st₆, di₆⟩, x₆⟩ => ?_)
  · rw [w₅, hp.wr]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨W σ, workLen⟩, by simp, 800, rfl, by simp [workLen]⟩
    · exact ⟨⟨W σ, workLen⟩, by simp, 1000, rfl, by simp [workLen]⟩
  rw [m₅] at f₆
  have hl₆ : Lanes4 t₆.mem (W σ) Y := lanes4_frame hl₁ f₆ fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hlw (by decide) (by decide)
    · exact hlw (by decide) (by decide)
    · exact (hstk (d := 0) (l := 800) (by decide)).symm.sub_left fun a h => by simpa using h
  refine WP.mono (wp_xmm_keep (c := .block _) (fun i hi => tail_noVec i hi) (Q := OneOk σ k Y t) ?_) fun t' ⟨h, x⟩ =>
    ⟨h, fun y hy => by rw [x, x₆, xo y hy]⟩
  refine wp_movqr (Steps.wp_mov fun t₇ v₇ => Proof.Sha3.X86_64.wp_subi fun t₈ v₈ _ => ?_)
  have h8₈ : t₈.gpr .r8 = W σ := by
    rw [v₈.gpr, v₇.gpr, gpr_setReg_of_ne (h := (by decide : ¬ Reg.rdi = Reg.rcx)), di₆, sx_ofNat (by decide), BitVec.add_sub_cancel]
  have hc₈ : t₈.gpr .rcx = BitVec.ofNat 64 (8 * k) := by
    rw [v₈.other _ (by decide), v₇.other _ (by decide), gpr_setReg_self, x₆, x14, extract_movq]
  have m₈ : t₈.mem = t₆.mem := by rw [v₈.mem, v₇.mem, mem_setReg]
  refine WP.block_append (WP.mono (scatter_ok hp hk h8₈ hc₈ (by rw [v₈.wr, v₇.wr, wr_setReg, w₆, w₅]) (Y := Y)
    (by rw [m₈]; exact hl₆) (B := keccakF (Y k)) (by rw [m₈, st₆, m₅, s₁])) fun t₉ ⟨g₉, r₉, w₉, l₉, f₉⟩ => ?_)
  refine Steps.wp_addi fun t₁₀ v₁₀ => wp_cmpi fun t₁₁ g₁₁ m₁₁ r₁₁ w₁₁ z₁₁ => WP.block_nil ?_
  have hc₁₀ : t₁₀.gpr .rcx = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [v₁₀.gpr, g₉ _ (by decide), hc₈, show (8 : BitVec 32).signExtend 64 = BitVec.ofNat 64 8 by decide,
      ← BitVec.ofNat_add, Nat.mul_add_one]
  have g₁₁' : ∀ g, g ≠ .rax → g ≠ .rcx → t₁₁.gpr g = t₈.gpr g := fun g h₁ h₂ => by
    rw [g₁₁, v₁₀.other _ h₂, g₉ _ h₁]
  refine ⟨by rw [r₁₁, v₁₀.rd, r₉, v₈.rd, v₇.rd, rd_setReg, r₆, rd₅], by rw [w₁₁, v₁₀.wr, w₉, v₈.wr, v₇.wr, wr_setReg, w₆, w₅, hw],
    by rw [g₁₁' _ (by decide) (by decide), h8₈], by rw [g₁₁, hc₁₀], ?_, fun g hg => ?_, by rw [m₁₁, v₁₀.mem]; exact l₉, ?_⟩
  · rw [z₁₁, hc₁₀, show (32 : BitVec 32).signExtend 64 = BitVec.ofNat 64 32 by decide,
      Proof.Sha3.sub_beq (by omega_using [hk]) (by decide)]
    simp only [Option.some.injEq, decide_eq_decide]; omega_using []
  · have h := cs_ne hg
    rw [g₁₁' _ h.1 h.2.1, v₈.other _ h.2.2.2.2.2.1, v₇.other _ h.2.2.2.2.2.1, gpr_setReg_of_ne (h := h.2.1), c₆ g hg, cs₅ g hg]
  · rw [m₁₁, v₁₀.mem]
    rw [m₈] at f₉
    rw [hsp₅] at f₆
    have S : ∀ {d l : Nat}, d + l ≤ 1600 →
        Region.Sub ⟨W σ + BitVec.ofNat 64 d, l⟩ ⟨W σ, 1600⟩ := fun h => sub_off _ h
    refine (f₁.sub fun r hr => ?_).trans ((f₆.sub fun r hr => ?_).trans (f₉.sub fun r hr => ?_))
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self .., S (by decide)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., S (by decide)⟩
      · exact ⟨_, List.mem_cons_self .., S (by decide)⟩
      · exact ⟨_, by simp, fun _ h => h⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self .., sub_pre _ (by decide)⟩

/-! ## Keeping registers and slots in `xmm8`–`xmm13` -/

open RegUpd in
theorem park_ok (hp : Thash4Pre shakeFam n stk σ) {u : State} (hw : u.wr = σ.wr) (h8 : u.gpr .r8 = W σ) :
    WP isa (.block park) u fun p => p.rd = u.rd ∧ p.wr = u.wr ∧ p.mem = u.mem ∧
      (∀ g, g ≠ .rax → p.gpr g = u.gpr g) ∧ p.xmm .xmm8 = (0 : BitVec 64) ++ u.gpr .r9 ∧
      p.xmm .xmm9 = (0 : BitVec 64) ++ u.gpr .r10 ∧ p.xmm .xmm10 = (0 : BitVec 64) ++ u.gpr .r11 ∧
      p.xmm .xmm11 = (0 : BitVec 64) ++ u.mem.readW (W σ + BitVec.ofNat 64 Impl.SlhDsa.X86_64.Thash4.oPtr) 64 ∧
      p.xmm .xmm12 = (0 : BitVec 64) ++ u.mem.readW (W σ + BitVec.ofNat 64 Impl.SlhDsa.X86_64.Thash4.oLeft) 64 ∧
      p.xmm .xmm13 = (0 : BitVec 64) ++ u.mem.readW (W σ + BitVec.ofNat 64 Impl.SlhDsa.X86_64.Thash4.oPos) 64 := by
  unfold park
  refine wp_movqx (wp_movqx (wp_movqx (wp_movm' (a := W σ + BitVec.ofNat 64 Impl.SlhDsa.X86_64.Thash4.oPtr) ?_ ?_ (wp_movqx
    (wp_movm' (a := W σ + BitVec.ofNat 64 Impl.SlhDsa.X86_64.Thash4.oLeft) ?_ ?_ (wp_movqx
      (wp_movm' (a := W σ + BitVec.ofNat 64 Impl.SlhDsa.X86_64.Thash4.oPos) ?_ ?_ (wp_movqx (WP.block_nil ?_)))))))))
  · simp only [ea_at', gpr_setXmm, h8]
  · exact rw_work hp (by simp only [wr_setXmm, hw]) (by decide)
  · simp only [ea_at', gpr_setXmm, gpr_setReg, reduceCtorEq, ↓reduceIte, h8]
  · exact rw_work hp (by simp only [wr_setXmm, wr_setReg, hw]) (by decide)
  · simp only [ea_at', gpr_setXmm, gpr_setReg, reduceCtorEq, ↓reduceIte, h8]
  · exact rw_work hp (by simp only [wr_setXmm, wr_setReg, hw]) (by decide)
  · exact ⟨rfl, rfl, rfl, fun g h => by simp only [gpr_setXmm, gpr_setReg, h, ↓reduceIte], rfl, rfl, rfl, rfl, rfl, rfl⟩

open RegUpd in
theorem unpark_ok (hp : Thash4Pre shakeFam n stk σ) {q : State} (hw : q.wr = σ.wr) (h8 : q.gpr .r8 = W σ) :
    WP isa (.block unpark) q fun z => z.rd = q.rd ∧ z.wr = q.wr ∧
      (∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → z.gpr g = q.gpr g) ∧
      z.gpr .r9 = (q.xmm .xmm8).extractLsb' 0 64 ∧ z.gpr .r10 = (q.xmm .xmm9).extractLsb' 0 64 ∧
      z.gpr .r11 = (q.xmm .xmm10).extractLsb' 0 64 ∧
      z.mem = ((q.mem.writeW (W σ + BitVec.ofNat 64 Impl.SlhDsa.X86_64.Thash4.oPtr) ((q.xmm .xmm11).extractLsb' 0 64)).writeW
        (W σ + BitVec.ofNat 64 Impl.SlhDsa.X86_64.Thash4.oLeft) ((q.xmm .xmm12).extractLsb' 0 64)).writeW
        (W σ + BitVec.ofNat 64 Impl.SlhDsa.X86_64.Thash4.oPos) ((q.xmm .xmm13).extractLsb' 0 64) := by
  unfold unpark
  refine wp_movqr (wp_movqr (wp_movqr (wp_movqr (wp_store' (a := W σ + BitVec.ofNat 64 Impl.SlhDsa.X86_64.Thash4.oPtr) ?_ ?_
    (wp_movqr (wp_store' (a := W σ + BitVec.ofNat 64 Impl.SlhDsa.X86_64.Thash4.oLeft) ?_ ?_
      (wp_movqr (wp_store' (a := W σ + BitVec.ofNat 64 Impl.SlhDsa.X86_64.Thash4.oPos) ?_ ?_ (WP.block_nil ?_)))))))))
  · simp only [ea_at', gpr_setReg, reduceCtorEq, ↓reduceIte, h8]
  · exact wr_work hp (by simp only [wr_setReg, hw]) (by decide)
  · simp only [ea_at', gpr_setReg, reduceCtorEq, ↓reduceIte, h8]
  · exact wr_work hp (by simp only [wr_setReg, hw]) (by decide)
  · simp only [ea_at', gpr_setReg, reduceCtorEq, ↓reduceIte, h8]
  · exact wr_work hp (by simp only [wr_setReg, hw]) (by decide)
  · exact ⟨rfl, rfl, fun g h₁ h₂ h₃ h₄ => by simp only [gpr_setReg, h₁, h₂, h₃, h₄, ↓reduceIte], rfl, rfl, rfl, rfl⟩

/-- The loop over the states, before pass `k`: the states before `k`
permuted. -/
structure LoopInv (σ : State) (X : Nat → KState) (p : State) (k : Nat) (q : State) : Prop where
  rd : q.rd = p.rd
  wr : q.wr = σ.wr
  r8 : q.gpr .r8 = W σ
  cx : q.gpr .rcx = BitVec.ofNat 64 (8 * k)
  sp : q.gpr .rsp = σ.gpr .rsp
  cs : ∀ g ∈ calleeSaved, q.gpr g = p.gpr g
  lanes : Lanes4 q.mem (W σ) (fun j => if j < k then keccakF (X j) else X j)
  frame : Frame [⟨W σ, 1600⟩, below (σ.gpr .rsp) 8] p.mem q.mem
  xmm : ∀ x, x ≠ .xmm14 → q.xmm x = p.xmm x

theorem loop_ok (hp : Thash4Pre shakeFam n 8 σ) {X : Nat → KState} {p q : State} (hq : LoopInv σ X p 0 q) :
    WP isa (.loop permOne .ne) q (LoopInv σ X p 4) := by
  refine WP.loop (M := isa) (fun (m : Nat) (t : State) => ∃ k, m = 4 - k ∧ k < 4 ∧ LoopInv σ X p k t) ?_ 4 q
    ⟨0, rfl, by decide, hq⟩
  rintro m t ⟨k, rfl, hk, I⟩
  have hrsp : Reg.rsp ∈ calleeSaved := by decide
  refine WP.mono (permOne_ok hp hk I.wr I.sp I.r8 I.cx I.lanes) fun t' ⟨O, x⟩ => ?_
  have I' : LoopInv σ X p (k + 1) t' :=
    ⟨by rw [O.rd, I.rd], by rw [O.wr, I.wr], O.r8, O.cx, by rw [O.cs _ hrsp, I.sp], fun g hg => by rw [O.cs g hg, I.cs g hg],
      lanes4_congr O.lanes fun j _ => by
        by_cases h : j = k
        · subst h; simp
        · by_cases h' : j < k
          · simp [h, h', show j < k + 1 by omega_using [h']]
          · simp [h, h', show ¬ j < k + 1 by omega_using [h, h']],
      I.frame.trans O.frame, fun y hy => by rw [x y hy, I.xmm y hy]⟩
  have ev : isa.eval .ne t' = some !decide (k + 1 = 4) := by show t'.zf.map _ = _; rw [O.zf]; rfl
  by_cases e : k + 1 = 4
  · rw [e] at I'
    exact Or.inl ⟨by rw [ev, e]; rfl, I'⟩
  · exact Or.inr ⟨by rw [ev]; simp [e], 4 - (k + 1), by omega_using [hk], k + 1, rfl, by omega_using [hk, e], I'⟩

/-- `permute4S` meets `PermOk`, with 8 bytes of stack. -/
theorem permOk_S (hp : Thash4Pre shakeFam n 8 σ) : PermOk permute4S σ 8 := by
  intro u X _ hwr hsp h8 _ _ _ _ hl _
  unfold permute4S
  refine WP.seq (Steps.wp_mov32i fun u' v' => WP.mono (park_ok hp (by rw [v'.wr, hwr])
    (by rw [v'.other _ (by decide), h8])) fun p ⟨rdp, wrp, mp, gp, x8, x9, x10, x11, x12, x13⟩ => ?_)
  rw [v'.mem] at x11 x12 x13
  rw [v'.other _ (by decide)] at x8 x9 x10
  have hrsp : Reg.rsp ∈ calleeSaved := by decide
  have I₀ : LoopInv σ X p 0 p := ⟨rfl, by rw [wrp, v'.wr, hwr], by rw [gp _ (by decide), v'.other _ (by decide), h8],
    by rw [gp _ (by decide), v'.gpr]; rfl, by rw [gp _ (by decide), v'.other _ (by decide), hsp], fun _ _ => rfl,
    lanes4_congr (by rw [mp, v'.mem]; exact hl) fun j _ => by simp, Frame.refl _ _, fun _ _ => rfl⟩
  refine WP.seq (WP.mono (loop_ok hp I₀) fun q I => ?_)
  refine WP.mono (unpark_ok hp I.wr I.r8) fun z ⟨rdz, wrz, gz, z9, z10, z11, mz⟩ => ?_
  have xq : ∀ x, x ≠ .xmm14 → q.xmm x = p.xmm x := I.xmm
  have mz' : z.mem = ((q.mem.writeW (W σ + BitVec.ofNat 64 Impl.SlhDsa.X86_64.Thash4.oPtr)
      (u.mem.readW (W σ + BitVec.ofNat 64 Impl.SlhDsa.X86_64.Thash4.oPtr) 64)).writeW (W σ + BitVec.ofNat 64 Impl.SlhDsa.X86_64.Thash4.oLeft)
      (u.mem.readW (W σ + BitVec.ofNat 64 Impl.SlhDsa.X86_64.Thash4.oLeft) 64)).writeW (W σ + BitVec.ofNat 64 Impl.SlhDsa.X86_64.Thash4.oPos)
      (u.mem.readW (W σ + BitVec.ofNat 64 Impl.SlhDsa.X86_64.Thash4.oPos) 64) := by
    rw [mz, xq _ (by decide), xq _ (by decide), xq _ (by decide), x11, x12, x13, extract_movq, extract_movq, extract_movq]
  have cs : ∀ g ∈ calleeSaved, q.gpr g = p.gpr g := fun g hg => by
    rw [I.cs g hg]
  have hd : ∀ {d : Nat}, 800 ≤ d → d + 8 ≤ 2400 → Region.Disjoint ⟨W σ, 800⟩ ⟨W σ + BitVec.ofNat 64 d, 8⟩ :=
    fun h h' => (disj_base _ h (by omega_using [h'])).symm
  have f₀ := I.frame
  rw [mp, v'.mem] at f₀
  refine ⟨?_, ?_, by rw [rdz, I.rd, rdp, v'.rd], by rw [wrz, I.wr, hwr], fun g hg => ?_, fun g hg => ?_⟩
  · rw [mz']
    refine lanes4_writeW (lanes4_writeW (lanes4_writeW (lanes4_congr I.lanes fun k hk => ?_) (hd (by decide) (by decide)) _)
      (hd (by decide) (by decide)) _) (hd (by decide) (by decide)) _
    simp [hk]
  · rw [mz']
    exact frame_restore (frame_restore (frame_restore f₀ _) _) _
  · rcases hg with rfl | rfl | rfl | rfl | rfl
    · rw [gz _ (by decide) (by decide) (by decide) (by decide), I.r8, h8]
    · rw [z9, xq _ (by decide), x8, extract_movq]
    · rw [z10, xq _ (by decide), x9, extract_movq]
    · rw [z11, xq _ (by decide), x10, extract_movq]
    · rw [gz _ (by decide) (by decide) (by decide) (by decide), cs _ hrsp, gp _ (by decide), v'.other _ (by decide)]
  · have h := cs_ne hg
    rw [gz _ h.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2, cs g hg, gp _ h.1, v'.other _ h.2.1]

/-! ## `thash4` -/

/-- The baseline `thash4 n` writes each output, changes only the outputs,
`work` but its table and the 8 bytes below the stack pointer, and keeps the
callee-saved registers. -/
theorem correct (hp : Thash4Pre shakeFam n 8 σ) (hn : n % 8 = 0) (hn' : n ≤ 136) :
    WP isa (thash4 n) σ (fun s' => (∀ k < 4, bytesAt s'.mem (outAt σ k) n = Spec.Sha3.shake256 (msg σ k) n) ∧
      Frame (thash4Changes n 8 σ) σ.mem s'.mem ∧ ∀ r ∈ calleeSaved, s'.gpr r = σ.gpr r) :=
  correctWith hp hn hn' (zeroOk_S hp) (permOk_S hp) tailOk_nil

end VG.Proof.SlhDsa.X86_64.Thash4Base
