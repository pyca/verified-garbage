module

public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Pad
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on x86 (32-bit), `thash4`: a lane's output, and the next lane

Between lanes (`LN`): the body's context, `esi` the lane, the outputs of the
lanes before it written, and memory changed only there, in the state, in
`ks` and below the stack pointer; so the lane's message is intact (`LN.lc`).
The copy of the state's first `n` bytes to the lane's output
(`extract_wp`), and the step to the next lane, which sets ZF after the last
(`step_wp`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Thash4

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (P0 E0 frameR P0_esp P0_wr)
open VG.Spec.Sha3 (bytesAt stateAt shake256)
open VG.Proof.Sha3 (byteOf Rep xorByte)

/-- Between lanes: lane `k` next, the outputs before it written. -/
structure LN (n : Nat) (s₀ : State) (k : Nat) (s : State) : Prop where
  ctx : Ctx s₀ s
  esi : s.gpr .esi = L32 s₀ k
  frame : Frame (outsR n s₀ k ++ [stR s₀, ksR s₀, below (E1 s₀) 12]) (P0 s₀).mem s.mem
  done : ∀ j < k, bytesAt s.mem (outAt n s₀ j) n = shake256 (msg s₀ j) n

/-- Between lanes, before lane `k < 4`: its message is intact. -/
theorem LN.lc {n : Nat} {s₀ : State} (hp : Pre n s₀) {k : Nat} (hk : k < 4) {s : State} (h : LN n s₀ k s) :
    LC n s₀ k s := by
  have hl := hp.len_le
  refine ⟨h.ctx, h.esi, h.frame, h.done, fun x hx => ?_⟩
  rw [← hp.msg_P0 hk hx]
  have hd : ∀ r ∈ outsR n s₀ k ++ [stR s₀, ksR s₀, below (E1 s₀) 12],
      Region.Disjoint ⟨LA s₀ k + BitVec.ofNat 64 x, 1⟩ r := by
    intro r hr
    simp only [outsR, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl | rfl
    · exact hp.lane_out (by omega_using [hj, hk]) hk (by omega_using [hj]) (by omega_using [hx, hl])
    · exact hp.lane_st hk (by omega_using [hx, hl])
    · exact hp.lane_ks hk (by omega_using [hx, hl])
    · exact (hp.stk_lanes'.sub_right (Proof.MlKem.X86.sub_of_contains
        (hp.lane_contains (o := x) (m := 1) hk (by omega_using [hx, hl])))).symm
  have e := h.frame.bytes (R := ⟨LA s₀ k + BitVec.ofNat 64 x, 1⟩) hd (show 1 ≤ 2 ^ 64 by decide)
    (show 0 < 1 by decide)
  simpa using e

/-- The outputs of lanes `j < k`, and output `k`. -/
theorem outsR_succ (n : Nat) (s₀ : State) (k : Nat) :
    outsR n s₀ (k + 1) = outsR n s₀ k ++ [⟨outAt n s₀ k, n⟩] := by
  simp only [outsR, List.range_succ, List.map_append, List.map_cons, List.map_nil]

/-- Byte `j < n` of output `k`, as an offset in its lane. -/
theorem out_byte (n : Nat) (s₀ : State) (k j : Nat) :
    outAt n s₀ k + BitVec.ofNat 64 j = LA s₀ k + BitVec.ofNat 64 (n + 32 + j) := by
  rw [out_eq n s₀, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem arg1_eq (s₀ : State) : arg s₀ 1 = BitVec.ofNat 32 (stride s₀) := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

namespace Pre

variable {n : Nat} {s₀ : State} (hp : Pre n s₀)
include hp

/-- Outputs of different lanes are apart. -/
theorem out_out {j k : Nat} (hj : j < 4) (hk : k < 4) (hjk : j ≠ k) :
    Region.Disjoint ⟨outAt n s₀ k, n⟩ ⟨outAt n s₀ j, n⟩ := by
  rw [out_eq n s₀ k]
  exact hp.lane_out hj hk hjk (by have := hp.out_fit; omega_using [this])

/-- Output `k` is writable. -/
theorem out_in {s : State} (hc : Ctx s₀ s) {k o : Nat} (hk : k < 4) (ho : o + 4 ≤ stride s₀) :
    InRegions s.wr (LA s₀ k + BitVec.ofNat 64 o) 4 := by
  rw [hc.wr, P0_wr, hp.wr]
  exact ⟨lanesR s₀, by simp, hp.lane_contains hk ho⟩

end Pre

/-! ## The output -/

/-- While the output of lane `k` is copied from the state `F`: `i` words
copied, memory changed since `t₀` only in the output, `eax` aside the
registers of `t₀`. -/
def EX (n : Nat) (s₀ : State) (k : Nat) (F : Spec.Sha3.State) (t₀ : State) (i : Nat) (t : State) : Prop :=
  t.rd = t₀.rd ∧ t.wr = t₀.wr ∧ (∀ r, r ≠ .eax → t.gpr r = t₀.gpr r) ∧
    Frame [⟨outAt n s₀ k, n⟩] t₀.mem t.mem ∧
    ∀ j < 4 * i, t.mem (outAt n s₀ k + BitVec.ofNat 64 j) = byteOf F j

/-- The copy of the state's first `n` bytes to output `k`. -/
theorem extract_wp {n : Nat} {s₀ : State} (hp : Pre n s₀) (hn : n % 4 = 0) (hn' : n ≤ 136) {k : Nat}
    (hk : k < 4) {t₀ : State} (hc : LC n s₀ k t₀) {F : Spec.Sha3.State} (hs : SB t₀.mem (WA s₀) F) :
    WP isa (.block (Impl.SlhDsa.X86.Thash4.extract n)) t₀ (EX n s₀ k F t₀ (n / 4)) := by
  have hof := hp.out_fit
  have hst := hp.stride_lt
  refine wp_range_flatMap (M := isa) (EX n s₀ k F t₀) (fun i t hi h => ?_) (n / 4) (Nat.le_refl _) t₀
    ⟨rfl, rfl, fun _ _ => rfl, Frame.refl _ _, fun j hj => absurd hj (by omega_using [])⟩
  obtain ⟨rd, wr, g, fr, hb⟩ := h
  have hwa : addr (work s₀) (0 + 4 * i) = WA s₀ + BitVec.ofNat 64 (4 * i) := by
    rw [Nat.zero_add]; exact hp.work_addr (by simp [workLen]; omega_using [hi, hn'])
  refine wp_ldm (b := .ebx) (B := work s₀) (by rw [g _ (by decide)]; exact hc.ctx.ebx)
    (by rw [rd, wr, hwa]; exact hp.work_inRW hc.ctx (by simp [workLen]; omega_using [hi, hn'])) fun t₁ u₁ => ?_
  have ho : n + 32 + 4 * i < stride s₀ := by omega_using [hi, hof, hn]
  have ha : addr (L32 s₀ k) (n + 32 + 4 * i) = outAt n s₀ k + BitVec.ofNat 64 (4 * i) := by
    rw [hp.lane_addr hk ho, out_byte]
  refine wp_stm (b := .esi) (B := L32 s₀ k) (o := n + 32 + 4 * i)
    (by rw [u₁.other _ (by decide), g _ (by decide)]; exact hc.esi)
    (by rw [hp.lane_addr hk ho, u₁.wr, wr]; exact hp.out_in hc.ctx hk (by omega_using [hi, hof, hn]))
    fun t₂ u₂ => WP.block_nil ⟨by rw [u₂.rd, u₁.rd, rd], by rw [u₂.wr, u₁.wr, wr], fun r hr => by
      rw [u₂.gpr, u₁.other _ hr, g _ hr], ?_, fun j hj => ?_⟩
  · rw [u₂.mem, u₁.mem, ha]
    exact fr.writeW (List.mem_singleton_self _) _
      (Offset.contains_base _ (by omega_using [hi, hn, hn']) (by omega_using [hi, hn, hn']))
  · rw [u₂.mem, u₁.mem, ha, u₁.gpr, hwa]
    by_cases hj' : j < 4 * i
    · rw [writeW_out _ _ _ ?_, hb j hj']
      rw [Offset.sub_toNat' _ (by omega_using [hi, hn, hn']) (by omega_using [hj, hn, hi, hn'])]
      split <;> rename_i h' <;> omega_using [hj', h', hi, hn']
    · have e : outAt n s₀ k + BitVec.ofNat 64 j =
          (outAt n s₀ k + BitVec.ofNat 64 (4 * i)) + BitVec.ofNat 64 (j - 4 * i) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * i + (j - 4 * i) = j by omega_using [hj']]
      rw [e, writeW_byte _ _ _ (by omega_using [hj, hj']), ← Mem.readW_byte _ _ (by omega_using [hj, hj']),
        BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * i + (j - 4 * i) = j by omega_using [hj']]
      have hjn : j < 200 := by omega_using [hj, hi, hn']
      rw [← hs j hjn]
      exact fr.bytes (R := stR s₀) (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact (hp.out_st hk).symm) (show 200 ≤ 2 ^ 64 by decide) hjn

/-- After the copy, output `k` holds `n` bytes of `F`. -/
theorem EX.out {n : Nat} {s₀ : State} {k : Nat} {F : Spec.Sha3.State} {t₀ t : State} (hn : n % 4 = 0)
    (h : EX n s₀ k F t₀ (n / 4) t) {j : Nat} (hj : j < n) :
    t.mem (outAt n s₀ k + BitVec.ofNat 64 j) = byteOf F j :=
  h.2.2.2.2 j (by omega_using [hj, hn])

/-! ## The next lane -/

/-- `L32 (k + 1)`, from `L32 k` and `stride`. -/
theorem L32_succ (s₀ : State) (k : Nat) :
    L32 s₀ k + arg s₀ 1 = L32 s₀ (k + 1) := by
  rw [L32, L32, BitVec.add_assoc]
  congr 1
  rw [arg1_eq, ← BitVec.ofNat_add, Nat.succ_mul]

/-- The step to the next lane: ZF set iff it was the last. -/
theorem step_wp {n : Nat} {s₀ : State} (hp : Pre n s₀) {k : Nat} (hk : k < 4) {t : State} (hc : Ctx s₀ t)
    (hsi : t.gpr .esi = L32 s₀ k) :
    WP isa (.block [.alu .add .esi (.mem Impl.SlhDsa.X86.Thash4.aStride),
        .mov .eax (.mem Impl.SlhDsa.X86.Thash4.aStride), .imul3 .eax .eax 4,
        .alu .add .eax (.mem Impl.SlhDsa.X86.Thash4.aLanes), .alu .cmp .esi (.reg .eax)]) t
      fun t' => Ctx s₀ t' ∧ t'.mem = t.mem ∧ t'.gpr .esi = L32 s₀ (k + 1) ∧
        isa.eval .ne t' = some (decide (k + 1 < 4)) := by
  have hf := hp.lanes_fit
  have hpos : 0 < stride s₀ := by have h₁ := hp.len_pos; have h₂ := hp.len_le; omega_using [h₁, h₂]
  refine wp_addm (b := .esp) rfl (hc.argIn hp (i := 1) (by decide)) fun t₁ u₁ => ?_
  have c₁ : Ctx s₀ t₁ := hc.regs u₁.rd u₁.wr u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide))
  refine wp_ldm (b := .esp) rfl (c₁.argIn hp (i := 1) (by decide)) fun t₂ u₂ => ?_
  have c₂ : Ctx s₀ t₂ := c₁.regs u₂.rd u₂.wr u₂.mem (u₂.other _ (by decide)) (u₂.other _ (by decide))
  refine wp_imul3 fun t₃ u₃ => ?_
  have c₃ : Ctx s₀ t₃ := c₂.regs u₃.rd u₃.wr u₃.mem (u₃.other _ (by decide)) (u₃.other _ (by decide))
  refine wp_addm (b := .esp) rfl (c₃.argIn hp (i := 0) (by decide)) fun t₄ u₄ => ?_
  have c₄ : Ctx s₀ t₄ := c₃.regs u₄.rd u₄.wr u₄.mem (u₄.other _ (by decide)) (u₄.other _ (by decide))
  refine wp_cmp fun t₅ u₅ _ z₅ => WP.block_nil ⟨c₄.regs u₅.rd u₅.wr u₅.mem (by rw [u₅.gpr])
    (by rw [u₅.gpr]), by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem], ?_, ?_⟩
  · have := hc.argV 1 (by decide)
    rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, hsi,
      show (20 + 4 * 1) = 24 from rfl] at *
    rw [this]; exact L32_succ s₀ k
  · have esi₄ : t₄.gpr .esi = L32 s₀ (k + 1) := by
      rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, hsi,
        hc.argV 1 (by decide)]
      exact L32_succ s₀ k
    have eax₄ : t₄.gpr .eax = L32 s₀ 4 := by
      rw [u₄.gpr, u₃.gpr, u₂.gpr, c₁.argV 1 (by decide), c₃.argV 0 (by decide), L32, BitVec.add_comm]
      congr 1
      rw [arg1_eq, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
    have l₁ := hp.lane_toNat (k := k + 1) (by omega_using [hk])
    have l₄ := hp.lane_toNat (k := 4) (Nat.le_refl _)
    have ev : isa.eval .ne t₅ = t₅.zf.map (!·) := rfl
    rw [ev, z₅, esi₄, eax₄, Option.map_some, Proof.MlKem.X86.sub_beq_zero, l₁, l₄]
    by_cases h4 : k + 1 = 4
    · rw [h4, decide_eq_true rfl, decide_eq_false (Nat.lt_irrefl 4)]
      rfl
    · have : (k + 1) * stride s₀ < 4 * stride s₀ :=
        Nat.mul_lt_mul_of_pos_right (by omega_using [hk, h4]) hpos
      rw [decide_eq_true (show k + 1 < 4 by omega_using [hk, h4])]
      rw [decide_eq_false (by omega_using [this])]
      rfl

/-! ## A lane -/

/-- The absorbing loop's start: the state zeroed, `edi` the message, `ebp`
its length. -/
theorem start_wp {n : Nat} {s₀ : State} (hp : Pre n s₀) {k : Nat} (hk : k < 4) {s : State} (hc : LC n s₀ k s) :
    WP isa (.block (Impl.SlhDsa.X86.Thash4.zero ++
        ([.mov .edi (.reg .esi), .mov .ebp (.mem Impl.SlhDsa.X86.Thash4.aLen)] : List Instr))) s (AS n s₀ k 0) := by
  refine WP.block_append ((zero_ok hp hk hc).mono fun s₁ ⟨c₁, _, sb₁⟩ => ?_)
  refine wp_mov fun s₂ u₂ => ?_
  have c₂ : LC n s₀ k s₂ := ⟨c₁.ctx.regs u₂.rd u₂.wr u₂.mem (u₂.other _ (by decide)) (u₂.other _ (by decide)),
    by rw [u₂.other _ (by decide)]; exact c₁.esi, by rw [u₂.mem]; exact c₁.frame,
    fun j hj => by rw [u₂.mem]; exact c₁.done j hj, fun x hx => by rw [u₂.mem]; exact c₁.msgOk x hx⟩
  refine wp_ldm (b := .esp) rfl (c₂.ctx.argIn hp (i := 2) (by decide)) fun s₃ u₃ => WP.block_nil ?_
  refine ⟨⟨c₂.ctx.regs u₃.rd u₃.wr u₃.mem (u₃.other _ (by decide)) (u₃.other _ (by decide)),
    by rw [u₃.other _ (by decide)]; exact c₂.esi, by rw [u₃.mem]; exact c₂.frame,
    fun j hj => by rw [u₃.mem]; exact c₂.done j hj, fun x hx => by rw [u₃.mem]; exact c₂.msgOk x hx⟩,
    ?_, ?_, ?_⟩
  · rw [u₃.other _ (by decide), u₂.gpr, c₁.esi]
    simp [off]
  · rw [u₃.gpr, c₂.ctx.argV 2 (by decide)]
    simp only [off, Nat.zero_min, Nat.mul_zero, Nat.sub_zero]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [u₃.mem, u₂.mem, Nat.mul_zero, List.take_zero, Proof.Sha3.rep_nil]; exact sb₁

/-- The absorbing loop. -/
theorem absorb_wp {n : Nat} {s₀ : State} (hp : Pre n s₀) {k : Nat} (hk : k < 4) {s : State}
    (h : AS n s₀ k 0 s) : WP isa (.loop Impl.SlhDsa.X86.Thash4.block .ae) s (AS n s₀ k (nIt s₀)) := by
  refine WP.loop (M := isa) (fun (m : Nat) (t : State) => ∃ i, i < nIt s₀ ∧ m = nIt s₀ - i ∧ AS n s₀ k i t)
    (fun m t hmt => ?_) (nIt s₀) s ⟨0, by simp [nIt], by simp, h⟩
  obtain ⟨i, hi, hm, ht⟩ := hmt
  refine (block_wp hp hk hi ht).mono fun t' ⟨h', ev⟩ => ?_
  by_cases hl : i + 1 < nIt s₀
  · exact .inr ⟨by rw [ev, decide_eq_true hl], nIt s₀ - (i + 1), by omega_using [hm, hl], i + 1, hl, rfl, h'⟩
  · refine .inl ⟨by rw [ev, decide_eq_false hl], ?_⟩
    rw [show nIt s₀ = i + 1 by omega_using [hi, hl]]; exact h'

/-- A lane: its output, and the step to the next. -/
theorem lane_wp {n : Nat} {s₀ : State} (hp : Pre n s₀) (hn : n % 4 = 0) (hn' : n ≤ 136) {k : Nat} (hk : k < 4)
    {s : State} (h : LN n s₀ k s) :
    WP isa (Impl.SlhDsa.X86.Thash4.lane n) s fun s' =>
      LN n s₀ (k + 1) s' ∧ isa.eval .ne s' = some (decide (k + 1 < 4)) := by
  have hof := hp.out_fit
  have hst := hp.stride_lt
  refine WP.seq ((start_wp hp hk (h.lc hp hk)).mono fun s₁ h₁ => ?_)
  refine WP.seq ((absorb_wp hp hk h₁).mono fun s₂ h₂ => ?_)
  refine WP.seq ((pad_wp hp hk h₂.pad).mono fun s₃ ⟨c₃, sb₃⟩ => ?_)
  refine WP.seq (hp.permute_wp hk c₃ fun s₄ c₄ _ st₄ => ?_)
  have sb₄ : SB s₄.mem (WA s₀) (Proof.SlhDsa.finalState (msg s₀ k)) := by
    refine SB.of_stateAt ?_
    rw [st₄, sb₃.stateAt, Proof.SlhDsa.finalState, Pre.msg_length]
  refine WP.block_append ((extract_wp hp hn hn' hk c₄ sb₄).mono fun s₅ h₅ => ?_)
  obtain ⟨rd₅, wr₅, g₅, fr₅, ob₅⟩ := h₅
  have c₅ : Ctx s₀ s₅ := c₄.ctx.mem hp rd₅ wr₅ (g₅ _ (by decide)) (g₅ _ (by decide)) fr₅ (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact hp.out_args hk)
  refine (step_wp hp hk c₅ (by rw [g₅ _ (by decide)]; exact c₄.esi)).mono fun s₆ ⟨c₆, m₆, esi₆, ev₆⟩ => ⟨?_, ev₆⟩
  refine ⟨c₆, esi₆, ?_, fun j hj => ?_⟩
  · rw [m₆, outsR_succ]
    refine (c₄.frame.mono fun r hr => ?_).trans (fr₅.mono fun r hr => ?_)
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with hr | hr <;> [exact .inl (.inl hr); exact .inr hr]
    · simp only [List.mem_singleton] at hr
      simp [hr]
  · rw [m₆]
    by_cases hjk : j < k
    · rw [← c₄.done j hjk]
      exact Proof.MlKem.bytesAt_congr fun i hi => fr₅.bytes (R := ⟨outAt n s₀ j, n⟩)
        (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact hp.out_out hk (by omega_using [hj, hk]) (by omega_using [hjk]))
        (show n ≤ 2 ^ 64 by omega_using [hof, hst]) hi
    · obtain rfl : j = k := by omega_using [hj, hjk]
      refine Proof.SlhDsa.shake256_ext hn' (Proof.MlKem.bytesAt_length _ _ _) fun i hi => ?_
      rw [Proof.MlKem.bytesAt_getElem]
      exact ob₅ i (by omega_using [hi, hn])

end VG.Proof.SlhDsa.X86.Thash4
