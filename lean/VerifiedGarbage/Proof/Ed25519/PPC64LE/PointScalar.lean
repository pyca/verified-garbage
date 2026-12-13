module

public import VerifiedGarbage.Proof.Ed25519.PPC64LE.PointMul
import VerifiedGarbage.Proof.X25519.PPC64LE.Mul
public import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Impl.Ed25519.PPC64LE.Field
public import VerifiedGarbage.Impl.Ed25519.PPC64LE.Layout
public import VerifiedGarbage.Proof.X25519.PPC64LE.Field

/-!
# Ed25519 on PPC64LE: the field area cleared, `[S] P` from a scalar's pointer, and `lr`

`initFields_ok`: the slots cleared. `pointFromScalar_ok`: `d` into slot 16 and the product of
the point of slots 0–3 by the `2 count` bytes at `r14`. The link register through `mflr`,
`addi` and `mtlr`, and kept by a block that writes no link register (`WP.keep_lr`); and what
the multiplication writes misses the saved registers' slots (`mulW_saves`).
-/

@[expose] public section

namespace VG.Proof.Ed25519.PPC64LE

open VG VG.PPC64LE VG.Impl.Ed25519.PPC64LE VG.Proof.X25519.PPC64LE
open VG.Spec.Ed25519 (decodeLE bytesAt)

section
variable {b : Addr}

/-- A store of `r7` through `r9`, to byte `d` of the field slots. -/
theorem stdField_ok {t : State} (hc : Ctx b t) {d off : Nat} (hd : 64 ≤ d) (hd' : d + 8 ≤ 1024)
    (hoff : off < 2 ^ 15 ∧ off % 4 = 0) (hp : t.gpr .r9 + BitVec.ofNat 64 off = b + BitVec.ofNat 64 d)
    {m₀ : Mem} (hf : Frame [FA b] m₀ t.mem) {is : List Instr} {Q : State → Prop}
    (k : ∀ t', Rest [] t t' → Frame [FA b] m₀ t'.mem → WP isa (.block is) t' Q) :
    WP isa (.block (.store .d .r7 .r9 off :: is)) t Q :=
  have hout : InRegions t.wr (b + BitVec.ofNat 64 d) 8 := hc.inW (d := d) (n := 8) (by omega_using [hd'])
  have u : Mupd t { t with mem := t.mem.writeW (b + BitVec.ofNat 64 d) (t.gpr .r7) }
      (t.mem.writeW (b + BitVec.ofNat 64 d) (t.gpr .r7)) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  WP.cons (by rw [exec_store_d (by decide) hoff (by rw [hp]; exact hout), hp]) (k _ (u.rest _) (by
    rw [u.mem]
    exact hf.writeW (List.mem_singleton_self _) _
      (Offset.contains b (e := 64) (k := 960) (d := d) (n := 8) (by omega_using [hd]) (by omega_using [hd'])
        (by omega_using []))))

/-- `initFields`'s loop with `k` passes left, its offset `r8` at `32 k`. -/
def InitInvPPC (b : Addr) (s : State) (k : Nat) (t : State) : Prop :=
  1 ≤ k ∧ k ≤ 22 ∧ Rest [.r7, .r8, .r9] s t ∧ t.gpr .r8 = BitVec.ofNat 64 (32 * k) ∧ Frame [FA b] s.mem t.mem

theorem initFields_ok {s : State} (hc : Ctx b s) :
    WP isa initFields s fun t => Rest [.r7, .r8, .r9] s t ∧ Frame [FA b] s.mem t.mem := by
  unfold initFields
  refine WP.seq (wp_li (by decide) fun s1 u1 => wp_li (by decide) fun s2 u2 => WP.block_nil ?_)
  have r2 : Rest [.r7, .r8, .r9] s s2 := (u1.rest (by decide)).trans (u2.rest (by decide))
  refine WP.loop (M := isa) (Inv := InitInvPPC b s) ?_ 22 s2 ⟨by decide, by decide, r2, u2.gpr, ?_⟩
  · intro k t ⟨hk1, hk, hr, hp, hf⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega_using [hk1]⟩
    refine wp_subi (by decide) (by decide) fun t1 v1 => wp_add fun t2 v2 => ?_
    have p1 : t1.gpr .r8 = BitVec.ofNat 64 (32 * k) := by
      have e : BitVec.ofNat 64 (32 * (k + 1)) = BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 32 := by
        rw [BitVec.ofNat_add_ofNat, show 32 * (k + 1) = 32 * k + 32 by omega_using []]
      rw [v1.gpr, hp, e, BitVec.add_sub_cancel]
    have r12 : Rest [.r7, .r8, .r9] s t2 := hr.trans ((v1.rest (by decide)).trans (v2.rest (by decide)))
    have c2 : Ctx b t2 := hc.of_rest r12 (by decide)
    have f2 : Frame [FA b] s.mem t2.mem := by rw [v2.mem, v1.mem]; exact hf
    have p2 : t2.gpr .r9 = b + BitVec.ofNat 64 (32 * k) := by
      rw [v2.gpr, v1.other _ (by decide), p1, (hc.of_rest hr (by decide)).r6]
    have pa : ∀ o, t2.gpr .r9 + BitVec.ofNat 64 o = b + BitVec.ofNat 64 (32 * k + o) := fun o => by
      rw [p2, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    refine stdField_ok c2 (d := 32 * k + 64) (by omega_using []) (by omega_using [hk]) (by decide) (pa 64) f2
      fun t3 r3 f3 => ?_
    refine stdField_ok (c2.of_rest r3 (by decide)) (d := 32 * k + 72) (by omega_using []) (by omega_using [hk])
      (by decide) (by rw [r3.gpr _ (by decide)]; exact pa 72) f3 fun t4 r4 f4 => ?_
    refine stdField_ok ((c2.of_rest r3 (by decide)).of_rest r4 (by decide)) (d := 32 * k + 80) (by omega_using [])
      (by omega_using [hk]) (by decide) (by rw [r4.gpr _ (by decide), r3.gpr _ (by decide)]; exact pa 80) f4
      fun t5 r5 f5 => ?_
    refine stdField_ok (((c2.of_rest r3 (by decide)).of_rest r4 (by decide)).of_rest r5 (by decide))
      (d := 32 * k + 88) (by omega_using []) (by omega_using [hk]) (by decide)
      (by rw [r5.gpr _ (by decide), r4.gpr _ (by decide), r3.gpr _ (by decide)]; exact pa 88) f5
      fun t6 r6 f6 => WP.block_nil ?_
    have hr6 : Rest [.r7, .r8, .r9] s t6 := r12.trans (((r3.trans r4).trans r5).trans r6 |>.mono (by decide))
    have p6 : t6.gpr .r8 = BitVec.ofNat 64 (32 * k) := by
      rw [r6.gpr _ (by decide), r5.gpr _ (by decide), r4.gpr _ (by decide), r3.gpr _ (by decide),
        v2.other _ (by decide), p1]
    have hz : (t6.gpr .r8 != 0) = decide (k ≠ 0) := by
      rw [p6, ofNat_ne_zero (by omega_using [hk])]
      by_cases h0 : k = 0 <;> simp [h0]
    rw [eval_nonzero, hz]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact .inl ⟨rfl, hr6, f6⟩
    · exact .inr ⟨by rw [decide_eq_true (by omega_using [hk0] : k ≠ 0)], k, by omega_using [],
        by omega_using [hk0], by omega_using [hk], hr6, p6, f6⟩
  · rw [u2.mem, u1.mem]; exact Frame.refl _ _

theorem env_const16 (e : Env) : point (evalOps [.const 16 Spec.Ed25519.d] e) 0 1 2 3 = point e 0 1 2 3 ∧
    evalOps [.const 16 Spec.Ed25519.d] e 16 = Spec.Ed25519.d := ⟨rfl, rfl⟩

/-- **`[S] P`** for the `2 count` bytes at `r14`. -/
theorem pointFromScalar_ok {s : State} (hc : Ctx8 b s) {count : Nat} (hc1 : 1 ≤ count) (hc32 : count ≤ 32)
    {p : Addr} (h14 : s.gpr .r14 = p) (hin : ∀ i < 2 * count, InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 i) 1)
    (hpd : (⟨p, 2 * count⟩ : Region).Disjoint ⟨b, 8192⟩) :
    WP isa (pointFromScalar count) s fun t =>
      Rest (.r19 :: .r7 :: batchR) s t ∧ Frame (mulW b) s.mem t.mem ∧
      point (env t.mem b) 0 1 2 3 =
        Spec.Ed25519.pointMul (decodeLE (bytesAt s.mem p (2 * count))) (point (env s.mem b) 0 1 2 3) ∧
      env t.mem b 16 = Spec.Ed25519.d := by
  unfold pointFromScalar
  refine WP.seq (wp_addi (by decide) (by decide) fun s1 u1 => WP.block_nil ?_)
  have hc1' : Ctx8 b s1 := hc.of_rest (u1.rest (ws := [.r19]) (by decide)) (by decide)
  refine WP.seq (WP.mono (fieldCode_ok _ hc1'.ctx) fun s2 ⟨k2, e2⟩ => ?_)
  obtain ⟨p2, d2⟩ := env_const16 (env s1.mem b)
  rw [← e2] at p2 d2
  have hc2 : Ctx8 b s2 := hc1'.of_keep k2
  have hb2 : bytesAt s2.mem p (2 * count) = bytesAt s.mem p (2 * count) := by
    simp only [Spec.Ed25519.bytesAt, List.map_inj_left]
    intro i hi
    rw [← u1.mem]
    exact bytes_ws k2.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by omega_arith)) hpd
      (by omega_arith) (List.mem_range.mp hi)
  refine WP.mono (pointMultiply_ok hc2 d2 (p := p) hc1 hc32
    (by rw [k2.rest.gpr _ (by decide), u1.gpr, h14, BitVec.add_zero])
    (fun i hi => by rw [k2.rest.rd, k2.rest.wr, u1.rd, u1.wr]; exact hin i hi) hpd) fun t ⟨rt, ft, pt, dt⟩ =>
      ⟨?_, ?_, ?_, dt⟩
  · exact (u1.rest (by decide)).trans ((k2.rest.mono (by decide)).trans (rt.mono (by decide)))
  · rw [← u1.mem]
    exact (k2.frame.mono (by simp)).trans ft
  · rw [pt, hb2, p2, u1.mem]

/-- A block that writes no link register keeps it. -/
theorem WP.keep_lr {is : List Instr} {s : State} {Q : State → Prop} (h : WP isa (.block is) s Q)
    (hl : (instrs (.block is : Prog isa)).all (fun i => !i.writesLr) = true) :
    WP isa (.block is) s fun t => Q t ∧ t.lr = s.lr := by
  obtain ⟨tr, t, he, hq⟩ := h
  exact ⟨tr, t, he, hq, Exec.lr he rfl hl⟩

theorem wp_mflr {d : Reg} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', Upd s s' d s.lr → s'.lr = s.lr → WP isa (.block is) s' Q) : WP isa (.block (.mflr d :: is)) s Q :=
  WP.cons exec_mflr (k _ (Upd.write _ _ _) rfl)

/-- `addi`, keeping the link register. -/
theorem wp_addiL {d n : Reg} {imm : Nat} (hn : n ≠ .r0) (h : imm < 2 ^ 15) {is : List Instr} {s : State}
    {Q : State → Prop} (k : ∀ s', Upd s s' d (s.gpr n + BitVec.ofNat 64 imm) → s'.lr = s.lr → WP isa (.block is) s' Q) :
    WP isa (.block (.addi d n imm :: is)) s Q :=
  WP.cons (exec_addi hn h) (k _ (Upd.write _ _ _) rfl)

theorem wp_mtlr {r : Reg} {is : List Instr} {s : State} {Q : State → Prop}
    (k : WP isa (.block is) { s with lr := s.gpr r } Q) : WP isa (.block (.mtlr r :: is)) s Q :=
  WP.cons exec_mtlr k

theorem LRS_eq : LRS = 1120 := rfl

theorem mulW_saves {B : Addr} (lo n : Nat) (h1 : 1024 ≤ lo) (h2 : lo + n ≤ 1632) :
    ∀ r ∈ mulW B, Region.Disjoint ⟨B + BitVec.ofNat 64 lo, n⟩ r := by
  intro r hr
  have hB : BITSB = 32 := rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Offset.disjoint _ (.inl (by omega_arith)) (by omega_arith) (by omega_arith)
  · exact Offset.disjoint _ (.inr (by omega_arith)) (by omega_arith) (by omega_arith)
  · exact Offset.disjoint _ (.inl (by omega_arith)) (by omega_arith) (by omega_arith)
  · exact Offset.disjoint _ (.inr (by omega_arith)) (by omega_arith) (by omega_arith)

end

end VG.Proof.Ed25519.PPC64LE
