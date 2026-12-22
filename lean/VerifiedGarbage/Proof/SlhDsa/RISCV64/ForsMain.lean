module

-- separate module: the correctness of `forsSign`, rebuilt without its constant-time proof

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.ForsTree
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on RISC-V: `forsSign`, the whole function

The prologue (`front_ok`, `ForsBase.lean`), the trees (`trees_ok`,
`ForsTree.lean`), `T_k` of the roots by the single-lane `thash` on lane 0
of `B` (`pk_ok`), the restores, and so `forsContract`'s postcondition with
the calling convention kept (`fors_wp`, `fors_correct`), and the stack it
takes (`fors_sdepth`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.ForsSign

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Proof.SlhDsa (fld)
open VG.Proof.SlhDsa.X86_64.Fors (node sib)

variable {p : Params}

/-! ## The single-lane `thash` on lane 0 of `B` -/

theorem laneB0_eq : Layout.laneB 0 = 3488 := rfl

/-- The regions a call of `thash` on lane 0 of `B` is given. -/
abbrev t1wrB (S : Addr) : List Region := [⟨at' S (Layout.laneB 0), 1 * Layout.strideB⟩, ⟨at' S Layout.oW, workLen⟩]

/-- The arguments of a call of `thash` on lane 0 of `B`, messages of `len` bytes. -/
theorem bargs_ok (hn : p.n ≤ 32) {len : Nat} (hlen : len < 2 ^ 31) {t : State} {S : Addr} (h2 : t.gpr .s2 = S)
    {is : List Instr} {Q : State → Prop}
    (k : ∀ u, Only [.a0, .a1, .a2, .a3, .a4] t u → u.gpr .a0 = at' S (Layout.laneB 0) →
      u.gpr .a1 = BitVec.ofNat 64 Layout.strideB → u.gpr .a2 = BitVec.ofNat 64 len →
      u.gpr .a3 = at' S (Layout.laneB 0 + p.n + 32) → u.gpr .a4 = at' S Layout.oW → WP isa (.block is) u Q) :
    WP isa (.block (thashArgs ⟨p.n, p.len⟩ Layout.oB Layout.strideB len ++ is)) t Q := by
  simp only [thashArgs, List.append_assoc, List.cons_append, List.nil_append]
  refine lea_ok (.inr (by decide)) (by decide) fun t₁ o₁ e₁ => movV_ok (by decide) fun t₂ o₂ e₂ =>
    movV_ok hlen fun t₃ o₃ e₃ => ?_
  refine wp_addi (imm := p.n + 32) (by omega_using [hn]) fun t₄ u₄ => lea_ok (.inr (by decide)) (by decide) fun t₅ o₅ e₅ => ?_
  have eB : Layout.oB = Layout.laneB 0 := rfl
  have g0 : t₃.gpr .a0 = at' S (Layout.laneB 0) := by
    rw [o₃.get _ (by decide), o₂.get _ (by decide), e₁, h2, eB]
  refine k t₅ ((((o₁.trans o₂).trans o₃).trans (upd_only u₄)).trans o₅ |>.mono (by simp)) ?_ ?_ ?_ ?_ ?_
  · rw [o₅.get _ (by decide), u₄.other _ (by decide), g0]
  · rw [o₅.get _ (by decide), u₄.other _ (by decide), o₃.get _ (by decide), e₂]
  · rw [o₅.get _ (by decide), u₄.other _ (by decide), e₃]
  · rw [o₅.get _ (by decide), u₄.gpr, g0, at_add, Nat.add_assoc]
  · rw [e₅, u₄.other _ (by decide), o₃.get _ (by decide), o₂.get _ (by decide), o₁.get _ (by decide), h2]

theorem ceB {s : State} (rd wr : List Region) {r : Reg} (h : r ∉ linkRegs) :
    (s.callEntry.withRegions rd wr).gpr r = s.gpr r := by
  rw [State.withRegions_gpr]; exact State.callEntry_gpr _ h

/-- The callee's precondition at a call of `thash` on lane 0 of `B`. -/
theorem t1preB (hn : p.n ≤ 32) {s : State} {S : Addr} {len : Nat}
    (hscr : (⟨S, 65536⟩ : Region) ∈ s.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64) (hS : S.toNat % 8 = 0)
    (h0 : s.gpr .a0 = at' S (Layout.laneB 0)) (h1 : s.gpr .a1 = BitVec.ofNat 64 Layout.strideB)
    (h2 : s.gpr .a2 = BitVec.ofNat 64 len) (h3 : s.gpr .a3 = at' S (Layout.laneB 0 + p.n + 32))
    (h4 : s.gpr .a4 = at' S Layout.oW) (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ Layout.strideB)
    (hlo : (famOf p).LenOk p.n len) (hspa : s.sp.toNat % 16 = 0) (hsp : t4Stack ≤ s.sp.toNat)
    (hstk : (below s.sp t4Stack).Disjoint ⟨S, 65536⟩)
    (hr : (famOf p).Ready s.mem (at' S Layout.oW) (bytesAt s.mem (at' S (Layout.laneB 0)) p.n)) :
    (thash4Contract (famOf p) 1 p.n).pre (s.callEntry.withRegions [] (t1wrB S)) ∧ Covers (t1wrB S) s.wr := by
  rw [laneB0_eq] at h0 h3 hr
  have hst' : (BitVec.ofNat 64 Layout.strideB).toNat = 2208 := rfl
  have hll' : len ≤ 2208 := hll
  have hlen' : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; omega_using [hll']
  have g0 := ceB (s := s) [] (t1wrB S) (r := .a0) (by decide)
  have g1 := ceB (s := s) [] (t1wrB S) (r := .a1) (by decide)
  have g2 := ceB (s := s) [] (t1wrB S) (r := .a2) (by decide)
  have g3 := ceB (s := s) [] (t1wrB S) (r := .a3) (by decide)
  have g4 := ceB (s := s) [] (t1wrB S) (r := .a4) (by decide)
  have hpre : (thash4Contract (famOf p) 1 p.n).pre (s.callEntry.withRegions [] (t1wrB S)) := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [g0, g1, g2, g3, g4, h0, h1, h2, h3, h4, hst', hlen', State.withRegions_sp,
      State.callEntry_sp, State.withRegions_mem, State.callEntry_mem, oW_eq, workLen]
    · rfl
    · exact disj_scr S (by omega_using []) (by omega_using []) (by decide)
    · rw [toNat_at (by omega_using [hfit])]; omega_using [hfit]
    · rw [toNat_at (by omega_using [hfit])]; omega_using [hfit]
    · exact al_at hS (by omega_using [hfit]) (by decide)
    · exact al_at hS (by omega_using [hfit]) (by decide)
    · exact hlp
    · exact hlm
    · exact hll'
    · rw [at_add, Nat.add_assoc]
    · omega_using [hn]
    · exact hspa
    · exact hsp
    · exact hstk.sub_right (sub_scr S (by omega_using []))
    · exact hstk.sub_right (sub_scr S (by decide))
    · exact hlo
    · rw [← oW_eq]; exact hr
  have hcov : Covers (t1wrB S) s.wr := Covers.of_sub fun r hr => by
    simp only [t1wrB, laneB0_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, hscr, 3488, rfl, by show 3488 + 1 * Layout.strideB ≤ 65536; decide⟩
    · exact ⟨_, hscr, Layout.oW, rfl, by show Layout.oW + workLen ≤ 65536; simp only [workLen, oW_eq]; decide⟩
  exact ⟨hpre, hcov⟩

/-- A call of the single-lane `thash` on lane 0 of `B`, messages of `len` bytes. -/
theorem t1callB_ok {t1 : Prog isa} (hv : Verified RISCV64.target t1 (thash4Contract (famOf p) 1 p.n))
    (hd : sdepth t1 ≤ t4Stack) (name : String) (hn : p.n ≤ 32) {s : State} {S : Addr} {len : Nat}
    (hscr : (⟨S, 65536⟩ : Region) ∈ s.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64) (hS : S.toNat % 8 = 0)
    (h0 : s.gpr .a0 = at' S (Layout.laneB 0)) (h1 : s.gpr .a1 = BitVec.ofNat 64 Layout.strideB)
    (h2 : s.gpr .a2 = BitVec.ofNat 64 len) (h3 : s.gpr .a3 = at' S (Layout.laneB 0 + p.n + 32))
    (h4 : s.gpr .a4 = at' S Layout.oW) (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ Layout.strideB)
    (hlo : (famOf p).LenOk p.n len) (hspa : s.sp.toNat % 16 = 0) (hsp : t4Stack ≤ s.sp.toNat)
    (hstk : (below s.sp t4Stack).Disjoint ⟨S, 65536⟩)
    (hr : (famOf p).Ready s.mem (at' S Layout.oW) (bytesAt s.mem (at' S (Layout.laneB 0)) p.n)) {Q : State → Prop}
    (k : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → (∀ r ∈ preserved, s'.gpr r = s.gpr r) →
      bytesAt s'.mem (at' S (Layout.laneB 0 + p.n + 32)) p.n =
        (famOf p).th (bytesAt s.mem (at' S (Layout.laneB 0)) p.n) (bytesAt s.mem (at' S (Layout.laneB 0)) len) p.n →
      Frame [⟨at' S (Layout.laneB 0 + p.n + 32), p.n⟩, ⟨at' S Layout.oW, workUsed⟩, below s.sp t4Stack] s.mem s'.mem →
      Q s') :
    WP isa (.call name t1) s Q := by
  rw [laneB0_eq] at h0 h3 hr k
  have hst' : (BitVec.ofNat 64 Layout.strideB).toNat = 2208 := rfl
  have hll' : len ≤ 2208 := hll
  have hlen' : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; omega_using [hll']
  have g0 := ceB (s := s) [] (t1wrB S) (r := .a0) (by decide)
  have g1 := ceB (s := s) [] (t1wrB S) (r := .a1) (by decide)
  have g2 := ceB (s := s) [] (t1wrB S) (r := .a2) (by decide)
  have g3 := ceB (s := s) [] (t1wrB S) (r := .a3) (by decide)
  have g4 := ceB (s := s) [] (t1wrB S) (r := .a4) (by decide)
  obtain ⟨hpre, hcov⟩ := t1preB hn hscr hfit hS h0 h1 h2 h3 h4 hlp hlm hll hlo hspa hsp hstk hr
  refine WP.callAny (k := thash4Contract (famOf p) 1 p.n) hv.1 hpre
    (by rw [List.nil_append]; exact Covers.right hcov) hcov (fun s' hrd hwr hsp' _ hpr hpost =>
    k s' hrd hwr hsp' hpr ?_ ?_) (by unfold t4Stack at hd; omega_using [hd])
  · obtain ⟨hout, _⟩ := hpost
    have e1 := hout 0 (by decide)
    simp only [outAt, msg, key, g0, g1, g2, g3, h0, h1, h2, h3, hst', hlen', Nat.zero_mul, BitVec.add_zero,
      State.withRegions_mem, State.callEntry_mem] at e1
    exact e1
  · obtain ⟨_, hfr⟩ := hpost
    simp only [State.withRegions_mem, State.callEntry_mem] at hfr
    refine hfr.sub fun r hr => ?_
    simp only [thash4Changes, List.range_one, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false, State.withRegions_sp, State.callEntry_sp] at hr
    rcases hr with rfl | rfl | rfl
    · refine ⟨⟨at' S (3488 + p.n + 32), p.n⟩, List.mem_cons_self, ?_⟩
      simp only [outAt, g3, h3, Nat.zero_mul, BitVec.add_zero]
      exact fun _ h => h
    · refine ⟨⟨at' S Layout.oW, workUsed⟩, by simp, ?_⟩
      simp only [g4, h4]; exact fun _ h => h
    · exact ⟨below s.sp t4Stack, by simp, fun _ h => h⟩

/-! ## `T_k` of the roots -/

/-- What `pkFors` changes. -/
abbrev pkW (p : Params) (S sp : Addr) : List Region :=
  [⟨at' S (Layout.laneB 0 + p.n + 16), 16⟩, ⟨at' S (Layout.laneB 0 + p.n + 32), p.n⟩,
    ⟨at' S Layout.oW, workUsed⟩, below sp t4Stack, ⟨at' S Layout.oMsg, p.n⟩]

section
variable {σ : State} {S SIG : Addr} {kp : Nat} {pkSeed a16 skSeed : List Byte}
  {hE : Entry p σ S SIG kp pkSeed a16 skSeed} {t₀ : State}

/-- `pkFors`: `T_k` of the roots in lane 0 of `B`, with the type
`FORS_ROOTS`, to `oMsg`. -/
theorem pk_ok (hF : Front p σ S SIG kp t₀) {t1 : Prog isa}
    (hv1 : Verified RISCV64.target t1 (thash4Contract (famOf p) 1 p.n)) (hd1 : sdepth t1 ≤ t4Stack) (name : String)
    {w : State} (hb : Base hE t₀ w) :
    WP isa (Fors.pkFors ⟨p.n, p.len⟩ p.k name t1) w fun w' =>
      Base hE t₀ w' ∧ (∀ r ∈ preserved, w'.gpr r = w.gpr r) ∧
      bytesAt w'.mem (at' S Layout.oMsg) p.n = (famOf p).th pkSeed
        (pkSeed ++ fld a16 FORS_ROOTS kp 0 0 ++ bytesAt w.mem (at' S (Layout.laneB 0 + p.n + 32)) (p.k * p.n)) p.n ∧
      Frame (pkW p S σ.sp) w.mem w'.mem := by
  have hz := hE.hz
  have hn32 := hz.n32
  have h8 := hz.n8
  have hfit := hE.scr_fit
  have hkp := hE.kp32
  obtain ⟨-, -, -, hk35, -, -⟩ := hE.as.facts
  have hkn : p.k * p.n ≤ 35 * 32 := Nat.mul_le_mul hk35 hn32
  have e8 : 8 * (p.n / 8) = p.n := by omega_using [h8]
  have hB : Layout.laneB 0 = 3488 := rfl
  unfold Fors.pkFors
  refine WP.seq ?_
  simp only [List.append_assoc]
  rw [← List.append_nil (setField .t2 28 0)]
  refine lea_ok (.inr (by decide)) (by show Layout.laneB 0 + p.n < 2 ^ 31; rw [hB]; omega_using [hn32])
    fun w₁ o₁ e₁ => ?_
  have hb₁ : Base hE t₀ w₁ := hb.only o₁ (by decide)
  have g₁ : ∀ o, w₁.gpr .t2 + BitVec.ofNat 64 o = at' S (Layout.laneB 0 + p.n + o) := fun o => by
    rw [e₁, hb.s2]; exact at_add S _ o
  -- a field of lane 0 of `B`
  have fld_ok : ∀ {t : State} {o : Nat}, Base hE t₀ t → t.gpr .t2 = w₁.gpr .t2 → (o = 16 ∨ o = 20 ∨ o = 24 ∨ o = 28) →
      (∃ R ∈ allw p S SIG σ.sp, Region.Sub ⟨at' S (Layout.laneB 0 + p.n + o), 4⟩ R) ∧
      (at' S (Layout.laneB 0 + p.n + o)).toNat % 4 = 0 ∧ InRegions t.wr (at' S (Layout.laneB 0 + p.n + o)) 4 :=
    fun {t o} hbt _ ho => by
      have hoo : 16 ≤ o ∧ o ≤ 28 ∧ o % 4 = 0 := by rcases ho with rfl | rfl | rfl | rfl <;> decide
      exact ⟨⟨⟨at' S (Layout.laneB 0 + p.n + 16), Layout.strideB - p.n - 16⟩, by simp [allw],
          Offset.sub S (by omega_using [hoo]) (by rw [strideB_eq]; omega_using [hoo, hn32])⟩,
        hE.al4 (by rw [hB]; omega_using [hoo, hn32]) (by rw [hB]; omega_using [hoo, h8]),
        hE.inScr hbt.wr (by rw [hB]; omega_using [hoo, hn32])⟩
  obtain ⟨r₁₆, a₁₆, i₁₆⟩ := fld_ok (o := 16) hb₁ rfl (by decide)
  refine setField_ok (by decide) (by decide) (by rw [g₁]; exact a₁₆) (by rw [g₁]; exact i₁₆) fun w₂ P₂ => ?_
  rw [g₁] at P₂
  have hb₂ : Base hE t₀ w₂ := hb₁.ofFrame P₂.keep (by decide) P₂.frame (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact r₁₆)
  have t2₂ : w₂.gpr .t2 = w₁.gpr .t2 := P₂.keep.get _ (by decide)
  obtain ⟨r₂₀, -, i₂₀⟩ := fld_ok (o := 20) hb₂ t2₂ (by decide)
  refine setFieldR_ok (r := .s3) (by decide) (by decide) (by decide) (by rw [t2₂, g₁]; exact i₂₀) fun w₃ P₃ => ?_
  rw [t2₂, g₁, hb₂.s3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hkp])] at P₃
  have hb₃ : Base hE t₀ w₃ := hb₂.ofFrame P₃.keep (by decide) P₃.frame (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact r₂₀)
  have t2₃ : w₃.gpr .t2 = w₁.gpr .t2 := by rw [P₃.keep.get _ (by decide), t2₂]
  obtain ⟨r₂₄, a₂₄, i₂₄⟩ := fld_ok (o := 24) hb₃ t2₃ (by decide)
  refine setField_ok (by decide) (by decide) (by rw [t2₃, g₁]; exact a₂₄) (by rw [t2₃, g₁]; exact i₂₄)
    fun w₄ P₄ => ?_
  rw [t2₃, g₁] at P₄
  have hb₄ : Base hE t₀ w₄ := hb₃.ofFrame P₄.keep (by decide) P₄.frame (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact r₂₄)
  have t2₄ : w₄.gpr .t2 = w₁.gpr .t2 := by rw [P₄.keep.get _ (by decide), t2₃]
  obtain ⟨r₂₈, a₂₈, i₂₈⟩ := fld_ok (o := 28) hb₄ t2₄ (by decide)
  refine setField_ok (by decide) (by decide) (by rw [t2₄, g₁]; exact a₂₈) (by rw [t2₄, g₁]; exact i₂₈)
    fun w₅ P₅ => WP.block_nil ?_
  rw [t2₄, g₁] at P₅
  have hb₅ : Base hE t₀ w₅ := hb₄.ofFrame P₅.keep (by decide) P₅.frame (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact r₂₈)
  -- what the block leaves
  have K₅ : Keep [.t2, .t0] w w₅ :=
    ((((o₁.keep.trans P₂.keep).trans P₃.keep).trans P₄.keep).trans P₅.keep).mono (by simp)
  have kf : ∀ {m m' : Mem} {a l b k : Nat}, Frame [⟨at' S (Layout.laneB 0 + p.n + a), l⟩] m m' →
      (a + l ≤ b ∨ b + k ≤ a) → a + l ≤ 64 → b + k ≤ 2208 →
      bytesAt m' (at' S (Layout.laneB 0 + p.n + b)) k = bytesAt m (at' S (Layout.laneB 0 + p.n + b)) k :=
    fun hf h ha hb' => by
      exact bytesAt_frame hf (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact disj_scr S (by omega_using [h]) (by rw [hB]; omega_using [hb', hn32])
          (by rw [hB]; omega_using [ha, hn32])) (by omega_using [hb'])
  have f16 : bytesAt w₅.mem (at' S (Layout.laneB 0 + p.n + 16)) 4 = toByte FORS_ROOTS 4 := by
    rw [kf P₅.frame (by decide) (by decide) (by decide), kf P₄.frame (by decide) (by decide) (by decide),
      kf P₃.frame (by decide) (by decide) (by decide), P₂.bytes]; rfl
  have f20 : bytesAt w₅.mem (at' S (Layout.laneB 0 + p.n + 20)) 4 = toByte kp 4 := by
    rw [kf P₅.frame (by decide) (by decide) (by decide), kf P₄.frame (by decide) (by decide) (by decide), P₃.bytes]
  have f24 : bytesAt w₅.mem (at' S (Layout.laneB 0 + p.n + 24)) 4 = toByte 0 4 := by
    rw [kf P₅.frame (by decide) (by decide) (by decide), P₄.bytes]
  have f28 : bytesAt w₅.mem (at' S (Layout.laneB 0 + p.n + 28)) 4 = toByte 0 4 := P₅.bytes
  have hrootsK : bytesAt w₅.mem (at' S (Layout.laneB 0 + p.n + 32)) (p.k * p.n) =
      bytesAt w.mem (at' S (Layout.laneB 0 + p.n + 32)) (p.k * p.n) := by
    rw [kf P₅.frame (by omega_using []) (by decide) (by omega_using [hkn]), kf P₄.frame (by omega_using []) (by decide) (by omega_using [hkn]),
      kf P₃.frame (by omega_using []) (by decide) (by omega_using [hkn]), kf P₂.frame (by omega_using []) (by decide) (by omega_using [hkn]),
      o₁.mem]
  have F₅ : Frame [⟨at' S (Layout.laneB 0 + p.n + 16), 16⟩] w.mem w₅.mem := by
    have s4 : ∀ o, 16 ≤ o → o + 4 ≤ 32 → ∀ r ∈ [(⟨at' S (Layout.laneB 0 + p.n + o), 4⟩ : Region)],
        ∃ R ∈ [(⟨at' S (Layout.laneB 0 + p.n + 16), 16⟩ : Region)], Region.Sub r R := fun o h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub S (by omega_using [h₁]) (by omega_using [h₂])⟩
    rw [← o₁.mem]
    exact (((P₂.frame.sub (s4 16 (by decide) (by decide))).trans (P₃.frame.sub (s4 20 (by decide) (by decide)))).trans
      (P₄.frame.sub (s4 24 (by decide) (by decide)))).trans (P₅.frame.sub (s4 28 (by decide) (by decide)))
  -- the call
  refine WP.seq (WP.seq ?_)
  rw [← List.append_nil (thashArgs _ _ _ _)]
  refine bargs_ok (len := p.n + 32 + p.k * p.n) hn32 (by omega_using [hkn, hn32]) hb₅.s2
    fun u Ou u0 u1 u2 u3 u4 => WP.block_nil ?_
  have hbu : Base hE t₀ u := hb₅.only Ou (by decide)
  have henv := hbu.env hF
  refine t1callB_ok hv1 hd1 name hn32 (hE.scr_mem hbu.wr) hfit hE.reg.scr_al u0 u1 u2 u3 u4
    (by omega_using []) (by rw [Nat.add_mod, Nat.add_mod p.n, Nat.mul_mod, h8]; omega_using [])
    (by rw [strideB_eq]; omega_using [hkn, hn32]) (FamOk.of_fam7 hz.fam).lenK (by rw [hbu.sp]; exact hE.reg.sp_al)
    (by rw [hbu.sp]; exact hE.reg.sp_le) (by rw [hbu.sp]; exact hE.stk)
    (by rw [henv.seedB 0 (by decide)]; exact henv.ready) fun s' hrd hwr hsp hpres hout hfr => ?_
  rw [hbu.sp] at hfr
  have hbs : Base hE t₀ s' := hbu.ofFrame' hrd hwr hsp (fun r hr => hpres r (lr_pres r hr)) hfr (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨⟨at' S (Layout.laneB 0 + p.n + 16), Layout.strideB - p.n - 16⟩, by simp [allw],
        Offset.sub S (by omega_using []) (by rw [strideB_eq]; omega_using [hn32])⟩
    · exact ⟨_, by simp [allw], fun _ h => h⟩
    · exact ⟨_, by simp [allw], fun _ h => h⟩)
  -- the message `T_k` hashed
  have hmsg : bytesAt u.mem (at' S (Layout.laneB 0)) (p.n + 32 + p.k * p.n) =
      pkSeed ++ fld a16 FORS_ROOTS kp 0 0 ++ bytesAt w.mem (at' S (Layout.laneB 0 + p.n + 32)) (p.k * p.n) := by
    rw [Levels.lane_msg, henv.seedB 0 (by decide), henv.adrsB 0 (by decide), Ou.mem, f16, f20, f24, f28, hrootsK]
    simp only [fld, List.append_assoc]
  rw [henv.seedB 0 (by decide), hmsg] at hout
  -- the copy to `oMsg`
  rw [← List.append_nil (copyWords _ _ _ _ _)]
  refine lea_ok (.inr (by decide)) (by show Layout.laneB 0 + (p.n + 32) < 2 ^ 31; rw [hB]; omega_using [hn32])
    fun v₁ ov₁ ev₁ => ?_
  have hsrc : v₁.gpr .t2 + BitVec.ofNat 64 0 = at' S (Layout.laneB 0 + p.n + 32) := by
    rw [BitVec.add_zero, ev₁, hbs.s2]
    show S + BitVec.ofNat 64 (Layout.laneB 0 + (p.n + 32)) = _
    rw [← Nat.add_assoc]
  have hdst : v₁.gpr .s2 + BitVec.ofNat 64 Layout.oMsg = at' S Layout.oMsg := by
    rw [ov₁.get _ (by decide), hbs.s2]
  have hw₁ : (⟨S, 65536⟩ : Region) ∈ v₁.wr := hE.scr_mem (by rw [ov₁.wr, hbs.wr])
  have hdis : Region.Disjoint ⟨at' S Layout.oMsg, p.n⟩ ⟨at' S (Layout.laneB 0 + p.n + 32), p.n⟩ :=
    disj_scr S (.inl (by rw [oMsg_eq, hB]; omega_using [hn32])) (by rw [oMsg_eq]; omega_using [hn32])
      (by rw [hB]; omega_using [hn32])
  refine copyWords_ok (t := .s2) (sr := .t2) (d₁ := 0) (d₂ := Layout.oMsg) (w := p.n / 8) (by decide) (by decide)
    (by omega_using [e8, hn32]) (by rw [oMsg_eq]; omega_using [e8, hn32])
    (by rw [hsrc]; exact hE.al (by rw [hB]; omega_using [hn32]) (by rw [hB]; omega_using [h8]))
    (by rw [hdst]; exact hE.al (by rw [oMsg_eq]; decide) (by rw [oMsg_eq]))
    ⟨by rw [hsrc, e8]; exact hE.inScr' (by rw [ov₁.wr, hbs.wr]) (by rw [hB]; omega_using [hn32]),
      by rw [hdst, e8]; exact hE.inScr (by rw [ov₁.wr, hbs.wr]) (by rw [oMsg_eq]; omega_using [hn32]),
      by rw [hsrc, hdst, e8]; exact hdis, by omega_using [e8, hn32]⟩ fun w' k' f' c' => WP.block_nil ?_
  rw [hdst, e8, ov₁.mem] at f' c'
  rw [hsrc] at c'
  have Kf : Keep [.t2, .t6] s' w' := (ov₁.keep.trans k').mono (by simp)
  refine ⟨hbs.ofFrame Kf (by decide) f' (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨⟨at' S Layout.oMsg, 64⟩, by simp [allw], Region.sub_prefix (by omega_using [hn32])⟩),
    fun r hr => by
      rw [Kf.get r (by revert hr; revert r; decide), hpres r hr, Ou.get r (by revert hr; revert r; decide),
        K₅.get r (by revert hr; revert r; decide)],
    by rw [c', hout, List.append_assoc], ?_⟩
  rw [Ou.mem] at hfr
  refine (F₅.mono fun x hx => ?_).trans ((hfr.mono fun x hx => ?_).trans (f'.mono fun x hx => ?_))
  · simp only [List.mem_singleton] at hx; subst hx; simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  · simp only [List.mem_singleton] at hx; subst hx; simp

end

/-! ## The signature, the indices and the public key -/

theorem bytesAt_addA (m : Mem) (A : Addr) (x y : Nat) :
    bytesAt m A (x + y) = bytesAt m A x ++ bytesAt m (A + BitVec.ofNat 64 x) y := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.ofNat_add, BitVec.add_assoc]

/-- The bytes of `c` strings of `L` bytes from `A`. -/
theorem bytesAt_flatA (m : Mem) (A : Addr) (L : Nat) : ∀ c,
    bytesAt m A (c * L) = (List.range c).flatMap fun t => bytesAt m (A + BitVec.ofNat 64 (t * L)) L
  | 0 => by simp [bytesAt]
  | c + 1 => by
    rw [Nat.succ_mul, bytesAt_addA, bytesAt_flatA m A L c, List.range_succ, List.flatMap_append, List.flatMap_singleton]

/-- `n`-byte strings of `scratch` from `b`. -/
theorem bytesAt_flatS (m : Mem) (S : Addr) (b n : Nat) :
    ∀ L, bytesAt m (at' S b) (L * n) = (List.range L).flatMap fun i => bytesAt m (at' S (b + i * n)) n
  | 0 => by simp [bytesAt]
  | L + 1 => by
    rw [Nat.add_mul, Nat.one_mul, Levels.bytesAt_split, bytesAt_flatS m S b n L, List.range_succ,
      List.flatMap_append, List.flatMap_singleton]

/-- The signature the trees leave at `SIG`: each tree's private key value,
then its authentication path. -/
theorem sig_eq (hn32 : p.n ≤ 32) {m : Mem} {SIG : Addr} {md sk pk a16 : List Byte} {kp : Nat}
    (h16 : a16.length = 16) (hkp : kp < 2 ^ 32) {ix : Nat → Nat}
    (hix : ∀ i < p.k, ix i = (base2b md p.a p.k).getD i 0)
    (skp : ∀ t' < p.k, ∀ j < p.n, m (SIG + BitVec.ofNat 64 (t' * tsl p + j)) =
      skv p pk a16 sk kp (t' * 2 ^ p.a + ix t') j)
    (auth : ∀ t' < p.k, ∀ r < p.a, bytesAt m (SIG + BitVec.ofNat 64 (t' * tsl p + p.n + r * p.n)) p.n =
      node p sk pk a16 kp (t' * 2 ^ (p.a - r) + sib (ix t') r) r) :
    bytesAt m SIG (p.k * tsl p) = forsSign p md sk pk (forsAdrs a16 kp) := by
  rw [bytesAt_flatA, forsSign_eq]
  refine Proof.SlhDsa.flatMap_range_congr fun i hi => ?_
  rw [forsSigPart, ← hix i hi, show tsl p = p.n + p.a * p.n by simp only [tsl]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm],
    bytesAt_addA m, bytesAt_flatA]
  congr 1
  · rw [forsSkGen, X86_64.Fors.sk_adrs h16 kp hkp]
    refine bytesAt_eq_of (Proof.SlhDsa.prf_length hn32 _ _ _) fun j hj => ?_
    rw [addr_add, show p.n + p.a * p.n = tsl p by simp only [tsl]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm],
      skp i hi j hj]
    rfl
  · refine Proof.SlhDsa.flatMap_range_congr fun r hr => ?_
    rw [addr_add, addr_add, show p.n + p.a * p.n = tsl p by simp only [tsl]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm],
      ← Nat.add_assoc]
    exact auth i hi r hr

/-- The indices `ixv` are `base_2b(md, a, k)`. -/
theorem ix_eq (hA : As p) (m : Mem) (S : Addr) :
    ∀ i < p.k, ixv m S p.a i = (base2b (mdAt p m S) p.a p.k).getD i 0 := by
  obtain ⟨ha6, ha14, -, -, -, -⟩ := hA.facts
  intro i hi
  have hlen : (mdAt p m S).length = (p.k * p.a + 7) / 8 := bytesAt_length _ _ _
  have gd : ∀ j, j < (p.k * p.a + 7) / 8 → ∀ q, q = Layout.oDigest + j →
      (m (at' S q)).toNat = ((mdAt p m S).getD j 0).toNat := fun j hj q hq => by
    rw [mdAt, bytesAt_getD _ _ (show j < p.mdLen from hj), hq, at_add]
  exact (X86_64.Fors.index_eq hlen ha14 hi (gd _ (by
      have := Nat.mul_le_mul_right p.a (show i + 1 ≤ p.k by omega_using [hi]); rw [Nat.succ_mul] at this
      omega_using [this, ha6]) _ rfl)
    (fun h => gd _ (by rw [hlen] at h; exact h) _ (by omega_using []))
    (fun h => gd _ (by rw [hlen] at h; exact h) _ (by omega_using [])) (BitVec.isLt _) (BitVec.isLt _)).symm

/-! ## The whole function -/

/-- `forsSign`, from `forsContract`'s precondition: its postcondition, with
the calling convention kept. -/
theorem fors_wp (hz : Sz p) (hA : As p) {t4 t1 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack)
    (hv1 : Verified RISCV64.target t1 (thash4Contract (famOf p) 1 p.n)) (hd1 : sdepth t1 ≤ t4Stack)
    (t4name t1name ln : String) {σ : State} (hpre : (forsContract p).pre σ) :
    WP isa (Fors.forsSign ⟨p.n, p.len⟩ p.a p.k t4name t1name ln t4 t1) σ fun s' =>
      abiPreserved σ s' ∧ (forsContract p).post σ s' := by
  obtain ⟨hR, ⟨pk, a16, hEnv⟩, hkp⟩ := hpre
  have hn32 := hz.n32
  obtain ⟨-, -, -, hk35, -, hk19⟩ := hA.facts
  generalize hS : σ.gpr .a0 = S at hR hEnv
  generalize hG : σ.gpr .a1 = SIG at hR
  have hE : Entry p σ S SIG (σ.gpr .a2).toNat pk a16 (bytesAt σ.mem (at' S Layout.oSkSeed) p.n) :=
    ⟨hz, hA, hS, hG, ofNat_of_toNat rfl, hR, hEnv, rfl, hkp⟩
  unfold Fors.forsSign
  refine WP.seq (WP.mono (front_ok hE) fun t₀ hF => ?_)
  have T0 : TL hE t₀ 0 t₀ := ⟨Base.of_front hF, by rw [hF.s5]; rfl, by rw [hF.s6, Nat.zero_mul, BitVec.add_zero],
    by rw [hF.s9, Nat.zero_mul]; rfl, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  refine WP.seq (WP.mono (trees_ok hF hv hd t4name ln T0) fun t₁ H => ?_)
  refine WP.seq (WP.mono (pk_ok hF hv1 hd1 t1name H.base) fun t₂ ⟨hb₂, hpres, hpk, hfr⟩ => ?_)
  rw [show restoreRegs 2 Fors.saved = restoreRegsAt 256 Fors.saved from rfl,
    ← List.append_nil (restoreRegsAt _ _)]
  refine restoreRegsAt_ok (by decide) (by decide) (by rw [hb₂.s2]; exact hE.al (by decide) (by decide))
    (by rw [hb₂.s2]; exact hE.inScr' hb₂.wr (by decide)) fun t₃ O₃ g₃ => WP.block_nil ?_
  have hg : ∀ i (h : i < 9), t₃.gpr (Fors.saved[i]'h) = σ.gpr (Fors.saved[i]'h) := fun i h => by
    rw [g₃ i h, hb₂.s2, ← oSave2_eq]; exact Base.saved hF hb₂ i h
  have hm : t₃.mem = t₂.mem := O₃.mem
  refine ⟨⟨fun r hr => ?_, by rw [O₃.sp, hb₂.sp], hg 8 (by decide)⟩, fun pk' a' sk' hE' hsk' => ?_⟩
  · simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [O₃.gpr _ (by decide), hb₂.keep _ (by decide)]
    · rw [O₃.gpr _ (by decide), hb₂.keep _ (by decide)]
    · exact hg 0 (by decide)
    · exact hg 1 (by decide)
    · exact hg 2 (by decide)
    · exact hg 3 (by decide)
    · exact hg 4 (by decide)
    · exact hg 5 (by decide)
    · exact hg 6 (by decide)
    · exact hg 7 (by decide)
    · rw [O₃.gpr _ (by decide), hb₂.keep _ (by decide)]
    · rw [O₃.gpr _ (by decide), hb₂.keep _ (by decide)]
  -- the postcondition
  simp only [hS] at hE' hsk' ⊢
  obtain ⟨rfl, rfl⟩ := env_unique hEnv hE'
  have e₃ : sk' = bytesAt σ.mem (at' S Layout.oSkSeed) p.n := hsk'.symm
  subst e₃
  rw [hG]
  have h16 : a16.length = 16 := env_a16 hEnv
  have hpkl : pk.length = p.n := env_pk hEnv
  have hL := sigLen_eq p
  have hkp' := hE.kp32
  have hsigF : bytesAt t₃.mem SIG p.forsSigLen =
      forsSign p (mdAt p σ.mem S) (bytesAt σ.mem (at' S Layout.oSkSeed) p.n) pk (forsAdrs a16 (σ.gpr .a2).toNat) := by
    rw [hm, bytesAt_frame hfr (fun r hr => ?_) (by have := hE.sig_fit; omega_using [this]), hL]
    · exact sig_eq hn32 h16 hkp' (ix_eq hA σ.mem S) H.skp H.auth
    · have hd' : ∀ {a m : Nat}, a + m ≤ Layout.oSigTmp → Region.Disjoint ⟨SIG, p.forsSigLen⟩ ⟨at' S a, m⟩ :=
        fun h => by
          have := hE.dSig (o := 0) (l := p.forsSigLen) (by omega_using []) h
          rwa [BitVec.add_zero] at this
      simp only [pkW, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact hd' (by rw [laneB_eq, oSigTmp_eq]; omega_using [hn32])
      · exact hd' (by rw [laneB_eq, oSigTmp_eq]; omega_using [hn32])
      · exact hd' (by rw [oW_eq, workUsed_eq, oSigTmp_eq]; decide)
      · exact hE.reg.stk_out.symm
      · exact hd' (by rw [oMsg_eq, oSigTmp_eq]; omega_using [hn32])
  have hk2 : p.k * 2 ^ p.a ≤ 2 ^ 32 := by have : (2 : Nat) ^ 19 ≤ 2 ^ 32 := by decide
                                          omega_using [hk19, this]
  refine ⟨by rw [hm]; exact hb₂.env hF, hsigF, ?_, ?_⟩
  · show bytesAt t₃.mem (at' S Layout.oMsg) p.n = forsPkFromSig p (forsSign p (mdAt p σ.mem S)
      (bytesAt σ.mem (at' S Layout.oSkSeed) p.n) pk (forsAdrs a16 (σ.gpr .a2).toNat)) (mdAt p σ.mem S) pk
      (forsAdrs a16 (σ.gpr .a2).toNat)
    rw [forsPkFromSig_forsSign hn32 hk2 _ _ _ (X86_64.Fors.forsAdrs_length h16 _),
      X86_64.Fors.roots_adrs h16 _ hkp', ← (FamOk.of_fam7 hz.fam).tw.T _ _ _ hpkl (VG.Proof.SlhDsa.fld_length h16 _ _ _ _),
      hm, hpk, bytesAt_flatS]
    rw [Proof.SlhDsa.flatMap_range_congr fun i hi => H.roots i hi]
  · rw [hm]
    refine (hF.frame.sub fun r hr => ?_).trans (hb₂.frame.sub (allw_sub hz S SIG σ.sp))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨at' S Layout.oVars, 4 * Layout.frameLen⟩, by simp [changes], Offset.sub S (by decide) (by decide)⟩
    · exact ⟨⟨at' S Layout.oFidx, 280⟩, by simp [changes], Region.sub_prefix (by omega_using [hk35])⟩

/-- The first part of `Verified`: from every state of the precondition,
`forsSign`, calling `levels` and a `thash` of four lanes that meets
`thash4Contract (famOf p) 4 p.n`, and a single-lane `thash` that meets
`thash4Contract (famOf p) 1 p.n`, each with at most `t4Stack` bytes of
stack, returns, keeping what the calling convention keeps, in a state of
the postcondition. -/
theorem fors_correct (hz : Sz p) (hA : As p) {t4 t1 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack)
    (hv1 : Verified RISCV64.target t1 (thash4Contract (famOf p) 1 p.n)) (hd1 : sdepth t1 ≤ t4Stack)
    (t4name t1name ln : String) :
    ∀ s, (forsContract p).pre s → ∃ t s',
      Exec isa (Fors.forsSign ⟨p.n, p.len⟩ p.a p.k t4name t1name ln t4 t1) s t s' ∧ abiPreserved s s' ∧
        (forsContract p).post s s' :=
  fun _ h => by
    obtain ⟨t, s', e, abi, post⟩ := fors_wp hz hA hv hd hv1 hd1 t4name t1name ln h
    exact ⟨t, s', e, abi, post⟩

/-- The stack `forsSign` takes: its `thash`es'. -/
theorem fors_sdepth (L : Layout) (a k : Nat) (t4name t1name ln : String) (t4 t1 : Prog isa) :
    sdepth (Fors.forsSign L a k t4name t1name ln t4 t1) = max (sdepth t4) (sdepth t1) := by
  simp only [Fors.forsSign, Fors.treeBody, Fors.subtreeBody, Fors.leafBody, Fors.subtreeHeights, Fors.topHeights,
    Fors.pkFors, Fors.indices, thashCall, sdepth, Levels.levels_sdepth, Fors.copyLoopW, Fors.treeStart, zeroBytesL,
    Fors.caps]
  split <;> simp only [sdepth, Levels.levels_sdepth, Nat.zero_max, Nat.max_zero, Nat.max_self]

end VG.Proof.SlhDsa.RISCV64.ForsSign
