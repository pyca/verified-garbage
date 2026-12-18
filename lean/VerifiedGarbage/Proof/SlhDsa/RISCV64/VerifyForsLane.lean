module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyForsBase
import VerifiedGarbage.Proof.SlhDsa.RISCV64.WotsChain
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on RISC-V, `forsPk`: the lanes, their leaves, and a call of `thash` of four lanes

A lane's state (`Lane`): its index register, its address's fields
(`FORS_TREE`, `kp`, the height, the index) and its node. The block of a
lane's leaf in `forsLeaves` (`leafLane_ok`): its index `t·2^a + I t` of its
tree `t`, its fields, its message the tree's private key value, read a byte
at a time from the signature. A call of `thash` of four lanes on the lanes
`A` (`th4_ok`), and the leaves (`forsLeaves_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.ForsPk

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Shake (layout)
open VG.Proof.SlhDsa (adrsOf)

variable {p : Params}

/-! ## The lanes' index registers -/

theorem idx_mem : ∀ k' < 4, Verify.idxReg k' ∈ [Reg.s7, .s8, .s9, .s10] := by decide

theorem idx_ne : ∀ j < 4, ∀ k < 4, j ≠ k → Verify.idxReg j ≠ Verify.idxReg k := by decide

/-- A register outside `s7`–`s10` is no lane's index register. -/
theorem not_idx {k' : Nat} (hk : k' < 4) {r : Reg} (hr : r ∉ [Reg.s7, .s8, .s9, .s10] := by decide) :
    r ≠ Verify.idxReg k' :=
  fun e => hr (e ▸ idx_mem k' hk)

/-- A lane's index register is outside a list without `s7`–`s10`. -/
theorem idx_nmem {k' : Nat} (hk : k' < 4) {L : List Reg}
    (hL : ∀ r ∈ [Reg.s7, .s8, .s9, .s10], r ∉ L := by decide) : Verify.idxReg k' ∉ L :=
  hL _ (idx_mem k' hk)

/-- The registers a lane's blocks change, but its index register. -/
abbrev baseR : List Reg := [.t0, .t2, .t3, .t4, .t5, .t6, .a4, .a5, .a6, .a7]

/-- The registers a lane's blocks change. -/
abbrev laneRegs (k' : Nat) : List Reg := baseR ++ [Verify.idxReg k']

theorem keep_idx {k' : Nat} {t t₁ t₂ t₃ : State} {v : BitVec 64} (ka : Keep baseR t t₁)
    (u : Upd t₁ t₂ (Verify.idxReg k') v) (kb : Keep baseR t₂ t₃) : Keep (laneRegs k') t t₃ :=
  ⟨fun r hr => by
      have h1 : r ∉ baseR := fun h => hr (List.mem_append_left _ h)
      have h2 : r ≠ Verify.idxReg k' := fun h => hr (List.mem_append_right _ (by rw [h]; exact List.mem_singleton_self _))
      rw [kb.get r h1, u.other r h2, ka.get r h1],
    by rw [kb.rd, u.rd, ka.rd], by rw [kb.wr, u.wr, ka.wr], by rw [kb.sp, u.sp, ka.sp]⟩

theorem fr_lane {k' : Nat} (hk : k' < 4) : ∀ r ∈ FR, r ∉ laneRegs k' := by
  intro r hr h
  rcases List.mem_append.mp h with h | h
  · exact (by decide : ∀ r ∈ FR, r ∉ baseR) r hr h
  · rw [List.mem_singleton] at h; subst h
    exact (by decide : ∀ r ∈ [Reg.s7, .s8, .s9, .s10], r ∉ FR) _ (idx_mem k' hk) hr

theorem not_lane {k' : Nat} (hk : k' < 4) {r : Reg} (h₁ : r ∉ baseR := by decide)
    (h₂ : r ∉ [Reg.s7, .s8, .s9, .s10] := by decide) : r ∉ laneRegs k' := fun h => by
  rcases List.mem_append.mp h with h | h
  · exact h₁ h
  · rw [List.mem_singleton] at h; exact h₂ (h ▸ idx_mem k' hk)

theorem idx_not_lane {i j : Nat} (hi : i < 4) (hj : j < 4) (e : i ≠ j) : Verify.idxReg i ∉ laneRegs j := fun h => by
  rcases List.mem_append.mp h with h | h
  · exact (idx_nmem (L := baseR) hi) h
  · rw [List.mem_singleton] at h; exact idx_ne i hi j hj e h

/-! ## Bytes of `scratch` -/

/-- Four fields of 4 bytes, each written after the one before. -/
theorem fld4 {m₁ m₂ m₃ m₄ : Mem} {S : Addr} {d : Nat} (hd : d + 16 ≤ 65536) {A B C D : List Byte}
    (f₂ : Frame [⟨at' S (d + 4), 4⟩] m₁ m₂) (f₃ : Frame [⟨at' S (d + 8), 4⟩] m₂ m₃)
    (f₄ : Frame [⟨at' S (d + 12), 4⟩] m₃ m₄)
    (b₁ : bytesAt m₁ (at' S d) 4 = A) (b₂ : bytesAt m₂ (at' S (d + 4)) 4 = B)
    (b₃ : bytesAt m₃ (at' S (d + 8)) 4 = C) (b₄ : bytesAt m₄ (at' S (d + 12)) 4 = D) :
    bytesAt m₄ (at' S d) 16 = A ++ (B ++ (C ++ D)) := by
  have e₃ : bytesAt m₄ (at' S (d + 8)) 4 = C := (Wots4.keepScr f₄ (by omega) (by omega) (by omega)).trans b₃
  have e₂ : bytesAt m₄ (at' S (d + 4)) 4 = B :=
    (Wots4.keepScr f₄ (by omega) (by omega) (by omega)).trans ((Wots4.keepScr f₃ (by omega) (by omega) (by omega)).trans b₂)
  have e₁ : bytesAt m₄ (at' S d) 4 = A := (Wots4.keepScr f₄ (by omega) (by omega) (by omega)).trans
    ((Wots4.keepScr f₃ (by omega) (by omega) (by omega)).trans ((Wots4.keepScr f₂ (by omega) (by omega) (by omega)).trans b₁))
  rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl, Wots4.bytesAt_split, Wots4.bytesAt_split, Wots4.bytesAt_split,
    show d + 4 + 4 = d + 8 by omega, show d + 8 + 4 = d + 12 by omega, e₁, e₂, e₃, b₄]

/-- The first two fields of 16 bytes. -/
theorem split16 {m : Mem} {S : Addr} {d : Nat} {A B C D : List Byte} (hA : A.length = 4) (hB : B.length = 4)
    (h : bytesAt m (at' S d) 16 = A ++ (B ++ (C ++ D))) :
    bytesAt m (at' S d) 4 = A ∧ bytesAt m (at' S (d + 4)) 4 = B := by
  rw [show (16 : Nat) = 4 + 12 from rfl, Wots4.bytesAt_split] at h
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [bytesAt_length, hA])
  rw [show (12 : Nat) = 4 + 8 from rfl, Wots4.bytesAt_split] at h₂
  exact ⟨h₁, (List.append_inj h₂ (by rw [bytesAt_length, hB])).1⟩

/-- Lane `k`'s tail: past its `PK.seed` and `a16`. -/
abbrev tailA (p : Params) (S : Addr) (k : Nat) : Region := ⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩

theorem tailA_safe (hz : Sz p) (S : Addr) {k : Nat} (hk : k < 4) :
    ∀ r ∈ [tailA p S k], ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l := fun r hr => by
  have := hz.n32
  simp only [List.mem_singleton] at hr; subst hr
  exact ⟨_, _, rfl, .inr (.inr (.inl ⟨k, hk, Nat.le_refl _, by simp only [Layout.strideA]; omega⟩))⟩

/-- A range of lane `k`'s tail is in it. -/
theorem sub_tail (S : Addr) {k x l : Nat} (h₁ : 16 ≤ x) (h₂ : x + l ≤ Layout.strideA - p.n) (hn : p.n ≤ 32) :
    ∀ r ∈ [(⟨at' S (Layout.laneA k + p.n + x), l⟩ : Region)], ∃ R ∈ [tailA p S k], Region.Sub r R := fun r hr => by
  simp only [List.mem_singleton] at hr; subst hr
  exact ⟨_, List.mem_singleton_self _, Offset.sub S (by omega) (by simp only [Layout.strideA] at h₂ ⊢; omega)⟩

/-! ## A lane -/

/-- A lane's fields: the type, `kp`, the height, the index. -/
abbrev ufld (ty kp z i : Nat) : List Byte := toByte ty 4 ++ (toByte kp 4 ++ (toByte z 4 ++ toByte i 4))

/-- Lane `k'` at height `z`, index `i`, node `X`. -/
structure Lane (p : Params) (S : Addr) (kp z i : Nat) (X : List Byte) (t : State) (k' : Nat) : Prop where
  idx : t.gpr (Verify.idxReg k') = BitVec.ofNat 64 i
  fld : bytesAt t.mem (at' S (Layout.laneA k' + p.n + 16)) 16 = ufld 3 kp z i
  msg : bytesAt t.mem (at' S (Layout.laneA k' + p.n + 32)) p.n = X

/-- Lane `j`'s facts past a step that writes only lane `k`'s tail and keeps `j`'s index register. -/
theorem Lane.keep {S : Addr} {kp z i : Nat} {X : List Byte} {t t' : State} {j k : Nat} (hn : p.n ≤ 32)
    (h : Lane p S kp z i X t j) (hj : j < 4) (hk : k < 4) (hjk : j ≠ k)
    (hr : t'.gpr (Verify.idxReg j) = t.gpr (Verify.idxReg j))
    (hf : Frame [tailA p S k] t.mem t'.mem) : Lane p S kp z i X t' j := by
  have := laneA_eq j
  have := laneA_eq k
  refine ⟨by rw [hr, h.idx], ?_, ?_⟩
  · rw [Wots4.keepScr hf (by simp only [Layout.strideA]; omega) (by simp only [Layout.strideA]; omega) (by omega), h.fld]
  · rw [Wots4.keepScr hf (by simp only [Layout.strideA]; omega) (by simp only [Layout.strideA]; omega) (by omega), h.msg]

/-- Lane `j`'s message for `thash`: `PK.seed`, `a16`, the fields, `M`. -/
theorem lane_msg {m : Mem} {S : Addr} {pk a : List Byte} (henv : Env p m S pk a) {j : Nat} (hj : j < 4)
    {fl M : List Byte} {L : Nat} (hf : bytesAt m (at' S (Layout.laneA j + p.n + 16)) 16 = fl)
    (hM : bytesAt m (at' S (Layout.laneA j + p.n + 32)) L = M) :
    bytesAt m (at' S (Layout.laneA j)) (p.n + 32 + L) = pk ++ a ++ fl ++ M := by
  rw [show p.n + 32 + L = p.n + (16 + (16 + L)) by omega, Wots4.bytesAt_split, Wots4.bytesAt_split,
    Wots4.bytesAt_split, henv.adrsA j hj, show Layout.laneA j + p.n + 16 + 16 = Layout.laneA j + p.n + 32 by omega,
    hf, hM, henv.seedA j hj]
  simp only [List.append_assoc]

/-! ## A lane's leaf -/

/-- Lane `k`'s leaf index in the group from `t₀`. -/
abbrev lOf (p : Params) (I : Nat → Nat) (t₀ k' : Nat) : Nat := tOf p t₀ k' * 2 ^ p.a + I (tOf p t₀ k')

/-- Lane `k`'s private key value. -/
abbrev skOf (p : Params) (m : Mem) (sig : Addr) (t₀ k' : Nat) : List Byte :=
  bytesAt m (sig + BitVec.ofNat 64 (sigOff p (tOf p t₀ k'))) p.n

/-- The block of lane `k`'s leaf. -/
abbrev leafL (p : Params) (k' : Nat) : List Instr :=
  Verify.treeT p k' ++
    [.shift .sll .d .t3 .t2 3, .add .t3 .t3 .s2, .load .d .t3 .t3 Layout.oFidx, .shift .sll .d .t5 .t2 p.a,
      .add (Verify.idxReg k') .t3 .t5] ++ Verify.treeSig p ++
    setField .s2 (Layout.laneA k' + (layout p).adrsOff + 16) 3 ++
    setFieldR .s2 (Layout.laneA k' + (layout p).adrsOff + 20) .s3 ++
    setField .s2 (Layout.laneA k' + (layout p).adrsOff + 24) 0 ++
    setFieldR .s2 (Layout.laneA k' + (layout p).adrsOff + 28) (Verify.idxReg k') ++
    copyWordsU .s2 (Layout.laneA k' + (layout p).msgOff) .t4 0 (p.n / 8)

theorem shl_ofNat (x k : Nat) : BitVec.ofNat 64 x <<< k = BitVec.ofNat 64 (x * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat}

theorem leafLane_ok (hF : FP p) (hIa : ∀ i < p.k, I i < 2 ^ p.a) {k' t₀ : Nat} (hk' : k' < 4)
    (ht₀ : t₀ < 2 ^ 32) {t : State} (hK : FK p σ S sig pk a I t) (h5 : t.gpr .s5 = BitVec.ofNat 64 t₀)
    {is : List Instr} {Q : State → Prop}
    (K : ∀ t', Keep (laneRegs k') t t' → Frame [tailA p S k'] t.mem t'.mem →
      Lane p S (σ.gpr .a2).toNat 0 (lOf p I t₀ k') (skOf p σ.mem sig t₀ k') t' k' → WP isa (.block is) t' Q) :
    WP isa (.block (leafL p k' ++ is)) t Q := by
  have hn32 := hF.n32
  have hn8 := hF.n8
  have hn16 := hF.n16
  have hk35 := hF.k35
  have ha14 := hF.a14
  have hL := laneA_eq k'
  have hw := hK.wS
  obtain ⟨T, eT⟩ : ∃ T, T = tOf p t₀ k' := ⟨_, rfl⟩
  have hT : T < p.k := by rw [eT]; exact tOf_lt hF _ _
  have hIT := hIa T hT
  have hLT := hF.leaf hT hIT
  simp only [leafL, layout, Layout.adrsOff, Layout.msgOff, List.append_assoc, List.cons_append, List.nil_append]
  refine treeT_ok hF hk' ht₀ h5 fun t₁ o₁ e₁ => ?_
  rw [← eT] at e₁
  refine wp_sll (by decide) fun t₂ u₂ => wp_add fun t₃ u₃ => ?_
  have g₂ : t₂.gpr .s2 = S := by rw [u₂.other _ (by decide), o₁.get _ (by decide), hK.s2]
  have ha₃ : t₃.gpr .t3 + BitVec.ofNat 64 Layout.oFidx = at' S (Layout.oFidx + 8 * T) := by
    rw [u₃.gpr, u₂.gpr, g₂, e₁, shl_ofNat, BitVec.add_comm _ S, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
      show T * 2 ^ 3 + Layout.oFidx = Layout.oFidx + 8 * T by rw [oFidx_eq]; omega]
  have hm₃ : t₃.mem = t.mem := by rw [u₃.mem, u₂.mem, o₁.mem]
  refine wp_ld (by rw [oFidx_eq]; decide) ha₃ (hK.al (by rw [oFidx_eq]; omega) (by rw [oFidx_eq]; omega))
    (by rw [u₃.rd, u₂.rd, o₁.rd, u₃.wr, u₂.wr, o₁.wr]; exact in_scr' hw (by rw [oFidx_eq]; omega)) fun t₄ u₄ => ?_
  refine wp_sll (by omega) fun t₅ u₅ => wp_add fun t₆ u₆ => ?_
  have ka : Keep baseR t t₅ :=
    ((o₁.trans ((upd_only u₂).trans ((upd_only u₃).trans ((upd_only u₄).trans (upd_only u₅))))).mono (by decide)).keep
  have hx₆ : t₆.gpr (Verify.idxReg k') = BitVec.ofNat 64 (lOf p I t₀ k') := by
    rw [u₆.gpr, u₅.other _ (by decide), u₄.gpr, hm₃, hK.fidx T hT, u₅.gpr, u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), e₁, shl_ofNat, BitVec.ofNat_add_ofNat, Nat.add_comm, eT]
  have h2₆ : t₆.gpr .t2 = BitVec.ofNat 64 T := by
    rw [u₆.other .t2 (not_idx hk'), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), e₁]
  have hg₆ : ∀ r ∈ FR, t₆.gpr r = t.gpr r := fun r hr => by
    rw [u₆.other r (not_idx hk' (by revert hr; revert r; decide)), ka.get r (by revert hr; revert r; decide)]
  refine treeSig_ok hF h2₆ (by rw [hg₆ .s4 (by decide), hK.s4]) fun t₇ o₇ e₇ => ?_
  have kb₇ : Keep baseR t₆ t₇ := o₇.keep.mono (by decide)
  have hb₇ : t₇.gpr .s2 = S := by rw [kb₇.get .s2 (by decide), hg₆ .s2 (by decide), hK.s2]
  have hw₇ : (⟨S, 65536⟩ : Region) ∈ t₇.wr := by rw [kb₇.wr, u₆.wr, ka.wr]; exact hw
  have hlo : (BitVec.ofNat 64 (lOf p I t₀ k')).toNat = lOf p I t₀ k' := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show tOf p t₀ k' * 2 ^ p.a + I (tOf p t₀ k') < 2 ^ 64 by rw [← eT]; omega)
  have hal : ∀ x, x ≤ 28 → x % 4 = 0 → (t₇.gpr .s2 + BitVec.ofNat 64 (Layout.laneA k' + p.n + x)).toNat % 4 = 0 :=
    fun x h₁ h₂ => by rw [hb₇]; exact hK.al4 (by omega) (by omega)
  refine setField_ok (b := .s2) (by decide) (by omega) (hal 16 (by decide) (by decide))
    (by rw [hb₇]; exact in_scr hw₇ (by omega)) fun t₈ f₈ => ?_
  have hb₈ : t₈.gpr .s2 = S := by rw [f₈.keep.get .s2 (by decide), hb₇]
  have hw₈ : (⟨S, 65536⟩ : Region) ∈ t₈.wr := by rw [f₈.keep.wr]; exact hw₇
  have hkp₈ : t₈.gpr .s3 = σ.gpr .a2 := by
    rw [f₈.keep.get .s3 (by decide), kb₇.get .s3 (by decide), hg₆ .s3 (by decide), hK.s3]
  refine setFieldR_ok (b := .s2) (r := .s3) (by decide) (by decide) (by omega)
    (by rw [hb₈]; exact in_scr hw₈ (by omega)) fun t₉ f₉ => ?_
  have hb₉ : t₉.gpr .s2 = S := by rw [f₉.keep.get .s2 (by decide), hb₈]
  have hw₉ : (⟨S, 65536⟩ : Region) ∈ t₉.wr := by rw [f₉.keep.wr]; exact hw₈
  refine setField_ok (b := .s2) (by decide) (by omega)
    (by rw [hb₉, ← hb₇]; exact hal 24 (by decide) (by decide)) (by rw [hb₉]; exact in_scr hw₉ (by omega))
    fun t₁₀ f₁₀ => ?_
  have hb₁₀ : t₁₀.gpr .s2 = S := by rw [f₁₀.keep.get .s2 (by decide), hb₉]
  have hw₁₀ : (⟨S, 65536⟩ : Region) ∈ t₁₀.wr := by rw [f₁₀.keep.wr]; exact hw₉
  have hk₁₀ : Keep baseR t₆ t₁₀ := (kb₇.trans (f₈.keep.trans (f₉.keep.trans f₁₀.keep))).mono (by decide)
  have hx₁₀ : t₁₀.gpr (Verify.idxReg k') = BitVec.ofNat 64 (lOf p I t₀ k') := by
    rw [hk₁₀.get _ (idx_nmem hk'), hx₆]
  refine setFieldR_ok (b := .s2) (r := Verify.idxReg k') (by decide) (not_idx hk').symm (by omega)
    (by rw [hb₁₀]; exact in_scr hw₁₀ (by omega)) fun t₁₁ f₁₁ => ?_
  have hb₁₁ : t₁₁.gpr .s2 = S := by rw [f₁₁.keep.get .s2 (by decide), hb₁₀]
  have hw₁₁ : (⟨S, 65536⟩ : Region) ∈ t₁₁.wr := by rw [f₁₁.keep.wr]; exact hw₁₀
  have e₈ := f₈.frame; have e₉ := f₉.frame; have e₁₀ := f₁₀.frame; have e₁₁ := f₁₁.frame
  have b₈ := f₈.bytes; have b₉ := f₉.bytes; have b₁₀ := f₁₀.bytes; have b₁₁ := f₁₁.bytes
  rw [hb₇] at e₈ b₈
  rw [hb₈] at e₉ b₉
  rw [hkp₈] at b₉
  rw [hb₉] at e₁₀ b₁₀
  rw [hb₁₀] at e₁₁ b₁₁
  rw [hx₁₀, hlo] at b₁₁
  have hm₇ : t₇.mem = t.mem := by rw [o₇.mem, u₆.mem, u₅.mem, u₄.mem, hm₃]
  rw [hm₇] at e₈
  have kc : Keep baseR t₆ t₁₁ := (hk₁₀.trans f₁₁.keep).mono (by decide)
  have FW : Frame [tailA p S k'] t.mem t₁₁.mem :=
    (((e₈.sub (sub_tail S (x := 16) (by omega) (by simp only [Layout.strideA]; omega) hn32)).trans
      (e₉.sub (sub_tail S (x := 20) (by omega) (by simp only [Layout.strideA]; omega) hn32))).trans
      (e₁₀.sub (sub_tail S (x := 24) (by omega) (by simp only [Layout.strideA]; omega) hn32))).trans
      (e₁₁.sub (sub_tail S (x := 28) (by omega) (by simp only [Layout.strideA]; omega) hn32))
  have hK₁₁ : FK p σ S sig pk a I t₁₁ :=
    hK.step hF (fr_lane hk') (keep_idx ka u₆ kc) FW (tailA_safe hF.sz S hk')
  have h4₁₁ : t₁₁.gpr .t4 = sig + BitVec.ofNat 64 (sigOff p T) := by
    rw [f₁₁.keep.get .t4 (by decide), f₁₀.keep.get .t4 (by decide), f₉.keep.get .t4 (by decide),
      f₈.keep.get .t4 (by decide), e₇]
  have hsl := forsSig_le hT (j := 0) (Nat.zero_le _)
  have hso : sigOff p T + p.n ≤ p.forsSigLen := by simp only [sigOff]; omega
  have e8 : 8 * (p.n / 8) = p.n := by omega
  refine copyWordsU_ok (t := .s2) (sr := .t4) (d₂ := Layout.laneA k' + (p.n + 32)) (d₁ := 0) (w := p.n / 8)
    (by decide) (by decide) (by omega) (by omega)
    (by rw [hb₁₁]; exact hK.al (by omega) (by omega))
    ⟨by rw [h4₁₁, BitVec.add_zero, e8]; exact hK₁₁.inSig hso (by omega),
      by rw [hb₁₁]; exact in_scr hw₁₁ (by omega),
      by rw [hb₁₁, h4₁₁, BitVec.add_zero, e8]; exact hK₁₁.dsig hso (by omega), by omega⟩
    fun t₁₂ k₁₂ f₁₂ c₁₂ => ?_
  rw [hb₁₁, e8, show Layout.laneA k' + (p.n + 32) = Layout.laneA k' + p.n + 32 by omega] at f₁₂ c₁₂
  rw [h4₁₁, BitVec.add_zero, hK₁₁.sigB hF.sz hso] at c₁₂
  have dS : Layout.laneA k' + p.n + 16 + 16 ≤ 65536 := by omega
  have fl : bytesAt t₁₁.mem (at' S (Layout.laneA k' + p.n + 16)) 16 = ufld 3 (σ.gpr .a2).toNat 0 (lOf p I t₀ k') :=
    fld4 (by omega) (by rw [show Layout.laneA k' + p.n + 16 + 4 = Layout.laneA k' + p.n + 20 by omega]; exact e₉)
      (by rw [show Layout.laneA k' + p.n + 16 + 8 = Layout.laneA k' + p.n + 24 by omega]; exact e₁₀)
      (by rw [show Layout.laneA k' + p.n + 16 + 12 = Layout.laneA k' + p.n + 28 by omega]; exact e₁₁)
      b₈ (by rw [show Layout.laneA k' + p.n + 16 + 4 = Layout.laneA k' + p.n + 20 by omega]; exact b₉)
      (by rw [show Layout.laneA k' + p.n + 16 + 8 = Layout.laneA k' + p.n + 24 by omega]; exact b₁₀)
      (by rw [show Layout.laneA k' + p.n + 16 + 12 = Layout.laneA k' + p.n + 28 by omega]; exact b₁₁)
  refine K t₁₂ (keep_idx ka u₆ ((kc.trans k₁₂).mono (by decide)))
    (FW.trans (f₁₂.sub (sub_tail S (x := 32) (by omega) (by simp only [Layout.strideA]; omega) hn32))) ⟨?_, ?_, ?_⟩
  · rw [k₁₂.get _ (idx_nmem hk'), f₁₁.keep.get _ (idx_nmem hk'), hx₁₀]
  · rw [Wots4.keepScr f₁₂ (by omega) (by omega) (by omega), fl]
  · rw [c₁₂, skOf, ← eT]

end

/-! ## The roots -/

/-- Tree `T`'s node at height `z` on the path from its leaf, from the signature at `sig`. -/
def rootZ (p : Params) (m : Mem) (sig : Addr) (pk a : List Byte) (kp : Nat) (I : Nat → Nat) (T z : Nat) :
    List Byte :=
  Proof.SlhDsa.path p pk a 3 kp (T * 2 ^ p.a + I T)
    (bytesAt m (sig + BitVec.ofNat 64 (sigOff p T + p.n)) (p.a * p.n)) z
    (F p pk (adrsOf a 3 kp 0 (T * 2 ^ p.a + I T)) (bytesAt m (sig + BitVec.ofNat 64 (sigOff p T)) p.n))

theorem laneB0_eq : Layout.laneB 0 = 3488 := rfl

/-- Tree `c`'s root's place in lane 0 of `B`. -/
abbrev rootAt (p : Params) (S : Addr) (c : Nat) : Addr := at' S (Layout.laneB 0 + p.n + 32 + c * p.n)

/-- The roots of the trees below `N`. -/
def RT (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (I : Nat → Nat) (N : Nat) (m : Mem) : Prop :=
  ∀ c < p.k, c < N → bytesAt m (rootAt p S c) p.n = rootZ p σ.mem sig pk a (σ.gpr .a2).toNat I c p.a

theorem root_le {c : Nat} (hc : c < p.k) : c * p.n + p.n ≤ p.k * p.n := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc

/-- The region of the roots. -/
abbrev rootsR (p : Params) (S : Addr) : Region := ⟨at' S (Layout.laneB 0 + p.n + 32), p.k * p.n⟩

/-- The roots past a frame apart from them. -/
theorem RT.keep {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat} {N : Nat} {m m' : Mem}
    (hF : FP p) {W : List Region} (h : RT p σ S sig pk a I N m) (hf : Frame W m m')
    (hW : ∀ r ∈ W, Region.Disjoint (rootsR p S) r) : RT p σ S sig pk a I N m' := fun c hc hN => by
  have := root_le hc
  have hn := hF.n32
  have hkn := hF.kn
  have e : bytesAt m' (rootAt p S c) p.n = bytesAt m (rootAt p S c) p.n :=
    bytesAt_frame hf (fun r hr => (hW r hr).sub_left (Offset.sub S (by omega) (by omega))) (by omega)
  rw [e]; exact h c hc hN

theorem roots_tail (hF : FP p) (S : Addr) {k : Nat} (hk : k < 4) :
    ∀ r ∈ [tailA p S k], Region.Disjoint (rootsR p S) r := fun r hr => by
  have hn := hF.n32
  have hkn := hF.kn
  simp only [List.mem_singleton] at hr; subst hr
  simp only [tailA, rootsR, laneB0_eq, laneA_eq, Layout.strideA]
  exact disj_scr S (by omega) (by omega) (by omega)

theorem roots_t4ch (hF : FP p) {S sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) :
    ∀ r ∈ Wots4.t4ch p.n S Layout.oA Layout.strideA sp, Region.Disjoint (rootsR p S) r := by
  have hn := hF.n32
  have hkn := hF.kn
  intro r hr
  simp only [Wots4.t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
  · simp only [rootsR, laneB0_eq, Layout.oA, Layout.strideA]
    exact disj_scr S (by omega) (by omega) (by omega)
  · simp only [rootsR, laneB0_eq, oW_eq, workUsed]
    exact disj_scr S (by omega) (by omega) (by omega)
  · exact (hstk.sub_right (sub_scr S (by rw [laneB0_eq]; omega))).symm

/-! ## A call of `thash` of four lanes on the lanes `A` -/

/-- A range of `scratch` apart from the outputs of the lanes `A` and from `work`. -/
def Apart (p : Params) (o l : Nat) : Prop :=
  o + l ≤ 65536 ∧ (∀ j < 4, o + l ≤ Layout.laneA j + p.n + 32 ∨ Layout.laneA j + p.n + 32 + p.n ≤ o) ∧
    (o + l ≤ Layout.oW ∨ Layout.oW + workUsed ≤ o)

theorem t4ch_keep (hF : FP p) {S sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) {m m' : Mem}
    (hf : Frame (Wots4.t4ch p.n S Layout.oA Layout.strideA sp) m m') {o l : Nat} (h : Apart p o l) :
    bytesAt m' (at' S o) l = bytesAt m (at' S o) l := by
  have hn := hF.n32
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine bytesAt_frame hf (fun r hr => ?_) (by omega)
  simp only [Wots4.t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
  · have := h₂ j hj
    simp only [laneA_eq, Layout.oA, Layout.strideA] at this ⊢
    exact disj_scr S (by omega) h₁ (by omega)
  · exact disj_scr S (by simp only [oW_eq, workUsed] at h₃ ⊢; omega) h₁ (by simp only [oW_eq, workUsed]; omega)
  · exact (hstk.sub_right (sub_scr S h₁)).symm

theorem apart_fld (hF : FP p) {k : Nat} (hk : k < 4) : Apart p (Layout.laneA k + p.n + 16) 16 := by
  have hn := hF.n32
  refine ⟨by rw [laneA_eq]; omega, fun j hj => ?_, .inl (by rw [laneA_eq, oW_eq]; omega)⟩
  simp only [laneA_eq]; omega

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat}

/-- A call of `thash` of four lanes on the lanes `A`, with messages of `len`
bytes: each output, at `n + 32` in its lane, is the tweakable hash of the
lane's message with the key `PK.seed`. -/
theorem th4_ok (hF : FP p) {t4 : Prog isa} (hv : Wots4.T4Ok p t4) (hd : sdepth t4 ≤ t4Stack) (name : String)
    {len : Nat} (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ 128) (hlo : (famOf p).LenOk p.n len)
    {t : State} (hx : FK p σ S sig pk a I t) {Q : State → Prop}
    (k : ∀ t', FK p σ S sig pk a I t' → (∀ r ∈ preserved, t'.gpr r = t.gpr r) →
      (∀ j < 4, bytesAt t'.mem (at' S (Layout.laneA j + p.n + 32)) p.n =
        (famOf p).th pk (bytesAt t.mem (at' S (Layout.laneA j)) len) p.n) →
      Frame (Wots4.t4ch p.n S Layout.oA Layout.strideA σ.sp) t.mem t'.mem → Q t') :
    WP isa (thashCall (layout p) name t4 Layout.oA Layout.strideA len) t Q := by
  have hn := hF.n32
  have hn16 := hF.n16
  refine WP.seq (WP.mono (XmssPk.targs1_ok hF.sz (o := Layout.oA) (st := Layout.strideA) (.inl ⟨rfl, rfl⟩) hll hx.s2)
    fun u hu => ?_)
  obtain ⟨ou, u0, u1, u2, u3, u4⟩ := hu
  have xu : FK p σ S sig pk a I u := hx.regs hF (by decide) ou.keep ou.mem
  have hkey : bytesAt u.mem (at' S Layout.oA) p.n = pk := xu.env.seedA 0 (by decide)
  refine Wots4.t4call_ok hv hd name (s := u) (S := S) (o := Layout.oA) (st := Layout.strideA) (len := len)
    xu.wS xu.fit xu.reg.scr_al (.inl ⟨rfl, rfl⟩) u0 u1 u2 u3 u4 hlp hlm hll
    (by simp only [Layout.strideA]; omega) hlo
    (by rw [xu.sp]; exact xu.reg.sp_al) (by rw [xu.sp]; exact xu.reg.sp_le) (by rw [xu.sp]; exact xu.reg.stk_scr)
    (by rw [hkey]; exact xu.env.ready) fun t' h₁ h₂ h₃ h₄ h₆ h₇ => ?_
  rw [hkey, ou.mem] at h₆
  rw [ou.mem, xu.sp] at h₇
  have hW : ∀ r ∈ Wots4.t4ch p.n S Layout.oA Layout.strideA σ.sp,
      (∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) ∨ r = below σ.sp t4Stack := by
    intro r hr
    simp only [Wots4.t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
    · refine .inl ⟨_, _, rfl, .inr (.inr (.inl ⟨j, hj, ?_, ?_⟩))⟩ <;>
        simp only [laneA_eq, Layout.oA, Layout.strideA] <;> omega
    · exact .inl ⟨_, _, rfl, .inl ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
    · exact .inr rfl
  have hpu : ∀ r ∈ preserved, t'.gpr r = t.gpr r := fun r hr => by
    rw [h₄ r hr]; exact ou.get _ (by revert hr; revert r; decide)
  refine k t' (hx.ofFrame hF (h₁.trans ou.rd) (h₂.trans ou.wr) (h₃.trans ou.sp)
      (fun r hr => hpu r (by revert hr; revert r; decide)) h₇ hW) hpu (fun j hj => ?_) h₇
  have e := h₆ j hj
  rw [show Layout.oA + j * Layout.strideA = Layout.laneA j by simp only [laneA_eq, Layout.oA, Layout.strideA]; omega]
    at e
  exact e

end

/-! ## The leaves -/

/-- A group from `t₀` at height `z`: each lane's node `X k`, its index `⌊L / 2^z⌋`, and the roots of the trees before it. -/
structure GS (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (I : Nat → Nat) (t₀ z : Nat)
    (X : Nat → List Byte) (t : State) : Prop where
  fk : FK p σ S sig pk a I t
  s5 : t.gpr .s5 = BitVec.ofNat 64 t₀
  lanes : ∀ k' < 4, Lane p S (σ.gpr .a2).toNat z (lOf p I t₀ k' / 2 ^ z) (X k') t k'
  roots : RT p σ S sig pk a I t₀ t.mem

theorem idx_preserved {k' : Nat} (hk : k' < 4) : Verify.idxReg k' ∈ preserved := by
  have := idx_mem k' hk
  revert this; generalize Verify.idxReg k' = r; revert r; decide

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat}

/-- What `thash` of four lanes leaves of the lanes `A`, past the call: the
index registers and fields as they were, the node the tweakable hash. -/
theorem lane_call (hF : FP p) {t t' : State} {kp z i : Nat} {k' : Nat} (hk : k' < 4)
    (hx : FK p σ S sig pk a I t) (hi : t.gpr (Verify.idxReg k') = BitVec.ofNat 64 i)
    (hfl : bytesAt t.mem (at' S (Layout.laneA k' + p.n + 16)) 16 = ufld 3 kp z i)
    (hpr : t'.gpr (Verify.idxReg k') = t.gpr (Verify.idxReg k'))
    (hf : Frame (Wots4.t4ch p.n S Layout.oA Layout.strideA σ.sp) t.mem t'.mem) {M : List Byte}
    {len : Nat} (ho : bytesAt t'.mem (at' S (Layout.laneA k' + p.n + 32)) p.n =
      (famOf p).th pk (bytesAt t.mem (at' S (Layout.laneA k')) len) p.n)
    (hM : bytesAt t.mem (at' S (Layout.laneA k' + p.n + 32)) (len - p.n - 32) = M) (hlen : p.n + 32 ≤ len)
    {Y : List Byte} (hY : (famOf p).th pk (pk ++ a ++ ufld 3 kp z i ++ M) p.n = Y) :
    Lane p S kp z i Y t' k' := by
  refine ⟨by rw [hpr, hi], ?_, ?_⟩
  · rw [t4ch_keep hF hx.reg.stk_scr hf (apart_fld hF hk), hfl]
  · rw [ho, show len = p.n + 32 + (len - p.n - 32) by omega, lane_msg hx.env hk hfl hM, hY]

end

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat}

/-- The leaves' block: each lane's index, fields and private key value. -/
theorem leavesBlock_ok (hF : FP p) (hIa : ∀ i < p.k, I i < 2 ^ p.a) {t₀ : Nat} (ht₀ : t₀ < 2 ^ 32) {t : State}
    (hK : FK p σ S sig pk a I t) (h5 : t.gpr .s5 = BitVec.ofNat 64 t₀) (hR : RT p σ S sig pk a I t₀ t.mem) :
    WP isa (.block ((List.range 4).flatMap (leafL p))) t fun u => FK p σ S sig pk a I u ∧
      u.gpr .s5 = BitVec.ofNat 64 t₀ ∧ RT p σ S sig pk a I t₀ u.mem ∧
      ∀ k' < 4, Lane p S (σ.gpr .a2).toNat 0 (lOf p I t₀ k') (skOf p σ.mem sig t₀ k') u k' := by
  have hn32 := hF.n32
  refine wp_range_flatMap (f := leafL p) 4 (P := fun j u => FK p σ S sig pk a I u ∧
      u.gpr .s5 = BitVec.ofNat 64 t₀ ∧ RT p σ S sig pk a I t₀ u.mem ∧
      ∀ k' < j, Lane p S (σ.gpr .a2).toNat 0 (lOf p I t₀ k') (skOf p σ.mem sig t₀ k') u k')
    ⟨hK, h5, hR, fun _ h => absurd h (by omega)⟩ fun j hj u ⟨hu, h5u, hRu, lu⟩ => ?_
  rw [← List.append_nil (leafL p j)]
  refine leafLane_ok hF hIa hj ht₀ hu h5u fun u' k₁ f₁ l₁ => WP.block_nil
    ⟨hu.step hF (fr_lane hj) k₁ f₁ (tailA_safe hF.sz S hj), by rw [k₁.get .s5 (not_lane hj), h5u],
      hRu.keep hF f₁ (roots_tail hF S hj), fun i hi => ?_⟩
  by_cases e : i = j
  · subst e; exact l₁
  · exact (lu i (by omega)).keep hn32 (by omega) hj e (k₁.get _ (idx_not_lane (by omega) hj e)) f₁

/-- `forsLeaves`: each lane's node the `F` of its tree's private key value. -/
theorem forsLeaves_ok (hF : FP p) (hIa : ∀ i < p.k, I i < 2 ^ p.a) {f : Shake.Fns} (hv : Wots4.T4Ok p f.t4)
    (hd : sdepth f.t4 ≤ t4Stack) {t₀ : Nat} (ht₀ : t₀ < 2 ^ 32) {t : State} (hK : FK p σ S sig pk a I t)
    (h5 : t.gpr .s5 = BitVec.ofNat 64 t₀) (hR : RT p σ S sig pk a I t₀ t.mem) :
    WP isa (Verify.forsLeaves p f) t (GS p σ S sig pk a I t₀ 0
      (fun k' => F p pk (adrsOf a 3 (σ.gpr .a2).toNat 0 (lOf p I t₀ k')) (skOf p σ.mem sig t₀ k'))) := by
  have hn32 := hF.n32
  have hn16 := hF.n16
  have hn8 := hF.n8
  unfold Verify.forsLeaves
  refine WP.seq (WP.mono (leavesBlock_ok hF hIa ht₀ hK h5 hR) fun u hu => ?_)
  obtain ⟨hu, h5u, hRu, lu⟩ := hu
  refine th4_ok hF hv hd f.t4name (len := 2 * p.n + 32) (by omega) (by omega) (by omega) hF.sz.fok.lenF hu
    fun t' X' hpr ho hf => ⟨X', by rw [hpr .s5 (by decide), h5u], fun k' hk' => ?_,
      hRu.keep hF hf (roots_t4ch hF hu.reg.stk_scr)⟩
  rw [Nat.pow_zero, Nat.div_one]
  refine lane_call hF hk' hu (lu k' hk').idx (lu k' hk').fld (hpr _ (idx_preserved hk')) hf (ho k' hk')
    (by rw [show 2 * p.n + 32 - p.n - 32 = p.n by omega, (lu k' hk').msg]) (by omega) ?_
  rw [← hF.sz.fok.tw.F _ _ _ (env_pk hu.env) (Proof.SlhDsa.adrsOf_length (env_a16 hu.env) _ _ _ _)]
  simp only [adrsOf, ufld, List.append_assoc]

end

end VG.Proof.SlhDsa.RISCV64.ForsPk
