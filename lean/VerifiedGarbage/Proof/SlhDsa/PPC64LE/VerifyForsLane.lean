module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyForsBase
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE, `forsPk`: a lane's leaf, and a call of `thash4` on the lanes

As AArch64's (`Proof/SlhDsa/AArch64/VerifyForsLane.lean`). A lane's state
(`Lane`): its index register, its address's fields (`FORS_TREE`, `kp`, the
height, the index) and its node. The block of a lane's leaf in `forsLeaves`
(`leafLane_ok`): its index `t·2^a + I t` of its tree `t`, its fields, its
message the tree's private key value. A call of `thash4` on the lanes at
`o` (`tcall_ok`), and on the lanes `A` (`acall_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.ForsPk

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.X25519.PPC64LE (Upd Mupd Rest)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (in_scr in_scr' disj_scr bytesAt_frame readW_frame)

variable {p : Params}

/-! ## Bytes of `scratch` -/

theorem k1 {m m' : Mem} {S : Addr} {o l q q' : Nat} (hf : Frame [⟨at' S o, l⟩] m m') (h : q + q' ≤ o ∨ o + l ≤ q)
    (h₁ : q + q' ≤ 65536) (h₂ : o + l ≤ 65536) : bytesAt m' (at' S q) q' = bytesAt m (at' S q) q' :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact disj_scr S h h₁ h₂) (by omega)

theorem sub1 (S : Addr) {o l o' l' : Nat} (h₁ : o' ≤ o) (h₂ : o + l ≤ o' + l') :
    ∀ r ∈ [(⟨at' S o, l⟩ : Region)], ∃ R ∈ [(⟨at' S o', l'⟩ : Region)], Region.Sub r R := fun r hr => by
  simp only [List.mem_singleton] at hr; subst hr
  exact ⟨_, List.mem_singleton_self _, Offset.sub S h₁ h₂⟩

/-- Four fields of 4 bytes, each written after the one before. -/
theorem fld4 {m₁ m₂ m₃ m₄ : Mem} {S : Addr} {d : Nat} (hd : d + 16 ≤ 65536) {A B C D : List Byte}
    (f₂ : Frame [⟨at' S (d + 4), 4⟩] m₁ m₂) (f₃ : Frame [⟨at' S (d + 8), 4⟩] m₂ m₃)
    (f₄ : Frame [⟨at' S (d + 12), 4⟩] m₃ m₄)
    (b₁ : bytesAt m₁ (at' S d) 4 = A) (b₂ : bytesAt m₂ (at' S (d + 4)) 4 = B)
    (b₃ : bytesAt m₃ (at' S (d + 8)) 4 = C) (b₄ : bytesAt m₄ (at' S (d + 12)) 4 = D) :
    bytesAt m₄ (at' S d) 16 = A ++ (B ++ (C ++ D)) := by
  have e₃ : bytesAt m₄ (at' S (d + 8)) 4 = C := (k1 f₄ (by omega) (by omega) (by omega)).trans b₃
  have e₂ : bytesAt m₄ (at' S (d + 4)) 4 = B :=
    (k1 f₄ (by omega) (by omega) (by omega)).trans ((k1 f₃ (by omega) (by omega) (by omega)).trans b₂)
  have e₁ : bytesAt m₄ (at' S d) 4 = A := (k1 f₄ (by omega) (by omega) (by omega)).trans
    ((k1 f₃ (by omega) (by omega) (by omega)).trans ((k1 f₂ (by omega) (by omega) (by omega)).trans b₁))
  rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl, bytesAt_cat, bytesAt_cat, bytesAt_cat,
    show d + 4 + 4 = d + 8 by omega, show d + 8 + 4 = d + 12 by omega, e₁, e₂, e₃, b₄]

theorem FieldPost.keep {s s' : State} {a : Addr} {v : Nat} (h : Blocks.FieldPost s s' a v) : Keep [.r9] s s' :=
  ⟨fun r hr => h.gpr r (fun e => hr (by simp [e])), h.rd, h.wr, h.sp⟩

/-! ## A lane -/

/-- A lane's fields: the type, `kp`, the height, the index. -/
abbrev ufld (ty kp z i : Nat) : List Byte := toByte ty 4 ++ (toByte kp 4 ++ (toByte z 4 ++ toByte i 4))

/-- Lane `k'`'s index register. -/
abbrev idxReg (k' : Nat) : Reg := Impl.SlhDsa.PPC64LE.Verify.idxReg k'

/-- Lane `k'` at height `z`, index `i`, node `X`. -/
structure Lane (p : Params) (S : Addr) (kp z i : Nat) (X : List Byte) (t : State) (k' : Nat) : Prop where
  idx : t.gpr (idxReg k') = BitVec.ofNat 64 i
  fld : bytesAt t.mem (at' S (Layout.laneA k' + p.n + 16)) 16 = ufld 3 kp z i
  msg : bytesAt t.mem (at' S (Layout.laneA k' + p.n + 32)) p.n = X

theorem idxReg_ne : ∀ j < 4, ∀ k < 4, j ≠ k → idxReg j ≠ idxReg k := by decide

theorem idxReg_cs : ∀ j < 4, idxReg j ∈ preserved ∧
    idxReg j ∉ [Reg.r0, .r6, .r7, .r8, .r9, .r10, .r11, .r12, .r19, .r20, .r21, .r22, .r23] := by decide

theorem idxReg_fBR : ∀ j < 4, ∀ r ∈ fBR, r ∉ [idxReg j] := by decide

/-- Lane `j`'s facts past a step that writes only lane `k`'s tail and keeps `j`'s index register. -/
theorem Lane.keep {S : Addr} {kp z i : Nat} {X : List Byte} {t t' : State} {j k : Nat} (hn : p.n ≤ 32)
    (h : Lane p S kp z i X t j) (hj : j < 4) (hk : k < 4) (hjk : j ≠ k)
    (hr : t'.gpr (idxReg j) = t.gpr (idxReg j)) (hf : Frame [tailA p S k] t.mem t'.mem) : Lane p S kp z i X t' j := by
  have := ForsPk.laneA_eq j
  have := ForsPk.laneA_eq k
  refine ⟨by rw [hr, h.idx], ?_, ?_⟩
  · rw [k1 hf (by simp only [Layout.strideA]; omega) (by omega) (by simp only [Layout.strideA]; omega), h.fld]
  · rw [k1 hf (by simp only [Layout.strideA]; omega) (by omega) (by simp only [Layout.strideA]; omega), h.msg]

/-- Bytes of the signature, past a frame in `scratch`. -/
theorem sig_frame {σ : State} {S sig : Addr} (c : Ctx p σ S sig) {m m' : Mem} {o l : Nat}
    (hf : Frame [⟨at' S o, l⟩] m m') (hol : o + l ≤ 65536) {off n : Nat} (h : off + n ≤ p.forsSigLen) :
    bytesAt m' (sig + BitVec.ofNat 64 off) n = bytesAt m (sig + BitVec.ofNat 64 off) n :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact (c.sss.sub_left (Offset.sub_base sig h)).sub_right (Offset.sub_base S hol)) (by have := c.sfit; omega)

/-! ## A lane's leaf -/

/-- Lane `k`'s leaf index in the group from `t₀`. -/
abbrev lOf (p : Params) (I : Nat → Nat) (t₀ k' : Nat) : Nat := tOf p t₀ k' * 2 ^ p.a + I (tOf p t₀ k')

/-- Lane `k`'s private key value. -/
abbrev skOf (p : Params) (m : Mem) (sig : Addr) (t₀ k' : Nat) : List Byte :=
  bytesAt m (sig + BitVec.ofNat 64 (sigOff p (tOf p t₀ k'))) p.n

/-- The block of lane `k`'s leaf. -/
abbrev leafL (p : Params) (k' : Nat) : List Instr :=
  Impl.SlhDsa.PPC64LE.Verify.treeT p k' ++
      [.lsl .r11 .r10 3, .add .r11 .r11 .r19, .load .d .r11 .r11 Layout.oFidx, .lsl .r8 .r10 p.a,
        .add (Impl.SlhDsa.PPC64LE.Verify.idxReg k') .r11 .r8] ++ Impl.SlhDsa.PPC64LE.Verify.treeSig p ++
      Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneA k' + (Impl.SlhDsa.PPC64LE.Shake.layout p).adrsOff + 16) 3 ++
      Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneA k' + (Impl.SlhDsa.PPC64LE.Shake.layout p).adrsOff + 20) .r20 ++
      Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneA k' + (Impl.SlhDsa.PPC64LE.Shake.layout p).adrsOff + 24) 0 ++
      Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneA k' + (Impl.SlhDsa.PPC64LE.Shake.layout p).adrsOff + 28)
        (Impl.SlhDsa.PPC64LE.Verify.idxReg k') ++
      Impl.SlhDsa.PPC64LE.copyWords .r19 (Layout.laneA k' + (Impl.SlhDsa.PPC64LE.Shake.layout p).msgOff) .r12 0
        (p.n / 8)

/-- The registers a lane's block may change. -/
abbrev laneRegs (k' : Nat) : List Reg := [.r6, .r7, .r8, .r9, .r10, .r11, .r12, idxReg k']

theorem k4 {k' : Nat} (hk : k' < 4) : k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 := by omega

theorem leafLane_ok (hF : FP p) {σ : State} {S sig : Addr} (c : Ctx p σ S sig) {pk a : List Byte}
    {I : Nat → Nat} (hIa : ∀ i < p.k, I i < 2 ^ p.a) {k' t₀ : Nat} (hk' : k' < 4) (ht₀ : t₀ < 2 ^ 32) {t : State}
    (hK : FK p σ S sig pk a I t) (h22 : t.gpr .r22 = BitVec.ofNat 64 t₀) {is : List Instr} {Q : State → Prop}
    (K : ∀ t', Keep (laneRegs k') t t' → Frame [tailA p S k'] t.mem t'.mem →
      Lane p S (σ.gpr .r5).toNat 0 (lOf p I t₀ k') (skOf p σ.mem sig t₀ k') t' k' → WP isa (.block is) t' Q) :
    WP isa (.block (leafL p k' ++ is)) t Q := by
  have hn32 := hF.n32
  have hn8 := hF.n8
  have hL := ForsPk.laneA_eq k'
  have hw : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [hK.wr]; exact c.scr
  obtain ⟨T, eT⟩ : ∃ T, T = tOf p t₀ k' := ⟨_, rfl⟩
  have hT : T < p.k := by rw [eT]; exact tOf_lt hF _ _
  have hIT := hIa T hT
  have hLT := hF.leaf hT hIT
  have hcs := idxReg_cs k' hk'
  simp only [leafL, Impl.SlhDsa.PPC64LE.Shake.layout, Layout.adrsOff, Layout.msgOff, List.append_assoc,
    List.cons_append, List.nil_append]
  refine treeT_ok hF hk' ht₀ h22 fun t₁ o₁ e₁ => ?_
  rw [← eT] at e₁
  refine wo_lsl (by decide) fun t₂ o₂ e₂ => wo_add fun t₃ o₃ e₃ => ?_
  have ha₃ : t₃.gpr .r11 + BitVec.ofNat 64 Layout.oFidx = at' S (Layout.oFidx + 8 * T) := by
    rw [e₃, o₂.vg .r19, o₁.vg .r19, hK.r19, e₂, e₁, Blocks.shl_ofNat, BitVec.add_comm _ S, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.add_comm, Nat.mul_comm 8 T]
  refine Blocks.wp_ld (by decide) ⟨by rw [oFidx_eq]; decide, by rw [oFidx_eq]⟩ ha₃
    (by rw [o₃.rd, o₂.rd, o₁.rd, o₃.wr, o₂.wr, o₁.wr]; exact in_scr' hw (by rw [oFidx_eq]; have := hF.k; omega))
    fun t₄ u₄ => ?_
  have e₄ := u₄.gpr
  rw [o₃.mem, o₂.mem, o₁.mem, hK.fidx T hT] at e₄
  refine wo_lsl (by have := hF.a; omega) fun t₅ o₅ e₅ => wo_add fun t₆ o₆ e₆ => ?_
  have hx₆ : t₆.gpr (idxReg k') = BitVec.ofNat 64 (lOf p I t₀ k') := by
    rw [e₆, o₅.vg .r11, e₄, e₅, u₄.other .r10 (by decide), o₃.vg .r10, o₂.vg .r10, e₁, Blocks.shl_ofNat,
      ← BitVec.ofNat_add, Nat.add_comm]
    show _ = BitVec.ofNat 64 (tOf p t₀ k' * 2 ^ p.a + I (tOf p t₀ k'))
    rw [← eT]
  have h10₆ : t₆.gpr .r10 = BitVec.ofNat 64 T := by
    rw [o₆.vg .r10 (by rcases k4 hk' with rfl | rfl | rfl | rfl <;> decide),
      o₅.vg .r10, u₄.other .r10 (by decide), o₃.vg .r10, o₂.vg .r10, e₁]
  have O₆ : Only (laneRegs k') t t₆ := ((o₁.vcat (o₂.vcat (o₃.vcat ((Only.ofUpd u₄).vcat (o₅.vcat o₆)))))).mono (by
    rcases k4 hk' with rfl | rfl | rfl | rfl <;> decide)
  have hg₆ : ∀ r ∈ [Reg.r19, .r20, .r21], t₆.gpr r = t.gpr r := by
    have hn : ∀ r ∈ [Reg.r19, .r20, .r21], r ∉ laneRegs k' := by
      rcases k4 hk' with rfl | rfl | rfl | rfl <;> decide
    intro r hr
    exact O₆.gpr r (hn r hr)
  refine treeSig_ok hF h10₆ (by rw [hg₆ .r21 (by simp), hK.r21]) fun t₇ o₇ e₇ => ?_
  have hb₇ : t₇.gpr .r19 = S := by rw [o₇.vg .r19, hg₆ .r19 (by simp), hK.r19]
  have hw₇ : (⟨S, 65536⟩ : Region) ∈ t₇.wr := by rw [o₇.wr, O₆.wr]; exact hw
  have hdA : ∀ x, x ≤ 28 → Layout.laneA k' + p.n + x < 2 ^ 15 := fun x hx => by omega
  refine Blocks.setField_ok ⟨by decide, by decide⟩ (hdA 16 (by decide)) (by decide)
    (by rw [hb₇]; exact in_scr hw₇ (by omega)) fun t₈ f₈ => ?_
  have hb₈ : t₈.gpr .r19 = S := by rw [f₈.gpr .r19 (by decide), hb₇]
  have hw₈ : (⟨S, 65536⟩ : Region) ∈ t₈.wr := by rw [f₈.wr]; exact hw₇
  have hkp₈ : t₈.gpr .r20 = σ.gpr .r5 := by rw [f₈.gpr .r20 (by decide), o₇.vg .r20, hg₆ .r20 (by simp), hK.r20]
  refine Blocks.setFieldR_ok (r := .r20) ⟨by decide, by decide⟩ (by decide) (hdA 20 (by decide))
    (by rw [hkp₈]; exact c.kp) (by rw [hb₈]; exact in_scr hw₈ (by omega)) fun t₉ f₉ => ?_
  have hb₉ : t₉.gpr .r19 = S := by rw [f₉.gpr .r19 (by decide), hb₈]
  have hw₉ : (⟨S, 65536⟩ : Region) ∈ t₉.wr := by rw [f₉.wr]; exact hw₈
  refine Blocks.setField_ok ⟨by decide, by decide⟩ (hdA 24 (by decide)) (by decide)
    (by rw [hb₉]; exact in_scr hw₉ (by omega)) fun t₁₀ f₁₀ => ?_
  have hb₁₀ : t₁₀.gpr .r19 = S := by rw [f₁₀.gpr .r19 (by decide), hb₉]
  have hw₁₀ : (⟨S, 65536⟩ : Region) ∈ t₁₀.wr := by rw [f₁₀.wr]; exact hw₉
  have hi9 : idxReg k' ≠ .r9 := fun e => hcs.2 (by rw [e]; decide)
  have hx₁₀ : t₁₀.gpr (idxReg k') = BitVec.ofNat 64 (lOf p I t₀ k') := by
    rw [f₁₀.gpr _ hi9, f₉.gpr _ hi9, f₈.gpr _ hi9,
      o₇.vg _ (by rcases k4 hk' with rfl | rfl | rfl | rfl <;> decide), hx₆]
  have hLT' : lOf p I t₀ k' < 2 ^ 32 := by
    show tOf p t₀ k' * 2 ^ p.a + I (tOf p t₀ k') < 2 ^ 32
    rw [← eT]; exact hLT
  have hlo : (BitVec.ofNat 64 (lOf p I t₀ k')).toNat = lOf p I t₀ k' := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine Blocks.setFieldR_ok (r := idxReg k') ⟨by decide, by decide⟩ hi9 (hdA 28 (by decide))
    (by rw [hx₁₀, hlo]; exact hLT') (by rw [hb₁₀]; exact in_scr hw₁₀ (by omega)) fun t₁₁ f₁₁ => ?_
  have hb₁₁ : t₁₁.gpr .r19 = S := by rw [f₁₁.gpr .r19 (by decide), hb₁₀]
  have hw₁₁ : (⟨S, 65536⟩ : Region) ∈ t₁₁.wr := by rw [f₁₁.wr]; exact hw₁₀
  have h12₁₁ : t₁₁.gpr .r12 = sig + BitVec.ofNat 64 (sigOff p T) := by
    rw [f₁₁.gpr .r12 (by decide), f₁₀.gpr .r12 (by decide), f₉.gpr .r12 (by decide), f₈.gpr .r12 (by decide), e₇]
  have hrd₁₁ : t₁₁.rd = σ.rd := by
    rw [f₁₁.rd, f₁₀.rd, f₉.rd, f₈.rd, o₇.rd, O₆.rd, hK.rd]
  have hsl := forsSig_le hT (j := 0) (Nat.zero_le _)
  have hso : sigOff p T + p.n ≤ p.forsSigLen := by simp only [sigOff]; omega
  have hsf := c.sfit
  have hn16 := hF.n16
  have e8 : 8 * (p.n / 8) = p.n := by omega
  refine copyW (t := .r19) (sr := .r12) (d₂ := Layout.laneA k' + (p.n + 32)) (d₁ := 0) (w := p.n / 8)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) (by rw [hL]; omega)
    ⟨_, List.mem_append_left _ (by rw [hrd₁₁]; exact c.sigR), by
        rw [h12₁₁, BitVec.add_zero, e8]; exact Offset.contains_base sig hso (by omega)⟩
    (by rw [hb₁₁]; exact in_scr hw₁₁ (by omega))
    (by rw [hb₁₁, h12₁₁, BitVec.add_zero, e8]
        exact (c.sss.sub_left (Offset.sub_base sig hso)).sub_right (Offset.sub_base S (by omega)) |>.symm)
    (by omega) (by omega) fun t₁₂ k₁₂ f₁₂ c₁₂ => ?_
  rw [hb₁₁, e8, show Layout.laneA k' + (p.n + 32) = Layout.laneA k' + p.n + 32 by omega] at f₁₂ c₁₂
  rw [h12₁₁, BitVec.add_zero] at c₁₂
  have e₈ := f₈.frame; have e₉ := f₉.frame; have e₁₀ := f₁₀.frame; have e₁₁ := f₁₁.frame
  have b₈ := f₈.bytes; have b₉ := f₉.bytes; have b₁₀ := f₁₀.bytes; have b₁₁ := f₁₁.bytes
  rw [hb₇] at e₈ b₈
  rw [hb₈] at e₉ b₉
  rw [hkp₈] at b₉
  rw [hb₉] at e₁₀ b₁₀
  rw [hb₁₀] at e₁₁ b₁₁
  rw [hx₁₀, hlo] at b₁₁
  have hm₇ : t₇.mem = t.mem := by rw [o₇.mem, O₆.mem]
  rw [hm₇] at e₈
  have fl : bytesAt t₁₁.mem (at' S (Layout.laneA k' + p.n + 16)) 16 = ufld 3 (σ.gpr .r5).toNat 0 (lOf p I t₀ k') :=
    fld4 (by omega) (by rw [show Layout.laneA k' + p.n + 16 + 4 = Layout.laneA k' + p.n + 20 by omega]; exact e₉)
      (by rw [show Layout.laneA k' + p.n + 16 + 8 = Layout.laneA k' + p.n + 24 by omega]; exact e₁₀)
      (by rw [show Layout.laneA k' + p.n + 16 + 12 = Layout.laneA k' + p.n + 28 by omega]; exact e₁₁)
      b₈ (by rw [show Layout.laneA k' + p.n + 16 + 4 = Layout.laneA k' + p.n + 20 by omega]; exact b₉)
      (by rw [show Layout.laneA k' + p.n + 16 + 8 = Layout.laneA k' + p.n + 24 by omega]; exact b₁₀)
      (by rw [show Layout.laneA k' + p.n + 16 + 12 = Layout.laneA k' + p.n + 28 by omega]; exact b₁₁)
  have hsk : bytesAt t₁₁.mem (sig + BitVec.ofNat 64 (sigOff p T)) p.n = skOf p σ.mem sig t₀ k' := by
    rw [sig_frame c e₁₁ (by omega) hso, sig_frame c e₁₀ (by omega) hso, sig_frame c e₉ (by omega) hso,
      sig_frame c e₈ (by omega) hso, hK.sig hF c hso, skOf, ← eT]
  have hT16 : Frame [tailA p S k'] t.mem t₁₂.mem := by
    have st : ∀ x l, 16 ≤ x → x + l ≤ 16 + p.n + 16 + 16 → ∀ r ∈ [(⟨at' S (Layout.laneA k' + p.n + x), l⟩ : Region)],
        ∃ R ∈ [tailA p S k'], Region.Sub r R := fun x l h₁ h₂ =>
      sub1 S (by omega) (by simp only [Layout.strideA]; omega)
    exact ((((e₈.sub (st 16 4 (by omega) (by omega))).trans
      (e₉.sub (st 20 4 (by omega) (by omega)))).trans (e₁₀.sub (st 24 4 (by omega) (by omega)))).trans
      (e₁₁.sub (st 28 4 (by omega) (by omega)))).trans (f₁₂.sub (st 32 p.n (by omega) (by omega)))
  refine K t₁₂ ?_ hT16 ⟨?_, ?_, ?_⟩
  · exact ((O₆.keep.vcat o₇.keep).vcat ((((FieldPost.keep f₈).vcat (FieldPost.keep f₉)).vcat
      ((FieldPost.keep f₁₀).vcat (FieldPost.keep f₁₁))).vcat k₁₂)).mono (by
      rcases k4 hk' with rfl | rfl | rfl | rfl <;> decide)
  · rw [k₁₂.gpr _ (fun h => hcs.2 (by simp only [List.mem_singleton] at h; rw [h]; decide)),
      f₁₁.gpr _ hi9, hx₁₀]
  · rw [k1 f₁₂ (by omega) (by omega) (by omega), fl]
  · rw [c₁₂, hsk]

/-! ## A call of `thash4` on lanes -/

/-- What `thashArgs` leaves. -/
structure TA (n : Nat) (S : Addr) (o st len : Nat) (t u : State) : Prop where
  r3 : u.gpr .r3 = at' S o
  r4 : u.gpr .r4 = BitVec.ofNat 64 st
  r5 : u.gpr .r5 = BitVec.ofNat 64 len
  r6 : u.gpr .r6 = at' S (o + n + 32)
  r7 : u.gpr .r7 = S
  only : Only [.r3, .r4, .r5, .r6, .r7] t u

theorem targs_wp (L : Layout) {o st len : Nat} (ho : o < 2 ^ 15) (hst : st < 2 ^ 15) (hlen : len < 2 ^ 15)
    (hn : L.n + 32 < 2 ^ 15) {S : Addr} {t : State} (h19 : t.gpr .r19 = S) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.thashArgs L o st len)) t (TA L.n S o st len t) := by
  rw [Wots4.thashArgs_eq L ho]
  refine wo_addi (by decide) ho fun t₁ o₁ e₁ => wo_li hst fun t₂ o₂ e₂ => wo_li hlen fun t₃ o₃ e₃ =>
    wo_addi (by decide) (by simp only [Layout.msgOff]; omega) fun t₄ o₄ e₄ =>
      wo_addi (by decide) (by decide) fun t₅ o₅ e₅ => WP.block_nil ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, (o₁.vcat (o₂.vcat (o₃.vcat (o₄.vcat o₅)))).mono (by decide)⟩
  · rw [o₅.vg .r3, o₄.vg .r3, o₃.vg .r3, o₂.vg .r3, e₁, h19]
  · rw [o₅.vg .r4, o₄.vg .r4, o₃.vg .r4, e₂]
  · rw [o₅.vg .r5, o₄.vg .r5, e₃]
  · rw [o₅.vg .r6, e₄, o₃.vg .r3, o₂.vg .r3, e₁, h19]
    simp only [Layout.msgOff]
    rw [Blocks.ofNat_add', Nat.add_assoc]
  · rw [e₅, o₄.vg .r19, o₃.vg .r19, o₂.vg .r19, o₁.vg .r19, h19, BitVec.add_zero]

/-- What a call of `thash4` on the lanes at `o`, of `st` bytes, for messages of `len` bytes, leaves. -/
structure TCall (p : Params) (S : Addr) (o st len : Nat) (t t' : State) : Prop where
  rd : t'.rd = t.rd
  wr : t'.wr = t.wr
  sp : t'.sp = t.sp
  cs : ∀ r ∈ preserved, t'.gpr r = t.gpr r
  out : (famOf p).Tab (bytesAt t.mem (at' S o) p.n) t.mem S → ∀ j < 4,
    bytesAt t'.mem (at' S (o + j * st + p.n + 32)) p.n =
      (famOf p).th (bytesAt t.mem (at' S o) p.n) (bytesAt t.mem (at' S (o + j * st)) len) p.n
  frame : Frame (Wots4.t4ch p.n S o st t.sp) t.mem t'.mem

theorem pres_args : ∀ r ∈ preserved, r ∉ [Reg.r3, .r4, .r5, .r6, .r7] := by decide

/-- A call of `thash4` on the lanes at `o`, from `scratch` in `r19`. -/
theorem tcall_ok (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) {o st len : Nat} (hl : Wots4.Lanes o st)
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hlo : (famOf p).LenOk p.n len) {S : Addr} {t : State}
    {Q : State → Prop} (h19 : t.gpr .r19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    (hsp : t4Stack ≤ t.sp.toNat) (hstk : (below t.sp t4Stack).Disjoint ⟨S, 65536⟩)
    (K : ∀ t', TCall p S o st len t t' → Q t') :
    WP isa (Impl.SlhDsa.PPC64LE.thashCall ⟨p.n, p.len⟩ name T.code o st len) t Q := by
  have hn32 := hz.n32
  have hst : st < 2 ^ 15 := by rcases hl with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have ho : o < 2 ^ 15 := by rcases hl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  unfold Impl.SlhDsa.PPC64LE.thashCall
  refine WP.seq (WP.mono (targs_wp ⟨p.n, p.len⟩ ho hst (by omega) (by dsimp only; omega) h19) fun u hu => ?_)
  refine Wots4.t4call_ok' T name (by rw [hu.only.wr]; exact hw) hfit
    (by rcases hl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) (by rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    hu.r3 hu.r4 hu.r5 hu.r6 hu.r7 hlp hlm hll (by rcases hl with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega) hlo
    (by rw [hu.only.sp]; exact hsp) (by rw [hu.only.sp]; exact hstk) fun t' r' w' sp' g' o' f' => K t' ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r', hu.only.rd]
  · rw [w', hu.only.wr]
  · rw [sp', hu.only.sp]
  · intro r hr; rw [g' r hr, hu.only.gpr r (pres_args r hr)]
  · intro ht j hj; rw [o' (by rw [hu.only.mem]; exact ht) j hj, hu.only.mem]
  · rw [← hu.only.mem, ← hu.only.sp]; exact f'

/-- What a call of `thash1` on the lanes at `o`, of `st` bytes, for messages of `len` bytes, leaves: `TCall`
but only lane 0's output. -/
structure TCall1 (p : Params) (S : Addr) (o st len : Nat) (t t' : State) : Prop where
  rd : t'.rd = t.rd
  wr : t'.wr = t.wr
  sp : t'.sp = t.sp
  cs : ∀ r ∈ preserved, t'.gpr r = t.gpr r
  out : (famOf p).Tab (bytesAt t.mem (at' S o) p.n) t.mem S →
    bytesAt t'.mem (at' S (o + p.n + 32)) p.n =
      (famOf p).th (bytesAt t.mem (at' S o) p.n) (bytesAt t.mem (at' S o) len) p.n
  frame : Frame (Wots4.t4ch p.n S o st t.sp) t.mem t'.mem

/-- A call of `thash1` on the lanes at `o`, from `scratch` in `r19`. -/
theorem tcall1_ok (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) {o st len : Nat} (hl : Wots4.Lanes o st)
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hlo : (famOf p).LenOk p.n len) {S : Addr} {t : State}
    {Q : State → Prop} (h19 : t.gpr .r19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    (hsp : t4Stack ≤ t.sp.toNat) (hstk : (below t.sp t4Stack).Disjoint ⟨S, 65536⟩)
    (K : ∀ t', TCall1 p S o st len t t' → Q t') :
    WP isa (Impl.SlhDsa.PPC64LE.thashCall ⟨p.n, p.len⟩ name T.t1 o st len) t Q := by
  have hn32 := hz.n32
  have hst : st < 2 ^ 15 := by rcases hl with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have ho : o < 2 ^ 15 := by rcases hl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  unfold Impl.SlhDsa.PPC64LE.thashCall
  refine WP.seq (WP.mono (targs_wp ⟨p.n, p.len⟩ ho hst (by omega) (by dsimp only; omega) h19) fun u hu => ?_)
  refine Wots4.t1call_ok' T name (by rw [hu.only.wr]; exact hw) hfit
    (by rcases hl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) (by rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    hu.r3 hu.r4 hu.r5 hu.r6 hu.r7 hlp hlm hll (by rcases hl with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega) hlo
    (by rw [hu.only.sp]; exact hsp) (by rw [hu.only.sp]; exact hstk) fun t' r' w' sp' g' o' f' => K t' ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r', hu.only.rd]
  · rw [w', hu.only.wr]
  · rw [sp', hu.only.sp]
  · intro r hr; rw [g' r hr, hu.only.gpr r (pres_args r hr)]
  · intro ht; rw [o' (by rw [hu.only.mem]; exact ht), hu.only.mem]
  · rw [← hu.only.mem, ← hu.only.sp]; exact f'

/-- `FK` past a step that keeps the registers `fBR`, writes only `gw`. -/
theorem fBR_pres : ∀ r ∈ fBR, r ∈ preserved := by decide

/-- The parts of `gw` but the roots. -/
abbrev gwL (p : Params) (S sp : Addr) : List Region :=
  ⟨S, workUsed⟩ :: ((List.range 4).map (tailA p S) ++ [below sp t4Stack])

theorem gwL_gw (S sp : Addr) : ∀ r ∈ gwL p S sp, r ∈ gw p S sp := fun _ hr => List.mem_append_left _ hr

theorem t4ch_gw (hF : FP p) (S sp : Addr) : ∀ r ∈ Wots4.t4ch p.n S Layout.oA Layout.strideA sp, ∃ R ∈ gwL p S sp,
    Region.Sub r R := by
  have hn := hF.n32
  intro r hr
  simp only [Wots4.t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
  · refine ⟨tailA p S j, List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)), ?_⟩
    simp only [tailA, laneA_eq, Layout.oA, Layout.strideA]
    exact Offset.sub S (by omega) (by omega)
  · exact ⟨_, List.mem_cons_self, fun _ h => h⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)), fun _ h => h⟩

/-- A call of `thash4` on the lanes `A`. -/
abbrev ACall (p : Params) (S : Addr) (len : Nat) (t t' : State) : Prop := TCall p S Layout.oA Layout.strideA len t t'

theorem ACall.outA {S : Addr} {len : Nat} {t t' : State} (h : ACall p S len t t')
    (ht : (famOf p).Tab (bytesAt t.mem (at' S Layout.oA) p.n) t.mem S) {j : Nat} (hj : j < 4) :
    bytesAt t'.mem (at' S (Layout.laneA j + p.n + 32)) p.n =
      (famOf p).th (bytesAt t.mem (at' S (Layout.laneA 0)) p.n) (bytesAt t.mem (at' S (Layout.laneA j)) len) p.n := by
  have := h.out ht j hj
  rw [show Layout.oA + j * Layout.strideA = Layout.laneA j by
    simp only [Layout.laneA, Layout.strideA, Layout.oA]; omega, show Layout.oA = Layout.laneA 0 from rfl] at this
  exact this

theorem acall_ok (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) {S : Addr} {t : State} {Q : State → Prop}
    {len : Nat} (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ 128) (hlo : (famOf p).LenOk p.n len)
    (h19 : t.gpr .r19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    (hsp : t4Stack ≤ t.sp.toNat) (hstk : (below t.sp t4Stack).Disjoint ⟨S, 65536⟩)
    (K : ∀ t', ACall p S len t t' → Q t') :
    WP isa (Impl.SlhDsa.PPC64LE.thashCall ⟨p.n, p.len⟩ name T.code Layout.oA Layout.strideA len) t Q :=
  tcall_ok hz T name (Or.inl ⟨rfl, rfl⟩) hlp hlm hll hlo h19 hw hfit hsp hstk K

/-- A call of `thash1` on the lanes `A`. -/
abbrev ACall1 (p : Params) (S : Addr) (len : Nat) (t t' : State) : Prop := TCall1 p S Layout.oA Layout.strideA len t t'

theorem ACall1.outA {S : Addr} {len : Nat} {t t' : State} (h : ACall1 p S len t t')
    (ht : (famOf p).Tab (bytesAt t.mem (at' S Layout.oA) p.n) t.mem S) :
    bytesAt t'.mem (at' S (Layout.laneA 0 + p.n + 32)) p.n =
      (famOf p).th (bytesAt t.mem (at' S (Layout.laneA 0)) p.n) (bytesAt t.mem (at' S (Layout.laneA 0)) len) p.n := by
  have := h.out ht
  rw [show Layout.oA = Layout.laneA 0 from rfl] at this
  exact this

theorem acall1_ok (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) {S : Addr} {t : State} {Q : State → Prop}
    {len : Nat} (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ 128) (hlo : (famOf p).LenOk p.n len)
    (h19 : t.gpr .r19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    (hsp : t4Stack ≤ t.sp.toNat) (hstk : (below t.sp t4Stack).Disjoint ⟨S, 65536⟩)
    (K : ∀ t', ACall1 p S len t t' → Q t') :
    WP isa (Impl.SlhDsa.PPC64LE.thashCall ⟨p.n, p.len⟩ name T.t1 Layout.oA Layout.strideA len) t Q :=
  tcall1_ok hz T name (Or.inl ⟨rfl, rfl⟩) hlp hlm hll hlo h19 hw hfit hsp hstk K

/-- `FK` past such a call. -/
theorem FK.acall {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat} {t t' : State} (hF : FP p)
    (h : FK p σ S sig pk a I t) {len : Nat} (hc : ACall p S len t t') : FK p σ S sig pk a I t' :=
  h.keep' hF (fun r hr => hc.cs r (fBR_pres r hr)) hc.sp hc.rd hc.wr
    (by have := (hc.frame.sub (t4ch_gw hF S _)).mono (gwL_gw (p := p) S _); rwa [h.sp] at this)

/-- Lane `j`'s message for `thash4`: `PK.seed`, `a16`, the fields, `M`. -/
theorem lane_msg {m : Mem} {S : Addr} {pk a : List Byte} (henv : Env p m S pk a) {j : Nat} (hj : j < 4)
    {fl M : List Byte} {L : Nat} (hf : bytesAt m (at' S (Layout.laneA j + p.n + 16)) 16 = fl)
    (hM : bytesAt m (at' S (Layout.laneA j + p.n + 32)) L = M) :
    bytesAt m (at' S (Layout.laneA j)) (p.n + 32 + L) = pk ++ a ++ fl ++ M := by
  rw [show p.n + 32 + L = p.n + (16 + (16 + L)) by omega, bytesAt_cat, bytesAt_cat, bytesAt_cat,
    henv.adrsA j hj, show Layout.laneA j + p.n + 16 + 16 = Layout.laneA j + p.n + 32 by omega, hf, hM,
    ← henv.seedA j hj]
  simp only [List.append_assoc]

end VG.Proof.SlhDsa.PPC64LE.ForsPk
