module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.ForsMain
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.ForsCTBase
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.LevelsCT
public import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: the two-run proofs of `forsSign`, apart from its correctness, which they import.

/-!
# SLH-DSA on RISC-V: `forsSign`, constant time and verified

Two runs of `forsSign` from states of its precondition that agree on its
public data (`scratch`, `sig` and `sp`; not `kp`, the seeds or the digest)
leak the same trace (`fors_ct`). Each run's state satisfies, at every point
of the code, the invariants of its correctness proof (`ForsLeaf.lean`,
`ForsTree.lean`, `ForsMain.lean`) at the same tree, subtree and leaf, so the
two runs agree on the registers that address memory and count (`s2`, `s5`
to `s9` but `s4`); the blocks are constant time by the taint analysis from
those registers (`ForsCTBase.lean`); the calls of `thash4`, `levels` and the
single-lane `thash` by their contracts (`RelCT.call`), whose public
arguments are the same in both runs; and each loop's condition agrees since
each run's counter is the same. With a state that satisfies the
precondition, it is `Verified` (`fors_verified`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.ForsSign

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64

/-- Two runs from given states, from runs from states of two predicates. -/
theorem rel_fix {P₁ P₂ : State → Prop} {c : Prog isa} {Q : State → State → Prop}
    (h : ∀ u₁ u₂, P₁ u₁ → P₂ u₂ → RelCT isa (fun a b => a = u₁ ∧ b = u₂) c Q) :
    RelCT isa (fun a b => P₁ a ∧ P₂ b) c Q :=
  fun _ _ _ _ _ _ hp e₁ e₂ => h _ _ hp.1 hp.2 _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂

variable {p : Params}

section
variable {σ : State} {S SIG : Addr} {kp : Nat} {pkSeed a16 skSeed : List Byte}
  {hE : Entry p σ S SIG kp pkSeed a16 skSeed} {t₀ : State}

/-- The lanes' type set to `FORS_TREE`: `Base` kept. -/
theorem typesB_ok {t : State} (hb : Base hE t₀ t) :
    WP isa (.block ((List.range 4).flatMap
        (fun k' => setField .s2 (Layout.laneA k' + (⟨p.n, p.len⟩ : Layout).adrsOff + 16) 3))) t
      fun t' => Base hE t₀ t' ∧ Keep [.t0] t t' :=
  wp_range_flatMap 4 (P := fun _ u => Base hE t₀ u ∧ Keep [.t0] t u) ⟨hb, Keep.refl _ _⟩
    fun K hK u ⟨hbu, hku⟩ => by
      rw [← List.append_nil (setField _ _ _)]
      exact fieldC_ok hbu hK (o := 16) (by decide) fun t' hb' hk' _ _ =>
        WP.block_nil ⟨hb', (hku.trans hk').mono (by simp)⟩

/-- Before four leaves: the public counters, the index and the signature. -/
structure LS (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (t₀ : State) (V U J idx d : Nat) (w : State) :
    Prop where
  base : Base hE t₀ w
  s4 : w.gpr .s4 = BitVec.ofNat 64 idx
  s6 : w.gpr .s6 = SIG + BitVec.ofNat 64 d
  s7 : w.gpr .s7 = BitVec.ofNat 64 U
  s8 : w.gpr .s8 = BitVec.ofNat 64 J
  s9 : w.gpr .s9 = BitVec.ofNat 64 V

theorem LS.of {V U J idx d : Nat} {w w' : State} (h : LS hE t₀ V U J idx d w) (hb : Base hE t₀ w')
    (hg : ∀ r ∈ [Reg.s4, .s6, .s7, .s8, .s9], w'.gpr r = w.gpr r) : LS hE t₀ V U J idx d w' :=
  ⟨hb, by rw [hg _ (by simp), h.s4], by rw [hg _ (by simp), h.s6], by rw [hg _ (by simp), h.s7],
    by rw [hg _ (by simp), h.s8], by rw [hg _ (by simp), h.s9]⟩


/-- The state before a call of `levels`, on the `2^h` nodes at `oN`, the path at `SIG + dA`. -/
structure LArg (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (t₀ : State) (h z₀ idx dA : Nat) (v : State) : Prop where
  base : Base hE t₀ v
  a0 : v.gpr .a0 = S
  a1 : v.gpr .a1 = at' S Layout.oN
  a2 : v.gpr .a2 = BitVec.ofNat 64 (2 ^ h)
  a3 : v.gpr .a3 = BitVec.ofNat 64 z₀
  a4 : v.gpr .a4 = SIG + BitVec.ofNat 64 dA
  a5 : v.gpr .a5 = BitVec.ofNat 64 idx
  vars : ∀ i < 4, (varAt v.mem S 3 i).toNat < 2 ^ 32

/-- Before a subtree's heights. -/
structure SP (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (t₀ : State) (V U idx d : Nat) (w : State) : Prop where
  base : Base hE t₀ w
  s4 : w.gpr .s4 = BitVec.ofNat 64 idx
  s6 : w.gpr .s6 = SIG + BitVec.ofNat 64 d
  s7 : w.gpr .s7 = BitVec.ofNat 64 U
  s9 : w.gpr .s9 = BitVec.ofNat 64 V

/-- `LArg` from `SHB`. -/
theorem SHB.larg {V U idx d : Nat} {u v : State} (H : SHB hE t₀ u V U idx d v) (hX : V + U + 2 ^ Fors.s p.a ≤ 2 ^ 32) :
    LArg hE t₀ (Fors.s p.a) 0 idx (d + p.n) v := by
  have hp2 := Nat.two_pow_pos (Fors.s p.a)
  refine ⟨H.base, H.a0, H.a1, H.a2, H.a3, H.a4, H.a5, fun i hi => ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega_using [hi]) with rfl | rfl | rfl | rfl
  · rw [H.v0]; omega_using [hX, hp2]
  · rw [H.v1]; omega_using [hX, hp2]
  · rw [H.v2]; decide
  · rw [H.v3]; exact hE.kp32

/-- The first block of `topHeights` for `s < a`: `levels`'s parameters and arguments. -/
theorem tb_wp {tt idx d : Nat} (C : TC p tt idx d) {v₀ w : State}
    (hI : ST hE t₀ v₀ tt idx d (2 ^ (p.a - Fors.s p.a)) w) :
    WP isa (.seq (.block (lea .t3 .s2 Layout.oN ++ lea .t4 .s2 Layout.oRoots ++
        lea .t5 .t3 (2 ^ (p.a - Fors.s p.a) * (⟨p.n, p.len⟩ : Layout).n)))
      (.seq Fors.copyLoopW (.block (([.addi .t2 .s6 ((⟨p.n, p.len⟩ : Layout).n +
          Fors.s p.a * (⟨p.n, p.len⟩ : Layout).n)] : List Instr) ++
        Tree.setParams (.imm 0) (.reg .s9) (.imm 3) (.reg .s3) ++
        [Thash4.mov .a0 .s2] ++ lea .a1 .s2 Layout.oN ++ movV .a2 (2 ^ (p.a - Fors.s p.a)) ++
        ([.li .a3 (Fors.s p.a), Thash4.mov .a4 .t2, Thash4.mov .a5 .s4] : List Instr))))) w
      fun v => LArg hE t₀ (p.a - Fors.s p.a) (Fors.s p.a) idx (d + p.n + Fors.s p.a * p.n) v ∧
        Keep [.t3, .t4, .t5, .t6, .t2, .t0, .a0, .a1, .a2, .a3, .a4, .a5] w v := by
  have hz := hE.hz
  have hn32 := hz.n32
  have hn16 := hz.n16
  have h8 := hz.n8
  obtain ⟨ha6, ha14, -, -, -, -⟩ := hE.as.facts
  have hs9 := s_le9 p.a
  have hsa := s_le p.a
  have hP := pow_s_le p.a
  have hU := pow_as_le ha14
  have hkp := hE.kp32
  have hfit := hE.scr_fit
  have hb := hI.base
  have h2a : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha14
  have h14 : (2 : Nat) ^ 14 = 16384 := rfl
  have hUs : 2 ^ (p.a - Fors.s p.a) * 2 ^ Fors.s p.a = 2 ^ p.a := by rw [← Nat.pow_add, Nat.sub_add_cancel hsa]
  have hUn : 2 ^ (p.a - Fors.s p.a) * p.n ≤ 1024 := by have := Nat.mul_le_mul hU hn32; omega_using [this]
  have e8W : 8 * (2 ^ (p.a - Fors.s p.a) * p.n / 8) = 2 ^ (p.a - Fors.s p.a) * p.n :=
    Nat.mul_div_cancel' (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h8) _)
  have han : (p.a + 1) * p.n = p.n + Fors.s p.a * p.n + (p.a - Fors.s p.a) * p.n := by
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' hsa, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hdl := C.d
  have htt2 := C.tt
  rw [Nat.succ_mul] at htt2
  have hidx32 : idx < 2 ^ 32 := by have := C.idx; omega_using [this, h2a, h14]
  have hcnt : (2 ^ (p.a - Fors.s p.a) + 8) * p.n ≤ 32 * Layout.nodeSlots := by
    rw [show Layout.nodeSlots = 520 from rfl]
    have := Nat.mul_le_mul (show 2 ^ (p.a - Fors.s p.a) + 8 ≤ 520 by omega_using [hU]) hn32; omega_using [this]
  have hsn : Fors.s p.a * p.n ≤ 288 := by have := Nat.mul_le_mul hs9 hn32; omega_using [this]
  refine WP.seq ?_
  rw [List.append_assoc, ← List.append_nil (lea .t5 .t3 _)]
  refine lea_ok (.inr (by decide)) (by decide) fun t₁ o₁ e₁ => lea_ok (.inr (by decide)) (by decide) fun t₂ o₂ e₂ => ?_
  refine lea_ok (off := 2 ^ (p.a - Fors.s p.a) * p.n) (.inl (by omega_using [hUn])) (by omega_using [hUn])
    fun t₂' o₂' e₂' => WP.block_nil (WP.seq ?_)
  have hdst : t₂.gpr .t3 + BitVec.ofNat 64 0 = at' S Layout.oN := by
    rw [BitVec.add_zero, o₂.get _ (by decide), e₁, hb.s2]
  have hsrc : t₂.gpr .t4 + BitVec.ofNat 64 0 = at' S Layout.oRoots := by
    rw [BitVec.add_zero, e₂, o₁.get _ (by decide), hb.s2]
  have hw₂ : (⟨S, 65536⟩ : Region) ∈ t₂.wr := hE.scr_mem (by rw [o₂.wr, o₁.wr, hb.wr])
  have hdisNR : Region.Disjoint ⟨at' S Layout.oN, 2 ^ (p.a - Fors.s p.a) * p.n⟩
      ⟨at' S Layout.oRoots, 2 ^ (p.a - Fors.s p.a) * p.n⟩ :=
    disj_scr S (.inl (by rw [oN_eq, oRoots_eq]; omega_using [hUn])) (by rw [oN_eq]; omega_using [hUn])
      (by rw [oRoots_eq]; omega_using [hUn])
  have hd0 : t₂.gpr .t3 = at' S Layout.oN := by rw [← hdst, BitVec.add_zero]
  have hs0 : t₂.gpr .t4 = at' S Layout.oRoots := by rw [← hsrc, BitVec.add_zero]
  have hpos : 0 < 2 ^ (p.a - Fors.s p.a) * p.n := Nat.mul_pos (Nat.two_pow_pos _) (by omega_using [hn16])
  refine WP.mono (copyLoopW_ok (A := at' S Layout.oRoots) (D := at' S Layout.oN)
    (w := 2 ^ (p.a - Fors.s p.a) * p.n / 8) (Q' := fun t₃ => Keep [.t6, .t4, .t3] t₂' t₃ ∧
      Frame [⟨at' S Layout.oN, 8 * (2 ^ (p.a - Fors.s p.a) * p.n / 8)⟩] t₂'.mem t₃.mem ∧
      bytesAt t₃.mem (at' S Layout.oN) (8 * (2 ^ (p.a - Fors.s p.a) * p.n / 8)) =
        bytesAt t₂'.mem (at' S Layout.oRoots) (8 * (2 ^ (p.a - Fors.s p.a) * p.n / 8)))
    (by omega_using [e8W, hpos]) (by omega_using [e8W, hUn]) (by rw [o₂'.get _ (by decide), hs0])
    (by rw [o₂'.get _ (by decide), hd0]) (by rw [e₂', hd0, e8W])
    (hE.al (by rw [oRoots_eq]; decide) (by rw [oRoots_eq])) (hE.al (by rw [oN_eq]; decide) (by rw [oN_eq]))
    (by rw [o₂'.rd, o₂'.wr, e8W]; exact in_scr' hw₂ (by rw [oRoots_eq]; omega_using [hUn]))
    (by rw [o₂'.wr, e8W]; exact in_scr hw₂ (by rw [oN_eq]; omega_using [hUn]))
    (by rw [e8W]; exact hdisNR) fun t₃ k₃ f₃ c₃ => ⟨k₃, f₃, c₃⟩) fun t₃ ⟨k₃, f₃, c₃⟩ => ?_
  rw [e8W] at f₃ c₃
  have O₂ : Only [.t3, .t4, .t5] w t₂' := ((o₁.trans o₂).trans o₂').mono (by simp)
  rw [O₂.mem] at f₃ c₃
  -- the parameters and arguments
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [cast_ns]
  refine wp_addi (imm := p.n + Fors.s p.a * p.n) (by omega_using [hn32, hsn]) fun t₄ u₄ => ?_
  have K₄ : Keep [.t3, .t4, .t5, .t6, .t2] w t₄ := ((O₂.keep.trans k₃).trans (upd_only u₄).keep).mono (by simp)
  refine setParams_ok (by rw [K₄.get _ (by decide), hb.s2]) hE.reg.scr_al hfit (hE.scr_mem (by rw [K₄.wr, hb.wr]))
    (by unfold SrcOk; decide) (by unfold SrcOk; decide) (by unfold SrcOk; decide) (by unfold SrcOk; decide)
    fun t₅ K₅ v₀' v₁ v₂ v₃ f₅ => ?_
  simp only [srcv] at v₀' v₁ v₂ v₃
  refine largs_ok (C := 2 ^ (p.a - Fors.s p.a)) (z := Fors.s p.a) (is := []) (by omega_using [hU])
    (by omega_using [hs9]) fun t₆ O₆ a₀ a₁ a₂ a₃ a₄ a₅ => WP.block_nil ?_
  have K₆ : Keep [.t3, .t4, .t5, .t6, .t2, .t0, .a0, .a1, .a2, .a3, .a4, .a5] w t₆ :=
    ((K₄.trans K₅).trans O₆.keep).mono (by simp)
  have hm₆ : t₆.mem = t₅.mem := O₆.mem
  have hm₄ : t₄.mem = t₃.mem := u₄.mem
  have f₆ : Frame [⟨at' S Layout.oN, 2 ^ (p.a - Fors.s p.a) * p.n⟩, ⟨at' S (Layout.oVar 3 0), 32⟩] w.mem t₆.mem := by
    rw [hm₆]; rw [hm₄] at f₅
    exact (f₃.mono fun r hr => by simp at hr ⊢; simp [hr]).trans (f₅.mono fun r hr => by simp at hr ⊢; simp [hr])
  have hb₆ : Base hE t₀ t₆ := hb.ofFrame K₆ (by decide) f₆ fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, by simp [allw], Region.sub_prefix (by
        rw [show Layout.nodeSlots = 520 from rfl]; omega_using [hUn])⟩
    · exact var3_allw S SIG σ.sp
  have g₆ : ∀ r ∈ [Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9], t₆.gpr r = w.gpr r := fun r hr =>
    K₆.get r (by revert hr; revert r; decide)
  have gt2 : t₅.gpr .t2 = SIG + BitVec.ofNat 64 (d + p.n + Fors.s p.a * p.n) := by
    rw [K₅.get _ (by decide), u₄.gpr, (O₂.keep.trans k₃).get .s6 (by decide), hI.s6, addr_add, Nat.add_assoc]
  have hV0 : (varAt t₆.mem S 3 0).toNat = 0 := by rw [hm₆, v₀']; rfl
  have hV1 : (varAt t₆.mem S 3 1).toNat = tt * 2 ^ p.a := by
    rw [hm₆, v₁, K₄.get _ (by decide), hI.s9, BitVec.toNat_ofNat]; omega_using [htt2, Nat.two_pow_pos p.a]
  have hV2 : (varAt t₆.mem S 3 2).toNat = FORS_TREE := by rw [hm₆, v₂]; rfl
  have hV3 : (varAt t₆.mem S 3 3).toNat = kp := by
    rw [hm₆, v₃, K₄.get _ (by decide), hb.s3, BitVec.toNat_ofNat]; omega_using [hkp]
  refine ⟨⟨hb₆, by rw [a₀, K₅.get _ (by decide), K₄.get _ (by decide), hb.s2],
    by rw [a₁, K₅.get _ (by decide), K₄.get _ (by decide), hb.s2], a₂, a₃, by rw [a₄, gt2],
    by rw [a₅, K₅.get _ (by decide), K₄.get _ (by decide), hI.s4], fun i hi => ?_⟩, K₆⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega_using [hi]) with rfl | rfl | rfl | rfl
  · rw [hV0]; decide
  · rw [hV1]; omega_using [htt2, Nat.two_pow_pos p.a]
  · rw [hV2]; decide
  · rw [hV3]; exact hkp

/-- The fields of `T_k`'s address: `Base` kept. -/
theorem fieldsB_ok {w : State} (hb : Base hE t₀ w) :
    WP isa (.block (lea .t2 .s2 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff) ++ setField .t2 16 4 ++
      setFieldR .t2 20 .s3 ++ setField .t2 24 0 ++ setField .t2 28 0)) w
      fun w' => Base hE t₀ w' ∧ Keep [.t2, .t0] w w' := by
  have hz := hE.hz
  have hn32 := hz.n32
  have h8 := hz.n8
  have hfit := hE.scr_fit
  have hkp := hE.kp32
  obtain ⟨-, -, -, hk35, -, -⟩ := hE.as.facts
  have hkn : p.k * p.n ≤ 35 * 32 := Nat.mul_le_mul hk35 hn32
  have e8 : 8 * (p.n / 8) = p.n := by omega_using [h8]
  have hB : Layout.laneB 0 = 3488 := rfl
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
  exact ⟨hb₅, ((((o₁.keep.trans P₂.keep).trans P₃.keep).trans P₄.keep).trans P₅.keep).mono (by simp)⟩


/-- What the arguments of `pkFors`' call of `thash` leave. -/
structure BArg (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (t₀ : State) (u : State) : Prop where
  base : Base hE t₀ u
  a0 : u.gpr .a0 = at' S (Layout.laneB 0)
  a1 : u.gpr .a1 = BitVec.ofNat 64 Layout.strideB
  a2 : u.gpr .a2 = BitVec.ofNat 64 (p.n + 32 + p.k * p.n)
  a3 : u.gpr .a3 = at' S (Layout.laneB 0 + p.n + 32)
  a4 : u.gpr .a4 = at' S Layout.oW

theorem bargsB_ok {w : State} (hb : Base hE t₀ w) :
    WP isa (.block (thashArgs ⟨p.n, p.len⟩ Layout.oB Layout.strideB (p.n + 32 + p.k * p.n))) w (BArg hE t₀) := by
  have hn32 := hE.hz.n32
  obtain ⟨-, -, -, hk35, -, -⟩ := hE.as.facts
  have hkn : p.k * p.n ≤ 35 * 32 := Nat.mul_le_mul hk35 hn32
  rw [← List.append_nil (thashArgs _ _ _ _)]
  exact bargs_ok hn32 (by omega_using [hkn, hn32]) hb.s2 fun u Ou u0 u1 u2 u3 u4 =>
    WP.block_nil ⟨hb.only Ou (by decide), u0, u1, u2, u3, u4⟩

/-- The callee's precondition at `pkFors`' call of `thash`. -/
theorem BArg.pre (hF : Front p σ S SIG kp t₀) {u : State} (h : BArg hE t₀ u) :
    (thash4Contract (famOf p) 1 p.n).pre (u.callEntry.withRegions [] (t1wrB S)) ∧ Covers (t1wrB S) u.wr := by
  have hz := hE.hz
  have hn32 := hz.n32
  have h8 := hz.n8
  obtain ⟨-, -, -, hk35, -, -⟩ := hE.as.facts
  have hkn : p.k * p.n ≤ 35 * 32 := Nat.mul_le_mul hk35 hn32
  have henv := h.base.env hF
  exact t1preB hn32 (hE.scr_mem h.base.wr) hE.scr_fit hE.reg.scr_al h.a0 h.a1 h.a2 h.a3 h.a4 (by omega_using [])
    (by rw [Nat.add_mod, Nat.add_mod p.n, Nat.mul_mod, h8]; omega_using []) (by rw [strideB_eq]; omega_using [hkn, hn32])
    (FamOk.of_fam7 hz.fam).lenK (by rw [h.base.sp]; exact hE.reg.sp_al) (by rw [h.base.sp]; exact hE.reg.sp_le)
    (by rw [h.base.sp]; exact hE.stk) (by rw [henv.seedB 0 (by decide)]; exact henv.ready)

/-- `pkFors`' call of `thash`: `Base` kept. -/
theorem tcallB_wp (hF : Front p σ S SIG kp t₀) {t1 : Prog isa}
    (hv1 : Verified RISCV64.target t1 (thash4Contract (famOf p) 1 p.n)) (hd1 : sdepth t1 ≤ t4Stack) (name : String)
    {w : State} (hb : Base hE t₀ w) :
    WP isa (thashCall ⟨p.n, p.len⟩ name t1 Layout.oB Layout.strideB (p.n + 32 + p.k * p.n)) w (Base hE t₀) := by
  have hz := hE.hz
  have hn32 := hz.n32
  have h8 := hz.n8
  obtain ⟨-, -, -, hk35, -, -⟩ := hE.as.facts
  have hkn : p.k * p.n ≤ 35 * 32 := Nat.mul_le_mul hk35 hn32
  refine WP.seq (WP.mono (bargsB_ok hb) fun u hu => ?_)
  have henv := hu.base.env hF
  refine t1callB_ok hv1 hd1 name hn32 (hE.scr_mem hu.base.wr) hE.scr_fit hE.reg.scr_al hu.a0 hu.a1 hu.a2 hu.a3 hu.a4
    (by omega_using []) (by rw [Nat.add_mod, Nat.add_mod p.n, Nat.mul_mod, h8]; omega_using [])
    (by rw [strideB_eq]; omega_using [hkn, hn32]) (FamOk.of_fam7 hz.fam).lenK (by rw [hu.base.sp]; exact hE.reg.sp_al)
    (by rw [hu.base.sp]; exact hE.reg.sp_le) (by rw [hu.base.sp]; exact hE.stk)
    (by rw [henv.seedB 0 (by decide)]; exact henv.ready) fun s' hrd hwr hsp hpres _ hfr => ?_
  rw [hu.base.sp] at hfr
  exact hu.base.ofFrame' hrd hwr hsp (fun r hr => hpres r (lr_pres r hr)) hfr (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨⟨at' S (Layout.laneB 0 + p.n + 16), Layout.strideB - p.n - 16⟩, by simp [allw],
        Offset.sub S (by omega_using []) (by rw [strideB_eq]; omega_using [hn32])⟩
    · exact ⟨_, by simp [allw], fun _ h => h⟩
    · exact ⟨_, by simp [allw], fun _ h => h⟩)

theorem TL.zero (hF : Front p σ S SIG kp t₀) : TL hE t₀ 0 t₀ :=
  ⟨Base.of_front hF, by rw [hF.s5]; rfl, by rw [hF.s6, Nat.zero_mul, BitVec.add_zero],
    by rw [hF.s9, Nat.zero_mul]; rfl, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

end

section
variable {σ₁ σ₂ : State} {S SIG : Addr} {kp₁ kp₂ : Nat} {pk₁ a₁ sk₁ pk₂ a₂ sk₂ : List Byte}
  {hE₁ : Entry p σ₁ S SIG kp₁ pk₁ a₁ sk₁} {hE₂ : Entry p σ₂ S SIG kp₂ pk₂ a₂ sk₂} {t₀₁ t₀₂ : State}

theorem LS.agree {V U J i₁ i₂ d : Nat} {a b : State} (h₁ : LS hE₁ t₀₁ V U J i₁ d a)
    (h₂ : LS hE₂ t₀₂ V U J i₂ d b) (hsp : σ₁.sp = σ₂.sp) {rs : List Reg}
    (hrs : ∀ r ∈ rs, r ∈ [Reg.s2, .s6, .s7, .s8, .s9] := by decide) : a.sp = b.sp ∧ ∀ r ∈ rs, a.gpr r = b.gpr r := by
  refine ⟨by rw [h₁.base.sp, h₂.base.sp, hsp], fun r hr => ?_⟩
  have := hrs r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl
  · rw [h₁.base.s2, h₂.base.s2]
  · rw [h₁.s6, h₂.s6]
  · rw [h₁.s7, h₂.s7]
  · rw [h₁.s8, h₂.s8]
  · rw [h₁.s9, h₂.s9]

/-- A call of `thash4` on the lanes `A`, in two runs. -/
theorem acall_rel (hz : Sz p) (hN : AsN p) (hF₁ : Front p σ₁ S SIG kp₁ t₀₁) (hF₂ : Front p σ₂ S SIG kp₂ t₀₂)
    (hsp : σ₁.sp = σ₂.sp) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (name : String) :
    RelCT isa (fun a b => Base hE₁ t₀₁ a ∧ Base hE₂ t₀₂ b)
      (thashCall ⟨p.n, p.len⟩ name t4 Layout.oA Layout.strideA (2 * p.n + 32)) fun _ _ => True := by
  unfold thashCall
  refine relSeq (B₁ := AArgs hE₁ t₀₁) (B₂ := AArgs hE₂ t₀₂)
    (ct_argsA hz hN fun a b ⟨ha, hb⟩ => ⟨by rw [ha.sp, hb.sp, hsp], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [ha.s2, hb.s2]⟩)
    (fun a ha => WP.mono (aargs_ok ha) fun u h => h.1) (fun b hb => WP.mono (aargs_ok hb) fun u h => h.1) ?_
  refine RelCT.call hv.1 hv.2.1 [] (Levels.t4wr S) fun u v ⟨hu, hv'⟩ => ?_
  obtain ⟨p₁, c₁, w₁⟩ := aargs_pre hF₁ hu
  obtain ⟨p₂, c₂, w₂⟩ := aargs_pre hF₂ hv'
  refine ⟨p₁, p₂, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, c₁, w₁, c₂, w₂⟩
  · rw [Levels.ce_gpr _ _ (by decide), Levels.ce_gpr _ _ (by decide), hu.a0, hv'.a0]
  · rw [Levels.ce_gpr _ _ (by decide), Levels.ce_gpr _ _ (by decide), hu.a1, hv'.a1]
  · rw [Levels.ce_gpr _ _ (by decide), Levels.ce_gpr _ _ (by decide), hu.a2, hv'.a2]
  · rw [Levels.ce_gpr _ _ (by decide), Levels.ce_gpr _ _ (by decide), hu.a3, hv'.a3]
  · rw [Levels.ce_gpr _ _ (by decide), Levels.ce_gpr _ _ (by decide), hu.a4, hv'.a4]
  · simp only [State.withRegions_sp, State.callEntry_sp]; rw [hu.base.sp, hv'.base.sp, hsp]

/-- Four leaves, in two runs at the same leaf of the same subtree of the same tree. -/
theorem leaf_rel (hz : Sz p) (hN : AsN p) (hF₁ : Front p σ₁ S SIG kp₁ t₀₁) (hF₂ : Front p σ₂ S SIG kp₂ t₀₂)
    (hsp : σ₁.sp = σ₂.sp) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name : String)
    {V U J i₁ i₂ d : Nat} (hidx₁ : i₁ < 2 ^ 32) (hidx₂ : i₂ < 2 ^ 32) (hX : V + U + J + 3 < 2 ^ 32)
    (hdl : d + p.n ≤ p.forsSigLen) :
    RelCT isa (fun a b => LS hE₁ t₀₁ V U J i₁ d a ∧ LS hE₂ t₀₂ V U J i₂ d b)
      (Fors.leafBody ⟨p.n, p.len⟩ p.a name t4) fun _ _ => True := by
  unfold Fors.leafBody
  refine relSeq (B₁ := LS hE₁ t₀₁ V U J i₁ d) (B₂ := LS hE₂ t₀₂ V U J i₂ d)
    (ct_lanes hz hN fun a b ⟨ha, hb⟩ => ha.agree hb hsp)
    (fun a ha => WP.mono (lanes_ok hF₁ ha.base ha.s9 ha.s7 ha.s8 hX) fun t h =>
      ha.of h.1 fun r hr => h.2.1.get r (by revert hr; revert r; decide))
    (fun a ha => WP.mono (lanes_ok hF₂ ha.base ha.s9 ha.s7 ha.s8 hX) fun t h =>
      ha.of h.1 fun r hr => h.2.1.get r (by revert hr; revert r; decide)) ?_
  have ac : RelCT isa (fun a b => LS hE₁ t₀₁ V U J i₁ d a ∧ LS hE₂ t₀₂ V U J i₂ d b)
      (thashCall ⟨p.n, p.len⟩ name t4 Layout.oA Layout.strideA (2 * p.n + 32)) fun _ _ => True :=
    RelCT.mono (acall_rel hz hN hF₁ hF₂ hsp hv name) (fun a b h => ⟨h.1.base, h.2.base⟩) fun _ _ _ => trivial
  refine relSeq (B₁ := LS hE₁ t₀₁ V U J i₁ d) (B₂ := LS hE₂ t₀₂ V U J i₂ d) ac
    (fun a ha => acall_ok hF₁ hv hd name ha.base fun t' hb' hp _ _ =>
      ha.of hb' fun r hr => hp r (by revert hr; revert r; decide))
    (fun a ha => acall_ok hF₂ hv hd name ha.base fun t' hb' hp _ _ =>
      ha.of hb' fun r hr => hp r (by revert hr; revert r; decide)) ?_
  refine relSeq (B₁ := LS hE₁ t₀₁ V U J i₁ d) (B₂ := LS hE₂ t₀₂ V U J i₂ d)
    (ct_cap hz hN fun a b ⟨ha, hb⟩ => ha.agree hb hsp)
    (fun a ha => WP.seq (WP.mono (caps_ok (U := U) (J := J) ha.base ha.s7 ha.s8 ha.s4 ha.s6 hidx₁
      (by omega_using [hX]) hdl) fun t' ⟨hb', hk, _, _⟩ => WP.mono (typesB_ok hb') fun t'' ⟨hb'', hk'⟩ =>
        ha.of hb'' fun r hr => by
          rw [hk'.get r (by revert hr; revert r; decide), hk.get r (by revert hr; revert r; decide)]))
    (fun a ha => WP.seq (WP.mono (caps_ok (U := U) (J := J) ha.base ha.s7 ha.s8 ha.s4 ha.s6 hidx₂
      (by omega_using [hX]) hdl) fun t' ⟨hb', hk, _, _⟩ => WP.mono (typesB_ok hb') fun t'' ⟨hb'', hk'⟩ =>
        ha.of hb'' fun r hr => by
          rw [hk'.get r (by revert hr; revert r; decide), hk.get r (by revert hr; revert r; decide)])) ?_
  refine relSeq (B₁ := LS hE₁ t₀₁ V U J i₁ d) (B₂ := LS hE₂ t₀₂ V U J i₂ d) ac
    (fun a ha => acall_ok hF₁ hv hd name ha.base fun t' hb' hp _ _ =>
      ha.of hb' fun r hr => hp r (by revert hr; revert r; decide))
    (fun a ha => acall_ok hF₂ hv hd name ha.base fun t' hb' hp _ _ =>
      ha.of hb' fun r hr => hp r (by revert hr; revert r; decide)) ?_
  exact ct_out hz hN fun a b ⟨ha, hb⟩ => ha.agree hb hsp

/-- The loop of a subtree's leaves, in two runs. -/
theorem leaves_rel (hz : Sz p) (hN : AsN p) (hF₁ : Front p σ₁ S SIG kp₁ t₀₁) (hF₂ : Front p σ₂ S SIG kp₂ t₀₂)
    (hsp : σ₁.sp = σ₂.sp) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name : String)
    {V U i₁ i₂ d : Nat} {u₁ u₂ : State}
    (h4₁ : u₁.gpr .s4 = BitVec.ofNat 64 i₁) (h6₁ : u₁.gpr .s6 = SIG + BitVec.ofNat 64 d)
    (h7₁ : u₁.gpr .s7 = BitVec.ofNat 64 U) (h9₁ : u₁.gpr .s9 = BitVec.ofNat 64 V)
    (h4₂ : u₂.gpr .s4 = BitVec.ofNat 64 i₂) (h6₂ : u₂.gpr .s6 = SIG + BitVec.ofNat 64 d)
    (h7₂ : u₂.gpr .s7 = BitVec.ofNat 64 U) (h9₂ : u₂.gpr .s9 = BitVec.ofNat 64 V)
    (hidx₁ : i₁ < 2 ^ 32) (hidx₂ : i₂ < 2 ^ 32) (hX : V + U + 2 ^ Fors.s p.a ≤ 2 ^ 32)
    (hdl : d + p.n ≤ p.forsSigLen) (n : Nat) :
    RelCT isa (fun a b => LIm hE₁ t₀₁ u₁ V U i₁ d n a ∧ LIm hE₂ t₀₂ u₂ V U i₂ d n b)
      (.loop (Fors.leafBody ⟨p.n, p.len⟩ p.a name t4) (.nonzero .t0))
      fun a b => LI hE₁ t₀₁ u₁ V U i₁ d (2 ^ Fors.s p.a) a ∧ LI hE₂ t₀₂ u₂ V U i₂ d (2 ^ Fors.s p.a) b := by
  refine relLoop (fun m => !decide (m = 1)) (fun m => m - 1) (fun m => ?_)
    (leaves_step hF₁ hv hd name h4₁ h6₁ h7₁ h9₁ hidx₁ hX hdl) (leaves_step hF₂ hv hd name h4₂ h6₂ h7₂ h9₂ hidx₂ hX hdl) n
  by_cases hm : 1 ≤ m ∧ 4 * m ≤ 2 ^ Fors.s p.a
  · refine RelCT.mono (leaf_rel (hE₁ := hE₁) (hE₂ := hE₂) hz hN hF₁ hF₂ hsp hv hd name (V := V) (U := U) (J := 2 ^ Fors.s p.a - 4 * m)
      (d := d) hidx₁ hidx₂ (by omega_using [hX, hm]) (by omega_using [hdl]))
      (fun a b ⟨⟨_, J, hJ, ha⟩, ⟨_, J', hJ', hb⟩⟩ => ⟨?_, ?_⟩) fun _ _ h => h
    · have e : J = 2 ^ Fors.s p.a - 4 * m := by omega_using [hJ]
      exact ⟨ha.base, by rw [ha.regs _ (by simp), h4₁], by rw [ha.regs _ (by simp), h6₁],
        by rw [ha.regs _ (by simp), h7₁], by rw [ha.s8, e], by rw [ha.regs _ (by simp), h9₁]⟩
    · have e : J' = 2 ^ Fors.s p.a - 4 * m := by omega_using [hJ']
      exact ⟨hb.base, by rw [hb.regs _ (by simp), h4₂], by rw [hb.regs _ (by simp), h6₂],
        by rw [hb.regs _ (by simp), h7₂], by rw [hb.s8, e], by rw [hb.regs _ (by simp), h9₂]⟩
  · exact RelCT.of_false fun a b ⟨⟨h1, J, hJ, _⟩, _⟩ => hm ⟨h1, by omega_using [hJ]⟩

/-- A call of `levels`, in two runs. -/
theorem lcall_rel (hz : Sz p) (hF₁ : Front p σ₁ S SIG kp₁ t₀₁) (hF₂ : Front p σ₂ S SIG kp₂ t₀₂)
    (hsp : σ₁.sp = σ₂.sp) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name ln : String)
    {h z₀ i₁ i₂ dA : Nat} (hh : 1 ≤ h) (hh9 : h ≤ 9) (hz₀ : z₀ + h ≤ 14) (hidx₁ : i₁ < 2 ^ 32) (hidx₂ : i₂ < 2 ^ 32)
    (hdA : dA + h * p.n ≤ p.forsSigLen) :
    RelCT isa (fun a b => LArg hE₁ t₀₁ h z₀ i₁ dA a ∧ LArg hE₂ t₀₂ h z₀ i₂ dA b)
      (.call ln (Tree.levels ⟨p.n, p.len⟩ name t4)) fun _ _ => True := by
  refine RelCT.call (Levels.levels_correct hz hv hd name) (Levels.levels_ct hz hv hd name) []
    [⟨S, scratchLen⟩, ⟨SIG + BitVec.ofNat 64 dA, h * p.n⟩] fun u v ⟨hu, hv'⟩ => ?_
  obtain ⟨p₁, c₁⟩ := lpre_ok hF₁ hu.base hu.a0 hu.a1 hu.a2 hu.a3 hu.a4 hu.a5 hh hh9 hz₀ hidx₁ hdA hu.vars
  obtain ⟨p₂, c₂⟩ := lpre_ok hF₂ hv'.base hv'.a0 hv'.a1 hv'.a2 hv'.a3 hv'.a4 hv'.a5 hh hh9 hz₀ hidx₂ hdA hv'.vars
  refine ⟨p₁, p₂, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [List.nil_append]; exact Covers.right c₁, c₁,
    by rw [List.nil_append]; exact Covers.right c₂, c₂⟩
  · rw [Levels.ce_gpr _ _ (by decide), Levels.ce_gpr _ _ (by decide), hu.a0, hv'.a0]
  · rw [Levels.ce_gpr _ _ (by decide), Levels.ce_gpr _ _ (by decide), hu.a1, hv'.a1]
  · rw [Levels.ce_gpr _ _ (by decide), Levels.ce_gpr _ _ (by decide), hu.a2, hv'.a2]
  · rw [Levels.ce_gpr _ _ (by decide), Levels.ce_gpr _ _ (by decide), hu.a3, hv'.a3]
  · rw [Levels.ce_gpr _ _ (by decide), Levels.ce_gpr _ _ (by decide), hu.a4, hv'.a4]
  · simp only [State.withRegions_sp, State.callEntry_sp]; rw [hu.base.sp, hv'.base.sp, hsp]

/-- A subtree's heights, in two runs. -/
theorem subH_rel (hz : Sz p) (hN : AsN p) (hF₁ : Front p σ₁ S SIG kp₁ t₀₁) (hF₂ : Front p σ₂ S SIG kp₂ t₀₂)
    (hsp : σ₁.sp = σ₂.sp) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name ln : String)
    {V U i₁ i₂ d : Nat} (hidx₁ : i₁ < 2 ^ 32) (hidx₂ : i₂ < 2 ^ 32) (hX : V + U + 2 ^ Fors.s p.a ≤ 2 ^ 32)
    (hdl : d + (p.a + 1) * p.n ≤ p.forsSigLen) :
    RelCT isa (fun a b => SP hE₁ t₀₁ V U i₁ d a ∧ SP hE₂ t₀₂ V U i₂ d b)
      (Fors.subtreeHeights ⟨p.n, p.len⟩ p.a name ln t4) fun _ _ => True := by
  have hn32 := hz.n32
  obtain ⟨ha6, -, -, -, -, -⟩ := (hN.as).facts
  have hs9 := s_le9 p.a
  have hsa := s_le p.a
  have hs6 := s_ge ha6
  have hsn : Fors.s p.a * p.n ≤ p.a * p.n := Nat.mul_le_mul_right _ hsa
  have han : (p.a + 1) * p.n = p.a * p.n + p.n := Nat.succ_mul _ _
  unfold Fors.subtreeHeights
  refine relSeq (B₁ := fun v => ∃ u, SP hE₁ t₀₁ V U i₁ d u ∧ SHB hE₁ t₀₁ u V U i₁ d v)
    (B₂ := fun v => ∃ u, SP hE₂ t₀₂ V U i₂ d u ∧ SHB hE₂ t₀₂ u V U i₂ d v)
    (ct_sb hN fun a b ⟨ha, hb⟩ => ⟨by rw [ha.base.sp, hb.base.sp, hsp], fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [ha.base.s2, hb.base.s2]
      · rw [ha.s6, hb.s6]
      · rw [ha.s7, hb.s7]
      · rw [ha.s9, hb.s9]⟩)
    (fun a ha => WP.mono (shb_ok ha.base ha.s4 ha.s6 ha.s7 ha.s9 hX) fun v hv => ⟨a, ha, hv⟩)
    (fun a ha => WP.mono (shb_ok ha.base ha.s4 ha.s6 ha.s7 ha.s9 hX) fun v hv => ⟨a, ha, hv⟩) ?_
  refine relSeq (B₁ := fun x => Base hE₁ t₀₁ x ∧ x.gpr .s7 = BitVec.ofNat 64 U)
    (B₂ := fun x => Base hE₂ t₀₂ x ∧ x.gpr .s7 = BitVec.ofNat 64 U)
    (RelCT.mono (lcall_rel hz hF₁ hF₂ hsp hv hd name ln (h := Fors.s p.a) (z₀ := 0) (dA := d + p.n)
      (by omega_using [hs6]) hs9 (by omega_using [hs9]) hidx₁ hidx₂ (by omega_using [hdl, han, hsn]))
      (fun a b ⟨⟨_, _, ha⟩, ⟨_, _, hb⟩⟩ => ⟨ha.larg hX, hb.larg hX⟩) fun _ _ _ => trivial)
    (fun v ⟨u, hu, H⟩ => lcall_ok hF₁ hv hd name ln H.base H.a0 H.a1 H.a2 H.a3 H.a4 H.a5
      (by omega_using [hs6]) hs9 (by omega_using [hs9]) hidx₁ (by omega_using [hdl, han, hsn]) (H.larg hX).vars
      fun s' hb' hp _ _ _ => ⟨hb', by rw [hp _ (by decide), H.keep.get _ (by decide), hu.s7]⟩)
    (fun v ⟨u, hu, H⟩ => lcall_ok hF₂ hv hd name ln H.base H.a0 H.a1 H.a2 H.a3 H.a4 H.a5
      (by omega_using [hs6]) hs9 (by omega_using [hs9]) hidx₂ (by omega_using [hdl, han, hsn]) (H.larg hX).vars
      fun s' hb' hp _ _ _ => ⟨hb', by rw [hp _ (by decide), H.keep.get _ (by decide), hu.s7]⟩) ?_
  exact ct_rc hN fun a b ⟨ha, hb⟩ => ⟨by rw [ha.1.sp, hb.1.sp, hsp], fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [ha.1.s2, hb.1.s2]
    · rw [ha.2, hb.2]⟩

/-- A subtree, in two runs at the same subtree of the same tree. -/
theorem sub_rel (hz : Sz p) (hN : AsN p) (hF₁ : Front p σ₁ S SIG kp₁ t₀₁) (hF₂ : Front p σ₂ S SIG kp₂ t₀₂)
    (hsp : σ₁.sp = σ₂.sp) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name ln : String)
    {tt i₁ i₂ d u : Nat} (C₁ : TC p tt i₁ d) (C₂ : TC p tt i₂ d) (hu : u < 2 ^ (p.a - Fors.s p.a)) {v₁ v₂ : State} :
    RelCT isa (fun a b => ST hE₁ t₀₁ v₁ tt i₁ d u a ∧ ST hE₂ t₀₂ v₂ tt i₂ d u b)
      (Fors.subtreeBody ⟨p.n, p.len⟩ p.a name ln t4) fun _ _ => True := by
  have hn32 := hz.n32
  obtain ⟨ha6, ha14, -, -, -, -⟩ := (hN.as).facts
  have hsa := s_le p.a
  have hp2 := Nat.two_pow_pos (Fors.s p.a)
  have h2a : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha14
  have h14 : (2 : Nat) ^ 14 = 16384 := rfl
  have hUs : 2 ^ (p.a - Fors.s p.a) * 2 ^ Fors.s p.a = 2 ^ p.a := by rw [← Nat.pow_add, Nat.sub_add_cancel hsa]
  have hu1 : u * 2 ^ Fors.s p.a + 2 ^ Fors.s p.a ≤ 2 ^ p.a := by
    rw [← Nat.succ_mul, ← hUs]; exact Nat.mul_le_mul_right _ hu
  have has : p.a - Fors.s p.a ≤ 5 := by unfold Fors.s; omega_using [ha14]
  have hU32 : 2 ^ (p.a - Fors.s p.a) ≤ 32 :=
    calc 2 ^ (p.a - Fors.s p.a) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) has
      _ = 32 := rfl
  have htt := C₁.tt
  rw [Nat.succ_mul] at htt
  have hX : tt * 2 ^ p.a + u * 2 ^ Fors.s p.a + 2 ^ Fors.s p.a ≤ 2 ^ 32 := by omega_using [htt, hu1]
  have hidx₁ : i₁ < 2 ^ 32 := by have := C₁.idx; omega_using [this, h2a, h14]
  have hidx₂ : i₂ < 2 ^ 32 := by have := C₂.idx; omega_using [this, h2a, h14]
  have hdl := C₁.d
  have han : (p.a + 1) * p.n = p.a * p.n + p.n := Nat.succ_mul _ _
  have hdvV : 2 ^ Fors.s p.a ∣ tt * 2 ^ p.a := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 hsa) _
  have hdvU : 2 ^ Fors.s p.a ∣ u * 2 ^ Fors.s p.a := Nat.dvd_mul_left _ _
  have hR : u * 2 ^ Fors.s p.a / 2 ^ Fors.s p.a < 32 := by
    rw [Nat.mul_div_cancel _ hp2]; omega_using [hu, hU32]
  unfold Fors.subtreeBody
  refine relSeq (B₁ := LS hE₁ t₀₁ (tt * 2 ^ p.a) (u * 2 ^ Fors.s p.a) 0 i₁ d)
    (B₂ := LS hE₂ t₀₂ (tt * 2 ^ p.a) (u * 2 ^ Fors.s p.a) 0 i₂ d)
    (ct_li8 fun a b ⟨ha, hb⟩ => ⟨by rw [ha.base.sp, hb.base.sp, hsp], fun _ h => absurd h List.not_mem_nil⟩)
    (fun a ha => wp_li (imm := 0) (by decide) fun w uw => WP.block_nil ⟨ha.base.only (upd_only uw) (by decide),
      by rw [uw.other _ (by decide), ha.s4], by rw [uw.other _ (by decide), ha.s6],
      by rw [uw.other _ (by decide), ha.s7], by rw [uw.gpr], by rw [uw.other _ (by decide), ha.s9]⟩)
    (fun a ha => wp_li (imm := 0) (by decide) fun w uw => WP.block_nil ⟨ha.base.only (upd_only uw) (by decide),
      by rw [uw.other _ (by decide), ha.s4], by rw [uw.other _ (by decide), ha.s6],
      by rw [uw.other _ (by decide), ha.s7], by rw [uw.gpr], by rw [uw.other _ (by decide), ha.s9]⟩) ?_
  refine rel_fix fun w₁ w₂ hw₁ hw₂ => ?_
  refine relSeq (B₁ := LI hE₁ t₀₁ w₁ (tt * 2 ^ p.a) (u * 2 ^ Fors.s p.a) i₁ d (2 ^ Fors.s p.a))
    (B₂ := LI hE₂ t₀₂ w₂ (tt * 2 ^ p.a) (u * 2 ^ Fors.s p.a) i₂ d (2 ^ Fors.s p.a))
    (RelCT.mono (leaves_rel (hE₁ := hE₁) (hE₂ := hE₂) hz hN hF₁ hF₂ hsp hv hd name hw₁.s4 hw₁.s6 hw₁.s7 hw₁.s9 hw₂.s4 hw₂.s6 hw₂.s7 hw₂.s9
      hidx₁ hidx₂ (by omega_using [hX]) (by omega_using [hdl, han]) (2 ^ Fors.s p.a / 4))
      (fun a b ⟨e₁, e₂⟩ => by
        subst e₁ e₂
        exact ⟨LIm.init hw₁.base (by rw [hw₁.s8]; rfl), LIm.init hw₂.base (by rw [hw₂.s8]; rfl)⟩)
      fun _ _ _ => trivial)
    (fun a e => by
      subst e
      exact leaves_ok hF₁ hv hd name hw₁.base hw₁.s4 hw₁.s6 hw₁.s7 (by rw [hw₁.s8]; rfl) hw₁.s9 hidx₁
        (by omega_using [hX]) (by omega_using [hdl, han]))
    (fun a e => by
      subst e
      exact leaves_ok hF₂ hv hd name hw₂.base hw₂.s4 hw₂.s6 hw₂.s7 (by rw [hw₂.s8]; rfl) hw₂.s9 hidx₂
        (by omega_using [hX]) (by omega_using [hdl, han])) ?_
  refine relSeq (B₁ := fun x => Base hE₁ t₀₁ x ∧ x.gpr .s7 = BitVec.ofNat 64 (u * 2 ^ Fors.s p.a))
    (B₂ := fun x => Base hE₂ t₀₂ x ∧ x.gpr .s7 = BitVec.ofNat 64 (u * 2 ^ Fors.s p.a))
    (RelCT.mono (subH_rel hz hN hF₁ hF₂ hsp hv hd name ln (V := tt * 2 ^ p.a) (U := u * 2 ^ Fors.s p.a) (d := d)
      hidx₁ hidx₂ (by omega_using [hX]) hdl)
      (fun a b ⟨ha, hb⟩ => ⟨⟨ha.base, by rw [ha.regs _ (by simp), hw₁.s4], by rw [ha.regs _ (by simp), hw₁.s6],
        by rw [ha.regs _ (by simp), hw₁.s7], by rw [ha.regs _ (by simp), hw₁.s9]⟩,
        ⟨hb.base, by rw [hb.regs _ (by simp), hw₂.s4], by rw [hb.regs _ (by simp), hw₂.s6],
        by rw [hb.regs _ (by simp), hw₂.s7], by rw [hb.regs _ (by simp), hw₂.s9]⟩⟩) fun _ _ _ => trivial)
    (fun a ha => WP.mono (subH_ok hF₁ hv hd name ln ha.base (by rw [ha.regs _ (by simp), hw₁.s4])
      (by rw [ha.regs _ (by simp), hw₁.s6]) (by rw [ha.regs _ (by simp), hw₁.s7]) (by rw [ha.regs _ (by simp), hw₁.s9])
      hidx₁ (by omega_using [hX]) hdl hdvV hdvU hR (fun i hi => ha.nodes i hi)) fun x hx =>
        ⟨hx.base, by rw [hx.regs _ (by simp), ha.regs _ (by simp), hw₁.s7]⟩)
    (fun a ha => WP.mono (subH_ok hF₂ hv hd name ln ha.base (by rw [ha.regs _ (by simp), hw₂.s4])
      (by rw [ha.regs _ (by simp), hw₂.s6]) (by rw [ha.regs _ (by simp), hw₂.s7]) (by rw [ha.regs _ (by simp), hw₂.s9])
      hidx₂ (by omega_using [hX]) hdl hdvV hdvU hR (fun i hi => ha.nodes i hi)) fun x hx =>
        ⟨hx.base, by rw [hx.regs _ (by simp), ha.regs _ (by simp), hw₂.s7]⟩) ?_
  exact ct_subTail hN fun a b ⟨ha, hb⟩ => ⟨by rw [ha.1.sp, hb.1.sp, hsp], fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [ha.2, hb.2]⟩

/-- The loop of a tree's subtrees, in two runs. -/
theorem subs_rel (hz : Sz p) (hN : AsN p) (hF₁ : Front p σ₁ S SIG kp₁ t₀₁) (hF₂ : Front p σ₂ S SIG kp₂ t₀₂)
    (hsp : σ₁.sp = σ₂.sp) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name ln : String)
    {tt i₁ i₂ d : Nat} (C₁ : TC p tt i₁ d) (C₂ : TC p tt i₂ d) {v₁ v₂ : State} (n : Nat) :
    RelCT isa (fun a b => SI hE₁ t₀₁ v₁ tt i₁ d n a ∧ SI hE₂ t₀₂ v₂ tt i₂ d n b)
      (.loop (Fors.subtreeBody ⟨p.n, p.len⟩ p.a name ln t4) (.nonzero .t0))
      fun a b => ST hE₁ t₀₁ v₁ tt i₁ d (2 ^ (p.a - Fors.s p.a)) a ∧ ST hE₂ t₀₂ v₂ tt i₂ d (2 ^ (p.a - Fors.s p.a)) b := by
  refine relLoop (fun m => !decide (m = 1)) (fun m => m - 1) (fun m => ?_)
    (subs_step hF₁ hv hd name ln C₁) (subs_step hF₂ hv hd name ln C₂) n
  by_cases hm : 0 < m ∧ m ≤ 2 ^ (p.a - Fors.s p.a)
  · exact RelCT.mono (sub_rel (hE₁ := hE₁) (hE₂ := hE₂) hz hN hF₁ hF₂ hsp hv hd name ln C₁ C₂
      (u := 2 ^ (p.a - Fors.s p.a) - m) (by omega_using [hm]))
      (fun a b ⟨⟨u, hu, _, ha⟩, ⟨u', hu', _, hb⟩⟩ => by
        obtain rfl : u = 2 ^ (p.a - Fors.s p.a) - m := by omega_using [hu]
        obtain rfl : u' = 2 ^ (p.a - Fors.s p.a) - m := by omega_using [hu']
        exact ⟨ha, hb⟩) fun _ _ h => h
  · exact RelCT.of_false fun a b ⟨⟨u, hu, h0, _⟩, _⟩ => hm ⟨h0, by omega_using [hu]⟩

/-- `topHeights`, in two runs at the same tree. -/
theorem top_rel (hz : Sz p) (hN : AsN p) (hF₁ : Front p σ₁ S SIG kp₁ t₀₁) (hF₂ : Front p σ₂ S SIG kp₂ t₀₂)
    (hsp : σ₁.sp = σ₂.sp) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name ln : String)
    {tt i₁ i₂ d : Nat} (C₁ : TC p tt i₁ d) (C₂ : TC p tt i₂ d) {v₁ v₂ : State} :
    RelCT isa (fun a b => ST hE₁ t₀₁ v₁ tt i₁ d (2 ^ (p.a - Fors.s p.a)) a ∧
        ST hE₂ t₀₂ v₂ tt i₂ d (2 ^ (p.a - Fors.s p.a)) b)
      (Fors.topHeights ⟨p.n, p.len⟩ p.a name ln t4) fun _ _ => True := by
  have hn32 := hz.n32
  obtain ⟨-, ha14, -, -, -, -⟩ := (hN.as).facts
  have hsa := s_le p.a
  have h2a : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha14
  have h14 : (2 : Nat) ^ 14 = 16384 := rfl
  have hidx₁ : i₁ < 2 ^ 32 := by have := C₁.idx; omega_using [this, h2a, h14]
  have hidx₂ : i₂ < 2 ^ 32 := by have := C₂.idx; omega_using [this, h2a, h14]
  have han : (p.a + 1) * p.n = p.n + Fors.s p.a * p.n + (p.a - Fors.s p.a) * p.n := by
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' hsa, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hdl := C₁.d
  have rB : Agree (fun a b => (Base hE₁ t₀₁ a ∧ a.gpr .s5 = BitVec.ofNat 64 tt) ∧
      (Base hE₂ t₀₂ b ∧ b.gpr .s5 = BitVec.ofNat 64 tt)) [.s2, .s5] := fun a b ⟨ha, hb⟩ =>
    ⟨by rw [ha.1.sp, hb.1.sp, hsp], fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [ha.1.s2, hb.1.s2]
      · rw [ha.2, hb.2]⟩
  unfold Fors.topHeights
  by_cases hc : Fors.s p.a < p.a
  · rw [ite_eq_left hc]
    have hh : 1 ≤ p.a - Fors.s p.a := by omega_using [hc]
    have hh9 : p.a - Fors.s p.a ≤ 9 := by unfold Fors.s; omega_using [ha14]
    have hz₀ : Fors.s p.a + (p.a - Fors.s p.a) ≤ 14 := by omega_using [hsa, ha14]
    have hdA : d + p.n + Fors.s p.a * p.n + (p.a - Fors.s p.a) * p.n ≤ p.forsSigLen := by omega_using [hdl, han]
    refine relSeq (B₁ := fun x => Base hE₁ t₀₁ x ∧ x.gpr .s5 = BitVec.ofNat 64 tt)
      (B₂ := fun x => Base hE₂ t₀₂ x ∧ x.gpr .s5 = BitVec.ofNat 64 tt) ?_ ?_ ?_ (ct_rootB hz hN rB)
    · refine relSeq
        (B₁ := fun x => LArg hE₁ t₀₁ (p.a - Fors.s p.a) (Fors.s p.a) i₁ (d + p.n + Fors.s p.a * p.n) x)
        (B₂ := fun x => LArg hE₂ t₀₂ (p.a - Fors.s p.a) (Fors.s p.a) i₂ (d + p.n + Fors.s p.a * p.n) x)
        (ct_top hN fun a b ⟨ha, hb⟩ => ⟨by rw [ha.base.sp, hb.base.sp, hsp], fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · rw [ha.base.s2, hb.base.s2]
          · rw [ha.s6, hb.s6]
          · rw [ha.s9, hb.s9]⟩)
        (fun a ha => WP.mono (tb_wp C₁ ha) fun x h => h.1) (fun a ha => WP.mono (tb_wp C₂ ha) fun x h => h.1)
        (lcall_rel hz hF₁ hF₂ hsp hv hd name ln hh hh9 hz₀ hidx₁ hidx₂ hdA)
    · exact fun a ha => WP.seq (WP.mono (tb_wp C₁ ha) fun x ⟨hl, hk⟩ =>
        lcall_ok hF₁ hv hd name ln hl.base hl.a0 hl.a1 hl.a2 hl.a3 hl.a4 hl.a5 hh hh9 hz₀ hidx₁ hdA hl.vars
          fun s' hb' hp _ _ _ => ⟨hb', by rw [hp _ (by decide), hk.get _ (by decide), ha.s5]⟩)
    · exact fun a ha => WP.seq (WP.mono (tb_wp C₂ ha) fun x ⟨hl, hk⟩ =>
        lcall_ok hF₂ hv hd name ln hl.base hl.a0 hl.a1 hl.a2 hl.a3 hl.a4 hl.a5 hh hh9 hz₀ hidx₂ hdA hl.vars
          fun s' hb' hp _ _ _ => ⟨hb', by rw [hp _ (by decide), hk.get _ (by decide), ha.s5]⟩)
  · rw [ite_eq_right hc]
    exact relSeq (B₁ := fun x => Base hE₁ t₀₁ x ∧ x.gpr .s5 = BitVec.ofNat 64 tt)
      (B₂ := fun x => Base hE₂ t₀₂ x ∧ x.gpr .s5 = BitVec.ofNat 64 tt)
      (ct_nil fun a b ⟨ha, hb⟩ => ⟨by rw [ha.base.sp, hb.base.sp, hsp], fun _ h => absurd h List.not_mem_nil⟩)
      (fun a ha => WP.block_nil ⟨ha.base, ha.s5⟩) (fun a ha => WP.block_nil ⟨ha.base, ha.s5⟩) (ct_rootB hz hN rB)

/-- A tree, in two runs at the same tree. -/
theorem tree_rel (hz : Sz p) (hN : AsN p) (hF₁ : Front p σ₁ S SIG kp₁ t₀₁) (hF₂ : Front p σ₂ S SIG kp₂ t₀₂)
    (hsp : σ₁.sp = σ₂.sp) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name ln : String)
    {tt : Nat} (htt : tt < p.k) :
    RelCT isa (fun a b => TL hE₁ t₀₁ tt a ∧ TL hE₂ t₀₂ tt b)
      (Fors.treeBody ⟨p.n, p.len⟩ p.a p.k name ln t4) fun _ _ => True := by
  obtain ⟨-, ha14, -, hk35, -, hk19⟩ := (hN.as).facts
  have hL := sigLen_eq p
  have hkt : (tt + 1) * tsl p ≤ p.k * tsl p := Nat.mul_le_mul_right _ htt
  have h19 : (2 : Nat) ^ 19 = 524288 := rfl
  have hka : (tt + 1) * 2 ^ p.a ≤ p.k * 2 ^ p.a := Nat.mul_le_mul_right _ htt
  have C₁ : TC p tt (ixv σ₁.mem S p.a tt) (tt * tsl p) :=
    ⟨by omega_using [hka, hk19, h19], ixv_lt _ _ _ _, by rw [hL]; rw [Nat.succ_mul] at hkt; exact hkt⟩
  have C₂ : TC p tt (ixv σ₂.mem S p.a tt) (tt * tsl p) :=
    ⟨by omega_using [hka, hk19, h19], ixv_lt _ _ _ _, by rw [hL]; rw [Nat.succ_mul] at hkt; exact hkt⟩
  unfold Fors.treeBody
  refine relSeq (B₁ := fun v => ST hE₁ t₀₁ v tt (ixv σ₁.mem S p.a tt) (tt * tsl p) 0 v)
    (B₂ := fun v => ST hE₂ t₀₂ v tt (ixv σ₂.mem S p.a tt) (tt * tsl p) 0 v)
    (ct_tree0 hN fun a b ⟨ha, hb⟩ => ⟨by rw [ha.base.sp, hb.base.sp, hsp], fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [ha.base.s2, hb.base.s2]
      · rw [ha.s5, hb.s5]
      · rw [ha.s6, hb.s6]⟩)
    (fun a ha => tree0_ok hF₁ htt ha fun v₀ H _ => H) (fun a ha => tree0_ok hF₂ htt ha fun v₀ H _ => H) ?_
  refine rel_fix fun v₁ v₂ h₁ h₂ => ?_
  refine relSeq (B₁ := ST hE₁ t₀₁ v₁ tt (ixv σ₁.mem S p.a tt) (tt * tsl p) (2 ^ (p.a - Fors.s p.a)))
    (B₂ := ST hE₂ t₀₂ v₂ tt (ixv σ₂.mem S p.a tt) (tt * tsl p) (2 ^ (p.a - Fors.s p.a)))
    (RelCT.mono (subs_rel (hE₁ := hE₁) (hE₂ := hE₂) hz hN hF₁ hF₂ hsp hv hd name ln C₁ C₂ (2 ^ (p.a - Fors.s p.a)))
      (fun a b ⟨e₁, e₂⟩ => by
        subst e₁ e₂
        exact ⟨⟨0, by omega_using [], Nat.two_pow_pos _, h₁⟩, ⟨0, by omega_using [], Nat.two_pow_pos _, h₂⟩⟩)
      fun _ _ _ => trivial)
    (fun a e => by subst e; exact subs_ok hF₁ hv hd name ln C₁ h₁)
    (fun a e => by subst e; exact subs_ok hF₂ hv hd name ln C₂ h₂) ?_
  refine relSeq (B₁ := TopP hE₁ t₀₁ v₁ tt (ixv σ₁.mem S p.a tt) (tt * tsl p))
    (B₂ := TopP hE₂ t₀₂ v₂ tt (ixv σ₂.mem S p.a tt) (tt * tsl p))
    (top_rel hz hN hF₁ hF₂ hsp hv hd name ln C₁ C₂) (fun a ha => top_ok hF₁ hv hd name ln C₁ htt ha)
    (fun a ha => top_ok hF₂ hv hd name ln C₂ htt ha) ?_
  exact ct_treeTail hN fun a b ⟨ha, hb⟩ => ⟨by rw [ha.base.sp, hb.base.sp, hsp], fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [ha.s5, hb.s5]
    · rw [ha.s6, hb.s6]
    · rw [ha.s9, hb.s9]⟩

/-- The loop of trees, in two runs. -/
theorem trees_rel (hz : Sz p) (hN : AsN p) (hF₁ : Front p σ₁ S SIG kp₁ t₀₁) (hF₂ : Front p σ₂ S SIG kp₂ t₀₂)
    (hsp : σ₁.sp = σ₂.sp) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name ln : String)
    (n : Nat) :
    RelCT isa (fun a b => TI hE₁ t₀₁ n a ∧ TI hE₂ t₀₂ n b)
      (.loop (Fors.treeBody ⟨p.n, p.len⟩ p.a p.k name ln t4) (.nonzero .t0))
      fun a b => TL hE₁ t₀₁ p.k a ∧ TL hE₂ t₀₂ p.k b := by
  refine relLoop (fun m => !decide (m = 1)) (fun m => m - 1) (fun m => ?_)
    (trees_step hF₁ hv hd name ln) (trees_step hF₂ hv hd name ln) n
  by_cases hm : 0 < m ∧ m ≤ p.k
  · exact RelCT.mono (tree_rel (hE₁ := hE₁) (hE₂ := hE₂) hz hN hF₁ hF₂ hsp hv hd name ln (tt := p.k - m)
      (by omega_using [hm]))
      (fun a b ⟨⟨tt, ht, _, ha⟩, ⟨tt', ht', _, hb⟩⟩ => by
        obtain rfl : tt = p.k - m := by omega_using [ht]
        obtain rfl : tt' = p.k - m := by omega_using [ht']
        exact ⟨ha, hb⟩) fun _ _ h => h
  · exact RelCT.of_false fun a b ⟨⟨tt, ht, h0, _⟩, _⟩ => hm ⟨h0, by omega_using [ht]⟩

/-- `pkFors`, in two runs. -/
theorem pk_rel (hz : Sz p) (hN : AsN p) (hF₁ : Front p σ₁ S SIG kp₁ t₀₁) (hF₂ : Front p σ₂ S SIG kp₂ t₀₂)
    (hsp : σ₁.sp = σ₂.sp) {t1 : Prog isa}
    (hv1 : Verified RISCV64.target t1 (thash4Contract (famOf p) 1 p.n)) (hd1 : sdepth t1 ≤ t4Stack) (name : String) :
    RelCT isa (fun a b => Base hE₁ t₀₁ a ∧ Base hE₂ t₀₂ b) (Fors.pkFors ⟨p.n, p.len⟩ p.k name t1)
      fun _ _ => True := by
  have r2 : Agree (fun a b => Base hE₁ t₀₁ a ∧ Base hE₂ t₀₂ b) [.s2] := fun a b ⟨ha, hb⟩ =>
    ⟨by rw [ha.sp, hb.sp, hsp], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [ha.s2, hb.s2]⟩
  unfold Fors.pkFors
  refine relSeq (B₁ := Base hE₁ t₀₁) (B₂ := Base hE₂ t₀₂) (ct_pkFields hz hN r2)
    (fun a ha => WP.mono (fieldsB_ok ha) fun _ h => h.1) (fun a ha => WP.mono (fieldsB_ok ha) fun _ h => h.1) ?_
  refine relSeq (B₁ := Base hE₁ t₀₁) (B₂ := Base hE₂ t₀₂) ?_ (fun a ha => tcallB_wp hF₁ hv1 hd1 name ha)
    (fun a ha => tcallB_wp hF₂ hv1 hd1 name ha) (ct_pkCopy hz hN r2)
  unfold thashCall
  refine relSeq (B₁ := BArg hE₁ t₀₁) (B₂ := BArg hE₂ t₀₂) (ct_argsB hz hN r2) (fun a ha => bargsB_ok ha)
    (fun a ha => bargsB_ok ha) ?_
  refine RelCT.call hv1.1 hv1.2.1 [] (t1wrB S) fun u v ⟨hu, hv'⟩ => ?_
  obtain ⟨p₁, c₁⟩ := hu.pre hF₁
  obtain ⟨p₂, c₂⟩ := hv'.pre hF₂
  refine ⟨p₁, p₂, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [List.nil_append]; exact Covers.right c₁, c₁,
    by rw [List.nil_append]; exact Covers.right c₂, c₂⟩
  · rw [ceB _ _ (by decide), ceB _ _ (by decide), hu.a0, hv'.a0]
  · rw [ceB _ _ (by decide), ceB _ _ (by decide), hu.a1, hv'.a1]
  · rw [ceB _ _ (by decide), ceB _ _ (by decide), hu.a2, hv'.a2]
  · rw [ceB _ _ (by decide), ceB _ _ (by decide), hu.a3, hv'.a3]
  · rw [ceB _ _ (by decide), ceB _ _ (by decide), hu.a4, hv'.a4]
  · simp only [State.withRegions_sp, State.callEntry_sp]; rw [hu.base.sp, hv'.base.sp, hsp]

end

/-! ## The whole function -/

/-- `forsSign`, in two runs from entry states with the same `scratch`,
signature and stack pointer. -/
theorem fors_rel (hz : Sz p) (hN : AsN p) {t4 t1 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack)
    (hv1 : Verified RISCV64.target t1 (thash4Contract (famOf p) 1 p.n)) (hd1 : sdepth t1 ≤ t4Stack)
    (t4name t1name ln : String) {σ₁ σ₂ : State} {S SIG : Addr} {kp₁ kp₂ : Nat}
    {pk₁ a₁ sk₁ pk₂ a₂ sk₂ : List Byte} (hE₁ : Entry p σ₁ S SIG kp₁ pk₁ a₁ sk₁)
    (hE₂ : Entry p σ₂ S SIG kp₂ pk₂ a₂ sk₂) (hsp : σ₁.sp = σ₂.sp) :
    RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) (Fors.forsSign ⟨p.n, p.len⟩ p.a p.k t4name t1name ln t4 t1)
      fun _ _ => True := by
  unfold Fors.forsSign
  refine relSeq (B₁ := Front p σ₁ S SIG kp₁) (B₂ := Front p σ₂ S SIG kp₂)
    (ct_pro hN fun a b ⟨e₁, e₂⟩ => by
      subst e₁ e₂
      refine ⟨hsp, fun r hr => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hE₁.a0, hE₂.a0]
      · rw [hE₁.a1, hE₂.a1])
    (fun a e => by subst e; exact front_ok hE₁) (fun a e => by subst e; exact front_ok hE₂) ?_
  refine rel_fix fun t₀₁ t₀₂ hF₁ hF₂ => ?_
  refine relSeq (B₁ := TL hE₁ t₀₁ p.k) (B₂ := TL hE₂ t₀₂ p.k)
    (RelCT.mono (trees_rel (hE₁ := hE₁) (hE₂ := hE₂) hz hN hF₁ hF₂ hsp hv hd t4name ln p.k)
      (fun a b ⟨e₁, e₂⟩ => by
        subst e₁ e₂
        obtain ⟨-, -, hk1, -, -, -⟩ := (hN.as).facts
        exact ⟨⟨0, by omega_using [], by omega_using [hk1], TL.zero hF₁⟩,
          ⟨0, by omega_using [], by omega_using [hk1], TL.zero hF₂⟩⟩) fun _ _ _ => trivial)
    (fun a e => by subst e; exact trees_ok hF₁ hv hd t4name ln (TL.zero hF₁))
    (fun a e => by subst e; exact trees_ok hF₂ hv hd t4name ln (TL.zero hF₂)) ?_
  refine relSeq (B₁ := Base hE₁ t₀₁) (B₂ := Base hE₂ t₀₂)
    (RelCT.mono (pk_rel hz hN hF₁ hF₂ hsp hv1 hd1 t1name) (fun a b h => ⟨h.1.base, h.2.base⟩) fun _ _ _ => trivial)
    (fun a ha => WP.mono (pk_ok hF₁ hv1 hd1 t1name ha.base) fun _ h => h.1)
    (fun a ha => WP.mono (pk_ok hF₂ hv1 hd1 t1name ha.base) fun _ h => h.1) ?_
  exact ct_epi fun a b ⟨ha, hb⟩ => ⟨by rw [ha.sp, hb.sp, hsp], fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [ha.s2, hb.s2]⟩

/-- `forsSign` is constant time, calling `levels` and a `thash` of four lanes
that meets `thash4Contract (famOf p) 4 p.n`, and a single-lane `thash` that
meets `thash4Contract (famOf p) 1 p.n`, each within `t4Stack` bytes of stack. -/
theorem fors_ct (hz : Sz p) (hN : AsN p) {t4 t1 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack)
    (hv1 : Verified RISCV64.target t1 (thash4Contract (famOf p) 1 p.n)) (hd1 : sdepth t1 ≤ t4Stack)
    (t4name t1name ln : String) :
    ConstantTime isa (forsContract p).pre (forsContract p).pub
      (Fors.forsSign ⟨p.n, p.len⟩ p.a p.k t4name t1name ln t4 t1) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂
  obtain ⟨hR₁, ⟨pk₁, a₁, hEnv₁⟩, hkp₁⟩ := h₁
  obtain ⟨hR₂, ⟨pk₂, a₂, hEnv₂⟩, hkp₂⟩ := h₂
  obtain ⟨p0, p1, psp⟩ := hp
  rw [← p0, ← p1] at hR₂
  rw [← p0] at hEnv₂
  have hE₁ : Entry p s₁ (s₁.gpr .a0) (s₁.gpr .a1) (s₁.gpr .a2).toNat pk₁ a₁
      (bytesAt s₁.mem (at' (s₁.gpr .a0) Layout.oSkSeed) p.n) :=
    ⟨hz, hN.as, rfl, rfl, ofNat_of_toNat rfl, hR₁, hEnv₁, rfl, hkp₁⟩
  have hE₂ : Entry p s₂ (s₁.gpr .a0) (s₁.gpr .a1) (s₂.gpr .a2).toNat pk₂ a₂
      (bytesAt s₂.mem (at' (s₁.gpr .a0) Layout.oSkSeed) p.n) :=
    ⟨hz, hN.as, p0.symm, p1.symm, ofNat_of_toNat rfl, hR₂, hEnv₂, rfl, hkp₂⟩
  exact (fors_rel hz hN hv hd hv1 hd1 t4name t1name ln hE₁ hE₂ psp _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-- `forsSign` meets `forsContract`, for every `thash` of four lanes and
single-lane `thash` that meet their contracts within `t4Stack` bytes of
stack, given a state of the precondition. -/
theorem fors_verified (hz : Sz p) (hN : AsN p) {t4 t1 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack)
    (hv1 : Verified RISCV64.target t1 (thash4Contract (famOf p) 1 p.n)) (hd1 : sdepth t1 ≤ t4Stack)
    (t4name t1name ln : String) (hsat : ∃ s, (forsContract p).pre s) :
    Verified RISCV64.target (Fors.forsSign ⟨p.n, p.len⟩ p.a p.k t4name t1name ln t4 t1) (forsContract p) :=
  ⟨fors_correct hz hN.as hv hd hv1 hd1 t4name t1name ln, fors_ct hz hN hv hd hv1 hd1 t4name t1name ln, hsat⟩

end VG.Proof.SlhDsa.RISCV64.ForsSign
