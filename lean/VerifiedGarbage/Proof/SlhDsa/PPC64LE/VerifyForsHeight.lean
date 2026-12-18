module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyForsUp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE, `forsPk`: a height of a group

As AArch64's (`Proof/SlhDsa/AArch64/VerifyForsHeight.lean`). `forsUp` at
height `z` (`forsUp_ok`): the four lanes (`upStep`), then `thash4` on the
lanes `A`, each lane's node the `H` of its message.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.ForsPk

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.X25519.PPC64LE (Rest)

variable {p : Params}

/-- A lane done at height `z`: its message `Y` for `H`. -/
structure LU (p : Params) (S : Addr) (kp z L : Nat) (Y : List Byte) (t : State) (k' : Nat) : Prop where
  idx : t.gpr (idxReg k') = BitVec.ofNat 64 (L / 2 ^ (z + 1))
  fld : bytesAt t.mem (at' S (Layout.laneA k' + p.n + 16)) 16 = ufld 3 kp (z + 1) (L / 2 ^ (z + 1))
  msg : bytesAt t.mem (at' S (Layout.laneA k' + p.n + 32)) (2 * p.n) = Y

theorem LU.keep {S : Addr} {kp z L : Nat} {Y : List Byte} {t t' : State} {j k : Nat} (hn : p.n ≤ 32)
    (h : LU p S kp z L Y t j) (hj : j < 4) (hk : k < 4) (hjk : j ≠ k)
    (hr : t'.gpr (idxReg j) = t.gpr (idxReg j)) (hf : Frame [tailA p S k] t.mem t'.mem) : LU p S kp z L Y t' j := by
  have := ForsPk.laneA_eq j
  have := ForsPk.laneA_eq k
  refine ⟨by rw [hr, h.idx], ?_, ?_⟩
  · rw [k1 hf (by simp only [Layout.strideA]; omega) (by omega) (by simp only [Layout.strideA]; omega), h.fld]
  · rw [k1 hf (by simp only [Layout.strideA]; omega) (by omega) (by simp only [Layout.strideA]; omega), h.msg]

/-- Lane `k`'s message at height `z`, from its node `X`. -/
abbrev yOf (p : Params) (m : Mem) (sig : Addr) (I : Nat → Nat) (t₀ z k' : Nat) (X : List Byte) : List Byte :=
  if lOf p I t₀ k' / 2 ^ z % 2 = 0 then X ++ authOf p m sig t₀ k' z else authOf p m sig t₀ k' z ++ X

/-- After the first `j` lanes of height `z`. -/
structure UP (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (I : Nat → Nat) (t₀ z : Nat)
    (X : Nat → List Byte) (u₀ : State) (j : Nat) (u : State) : Prop where
  fk : FK p σ S sig pk a I u
  r22 : u.gpr .r22 = BitVec.ofNat 64 t₀
  r23 : u.gpr .r23 = BitVec.ofNat 64 z
  frame : Frame (gwL p S σ.sp) u₀.mem u.mem
  done : ∀ k' < j, LU p S (σ.gpr .r5).toNat z (lOf p I t₀ k') (yOf p σ.mem sig I t₀ z k' (X k')) u k'
  todo : ∀ k' < 4, j ≤ k' → Lane p S (σ.gpr .r5).toNat z (lOf p I t₀ k' / 2 ^ z) (X k') u k'

theorem lane_2223 : ∀ j < 4, Reg.r22 ∉ laneRegs j ∧ Reg.r23 ∉ laneRegs j := by decide

theorem upStep (hF : FP p) {σ : State} {S sig : Addr} (c : Ctx p σ S sig) {pk a : List Byte}
    {I : Nat → Nat} (hIa : ∀ i < p.k, I i < 2 ^ p.a) {t₀ z : Nat} (ht₀ : t₀ < 2 ^ 32) (hz : z < p.a)
    {X : Nat → List Byte} {u₀ : State} {j : Nat} (hj : j < 4) {u : State}
    (h : UP p σ S sig pk a I t₀ z X u₀ j u) :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.forsUpLane p j) u (UP p σ S sig pk a I t₀ z X u₀ (j + 1)) := by
  have hn32 := hF.n32
  refine WP.mono (upLane_ok hF c hIa hj ht₀ hz h.fk h.r22 h.r23 (h.todo j hj (Nat.le_refl _))) fun u' ul => ?_
  have ft : Frame (gw p S σ.sp) u.mem u'.mem := ul.frame.mono fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact tailA_gw S _ hj
  refine ⟨h.fk.keep hF ul.keep (fBR_lane j hj) ft,
    by rw [ul.keep.gpr .r22 (lane_2223 j hj).1, h.r22],
    by rw [ul.keep.gpr .r23 (lane_2223 j hj).2, h.r23],
    h.frame.trans (ul.frame.mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))),
    fun k' hk' => ?_,
    fun k' hk₄ hk' => (h.todo k' hk₄ (by omega)).keep hn32 hk₄ hj (by omega)
      (ul.keep.gpr _ (idx_notin k' hk₄ j hj (by omega))) ul.frame⟩
  by_cases e : k' = j
  · subst e; exact ⟨ul.idx, ul.fld, ul.msg⟩
  · exact (h.done k' (by omega)).keep hn32 (by omega) hj e (ul.keep.gpr _ (idx_notin k' (by omega) j hj e)) ul.frame

theorem idx_2223 : ∀ k' < 4, idxReg k' ∉ [Reg.r23] ∧ idxReg k' ∉ [Reg.r9] := by decide

/-- `forsUp` at height `z`: each lane's node the `H` of its message. -/
theorem forsUp_ok (hF : FP p) {σ : State} {S sig : Addr} (c : Ctx p σ S sig) {pk a : List Byte}
    {I : Nat → Nat} (hIa : ∀ i < p.k, I i < 2 ^ p.a) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (ht : f.t4 = T.code) {t₀ z : Nat} (ht₀ : t₀ < 2 ^ 32) (hz : z < p.a) {X : Nat → List Byte} {u₀ t : State}
    (hg : GS p σ S sig pk a I t₀ z X u₀ t) (h23 : t.gpr .r23 = BitVec.ofNat 64 z) :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.forsUp p f) t fun t' =>
      GS p σ S sig pk a I t₀ (z + 1) (fun k' => H p pk (adrsOf a 3 (σ.gpr .r5).toNat (z + 1) (lOf p I t₀ k' / 2 ^ (z + 1)))
        (yOf p σ.mem sig I t₀ z k' (X k'))) u₀ t' ∧ t'.gpr .r23 = BitVec.ofNat 64 (z + 1) ∧
      t'.gpr .r9 = BitVec.ofNat 64 (z + 1) - BitVec.ofNat 64 p.a := by
  have hn32 := hF.n32
  have hn8 := hF.n8
  have u0 : UP p σ S sig pk a I t₀ z X u₀ 0 t :=
    ⟨hg.fk, hg.r22, h23, hg.frame, fun _ h => absurd h (by omega), fun k' hk _ => hg.lanes k' hk⟩
  unfold Impl.SlhDsa.PPC64LE.Verify.forsUp
  refine WP.seq (WP.mono (upStep hF c hIa ht₀ hz (by decide) u0) fun t₁ h₁ => ?_)
  refine WP.seq (WP.mono (upStep hF c hIa ht₀ hz (by decide) h₁) fun t₂ h₂ => ?_)
  refine WP.seq (WP.mono (upStep hF c hIa ht₀ hz (by decide) h₂) fun t₃ h₃ => ?_)
  refine WP.seq (WP.mono (upStep hF c hIa ht₀ hz (by decide) h₃) fun t₄ h₄ => ?_)
  refine WP.seq ?_
  rw [ht]
  refine acall_ok hF.sz T f.t4name (len := 3 * p.n + 32) (by omega) (by omega) (by omega) hF.sz.fok.lenH h₄.fk.r19
    (by rw [h₄.fk.wr]; exact c.scr) c.fit h₄.fk.spLe h₄.fk.stkS fun t₅ hc => ?_
  have ha := hF.a
  refine wo_addi (by decide) (by decide) fun t₆ o₆ e₆ => wo_subi (by decide) (by omega)
    fun t₇ o₇ e₇ => WP.block_nil ?_
  have hm : t₇.mem = t₅.mem := by rw [o₇.mem, o₆.mem]
  have fk₅ := h₄.fk.acall hF hc
  have h23₅ : t₅.gpr .r23 = BitVec.ofNat 64 z := by rw [hc.cs _ (by decide), h₄.r23]
  refine ⟨⟨fk₅.keep hF ((o₆.vcat o₇).keep) (by decide) (by rw [hm]; exact Frame.refl _ _),
      by rw [o₇.vg .r22, o₆.vg .r22, hc.cs _ (by decide), h₄.r22],
    fun k' hk' => ⟨?_, ?_, ?_⟩, by rw [hm]; exact h₄.frame.trans (by rw [← h₄.fk.sp]; exact hc.frame.sub (t4ch_gw hF S _))⟩,
    ?_, ?_⟩
  · rw [o₇.gpr _ (idx_2223 k' hk').2, o₆.gpr _ (idx_2223 k' hk').1, hc.cs _ (idxReg_cs k' hk').1, (h₄.done k' hk').idx]
  · rw [hm, fld_acall hF h₄.fk.stkS hc.frame hk', (h₄.done k' hk').fld]
  · rw [hm, hc.outA (h₄.fk.env.tabAt (o := Layout.oA) (.inl rfl)) hk', h₄.fk.env.seedA 0 (by decide), show 3 * p.n + 32 = p.n + 32 + 2 * p.n by omega,
      lane_msg h₄.fk.env hk' (h₄.done k' hk').fld (h₄.done k' hk').msg]
    rw [← hF.sz.fok.tw.H _ _ _ h₄.fk.env.pk_len (VG.Proof.SlhDsa.adrsOf_length h₄.fk.env.a16_len _ _ _ _)]
    simp only [adrsOf, ufld, List.append_assoc]
  · rw [o₇.vg .r23, e₆, h23₅, BitVec.ofNat_add_ofNat]
  · rw [e₇, e₆, h23₅, BitVec.ofNat_add_ofNat]

end VG.Proof.SlhDsa.PPC64LE.ForsPk
