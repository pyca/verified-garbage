module

import VerifiedGarbage.Proof.MlDsa.KeyGen.Mono
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Base
import VerifiedGarbage.Proof.MlKem.AArch64.Shared
import VerifiedGarbage.Proof.Framework.WriteBytes
public import VerifiedGarbage.Impl.MlKem.AArch64.KeyGen
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Sha3.AArch64.Sums
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.CallLink
import VerifiedGarbage.Proof.Framework.AArch64.Tbl
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.Offset

/-!
# ML-DSA on AArch64: the blocks between calls

What the top-level functions' own instructions between their calls do, in
their layout: byte stores (`setB_ok`), copies of 32 bytes (`copyP_ok`,
ML-KEM's `copy32`), and the AND of a callee's result into `x24` (`and24_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64

open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Call (Ptr sc Arg glue callAt setB and24 seqR movV lea oIdx idxBytes setIdx3)
open VG.Proof.MlKem.AArch64 (Only Keep wp_nil wp_movz wp_strb wp_lsr)
open VG.Spec.Sha3 (bytesAt)

/-! ## 32-bit operations -/

theorem only_write32 (s : State) (d : Reg) (v : BitVec 32) : Only [d] s (s.write .w d v) :=
  ⟨fun r h => by simp only [List.mem_singleton] at h; simp [State.write, h], rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem write32_gpr (s : State) (d : Reg) (v : BitVec 32) : (s.write .w d v).gpr d = v.setWidth 64 := by
  simp [State.write]

theorem wp_and32 {is : List Instr} {s : State} {Q : State → Prop} {d n m : Reg}
    (k : ∀ s', Only [d] s s' → s'.gpr d = ((s.gpr n).setWidth 32 &&& (s.gpr m).setWidth 32).setWidth 64 →
      WP isa (.block is) s' Q) :
    WP isa (.block (.logic .and .w d n m :: is)) s Q :=
  VG.Proof.MlKem.AArch64.WP.cons (s' := s.write .w d ((s.gpr n).setWidth 32 &&& (s.gpr m).setWidth 32))
    (by simp [reduceExec, State.read]) (k _ (only_write32 _ _ _) (write32_gpr _ _ _))

theorem and24_ok (s : State) :
    WP isa (.block and24) s fun s' => Only [.x24] s s' ∧
      s'.gpr .x24 = ((s.gpr .x24).setWidth 32 &&& (s.gpr .x0).setWidth 32).setWidth 64 :=
  wp_and32 fun _ h e => wp_nil ⟨h, e⟩

/-! ## Byte stores -/

theorem imm8 (v : Nat) : ((BitVec.ofNat 16 v).setWidth 64).setWidth 8 = BitVec.ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega_using []

theorem bytesAt_one (m : Mem) (a : Addr) : bytesAt m a 1 = [m a] := by
  simp [Spec.Sha3.bytesAt, BitVec.add_zero]

theorem writeW8_self (m : Mem) (a : Addr) (b : Byte) : m.writeW a b a = b := by
  rw [Proof.MlKem.writeW8_apply, Proof.MlDsa.KeyGen.ifp rfl]

theorem ne_x9 {r : Reg} (h : r ∈ keptRegs) : r ≠ .x9 := by
  intro e; rw [e] at h; revert h; decide

/-- The byte `v` to `p`. -/
theorem setB_ok {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s) {p : Ptr} {v : Nat}
    (ho : p.2 < 4096) (hw : inB wbs p 1 = true) (hb : p.1 ∈ keptRegs) :
    WP isa (.block (setB p v)) s fun s' => PPostB S s s' [(p, 1)] ∧ Keep [.x9] s s' ∧
      s'.mem = s.mem.writeW (pa s p) (BitVec.ofNat 8 v) := by
  have h9 := ne_x9 hb
  refine wp_movz fun s₁ h₁ e₁ => wp_strb (a := pa s p) ho (by rw [h₁.get p.1 (by simpa using h9)])
    (by rw [h₁.wr]; exact L.inW hw) fun s₂ h₂ => wp_nil ?_
  have m₂ : s₂.mem = s.mem.writeW (pa s p) (BitVec.ofNat 8 v) := by rw [h₂.mem, e₁, h₁.mem, imm8 v]
  have k₂ : Keep [.x9] s s₂ := (h₁.keep.trans h₂.keep).mono (by simp)
  refine ⟨postB_of_keep k₂ (by decide) ?_, k₂, m₂⟩
  rw [m₂]
  exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)

/-! ## The index bytes of three seeds -/

/-- The bytes `setIdx3` writes. -/
def idxWs : List (Ptr × Nat) :=
  (List.range 3).flatMap fun j => [(sc (oIdx j), 1), (sc (oIdx j + 1), 1)]

/-- The index bytes can be written, each seed's keeping those before it. -/
def idxChk (rbs wbs : List (Reg × Nat)) : Bool :=
  (List.range 3).all fun j => inB wbs (sc (oIdx j)) 1 && inB wbs (sc (oIdx j + 1)) 1 &&
    (List.range j).all fun k =>
      keepB rbs wbs [(sc (oIdx j), 1), (sc (oIdx j + 1), 1)] (sc (oIdx k)) 2

theorem bytesAt_pair (m : Mem) (a : Addr) (x y : Byte) :
    bytesAt ((m.writeW a x).writeW (a + BitVec.ofNat 64 1) y) a 2 = [x, y] := by
  have hne : a + BitVec.ofNat 64 0 ≠ a + BitVec.ofNat 64 1 :=
    Offset.add_ofNat_ne a (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at hne
  rw [show 2 = 1 + 1 from rfl, Proof.MlKem.bytesAt_add, bytesAt_one, bytesAt_one, writeW8_self,
    Proof.MlKem.writeW8_apply, Proof.MlDsa.KeyGen.ifn hne, writeW8_self]
  rfl

/-- The two bytes of seed `j` that `setIdx3` writes, from `x9`'s value `v`. -/
def idxPair (v : BitVec 64) (j : Nat) : List Byte :=
  [(v >>> (16 * j)).setWidth 8, (v >>> (16 * j + 8)).setWidth 8]

structure IdxInv (S : Nat) (σ : State) (v : BitVec 64) (j : Nat) (s : State) : Prop where
  keep : Keep [.x9, .x16, .x17, .x30] σ s
  frame : Frame (idxWs.map (toR σ)) σ.mem s.mem
  x9 : s.gpr .x9 = v >>> (16 * j)
  done : ∀ k < j, bytesAt s.mem (pa s (sc (oIdx k))) 2 = idxPair v k

theorem idxStep_ok {S : Nat} {rbs wbs : List (Reg × Nat)} {σ : State} (L : Lay S rbs wbs σ)
    (hc : idxChk rbs wbs = true) {v : BitVec 64} {j : Nat} (hj : j < 3) {s : State} (h : IdxInv S σ v j s) :
    WP isa (.block [.strb .x9 .x28 (oIdx j), .lsr .x .x9 .x9 8, .strb .x9 .x28 (oIdx j + 1), .lsr .x .x9 .x9 8]) s
      (IdxInv S σ v (j + 1)) := by
  simp only [idxChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨w1, w2⟩, hk⟩ := hc j hj
  have P0 : PPostB S σ s idxWs := postB_of_keep h.keep (by decide) h.frame
  have Ls := L.post P0
  have ho : oIdx j + 1 < 4096 := by unfold oIdx; omega_using [hj]
  have x28 : s.gpr .x28 = σ.gpr .x28 := h.keep.get .x28
  have ep (o : Nat) : pa s (sc o) = pa σ (sc o) := by rw [pa, pa, x28]
  have ea : pa s (sc (oIdx j + 1)) = pa s (sc (oIdx j)) + BitVec.ofNat 64 1 := by
    rw [pa, pa, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine wp_strb (a := pa s (sc (oIdx j))) (by omega_using [ho]) rfl (Ls.inW w1) fun s₁ h₁ =>
    wp_lsr (by decide) fun s₂ h₂ e₂ =>
    wp_strb (a := pa s (sc (oIdx j + 1))) ho (by rw [h₂.get .x28, h₁.gpr]) (by rw [h₂.wr, h₁.wr]; exact Ls.inW w2)
    fun s₃ h₃ => wp_lsr (by decide) fun s₄ h₄ e₄ => wp_nil ?_
  have hm : s₄.mem = (s.mem.writeW (pa s (sc (oIdx j))) ((v >>> (16 * j)).setWidth 8)).writeW
      (pa s (sc (oIdx j)) + BitVec.ofNat 64 1) ((v >>> (16 * j + 8)).setWidth 8) := by
    rw [h₄.mem, h₃.mem, h₂.mem, h₁.mem, e₂, h₁.gpr, h.x9, ea, ← BitVec.shiftRight_add]
  have k : Keep [.x9] s s₄ := (((h₁.keep.trans h₂.keep).trans h₃.keep).trans h₄.keep).mono (by simp)
  have hmem1 : (sc (oIdx j), 1) ∈ idxWs := List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by simp⟩
  have hmem2 : (sc (oIdx j + 1), 1) ∈ idxWs := List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by simp⟩
  have P : PPostB S s s₄ [(sc (oIdx j), 1), (sc (oIdx j + 1), 1)] := postB_of_keep k (by decide) (by
    rw [hm, ← ea]
    exact Frame.writeW (Frame.writeW (Frame.refl _ _) (r := ⟨pa s (sc (oIdx j)), 1⟩) (List.mem_cons_self ..) _
      (Region.contains_self _ _)) (r := ⟨pa s (sc (oIdx j + 1)), 1⟩)
      (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _ (Region.contains_self _ _))
  refine ⟨(h.keep.trans k).mono (by simp), ?_, ?_, fun i hi => ?_⟩
  · rw [hm]
    refine (h.frame.writeW (List.mem_map_of_mem hmem1) _ ?_).writeW (List.mem_map_of_mem hmem2) _ ?_
    · rw [ep]; exact Region.contains_self _ _
    · rw [← ea, ep]; exact Region.contains_self _ _
  · rw [e₄, h₃.gpr, e₂, h₁.gpr, h.x9, ← BitVec.shiftRight_add, ← BitVec.shiftRight_add]; rfl
  · by_cases e : i = j
    · subst e
      rw [P.pa (by change Reg.x28 ∈ keptRegs; decide), hm, bytesAt_pair]; rfl
    · rw [Ls.keepBytes P (hk i (by omega_using [hi, e]))]
      exact h.done i (by omega_using [hi, e])

theorem setIdx3_ok {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s)
    (hc : idxChk rbs wbs = true) (l e : Nat) :
    WP isa (setIdx3 l e) s fun t => PPostB S s t idxWs ∧ Keep [.x9, .x16, .x17, .x30] s t ∧
      ∀ j < 3, bytesAt t.mem (pa s (sc (oIdx j))) 2 = idxPair (BitVec.ofNat 64 (idxBytes l e)) j := by
  unfold setIdx3
  refine WP.seq (WP.mono (VG.AArch64.Tbl.const64_ok s .x9 _) fun u ⟨e9, g, hs⟩ => ?_)
  have hu : Keep [.x9] s u := ⟨fun r hr => g r (by simpa using hr), by rw [hs], by rw [hs], by rw [hs],
    fun _ _ => by rw [hs]⟩
  have hce : Keep [.x16, .x17, .x30] u u.callEntry :=
    ⟨fun _ h => State.callEntry_gpr u h, rfl, rfl, rfl, fun _ _ => rfl⟩
  have hum : u.mem = s.mem := by rw [hs]
  have h0 : IdxInv S s (BitVec.ofNat 64 (idxBytes l e)) 0 u.callEntry :=
    ⟨(hu.trans hce).mono (by simp), by rw [State.callEntry_mem, hum]; exact Frame.refl _ _,
      by rw [State.callEntry_gpr u (by decide), e9]; rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  refine WP.mono (VG.AArch64.CallLink.WP.callLeaf (rs := []) ⟨by decide, by decide⟩
    (wp_range_flatMap (M := isa) (N := 3) (IdxInv S s _) (fun _ _ hj h => idxStep_ok L hc hj h) 3 (Nat.le_refl _) _ h0))
    fun t ⟨h, _⟩ => ?_
  have P : PPostB S s t idxWs := postB_of_keep h.keep (by decide) h.frame
  exact ⟨P, h.keep, fun j hj => by
    rw [← P.pa (by change Reg.x28 ∈ keptRegs; decide)]; exact h.done j hj⟩

theorem idxBytes_ok : ∀ l ∈ [4, 5, 7], ∀ e < 56, ∀ j < 3,
    idxPair (BitVec.ofNat 64 (idxBytes l e)) j = [BitVec.ofNat 8 ((e + j) % l), BitVec.ofNat 8 ((e + j) / l)] := by
  decide +kernel

/-! ## Copies of 32 bytes -/

/-- The 32 bytes at `src` can be copied to `dst`. -/
def copyPChk (rbs wbs : List (Reg × Nat)) (dst src : Ptr) : Bool :=
  decide (src.2 % 8 = 0 ∧ src.2 + 32 ≤ 32768) && decide (dst.2 % 8 = 0 ∧ dst.2 + 32 ≤ 32768) &&
    sepB rbs wbs src 32 dst 32 && inB wbs dst 32

theorem copyP_ok {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s) {dst src : Ptr}
    (hc : copyPChk rbs wbs dst src = true) :
    WP isa (.block (Impl.MlKem.AArch64.copy32 src.1 src.2 dst.1 dst.2)) s fun s' =>
      PPostB S s s' [(dst, 32)] ∧ Keep [.x9] s s' ∧ bytesAt s'.mem (pa s dst) 32 = bytesAt s.mem (pa s src) 32 := by
  simp only [copyPChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hso, hdo⟩, hsep⟩, hw⟩ := hc
  have i1 := (sepB_spec hsep).1
  have i2 := (sepB_spec hsep).2.1
  refine WP.mono (Proof.MlKem.AArch64.KeyGen.copy_ok (S := s.gpr src.1) (D := s.gpr dst.1)
    (ne_x9 (L.ptrBs i1)) (ne_x9 (L.ptrBs i2)) hso hdo (L.disj hsep) rfl rfl (L.cR i1) (L.cW hw))
    fun s' ⟨k, f, b⟩ => ⟨postB_of_keep k (by decide) f, k, b⟩

end VG.Proof.MlDsa.AArch64
