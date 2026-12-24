module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejTwo
public import VerifiedGarbage.Proof.Framework.AArch64.CallLink
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MaskThree
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejThree
public import VerifiedGarbage.Proof.Sha3.AArch64.Blocks
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentBytes
import VerifiedGarbage.Proof.MlKem.AArch64.Vec
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.AArch64.Neon.Pair
import VerifiedGarbage.Proof.Sha3.AArch64.Sums

/-! # ML-DSA on AArch64: two polynomials of the matrix beside a hash are correct -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej.Two

open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej.Two
open VG.Proof.MlKem.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Proof.Sha3.AArch64.Blocks (absorbed absorbed_succ)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR stateAt_frame)
open VG.Proof.MlDsa.AArch64.Optimized.Resident (RateBlock SqueezeKeep permuted)
open VG.Proof.MlDsa.AArch64.Optimized.MaskThree (In In.right wp_ldpx wp_stpx Words words_state state_ext write2 absorbThird_ok)
open VG.Proof.MlDsa.AArch64.Sample.Rej4 (F F_block)
open VG.Spec.Sha3 (stateAt keccakF bytesAt)
open VG.Spec.MlDsa (Zq)

/-! ## Copying a state -/

/-- A state copied from `a` to `b`. -/
theorem copy25_ok {src dst : Reg} (hs : src ∉ [Reg.x6, .x7]) (hd : dst ∉ [Reg.x6, .x7]) {s : State} {a b : Addr}
    (ha : s.gpr src = a) (hb : s.gpr dst = b) (hin : In (s.rd ++ s.wr) a 200) (hw : In s.wr b 200)
    (d : (stR a).Disjoint (stR b)) :
    WP isa (.block (copy25 src dst)) s fun t => Keep [.x6, .x7] s t ∧ Frame [stR b] s.mem t.mem ∧
      stateAt t.mem b = stateAt s.mem a := by
  have rd {m : Mem} (hf : Frame [stR b] s.mem m) {i : Nat} (hi : i < 25) :
      m.readW (a + BitVec.ofNat 64 (8 * i)) 64 = (stateAt s.mem a)[i]! := by
    rw [hf.readW (r := stR a) (Offset.contains_base _ (by omega) (by omega)) (by simpa using d) (by decide)]
    exact words_state (Nat.le_refl _) i hi
  unfold copy25
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun k t => Keep [.x6, .x7] s t ∧
    Frame [stR b] s.mem t.mem ∧ Words t.mem b (2 * k) fun i => (stateAt s.mem a)[i]!)
    (fun k t hk ⟨ht, hf, wa⟩ => ?_) 12 (Nat.le_refl _) s
    ⟨Keep.refl _ _, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun t ⟨ht, hf, wa⟩ => ?_
  · refine wp_ldpx (p := a) (o := 16 * k) ⟨by decide, fun h => hs (h ▸ by decide), by omega, by omega⟩ (by rw [ht.get _ hs, ha])
      (by rw [ht.rd, ht.wr]; exact hin _ _ (by omega)) (by rw [ht.rd, ht.wr]; exact hin _ _ (by omega)) fun u hu e6 e7 => ?_
    refine wp_stpx (p := b) (o := 16 * k) ⟨by omega, by omega⟩ (by rw [hu.get _ hd, ht.get _ hd, hb])
      (by rw [hu.wr, ht.wr]; exact hw _ _ (by omega)) (by rw [hu.wr, ht.wr]; exact hw _ _ (by omega)) fun w hw' => wp_nil ?_
    have r0 := rd hf (i := 2 * k) (by omega)
    have r1 := rd hf (i := 2 * k + 1) (by omega)
    rw [show 8 * (2 * k) = 16 * k by omega] at r0
    rw [show 8 * (2 * k + 1) = 16 * k + 8 by omega] at r1
    have mw := hw'.mem
    rw [hu.mem, e6, e7, r0, r1] at mw
    refine ⟨((ht.trans hu.keep).trans hw'.keep).mono (by simp), ?_, ?_⟩
    · rw [mw]; exact write2 (R := stR b) hf (by simp) rfl (by change _ ≤ 200; omega) (by change 200 ≤ 4096; decide)
    · rw [mw, show 16 * k = 8 * (2 * k) by omega]; exact wa.two (by omega) rfl rfl
  · refine wp_ldrx (a := a + BitVec.ofNat 64 192) (by decide) (by rw [ht.get _ hs, ha])
      (by rw [ht.rd, ht.wr]; exact hin _ _ (by decide)) fun u hu e6 => ?_
    refine wp_strx (a := b + BitVec.ofNat 64 192) (by decide)
      (by rw [hu.get dst (fun h => hd (by simp only [List.mem_cons] at h ⊢; exact .inl (by simpa using h))), ht.get _ hd, hb])
      (by rw [hu.wr, ht.wr]; exact hw _ _ (by decide)) fun w hw' => wp_nil ?_
    have r0 := rd hf (i := 24) (by decide)
    have mw : w.mem = t.mem.writeW (b + BitVec.ofNat 64 192) (stateAt s.mem a)[24]! := by
      rw [hw'.mem, hu.mem, e6]; exact congrArg _ r0
    refine ⟨((ht.trans hu.keep).trans hw'.keep).mono (by simp), ?_, state_ext ?_⟩
    · rw [mw]; exact hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))
    · rw [mw]; exact wa.one (by decide) rfl

/-! ## The regions -/

/-- The blocks to absorb. -/
abbrev msgP (σ : State) : Addr := σ.gpr .x3
def msgR (n : Nat) (σ : State) : Region := ⟨msgP σ, 136 * n⟩

/-- The caller's state. -/
abbrev stP (σ : State) : Addr := at' σ oSt

/-- The caller's state after `j` blocks. -/
def absK (σ : State) (j : Nat) : Spec.Sha3.State := absorbed 136 σ.mem (msgP σ) (stateAt σ.mem (stP σ)) j

theorem absK_succ (σ : State) (j : Nat) : absK σ (j + 1) =
    keccakF (Spec.Sha3.xorBytes (absK σ j) (bytesAt σ.mem (msgP σ + BitVec.ofNat 64 (136 * j)) 136)) :=
  absorbed_succ _ _ _ _ _

structure Pre2 (n : Nat) (σ : State) : Prop where
  pre : Pre 2 σ
  x4 : σ.gpr .x4 = BitVec.ofNat 64 n
  pos : 1 ≤ n
  le : n ≤ 5
  rd : msgR n σ ∈ σ.rd
  m_a : (msgR n σ).Disjoint (aR 2 σ)
  m_scr : (msgR n σ).Disjoint (scrR σ)
  m_stk : (msgR n σ).Disjoint ⟨σ.sp - 48, 48⟩

theorem msg_eq {n j : Nat} {σ s : State} (hp : Pre2 n σ) (he : Env 2 σ s) (hj : j < n) :
    bytesAt s.mem (msgP σ + BitVec.ofNat 64 (136 * j)) 136 = bytesAt σ.mem (msgP σ + BitVec.ofNat 64 (136 * j)) 136 := by
  have hs : Region.Sub ⟨msgP σ + BitVec.ofNat 64 (136 * j), 136⟩ (msgR n σ) := Offset.sub_base (msgP σ) (by omega)
  refine Proof.MlKem.bytesAt_frame he.frame ?_ (by decide)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hp.m_a.sub_left hs
  · exact hp.m_scr.sub_left hs
  · exact hp.m_stk.sub_left hs

/-- Where the sampler keeps a state apart from the first two. -/
abbrev Slot (d : Nat) : Prop := d = 400 ∨ d = 4016

theorem slot_in {σ s : State} (hp : Pre 2 σ) (he : Env 2 σ s) {d : Nat} (hd : Slot d) : In s.wr (at' σ d) 200 := fun e k hk => by
  rw [show at' σ d + BitVec.ofNat 64 e = at' σ (d + e) from Offset.add_add _ _ _]
  exact in_scr hp he.wr (by rcases hd with rfl | rfl <;> omega)

theorem slot_disjoint (σ : State) {d e k : Nat} (hd : Slot d) (h : e + k ≤ 400 ∨ (600 ≤ e ∧ e + k ≤ 4016) ∨ 4216 ≤ e)
    (hk : e + k ≤ 8192) : (Region.mk (scr σ + BitVec.ofNat 64 e) k).Disjoint (stR (at' σ d)) :=
  Offset.disjoint (scr σ) (d := e) (n := k) (e := d) (k := 200) (by rcases hd with rfl | rfl <;> omega) (by omega)
    (by rcases hd with rfl | rfl <;> omega)

/-- Writing one of the third state's places changes nothing of the two streams. -/
theorem rows_slot {b d : Nat} {σ s t : State} {L : Nat → List Zq} (hp : Pre 2 σ) (h : Rows 2 b σ L s) (hd : Slot d)
    (hf : Frame [stR (at' σ d)] s.mem t.mem) {rs : List Reg} (hk : Keep rs s t)
    (hrs : ∀ r ∈ [Reg.x19, .x20, .x21, .x28, .x30], r ∉ rs) : Rows 2 b σ L t := by
  have out {e k : Nat} (h : e + k ≤ 400 ∨ (600 ≤ e ∧ e + k ≤ 4016) ∨ 4216 ≤ e) (hk : e + k ≤ 8192) :
      ∀ r ∈ [stR (at' σ d)], (Region.mk (scr σ + BitVec.ofNat 64 e) k).Disjoint r := fun r hr => by
    rw [List.mem_singleton.mp hr]; exact slot_disjoint σ hd h hk
  have hb := h.blockBound
  have low : Region.Sub (stR (at' σ d)) (lowR σ) := Offset.sub_base (scr σ) (d := d) (n := 200)
    (by unfold Impl.MlDsa.AArch64.Sample.Rej4.oSave; rcases hd with rfl | rfl <;> decide)
  refine ⟨h.env.lowStep hf (fun r hr => by rw [List.mem_singleton.mp hr]; exact low) hk.rd hk.wr hk.sp
    fun r hr => hk.get r (hrs r hr), hb, fun p hpv => ?_, fun h3 => absurd h3 (by decide), fun k hk j hj => ?_, h.length,
    fun k hk => ?_, fun k hk => ?_⟩
  · have e : p = 0 := by omega
    subst e
    intro i hi
    rw [hf.read (pair_contains (stateP σ 0) hi) (out (e := 400 * 0) (k := 400) (by decide) (by decide)) (by decide)]
    exact h.pairs 0 hpv i hi
  · rw [← h.bytes k hk j hj]
    exact hf _ fun r hr => out (e := 840 + 1008 * k) (k := 1008) (by omega) (by omega) r hr _
      (Offset.contains_base (bufP σ k) (by omega) (by omega))
  · rw [← h.counts k hk, hf.readW (Region.contains_self _ _) (out (e := 7904 + 8 * k) (k := 8) (by omega) (by omega)) (by decide)]
  · refine Proof.MlDsa.Sample.stored_frame hf (fun r hr => ?_) (h.stored k hk) (h.length k hk)
    rw [List.mem_singleton.mp hr]
    exact (hp.a_scr.sub_left (poly_sub hk)).sub_right fun x hx =>
      (Region.sub_prefix (by decide : 7968 ≤ 8192)) x (low x hx)

/-- The third state from one of its places to the other. -/
theorem moveState_ok {a b : Nat} (ha : Slot a) (hb : Slot b) (hab : a ≠ b) {n : Nat} {σ s : State} {L : Nat → List Zq}
    (hp : Pre 2 σ) (h : Rows 2 n σ L s) :
    WP isa (.block (moveState a b)) s fun t => Rows 2 n σ L t ∧ Keep [.x4, .x5, .x6, .x7] s t ∧
      stateAt t.mem (at' σ b) = stateAt s.mem (at' σ a) := by
  unfold moveState
  rw [WP.block_append_iff]
  refine wp_addImm (by rcases ha with rfl | rfl <;> decide) fun u hu e4 =>
    wp_addImm (by rcases hb with rfl | rfl <;> decide) fun v hv e5 => wp_nil ?_
  have hk := hu.keep.trans hv.keep
  have hm : v.mem = s.mem := by rw [hv.mem, hu.mem]
  refine WP.mono (copy25_ok (a := at' σ a) (b := at' σ b) (by decide) (by decide)
    (by rw [hv.get .x4, e4, h.env.x19]; rfl) (by rw [e5, hu.get .x19, h.env.x19]; rfl)
    (by rw [hk.rd, hk.wr]; exact In.right (slot_in hp h.env ha)) (by rw [hk.wr]; exact slot_in hp h.env hb)
    (Offset.disjoint (scr σ) (d := a) (e := b) (n := 200) (k := 200) (by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega)
      (by rcases ha with rfl | rfl <;> decide) (by rcases hb with rfl | rfl <;> decide))) fun t ⟨ht, hf, he⟩ => ?_
  rw [hm] at hf he
  have hk' := (hk.trans ht).mono (rs' := [.x4, .x5, .x6, .x7]) (by simp)
  exact ⟨rows_slot hp h hb hf hk' (by decide), hk', he⟩

/-! ## The start -/

/-- A block's registers that it does not write. -/
theorem keepRegs {c : List Instr} (rs : List Reg) {s : State} {Q : State → Prop} (h : WP isa (.block c) s Q)
    (hc : CallLink.linkSafe (.block c) = true ∧
      (Code.block c : Prog isa).allInstrs (fun i => rs.all fun r => !clobbers i r) = true ∧ ∀ r ∈ rs, r ∉ linkRegs) :
    WP isa (.block c) s fun t => Q t ∧ ∀ r ∈ rs, t.gpr r = s.gpr r :=
  WP.mono (CallLink.WP.gprsLink hc.1 hc.2.1 hc.2.2 h) fun _ ⟨q, g⟩ => ⟨q, fun r hr => g r (.inr hr)⟩

/-- What stays the same while blocks are absorbed. -/
structure Args (n j : Nat) (σ s : State) : Prop where
  x23 : s.gpr .x23 = msgP σ + BitVec.ofNat 64 (136 * j)
  x27 : s.gpr .x27 = BitVec.ofNat 64 (5 - n)

theorem Args.keep {n j : Nat} {σ s t : State} (h : Args n j σ s) (h23 : t.gpr .x23 = s.gpr .x23) (h27 : t.gpr .x27 = s.gpr .x27) :
    Args n j σ t := ⟨h23.trans h.x23, h27.trans h.x27⟩

/-- After `j` blocks are absorbed. -/
structure AbsAt (n j : Nat) (σ s : State) : Prop where
  rows : Rows 2 j σ (fun _ => []) s
  x24 : s.gpr .x24 = blk σ j 0
  x22 : s.gpr .x22 = BitVec.ofNat 64 (n - j)
  args : Args n j σ s
  state : stateAt s.mem (stateP σ 1) = absK σ j

/-- The caller's state is not in what `rs` writes. -/
theorem st_frame {σ : State} {m m' : Mem} {rs : List Region} (hf : Frame rs m m')
    (h : ∀ r ∈ rs, ∃ e k, r = ⟨scr σ + BitVec.ofNat 64 e, k⟩ ∧ (e + k ≤ 4016 ∨ 4216 ≤ e) ∧ e + k ≤ 8192) :
    stateAt m' (stP σ) = stateAt m (stP σ) :=
  stateAt_frame hf fun r hr => by
    obtain ⟨e, k, rfl, h1, h2⟩ := h r hr
    exact Offset.disjoint (scr σ) (d := 4016) (n := 200) (by omega) (by decide) (by omega)

theorem keepArgs_ok {n : Nat} {σ s : State} (hp : Pre2 n σ) (h3 : s.gpr .x3 = σ.gpr .x3) (h4 : s.gpr .x4 = σ.gpr .x4) :
    WP isa (.block keepArgs) s fun t => Only [.x23, .x22, .x27] s t ∧ Args n 0 σ t ∧ t.gpr .x22 = BitVec.ofNat 64 n := by
  unfold keepArgs
  refine wp_mov fun a ha ea => wp_mov fun b hb eb => wp_movz fun c hc ec => wp_sub fun d hd ed => WP.block_nil
    ⟨(((ha.trans hb).trans hc).trans hd).mono (by simp), ⟨?_, ?_⟩, ?_⟩
  · rw [hd.get .x23, hc.get .x23, hb.get .x23, ea, h3]; exact (BitVec.add_zero _).symm
  · rw [ed, ec, hc.get .x4, hb.get .x4, ha.get .x4, h4, hp.x4]
    rcases (by have := hp.pos; have := hp.le; omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with
      rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [hd.get .x22, hc.get .x22, eb, ha.get .x4, h4, hp.x4]

theorem start_ok {n : Nat} {σ : State} (hp : Pre2 n σ) : WP isa (.block start) σ (AbsAt n 0 σ) := by
  have hq := hp.pre
  unfold start
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (keepRegs [.x3, .x4] (pro_frame 2 (fun _ _ h => in_scr hq rfl h)) (by decide +kernel)) fun s1 ⟨⟨he1, hf1⟩, g1⟩ => ?_
  have e1 := st_frame hf1 (σ := σ) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, _, rfl, by decide, by decide⟩
    · exact ⟨_, _, rfl, by decide, by decide⟩)
  rw [WP.block_append_iff]
  refine WP.mono (keepArgs_ok hp (g1 _ (by simp)) (g1 _ (by simp))) fun s2 ⟨h2, a2, c2⟩ => ?_
  have he2 : Env 2 σ s2 := he1.lowStep (rs := []) (by rw [h2.mem]; exact Frame.refl _ _) (by simp) h2.rd h2.wr h2.sp
    (fun r hr => h2.get r (by revert r; decide))
  rw [WP.block_append_iff]
  refine WP.mono (Sample.Rej4.zeros_ok he2.x19 (fun i hi => in_scr hq he2.wr (by omega_using [hi]))) fun s3 ⟨h3, hf3, hz3⟩ => ?_
  have he3 : Env 2 σ s3 := he2.lowStep hf3 (fun r hr => by rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by decide))
    h3.rd h3.wr h3.sp (fun r _ => h3.gpr r (by simp))
  have e3 := st_frame hf3 (σ := σ) (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact ⟨0, 800, congrArg (Region.mk · 800) (BitVec.add_zero _).symm, by decide, by decide⟩)
  rw [WP.block_append_iff]
  refine WP.mono (keepRegs [.x22, .x23, .x27] (absorbPair_ok (p := 0) hq he3 (by decide) (fun i hi => by
    rw [stateP_zero]; exact hz3 i (by omega_using [hi]))) (by decide +kernel)) fun s4 ⟨⟨he4, hp4, hf4⟩, g4⟩ => ?_
  have e4 := st_frame hf4 (σ := σ) (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact ⟨400 * 0, 400, rfl, by decide, by decide⟩)
  rw [WP.block_append_iff]
  refine WP.mono (keepRegs [.x22, .x23, .x27] (initCounts_ok hq he4) (by decide +kernel)) fun s5 ⟨⟨he5, hf5, hc5⟩, g5⟩ => ?_
  have e5 := st_frame hf5 (σ := σ) (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact ⟨7904, 32, rfl, by decide, by decide⟩)
  have hr5 : Rows 2 0 σ (fun _ => []) s5 := by
    refine ⟨he5, by decide, fun p hpv => ?_, fun h => absurd h (by decide), fun k hk j hj => absurd hj (Nat.not_lt_zero _),
      fun k hk => by decide, fun k hk => by rw [hc5 k hk]; rfl, fun k hk => Proof.MlDsa.Sample.stored_nil _ _⟩
    have e : p = 0 := by omega_using [hpv]
    subst e
    intro i hi
    rw [hf5.read (pair_contains (stateP σ 0) hi) (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint (scr σ) (d := 400 * 0) (e := 7904) (n := 400) (k := 32) (by decide) (by decide) (by decide))
      (by decide)]
    exact hp4 i hi
  rw [WP.block_append_iff]
  refine WP.mono (moveState_ok (a := oSt) (b := 400) (.inr rfl) (.inl rfl) (by decide) hq hr5) fun s6 ⟨hr6, h6, e6⟩ => ?_
  refine wp_addImm (by decide) fun t ht et => WP.block_nil ⟨hr6.of_control ht (by decide), ?_, ?_, ?_, ?_⟩
  · rw [et, hr6.env.x19]; rfl
  · rw [ht.get .x22, h6.get .x22, g5 _ (by simp), g4 _ (by simp), h3.gpr _ (by simp), c2]; rfl
  · refine a2.keep ?_ ?_
    · rw [ht.get .x23, h6.get .x23, g5 _ (by simp), g4 _ (by simp), h3.gpr _ (by simp)]
    · rw [ht.get .x27, h6.get .x27, g5 _ (by simp), g4 _ (by simp), h3.gpr _ (by simp)]
  · rw [ht.mem]
    refine e6.trans (e5.trans (e4.trans (e3.trans ?_)))
    rw [h2.mem]
    exact e1

/-! ## A block -/

theorem serialize_ok {σ s : State} {b : Nat} {A B : Spec.Sha3.State} (hp : Pre 2 σ) (he : Env 2 σ s) (hb : b < 6)
    (h24 : s.gpr .x24 = blk σ b 0) (hP : PairAt s.mem (stateP σ 0) A B) :
    WP isa (.block serialize) s fun t => Env 2 σ t ∧ (RateBlock t.mem (blk σ b 0) 10 A ∧ RateBlock t.mem (blk σ b 1) 10 B) ∧
      Frame [blkR σ b 0, blkR σ b 1] s.mem t.mem ∧ RegKeep [.x6, .x7, .x24, .x25, .x22] s t ∧
      t.gpr .x24 = blk σ (b + 1) 0 ∧ t.gpr .x22 = s.gpr .x22 - 1 := by
  have hin (d n : Nat) (hd : d + n ≤ 8192) : InRegions s.wr (scr σ + BitVec.ofNat 64 d) n := in_scr hp he.wr hd
  have hbk (k : Nat) (hk : k < 3) (d n : Nat) (hd : d + n ≤ 168) : InRegions s.wr (blk σ b k + BitVec.ofNat 64 d) n := by
    unfold blk; rw [Offset.add_add]; exact hin _ _ (by omega)
  have adv (n m : Nat) (h : 840 + 1008 * 0 + 168 * b + n = m) : blk σ b 0 + BitVec.ofNat 64 n = scr σ + BitVec.ofNat 64 m := by
    unfold blk; rw [Offset.add_add, h]
  unfold serialize
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (load_ok (he.x19.trans (stateP_zero σ).symm) hP fun i hi => by
    rw [stateP_zero]
    obtain ⟨r, hr, hc⟩ := hin (16 * i) 16 (by omega)
    exact ⟨r, List.mem_append_right _ hr, hc⟩) fun s1 ⟨h1, hP1⟩ => ?_
  rw [WP.block_append_iff]
  refine VG.Proof.Sha3.AArch64.wp_addImm (by decide) fun c hc => WP.block_nil ?_
  have hPc : Pairs c A B := fun i hi => by rw [hc.vec]; exact hP1 i hi
  have hkc : RegKeep [.x25] s c :=
    ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [hc.other r hr, h1.gpr], by rw [hc.rd, h1.rd], by rw [hc.wr, h1.wr], by rw [hc.sp, h1.sp]⟩
  have hmc : c.mem = s.mem := by rw [hc.mem, h1.mem]
  have e24 : c.gpr .x24 = blk σ b 0 := (hkc.gpr _ (by decide)).trans h24
  have e25 : c.gpr .x25 = blk σ b 1 := by
    rw [hc.gpr, h1.gpr, h24]; exact adv _ _ (by omega)
  rw [WP.block_append_iff]
  refine WP.mono (Resident.squeeze_ok (n := 10) (by decide) hPc e24 e25 (by decide) (by decide) (by decide) (by decide)
    (blk_disjoint σ hb (j := 0) (k := 1) (by decide) (by decide) (by decide))
    (fun i hi => by rw [hkc.wr]; exact hbk 0 (by decide) _ _ (by omega))
    (fun i hi => by rw [hkc.wr]; exact hbk 1 (by decide) _ _ (by omega))
    (by rw [hkc.wr]; exact hbk 0 (by decide) _ _ (by decide)) (by rw [hkc.wr]; exact hbk 1 (by decide) _ _ (by decide)))
    fun d ⟨hd, _, ra, rb, hfd⟩ => ?_
  refine wp_addImm (by decide) fun f hf ef => wp_subImm (by decide) fun t ht et => WP.block_nil ?_
  have hm : t.mem = d.mem := by rw [ht.mem, hf.mem]
  have hk : RegKeep [.x6, .x7, .x24, .x25, .x22] s t := by
    refine ⟨fun r hr => ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [ht.gpr r (by simp [hr]), hf.gpr r (by simp [hr]), hd.gpr r hr.1 hr.2.1, hkc.gpr r (by simp [hr])]
    · rw [ht.rd, hf.rd, hd.rd, hkc.rd]
    · rw [ht.wr, hf.wr, hd.wr, hkc.wr]
    · rw [ht.sp, hf.sp, hd.sp, hkc.sp]
  have hft : Frame [blkR σ b 0, blkR σ b 1] s.mem t.mem := by rw [hm, ← hmc]; exact hfd
  refine ⟨he.lowStep hft (fun r hr => ?_) hk.rd hk.wr hk.sp (fun r hr => hk.gpr r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)), by rw [hm]; exact ⟨ra, rb⟩, hft, hk, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact blk_low σ hb (by decide)
  · rw [ht.get .x24, ef, hd.gpr _ (by decide) (by decide), e24]; exact adv _ _ (by omega)
  · rw [et, hf.get .x22, hd.gpr _ (by decide) (by decide), hkc.gpr _ (by decide)]; rfl

/-- What a step keeps: these registers, and the caller's state. -/
structure StepKeep (σ s t : State) : Prop where
  x23 : t.gpr .x23 = s.gpr .x23
  x27 : t.gpr .x27 = s.gpr .x27
  st : stateAt t.mem (stP σ) = stateAt s.mem (stP σ)

theorem step_ok {sha3 : Impl.Sha3.AArch64.PairKernel} {σ s : State} {b : Nat} {L : Nat → List Zq} (hp : Pre 2 σ)
    (h : Rows 2 b σ L s) (hb : b < 6) (h24 : s.gpr .x24 = blk σ b 0) :
    WP isa (step sha3) s fun t => (Rows 2 (b + 1) σ L t ∧ t.gpr .x24 = blk σ (b + 1) 0 ∧ t.gpr .x22 = s.gpr .x22 - 1) ∧
      StepKeep σ s t ∧ stateAt t.mem (stateP σ 1) = keccakF (stateAt s.mem (stateP σ 1)) := by
  have hP := h.pairs 0 (by decide)
  refine WP.seq (WP.mono (Sha3.AArch64.Hybrid.X3.call_ok (callAt hp h.env) (by decide) (by decide) (by decide) (by decide)
    (by decide) hP) fun a ⟨ha, hfa, hPa, hta⟩ => ?_)
  rw [h.env.sp] at hfa
  have inSW : ∀ r ∈ [pairR (stateP σ 0), stR (stateP σ 1), X2.callR (scr σ + BitVec.ofNat 64 3872),
      ⟨σ.sp - 48, 48⟩], r ∈ stepWrites σ b := fun r hr => by
    simp only [stepWrites, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl <;> simp
  have hea : Env 2 σ a := h.env.frameStepK hfa (fun r hr => (stepWrites_low hb r (inSW r hr)).elim
      (fun hs => ⟨scrR σ, by simp, fun x hx => (Region.sub_prefix (by decide : Impl.MlDsa.AArch64.Sample.Rej4.oSave≤8192)) x (hs x hx)⟩)
      (fun he => by subst he; exact ⟨_, by simp, fun _ h => h⟩))
    (fun r hr => (stepWrites_low hb r (inSW r hr)).elim
      (fun hs => (VG.Proof.MlDsa.AArch64.Sample.Rej4.low_save σ).sub_right hs)
      (fun he => by subst he; exact save_stk hp)) ha.rd ha.wr ha.sp (fun r hr => ha.gpr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide))
  refine WP.mono (serialize_ok hp hea hb ((ha.gpr _ (by decide)).trans h24) hPa) fun t ⟨he, hr, hft, hkt, e24, e22⟩ => ?_
  have hf : Frame (stepWrites σ b) s.mem t.mem := (hfa.mono (by simp [stepWrites])).trans (hft.mono (by simp [stepWrites]))
  have low (d n : Nat) (hd : d + n ≤ 840) : ∀ r ∈ [blkR σ b 0, blkR σ b 1],
      (Region.mk (scr σ + BitVec.ofNat 64 d) n).Disjoint r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact low_disjoint σ hb (by decide) hd
  refine ⟨⟨⟨he, hb, fun p hpv => ?_, fun h3 => absurd h3 (by decide), fun k hk j hj => ?_, h.length, fun k hk => ?_, fun k hk => ?_⟩, e24,
    e22.trans (by rw [ha.gpr _ (by decide)])⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · have e : p = 0 := by omega
    subst e
    intro i hi
    rw [hft.read (pair_contains (stateP σ 0) hi) (low (400 * 0) 400 (by decide)) (by decide)]
    exact hPa i hi
  · by_cases hj' : j < 168 * b
    · rw [← h.bytes k hk j hj']
      apply hf
      intro r hr
      have := stepWrites_out (σ := σ) (b := b) (d := 840 + 1008 * k) (n := 168 * b) hb (by omega) (by omega) (by omega)
        (hp.stk_scr.sub_left (Offset.sub_base (scr σ) (by omega))) r hr
      exact this _ (Offset.contains_base (bufP σ k) (by omega) (by omega))
    · have hrk : RateBlock t.mem (blk σ b k) 10 (permuted (A0 σ k) (b + 1)) := by
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · exact hr.1
        · exact hr.2
      have hx := hrk.byte (j := j - 168 * b) (by omega)
      unfold blk at hx
      rw [Offset.add_add, Resident.permuted_eq_iterF] at hx
      have hfb := F_block σ k (n := b) (j := j - 168 * b) hb (by omega)
      rw [show 168 * b + (j - 168 * b) = j by omega] at hfb
      rw [hfb, ← hx]
      change t.mem (scr σ + BitVec.ofNat 64 (840 + 1008 * k) + _) = _
      rw [Offset.add_add, show 840 + 1008 * k + 168 * b + (j - 168 * b) = 840 + 1008 * k + j by omega]
  · rw [← h.counts k hk, hf.readW (Region.contains_self _ _)
      (stepWrites_out (d := 7904 + 8 * k) (n := 8) hb (by omega) (by omega) (by omega)
        (hp.stk_scr.sub_left (Offset.sub_base (scr σ) (by omega)))) (by decide)]
  · refine Proof.MlDsa.Sample.stored_frame hf (fun r hr => ?_) (h.stored k hk) (h.length k hk)
    rcases stepWrites_low hb r hr with hs | rfl
    · exact (hp.a_scr.sub_left (poly_sub hk)).sub_right fun x hx =>
        (Region.sub_prefix (by decide : 7968 ≤ 8192)) x (hs x hx)
    · exact hp.stk_a.sub_left (poly_sub hk)
  · rw [hkt.gpr _ (by decide), ha.gpr _ (by decide)]
  · rw [hkt.gpr _ (by decide), ha.gpr _ (by decide)]
  · exact stateAt_frame hf (stepWrites_out (d := 4016) (n := 200) hb (by decide) (by decide) (by omega)
      (hp.stk_scr.sub_left (Offset.sub_base (scr σ) (by decide))))
  · exact (stateAt_frame hft (low (400 * 1) 200 (by decide))).trans hta

/-! ## The loops -/

theorem absorb_ok {n j : Nat} {σ s : State} (hp : Pre2 n σ) (h : AbsAt n j σ s) (hj : j < n) :
    WP isa (.block absorb) s fun t => Rows 2 j σ (fun _ => []) t ∧ t.gpr .x24 = blk σ j 0 ∧ t.gpr .x22 = BitVec.ofNat 64 (n - j) ∧
      Args n (j + 1) σ t ∧ stateAt t.mem (stateP σ 1) =
        Spec.Sha3.xorBytes (absK σ j) (bytesAt σ.mem (msgP σ + BitVec.ofNat 64 (136 * j)) 136) := by
  have hs : Region.Sub ⟨msgP σ + BitVec.ofNat 64 (136 * j), 136⟩ (msgR n σ) := Offset.sub_base (msgP σ) (by omega)
  unfold absorb
  rw [WP.block_append_iff]
  refine WP.mono (absorbThird_ok (by decide) (p := scr σ) (q := at' σ 400) h.rows.env.x19 rfl h.args.x23
    (fun d k hk => ⟨msgR n σ, List.mem_append_left _ (by rw [h.rows.env.rd]; exact hp.rd), by
      rw [Offset.add_add]
      exact Offset.contains_base (msgP σ) (by omega) (by have := hp.le; omega)⟩)
    (slot_in hp.pre h.rows.env (.inl rfl))
    ((hp.m_scr.sub_left hs).sub_right (Offset.sub_base (scr σ) (d := 400) (n := 200) (by decide))))
    fun a ⟨ha, hf, ea⟩ => ?_
  refine wp_addImm (by decide) fun t ht et => WP.block_nil
    ⟨(rows_slot hp.pre h.rows (.inl rfl) hf ha (by decide)).of_control ht (by decide), ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [ht.get .x24, ha.get .x24, h.x24]
  · rw [ht.get .x22, ha.get .x22, h.x22]
  · rw [et, ha.get .x23, h.args.x23, Offset.add_add, Nat.mul_succ]
  · rw [ht.get .x27, ha.get .x27, h.args.x27]
  · rw [ht.mem]
    refine ea.trans ?_
    rw [msg_eq hp h.rows.env hj]
    exact congrArg (Spec.Sha3.xorBytes · _) h.state

theorem absorbStep_ok {sha3 : Impl.Sha3.AArch64.PairKernel} {n j : Nat} {σ s : State} (hp : Pre2 n σ) (h : AbsAt n j σ s) (hj : j < n) :
    WP isa (.seq (.block absorb) (step sha3)) s (AbsAt n (j + 1) σ) := by
  have hn := hp.le
  refine WP.seq (WP.mono (absorb_ok hp h hj) fun a ⟨ha, h24, h22, hargs, hst⟩ => ?_)
  refine WP.mono (step_ok hp.pre ha (by omega) h24) fun u ⟨⟨hu, e24, e22⟩, hk, est⟩ =>
    ⟨hu, e24, ?_, hargs.keep hk.x23 hk.x27, by rw [est, hst, absK_succ]⟩
  rw [e22, h22, show n - j = (n - (j + 1)) + 1 by omega, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem absorbs_ok {sha3 : Impl.Sha3.AArch64.PairKernel} {n : Nat} {σ s : State} (hp : Pre2 n σ) (h : AbsAt n 0 σ s) :
    WP isa (.loop (.seq (.block absorb) (step sha3)) (.nonzero .x .x22)) s (AbsAt n n σ) := by
  have hn := hp.le
  refine WP.loop (M := isa) (fun m t => ∃ j, j < n ∧ m = n - j ∧ AbsAt n j σ t) (fun m t ⟨j, hj, hm, hR⟩ => ?_) n s
    ⟨0, hp.pos, rfl, h⟩
  subst hm
  refine WP.mono (absorbStep_ok hp hR hj) fun u hA => ?_
  rw [eval_nonzero, hA.x22, ofNat_bne_zero (by omega)]
  by_cases hl : j + 1 = n
  · left; rw [hl] at hA; exact ⟨by simp; omega, hA⟩
  · right; exact ⟨by simp; omega, n - (j + 1), by omega, j + 1, by omega, rfl, hA⟩

/-- `b` blocks squeezed, with `m` to go, after every block is absorbed. -/
structure SqAt (n b m : Nat) (L : Nat → List Zq) (σ s : State) : Prop where
  rows : Rows 2 b σ L s
  x24 : s.gpr .x24 = blk σ b 0
  x22 : s.gpr .x22 = BitVec.ofNat 64 m
  st : stateAt s.mem (stP σ) = absK σ n

theorem sqStep_ok {sha3 : Impl.Sha3.AArch64.PairKernel} {n b m : Nat} {L : Nat → List Zq} {σ s : State} (hp : Pre 2 σ)
    (h : SqAt n b (m + 1) L σ s) (hb : b < 6) : WP isa (step sha3) s (SqAt n (b + 1) m L σ) := by
  refine WP.mono (step_ok hp h.rows hb h.x24) fun u ⟨⟨hu, e24, e22⟩, hk, _⟩ => ⟨hu, e24, ?_, hk.st.trans h.st⟩
  rw [e22, h.x22, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem rest_ok {sha3 : Impl.Sha3.AArch64.PairKernel} {n : Nat} {L : Nat → List Zq} {σ s : State} (hp : Pre2 n σ)
    (h : SqAt n n (5 - n) L σ s) :
    WP isa (.ite (.zero .x .x22) (.block []) (.loop (step sha3) (.nonzero .x .x22))) s (SqAt n 5 0 L σ) := by
  have hn := hp.le
  by_cases h5 : n = 5
  · subst h5
    exact WP.ite true (by rw [eval_zero, h.x22]; rfl) (fun _ => WP.block_nil h) (by simp)
  · refine WP.ite false (by rw [eval_zero, h.x22]; exact congrArg some (beq_eq_false_iff_ne.mpr fun h0 => by
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact absurd this (by change 5 - n ≠ 0; omega))) (by simp) fun _ => ?_
    refine WP.loop (M := isa) (fun m t => ∃ j, n + j < 5 ∧ m = 5 - n - j ∧ SqAt n (n + j) (5 - n - j) L σ t)
      (fun m t ⟨j, hj, hm, hR⟩ => ?_) (5 - n) s ⟨0, by omega, rfl, h⟩
    subst hm
    rw [show 5 - n - j = (5 - n - (j + 1)) + 1 by omega] at hR
    refine WP.mono (sqStep_ok hp.pre hR (by omega)) fun u hu => ?_
    rw [eval_nonzero, hu.x22, ofNat_bne_zero (by omega)]
    by_cases hl : n + j + 1 = 5
    · left
      rw [hl, show 5 - n - (j + 1) = 0 by omega] at hu
      exact ⟨by simp; omega, hu⟩
    · right; exact ⟨by simp; omega, 5 - n - (j + 1), by omega, j + 1, by omega, rfl, hu⟩

/-! ## The end -/

theorem flags_mem {σ s : State} (hp : Pre 2 σ) (h : Env 2 σ s) : WP isa (.block flags) s fun t => t.mem = s.mem := by
  unfold flags
  refine wp_ldrx (a := at' σ 7904) (by decide) (by rw [h.x19]; rfl) (in_scr_rd hp h.wr (by decide)) fun a ha _ => ?_
  refine wp_ldrx (a := at' σ 7912) (by decide) (by rw [ha.get .x19, h.x19]; rfl)
    (by rw [ha.rd, ha.wr]; exact in_scr_rd hp h.wr (by decide)) fun b hb _ => ?_
  exact wp_orr fun t ht _ => WP.block_nil (by rw [ht.mem, hb.mem, ha.mem])

/-- Sampling from `off`, then whether every polynomial is complete. -/
theorem sample_ok {n b off cnt variant : Nat} {σ s : State} {L R : Nat → List Zq} (hp : Pre 2 σ) (h : Rows 2 b σ L s)
    (hn : off + 3 * cnt ≤ 168 * b) (hmod : cnt % 4 = 0) (hR : ∀ k < 2, rowResult σ k off cnt (L k) = R k)
    (hst : stateAt s.mem (stP σ) = absK σ n) :
    WP isa (.seq (Impl.MlDsa.AArch64.Optimized.ResidentRej.segments variant off cnt 2) (.block flags)) s fun t =>
      (Rows 2 b σ R t ∧ Flags 2 R t) ∧ stateAt t.mem (stP σ) = absK σ n := by
  refine WP.seq (WP.mono (segments_frame hp h rfl hn hmod variant) fun a ⟨ha, hf⟩ => ?_)
  refine WP.mono (WP.and (flagsSemantic_ok hp (ha.congr hR)) (flags_mem hp ha.env)) fun t ⟨ht, hm⟩ => ⟨ht, ?_⟩
  rw [hm]
  refine (stateAt_frame hf fun r hr => ?_).trans hst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact (hp.a_scr.sub_right (Offset.sub_base (scr σ) (d := 4016) (n := 200) (by decide))).symm
  · exact Offset.disjoint (scr σ) (d := 4016) (n := 200) (e := 7904) (k := 32) (by decide) (by decide) (by decide)

theorem sixthInit_ok {n : Nat} {L : Nat → List Zq} {σ s : State} (h : Rows 2 5 σ L s) (hst : stateAt s.mem (stP σ) = absK σ n) :
    WP isa (.block [.addImm .x .x24 .x19 (840+840), .movz .x .x22 1 0]) s (SqAt n 5 (0 + 1) L σ) := by
  refine wp_addImm (by decide) fun a ha ea => wp_movz fun b hb eb => WP.block_nil
    ⟨h.of_control (ha.trans hb) (by decide), ?_, eb, by rw [hb.mem, ha.mem]; exact hst⟩
  rw [hb.get .x24, ea, h.env.x19]; rfl

theorem sixth_ok {sha3 : Impl.Sha3.AArch64.PairKernel} {n : Nat} {σ s : State} (hp : Pre 2 σ)
    (h : Rows 2 5 σ (fun k => prefixRow σ k 840) s) (hf : Flags 2 (fun k => prefixRow σ k 840) s)
    (hst : stateAt s.mem (stP σ) = absK σ n) :
    WP isa (sixth sha3) s fun t => Done 2 σ t ∧ stateAt t.mem (stP σ) = absK σ n := by
  by_cases hz : s.gpr .x27 = 0#64
  · exact WP.ite true (by rw [eval_zero, hz]; rfl) (fun _ => WP.block_nil ⟨h.early_done hf hz, hst⟩) (by simp)
  · refine WP.ite false (by rw [eval_zero]; exact congrArg some (beq_eq_false_iff_ne.mpr hz)) (by simp) fun _ => ?_
    refine WP.seq (WP.mono (sixthInit_ok h hst) fun b hb' => ?_)
    refine WP.seq (WP.mono (sqStep_ok hp hb' (by decide)) fun c hc => ?_)
    exact WP.mono (sample_ok hp hc.rows (by decide) (by decide) (fun k _ => rowResult_prefix σ k 840 56 (by decide)) hc.st)
      fun t ⟨⟨ht, hft⟩, hs⟩ => ⟨ht.done hft, hs⟩

/-- The caller's state back in its place. -/
theorem back_ok {n : Nat} {σ s : State} (hp : Pre2 n σ) (hb : AbsAt n n σ s) :
    WP isa (.block (moveState 400 oSt ++ ([Impl.MlKem.AArch64.mov .x22 .x27] : List Instr))) s (SqAt n n (5 - n) (fun _ => []) σ) := by
  rw [WP.block_append_iff]
  refine WP.mono (moveState_ok (a := 400) (b := oSt) (.inl rfl) (.inr rfl) (by decide) hp.pre hb.rows) fun c ⟨hc, kc, ec⟩ => ?_
  refine wp_mov fun d hd ed => WP.block_nil ⟨hc.of_control hd (by decide), ?_, ?_, ?_⟩
  · rw [hd.get .x24, kc.get .x24, hb.x24]
  · rw [ed, kc.get .x27, hb.args.x27]
  · rw [hd.mem]; exact ec.trans hb.state

theorem main_ok {sha3 : Impl.Sha3.AArch64.PairKernel} {n : Nat} {σ : State} (hp : Pre2 n σ) :
    WP isa (main sha3) σ fun t => Result 2 σ t ∧ stateAt t.mem (stP σ) = absK σ n := by
  have hq := hp.pre
  refine WP.seq (WP.mono (start_ok hp) fun a ha => WP.seq (WP.mono (absorbs_ok hp ha) fun b hb => WP.seq ?_))
  refine WP.mono (back_ok hp hb) fun d hsd => WP.seq ?_
  refine WP.mono (rest_ok hp hsd) fun e he => ?_
  refine WP.assoc ?_
  refine WP.seq (WP.mono (sample_ok (R := fun k => prefixRow σ k 840) hq he.rows (by decide) (by decide) (fun k _ => rfl) he.st)
    fun f ⟨⟨hf, hfl⟩, hfs⟩ => WP.seq (WP.mono (sixth_ok hq hf hfl hfs) fun g ⟨hg, hgs⟩ => ?_))
  exact WP.mono (finish_mem hq hg) fun t ⟨ht, hm⟩ => ⟨ht, by rw [hm]; exact hgs⟩

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej.Two
