module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyPkXmssChain
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA on x86 (32-bit), `xmssPk`: the steps of a group

Step `j` of a group (`stepBody`) sets each lane's hash address to `j`, calls
`F` on the four lanes, and gives each lane whose digit is above `j` its
signature value back (`restoreLane_piece`), so that after the steps from the
least digit `t` of the group to 14 each lane holds its chain's end
(`laneV`, `chain_restore`). The number of steps, `15 - t`, is public
(`steps_piece`).
-/

-- separate module: one stage of the proof of `xmssPk`, so that editing a stage rebuilds only it and the stages after it.

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyPk

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR)
open VG.Spec.Sha3 (bytesAt)
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86 (Layout setField setFieldR setFieldM copyWords mulN)
open VG.Proof.SlhDsa (adrsOf)

/-- Before step `j` of group `g`, whose least digit is `t`. -/
def SS (p : Params) (s₀ : State) (m : Mem) (g t j : Nat) : Prop :=
  GX p s₀ m g ∧ VC p s₀ m g ∧ V1 s₀ m 1 = BitVec.ofNat 32 j ∧
    ∀ k' < 4, LaneC p s₀ m k' (grpC p s₀ g k') ∧ LaneM p s₀ m k' (laneV p s₀ (grpC p s₀ g k') t j)

/-- The bytes `SS` reads, but the lanes'. -/
def SSb (x : Nat) : Prop := x < 2536 ∨ (2560 ≤ x ∧ x < 2592) ∨ (3040 ≤ x ∧ x < 3296) ∨ 3808 ≤ x

theorem geoFX {p : Params} (hx : XP p) : Geo (famOf p) p.n Layout.oA Layout.strideA (2 * p.n + 32) := by
  have := hx.n
  exact ⟨by decide, by decide, by rw [strideA_eq]; omega, by omega, by omega, by rw [strideA_eq]; omega,
    hx.fam.lenF⟩

/-! ## The hash addresses -/

/-- Lanes with their fields, the hash address `j`, and the message `M k'`. -/
def LaneR (p : Params) (s₀ : State) (m : Mem) (g j : Nat) (M : Nat → List Byte) : Prop :=
  ∀ k' < 4, LaneC p s₀ m k' (grpC p s₀ g k') ∧
    bytesAt m (at' (scrA s₀) (Layout.laneA k' + p.n + 28)) 4 = toByte j 4 ∧ LaneM p s₀ m k' (M k')

def stepHead (p : Params) : List Instr :=
  .mov .ecx (.mem (Impl.SlhDsa.X86.Verify.xv 1)) :: (List.range 4).flatMap fun k' =>
    setFieldR .ebx (Layout.laneA k' + p.n + 28) .ecx

theorem stepBody_eq (p : Params) (f : Impl.SlhDsa.X86.Shake.Fns) : Impl.SlhDsa.X86.Verify.stepBody p f =
    .seq (.block (stepHead p))
      (.seq (Impl.SlhDsa.X86.thashCall f.t4name f.t4 Layout.oA Layout.strideA (2 * p.n + 32))
        (.seq (Impl.SlhDsa.X86.Verify.restoreLane p 0) (.seq (Impl.SlhDsa.X86.Verify.restoreLane p 1)
          (.seq (Impl.SlhDsa.X86.Verify.restoreLane p 2) (.seq (Impl.SlhDsa.X86.Verify.restoreLane p 3)
            (.block [.mov .eax (.mem (Impl.SlhDsa.X86.Verify.xv 1)), .alu .add .eax (.imm 1),
              .store (Impl.SlhDsa.X86.Verify.xv 1) .eax, .alu .cmp .eax (.imm 15)])))))) := rfl

theorem stepHead_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block (stepHead p)) (.block [] 1)).isSome = true := by
  kernel_rfl

theorem stepHead_ok {p : Params} {stk4 : Nat} (hx : XP p) {s₀ s : State} (h : Base p stk4 p.xmssSigLen s₀)
    (hb : Body p stk4 s₀ s) {g t j : Nat} (hj : j < 15) (hs : SS p s₀ s.mem g t j) :
    WP isa (.block (stepHead p)) s (fun s' => Body p stk4 s₀ s' ∧ GX p s₀ s'.mem g ∧ VC p s₀ s'.mem g ∧
      V1 s₀ s'.mem 1 = BitVec.ofNat 32 j ∧ LaneR p s₀ s'.mem g j fun k' => laneV p s₀ (grpC p s₀ g k') t j) := by
  have hn := hx.n32
  obtain ⟨hg, hv, h1, hl⟩ := hs
  have e1 := h1; rw [V1] at e1
  refine wp_ldm rfl (by rw [addr_ebx h hb (by lo)]; exact inS' h hb (by lo)) fun s₁ u₁ => ?_
  rw [addr_ebx h hb (by lo), e1] at u₁
  have b₁ : Body p stk4 s₀ s₁ := hb.regs u₁.rd u₁.wr u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide))
  have key : ∀ r ≤ 4, ∀ s', Body p stk4 s₀ s' → s'.gpr .ecx = BitVec.ofNat 32 j →
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧ ∀ k' < 4 - r,
        x + 1 ≤ Layout.laneA k' + p.n + 28 ∨ Layout.laneA k' + p.n + 32 ≤ x) →
      (∀ k' < 4 - r, bytesAt s'.mem (at' (scrA s₀) (Layout.laneA k' + p.n + 28)) 4 = toByte j 4) →
      WP isa (.block ((List.range r).flatMap fun i =>
        setFieldR .ebx (Layout.laneA (4 - r + i) + p.n + 28) .ecx)) s'
      (fun s' => Body p stk4 s₀ s' ∧ GX p s₀ s'.mem g ∧ VC p s₀ s'.mem g ∧
        V1 s₀ s'.mem 1 = BitVec.ofNat 32 j ∧ LaneR p s₀ s'.mem g j fun k' => laneV p s₀ (grpC p s₀ g k') t j) := by
    intro r
    induction r with
    | zero =>
      intro _ s' hb' _ ha hf
      refine WP.block_nil ⟨hb', hg.agree hx ha (fun x hx' => ⟨hx'.1, fun k' hk' => by simp only [GB] at hx'; lo⟩)
        (fun x h₁ h₂ => ⟨by lo, fun k' hk' => by lo⟩), hv.agree ha fun j' hj' i hi => ⟨by lo, fun k' hk' => by lo⟩,
        by rw [V1, ha.word fun i hi => ⟨by lo, fun k' hk' => by lo⟩]; exact h1, fun k' hk' =>
          ⟨(hl k' hk').1.agree ha fun i hi => ⟨by lo, fun k'' hk'' => by
            by_cases e : k'' = k'
            · subst e; omega
            · have := laneA_eq k'; have := laneA_eq k''; omega⟩, hf k' (by omega),
            (hl k' hk').2.agree ha fun i hi => ⟨by lo, fun k'' hk'' => by
            by_cases e : k'' = k'
            · subst e; omega
            · have := laneA_eq k'; have := laneA_eq k''; omega⟩⟩⟩
    | succ r ih =>
      intro hr s' hb' he ha hf
      rw [List.range_succ_eq_map, List.flatMap_cons, Nat.add_zero]
      refine setFieldR_ok (r := .ecx) (by decide) (a := at' (scrA s₀) (Layout.laneA (4 - (r + 1)) + p.n + 28))
        (addr_ebx h hb' (by lo)) (inS h hb' (by lo)) fun s'' f => ?_
      rw [he, toNat_ofNat_lt (by omega)] at f
      have ha' := agree_frame1 f.frame (by lo)
      simp only [List.flatMap_map, Nat.succ_eq_add_one,
        show ∀ i, 4 - (r + 1) + (i + 1) = 4 - r + i from fun i => by omega]
      refine ih (by omega) s'' (hb'.write f.rd f.wr (f.gpr _ (by decide)) (f.gpr _ (by decide)) f.frame fun r' hr' => by
          rw [List.mem_singleton] at hr'; subst hr'
          exact sub_laneA (k := 4 - (r + 1)) _ (by omega) (by omega) (by rw [strideA_eq]; omega))
        (by rw [f.gpr _ (by decide), he]) ((ha.trans ha').mono fun x ⟨hx', h'⟩ =>
          ⟨⟨hx', fun k' hk' => h' k' (by omega)⟩, hx', by have := h' (4 - (r + 1)) (by omega); omega⟩) fun k' hk' => ?_
      by_cases e' : k' = 4 - (r + 1)
      · subst e'; exact f.bytes
      · rw [ha'.bytes fun i hi => ⟨by lo, by lo⟩]; exact hf k' (by omega)
  have := key 4 (Nat.le_refl _) s₁ b₁ u₁.gpr (by rw [u₁.mem]; exact fun x _ => rfl)
    fun k' hk' => absurd hk' (by omega)
  simp only [Nat.sub_self, Nat.zero_add] at this
  exact this

/-! ## What a step keeps -/

/-- What a step keeps but the lanes' messages: the group, the chains, the
step, the lanes' fields. -/
def XCore (p : Params) (s₀ : State) (m : Mem) (g j : Nat) : Prop :=
  GX p s₀ m g ∧ VC p s₀ m g ∧ V1 s₀ m 1 = BitVec.ofNat 32 j ∧ ∀ k' < 4, LaneC p s₀ m k' (grpC p s₀ g k')

/-- The bytes `XCore` reads. -/
def XCb (p : Params) (x : Nat) : Prop :=
  GB x ∨ (3808 ≤ x ∧ x < 6016) ∨ (2560 ≤ x ∧ x < 2592) ∨ (2536 ≤ x ∧ x < 2540) ∨
    ∃ k' < 4, Layout.laneA k' + p.n + 16 ≤ x ∧ x < Layout.laneA k' + p.n + 28

theorem XCore.agree {p : Params} (hx : XP p) {s₀ : State} {m m' : Mem} {P : Nat → Prop} {g j : Nat}
    (h : XCore p s₀ m g j) (ha : SAgree (scrA s₀) m m' P) (hP : ∀ x, x < 2 ^ 32 → XCb p x → P x) :
    XCore p s₀ m' g j := by
  have hn := hx.n32
  obtain ⟨hg, hv, h1, hl⟩ := h
  refine ⟨hg.agree hx ha (fun x hx' => hP x hx'.1 (.inl hx')) (fun x h₁ h₂ => hP x (by omega) (.inr (.inl ⟨h₁, h₂⟩))),
    hv.agree ha fun j hj i hi => hP _ (by lo) (.inr (.inr (.inl ⟨by lo, by lo⟩))),
    by rw [V1, ha.word fun i hi => hP _ (by lo) (.inr (.inr (.inr (.inl ⟨by lo, by lo⟩))))]; exact h1,
    fun k' hk' => (hl k' hk').agree ha fun i hi => hP _ (by lo) ?_⟩
  by_cases hi' : i < 12
  · exact .inr (.inr (.inr (.inr ⟨k', hk', by omega, by omega⟩)))
  · exact absurd hi hi'

theorem XCb_lane {p : Params} (hn : p.n ≤ 32) {x : Nat} (h : XCb p x) :
    ∀ k' < 4, x + 1 ≤ Layout.laneA k' + p.n + 28 ∨ Layout.laneA k' + 2 * p.n + 32 ≤ x := fun k' hk' => by
  rcases h with ⟨_, h⟩ | h | h | h | ⟨j, hj, h₁, h₂⟩
  · lo
  · lo
  · lo
  · lo
  · simp only [laneA_eq] at h₁ h₂ ⊢
    by_cases e : j = k'
    · subst e; omega
    · omega

theorem XCb_keepsA {p : Params} (hn : p.n ≤ 32) {x : Nat} (h : XCb p x) : ThashKeeps p.n Layout.oA Layout.strideA x := by
  refine keepsA hn ?_
  rcases h with h | h | h | h | ⟨j, hj, h₁, h₂⟩
  all_goals try (have h' : 2400 ≤ x ∧ x < 3296 ∨ 3808 ≤ x ∧ x < Layout.oKeccak := by (try simp only [GB] at h); lo
                 rcases h' with h' | h'
                 · exact .inl h'
                 · exact .inr (.inl h'))
  · exact .inr (.inr ⟨j, hj, by simp only [laneA_eq] at h₁ ⊢; omega, by omega⟩)

/-- After the hashes of step `j`, lanes below `q` put back. -/
def RS (p : Params) (s₀ : State) (m : Mem) (g t j q : Nat) : Prop :=
  XCore p s₀ m g j ∧ ∀ k' < 4, LaneM p s₀ m k' (if k' < q then laneV p s₀ (grpC p s₀ g k') t (j + 1) else
    F p (pkS p s₀) (adrsOf (a16S p s₀) 0 (idxN s₀) (grpC p s₀ g k') j) (laneV p s₀ (grpC p s₀ g k') t j))

theorem stepThash_piece {p : Params} {stk4 : Nat} (hx : XP p) {f : Impl.SlhDsa.X86.Shake.Fns}
    (ht4 : T4 p stk4 f.t4) (g t j : Nat) :
    Piece (XPre p stk4) (XPub p stk4)
      (fun s₀ s => Body p stk4 s₀ s ∧ GX p s₀ s.mem g ∧ VC p s₀ s.mem g ∧ V1 s₀ s.mem 1 = BitVec.ofNat 32 j ∧
        LaneR p s₀ s.mem g j fun k' => laneV p s₀ (grpC p s₀ g k') t j)
      (fun s₀ s => Body p stk4 s₀ s ∧ RS p s₀ s.mem g t j 0)
      (Impl.SlhDsa.X86.thashCall f.t4name f.t4 Layout.oA Layout.strideA (2 * p.n + 32)) := by
  have hn := hx.n32
  refine (thash_piece ht4.v ht4.sp ht4.su hn (.inl ⟨rfl, rfl⟩) (geoFX hx) (fun s₀ h₀ => h₀.base)
    (fun _ _ h₀ h₀' hpb => xpub_regs h₀ h₀' hpb)
    (fun s₀ m => GX p s₀ m g ∧ VC p s₀ m g ∧ V1 s₀ m 1 = BitVec.ofNat 32 j ∧
      LaneR p s₀ m g j fun k' => laneV p s₀ (grpC p s₀ g k') t j)).mono (fun _ _ _ ⟨hb, h⟩ => ⟨hb, h⟩)
    fun s₀ s' h₀ ⟨hb', m, ⟨hg, hv, h1, hl⟩, he, ha, ho⟩ =>
      ⟨hb', XCore.agree hx ⟨hg, hv, h1, fun k' hk' => (hl k' hk').1⟩ ha (fun x _ hx' => XCb_keepsA hn hx'),
        fun k' hk' => ?_⟩
  simp only [Nat.not_lt_zero, ↓reduceIte, LaneM]
  have e := ho k' hk'
  obtain ⟨lc, l28, lm⟩ := hl k' hk'
  have hf : bytesAt m (at' (scrA s₀) (Layout.oA + k' * Layout.strideA + p.n + 16)) 16 =
      toByte 0 4 ++ toByte (idxN s₀) 4 ++ toByte (grpC p s₀ g k') 4 ++ toByte j 4 := by
    rw [← laneA_oA, show (16 : Nat) = 12 + 4 from rfl, bytesAt_add]
    simp only [at', ofNat_add'] at l28 ⊢
    rw [show Layout.laneA k' + p.n + 16 + 12 = Layout.laneA k' + p.n + 28 by omega, l28]
    have := lc; simp only [LaneC, at'] at this; rw [this]
  rw [show 2 * p.n + 32 = p.n + 32 + p.n by omega,
    lane_msg he (.inl ⟨rfl, rfl⟩) hk' hf (M := laneV p s₀ (grpC p s₀ g k') t j) (by rw [← laneA_oA]; exact lm),
    hx.fam.tw.F _ _ _ (pkS_length _ _) (by simp [a16S_length, toByte])] at e
  rw [laneA_oA, e]
  simp only [adrsOf, List.append_assoc]

/-! ## Putting lanes back: `restoreLane` -/

theorem restoreLane_eq (p : Params) (k' : Nat) : Impl.SlhDsa.X86.Verify.restoreLane p k' =
    .seq (.block (([.mov .ecx (.mem (Impl.SlhDsa.X86.Verify.xv (4 + k')))] : List Instr) ++
      (([.mov .edx (.reg .ecx), .alu .add .edx (.reg .ebx), .movzx8 .edx (Impl.MlKem.X86.at_ .edx Layout.oDigits)] : List Instr) ++
        ([.alu .cmp .edx (.mem (Impl.SlhDsa.X86.Verify.xv 1))] : List Instr))))
      (.ite .e (.block []) (.ite .b (.block [])
        (.block (Impl.SlhDsa.X86.Verify.chainSig p ++ copyWords .ebx (Layout.laneA k' + (p.n + 32)) .esi 0 (p.n / 4))))) :=
  rfl

theorem rlDig_taint :
    (VG.X86.sseTaint.check (τr [.ebx, .ecx]) (.block (([.mov .edx (.reg .ecx), .alu .add .edx (.reg .ebx),
      .movzx8 .edx (Impl.MlKem.X86.at_ .edx Layout.oDigits)] : List Instr) ++
        ([.alu .cmp .edx (.mem (Impl.SlhDsa.X86.Verify.xv 1))] : List Instr)))
      (.block [] 1)).isSome = true := by
  kernel_rfl

theorem chainSig_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.ebx, .ecx, .esp]) (.block (Impl.SlhDsa.X86.Verify.chainSig p))
      (.block [] 1)).isSome = true := by
  kernel_rfl

theorem copyLane_taint (p : Params) (k' : Nat) :
    (VG.X86.sseTaint.check (τr [.ebx, .esi]) (.block (copyWords .ebx (Layout.laneA k' + (p.n + 32)) .esi 0 (p.n / 4)))
      (.block [] 1)).isSome = true := by
  rw [check_block, ← List.append_nil (copyWords _ _ _ _ _)]
  exact congrArg Option.isSome (checkBlock_copy copy_esi_ebxX copy_esi_ebxX_x _ _ _ [])

theorem rs_lane {p : Params} (hn : p.n ≤ 32) {s₀ : State} {m m' : Mem} {g t j q : Nat} (hq : q < 4)
    (h : RS p s₀ m g t j q) (ha : SAgree (scrA s₀) m m' (fun x => x < 2 ^ 32 ∧
      (x + 1 ≤ Layout.laneA q + p.n + 32 ∨ Layout.laneA q + p.n + 32 + p.n ≤ x)))
    (hm : LaneM p s₀ m' q (laneV p s₀ (grpC p s₀ g q) t (j + 1))) (hx : XP p) : RS p s₀ m' g t j (q + 1) := by
  refine ⟨h.1.agree hx ha fun x h₁ h₂ => ⟨h₁, by have := XCb_lane hn h₂ q hq; omega⟩, fun k' hk' => ?_⟩
  by_cases e : k' = q
  · subst e; simp only [Nat.lt_succ_self, ↓reduceIte]; exact hm
  · have := h.2 k' hk'
    have hag : ∀ v, LaneM p s₀ m k' v → LaneM p s₀ m' k' v := fun v hv => hv.agree ha fun i hi => ⟨by lo, by
      have := laneA_eq k'; have := laneA_eq q
      by_cases e' : k' < q <;> omega⟩
    by_cases e' : k' < q
    · simp only [e', show k' < q + 1 by omega, ↓reduceIte] at this ⊢; exact hag _ this
    · simp only [e', show ¬ k' < q + 1 by omega, ↓reduceIte] at this ⊢; exact hag _ this

theorem restoreLane_piece {p : Params} {stk4 : Nat} (hx : XP p) (g t j k' : Nat) (hk' : k' < 4) (htj : t ≤ j)
    (hj15 : j < 15) :
    Piece (XPre p stk4) (XPub p stk4)
      (fun s₀ s => Body p stk4 s₀ s ∧ RS p s₀ s.mem g t j k')
      (fun s₀ s => Body p stk4 s₀ s ∧ RS p s₀ s.mem g t j (k' + 1))
      (Impl.SlhDsa.X86.Verify.restoreLane p k') := by
  have hn := hx.n32; have hl := hx.len67
  have eA := laneA_eq k'
  rw [restoreLane_eq]
  refine Piece.seq (B := fun s₀ s => Body p stk4 s₀ s ∧ RS p s₀ s.mem g t j k' ∧
      s.gpr .ecx = BitVec.ofNat 32 (grpC p s₀ g k') ∧
      s.zf = some (decide (Dg p s₀ (grpC p s₀ g k') = j)) ∧ s.cf = some (decide (Dg p s₀ (grpC p s₀ g k') < j)))
    (Piece.blockApp (Piece.seq (B := fun s₀ s => Body p stk4 s₀ s ∧ RS p s₀ s.mem g t j k' ∧
      s.gpr .ecx = BitVec.ofNat 32 (grpC p s₀ g k')) ?_ ?_)) ?_
  · refine pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, hr⟩ => ?_) (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact xg_ebx hpb hb hb') (ldv_taint (4 + k'))
    have h := h₀.base
    refine wp_ldm rfl (by rw [addr_ebx h hb (by lo)]; exact inS' h hb (by lo)) fun s₁ u₁ => WP.block_nil
      ⟨hb.regs u₁.rd u₁.wr u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide)), by rw [u₁.mem]; exact hr, ?_⟩
    rw [u₁.gpr, addr_ebx h hb (by lo)]; exact hr.1.2.1 k' hk'
  · refine pieceSse [.ebx, .ecx] (fun s₀ s h₀ ⟨hb, hr, he⟩ => ?_)
      (fun s₀ s₀' s s' _ _ hpb ⟨hb, _, he⟩ ⟨hb', _, he'⟩ r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact xg_ebx hpb hb hb'
        · rw [he, he', grpC_pub hpb]) rlDig_taint
    have h := h₀.base
    have hD := Dg_lt hx s₀ (grpC p s₀ g k')
    refine digOf_ok hx h hb (grpC_lt hx s₀ g k') hr.1.1.1 he fun s₁ u₁ => ?_
    have b₁ : Body p stk4 s₀ s₁ := hb.regs u₁.rd u₁.wr u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide))
    refine wp_cmpm rfl (by rw [addr_ebx h b₁ (by lo)]; exact inS' h b₁ (by lo)) fun s₂ u₂ c₂ z₂ => WP.block_nil ?_
    have h1 := hr.1.2.2.1; rw [V1] at h1
    have hj : j < 2 ^ 32 := by omega
    rw [addr_ebx h b₁ (by lo), u₁.gpr, u₁.mem, h1] at c₂ z₂
    refine ⟨b₁.regs u₂.rd u₂.wr u₂.mem (by rw [u₂.gpr]) (by rw [u₂.gpr]), by rw [u₂.mem, u₁.mem]; exact hr,
      by rw [u₂.gpr, u₁.other _ (by decide), he], by rw [z₂, sub_beq (by omega) hj], ?_⟩
    rw [c₂, toNat_ofNat_lt (by omega), toNat_ofNat_lt hj]
  have keepF : ∀ s₀ (m : Mem), RS p s₀ m g t j k' → ¬ j < Dg p s₀ (grpC p s₀ g k') → RS p s₀ m g t j (k' + 1) :=
    fun s₀ m hr hlt => rs_lane hn hk' hr (SAgree.refl _ _ _) (by
      have := hr.2 k' hk'
      simp only [Nat.lt_irrefl, ↓reduceIte] at this
      rw [laneV_succ p s₀ htj]; simp only [hlt, ↓reduceIte]; exact this) hx
  refine Piece.ite (fun s₀ => decide (Dg p s₀ (grpC p s₀ g k') = j)) (fun s₀ s _ ⟨_, _, _, hz, _⟩ => hz)
    (fun _ _ _ _ hpb => by rw [Dg_pub hpb, grpC_pub hpb]) ?_ ?_
  · exact Piece.skip fun s₀ s _ ⟨⟨hb, hr, _⟩, he⟩ => ⟨hb, keepF s₀ s.mem hr (by
      have := of_decide_eq_true he; omega)⟩
  refine Piece.ite (fun s₀ => decide (Dg p s₀ (grpC p s₀ g k') < j)) (fun s₀ s _ ⟨⟨_, _, _, _, hc⟩, _⟩ => hc)
    (fun _ _ _ _ hpb => by rw [Dg_pub hpb, grpC_pub hpb]) ?_ ?_
  · exact Piece.skip fun s₀ s _ ⟨⟨⟨hb, hr, _⟩, _⟩, hb'⟩ => ⟨hb, keepF s₀ s.mem hr (by
      have := of_decide_eq_true hb'; omega)⟩
  refine Piece.blockApp (Piece.seq (B := fun s₀ s => (Body p stk4 s₀ s ∧ RS p s₀ s.mem g t j k' ∧
      j < Dg p s₀ (grpC p s₀ g k')) ∧ s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (grpC p s₀ g k' * p.n)) ?_ ?_)
  · refine pieceSse [.ebx, .ecx, .esp] (fun s₀ s h₀ ⟨⟨⟨hb, hr, he, _⟩, hne⟩, hnb⟩ => ?_)
      (fun s₀ s₀' s s' _ _ hpb ⟨⟨⟨hb, _, he, _⟩, _⟩, _⟩ ⟨⟨⟨hb', _, he', _⟩, _⟩, _⟩ r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact xg_ebx hpb hb hb'
        · rw [he, he', grpC_pub hpb]
        · exact xg_esp hpb hb hb') (chainSig_taint p)
    rw [← List.append_nil (Impl.SlhDsa.X86.Verify.chainSig p)]
    refine chainSig_ok hx h₀.base hb he fun s₁ u₁ => WP.block_nil ⟨⟨hb.regs u₁.rd u₁.wr u₁.mem
      (u₁.other _ (by decide)) (u₁.other _ (by decide)), by rw [u₁.mem]; exact hr, ?_⟩, u₁.gpr⟩
    have := of_decide_eq_false hne; have := of_decide_eq_false hnb; omega
  · refine pieceSse [.ebx, .esi] (fun s₀ s h₀ ⟨⟨hb, hr, hlt⟩, hs⟩ => ?_)
      (fun s₀ s₀' s s' _ _ hpb ⟨⟨hb, _⟩, hs⟩ ⟨⟨hb', _⟩, hs'⟩ r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact xg_ebx hpb hb hb'
        · rw [hs, hs', grpC_pub hpb, hpb.2.2.1]) (copyLane_taint p k')
    refine (laneSig_ok hx h₀.base hb hk' (grpC_lt hx s₀ g k') hs).mono fun s' ⟨hb', _, lm, ha⟩ =>
      ⟨hb', rs_lane hn hk' hr ha (by rw [laneV_succ p s₀ htj]; simp only [hlt, ↓reduceIte]; exact lm) hx⟩

/-! ## A step, and the steps of a group -/

theorem stepEnd_taint :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block [.mov .eax (.mem (Impl.SlhDsa.X86.Verify.xv 1)), .alu .add .eax (.imm 1),
      .store (Impl.SlhDsa.X86.Verify.xv 1) .eax, .alu .cmp .eax (.imm 15)]) (.block [] 1)).isSome = true := by
  kernel_rfl

theorem stepBody_piece {p : Params} {stk4 : Nat} (hx : XP p) {f : Impl.SlhDsa.X86.Shake.Fns}
    (ht4 : T4 p stk4 f.t4) (g t j : Nat) (htj : t ≤ j) (hj : j < 15) :
    Piece (XPre p stk4) (XPub p stk4) (fun s₀ s => Body p stk4 s₀ s ∧ SS p s₀ s.mem g t j)
      (fun s₀ s => (Body p stk4 s₀ s ∧ SS p s₀ s.mem g t (j + 1)) ∧ isa.eval .ne s = some (decide (j + 1 < 15)))
      (Impl.SlhDsa.X86.Verify.stepBody p f) := by
  have hn := hx.n32
  rw [stepBody_eq]
  refine Piece.seq (pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, hs⟩ => stepHead_ok hx h₀.base hb hj hs)
    (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact xg_ebx hpb hb hb') (stepHead_taint p)) ?_
  refine Piece.seq (stepThash_piece hx ht4 g t j) ?_
  refine Piece.seq (restoreLane_piece hx g t j 0 (by decide) htj hj) (Piece.seq (restoreLane_piece hx g t j 1 (by decide) htj hj)
    (Piece.seq (restoreLane_piece hx g t j 2 (by decide) htj hj) (Piece.seq (restoreLane_piece hx g t j 3 (by decide) htj hj) ?_)))
  refine pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, hr⟩ => ?_)
    (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact xg_ebx hpb hb hb') stepEnd_taint
  obtain ⟨⟨hg, hv, h1, hl⟩, hm⟩ := hr
  refine (counter_ok h₀.base hb (o := Layout.oVar 1 1) (d := 1) (N := 15) (by lo) (by lo) h1 (by omega)
    (by omega)).mono fun s' ⟨hb', hv', ha, hz, _⟩ => ⟨⟨hb', ?_⟩, eval_ne hz (by omega)⟩
  refine ⟨hg.agree hx ha (fun x hx' => ⟨hx'.1, by simp only [GB] at hx'; lo⟩) (fun x h₁ h₂ => ⟨by lo, by lo⟩),
    hv.agree ha fun j' hj' i hi => ⟨by lo, by lo⟩, hv', fun k' hk' => ⟨(hl k' hk').agree ha fun i hi => ⟨by lo, by lo⟩,
      ?_⟩⟩
  have := hm k' hk'
  simp only [hk', ↓reduceIte] at this
  exact this.agree ha fun i hi => ⟨by lo, by lo⟩

/-- Code from a state that cannot be. -/
theorem piece_none {Pre : State → Prop} {Pub : State → State → Prop} {A B : State → State → Prop} {c : Prog isa}
    (h : ∀ s₀ s, Pre s₀ → A s₀ s → False) : Piece Pre Pub A B c :=
  ⟨fun s₀ s h₀ ha => (h s₀ s h₀ ha).elim, fun s₀ _ h₀ _ _ _ _ _ _ _ _ hr _ _ => (h s₀ _ h₀ hr.1).elim⟩

theorem stepsHead_taint :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block [.mov .eax (.mem (Impl.SlhDsa.X86.Verify.xv 2)),
      .store (Impl.SlhDsa.X86.Verify.xv 1) .eax, .alu .cmp .eax (.imm 15)]) (.block [] 1)).isSome = true := by
  kernel_rfl

/-- The first step, the least digit of the group. -/
theorem stepsHead_piece {p : Params} {stk4 : Nat} (hx : XP p) (g : Nat) :
    Piece (XPre p stk4) (XPub p stk4) (fun s₀ s => Body p stk4 s₀ s ∧ CB p s₀ s.mem g 4)
      (fun s₀ s => (Body p stk4 s₀ s ∧ SS p s₀ s.mem g (tminK p s₀ g 4) (tminK p s₀ g 4)) ∧
        s.cf = some (decide (tminK p s₀ g 4 < 15)))
      (.block [.mov .eax (.mem (Impl.SlhDsa.X86.Verify.xv 2)), .store (Impl.SlhDsa.X86.Verify.xv 1) .eax,
        .alu .cmp .eax (.imm 15)]) := by
  have hn := hx.n32
  refine pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, ⟨hg, hv, hl⟩, h2⟩ => ?_)
    (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact xg_ebx hpb hb hb') stepsHead_taint
  have h := h₀.base
  have ht := tminK_le p s₀ g 4
  rw [V1] at h2
  refine wp_ldm rfl (by rw [addr_ebx h hb (by lo)]; exact inS' h hb (by lo)) fun s₁ u₁ => ?_
  rw [addr_ebx h hb (by lo), h2] at u₁
  have b₁ : Body p stk4 s₀ s₁ := hb.regs u₁.rd u₁.wr u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide))
  refine wp_stm rfl (by rw [addr_ebx h b₁ (by lo)]; exact inS h b₁ (by lo)) fun s₂ u₂ => wp_cmpi fun s₃ u₃ c₃ _ =>
    WP.block_nil ?_
  rw [addr_ebx h b₁ (by lo), u₁.gpr] at u₂
  have fr : Frame [⟨at' (scrA s₀) (Layout.oVar 1 1), 4⟩] s.mem s₃.mem := by
    rw [u₃.mem, u₂.mem, u₁.mem]; exact frame_writeW (w := 32) _ _ _
  have ha := agree_frame1 fr (by lo)
  refine ⟨⟨hb.write (by rw [u₃.rd, u₂.rd, u₁.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr])
      (by rw [u₃.gpr, u₂.gpr, u₁.other _ (by decide)]) (by rw [u₃.gpr, u₂.gpr, u₁.other _ (by decide)]) fr
      fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact sub_vars _ (by lo) (by lo),
    hg.agree hx ha (fun x hx' => ⟨hx'.1, by simp only [GB] at hx'; lo⟩) (fun x h₁ h₂ => ⟨by lo, by lo⟩),
    hv.agree ha fun j' hj' i hi => ⟨by lo, by lo⟩, by rw [V1, u₃.mem, u₂.mem, Mem.readW_writeW_self32],
    fun k' hk' => ⟨(hl k' hk').1.agree ha fun i hi => ⟨by lo, by lo⟩, ?_⟩⟩, ?_⟩
  · rw [laneV_self]; exact (hl k' hk').2.agree ha fun i hi => ⟨by lo, by lo⟩
  · rw [c₃, u₂.gpr, u₁.gpr, toNat_ofNat_lt (by omega)]; rfl

/-- The steps of a group, from its least digit to 14. -/
theorem stepsLoop_piece {p : Params} {stk4 : Nat} (hx : XP p) {f : Impl.SlhDsa.X86.Shake.Fns}
    (ht4 : T4 p stk4 f.t4) (g : Nat) :
    Piece (XPre p stk4) (XPub p stk4)
      (fun s₀ s => (Body p stk4 s₀ s ∧ SS p s₀ s.mem g (tminK p s₀ g 4) (tminK p s₀ g 4)) ∧
        s.cf = some (decide (tminK p s₀ g 4 < 15)))
      (fun s₀ s => Body p stk4 s₀ s ∧ SS p s₀ s.mem g (tminK p s₀ g 4) 15)
      (.ite .b (.loop (Impl.SlhDsa.X86.Verify.stepBody p f) .ne) (.block [])) := by
  refine Piece.ite (fun s₀ => decide (tminK p s₀ g 4 < 15)) (fun s₀ s _ ⟨_, hc⟩ => hc)
    (fun _ _ _ _ hpb => by rw [tminK_pub hpb]) ?_ ?_
  · refine Piece.cases (fun s₀ => tminK p s₀ g 4) (fun _ _ _ _ hpb => by rw [tminK_pub hpb]) fun v => ?_
    by_cases hv : v < 15
    · refine (Piece.loop (fun k s₀ s => Body p stk4 s₀ s ∧ SS p s₀ s.mem g v (v + k)) (N := 15 - v) (by omega)
        fun k hk => ((stepBody_piece hx ht4 g v (v + k) (by omega) (by omega)).pre_mono (fun _ h => h.1)
          (fun _ _ _ _ h => h)).mono (fun _ _ _ h => h) fun s₀ s _ ⟨hi, he⟩ => ⟨hi, by
            rw [he]; congr 1; exact decide_eq_decide.mpr (by omega)⟩).mono ?_ ?_
      · rintro s₀ s ⟨_, e⟩ ⟨⟨⟨hb, hs⟩, _⟩, _⟩; rw [e] at hs; exact ⟨hb, hs⟩
      · rintro s₀ s ⟨_, e⟩ ⟨hb, hs⟩; rw [show v + (15 - v) = 15 by omega] at hs; rw [e]; exact ⟨hb, hs⟩
    · exact piece_none fun s₀ s ⟨_, e⟩ ⟨_, hb⟩ => hv (by rw [← e]; exact of_decide_eq_true hb)
  · exact Piece.skip fun s₀ s _ ⟨⟨⟨hb, hs⟩, _⟩, he⟩ => ⟨hb, by
      have := tminK_le p s₀ g 4; have := of_decide_eq_false he
      rw [show tminK p s₀ g 4 = 15 by omega] at hs ⊢; exact hs⟩

end VG.Proof.SlhDsa.X86.VerifyPk
