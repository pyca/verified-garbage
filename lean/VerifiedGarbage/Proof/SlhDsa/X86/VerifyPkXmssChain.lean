module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyPkXmssPerm
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA on x86 (32-bit), `xmssPk`: a group's chains and lanes

What a group of four chains holds (`GX`: the digits, the table, the group's
first place, the ends of the chains before it), each lane's chain from the
table (`groupChain_piece`), and each lane of `A` set up with its chain's
address and signature value (`chainLane_piece`).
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

/-! ## What a group holds -/

section Preds
variable (p : Params) (s₀ : State) (m : Mem)

/-- The ends of the chains at the places below `4G`, in lane 0 of `B`. -/
def EndsOk (G : Nat) : Prop :=
  ∀ c < p.len, (∃ i < min (4 * G) p.len, permAt p s₀ i = c) →
    bytesAt m (at' (scrA s₀) (Layout.laneB 0 + p.n + 32 + c * p.n)) p.n = chainEnd p s₀ c

/-- Group `g` begins. -/
def GX (g : Nat) : Prop :=
  DigOk p s₀ m ∧ TabOk s₀ m (permL p s₀) ∧ V1 s₀ m 0 = BitVec.ofNat 32 (4 * g) ∧ EndsOk p s₀ m g

/-- Lane `k'`'s fields: `WOTS_HASH`, the key pair, the chain `c`. -/
def LaneC (k' c : Nat) : Prop :=
  bytesAt m (at' (scrA s₀) (Layout.laneA k' + p.n + 16)) 12 = toByte 0 4 ++ toByte (idxN s₀) 4 ++ toByte c 4

/-- Lane `k'`'s message. -/
def LaneM (k' : Nat) (v : List Byte) : Prop := bytesAt m (at' (scrA s₀) (Layout.laneA k' + p.n + 32)) p.n = v

/-- The lanes' chains in variables 4 to 7. -/
def VC (g : Nat) : Prop := ∀ j < 4, V1 s₀ m (4 + j) = BitVec.ofNat 32 (grpC p s₀ g j)

end Preds

/-- The bytes `GX` reads, but the ends. -/
def GB (x : Nat) : Prop :=
  x < 2 ^ 32 ∧ ((30368 ≤ x ∧ x < 30435) ∨ (3040 ≤ x ∧ x < 3107) ∨ (2528 ≤ x ∧ x < 2532))

theorem end_off {p : Params} (hx : XP p) {c : Nat} (hc : c < p.len) : c * p.n + p.n ≤ 2144 := by
  have h₁ : (c + 1) * p.n ≤ p.len * p.n := Nat.mul_le_mul_right _ hc
  have h₂ : p.len * p.n ≤ 67 * 32 := Nat.mul_le_mul hx.len67 hx.n32
  rw [Nat.succ_mul] at h₁; omega

section Agree
variable {p : Params} {s₀ : State} {m m' : Mem} {P : Nat → Prop}

theorem EndsOk.agree (hx : XP p) {G : Nat} (h : EndsOk p s₀ m G) (ha : SAgree (scrA s₀) m m' P)
    (hP : ∀ x, 3808 ≤ x → x < 6016 → P x) : EndsOk p s₀ m' G := fun c hc hi => by
  have := end_off hx hc; have := hx.n32
  rw [ha.bytes fun i hi => hP _ (by lo) (by lo)]; exact h c hc hi

theorem GX.agree (hx : XP p) {g : Nat} (h : GX p s₀ m g) (ha : SAgree (scrA s₀) m m' P)
    (hP : ∀ x, GB x → P x) (hE : ∀ x, 3808 ≤ x → x < 6016 → P x) : GX p s₀ m' g := by
  have hl := hx.len67
  obtain ⟨hd, ht, hv, he⟩ := h
  refine ⟨fun i hi => by rw [ha _ (hP _ ⟨by lo, .inl ⟨by lo, by lo⟩⟩)]; exact hd i hi,
    fun i hi => ?_, by rw [V1, ha.word fun i hi => hP _ ⟨by lo, .inr (.inr ⟨by lo, by lo⟩)⟩]; exact hv,
    he.agree hx ha hE⟩
  rw [permL_length hx] at hi
  rw [ha _ (hP _ ⟨by lx, .inr (.inl ⟨by lx, by lx⟩)⟩)]; exact ht i (by rw [permL_length hx]; exact hi)

theorem LaneC.agree {k' c : Nat} (h : LaneC p s₀ m k' c) (ha : SAgree (scrA s₀) m m' P)
    (hP : ∀ i < 12, P (Layout.laneA k' + p.n + 16 + i)) : LaneC p s₀ m' k' c := by
  rw [LaneC, ha.bytes hP]; exact h

theorem LaneM.agree {k' : Nat} {v : List Byte} (h : LaneM p s₀ m k' v) (ha : SAgree (scrA s₀) m m' P)
    (hP : ∀ i < p.n, P (Layout.laneA k' + p.n + 32 + i)) : LaneM p s₀ m' k' v := by
  rw [LaneM, ha.bytes hP]; exact h

theorem VC.agree {g : Nat} (h : VC p s₀ m g) (ha : SAgree (scrA s₀) m m' P)
    (hP : ∀ j < 4, ∀ i < 4, P (Layout.oVar 1 (4 + j) + i)) : VC p s₀ m' g := fun j hj => by
  rw [V1, ha.word (hP j hj)]; exact h j hj

end Agree

/-! ## Values -/

theorem tminK_succ (p : Params) (s₀ : State) (g j : Nat) :
    tminK p s₀ g (j + 1) = min (tminK p s₀ g j) (Dg p s₀ (grpC p s₀ g j)) := by
  simp only [tminK, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem tminK_le (p : Params) (s₀ : State) (g : Nat) : ∀ j, tminK p s₀ g j ≤ 15
  | 0 => Nat.le_refl _
  | j + 1 => by rw [tminK_succ]; exact Nat.le_trans (Nat.min_le_left _ _) (tminK_le p s₀ g j)

theorem tminK_le_dg (p : Params) (s₀ : State) (g : Nat) : ∀ j, ∀ k' < j, tminK p s₀ g j ≤ Dg p s₀ (grpC p s₀ g k')
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | j + 1, k', h => by
    rw [tminK_succ]
    by_cases e : k' = j
    · subst e; exact Nat.min_le_right _ _
    · exact Nat.le_trans (Nat.min_le_left _ _) (tminK_le_dg p s₀ g j k' (by omega))

theorem laneV_self (p : Params) (s₀ : State) (c t : Nat) : laneV p s₀ c t t = sigC p s₀ c := by
  simp only [laneV, Nat.sub_self, List.range_zero, List.foldl_nil]

theorem laneV_succ (p : Params) (s₀ : State) {c t j : Nat} (h : t ≤ j) :
    laneV p s₀ c t (j + 1) = if j < Dg p s₀ c then sigC p s₀ c else
      F p (pkS p s₀) (adrsOf (a16S p s₀) 0 (idxN s₀) c j) (laneV p s₀ c t j) := by
  simp only [laneV]
  rw [show j + 1 - t = (j - t) + 1 by omega, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    show t + (j - t) = j by omega]

theorem idxN_lt (s₀ : State) : idxN s₀ < 2 ^ 32 := (arg s₀ 1).isLt

theorem sigX_off {p : Params} {c : Nat} (hc : c < p.len) : p.n * c + p.n ≤ p.xmssSigLen := by
  have h₁ : (c + 1) * p.n ≤ p.len * p.n := Nat.mul_le_mul_right _ hc
  have h₂ : p.len * p.n ≤ (p.len + p.hp) * p.n := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  rw [Params.xmssSigLen, Nat.mul_comm p.n]; rw [Nat.succ_mul] at h₁; omega

/-- `l` bytes from `o` of `N` bytes. -/
theorem bytesAt_dtX (m : Mem) (a : Addr) {o l N : Nat} (h : o + l ≤ N) :
    ((bytesAt m a N).drop o).take l = bytesAt m (a + BitVec.ofNat 64 o) l := by
  rw [show N = o + (l + (N - o - l)) by omega, bytesAt_add, bytesAt_add, List.drop_left' (bytesAt_length' _ _ _),
    List.take_left' (bytesAt_length' _ _ _)]

/-- Chunk `i` of the XMSS signature, from the bytes of the signature. -/
theorem sigX_chunk {p : Params} {stk4 : Nat} {s₀ s : State} (hx : XP p) (h : Base p stk4 p.xmssSigLen s₀)
    (hb : Body p stk4 s₀ s) {i : Nat} (hi : p.n * i + p.n ≤ p.xmssSigLen) :
    bytesAt s.mem ((arg s₀ 0).setWidth 64 + BitVec.ofNat 64 (p.n * i)) p.n = chunk (sigX p s₀) p.n i := by
  rw [chunk, sigX, ← h.keepSig hx.n32 hb, bytesAt_dtX _ _ hi]

/-! ## Blocks -/

section Blocks
variable {p : Params} {stk4 : Nat} (hx : XP p) {s₀ s : State} (h : Base p stk4 p.xmssSigLen s₀)
  (hb : Body p stk4 s₀ s) {is : List Instr} {Q : State → Prop}
include hx h hb

/-- Chain `c`'s digit in `edx`. -/
theorem digOf_ok {c : Nat} (hc : c < p.len) (hd : DigOk p s₀ s.mem) (he : s.gpr .ecx = BitVec.ofNat 32 c)
    (k : ∀ s', Upd s s' .edx (BitVec.ofNat 32 (Dg p s₀ c)) → WP isa (.block is) s' Q) :
    WP isa (.block (([.mov .edx (.reg .ecx), .alu .add .edx (.reg .ebx),
      .movzx8 .edx (Impl.MlKem.X86.at_ .edx Layout.oDigits)] : List Instr) ++ is)) s Q := by
  have hl := hx.len67
  have hD := Dg_lt hx s₀ c
  simp only [List.cons_append, List.nil_append]
  refine wp_mov fun s₁ u₁ => wp_add fun s₂ u₂ _ => ?_
  have e₂ : s₂.gpr .edx = s₀.gpr .ebx + BitVec.ofNat 32 c := by
    rw [u₂.gpr, u₁.gpr, u₁.other _ (by decide), hb.ebx, he, BitVec.add_comm]
  have ha₂ : addr (s₂.gpr .edx) Layout.oDigits = at' (scrA s₀) (Layout.oDigits + c) := by
    rw [addr_scr h e₂ (by lo), Nat.add_comm]
  refine wp_movzx8 rfl (by rw [ha₂, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact inS' h hb (by lo)) fun s₃ u₃ => k s₃ ?_
  rw [ha₂, u₂.mem, u₁.mem, hd c hc, byte32_ofNat (by omega)] at u₃
  exact ⟨u₃.gpr, fun r hr => by rw [u₃.other _ hr, u₂.other _ hr, u₁.other _ hr],
    by rw [u₃.mem, u₂.mem, u₁.mem], by rw [u₃.rd, u₂.rd, u₁.rd], by rw [u₃.wr, u₂.wr, u₁.wr],
    by rw [u₃.syms, u₂.syms, u₁.syms]⟩

/-- Chain `c`'s signature value's address in `esi`. -/
theorem chainSig_ok {c : Nat} (he : s.gpr .ecx = BitVec.ofNat 32 c)
    (k : ∀ s', Upd s s' .esi (arg s₀ 0 + BitVec.ofNat 32 (c * p.n)) → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.X86.Verify.chainSig p ++ is)) s Q := by
  simp only [Impl.SlhDsa.X86.Verify.chainSig, mulN, List.cons_append, List.nil_append]
  refine wp_mov fun s₁ u₁ => wp_imul3 fun s₂ u₂ => wp_addm rfl ?_ fun s₃ u₃ => k s₃ ?_
  · rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr, u₂.other _ (by decide), u₁.other _ (by decide)]
    rw [show (20 + 4 * 0 : Nat) = 20 + 4 * 0 from rfl, addr_arg hb]; exact inArg h hb (by decide)
  · have ea : s₂.mem.readW (addr (s₂.gpr .esp) (20 + 4 * 0)) 32 = arg s₀ 0 := by
      rw [u₂.other _ (by decide), u₁.other _ (by decide), addr_arg hb, u₂.mem, u₁.mem]
      exact h.keepArg hx.n32 hb (by decide)
    refine ⟨?_, fun r hr => by rw [u₃.other _ hr, u₂.other _ hr, u₁.other _ hr],
      by rw [u₃.mem, u₂.mem, u₁.mem], by rw [u₃.rd, u₂.rd, u₁.rd], by rw [u₃.wr, u₂.wr, u₁.wr],
      by rw [u₃.syms, u₂.syms, u₁.syms]⟩
    rw [u₃.gpr, ea, u₂.gpr, u₁.gpr, he, BitVec.add_comm, BitVec.ofNat_mul_ofNat]

/-- Chain `c`'s signature value to lane `k'`'s message. -/
theorem laneSig_ok {k' c : Nat} (hk' : k' < 4) (hc : c < p.len)
    (hesi : s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (c * p.n)) :
    WP isa (.block (copyWords .ebx (Layout.laneA k' + (p.n + 32)) .esi 0 (p.n / 4))) s (fun s' =>
      Body p stk4 s₀ s' ∧ (∀ r, r ≠ .eax → s'.gpr r = s.gpr r) ∧ LaneM p s₀ s'.mem k' (sigC p s₀ c) ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
        (x + 1 ≤ Layout.laneA k' + p.n + 32 ∨ Layout.laneA k' + p.n + 32 + p.n ≤ x))) := by
  have hn := hx.n32; have hn4 : 4 * (p.n / 4) = p.n := by have := hx.n; omega
  have hso := sigX_off (p := p) hc
  have eA := laneA_eq k'
  have hesi' : s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (p.n * c) := by rw [hesi, Nat.mul_comm]
  refine WP.mono (copyWords_ok (t := .ebx) (src := .esi) (by decide) (by decide) (s := s)
    (D := at' (scrA s₀) (Layout.laneA k' + (p.n + 32)))
    (S := (arg s₀ 0).setWidth 64 + BitVec.ofNat 64 (p.n * c))
    (fun j hj => by rw [addr_ebx h hb (by omega), at', at', ofNat_add'])
    (fun j hj => by rw [addr_sig h hesi' (by omega), ofNat_add', Nat.zero_add])
    (by exact inS h hb (by omega))
    (by exact inSig h hb (by omega))
    ((h.R.rd_scr _ (List.mem_singleton_self _)).symm.sub_left (Offset.sub_base _ (by simp only [scratchLen]; omega))
      |>.sub_right (Offset.sub_base _ (by omega)))
    (by omega)) fun s' cp => ?_
  rw [hn4] at cp
  refine ⟨hb.write cp.rd cp.wr (cp.gpr _ (by decide)) (cp.gpr _ (by decide)) cp.frame fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ hk' (by omega) (by rw [strideA_eq]; omega), cp.gpr, ?_, ?_⟩
  · rw [LaneM, show Layout.laneA k' + p.n + 32 = Layout.laneA k' + (p.n + 32) by omega, cp.bytes,
      sigX_chunk hx h hb hso, sigC]
  · have := agree_frame1 cp.frame (by omega)
    exact this.mono fun x ⟨hx', h'⟩ => ⟨hx', by omega⟩

end Blocks

theorem frame_cover {S : Addr} {m₁ m₂ : Mem} {o l o' l' : Nat} (hf : Frame [⟨at' S o', l'⟩] m₁ m₂) (h₁ : o ≤ o')
    (h₂ : o' + l' ≤ o + l) : Frame [⟨at' S o, l⟩] m₁ m₂ :=
  hf.sub fun r hr => by
    rw [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, Offset.sub _ h₁ h₂⟩

theorem eval_ne {s : State} {a b : Nat} (hz : s.zf = some (decide (a = b))) (hab : a ≤ b) :
    isa.eval .ne s = some (decide (a < b)) := by
  show s.zf.map (!·) = _
  rw [hz]
  by_cases e : a = b
  · rw [decide_eq_true e, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false e, decide_eq_true (by omega)]; rfl

/-! ## A lane's chain: `groupChain` -/

theorem gc1_taint (p : Params) (k' : Nat) :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block [.mov .ecx (.mem (Impl.SlhDsa.X86.Verify.xv 0)),
      .alu .add .ecx (.imm (BitVec.ofNat 32 k')), .alu .cmp .ecx (.imm (BitVec.ofNat 32 p.len))])
      (.block [] 1)).isSome = true := by
  kernel_rfl

theorem gc3_taint (k' : Nat) :
    (VG.X86.sseTaint.check (τr [.ebx, .ecx]) (.block [.alu .add .ecx (.reg .ebx),
      .movzx8 .ecx (Impl.MlKem.X86.at_ .ecx Impl.SlhDsa.X86.Verify.oPerm),
      .store (Impl.SlhDsa.X86.Verify.xv (4 + k')) .ecx]) (.block [] 1)).isSome = true := by
  kernel_rfl

theorem groupChain_piece {p : Params} {stk4 : Nat} (hx : XP p) (g k' : Nat) (hk' : k' < 4) (hg : 4 * g < p.len) :
    Piece (XPre p stk4) (XPub p stk4)
      (fun s₀ s => Body p stk4 s₀ s ∧ GX p s₀ s.mem g ∧ ∀ j < k', V1 s₀ s.mem (4 + j) = BitVec.ofNat 32 (grpC p s₀ g j))
      (fun s₀ s => Body p stk4 s₀ s ∧ GX p s₀ s.mem g ∧
        ∀ j < k' + 1, V1 s₀ s.mem (4 + j) = BitVec.ofNat 32 (grpC p s₀ g j))
      (Impl.SlhDsa.X86.Verify.groupChain p k') := by
  have hl := hx.len67
  let B₁ : State → State → Prop := fun s₀ s => (Body p stk4 s₀ s ∧ GX p s₀ s.mem g ∧
    ∀ j < k', V1 s₀ s.mem (4 + j) = BitVec.ofNat 32 (grpC p s₀ g j)) ∧
    s.gpr .ecx = BitVec.ofNat 32 (4 * g + k') ∧ s.cf = some (decide (4 * g + k' < p.len))
  let B₂ : State → State → Prop := fun s₀ s => (Body p stk4 s₀ s ∧ GX p s₀ s.mem g ∧
    ∀ j < k', V1 s₀ s.mem (4 + j) = BitVec.ofNat 32 (grpC p s₀ g j)) ∧
    s.gpr .ecx = BitVec.ofNat 32 (min (4 * g + k') (p.len - 1))
  refine Piece.seq (B := B₁) ?_ (Piece.seq (B := B₂) ?_ ?_)
  · refine pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, hg', hv⟩ => ?_) (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact xg_ebx hpb hb hb') (gc1_taint p k')
    have h := h₀.base
    refine wp_ldm rfl (by rw [addr_ebx h hb (by lo)]; exact inS' h hb (by lo))
      fun s₁ u₁ => wp_addi fun s₂ u₂ => wp_cmpi fun s₃ u₃ c₃ _ => WP.block_nil ?_
    have e₂ : s₂.gpr .ecx = BitVec.ofNat 32 (4 * g + k') := by
      have hv0 := hg'.2.2.1; rw [V1] at hv0
      rw [u₂.gpr, u₁.gpr, addr_ebx h hb (by lo), hv0, BitVec.ofNat_add_ofNat]
    refine ⟨⟨hb.regs (by rw [u₃.rd, u₂.rd, u₁.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr]) (by rw [u₃.mem, u₂.mem, u₁.mem])
      (by rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)])
      (by rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)]), by rw [u₃.mem, u₂.mem, u₁.mem]; exact hg',
      by rw [u₃.mem, u₂.mem, u₁.mem]; exact hv⟩, by rw [u₃.gpr, e₂], ?_⟩
    rw [c₃, e₂, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  · refine Piece.ite (fun _ => !decide (4 * g + k' < p.len)) (fun s₀ s _ ⟨_, _, hc⟩ => by
      show s.cf.map (!·) = _; rw [hc]; rfl) (fun _ _ _ _ _ => rfl) ?_ ?_
    · refine pieceSse [] (fun s₀ s _ ⟨⟨hA, _, _⟩, hc⟩ => wp_movi fun s₁ u₁ => WP.block_nil
        ⟨⟨hA.1.regs u₁.rd u₁.wr u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide)),
          by rw [u₁.mem]; exact hA.2.1, by rw [u₁.mem]; exact hA.2.2⟩, by
          rw [u₁.gpr]; simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hc
          congr 1; omega⟩)
        (fun _ _ _ _ _ _ _ _ _ _ hr => nomatch hr) (hc := .block [] 1) (by kernel_rfl)
    · exact Piece.skip fun s₀ s _ ⟨⟨hA, he, _⟩, hc⟩ => ⟨hA, by
        rw [he]; simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at hc
        congr 1; omega⟩
  · refine pieceSse [.ebx, .ecx] (fun s₀ s h₀ ⟨⟨hb, hg', hv⟩, he⟩ => ?_)
      (fun s₀ s₀' s s' _ _ hpb ⟨⟨hb, _⟩, he⟩ ⟨⟨hb', _⟩, he'⟩ r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact xg_ebx hpb hb hb'
        · rw [he, he']) (gc3_taint k')
    have h := h₀.base
    obtain ⟨i, ei⟩ : ∃ i, i = min (4 * g + k') (p.len - 1) := ⟨_, rfl⟩
    have hi : i < p.len := by omega
    rw [← ei] at he
    have hpi := permAt_lt hx s₀ hi
    refine wp_add fun s₁ u₁ _ => ?_
    have e₁ : s₁.gpr .ecx = s₀.gpr .ebx + BitVec.ofNat 32 i := by
      rw [u₁.gpr, he, hb.ebx, BitVec.add_comm]
    have ha₁ : addr (s₁.gpr .ecx) Impl.SlhDsa.X86.Verify.oPerm = at' (scrA s₀) (Impl.SlhDsa.X86.Verify.oPerm + i) := by
      rw [addr_scr h e₁ (by lx), Nat.add_comm]
    have hbyte : s.mem (at' (scrA s₀) (Impl.SlhDsa.X86.Verify.oPerm + i)) = BitVec.ofNat 8 (permAt p s₀ i) :=
      hg'.2.1 i (by rw [permL_length hx]; exact hi)
    refine wp_movzx8 rfl (by rw [ha₁, u₁.rd, u₁.wr]; exact inS' h hb (by lx)) fun s₂ u₂ => ?_
    rw [ha₁, u₁.mem, hbyte, byte32_ofNat (by omega)] at u₂
    have b₂ : Body p stk4 s₀ s₂ := hb.regs (by rw [u₂.rd, u₁.rd]) (by rw [u₂.wr, u₁.wr]) (by rw [u₂.mem, u₁.mem])
      (by rw [u₂.other _ (by decide), u₁.other _ (by decide)]) (by rw [u₂.other _ (by decide), u₁.other _ (by decide)])
    refine wp_stm rfl (by rw [addr_ebx h b₂ (by lo)]; exact inS h b₂ (by lo)) fun s₃ u₃ => WP.block_nil ?_
    rw [addr_ebx h b₂ (by lo), u₂.gpr] at u₃
    have fr : Frame [⟨at' (scrA s₀) (Layout.oVar 1 (4 + k')), 4⟩] s.mem s₃.mem := by
      rw [u₃.mem, u₂.mem, u₁.mem]; exact frame_writeW (w := 32) _ _ _
    have ha := agree_frame1 fr (by lo)
    refine ⟨hb.write (by rw [u₃.rd, u₂.rd, u₁.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr])
        (by rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)])
        (by rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)]) fr fun r hr => by
          rw [List.mem_singleton] at hr; subst hr; exact sub_vars _ (by lo) (by lo),
      hg'.agree hx ha (fun x hx' => ⟨hx'.1, by simp only [GB] at hx'; lo⟩) (fun x h₁ h₂ => ⟨by lo, by lo⟩),
      fun j hj => ?_⟩
    by_cases e : j = k'
    · subst e; rw [V1, u₃.mem, Mem.readW_writeW_self32, grpC, ← ei]
    · rw [V1, ha.word fun i hi => ⟨by lo, by lo⟩]; exact hv j (by omega)

/-! ## A lane's address and signature value: `chainLane` -/

/-- The lanes below `k'` set up. -/
def CBr (p : Params) (s₀ : State) (m : Mem) (g k' : Nat) : Prop :=
  GX p s₀ m g ∧ VC p s₀ m g ∧ ∀ j < k', LaneC p s₀ m j (grpC p s₀ g j) ∧ LaneM p s₀ m j (sigC p s₀ (grpC p s₀ g j))

/-- The lanes below `k'` set up, the least digit of their chains in variable 2. -/
def CB (p : Params) (s₀ : State) (m : Mem) (g k' : Nat) : Prop :=
  CBr p s₀ m g k' ∧ V1 s₀ m 2 = BitVec.ofNat 32 (tminK p s₀ g k')

/-- The bytes `CBr` reads. -/
def CBb (p : Params) (k' x : Nat) : Prop :=
  x < 2536 ∨ (2560 ≤ x ∧ x < 2592) ∨ (3040 ≤ x ∧ x < 3296) ∨ 3808 ≤ x ∨
    (∃ j < k', Layout.laneA j + p.n + 16 ≤ x ∧ x < Layout.laneA j + 2 * p.n + 32)

theorem CBb_lane {p : Params} (hn : p.n ≤ 32) {k' x : Nat} (hk' : k' < 4) (h : CBb p k' x) :
    (x + 1 ≤ Layout.laneA k' + p.n + 16 ∨ Layout.laneA k' + 2 * p.n + 32 ≤ x) ∧ (x + 1 ≤ 2536 ∨ 2560 ≤ x) := by
  rcases h with h | h | h | h | ⟨j, hj, h₁, h₂⟩
  · lo
  · lo
  · lo
  · lo
  · simp only [laneA_eq] at h₁ h₂ ⊢; omega

theorem CBr.agree {p : Params} (hx : XP p) {s₀ : State} {m m' : Mem} {P : Nat → Prop} {g k' : Nat} (hk' : k' ≤ 4)
    (h : CBr p s₀ m g k') (ha : SAgree (scrA s₀) m m' P) (hP : ∀ x, x < 2 ^ 32 → CBb p k' x → P x) :
    CBr p s₀ m' g k' := by
  have hn := hx.n32
  obtain ⟨hg, hv, hl⟩ := h
  refine ⟨hg.agree hx ha (fun x hx' => hP x hx'.1 (by simp only [GB] at hx'; simp only [CBb]; omega))
      (fun x h₁ h₂ => hP x (by omega) (by simp only [CBb]; omega)),
    hv.agree ha fun j hj i hi => hP _ (by lo) (by simp only [CBb]; lo),
    fun j hj => ⟨(hl j hj).1.agree ha fun i hi => hP _ (by lo) (.inr (.inr (.inr (.inr ⟨j, hj, by omega, by omega⟩)))),
      (hl j hj).2.agree ha fun i hi => hP _ (by lo) (.inr (.inr (.inr (.inr ⟨j, hj, by omega, by omega⟩))))⟩⟩

theorem CB.agree {p : Params} (hx : XP p) {s₀ : State} {m m' : Mem} {P : Nat → Prop} {g k' : Nat} (hk' : k' ≤ 4)
    (h : CB p s₀ m g k') (ha : SAgree (scrA s₀) m m' P)
    (hP : ∀ x, x < 2 ^ 32 → (CBb p k' x ∨ (2544 ≤ x ∧ x < 2548)) → P x) : CB p s₀ m' g k' :=
  ⟨h.1.agree hx hk' ha fun x h₁ h₂ => hP x h₁ (.inl h₂),
    by rw [V1, ha.word fun i hi => hP _ (by lo) (.inr ⟨by lo, by lo⟩)]; exact h.2⟩

theorem CBr.next {p : Params} {s₀ : State} {m : Mem} {g k' : Nat} (h : CBr p s₀ m g k')
    (hc : LaneC p s₀ m k' (grpC p s₀ g k')) (hm : LaneM p s₀ m k' (sigC p s₀ (grpC p s₀ g k'))) :
    CBr p s₀ m g (k' + 1) :=
  ⟨h.1, h.2.1, fun j hj => by
    by_cases e : j = k'
    · subst e; exact ⟨hc, hm⟩
    · exact h.2.2 j (by omega)⟩

section CL
variable (p : Params) (k' : Nat)

def clA : List Instr :=
  [.mov .edx (.reg .ecx), .alu .add .edx (.reg .ebx), .movzx8 .edx (Impl.MlKem.X86.at_ .edx Layout.oDigits)] ++
    (setField .ebx (Layout.laneA k' + p.n + 16) 0 ++ (setFieldM .ebx (Layout.laneA k' + p.n + 20) .esp (20 + 4 * 1) ++
      setFieldR .ebx (Layout.laneA k' + p.n + 24) .ecx))

def clC : List Instr :=
  copyWords .ebx (Layout.laneA k' + (p.n + 32)) .esi 0 (p.n / 4) ++
    [.alu .cmp .edx (.mem (Impl.SlhDsa.X86.Verify.xv 2))]

theorem chainLane_eq : Impl.SlhDsa.X86.Verify.chainLane p k' =
    .seq (.block (([.mov .ecx (.mem (Impl.SlhDsa.X86.Verify.xv (4 + k')))] : List Instr) ++
      ((clA p k' ++ Impl.SlhDsa.X86.Verify.chainSig p) ++ clC p k')))
      (.ite .b (.block [.store (Impl.SlhDsa.X86.Verify.xv 2) .edx]) (.block [])) := rfl

theorem clA_eq : clA p k' ++ Impl.SlhDsa.X86.Verify.chainSig p =
    ([.mov .edx (.reg .ecx), .alu .add .edx (.reg .ebx), .movzx8 .edx (Impl.MlKem.X86.at_ .edx Layout.oDigits)] : List Instr) ++
    (setField .ebx (Layout.laneA k' + p.n + 16) 0 ++ (setFieldM .ebx (Layout.laneA k' + p.n + 20) .esp (20 + 4 * 1) ++
      (setFieldR .ebx (Layout.laneA k' + p.n + 24) .ecx ++ (Impl.SlhDsa.X86.Verify.chainSig p ++ [])))) := by
  simp only [clA, List.append_assoc, List.append_nil]

end CL

theorem ldv_taint (i : Nat) :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block [.mov .ecx (.mem (Impl.SlhDsa.X86.Verify.xv i))])
      (.block [] 1)).isSome = true := by
  kernel_rfl

theorem clA_taint (p : Params) (k' : Nat) :
    (VG.X86.sseTaint.check (τr [.ebx, .ecx, .esp]) (.block (clA p k' ++ Impl.SlhDsa.X86.Verify.chainSig p))
      (.block [] 1)).isSome = true := by
  kernel_rfl

theorem copy_esi_ebxX (d₁ d₂ : Nat) :
    VG.X86.sseTaint.checkBlock (τr [.ebx, .esi])
      [.mov .eax (.mem (Impl.MlKem.X86.at_ .esi d₁)), .store (Impl.MlKem.X86.at_ .ebx d₂) .eax] =
      some (τr [.ebx, .esi]) := by
  kernel_rfl

theorem copy_esi_ebxX_x (d₁ d₂ : Nat) :
    VG.X86.sseTaint.checkBlock (τr [.ebx, .esi])
      [.movdquLoad .xmm1 (Impl.MlKem.X86.at_ .esi d₁), .movdquStore (Impl.MlKem.X86.at_ .ebx d₂) .xmm1] =
      some (τr [.ebx, .esi]) := by
  kernel_rfl

theorem cmp2_taint :
    (VG.X86.sseTaint.checkBlock (τr [.ebx, .esi]) [.alu .cmp .edx (.mem (Impl.SlhDsa.X86.Verify.xv 2))]).isSome = true := by
  kernel_rfl

theorem clC_taint (p : Params) (k' : Nat) :
    (VG.X86.sseTaint.check (τr [.ebx, .esi]) (.block (clC p k')) (.block [] 1)).isSome = true := by
  rw [check_block, clC]
  exact (congrArg Option.isSome (checkBlock_copy copy_esi_ebxX copy_esi_ebxX_x _ _ _ _)).trans cmp2_taint

theorem st2_taint :
    (VG.X86.sseTaint.check (τr [.ebx]) (.block [.store (Impl.SlhDsa.X86.Verify.xv 2) .edx])
      (.block [] 1)).isSome = true := by
  kernel_rfl

/-- `clA` and `chainSig`: lane `k'`'s fields; its digit in `edx`, its signature value's address in `esi`. -/
theorem clA_ok {p : Params} {stk4 : Nat} (hx : XP p) {s₀ s : State} (h : Base p stk4 p.xmssSigLen s₀)
    (hb : Body p stk4 s₀ s) {k' c : Nat} (hk' : k' < 4) (hc : c < p.len) (hd : DigOk p s₀ s.mem)
    (he : s.gpr .ecx = BitVec.ofNat 32 c) :
    WP isa (.block (clA p k' ++ Impl.SlhDsa.X86.Verify.chainSig p)) s (fun s' => Body p stk4 s₀ s' ∧
      LaneC p s₀ s'.mem k' c ∧ s'.gpr .ecx = BitVec.ofNat 32 c ∧ s'.gpr .edx = BitVec.ofNat 32 (Dg p s₀ c) ∧
      s'.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (c * p.n) ∧
      SAgree (scrA s₀) s.mem s'.mem (fun x => x < 2 ^ 32 ∧
        (x + 1 ≤ Layout.laneA k' + p.n + 16 ∨ Layout.laneA k' + p.n + 16 + 12 ≤ x))) := by
  have hn := hx.n32; have hl := hx.len67
  have eA := laneA_eq k'
  rw [clA_eq]
  refine digOf_ok hx h hb hc hd he fun s₁ u₁ => ?_
  have b₁ : Body p stk4 s₀ s₁ := hb.regs u₁.rd u₁.wr u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide))
  refine setField_ok (by decide) (a := at' (scrA s₀) (Layout.laneA k' + p.n + 16)) (by decide)
    (addr_ebx h b₁ (by omega)) (inS h b₁ (by omega)) fun s₂ f₂ => ?_
  have b₂ : Body p stk4 s₀ s₂ := b₁.write f₂.rd f₂.wr (f₂.gpr _ (by decide)) (f₂.gpr _ (by decide)) f₂.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ hk' (by omega) (by rw [strideA_eq]; omega)
  refine setFieldM_ok (by decide) (a := at' (scrA s₀) (Layout.laneA k' + p.n + 20))
    (addr_ebx h b₂ (by omega)) (inS h b₂ (by omega)) (by rw [addr_arg b₂]; exact inArg h b₂ (by decide))
    fun s₃ f₃ => ?_
  rw [addr_arg b₂, h.keepArg hn b₂ (by decide)] at f₃
  have b₃ : Body p stk4 s₀ s₃ := b₂.write f₃.rd f₃.wr (f₃.gpr _ (by decide)) (f₃.gpr _ (by decide)) f₃.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ hk' (by omega) (by rw [strideA_eq]; omega)
  have ec₃ : s₃.gpr .ecx = BitVec.ofNat 32 c := by
    rw [f₃.gpr _ (by decide), f₂.gpr _ (by decide), u₁.other _ (by decide), he]
  refine setFieldR_ok (r := .ecx) (by decide) (a := at' (scrA s₀) (Layout.laneA k' + p.n + 24))
    (addr_ebx h b₃ (by omega)) (inS h b₃ (by omega)) fun s₄ f₄ => ?_
  rw [ec₃, toNat_ofNat_lt (by omega)] at f₄
  have b₄ : Body p stk4 s₀ s₄ := b₃.write f₄.rd f₄.wr (f₄.gpr _ (by decide)) (f₄.gpr _ (by decide)) f₄.frame
    fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_laneA _ hk' (by omega) (by rw [strideA_eq]; omega)
  refine chainSig_ok hx h b₄ (c := c) (by rw [f₄.gpr _ (by decide), ec₃]) fun s₅ u₅ => WP.block_nil ?_
  have b₅ : Body p stk4 s₀ s₅ := b₄.regs u₅.rd u₅.wr u₅.mem (u₅.other _ (by decide)) (u₅.other _ (by decide))
  have a₃ := agree_frame1 f₃.frame (by omega)
  have a₄ := agree_frame1 f₄.frame (by omega)
  have fr : Frame [⟨at' (scrA s₀) (Layout.laneA k' + p.n + 16), 12⟩] s.mem s₅.mem := by
    rw [u₅.mem, ← u₁.mem]
    exact ((frame_cover f₂.frame (Nat.le_refl _) (by omega)).trans
      (frame_cover f₃.frame (by omega) (by omega))).trans (frame_cover f₄.frame (by omega) (by omega))
  refine ⟨b₅, ?_, by rw [u₅.other _ (by decide), f₄.gpr _ (by decide), ec₃],
    by rw [u₅.other _ (by decide), f₄.gpr _ (by decide), f₃.gpr _ (by decide), f₂.gpr _ (by decide), u₁.gpr],
    u₅.gpr, agree_frame1 fr (by omega)⟩
  rw [LaneC, show (12 : Nat) = 4 + (4 + 4) from rfl, bytesAt_add, bytesAt_add]
  simp only [at', ofNat_add']
  rw [show Layout.laneA k' + p.n + 16 + 4 = Layout.laneA k' + p.n + 20 by omega,
    show Layout.laneA k' + p.n + 20 + 4 = Layout.laneA k' + p.n + 24 by omega, u₅.mem]
  have g₁ := ((a₃.trans a₄).bytes (o := Layout.laneA k' + p.n + 16) (l := 4) fun i hi => by omega)
  have g₂ := (a₄.bytes (o := Layout.laneA k' + p.n + 20) (l := 4) fun i hi => by omega)
  simp only [at'] at g₁ g₂
  rw [g₁, g₂, f₂.bytes, f₃.bytes, f₄.bytes]
  simp only [List.append_assoc, idxN]

theorem chainLane_piece {p : Params} {stk4 : Nat} (hx : XP p) (g k' : Nat) (hk' : k' < 4) :
    Piece (XPre p stk4) (XPub p stk4) (fun s₀ s => Body p stk4 s₀ s ∧ CB p s₀ s.mem g k')
      (fun s₀ s => Body p stk4 s₀ s ∧ CB p s₀ s.mem g (k' + 1)) (Impl.SlhDsa.X86.Verify.chainLane p k') := by
  have hn := hx.n32; have hl := hx.len67
  have eA := laneA_eq k'
  rw [chainLane_eq]
  refine Piece.seq (B := fun s₀ s => Body p stk4 s₀ s ∧ CB p s₀ s.mem g k' ∧
      LaneC p s₀ s.mem k' (grpC p s₀ g k') ∧ LaneM p s₀ s.mem k' (sigC p s₀ (grpC p s₀ g k')) ∧
      s.gpr .edx = BitVec.ofNat 32 (Dg p s₀ (grpC p s₀ g k')) ∧
      s.cf = some (decide (Dg p s₀ (grpC p s₀ g k') < tminK p s₀ g k'))) (Piece.blockApp ?_) ?_
  · refine Piece.seq (B := fun s₀ s => Body p stk4 s₀ s ∧ CB p s₀ s.mem g k' ∧
      s.gpr .ecx = BitVec.ofNat 32 (grpC p s₀ g k')) ?_ (Piece.blockApp ?_)
    · refine pieceSse [.ebx] (fun s₀ s h₀ ⟨hb, hc⟩ => ?_) (fun s₀ s₀' s s' _ _ hpb ⟨hb, _⟩ ⟨hb', _⟩ r hr => by
        rw [List.mem_singleton] at hr; subst hr; exact xg_ebx hpb hb hb') (ldv_taint (4 + k'))
      have h := h₀.base
      refine wp_ldm rfl (by rw [addr_ebx h hb (by lo)]; exact inS' h hb (by lo)) fun s₁ u₁ => WP.block_nil
        ⟨hb.regs u₁.rd u₁.wr u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide)), by rw [u₁.mem]; exact hc, ?_⟩
      rw [u₁.gpr, addr_ebx h hb (by lo)]; exact hc.1.2.1 k' hk'
    refine Piece.seq (B := fun s₀ s => Body p stk4 s₀ s ∧ CB p s₀ s.mem g k' ∧
        LaneC p s₀ s.mem k' (grpC p s₀ g k') ∧ s.gpr .edx = BitVec.ofNat 32 (Dg p s₀ (grpC p s₀ g k')) ∧
        s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (grpC p s₀ g k' * p.n)) ?_ ?_
    · refine pieceSse [.ebx, .ecx, .esp] (fun s₀ s h₀ ⟨hb, hc, he⟩ => ?_)
        (fun s₀ s₀' s s' _ _ hpb ⟨hb, _, he⟩ ⟨hb', _, he'⟩ r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact xg_ebx hpb hb hb'
          · rw [he, he', grpC_pub hpb]
          · exact xg_esp hpb hb hb') (clA_taint p k')
      refine (clA_ok hx h₀.base hb hk' (grpC_lt hx s₀ g k') hc.1.1.1 he).mono
        fun s' ⟨hb', lc, _, hd, hs, ha⟩ => ⟨hb', hc.agree hx (by omega) ha fun x h₁ h₂ => ⟨h₁, ?_⟩, lc, hd, hs⟩
      rcases h₂ with h₂ | h₂
      · have := CBb_lane hn hk' h₂; omega
      · lo
    · refine pieceSse [.ebx, .esi] (fun s₀ s h₀ ⟨hb, hc, lc, hd, hs⟩ => ?_)
        (fun s₀ s₀' s s' _ _ hpb ⟨hb, _, _, _, hs⟩ ⟨hb', _, _, _, hs'⟩ r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact xg_ebx hpb hb hb'
          · rw [hs, hs', grpC_pub hpb, hpb.2.2.1]) (clC_taint p k')
      have h := h₀.base
      refine WP.block_append (WP.mono (laneSig_ok hx h hb hk' (grpC_lt hx s₀ g k') hs)
        fun s₁ ⟨b₁, g₁, lm, ha⟩ => ?_)
      refine wp_cmpm rfl (by rw [addr_ebx h b₁ (by lo)]; exact inS' h b₁ (by lo)) fun s₂ u₂ c₂ _ => WP.block_nil ?_
      have hc₁ := hc.agree hx (by omega) ha fun x h₁ h₂ => ⟨h₁, by
        rcases h₂ with h₂ | h₂
        · have := CBb_lane hn hk' h₂; omega
        · lo⟩
      refine ⟨b₁.regs u₂.rd u₂.wr u₂.mem (by rw [u₂.gpr]) (by rw [u₂.gpr]), by rw [u₂.mem]; exact hc₁,
        by rw [u₂.mem]; exact lc.agree ha fun i hi => ⟨by lo, by lo⟩, by rw [u₂.mem]; exact lm,
        by rw [u₂.gpr, g₁ _ (by decide), hd], ?_⟩
      rw [c₂, g₁ _ (by decide), hd, addr_ebx h b₁ (by lo)]
      have h2 := hc₁.2; rw [V1] at h2
      rw [h2, toNat_ofNat_lt (by have := Dg_lt hx s₀ (grpC p s₀ g k'); omega),
        toNat_ofNat_lt (by have := tminK_le p s₀ g k'; omega)]
  · refine Piece.ite (fun s₀ => decide (Dg p s₀ (grpC p s₀ g k') < tminK p s₀ g k'))
      (fun s₀ s _ ⟨_, _, _, _, _, hc⟩ => hc) (fun _ _ _ _ hpb => by rw [Dg_pub hpb, grpC_pub hpb, tminK_pub hpb])
      ?_ ?_
    · refine pieceSse [.ebx] (fun s₀ s h₀ ⟨⟨hb, hc, lc, lm, hd, _⟩, hlt⟩ => ?_)
        (fun s₀ s₀' s s' _ _ hpb ⟨⟨hb, _⟩, _⟩ ⟨⟨hb', _⟩, _⟩ r hr => by
          rw [List.mem_singleton] at hr; subst hr; exact xg_ebx hpb hb hb') st2_taint
      have h := h₀.base
      refine wp_stm rfl (by rw [addr_ebx h hb (by lo)]; exact inS h hb (by lo)) fun s₁ u₁ => WP.block_nil ?_
      rw [addr_ebx h hb (by lo), hd] at u₁
      have fr : Frame [⟨at' (scrA s₀) (Layout.oVar 1 2), 4⟩] s.mem s₁.mem := by
        rw [u₁.mem]; exact frame_writeW (w := 32) _ _ _
      have ha := agree_frame1 fr (by lo)
      refine ⟨hb.write u₁.rd u₁.wr (by rw [u₁.gpr]) (by rw [u₁.gpr]) fr fun r hr => by
          rw [List.mem_singleton] at hr; subst hr; exact sub_vars _ (by lo) (by lo),
        (hc.1.agree hx (by omega) ha fun x h₁ h₂ => ⟨h₁, by have := CBb_lane hn hk' h₂; lo⟩).next
          (lc.agree ha fun i hi => ⟨by lo, by lo⟩) (lm.agree ha fun i hi => ⟨by lo, by lo⟩), ?_⟩
      rw [V1, u₁.mem, Mem.readW_writeW_self32, tminK_succ, Nat.min_eq_right (Nat.le_of_lt (of_decide_eq_true hlt))]
    · exact Piece.skip fun s₀ s _ ⟨⟨hb, hc, lc, lm, _, _⟩, hlt⟩ => ⟨hb, hc.1.next lc lm, by
        rw [hc.2, tminK_succ, Nat.min_eq_left (Nat.le_of_not_lt (of_decide_eq_false hlt))]⟩

end VG.Proof.SlhDsa.X86.VerifyPk
