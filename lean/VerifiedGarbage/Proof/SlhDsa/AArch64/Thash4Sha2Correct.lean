module

-- separate module: thash4's correctness, built beside the literals of its code (`Thash4Sha2Lit`) that its constant-time checks evaluate

public import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Sha2Build
public import VerifiedGarbage.Proof.Sha256.AArch64.Variant
public import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA on AArch64: SHA2's `thash4`, correctness

`Thash4Sha2.thash4 C.name C.code`, over any SHA-256 compression function `C`
(`Proof/Variants/Sha256Compress/AArch64.lean`), from a state satisfying
`Thash4Pre sha2Fam 16` ends with each output `sha2Th` of its message with
the key lane 0's first 16 bytes, the calling convention's registers kept, and
memory changed only in the outputs and `work`'s first `936` bytes
(`correct`). The proof follows the code: the prologue (`pro_ok`), a call of
the compression function (`call_ok`, from its contract), the padding, each
lane (`lane_ok`), and the epilogue.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Thash4Sha2

open VG VG.AArch64
open VG.Impl.SlhDsa.AArch64.Thash4Sha2
open VG.Proof.SlhDsa.Thash4Sha2
open VG.Proof.Sha3.AArch64 (Upd Mupd WP.cons wp_addImm wp_subImm wp_movz wp_add wp_lsr wp_ldr wp_str wp_ldrb
  wp_strb wp_nil eval_nonzero)
open VG.Proof.SlhDsa.AArch64 (sha2Fam Thash4Pre thash4Changes msg outAt workLen workUsed t4Stack key)
open VG.Proof.Sha256 (md)

variable {σ : State}

/-! ## A call of the compression function -/

theorem ce_gpr {s : State} (rd wr : List Region) {r : Reg} (h : r ∉ linkRegs) :
    (s.callEntry.withRegions rd wr).gpr r = s.gpr r := by
  rw [State.withRegions_gpr]; exact State.callEntry_gpr _ h

/-- The scratch space's offset. -/
theorem oScr_eq : oScr = 768 := rfl

/-- A call of the compression function on the hash value at `work[st]` and
the `n` blocks at `work[buf]`, with its scratch space at `work[SCR]`. -/
theorem call_ok (C : Proof.Sha256.AArch64.Compress) (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hb : Base σ s)
    {st buf n : Nat} (hst : st + 32 ≤ 768) (hbuf : buf + 64 * n ≤ 768) (hsep : st + 32 ≤ buf ∨ buf + 64 * n ≤ st)
    (h0 : s.gpr .x0 = W σ + BitVec.ofNat 64 st) (h1 : s.gpr .x1 = W σ + BitVec.ofNat 64 buf)
    (h2 : s.gpr .x2 = BitVec.ofNat 64 n) (h3 : s.gpr .x3 = W σ + BitVec.ofNat 64 oScr) :
    WP isa (.call C.name C.code) s fun t => Base σ t ∧ (∀ r ∈ preserved, r ≠ .x30 → t.gpr r = s.gpr r) ∧
      md.stateAt t.mem (W σ + BitVec.ofNat 64 st) =
        md.compressBlocks (md.stateAt s.mem (W σ + BitVec.ofNat 64 st)) s.mem (W σ + BitVec.ofNat 64 buf) n ∧
      Frame [⟨W σ + BitVec.ofNat 64 st, 32⟩, ⟨W σ + BitVec.ofNat 64 oScr, 112⟩] s.mem t.mem := by
  have hW := (dims hp).work_fit
  have hl : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  have hw : (⟨W σ, workLen⟩ : Region) ∈ s.wr := by rw [hb.wr, hp.wr]; simp
  let rd : List Region := [⟨W σ + BitVec.ofNat 64 buf, 64 * n⟩]
  let wr : List Region := [⟨W σ + BitVec.ofNat 64 st, 32⟩, ⟨W σ + BitVec.ofNat 64 oScr, 112⟩]
  have hpre : Proof.Sha256.compressAArch64.pre (s.callEntry.withRegions rd wr) := by
    simp only [Proof.Sha256.compressAArch64, ce_gpr rd wr (show Reg.x0 ∉ linkRegs by decide),
      ce_gpr rd wr (show Reg.x1 ∉ linkRegs by decide), ce_gpr rd wr (show Reg.x2 ∉ linkRegs by decide),
      ce_gpr rd wr (show Reg.x3 ∉ linkRegs by decide), h0, h1, h2, h3, hl, State.withRegions_rd, State.withRegions_wr]
    refine ⟨rfl, rfl, Offset.disjoint _ (by rw [oScr_eq]; omega) (by omega) (by rw [oScr_eq]; omega),
      Offset.disjoint _ (by omega) (by omega) (by omega), Offset.disjoint _ (by rw [oScr_eq]; omega) (by omega)
        (by rw [oScr_eq]; omega)⟩
  have hcov : ∀ r ∈ rd ++ wr, ∃ r' ∈ s.wr, ∃ off, r.base = r'.base + BitVec.ofNat 64 off ∧ off + r.len ≤ r'.len := by
    intro r hr
    simp only [rd, wr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, hw, buf, rfl, by simp only [workLen]; omega⟩
    · exact ⟨_, hw, st, rfl, by simp only [workLen]; omega⟩
    · exact ⟨_, hw, oScr, rfl, by simp only [workLen, oScr_eq]; omega⟩
  refine WP.callV C.verified.1 hpre (Covers.of_sub fun r hr => by
      obtain ⟨r', hr', off, e, h⟩ := hcov r hr; exact ⟨r', List.mem_append_right _ hr', off, e, h⟩)
    (Covers.of_sub fun r hr => hcov r (List.mem_append_right _ hr))
    (fun t hrd hwr hsp hf hcs _ hv hpost => ?_) C.noFrames
  have hpost' : md.stateAt t.mem (W σ + BitVec.ofNat 64 st) =
      md.compressBlocks (md.stateAt s.mem (W σ + BitVec.ofNat 64 st)) s.mem (W σ + BitVec.ofNat 64 buf) n := by
    have h := hpost
    simp only [Proof.Sha256.compressAArch64, ce_gpr rd wr (show Reg.x0 ∉ linkRegs by decide),
      ce_gpr rd wr (show Reg.x1 ∉ linkRegs by decide), ce_gpr rd wr (show Reg.x2 ∉ linkRegs by decide), h0, h1, h2,
      hl, State.withRegions_mem, State.callEntry_mem] at h
    exact h
  have hx : ∀ g ∈ preserved, g ≠ .x30 → t.gpr g = s.gpr g := hcs
  refine ⟨⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.sp], by rw [hx _ (by decide) (by decide), hb.x19],
    by rw [hx _ (by decide) (by decide), hb.x21], by rw [hx _ (by decide) (by decide), hb.x22],
    by rw [hx _ (by decide) (by decide), hb.x23],
    fun r hr => by rw [hx r (by revert r; decide) (by revert r; decide), hb.others r hr],
    fun r hr => by rw [hv r hr, hb.vec r hr], fun i hi => ?_, ?_⟩, hx, hpost', hf⟩
  · rw [← hb.saved i hi]
    have o : oSave = 880 := rfl
    refine Mem.readW_congr fun j hj => hf _ fun r hr hc => ?_
    simp only [wr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [add_ofNat] at hc
    rcases hr with rfl | rfl
    · exact not_contains_off (W σ) (a := st) (n := 32) (q := oSave + 8 * i + j) (by omega) (by omega) (by omega)
        (by omega) hc
    · exact not_contains_off (W σ) (a := oScr) (n := 112) (q := oSave + 8 * i + j) (by rw [oScr_eq]; omega)
        (by rw [oScr_eq]; omega) (by omega) (by rw [oScr_eq]; omega) hc
  · refine hb.frame.trans (frame_changes (hf.sub fun r hr => ⟨⟨W σ, 936⟩, List.mem_singleton_self _, ?_⟩))
    simp only [wr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.sub_base _ (by omega)
    · exact Offset.sub_base _ (by rw [oScr_eq]; omega)

/-! ## What memory keeps -/

theorem nc_lane_work (hp : Thash4Pre sha2Fam 16 σ) {k j : Nat} (hk : k < 4) (hj : j < str σ) {a n : Nat}
    (h : a + n ≤ workLen) : ¬ (⟨W σ + BitVec.ofNat 64 a, n⟩ : Region).Contains (laneP σ k + BitVec.ofNat 64 j) 1 := by
  have hd := dims hp
  have hl := hd.lanes_fit
  have h2 := kstr_le (σ := σ) hk
  intro hc
  have hin : (lanesR σ).Contains (laneP σ k + BitVec.ofNat 64 j) 1 := by
    rw [laneP_off]; exact Offset.contains_base _ (by omega) (by omega)
  exact hp.lanes_work _ hin (Offset.sub_base _ (k := workLen) h _ hc)

theorem nc_lane_out (hp : Thash4Pre sha2Fam 16 σ) {k k' j : Nat} (hk : k < 4) (hk' : k' < 4) (hne : k' ≠ k)
    (hj : j < str σ) : ¬ (⟨laneP σ k' + BitVec.ofNat 64 48, 16⟩ : Region).Contains (laneP σ k + BitVec.ofNat 64 j) 1 := by
  have hd := dims hp
  have hl := hd.lanes_fit
  have hs := hd.str_lo
  have h2 := kstr_le (σ := σ) hk
  have h2' := kstr_le (σ := σ) hk'
  rw [laneP_off, laneP_off]
  refine not_contains_off _ ?_ (by omega) (by omega) (by omega)
  rcases Nat.lt_or_gt_of_ne hne with c | c
  · have := Nat.mul_le_mul_right (str σ) (show k' + 1 ≤ k by omega); rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right (str σ) (show k + 1 ≤ k' by omega); rw [Nat.succ_mul] at this; omega

theorem nc_work_out (hp : Thash4Pre sha2Fam 16 σ) {k q : Nat} (hk : k < 4) (hq : q < workLen) :
    ¬ (⟨laneP σ k + BitVec.ofNat 64 48, 16⟩ : Region).Contains (W σ + BitVec.ofNat 64 q) 1 := by
  have hd := dims hp
  have hl := hd.lanes_fit
  have hW := hd.work_fit
  have hs := hd.str_lo
  have h2 := kstr_le (σ := σ) hk
  intro hc
  rw [laneP_off] at hc
  exact hp.lanes_work _ ((Offset.sub_base (σ.gpr .x0) (d := k * str σ + 48) (n := 16) (k := 4 * str σ) (by omega)) _ hc)
    (Offset.contains_base _ (by omega) (by omega))

theorem nc_work_work (hp : Thash4Pre sha2Fam 16 σ) {a n q : Nat} (h : q < a ∨ a + n ≤ q) (ha : a + n ≤ workLen)
    (hq : q < workLen) : ¬ (⟨W σ + BitVec.ofNat 64 a, n⟩ : Region).Contains (W σ + BitVec.ofNat 64 q) 1 := by
  have hW := (dims hp).work_fit
  simp only [workLen] at ha hq
  exact not_contains_off _ h (by omega) (by omega) (by omega)

/-! ## A lane -/

/-- The output of a lane's message `X` from the hash value `h` after the key's block. -/
def thV (h : Spec.Sha256.HashValue) (X : List Byte) : List Byte :=
  (md.digest (md.compressList h (tail X) (nbOf X.length))).take 16

/-- What holds before lane `k`. -/
structure LInv (σ : State) (k : Nat) (s : State) : Prop where
  base : Base σ s
  x20 : s.gpr .x20 = laneP σ k
  mid : Cont s.mem (W σ + BitVec.ofNat 64 oMid) (hvB (tabHV σ)) 32
  pad : PadOk σ s.mem
  lanes : ∀ k', k ≤ k' → k' < 4 → ∀ j < str σ,
    s.mem (laneP σ k' + BitVec.ofNat 64 j) = σ.mem (laneP σ k' + BitVec.ofNat 64 j)
  done : ∀ k' < k, Spec.Sha3.bytesAt s.mem (outAt σ k') 16 = thV (tabHV σ) (msg σ k')

theorem key_length : (key σ 16).length = 16 := by simp [key, Spec.Sha3.bytesAt]

/-- The blocks hold `tail X` of message `k`, from the bytes the lane stored
and the padding. -/
theorem blocks_tail (hp : Thash4Pre sha2Fam 16 σ) {m : Mem} {k : Nat}
    (hc : Cont m (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) (len σ - 26)) (hpad : PadOk σ m) :
    md.compressBlocks (tabHV σ) m (W σ + BitVec.ofNat 64 oBuf) (nb σ) = md.compressList (tabHV σ) (tail (msg σ k)) (nb σ) := by
  have hd := dims hp
  have hX := length_msg (σ := σ) k
  have hl0 := hd.len_lo
  refine md.compressBlocks_eq fun j hj => ?_
  rw [tail_getD (by rw [hX]; omega) (by rw [hX]; exact hj)]
  by_cases c : j < len σ - 26
  · exact hc j c
  · rw [tb_padB hX (by omega) (by omega), ← hpad j (by omega) hj, add_ofNat]

theorem lane_ok (C : Proof.Sha256.AArch64.Compress) (hp : Thash4Pre sha2Fam 16 σ) {k : Nat} (hk4 : k < 4) {s : State}
    (h : LInv σ k s) : WP isa (lane C.name C.code) s (fun t => LInv σ (k + 1) t ∧ t.gpr .x24 = s.gpr .x24) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hn := hd.nb_hi
  have hl0 := hd.len_lo
  have hl1 := hd.len_hi
  have hls := hd.len_str
  have hs := hd.str_lo
  have hX := length_msg (σ := σ) k
  have o₁ : oSt = 704 := rfl
  have o₂ : oMid = 736 := rfl
  have o₃ : oBuf = 0 := rfl
  unfold lane laneHead
  -- the hash value after the key's block, and `ADRSᶜ`
  refine WP.seq (WP.block_append (WP.mono (midCopy_ok hp h.base h.mid 2 (Nat.le_refl _)) fun t₁ ⟨k₁, c₁, f₁⟩ => ?_))
  have hl₁ : ∀ j < len σ, t₁.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j) :=
    fun j hj => by rw [k₁.lane hp hk4 (by omega), h.lanes k (Nat.le_refl _) hk4 j (by omega)]
  refine WP.mono (adrsC_ok hp k₁.base hk4 (by rw [k₁.x20, h.x20]) hl₁) fun t₂ ⟨k₂, c₂, f₂⟩ => ?_
  have hl₂ : ∀ j < len σ, t₂.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j) :=
    fun j hj => by rw [k₂.lane hp hk4 (by omega), hl₁ j hj]
  -- `M`
  refine WP.seq (WP.mono (msgCopy_ok hp k₂.base hk4 (by rw [k₂.x20, k₁.x20, h.x20]) hl₂ c₂) fun t₃ ⟨k₃, c₃, f₃⟩ => ?_)
  have F₃ : Frame [⟨W σ + BitVec.ofNat 64 oSt, 32⟩, ⟨W σ + BitVec.ofNat 64 oBuf, len σ - 26⟩] s.mem t₃.mem := by
    have e₁ := f₁.sub (rs' := [⟨W σ + BitVec.ofNat 64 oSt, 32⟩, ⟨W σ + BitVec.ofNat 64 oBuf, len σ - 26⟩]) fun r hr =>
      ⟨r, by simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self .., fun _ h => h⟩
    have e₂ := f₂.sub (rs' := [⟨W σ + BitVec.ofNat 64 oSt, 32⟩, ⟨W σ + BitVec.ofNat 64 oBuf, len σ - 26⟩]) fun r hr =>
      ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by
        simp only [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by omega)⟩
    have e₃ := f₃.sub (rs' := [⟨W σ + BitVec.ofNat 64 oSt, 32⟩, ⟨W σ + BitVec.ofNat 64 oBuf, len σ - 26⟩]) fun r hr =>
      ⟨r, by simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_of_mem _ (List.mem_cons_self ..),
        fun _ h => h⟩
    exact e₁.trans (e₂.trans e₃)
  have nc₃ : ∀ q, (oSt + 32 ≤ q ∨ q < oSt) → len σ - 26 ≤ q → q < workLen →
      t₃.mem (W σ + BitVec.ofNat 64 q) = s.mem (W σ + BitVec.ofNat 64 q) := fun q a b c => F₃ _ fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact nc_work_work hp (by omega) (by simp only [workLen]; omega) c
    · exact nc_work_work hp (by omega) (by simp only [workLen]; omega) c
  have cst₃ : Cont t₃.mem (W σ + BitVec.ofNat 64 oSt) (hvB (tabHV σ)) 32 := fun j hj => by
    rw [← c₁ j hj, add_ofNat, f₃ _ (fun r hr => ?_), f₂ _ (fun r hr => ?_)]
    all_goals
      simp only [List.mem_singleton] at hr; subst hr
      exact nc_work_work hp (q := oSt + j) (by omega) (by simp only [workLen]; omega) (by simp only [workLen]; omega)
  have pad₃ : PadOk σ t₃.mem := fun j h₁ h₂ => by
    rw [nc₃ (oBuf + j) (by omega) (by omega) (by simp only [workLen]; omega)]; exact h.pad j h₁ h₂
  -- the compression
  unfold compressAt
  refine WP.seq (WP.seq (wp_addImm (by decide) fun t₄ u₄ => wp_addImm (by decide) fun t₅ u₅ => wp_mov' fun t₆ u₆ =>
    wp_addImm (by decide) fun t₇ u₇ => WP.block_nil ?_))
  have b₇ := (((k₃.base.upd u₄ (by decide)).upd u₅ (by decide)).upd u₆ (by decide)).upd u₇ (by decide)
  have hm₇ : t₇.mem = t₃.mem := by rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem]
  have h19₃ := k₃.base.x19
  refine WP.mono (call_ok C hp b₇ (st := oSt) (buf := oBuf) (n := nb σ) (by decide) (by omega) (by omega)
    (by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, h19₃])
    (by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), h19₃])
    (by rw [u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), k₃.base.x23])
    (by rw [u₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), h19₃]))
    fun t₈ ⟨b₈, g₈, e₈, f₈⟩ => ?_
  have hst₈ : md.stateAt t₈.mem (W σ + BitVec.ofNat 64 oSt) = md.compressList (tabHV σ) (tail (msg σ k)) (nb σ) := by
    rw [e₈, hm₇, show md.stateAt t₃.mem (W σ + BitVec.ofNat 64 oSt) = tabHV σ from stateAt_of_cont cst₃]
    exact blocks_tail hp c₃ pad₃
  have x20₈ : t₈.gpr .x20 = laneP σ k := by
    rw [g₈ _ (by decide) (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), k₃.x20, k₂.x20, k₁.x20, h.x20]
  -- the output
  rw [show (out : List Instr) = (List.range 4).flatMap (fun i => [.ldr .w .x9 .x19 (oSt + 4 * i), .rev32 .x9 .x9,
    .str .w .x9 .x20 (48 + 4 * i)]) ++ [.add .x .x20 .x20 .x21] from rfl]
  refine WP.block_append (WP.mono (out_ok hp hk4 x20₈ b₈.x19 b₈.wr b₈.rd 4 (Nat.le_refl _))
    fun t₉ ⟨g₉, r₉, w₉, sp₉, v₉, c₉, f₉⟩ => wp_add fun t₁₀ u₁₀ => WP.block_nil ?_)
  have o₄ : oSave = 880 := rfl
  have o₅ : oScr = 768 := rfl
  -- memory from `s` to `t₉`, away from the lane's output and its blocks
  have w₉' : ∀ q, (oSt + 32 ≤ q ∨ q < oSt) → len σ - 26 ≤ q → (q < oScr ∨ oScr + 112 ≤ q) → q < workLen →
      t₉.mem (W σ + BitVec.ofNat 64 q) = s.mem (W σ + BitVec.ofNat 64 q) := fun q a b c d => by
    rw [f₉ _ fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact nc_work_out hp hk4 d,
      f₈ _ fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact nc_work_work hp (by omega) (by simp only [workLen]; omega) d
        · exact nc_work_work hp (by omega) (by simp only [workLen]; omega) d, hm₇, nc₃ q a b d]
  have l₉ : ∀ k', k' < 4 → k' ≠ k → ∀ j < str σ,
      t₉.mem (laneP σ k' + BitVec.ofNat 64 j) = s.mem (laneP σ k' + BitVec.ofNat 64 j) := fun k' hk' hne j hj => by
    rw [f₉ _ fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact nc_lane_out hp hk' hk4 (Ne.symm hne) hj,
      f₈ _ fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact nc_lane_work hp hk' hj (by simp only [workLen]; omega)
        · exact nc_lane_work hp hk' hj (by simp only [workLen]; omega), hm₇,
      F₃ _ fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact nc_lane_work hp hk' hj (by simp only [workLen]; omega)
        · exact nc_lane_work hp hk' hj (by simp only [workLen]; omega)]
  have b₉ : Base σ t₉ := by
    refine ⟨by rw [r₉, b₈.rd], by rw [w₉, b₈.wr], by rw [sp₉, b₈.sp], by rw [g₉ _ (by decide), b₈.x19],
      by rw [g₉ _ (by decide), b₈.x21], by rw [g₉ _ (by decide), b₈.x22], by rw [g₉ _ (by decide), b₈.x23],
      fun r hr => by rw [g₉ r (by revert r; decide), b₈.others r hr], fun r hr => by rw [v₉, b₈.vec r hr],
      fun i hi => ?_, b₈.frame.trans (f₉.sub fun r hr => ⟨r, ?_, fun _ h => h⟩)⟩
    · rw [← b₈.saved i hi]
      refine Mem.readW_congr fun j hj => f₉ _ fun r hr => ?_
      simp only [List.mem_singleton] at hr; subst hr
      rw [add_ofNat (W σ) (oSave + 8 * i) j]; exact nc_work_out hp hk4 (by simp only [workLen]; omega)
    · simp only [List.mem_singleton] at hr; subst hr
      simp only [thash4Changes, List.mem_append, List.mem_map, List.mem_range]
      exact .inl ⟨k, hk4, by rw [outAt_eq hp]⟩
  refine ⟨?_, by rw [u₁₀.other _ (by decide), g₉ _ (by decide), g₈ _ (by decide) (by decide),
    u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
    k₃.x24, k₂.x24, k₁.x24]⟩
  refine ⟨b₉.upd u₁₀ (by decide), ?_, fun j hj => ?_, fun j h₁ h₂ => ?_, fun k' hk' hk'4 j hj => ?_, fun k' hk' => ?_⟩
  · rw [u₁₀.gpr, g₉ _ (by decide), g₉ _ (by decide), x20₈, b₈.x21, laneP_succ]
  · rw [u₁₀.mem, add_ofNat (W σ) oMid j, w₉' (oMid + j) (by omega) (by omega) (by omega) (by simp only [workLen]; omega),
      ← add_ofNat]
    exact h.mid j hj
  · rw [u₁₀.mem, w₉' (oBuf + j) (by omega) (by omega) (by omega) (by simp only [workLen]; omega)]
    exact h.pad j h₁ h₂
  · rw [u₁₀.mem, l₉ k' hk'4 (by omega) j hj]
    exact h.lanes k' (by omega) hk'4 j hj
  · rw [u₁₀.mem]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
    · rw [← h.done k' hk']
      simp only [Spec.Sha3.bytesAt, outAt_eq hp]
      refine List.map_congr_left fun j hj => ?_
      have hj := List.mem_range.mp hj
      rw [add_ofNat (laneP σ k') 48 j]
      exact l₉ k' (by omega) (by omega) (48 + j) (by omega)
    · have e : Spec.Sha3.bytesAt t₉.mem (outAt σ k') 16 = (List.range 16).map (outByte t₈.mem (W σ + BitVec.ofNat 64 oSt)) := by
        simp only [Spec.Sha3.bytesAt, outAt_eq hp]
        exact List.map_congr_left fun j hj => c₉ j (List.mem_range.mp hj)
      rw [e, ← digest_take16, hst₈, thV, hX]

/-! ## The prologue and the padding -/

/-- The hash value after the key's block copied, and the padding: the
invariant before lane 0. -/
theorem start_ok (hp : Thash4Pre sha2Fam 16 σ) {X : Prog isa}
    {Q : State → Prop} (kk : ∀ t, LInv σ 0 t → WP isa X t Q) :
    WP isa (.seq (.block (save ++ args ++ midCopy)) (.seq padding X)) σ Q := by
  have hd := dims hp
  have hW := hd.work_fit
  have o₂ : oMid = 736 := rfl
  have o₃ : oBuf = 0 := rfl
  refine WP.seq (WP.mono (pro_ok hp) fun t₀ hP => ?_)
  refine WP.seq (WP.mono (padding_ok hp hP.base) fun t₆ ⟨b₆, x20₆, pad₆, f₆⟩ => kk t₆ ?_)
  have F : Frame [⟨W σ, 936⟩] σ.mem t₆.mem :=
    hP.frame.trans (f₆.sub fun r hr => ⟨⟨W σ, 936⟩, List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub_base _ (by omega)⟩)
  refine ⟨b₆, ?_, fun j hj => ?_, pad₆, fun k' _ hk' j hj => lane_work hp F hk' hj, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rw [x20₆, hP.x20]
  · rw [f₆ _ fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [add_ofNat (W σ) oMid j]
      exact nc_work_work hp (by omega) (by simp only [workLen]; omega) (by simp only [workLen]; omega)]
    exact hP.mid j hj

/-! ## `thash4` -/

theorem restore_eq : restore = [.ldr .x .x20 .x19 (oSave + 8 * 1), .ldr .x .x21 .x19 (oSave + 8 * 2),
    .ldr .x .x22 .x19 (oSave + 8 * 3), .ldr .x .x23 .x19 (oSave + 8 * 4), .ldr .x .x30 .x19 (oSave + 8 * 5),
    .ldr .x .x24 .x19 (oSave + 8 * 6), .ldr .x .x19 .x19 oSave] := rfl

/-- The registers restored after `L` lanes: the outputs of the lanes below `L`. -/
theorem finish_ok (hp : Thash4Pre sha2Fam 16 σ) {L : Nat} {t : State} (h : LInv σ L t) :
    WP isa (.block restore) t fun s' => abiPreserved σ s' ∧
      (sha2Fam.Tab (key σ 16) σ.mem (σ.gpr .x4) → ∀ k < L,
        Spec.Sha3.bytesAt s'.mem (outAt σ k) 16 = sha2Fam.th (key σ 16) (msg σ k) 16) ∧
      Frame (thash4Changes 16 σ) σ.mem s'.mem := by
  have hW := (dims hp).work_fit
  have o : oSave = 880 := rfl
  have hb := h.base
  have hin : ∀ i < 7, InRegions (t.rd ++ t.wr) (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 8 := fun i hi => by
    rw [hb.rd, hb.wr]; exact rw_work hp rfl (by simp only [workLen]; omega)
  rw [restore_eq]
  refine wp_ldr ⟨by decide, by decide⟩ (by rw [hb.x19]) (hin 1 (by decide)) fun u₁ v₁ => ?_
  refine wp_ldr ⟨by decide, by decide⟩ (by rw [v₁.other _ (by decide), hb.x19])
    (by rw [v₁.rd, v₁.wr]; exact hin 2 (by decide)) fun u₂ v₂ => ?_
  refine wp_ldr ⟨by decide, by decide⟩ (by rw [v₂.other _ (by decide), v₁.other _ (by decide), hb.x19])
    (by rw [v₂.rd, v₂.wr, v₁.rd, v₁.wr]; exact hin 3 (by decide)) fun u₃ v₃ => ?_
  refine wp_ldr ⟨by decide, by decide⟩ (by rw [v₃.other _ (by decide), v₂.other _ (by decide), v₁.other _ (by decide),
      hb.x19]) (by rw [v₃.rd, v₃.wr, v₂.rd, v₂.wr, v₁.rd, v₁.wr]; exact hin 4 (by decide)) fun u₄ v₄ => ?_
  refine wp_ldr ⟨by decide, by decide⟩ (by rw [v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide),
      v₁.other _ (by decide), hb.x19])
    (by rw [v₄.rd, v₄.wr, v₃.rd, v₃.wr, v₂.rd, v₂.wr, v₁.rd, v₁.wr]; exact hin 5 (by decide)) fun u₅ v₅ => ?_
  refine wp_ldr ⟨by decide, by decide⟩ (by rw [v₅.other _ (by decide), v₄.other _ (by decide),
      v₃.other _ (by decide), v₂.other _ (by decide), v₁.other _ (by decide), hb.x19])
    (by rw [v₅.rd, v₅.wr, v₄.rd, v₄.wr, v₃.rd, v₃.wr, v₂.rd, v₂.wr, v₁.rd, v₁.wr]; exact hin 6 (by decide))
    fun u₆ v₆ => ?_
  have hin0 : InRegions (t.rd ++ t.wr) (W σ + BitVec.ofNat 64 oSave) 8 := by
    rw [hb.rd, hb.wr]; exact rw_work hp rfl (by simp only [workLen]; omega)
  refine wp_ldr (a := W σ + BitVec.ofNat 64 oSave) ⟨by decide, by decide⟩
    (by rw [v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide),
      v₂.other _ (by decide), v₁.other _ (by decide), hb.x19])
    (by rw [v₆.rd, v₆.wr, v₅.rd, v₅.wr, v₄.rd, v₄.wr, v₃.rd, v₃.wr, v₂.rd, v₂.wr, v₁.rd, v₁.wr]; exact hin0)
    fun u₇ v₇ => WP.block_nil ?_
  have m₅ : u₅.mem = t.mem := by rw [v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem]
  have m₇ : u₇.mem = t.mem := by rw [v₇.mem, v₆.mem, m₅]
  refine ⟨⟨fun r hr => ?_, by rw [v₇.sp, v₆.sp, v₅.sp, v₄.sp, v₃.sp, v₂.sp, v₁.sp, hb.sp], fun r hr => by
      rw [v₇.vec, v₆.vec, v₅.vec, v₄.vec, v₃.vec, v₂.vec, v₁.vec, hb.vec r hr]⟩, fun ht k hk => ?_, by rw [m₇]; exact hb.frame⟩
  · simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [v₇.gpr, v₆.mem, m₅, show W σ + BitVec.ofNat 64 oSave = W σ + BitVec.ofNat 64 (oSave + 8 * 0) from rfl,
        hb.saved 0 (by decide)]; rfl
    · rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide),
        v₂.other _ (by decide), v₁.gpr, hb.saved 1 (by decide)]; rfl
    · rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr,
        v₁.mem, hb.saved 2 (by decide)]; rfl
    · rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.gpr, v₂.mem, v₁.mem,
        hb.saved 3 (by decide)]; rfl
    · rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.other _ (by decide), v₄.gpr, v₃.mem, v₂.mem, v₁.mem, hb.saved 4 (by decide)]; rfl
    · rw [v₇.other _ (by decide), v₆.gpr, m₅, hb.saved 6 (by decide)]; rfl
    all_goals first
      | (rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.gpr, v₄.mem, v₃.mem, v₂.mem, v₁.mem, hb.saved 5 (by decide)]; rfl)
      | (rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide),
          v₂.other _ (by decide), v₁.other _ (by decide)]; exact hb.others _ (by decide))
  · have e : tabHV σ = md.compressList Spec.Sha256.H0 (key σ 16 ++ Spec.SlhDsa.toByte 0 (64 - (key σ 16).length)) 1 := ht
    rw [m₇, h.done k hk, e]
    show _ = sha2Th (key σ 16) (msg σ k) 16
    rw [sha2Th_blocks (key σ 16) (msg σ k) (by rw [length_msg]; have := (dims hp).len_lo; omega)]
    rfl

theorem LInv.counter {s t : State} {k : Nat} (h : LInv σ k s) {v : BitVec 64}
    (u : Upd s t .x24 v) : LInv σ k t := by
  have b := h.base
  refine ⟨⟨by rw [u.rd, b.rd], by rw [u.wr, b.wr], by rw [u.sp, b.sp],
    by rw [u.other _ (by decide), b.x19], by rw [u.other _ (by decide), b.x21],
    by rw [u.other _ (by decide), b.x22], by rw [u.other _ (by decide), b.x23],
    fun r hr => by rw [u.other _ (by revert r; decide), b.others r hr],
    fun r hr => by rw [u.vec, b.vec r hr], by rw [u.mem]; exact b.saved, by rw [u.mem]; exact b.frame⟩,
    by rw [u.other _ (by decide), h.x20], by rw [u.mem]; exact h.mid, by rw [u.mem]; exact h.pad,
    by rw [u.mem]; exact h.lanes, by rw [u.mem]; exact h.done⟩

theorem correct (C : Proof.Sha256.AArch64.Compress) (hp : Thash4Pre sha2Fam 16 σ) :
    WP isa (thash4 C.name C.code) σ fun s' => abiPreserved σ s' ∧ (thash4Contract sha2Fam 16).post σ s' := by
  unfold thash4
  refine start_ok hp fun t₀ h₀ => ?_
  refine WP.seq (wp_movz fun t u => WP.block_nil ?_)
  refine WP.seq (WP.mono (count_loop .x24 (N := 4) (by decide) (by decide) (P := LInv σ)
    ?_ (h₀.counter u) (by rw [u.gpr]; rfl)) fun t₄ h₄ => ?_)
  · intro i hi s h hx
    refine WP.seq (WP.mono (lane_ok C hp hi h) fun s' ⟨h', e⟩ =>
      wp_subImm (by decide) fun t' u' => WP.block_nil ⟨h'.counter u', ?_⟩)
    rw [u'.gpr, e, hx, Proof.MdStream.AArch64.sub_ofNat (by omega)]
    congr 1
  exact WP.mono (finish_ok hp h₄) fun s' ⟨ha, ho, hf⟩ => ⟨ha, ho, hf⟩

theorem correct1 (C : Proof.Sha256.AArch64.Compress) (hp : Thash4Pre sha2Fam 16 σ) :
    WP isa (thash1 C.name C.code) σ fun s' => abiPreserved σ s' ∧ (thash1Contract sha2Fam 16).post σ s' := by
  unfold thash1
  refine start_ok hp fun t₀ h₀ => ?_
  refine WP.seq (WP.mono (lane_ok C hp (k := 0) (by decide) h₀) fun t₁ h₁ => ?_)
  exact WP.mono (finish_ok hp h₁.1) fun s' ⟨ha, ho, hf⟩ => ⟨ha, fun ht => ho ht 0 (by decide), hf⟩

/-- One output for arbitrary lengths, and the first two for F. -/
def narrowPost (s t : State) : Prop :=
  (thash1Contract sha2Fam 16).post s t ∧
    (s.gpr .x2 = BitVec.ofNat 64 64 → (thash4Contract sha2Fam 16 2).post s t)

theorem narrow_ok (C : Proof.Sha256.AArch64.Compress) (hp : Thash4Pre sha2Fam 16 σ) :
    WP isa (narrow C.name C.code) σ fun t => abiPreserved σ t ∧ narrowPost σ t := by
  unfold narrow
  refine start_ok hp fun t₀ h₀ => ?_
  refine WP.seq (wp_subImm (by decide) fun s u => WP.block_nil ?_)
  let n := if σ.gpr .x2 = BitVec.ofNat 64 64 then 2 else 1
  have hn : n = 1 ∨ n = 2 := by unfold n; split <;> simp
  refine WP.seq (WP.mono (Q := fun (t : State) => LInv σ 0 t ∧ t.gpr .x24 = BitVec.ofNat 64 n)
    (WP.ite _ (eval_nonzero s .x24) ?_ ?_) fun t ⟨h, cnt⟩ => ?_)
  · intro he
    refine wp_movz fun t v => WP.block_nil ⟨(h₀.counter u).counter v, ?_⟩
    rw [u.gpr, h₀.base.x22] at he
    have ne : σ.gpr .x2 ≠ BitVec.ofNat 64 64 := by intro e; rw [e] at he; contradiction
    rw [v.gpr, show n = 1 by simp [n, ne]]; rfl
  · intro he
    refine wp_movz fun t v => WP.block_nil ⟨(h₀.counter u).counter v, ?_⟩
    have eq : s.gpr .x24 = 0 := by simpa using he
    rw [u.gpr, h₀.base.x22] at eq
    have e : σ.gpr .x2 = BitVec.ofNat 64 64 := by
      apply BitVec.eq_of_toNat_eq; have h := congrArg BitVec.toNat eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at h; rw [BitVec.toNat_ofNat]; omega
    rw [v.gpr, show n = 2 by simp [n, e]]; rfl
  refine WP.seq (WP.mono (count_loop .x24 (N := n) (by omega) (by omega) (P := LInv σ)
    ?_ h cnt) fun t' h' => ?_)
  · intro i hi s h hx
    refine WP.seq (WP.mono (lane_ok C hp (by omega) h) fun s' ⟨h', e⟩ =>
      wp_subImm (by decide) fun t' u' => WP.block_nil ⟨h'.counter u', ?_⟩)
    rw [u'.gpr, e, hx, Proof.MdStream.AArch64.sub_ofNat (by omega)]
    congr 1
  refine WP.mono (finish_ok hp h') fun t' ⟨ha, ho, hf⟩ =>
    ⟨ha, ⟨fun ht => ho ht 0 (by omega), hf⟩, fun he => ⟨?_, hf⟩⟩
  rw [show n = 2 by simp [n, he]] at ho
  exact ho

end VG.Proof.SlhDsa.AArch64.Thash4Sha2
