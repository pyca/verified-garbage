module

-- separate module: thash4's correctness, apart from the pieces of the code (`Thash4Sha2Build`), whose proofs it composes

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Sha2Build
public import VerifiedGarbage.Proof.Framework.PPC64LE.Call
import VerifiedGarbage.Proof.Sha256.PPC64LE.Compress
import VerifiedGarbage.Proof.Sha256.PPC64LE.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Blocks
meta import VerifiedGarbage.Proof.Sha256.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit

/-!
# SLH-DSA on PPC64LE: SHA2's `thash4`, correctness

`Thash4Sha2.thash4`, from a state satisfying `Thash4Pre sha2Fam 16`, ends
with each output `sha2Th` of its message with the key lane 0's first 16
bytes, the calling convention's registers and the return address kept, and
memory changed only in the outputs and `work`'s first `928` bytes
(`correct`), as AArch64's (`Proof/SlhDsa/AArch64/Thash4Sha2Correct.lean`).
The proof follows the code: the prologue (`pro_ok`), a call of the
compression function (`call_ok`, from its contract), the padding, each lane
(`lane_ok`), and the epilogue.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Thash4Sha2

open VG VG.PPC64LE
open VG.Impl.SlhDsa.PPC64LE.Thash4Sha2
open VG.Proof.SlhDsa.Thash4Sha2
open VG.Proof.X25519.PPC64LE (Upd Mupd WP.cons wp_add wp_li wp_addi)
open VG.Proof.SlhDsa.PPC64LE (sha2Fam Thash4Pre thash4Changes thash4Contract msg outAt workLen workUsed t4Stack key)
open VG.Proof.Sha256 (md)

variable {σ : State}

/-! ## A call of the compression function -/

theorem ce_gpr {s : State} (rd wr : List Region) {r : Reg} (h : r ∉ linkRegs) :
    (s.callEntry.withRegions rd wr).gpr r = s.gpr r := by
  rw [State.withRegions_gpr]; exact State.callEntry_gpr _ h

/-- The scratch space's offset. -/
theorem oScr_eq : oScr = 768 := rfl

theorem compress_noFrames : Impl.Sha256.PPC64LE.compress.noFrames = true := by lit_decide

/-- A call of the compression function on the hash value at `work[st]` and
the `n` blocks at `work[buf]`, with its scratch space at `work[SCR]`. -/
theorem call_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (hb : Base σ s)
    {st buf n : Nat} (hst : st + 32 ≤ 768) (hbuf : buf + 64 * n ≤ 768) (hsep : st + 32 ≤ buf ∨ buf + 64 * n ≤ st)
    (h3 : s.gpr .r3 = W σ + BitVec.ofNat 64 st) (h4 : s.gpr .r4 = W σ + BitVec.ofNat 64 buf)
    (h5 : s.gpr .r5 = BitVec.ofNat 64 n) (h6 : s.gpr .r6 = W σ + BitVec.ofNat 64 oScr) :
    WP isa (.call "vg_sha256_compress" Impl.Sha256.PPC64LE.compress) s fun t =>
      Base σ t ∧ (∀ r ∈ preserved, t.gpr r = s.gpr r) ∧
      md.stateAt t.mem (W σ + BitVec.ofNat 64 st) =
        md.compressBlocks (md.stateAt s.mem (W σ + BitVec.ofNat 64 st)) s.mem (W σ + BitVec.ofNat 64 buf) n ∧
      Frame [⟨W σ + BitVec.ofNat 64 st, 32⟩, ⟨W σ + BitVec.ofNat 64 oScr, 112⟩] s.mem t.mem := by
  have hW := (dims hp).work_fit
  have hl : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  have hw : (⟨W σ, workLen⟩ : Region) ∈ s.wr := by rw [hb.wr, hp.wr]; simp
  let rd : List Region := [⟨W σ + BitVec.ofNat 64 buf, 64 * n⟩]
  let wr : List Region := [⟨W σ + BitVec.ofNat 64 st, 32⟩, ⟨W σ + BitVec.ofNat 64 oScr, 112⟩]
  have hpre : Proof.Sha256.compressPPC64LE.pre (s.callEntry.withRegions rd wr) := by
    simp only [Proof.Sha256.compressPPC64LE, ce_gpr rd wr (show Reg.r3 ∉ linkRegs by decide),
      ce_gpr rd wr (show Reg.r4 ∉ linkRegs by decide), ce_gpr rd wr (show Reg.r5 ∉ linkRegs by decide),
      ce_gpr rd wr (show Reg.r6 ∉ linkRegs by decide), h3, h4, h5, h6, hl, State.withRegions_rd, State.withRegions_wr]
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
  refine WP.call (k := Proof.Sha256.compressPPC64LE) Proof.Sha256.PPC64LE.compress_verified.1 hpre
    (Covers.of_sub fun r hr => by
      obtain ⟨r', hr', off, e, h⟩ := hcov r hr; exact ⟨r', List.mem_append_right _ hr', off, e, h⟩)
    (Covers.of_sub fun r hr => hcov r (List.mem_append_right _ hr))
    (fun t hrd hwr hsp hf hx _ hpost => ?_) compress_noFrames
  have hpost' : md.stateAt t.mem (W σ + BitVec.ofNat 64 st) =
      md.compressBlocks (md.stateAt s.mem (W σ + BitVec.ofNat 64 st)) s.mem (W σ + BitVec.ofNat 64 buf) n := by
    have h := hpost
    simp only [Proof.Sha256.compressPPC64LE, ce_gpr rd wr (show Reg.r3 ∉ linkRegs by decide),
      ce_gpr rd wr (show Reg.r4 ∉ linkRegs by decide), ce_gpr rd wr (show Reg.r5 ∉ linkRegs by decide), h3, h4, h5,
      hl, State.withRegions_mem, State.callEntry_mem] at h
    exact h
  refine ⟨⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.sp], by rw [hx _ (by decide), hb.r24],
    by rw [hx _ (by decide), hb.r21], by rw [hx _ (by decide), hb.r22],
    by rw [hx _ (by decide), hb.r23],
    fun r hr => by rw [hx r (by revert r; decide), hb.others r hr], fun i hi => ?_, ?_⟩, hx, hpost', hf⟩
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
  · refine hb.frame.trans (frame_changes (hf.sub fun r hr => ⟨⟨W σ, 928⟩, List.mem_singleton_self _, ?_⟩))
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
  exact hp.lanes_work _ ((Offset.sub_base (σ.gpr .r3) (d := k * str σ + 48) (n := 16) (k := 4 * str σ) (by omega)) _ hc)
    (Offset.contains_base _ (by omega) (by omega))

theorem nc_work_work (hp : Thash4Pre sha2Fam 16 σ) {a n q : Nat} (h : q < a ∨ a + n ≤ q) (ha : a + n ≤ workLen)
    (hq : q < workLen) : ¬ (⟨W σ + BitVec.ofNat 64 a, n⟩ : Region).Contains (W σ + BitVec.ofNat 64 q) 1 := by
  have hW := (dims hp).work_fit
  simp only [workLen] at ha hq
  exact not_contains_off _ h (by omega) (by omega) (by omega)

/-! ## A lane -/

variable (σ) in
/-- The hash value after the key's block. -/
abbrev midHV : Spec.Sha256.HashValue :=
  md.compressList Spec.Sha256.H0 (key σ 16 ++ Spec.SlhDsa.toByte 0 (64 - (key σ 16).length)) 1

/-- What holds before lane `k`. -/
structure LInv (σ : State) (k : Nat) (s : State) : Prop where
  base : Base σ s
  r20 : s.gpr .r20 = laneP σ k
  mid : Cont s.mem (W σ + BitVec.ofNat 64 oMid) (hvB (midHV σ)) 32
  pad : PadOk σ s.mem
  lanes : ∀ k', k ≤ k' → k' < 4 → ∀ j < str σ,
    s.mem (laneP σ k' + BitVec.ofNat 64 j) = σ.mem (laneP σ k' + BitVec.ofNat 64 j)
  done : ∀ k' < k, Spec.Sha3.bytesAt s.mem (outAt σ k') 16 = sha2Th (key σ 16) (msg σ k') 16

theorem key_length : (key σ 16).length = 16 := by simp [key, Spec.Sha3.bytesAt]

/-- The blocks hold `tail X` of message `k`, from the bytes the lane stored
and the padding. -/
theorem blocks_tail (hp : Thash4Pre sha2Fam 16 σ) {m : Mem} {k : Nat}
    (hc : Cont m (W σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) (len σ - 26)) (hpad : PadOk σ m) :
    md.compressBlocks (midHV σ) m (W σ + BitVec.ofNat 64 oBuf) (nb σ) = md.compressList (midHV σ) (tail (msg σ k)) (nb σ) := by
  have hd := dims hp
  have hX := length_msg (σ := σ) k
  have hl0 := hd.len_lo
  refine md.compressBlocks_eq fun j hj => ?_
  rw [tail_getD (by rw [hX]; omega) (by rw [hX]; exact hj)]
  by_cases c : j < len σ - 26
  · exact hc j c
  · rw [tb_padB hX (by omega) (by omega), ← hpad j (by omega) hj, add_ofNat]

theorem lane_ok (hp : Thash4Pre sha2Fam 16 σ) {k : Nat} (hk4 : k < 4) {s : State}
    (h : LInv σ k s) : WP isa lane s (LInv σ (k + 1)) := by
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
  refine WP.seq (WP.block_append (WP.mono (midCopy_ok hp h.base h.mid 4 (Nat.le_refl _)) fun t₁ ⟨k₁, c₁, f₁⟩ => ?_))
  have hl₁ : ∀ j < len σ, t₁.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j) :=
    fun j hj => by rw [k₁.lane hp hk4 (by omega), h.lanes k (Nat.le_refl _) hk4 j (by omega)]
  refine WP.mono (adrsC_ok hp k₁.base hk4 (by rw [k₁.r20, h.r20]) hl₁ 22 (Nat.le_refl _)) fun t₂ ⟨k₂, c₂, f₂⟩ => ?_
  have hl₂ : ∀ j < len σ, t₂.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j) :=
    fun j hj => by rw [k₂.lane hp hk4 (by omega), hl₁ j hj]
  -- `M`
  refine WP.seq (WP.mono (msgCopy_ok hp k₂.base hk4 (by rw [k₂.r20, k₁.r20, h.r20]) hl₂ c₂) fun t₃ ⟨k₃, c₃, f₃⟩ => ?_)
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
  have cst₃ : Cont t₃.mem (W σ + BitVec.ofNat 64 oSt) (hvB (midHV σ)) 32 := fun j hj => by
    rw [← c₁ j hj, add_ofNat, f₃ _ (fun r hr => ?_), f₂ _ (fun r hr => ?_)]
    all_goals
      simp only [List.mem_singleton] at hr; subst hr
      exact nc_work_work hp (q := oSt + j) (by omega) (by simp only [workLen]; omega) (by simp only [workLen]; omega)
  have pad₃ : PadOk σ t₃.mem := fun j h₁ h₂ => by
    rw [nc₃ (oBuf + j) (by omega) (by omega) (by simp only [workLen]; omega)]; exact h.pad j h₁ h₂
  -- the compression
  unfold compressAt
  refine WP.seq (WP.seq (wp_addi (by decide) (by decide) fun t₄ u₄ => wp_addi (by decide) (by decide) fun t₅ u₅ =>
    wp_mov' (by decide) fun t₆ u₆ => wp_addi (by decide) (by decide) fun t₇ u₇ => WP.block_nil ?_))
  have b₇ := (((k₃.base.upd u₄ (by decide)).upd u₅ (by decide)).upd u₆ (by decide)).upd u₇ (by decide)
  have hm₇ : t₇.mem = t₃.mem := by rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem]
  have h24₃ := k₃.base.r24
  refine WP.mono (call_ok hp b₇ (st := oSt) (buf := oBuf) (n := nb σ) (by decide) (by omega) (by omega)
    (by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, h24₃])
    (by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), h24₃])
    (by rw [u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), k₃.base.r23])
    (by rw [u₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), h24₃]))
    fun t₈ ⟨b₈, g₈, e₈, f₈⟩ => ?_
  have hst₈ : md.stateAt t₈.mem (W σ + BitVec.ofNat 64 oSt) = md.compressList (midHV σ) (tail (msg σ k)) (nb σ) := by
    rw [e₈, hm₇, show md.stateAt t₃.mem (W σ + BitVec.ofNat 64 oSt) = midHV σ from stateAt_of_cont cst₃]
    exact blocks_tail hp c₃ pad₃
  have x20₈ : t₈.gpr .r20 = laneP σ k := by
    rw [g₈ _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), k₃.r20, k₂.r20, k₁.r20, h.r20]
  -- the output
  rw [show (out : List Instr) = (List.range 4).flatMap (fun i => [.load .w .r10 .r24 (oSt + 4 * i), .li .r9 (48 + 4 * i),
    .storeRev .w .r10 .r20 .r9]) ++ [.add .r20 .r20 .r21] from rfl]
  refine WP.block_append (WP.mono (out_ok hp hk4 x20₈ b₈.r24 b₈.wr b₈.rd 4 (Nat.le_refl _))
    fun t₉ ⟨g₉, r₉, w₉, sp₉, c₉, f₉⟩ => wp_add fun t₁₀ u₁₀ => WP.block_nil ?_)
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
    refine ⟨by rw [r₉, b₈.rd], by rw [w₉, b₈.wr], by rw [sp₉, b₈.sp], by rw [g₉ _ (by decide) (by decide), b₈.r24],
      by rw [g₉ _ (by decide) (by decide), b₈.r21], by rw [g₉ _ (by decide) (by decide), b₈.r22],
      by rw [g₉ _ (by decide) (by decide), b₈.r23],
      fun r hr => by rw [g₉ r (by revert r; decide) (by revert r; decide), b₈.others r hr],
      fun i hi => ?_, b₈.frame.trans (f₉.sub fun r hr => ⟨r, ?_, fun _ h => h⟩)⟩
    · rw [← b₈.saved i hi]
      refine Mem.readW_congr fun j hj => f₉ _ fun r hr => ?_
      simp only [List.mem_singleton] at hr; subst hr
      rw [add_ofNat (W σ) (oSave + 8 * i) j]; exact nc_work_out hp hk4 (by simp only [workLen]; omega)
    · simp only [List.mem_singleton] at hr; subst hr
      simp only [thash4Changes, List.mem_append, List.mem_map, List.mem_range]
      exact .inl ⟨k, hk4, by rw [outAt_eq hp]⟩
  refine ⟨b₉.upd u₁₀ (by decide), ?_, fun j hj => ?_, fun j h₁ h₂ => ?_, fun k' hk' hk'4 j hj => ?_, fun k' hk' => ?_⟩
  · rw [u₁₀.gpr, g₉ _ (by decide) (by decide), g₉ _ (by decide) (by decide), x20₈, b₈.r21, laneP_succ]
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
      rw [e, ← digest_take16, hst₈, sha2Th_blocks (key σ 16) (msg σ k') (by rw [hX]; omega), hX]

/-! ## The hash value after the key's block -/

theorem keyBlk_getD {j : Nat} (hj : j < 64) :
    (key σ 16 ++ Spec.SlhDsa.toByte 0 (64 - (key σ 16).length)).getD j 0 = keyB σ j := by
  have hk := key_length (σ := σ)
  simp only [keyB]
  by_cases c : j < 16
  · rw [ite_eq_left c, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    simp [key, Spec.Sha3.bytesAt, c, laneP]
  · rw [ite_eq_right c, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD,
      Proof.SlhDsa.getD_toByte_zero]

/-- The key's block compressed into SHA-256's initial hash value, and the
padding: the invariant before lane 0. -/
theorem start_ok (hp : Thash4Pre sha2Fam 16 σ) {X : Prog isa}
    {Q : State → Prop} (kk : ∀ t, LInv σ 0 t → WP isa X t Q) :
    WP isa (.seq (.block (save ++ args ++ keyBlock)) (.seq (compressAt oMid oKey (.li .r5 1))
      (.seq padding X))) σ Q := by
  have hd := dims hp
  have hW := hd.work_fit
  have o₂ : oMid = 736 := rfl
  have o₃ : oBuf = 0 := rfl
  have o₅ : oScr = 768 := rfl
  refine WP.seq (WP.mono (pro_ok hp) fun t₀ hP => ?_)
  unfold compressAt
  refine WP.seq (WP.seq (wp_addi (by decide) (by decide) fun t₁ u₁ => wp_addi (by decide) (by decide) fun t₂ u₂ =>
    wp_li (by decide) fun t₃ u₃ => wp_addi (by decide) (by decide) fun t₄ u₄ => WP.block_nil ?_))
  have b₄ := (((hP.base.upd u₁ (by decide)).upd u₂ (by decide)).upd u₃ (by decide)).upd u₄ (by decide)
  have hm₄ : t₄.mem = t₀.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have h24 := hP.base.r24
  refine WP.mono (call_ok hp b₄ (st := oMid) (buf := oKey) (n := 1) (by decide) (by decide) (by decide)
    (by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, h24])
    (by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), h24])
    (by rw [u₄.other _ (by decide), u₃.gpr])
    (by rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h24]))
    fun t₅ ⟨b₅, g₅, e₅, f₅⟩ => ?_
  have hmid : md.stateAt t₅.mem (W σ + BitVec.ofNat 64 oMid) = midHV σ := by
    rw [e₅, hm₄, show md.stateAt t₀.mem (W σ + BitVec.ofNat 64 oMid) = Spec.Sha256.H0 from stateAt_of_cont hP.h0]
    exact md.compressBlocks_eq fun j hj => by rw [hP.key j (by omega), keyBlk_getD (by omega)]
  refine WP.seq (WP.mono (padding_ok hp b₅) fun t₆ ⟨b₆, x20₆, pad₆, f₆⟩ => kk t₆ ?_)
  have F : Frame [⟨W σ, 928⟩] σ.mem t₆.mem := by
    refine hP.frame.trans (Frame.trans (m₂ := t₅.mem) ?_ (f₆.sub fun r hr => ⟨⟨W σ, 928⟩, List.mem_singleton_self _, ?_⟩))
    · rw [← hm₄]
      exact f₅.sub fun r hr => ⟨⟨W σ, 928⟩, List.mem_singleton_self _, by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> exact Offset.sub_base _ (by omega)⟩
    · simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub_base _ (by omega)
  refine ⟨b₆, ?_, fun j hj => ?_, pad₆, fun k' _ hk' j hj => lane_work hp F hk' hj, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rw [x20₆, g₅ _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), hP.r20]
  · rw [f₆ _ fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [add_ofNat (W σ) oMid j]
      exact nc_work_work hp (by omega) (by simp only [workLen]; omega) (by simp only [workLen]; omega)]
    exact cont_of_stateAt hmid j hj

/-! ## The epilogue -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `ld t, off(n)`, which keeps the return address. -/
theorem wp_ldL {t n : Reg} {off : Nat} {a : Addr} (hn : n ≠ .r0) (ho : off < 2 ^ 15 ∧ off % 4 = 0)
    (ha : s.gpr n + BitVec.ofNat 64 off = a) (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : ∀ s', Upd s s' t (s.mem.readW a 64) → s'.lr = s.lr → WP isa (.block is) s' Q) :
    WP isa (.block (.load .d t n off :: is)) s Q := by
  subst ha
  exact WP.cons (exec_load_d hn ho hin) (k _ (Upd.write _ _ _) rfl)

/-- `mtlr r`. -/
theorem wp_mtlr {r : Reg}
    (k : ∀ s', s'.gpr = s.gpr → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → s'.lr = s.gpr r →
      WP isa (.block is) s' Q) :
    WP isa (.block (.mtlr r :: is)) s Q :=
  WP.cons exec_mtlr (k _ rfl rfl rfl rfl rfl rfl)

end

theorem restore_eq : restore = [.load .d .r0 .r24 (oSave + 40), .mtlr .r0, .load .d .r20 .r24 (oSave + 8 * 1),
    .load .d .r21 .r24 (oSave + 8 * 2), .load .d .r22 .r24 (oSave + 8 * 3), .load .d .r23 .r24 (oSave + 8 * 4),
    .load .d .r24 .r24 oSave] := rfl

theorem correct (hp : Thash4Pre sha2Fam 16 σ) :
    WP isa thash4 σ fun s' => abiPreserved σ s' ∧ (thash4Contract sha2Fam 16).post σ s' := by
  have hW := (dims hp).work_fit
  have o : oSave = 880 := rfl
  unfold thash4
  refine start_ok hp fun t₀ h₀ => ?_
  refine WP.seq (WP.mono (lane_ok hp (k := 0) (by decide) h₀) fun t₁ h₁ => ?_)
  refine WP.seq (WP.mono (lane_ok hp (k := 1) (by decide) h₁) fun t₂ h₂ => ?_)
  refine WP.seq (WP.mono (lane_ok hp (k := 2) (by decide) h₂) fun t₃ h₃ => ?_)
  refine WP.seq (WP.mono (lane_ok hp (k := 3) (by decide) h₃) fun t₄ h₄ => ?_)
  have hb := h₄.base
  have hin : ∀ i < 6, InRegions (t₄.rd ++ t₄.wr) (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 8 := fun i hi => by
    rw [hb.rd, hb.wr]; exact rw_work hp rfl (by simp only [workLen]; omega)
  rw [restore_eq]
  refine wp_ldL (a := W σ + BitVec.ofNat 64 (oSave + 8 * 5)) (by decide) ⟨by decide, by decide⟩ (by rw [hb.r24])
    (hin 5 (by decide)) fun u₀ v₀ l₀ => ?_
  refine wp_mtlr fun u₀' g₀' m₀' rd₀' wr₀' sp₀' lr₀' => ?_
  refine wp_ldL (by decide) ⟨by decide, by decide⟩ (by rw [g₀', v₀.other _ (by decide), hb.r24])
    (by rw [rd₀', wr₀', v₀.rd, v₀.wr]; exact hin 1 (by decide)) fun u₁ v₁ l₁ => ?_
  refine wp_ldL (by decide) ⟨by decide, by decide⟩ (by rw [v₁.other _ (by decide), g₀', v₀.other _ (by decide), hb.r24])
    (by rw [v₁.rd, v₁.wr, rd₀', wr₀', v₀.rd, v₀.wr]; exact hin 2 (by decide)) fun u₂ v₂ l₂ => ?_
  refine wp_ldL (by decide) ⟨by decide, by decide⟩ (by rw [v₂.other _ (by decide), v₁.other _ (by decide), g₀',
      v₀.other _ (by decide), hb.r24])
    (by rw [v₂.rd, v₂.wr, v₁.rd, v₁.wr, rd₀', wr₀', v₀.rd, v₀.wr]; exact hin 3 (by decide)) fun u₃ v₃ l₃ => ?_
  refine wp_ldL (by decide) ⟨by decide, by decide⟩ (by rw [v₃.other _ (by decide), v₂.other _ (by decide),
      v₁.other _ (by decide), g₀', v₀.other _ (by decide), hb.r24])
    (by rw [v₃.rd, v₃.wr, v₂.rd, v₂.wr, v₁.rd, v₁.wr, rd₀', wr₀', v₀.rd, v₀.wr]; exact hin 4 (by decide))
    fun u₄ v₄ l₄ => ?_
  have hin0 : InRegions (t₄.rd ++ t₄.wr) (W σ + BitVec.ofNat 64 oSave) 8 := by
    rw [hb.rd, hb.wr]; exact rw_work hp rfl (by simp only [workLen]; omega)
  refine wp_ldL (a := W σ + BitVec.ofNat 64 oSave) (by decide) ⟨by decide, by decide⟩
    (by rw [v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide), v₁.other _ (by decide), g₀',
      v₀.other _ (by decide), hb.r24])
    (by rw [v₄.rd, v₄.wr, v₃.rd, v₃.wr, v₂.rd, v₂.wr, v₁.rd, v₁.wr, rd₀', wr₀', v₀.rd, v₀.wr]; exact hin0)
    fun u₅ v₅ l₅ => WP.block_nil ?_
  have m₄ : u₄.mem = t₄.mem := by rw [v₄.mem, v₃.mem, v₂.mem, v₁.mem, m₀', v₀.mem]
  have m₅ : u₅.mem = t₄.mem := by rw [v₅.mem, m₄]
  have sv5 := hb.saved 5 (by decide)
  have sv0 := hb.saved 0 (by decide)
  have sv1 := hb.saved 1 (by decide)
  have sv2 := hb.saved 2 (by decide)
  have sv3 := hb.saved 3 (by decide)
  have sv4 := hb.saved 4 (by decide)
  simp only [sv, saved] at sv0 sv1 sv2 sv3 sv4 sv5
  refine ⟨⟨fun r hr => ?_, by rw [v₅.sp, v₄.sp, v₃.sp, v₂.sp, v₁.sp, sp₀', v₀.sp, hb.sp],
      by rw [l₅, l₄, l₃, l₂, l₁, lr₀', v₀.gpr, sv5]; rfl⟩, fun k hk => ?_, by rw [m₅]; exact hb.frame⟩
  · simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    all_goals first
      | (rw [v₅.gpr, m₄, show W σ + BitVec.ofNat 64 oSave = W σ + BitVec.ofNat 64 (oSave + 8 * 0) from rfl, sv0]; rfl)
      | (rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide), v₁.gpr,
          m₀', v₀.mem, sv1]; rfl)
      | (rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr, v₁.mem, m₀', v₀.mem,
          sv2]; rfl)
      | (rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.gpr, v₂.mem, v₁.mem, m₀', v₀.mem, sv3]; rfl)
      | (rw [v₅.other _ (by decide), v₄.gpr, v₃.mem, v₂.mem, v₁.mem, m₀', v₀.mem, sv4]; rfl)
      | (rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide),
          v₁.other _ (by decide), g₀', v₀.other _ (by decide)]; exact hb.others _ (by decide))
  · rw [m₅]; exact h₄.done k hk

end VG.Proof.SlhDsa.PPC64LE.Thash4Sha2
