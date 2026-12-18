module

-- separate module: the correctness proof builds in parallel with the literals and constant-time checks (`Thash4Sha2Lit`)

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Sha2Build
public import VerifiedGarbage.Proof.Sha256.RISCV64.Contract
public import VerifiedGarbage.Proof.Framework.RISCV64.Call
public import VerifiedGarbage.Proof.Framework.RISCV64.Inline
public import VerifiedGarbage.Proof.Sha256.Md
import VerifiedGarbage.Proof.Sha256.RISCV64.Compress
import VerifiedGarbage.Proof.Sha256.RISCV64.Stream.Common
import VerifiedGarbage.Proof.Framework.RISCV64.ByteLoad
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.MdStream.Spec

/-!
# SLH-DSA on RISC-V: SHA2's `thash`, correctness

`Thash4Sha2.thash L`, from a state satisfying `Thash4Pre sha2Fam L 16`,
ends with each output `sha2Th` of its message with the key lane 0's first 16
bytes, the calling convention's registers kept, and memory changed only in
the outputs and `work`'s first `workUsed` bytes (`correct`), as AArch64's
(`Proof/SlhDsa/AArch64/Thash4Sha2Correct.lean`). The proof follows the code:
the prologue (`pro_ok`), the padding, each lane (`lane_ok`: the hash value
after the key's block from `work[MID]`, `Ready`, its blocks, a call of the
compression function, `call_ok`, and its output), and the epilogue.

`prep_ok` is what `Thash4Sha2.prep` does: it makes `work[MID]` hold the hash
value after the key's block (`sha2Fam.Ready`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Thash4Sha2

open VG VG.RISCV64 VG.RISCV64.Steps
open VG.Impl.SlhDsa.RISCV64.Thash4Sha2
open VG.Proof.SlhDsa.Thash4Sha2
open VG.Proof.SlhDsa.RISCV64 (sha2Fam Thash4Pre thash4Changes thash4Contract msg outAt workLen workUsed t4Stack key
  midOf)
open VG.Proof.Sha256 (md)

variable {σ : State} {L : Nat}

/-! ## A call of the compression function -/

theorem ce_gpr {s : State} (rd wr : List Region) {r : Reg} (h : r ∉ linkRegs) :
    (s.callEntry.withRegions rd wr).gpr r = s.gpr r := by
  rw [State.withRegions_gpr]; exact State.callEntry_gpr _ h

/-- A call of the compression function on the hash value at `st`, the `n`
blocks at `buf`, with its scratch space at `scr`. -/
theorem compress_call {s : State} {st buf scr : Addr} {n : Nat}
    (h0 : s.gpr .a0 = st) (h1 : s.gpr .a1 = buf) (h2 : s.gpr .a2 = BitVec.ofNat 64 n) (h3 : s.gpr .a3 = scr)
    (hn : n < 2 ^ 58)
    (d₁ : Region.Disjoint ⟨st, 32⟩ ⟨scr, 80⟩) (d₂ : Region.Disjoint ⟨buf, 64 * n⟩ ⟨st, 32⟩)
    (d₃ : Region.Disjoint ⟨buf, 64 * n⟩ ⟨scr, 80⟩)
    (hc : Covers ([⟨buf, 64 * n⟩] ++ [⟨st, 32⟩, ⟨scr, 80⟩]) (s.rd ++ s.wr))
    (hw : Covers [⟨st, 32⟩, ⟨scr, 80⟩] s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → Frame [⟨st, 32⟩, ⟨scr, 80⟩] s.mem s'.mem →
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) →
      Spec.Sha256.stateAt s'.mem st = Spec.Sha256.compressBlocks (Spec.Sha256.stateAt s.mem st) s.mem buf n → Q s') :
    WP isa (.call "vg_sha256_compress" Impl.Sha256.RISCV64.compress) s Q := by
  have hl : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  refine WP.call (k := Proof.Sha256.compressRISCV64) Proof.Sha256.RISCV64.compress_verified.1
    (rd := [⟨buf, 64 * n⟩]) (wr := [⟨st, 32⟩, ⟨scr, 80⟩]) ?_ hc hw ?_ Proof.Sha256.RISCV64.Stream.compress_noFrames
  · simp only [Proof.Sha256.compressRISCV64, ce_gpr _ _ (show Reg.a0 ∉ linkRegs by decide),
      ce_gpr _ _ (show Reg.a1 ∉ linkRegs by decide), ce_gpr _ _ (show Reg.a2 ∉ linkRegs by decide),
      ce_gpr _ _ (show Reg.a3 ∉ linkRegs by decide), h0, h1, h2, h3, hl, State.withRegions_rd, State.withRegions_wr]
    exact ⟨trivial, trivial, d₁, d₂, d₃⟩
  · intro s' hrd hwr hsp hf hcs _ hpost
    simp only [Proof.Sha256.compressRISCV64, ce_gpr _ _ (show Reg.a0 ∉ linkRegs by decide),
      ce_gpr _ _ (show Reg.a1 ∉ linkRegs by decide), ce_gpr _ _ (show Reg.a2 ∉ linkRegs by decide), h0, h1, h2,
      hl, State.withRegions_mem, State.callEntry_mem] at hpost
    exact hQ s' hrd hwr hsp hf hcs hpost

/-- The scratch space's offset. -/
theorem oScr_eq : oScr = 768 := rfl

/-- The compression function, called on the hash value at `work[st]` and
the `n` blocks at `work[buf]`, with its scratch space at `work[SCR]`. -/
theorem call_ok (hp : Thash4Pre sha2Fam L 16 σ) {s : State} (hb : Base L σ s)
    {st buf n : Nat} (hst : st + 32 ≤ 768) (hbuf : buf + 64 * n ≤ 768) (hsep : st + 32 ≤ buf ∨ buf + 64 * n ≤ st)
    (h0 : s.gpr .a0 = W σ + BitVec.ofNat 64 st) (h1 : s.gpr .a1 = W σ + BitVec.ofNat 64 buf)
    (h2 : s.gpr .a2 = BitVec.ofNat 64 n) (h3 : s.gpr .a3 = W σ + BitVec.ofNat 64 oScr) :
    WP isa (.call "vg_sha256_compress" Impl.Sha256.RISCV64.compress) s fun t => Base L σ t ∧
      (∀ r ∈ preserved, t.gpr r = s.gpr r) ∧
      md.stateAt t.mem (W σ + BitVec.ofNat 64 st) =
        md.compressBlocks (md.stateAt s.mem (W σ + BitVec.ofNat 64 st)) s.mem (W σ + BitVec.ofNat 64 buf) n ∧
      Frame [⟨W σ + BitVec.ofNat 64 st, 32⟩, ⟨W σ + BitVec.ofNat 64 oScr, 80⟩] s.mem t.mem := by
  have hW := (dims hp).work_fit
  simp only [workLen] at hW
  have hw : (⟨W σ, workLen⟩ : Region) ∈ s.wr := by rw [hb.wr, hp.wr]; simp
  have hcov : ∀ r ∈ [⟨W σ + BitVec.ofNat 64 buf, 64 * n⟩] ++ [(⟨W σ + BitVec.ofNat 64 st, 32⟩ : Region),
      ⟨W σ + BitVec.ofNat 64 oScr, 80⟩], ∃ r' ∈ s.wr, ∃ off, r.base = r'.base + BitVec.ofNat 64 off ∧
      off + r.len ≤ r'.len := by
    intro r hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, hw, buf, rfl, by simp only [workLen]; omega⟩
    · exact ⟨_, hw, st, rfl, by simp only [workLen]; omega⟩
    · exact ⟨_, hw, oScr, rfl, by simp only [workLen, oScr_eq]; omega⟩
  refine compress_call h0 h1 h2 h3 (by omega)
    (Offset.disjoint _ (by rw [oScr_eq]; omega) (by omega) (by rw [oScr_eq]; omega))
    (Offset.disjoint _ (by omega) (by omega) (by omega))
    (Offset.disjoint _ (by rw [oScr_eq]; omega) (by omega) (by rw [oScr_eq]; omega))
    (Covers.of_sub fun r hr => by
      obtain ⟨r', hr', off, e, h⟩ := hcov r hr; exact ⟨r', List.mem_append_right _ hr', off, e, h⟩)
    (Covers.of_sub fun r hr => hcov r (List.mem_append_right _ hr))
    fun t hrd hwr hsp hf hcs hpost => ?_
  have hx : ∀ g ∈ preserved, t.gpr g = s.gpr g := hcs
  refine ⟨⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.sp], by rw [hx _ (by decide), hb.s2],
    by rw [hx _ (by decide), hb.s4], by rw [hx _ (by decide), hb.s5],
    by rw [hx _ (by decide), hb.s6],
    fun r hr => by rw [hx r (by revert r; decide), hb.others r hr], fun i hi => ?_, ?_⟩, hx, hpost, hf⟩
  · rw [← hb.saved i hi]
    have o : oSave = 848 := rfl
    refine Mem.readW_congr fun j hj => hf _ fun r hr hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [add_ofNat] at hc
    rcases hr with rfl | rfl
    · exact not_contains_off (W σ) (a := st) (n := 32) (q := oSave + 8 * i + j) (by omega) (by omega) (by omega)
        (by omega) hc
    · exact not_contains_off (W σ) (a := oScr) (n := 80) (q := oSave + 8 * i + j) (by rw [oScr_eq]; omega)
        (by rw [oScr_eq]; omega) (by omega) (by rw [oScr_eq]; omega) hc
  · refine hb.frame.trans (frame_changes (hf.sub fun r hr => ⟨⟨W σ, workUsed⟩, List.mem_singleton_self _, ?_⟩))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.sub_base _ (by simp only [workUsed]; omega)
    · exact Offset.sub_base _ (by simp only [workUsed, oScr_eq] <;> omega)

/-! ## What memory keeps -/

theorem nc_lane_work (hp : Thash4Pre sha2Fam L 16 σ) {k j : Nat} (hk : k < L) (hj : j < str σ) {a n : Nat}
    (h : a + n ≤ workLen) : ¬ (⟨W σ + BitVec.ofNat 64 a, n⟩ : Region).Contains (laneP σ k + BitVec.ofNat 64 j) 1 := by
  have hd := dims hp
  have hl := hd.lanes_fit
  have h2 := kstr_le (σ := σ) hk
  intro hc
  have hin : (⟨σ.gpr .a0, L * str σ⟩ : Region).Contains (laneP σ k + BitVec.ofNat 64 j) 1 := by
    rw [laneP_off]; exact Offset.contains_base _ (by omega) (by omega)
  exact hp.lanes_work _ hin (Offset.sub_base _ (k := workLen) h _ hc)

theorem nc_lane_out (hp : Thash4Pre sha2Fam L 16 σ) {k k' j : Nat} (hk : k < L) (hk' : k' < L) (hne : k' ≠ k)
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

theorem nc_work_out (hp : Thash4Pre sha2Fam L 16 σ) {k q : Nat} (hk : k < L) (hq : q < workLen) :
    ¬ (⟨laneP σ k + BitVec.ofNat 64 48, 16⟩ : Region).Contains (W σ + BitVec.ofNat 64 q) 1 := by
  have hd := dims hp
  have hl := hd.lanes_fit
  have hW := hd.work_fit
  have hs := hd.str_lo
  have h2 := kstr_le (σ := σ) hk
  intro hc
  rw [laneP_off] at hc
  exact hp.lanes_work _ ((Offset.sub_base (σ.gpr .a0) (d := k * str σ + 48) (n := 16) (k := L * str σ) (by omega)) _ hc)
    (Offset.contains_base _ (by omega) (by simp only [workLen] at hq hW; omega))

theorem nc_work_work (hp : Thash4Pre sha2Fam L 16 σ) {a n q : Nat} (h : q < a ∨ a + n ≤ q) (ha : a + n ≤ workLen)
    (hq : q < workLen) : ¬ (⟨W σ + BitVec.ofNat 64 a, n⟩ : Region).Contains (W σ + BitVec.ofNat 64 q) 1 := by
  have hW := (dims hp).work_fit
  simp only [workLen] at ha hq hW
  exact not_contains_off _ h (by omega) (by omega) (by omega)

/-! ## A lane -/

variable (σ) in
/-- The hash value after the key's block. -/
abbrev midHV : Spec.Sha256.HashValue := midOf (key σ 16)

theorem midHV_eq : midHV σ =
    md.compressList Spec.Sha256.H0 (key σ 16 ++ Spec.SlhDsa.toByte 0 (64 - (key σ 16).length)) 1 := rfl

/-- What holds before lane `k`. -/
structure LInv (L : Nat) (σ : State) (k : Nat) (s : State) : Prop where
  base : Base L σ s
  s3 : s.gpr .s3 = laneP σ k
  mid : Cont s.mem (W σ + BitVec.ofNat 64 oMid) (hvB (midHV σ)) 32
  pad : PadOk σ s.mem
  lanes : ∀ k', k ≤ k' → k' < L → ∀ j < str σ,
    s.mem (laneP σ k' + BitVec.ofNat 64 j) = σ.mem (laneP σ k' + BitVec.ofNat 64 j)
  done : ∀ k' < k, Spec.Sha3.bytesAt s.mem (outAt σ k') 16 = sha2Th (key σ 16) (msg σ k') 16

theorem key_length : (key σ 16).length = 16 := by simp [key, Spec.Sha3.bytesAt]

/-- The blocks hold `tail X` of message `k`, from the bytes the lane stored
and the padding. -/
theorem blocks_tail (hp : Thash4Pre sha2Fam L 16 σ) {m : Mem} {k : Nat}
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

theorem lane_ok (hp : Thash4Pre sha2Fam L 16 σ) {k : Nat} (hk4 : k < L) {s : State}
    (h : LInv L σ k s) : WP isa lane s (LInv L σ (k + 1)) := by
  have hd := dims hp
  have hW := hd.work_fit
  simp only [workLen] at hW
  have hn := hd.nb_hi
  have hl0 := hd.len_lo
  have hl1 := hd.len_hi
  have hls := hd.len_str
  have hs := hd.str_lo
  have hX := length_msg (σ := σ) k
  have o₁ : oSt = 704 := rfl
  have o₂ : oMid = 1408 := rfl
  have o₃ : oBuf = 0 := rfl
  have o₄ : oSave = 848 := rfl
  have o₅ : oScr = 768 := rfl
  unfold lane laneHead
  -- the hash value after the key's block, and `ADRSᶜ`
  refine WP.seq (WP.block_append (WP.mono (midCopy_ok hp h.base h.mid 4 (Nat.le_refl _)) fun t₁ ⟨k₁, c₁, f₁⟩ => ?_))
  have hl₁ : ∀ j < len σ, t₁.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j) :=
    fun j hj => by rw [k₁.lane hp hk4 (by omega), h.lanes k (Nat.le_refl _) hk4 j (by omega)]
  refine WP.mono (adrsC_ok hp k₁.base hk4 (by rw [k₁.s3, h.s3]) hl₁ 22 (Nat.le_refl _)) fun t₂ ⟨k₂, c₂, f₂⟩ => ?_
  have hl₂ : ∀ j < len σ, t₂.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j) :=
    fun j hj => by rw [k₂.lane hp hk4 (by omega), hl₁ j hj]
  -- `M`
  refine WP.seq (WP.mono (msgCopy_ok hp k₂.base hk4 (by rw [k₂.s3, k₁.s3, h.s3]) hl₂ c₂) fun t₃ ⟨k₃, c₃, f₃⟩ => ?_)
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
  refine WP.seq (WP.seq (wp_addi (by decide) fun t₄ u₄ => wp_addi (by decide) fun t₅ u₅ => wp_mv fun t₆ u₆ =>
    wp_addi (by decide) fun t₇ u₇ => WP.block_nil ?_))
  have b₇ := (((k₃.base.upd u₄ (by decide)).upd u₅ (by decide)).upd u₆ (by decide)).upd u₇ (by decide)
  have hm₇ : t₇.mem = t₃.mem := by rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem]
  have h2₃ := k₃.base.s2
  refine WP.mono (call_ok hp b₇ (st := oSt) (buf := oBuf) (n := nb σ) (by decide) (by omega) (by omega)
    (by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, h2₃])
    (by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), h2₃])
    (by rw [u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), k₃.base.s6])
    (by rw [u₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), h2₃]))
    fun t₈ ⟨b₈, g₈, e₈, f₈⟩ => ?_
  have hst₈ : md.stateAt t₈.mem (W σ + BitVec.ofNat 64 oSt) = md.compressList (midHV σ) (tail (msg σ k)) (nb σ) := by
    rw [e₈, hm₇, show md.stateAt t₃.mem (W σ + BitVec.ofNat 64 oSt) = midHV σ from stateAt_of_cont cst₃]
    exact blocks_tail hp c₃ pad₃
  have s3₈ : t₈.gpr .s3 = laneP σ k := by
    rw [g₈ _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), k₃.s3, k₂.s3, k₁.s3, h.s3]
  -- the output
  rw [show (out : List Instr) = (List.range 4).flatMap (fun i => (.load .w .t0 .s2 (oSt + 4 * i) : Instr) ::
    Impl.Words.RISCV64.storeBE 4 .t0 .t1 .s3 (48 + 4 * i)) ++ [.add .s3 .s3 .s4] from rfl]
  refine WP.block_append (WP.mono (out_ok hp hk4 s3₈ b₈.s2 b₈.wr b₈.rd 4 (Nat.le_refl _))
    fun t₉ ⟨g₉, r₉, w₉, sp₉, c₉, f₉⟩ => wp_add fun t₁₀ u₁₀ => WP.block_nil ?_)
  -- memory from `s` to `t₉`, away from the lane's output and its blocks
  have w₉' : ∀ q, (oSt + 32 ≤ q ∨ q < oSt) → len σ - 26 ≤ q → (q < oScr ∨ oScr + 80 ≤ q) → q < workLen →
      t₉.mem (W σ + BitVec.ofNat 64 q) = s.mem (W σ + BitVec.ofNat 64 q) := fun q a b c d => by
    rw [f₉ _ fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact nc_work_out hp hk4 d,
      f₈ _ fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact nc_work_work hp (by omega) (by simp only [workLen]; omega) d
        · exact nc_work_work hp (by omega) (by simp only [workLen]; omega) d, hm₇, nc₃ q a b d]
  have l₉ : ∀ k', k' < L → k' ≠ k → ∀ j < str σ,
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
  have b₉ : Base L σ t₉ := by
    refine ⟨by rw [r₉, b₈.rd], by rw [w₉, b₈.wr], by rw [sp₉, b₈.sp], by rw [g₉ _ (by decide) (by decide), b₈.s2],
      by rw [g₉ _ (by decide) (by decide), b₈.s4], by rw [g₉ _ (by decide) (by decide), b₈.s5],
      by rw [g₉ _ (by decide) (by decide), b₈.s6],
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
  · rw [u₁₀.gpr, g₉ _ (by decide) (by decide), g₉ _ (by decide) (by decide), s3₈, b₈.s4, laneP_succ]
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
      rw [e, ← digest_take16, hst₈, midHV_eq, sha2Th_blocks (key σ 16) (msg σ k') (by rw [hX]; omega), hX]

theorem lanes_ok (hp : Thash4Pre sha2Fam L 16 σ) : ∀ (r k : Nat), k + r ≤ L → ∀ s, LInv L σ k s →
    WP isa (lanes r) s (LInv L σ (k + r))
  | 0, k, _, s, h => WP.block_nil h
  | 1, k, hk, s, h => lane_ok hp (by omega) h
  | r + 2, k, hk, s, h => WP.seq (WP.mono (lane_ok hp (k := k) (by omega) h) fun t ht => by
      have := lanes_ok hp (r + 1) (k + 1) (by omega) t ht
      rwa [show k + 1 + (r + 1) = k + (r + 2) by omega] at this)

/-! ## The invariant before lane 0 -/

theorem nc_base (p : Addr) {k q : Nat} (h : k ≤ q) (hq : q < 2 ^ 64) :
    ¬ (⟨p, k⟩ : Region).Contains (p + BitVec.ofNat 64 q) 1 := by
  simp only [Region.Contains]; rw [Mem.sub_ofNat_toNat p hq]; omega

theorem nc_lane_W (hp : Thash4Pre sha2Fam L 16 σ) {k j : Nat} (hk : k < L) (hj : j < str σ) {n : Nat}
    (h : n ≤ workLen) : ¬ (⟨W σ, n⟩ : Region).Contains (laneP σ k + BitVec.ofNat 64 j) 1 := by
  have hd := dims hp
  have hl := hd.lanes_fit
  have h2 := kstr_le (σ := σ) hk
  intro hc
  have hin : (⟨σ.gpr .a0, L * str σ⟩ : Region).Contains (laneP σ k + BitVec.ofNat 64 j) 1 := by
    rw [laneP_off]; exact Offset.contains_base _ (by omega) (by omega)
  exact hp.lanes_work _ hin (Region.sub_prefix (base := W σ) h _ hc)

theorem start_ok (hp : Thash4Pre sha2Fam L 16 σ) {X : Prog isa} {Q : State → Prop}
    (kk : ∀ t, LInv L σ 0 t → WP isa X t Q) :
    WP isa (.seq (.block (save ++ args)) (.seq padding X)) σ Q := by
  have hd := dims hp
  have hW := hd.work_fit
  simp only [workLen] at hW
  have o₂ : oMid = 1408 := rfl
  have o₃ : oBuf = 0 := rfl
  refine WP.seq (WP.mono (pro_ok hp) fun t₀ hP => ?_)
  refine WP.seq (WP.mono (padding_ok hp hP.base) fun t₆ ⟨b₆, s3₆, pad₆, f₆⟩ => kk t₆ ?_)
  have F : Frame [⟨W σ, workUsed⟩] σ.mem t₆.mem :=
    hP.frame.trans (f₆.sub fun r hr => ⟨⟨W σ, workUsed⟩, List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub_base _ (by simp only [workUsed]; omega)⟩)
  have hmid : Cont σ.mem (W σ + BitVec.ofNat 64 oMid) (hvB (midHV σ)) 32 := cont_of_stateAt hp.ready
  refine ⟨b₆, by rw [s3₆, hP.s3], fun j hj => ?_, pad₆, fun k' _ hk' j hj => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rw [F _ fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [add_ofNat (W σ) oMid j]
      exact nc_base _ (by simp only [workUsed]; omega) (by omega)]
    exact hmid j hj
  · exact F _ fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact nc_lane_W hp hk' hj (by simp only [workUsed, workLen] <;> omega)

/-! ## `thash` -/

theorem restore_eq : restore = [.load .d .s3 .s2 (oSave + 8 * 1), .load .d .s4 .s2 (oSave + 8 * 2),
    .load .d .s5 .s2 (oSave + 8 * 3), .load .d .s6 .s2 (oSave + 8 * 4), .load .d .ra .s2 (oSave + 8 * 5),
    .load .d .s2 .s2 oSave] := rfl

theorem correct (hp : Thash4Pre sha2Fam L 16 σ) :
    WP isa (thash L) σ fun s' => abiPreserved σ s' ∧ (thash4Contract sha2Fam L 16).post σ s' := by
  have hW := (dims hp).work_fit
  simp only [workLen] at hW
  have o : oSave = 848 := rfl
  unfold thash
  refine start_ok hp fun t₀ h₀ => ?_
  refine WP.seq (WP.mono (lanes_ok hp L 0 (by omega) t₀ h₀) fun t₄ h₄ => ?_)
  rw [Nat.zero_add] at h₄
  have hb := h₄.base
  have hin : ∀ i < 6, InRegions (t₄.rd ++ t₄.wr) (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 8 := fun i hi => by
    rw [hb.rd, hb.wr]; exact rw_work hp rfl (by simp only [workLen]; omega)
  have hal : ∀ i < 6, (W σ + BitVec.ofNat 64 (oSave + 8 * i)).toNat % 8 = 0 := fun i hi =>
    w_al_off hp (by simp only [workLen]; omega) (by decide) (by omega)
  rw [restore_eq]
  refine wp_ld (by decide) (by rw [hb.s2]) (hal 1 (by decide)) (hin 1 (by decide)) fun u₁ v₁ => ?_
  refine wp_ld (by decide) (by rw [v₁.other _ (by decide), hb.s2]) (hal 2 (by decide))
    (by rw [v₁.rd, v₁.wr]; exact hin 2 (by decide)) fun u₂ v₂ => ?_
  refine wp_ld (by decide) (by rw [v₂.other _ (by decide), v₁.other _ (by decide), hb.s2]) (hal 3 (by decide))
    (by rw [v₂.rd, v₂.wr, v₁.rd, v₁.wr]; exact hin 3 (by decide)) fun u₃ v₃ => ?_
  refine wp_ld (by decide) (by rw [v₃.other _ (by decide), v₂.other _ (by decide), v₁.other _ (by decide),
      hb.s2]) (hal 4 (by decide)) (by rw [v₃.rd, v₃.wr, v₂.rd, v₂.wr, v₁.rd, v₁.wr]; exact hin 4 (by decide))
    fun u₄ v₄ => ?_
  refine wp_ld (by decide) (by rw [v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide),
      v₁.other _ (by decide), hb.s2]) (hal 5 (by decide))
    (by rw [v₄.rd, v₄.wr, v₃.rd, v₃.wr, v₂.rd, v₂.wr, v₁.rd, v₁.wr]; exact hin 5 (by decide)) fun u₅ v₅ => ?_
  have hin0 : InRegions (t₄.rd ++ t₄.wr) (W σ + BitVec.ofNat 64 oSave) 8 := by
    rw [hb.rd, hb.wr]; exact rw_work hp rfl (by simp only [workLen]; omega)
  refine wp_ld (a := W σ + BitVec.ofNat 64 oSave) (by decide)
    (by rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide),
      v₂.other _ (by decide), v₁.other _ (by decide), hb.s2]) (hal 0 (by decide))
    (by rw [v₅.rd, v₅.wr, v₄.rd, v₄.wr, v₃.rd, v₃.wr, v₂.rd, v₂.wr, v₁.rd, v₁.wr]; exact hin0)
    fun u₆ v₆ => WP.block_nil ?_
  have m₅ : u₅.mem = t₄.mem := by rw [v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem]
  have m₆ : u₆.mem = t₄.mem := by rw [v₆.mem, m₅]
  refine ⟨⟨fun r hr => ?_, by rw [v₆.sp, v₅.sp, v₄.sp, v₃.sp, v₂.sp, v₁.sp, hb.sp], ?_⟩,
    fun k hk => ?_, by rw [m₆]; exact hb.frame⟩
  · simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (rw [v₆.gpr, m₅, show W σ + BitVec.ofNat 64 oSave = W σ + BitVec.ofNat 64 (oSave + 8 * 0) from rfl,
          hb.saved 0 (by decide)]; rfl)
      | (rw [v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide),
          v₂.other _ (by decide), v₁.gpr, hb.saved 1 (by decide)]; rfl)
      | (rw [v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr,
          v₁.mem, hb.saved 2 (by decide)]; rfl)
      | (rw [v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.gpr, v₂.mem, v₁.mem,
          hb.saved 3 (by decide)]; rfl)
      | (rw [v₆.other _ (by decide), v₅.other _ (by decide), v₄.gpr, v₃.mem, v₂.mem, v₁.mem,
          hb.saved 4 (by decide)]; rfl)
      | (rw [v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide),
          v₂.other _ (by decide), v₁.other _ (by decide)]; exact hb.others _ (by decide))
  · rw [v₆.other _ (by decide), v₅.gpr, v₄.mem, v₃.mem, v₂.mem, v₁.mem, hb.saved 5 (by decide)]; rfl
  · rw [m₆]; exact h₄.done k hk

/-! ## `prep` -/

section Prep

/-- A byte at an offset of a region `[p + d, p + d + n)` is in `[p, p + k)`. -/
theorem contains_of_off {p x : Addr} {d n k : Nat} (h : (x - (p + BitVec.ofNat 64 d)).toNat < n) (hk : d + n ≤ k)
    (hd : d + n ≤ 2 ^ 64) : (⟨p, k⟩ : Region).Contains x 1 := by
  have := x.isLt; have := p.isLt
  simp only [Region.Contains, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  omega

theorem contains_add8 {r : Region} {a : Addr} (h : r.Contains a 16) : r.Contains (a + BitVec.ofNat 64 8) 8 := by
  have := a.isLt; have := r.base.isLt
  simp only [Region.Contains, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  omega

theorem cont_writeW32 {m : Mem} {B : Addr} {f : Nat → Byte} {o : Nat} {v : BitVec 32}
    (hc : Cont m B f o) (hfit : o + 4 < 2 ^ 64)
    (hv : ∀ i < 4, v.extractLsb' (8 * i) 8 = f (o + i)) :
    Cont (m.writeW (B + BitVec.ofNat 64 o) v) B f (o + 4) :=
  cont_write (w := 4) (v := v.setWidth (8 * (32 / 8))) hc (by omega) (by omega) hfit fun i hi _ => by
    rw [← hv i hi]; rfl

theorem cont_writeW64_0 {m : Mem} {B : Addr} {f : Nat → Byte} {k : Nat} {v : BitVec 64} (hk : k ≤ 8)
    (hv : ∀ i < 8, i < k → v.extractLsb' (8 * i) 8 = f i) : Cont (m.writeW B v) B f k := by
  have := cont_writeW64 (m := m) (B := B) (f := f) (o := 0) (k := k) (v := v) (cont_zero _ _ _) (Nat.zero_le _)
    (by omega) (by decide) fun i hi hik => by rw [Nat.zero_add] at hik ⊢; exact hv i hi hik
  rwa [BitVec.add_zero] at this

theorem h0_getD : ∀ i < 8, Spec.Sha256.H0[i]! = Spec.Sha256.H0.toList.getD i 0 := by decide

/-- The key's block: the key, then zeros. -/
abbrev keyB (m : Mem) (K : Addr) : List Byte :=
  Spec.Sha3.bytesAt m K 16 ++ Spec.SlhDsa.toByte 0 (64 - (Spec.Sha3.bytesAt m K 16).length)

theorem keyB_lo (m : Mem) (K : Addr) {j : Nat} (hj : j < 16) : (keyB m K).getD j 0 = m (K + BitVec.ofNat 64 j) := by
  simp [keyB, Spec.Sha3.bytesAt, List.getD_eq_getElem?_getD, List.getElem?_append_left, hj]

theorem keyB_hi (m : Mem) (K : Addr) {j : Nat} (h₁ : 16 ≤ j) (h₂ : j < 64) : (keyB m K).getD j 0 = 0 := by
  have e : (Spec.Sha3.bytesAt m K 16).length = 16 := by simp [Spec.Sha3.bytesAt]
  rw [keyB, e, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [e]; exact h₁), e]
  simp [Spec.SlhDsa.toByte, show j - 16 < 48 by omega]

variable {w key : Reg} {s : State} {W K : Addr}

/-- What `prep` keeps, from `s`. -/
structure PKeep (w : Reg) (W : Addr) (s t : State) : Prop where
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  pres : ∀ r ∈ preserved, t.gpr r = s.gpr r
  w : t.gpr w = W
  frame : Frame [⟨W + BitVec.ofNat 64 oKey, 64⟩, ⟨W + BitVec.ofNat 64 oMid, 32⟩] s.mem t.mem

theorem PKeep.upd {t u : State} (h : PKeep w W s t) {d : Reg} {v : BitVec 64} (hu : Upd t u d v)
    (hd : d ∉ preserved) (hw : w ≠ d) : PKeep w W s u :=
  ⟨by rw [hu.rd, h.rd], by rw [hu.wr, h.wr], by rw [hu.sp, h.sp],
    fun r hr => by rw [hu.other r fun e => hd (e ▸ hr), h.pres r hr], by rw [hu.other _ hw, h.w],
    by rw [hu.mem]; exact h.frame⟩

theorem PKeep.store {t u : State} (h : PKeep w W s t) {d n : Nat} {v : BitVec n} (hW : W.toNat + workLen ≤ 2 ^ 64)
    (hd : (oKey ≤ d ∧ d + n / 8 ≤ oKey + 64) ∨ (oMid ≤ d ∧ d + n / 8 ≤ oMid + 32))
    (hu : Mupd t u (t.mem.writeW (W + BitVec.ofNat 64 d) v)) : PKeep w W s u := by
  have o₁ : oKey = 640 := rfl
  have o₂ : oMid = 1408 := rfl
  have hW' : W.toNat + 1440 ≤ 2 ^ 64 := hW
  refine ⟨by rw [hu.rd, h.rd], by rw [hu.wr, h.wr], by rw [hu.sp, h.sp], fun r hr => by rw [hu.gpr, h.pres r hr],
    by rw [hu.gpr, h.w], ?_⟩
  rw [hu.mem]
  rcases hd with hd | hd
  · exact h.frame.writeW (List.mem_cons_self ..) _ (Offset.contains _ hd.1 (by omega) (by omega))
  · exact h.frame.writeW (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ (Offset.contains _ hd.1 (by omega) (by omega))

theorem work_in {W : Addr} {rs : List Region} (hm : (⟨W, workLen⟩ : Region) ∈ rs) (hW : W.toNat + workLen ≤ 2 ^ 64)
    {d n : Nat} (h : d + n ≤ workLen) : InRegions rs (W + BitVec.ofNat 64 d) n :=
  ⟨_, hm, Offset.contains_base _ h (by have : W.toNat + 1440 ≤ 2 ^ 64 := hW; simp only [workLen] at h; omega)⟩

theorem work_al {W : Addr} (hW : W.toNat + workLen ≤ 2 ^ 64) (h8 : W.toNat % 8 = 0) {d a : Nat} (hd : d < workLen)
    (ha : 8 % a = 0) (hda : d % a = 0) : (W + BitVec.ofNat 64 d).toNat % a = 0 := by
  refine al_off (by simp only [workLen] at hd hW; omega) ?_ hda
  rw [← Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero ha), h8, Nat.zero_mod]

/-- The zeros after the key in the key's block. -/
theorem zeros_ok (hW : W.toNat + workLen ≤ 2 ^ 64) (h8 : W.toNat % 8 = 0) (hm : (⟨W, workLen⟩ : Region) ∈ s.wr)
    {f : Nat → Byte} (hf : ∀ j, 16 ≤ j → j < 64 → f j = 0) {t : State} (ht : PKeep w W s t)
    (h0 : t.gpr .t0 = 0) (hc : Cont t.mem (W + BitVec.ofNat 64 oKey) f 16) :
    ∀ i ≤ 6, WP isa (.block ((List.range i).map fun i => .store .d .t0 w (oKey + 16 + 8 * i))) t
      (fun u => PKeep w W s u ∧ u.gpr .t0 = 0 ∧ Cont u.mem (W + BitVec.ofNat 64 oKey) f (16 + 8 * i)) := by
  have o₁ : oKey = 640 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨ht, h0, hc⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun u ⟨k, z, c⟩ => ?_)
    refine wp_sd (a := W + BitVec.ofNat 64 oKey + BitVec.ofNat 64 (16 + 8 * i)) (by omega)
      (by rw [k.w, add_ofNat, Nat.add_assoc])
      (by rw [add_ofNat]; exact work_al hW h8 (by simp only [workLen]; omega) (by decide) (by omega))
      (by rw [k.wr, add_ofNat]; exact work_in hm hW (by simp only [workLen]; omega))
      fun u₂ v₂ => WP.block_nil ⟨k.store (d := oKey + (16 + 8 * i)) (n := 64) hW (.inl ⟨by omega, by omega⟩)
        (by rw [← add_ofNat]; exact v₂), by rw [v₂.gpr, z], ?_⟩
    rw [v₂.mem, show 16 + 8 * (i + 1) = 16 + 8 * i + 8 by omega]
    refine cont_writeW64 c (by omega) (by omega) (by omega) fun j hj _ => ?_
    rw [z, hf _ (by omega) (by omega)]; simp

/-- The initial hash value to `work[MID]`. -/
theorem h0_ok (hW : W.toNat + workLen ≤ 2 ^ 64) (h8 : W.toNat % 8 = 0) (hm : (⟨W, workLen⟩ : Region) ∈ s.wr)
    (hw0 : w ≠ .t0) {t : State} (ht : PKeep w W s t) :
    ∀ i ≤ 8, WP isa (.block ((List.range i).flatMap fun i =>
        VG.Impl.Words.RISCV64.li32 .t0 Spec.Sha256.H0[i]! ++ ([.store .w .t0 w (oMid + 4 * i)] : List Instr))) t
      (fun u => PKeep w W s u ∧ Frame [⟨W + BitVec.ofNat 64 oMid, 32⟩] t.mem u.mem ∧
        Cont u.mem (W + BitVec.ofNat 64 oMid) (hvB Spec.Sha256.H0) (4 * i)) := by
  have o₂ : oMid = 1408 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨ht, Frame.refl _ _, cont_zero _ _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun u ⟨k, fr, c⟩ => ?_)
    refine WP.block_append (WP.mono (VG.RISCV64.ByteLoad.li32_ok _) fun u₁ e₁ => ?_)
    subst e₁
    have k₁ := k.upd (Upd.write u .t0 (sext32 Spec.Sha256.H0[i]!)) (by decide) hw0
    refine wp_sw (a := W + BitVec.ofNat 64 oMid + BitVec.ofNat 64 (4 * i)) (by omega)
      (by rw [k₁.w, add_ofNat])
      (by rw [add_ofNat]; exact work_al hW h8 (by simp only [workLen]; omega) (by decide) (by omega))
      (by rw [k₁.wr, add_ofNat]; exact work_in hm hW (by simp only [workLen]; omega))
      fun u₂ v₂ => WP.block_nil ⟨k₁.store (d := oMid + 4 * i) (n := 32) hW (.inr ⟨by omega, by omega⟩)
        (by rw [← add_ofNat]; exact v₂), ?_, ?_⟩
    · rw [v₂.mem]
      exact fr.writeW (List.mem_singleton_self _) _ (by
        rw [add_ofNat]; exact Offset.contains W (e := oMid) (d := oMid + 4 * i) (n := 32 / 8) (k := 32) (by omega)
          (by omega) (by simp only [workLen] at hW; omega))
    · rw [v₂.mem, show 4 * (i + 1) = 4 * i + 4 by omega]
      refine cont_writeW32 c (by omega) fun j hj => ?_
      rw [VG.RISCV64.RegUpd.gpr_write_self, VG.RISCV64.lo32_sext, hvB, h0_getD i (by omega),
        show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega]

/-- `Thash4Sha2.prep w key`, from a state where `w` holds the address `W` of
`work` (8-byte aligned, writable, `workLen` bytes) and `key` the address `K`
of the 16 bytes of `PK.seed` (8-byte aligned, readable, outside `work`):
afterwards `work[MID]` holds `midOf` of the key (`sha2Fam.Ready`), memory
changed only in `work`'s key block, `MID` and compression scratch space, and
the calling convention's registers (`preserved`, `sp`) kept. -/
theorem prep_ok (hw : s.gpr w = W) (hk : s.gpr key = K) (hW : W.toNat + workLen ≤ 2 ^ 64) (h8 : W.toNat % 8 = 0)
    (hK8 : K.toNat % 8 = 0) (hm : (⟨W, workLen⟩ : Region) ∈ s.wr) (hkr : InRegions (s.rd ++ s.wr) K 16)
    (hd : Region.Disjoint ⟨K, 16⟩ ⟨W, workLen⟩)
    (hw0 : w ≠ .t0) (hwa0 : w ≠ .a0) (hwa1 : w ≠ .a1) (hwa2 : w ≠ .a2) (hk0 : key ≠ .t0) {Q : State → Prop}
    (hQ : ∀ t, t.rd = s.rd → t.wr = s.wr → t.sp = s.sp → (∀ r ∈ preserved, t.gpr r = s.gpr r) →
      Frame [⟨W + BitVec.ofNat 64 oKey, 64⟩, ⟨W + BitVec.ofNat 64 oMid, 32⟩, ⟨W + BitVec.ofNat 64 oScr, 80⟩]
        s.mem t.mem →
      sha2Fam.Ready t.mem W (Spec.Sha3.bytesAt s.mem K 16) → Q t) :
    WP isa (prep w key) s Q := by
  have o₁ : oKey = 640 := rfl
  have o₂ : oMid = 1408 := rfl
  have o₅ : oScr = 768 := rfl
  have hW' := hW
  simp only [workLen] at hW'
  obtain ⟨rk, hrk, ck⟩ := hkr
  have k₀ : PKeep w W s s := ⟨rfl, rfl, rfl, fun _ _ => rfl, hw, Frame.refl _ _⟩
  have K8 : (K + BitVec.ofNat 64 8).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold prep keyBlock
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine WP.seq ?_
  -- the key
  refine wp_ld (a := K) (by decide) (by rw [hk]; exact BitVec.add_zero K) hK8
    ⟨rk, hrk, by simp only [Region.Contains] at ck ⊢; omega⟩ fun t₁ u₁ => ?_
  have k₁ := k₀.upd u₁ (by decide) hw0
  refine wp_sd (a := W + BitVec.ofNat 64 oKey) (by decide) (by rw [k₁.w])
    (work_al hW h8 (by simp only [workLen]; omega) (by decide) (by decide))
    (by rw [u₁.wr]; exact work_in hm hW (by simp only [workLen]; omega)) fun t₂ u₂ => ?_
  have k₂ := k₁.store (d := oKey) (n := 64) hW (.inl ⟨by omega, by omega⟩) u₂
  have hK2 : t₂.mem.readW (K + BitVec.ofNat 64 8) 64 = s.mem.readW (K + BitVec.ofNat 64 8) 64 := by
    rw [u₂.mem, u₁.mem, Mem.readW_writeW_sep (fun x h₁ h₂ => hd x (contains_of_off (d := 8) (n := 8) h₁
      (by omega) (by omega)) (contains_of_off (d := oKey) (n := 8) h₂ (by simp only [workLen]; omega) (by omega)))
      (by decide)]
  refine wp_ld (a := K + BitVec.ofNat 64 8) (by decide) (by rw [u₂.gpr, u₁.other _ hk0, hk]) K8
    (by rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact ⟨rk, hrk, contains_add8 ck⟩) fun t₃ u₃ => ?_
  have k₃ := k₂.upd u₃ (by decide) hw0
  refine wp_sd (a := W + BitVec.ofNat 64 oKey + BitVec.ofNat 64 8) (by decide) (by rw [k₃.w, add_ofNat])
    (by rw [add_ofNat]; exact work_al hW h8 (by simp only [workLen]; omega) (by decide) (by decide))
    (by rw [k₃.wr, add_ofNat]; exact work_in hm hW (by simp only [workLen]; omega)) fun t₄ u₄ => ?_
  have k₄ := k₃.store (d := oKey + 8) (n := 64) hW (.inl ⟨by omega, by omega⟩) (by rw [← add_ofNat]; exact u₄)
  have c₂ : Cont t₂.mem (W + BitVec.ofNat 64 oKey) (fun j => (keyB s.mem K).getD j 0) 8 := by
    rw [u₂.mem, u₁.gpr]
    exact cont_writeW64_0 (by decide) fun j hj _ => by rw [byte_readW64 _ _ hj, keyB_lo _ _ (by omega)]
  have c₄ : Cont t₄.mem (W + BitVec.ofNat 64 oKey) (fun j => (keyB s.mem K).getD j 0) 16 := by
    rw [u₄.mem, u₃.gpr, hK2]
    exact cont_writeW64 (o := 8) (k := 16) (by rw [u₃.mem]; exact c₂) (by omega) (by omega) (by omega)
      fun j hj _ => by rw [byte_readW64 _ _ hj, keyB_lo _ _ (by omega), add_ofNat]
  refine wp_li (by decide) fun t₅ u₅ => ?_
  have k₅ := k₄.upd u₅ (by decide) hw0
  -- the zeros, then `H0`
  refine WP.block_append (WP.mono (zeros_ok hW h8 hm (f := fun j => (keyB s.mem K).getD j 0)
    (fun j h₁ h₂ => keyB_hi _ _ h₁ h₂) k₅ (by rw [u₅.gpr]; rfl) (by rw [u₅.mem]; exact c₄) 6 (Nat.le_refl _))
    fun t₆ ⟨k₆, _, c₆⟩ => ?_)
  refine WP.block_append (WP.mono (h0_ok hW h8 hm hw0 k₆ 8 (Nat.le_refl _)) fun t₇ ⟨k₇, f₇, c₇⟩ => ?_)
  -- the arguments
  refine wp_addi (by decide) fun t₈ u₈ => wp_addi (by decide) fun t₉ u₉ => wp_li (by decide) fun t₁₀ u₁₀ =>
    wp_addi (by decide) fun t₁₁ u₁₁ => WP.block_nil ?_
  have k₁₀ := ((k₇.upd u₈ (by decide) hwa0).upd u₉ (by decide) hwa1).upd u₁₀ (by decide) hwa2
  have hw₉ : t₉.gpr w = W := by rw [u₉.other _ hwa1, u₈.other _ hwa0, k₇.w]
  have ha0 : t₁₁.gpr .a0 = W + BitVec.ofNat 64 oMid := by
    rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.gpr, k₇.w]
  have ha1 : t₁₁.gpr .a1 = W + BitVec.ofNat 64 oKey := by
    rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.gpr, u₈.other _ hwa0, k₇.w]
  have ha2 : t₁₁.gpr .a2 = BitVec.ofNat 64 1 := by rw [u₁₁.other _ (by decide), u₁₀.gpr]
  have ha3 : t₁₁.gpr .a3 = W + BitVec.ofNat 64 oScr := by rw [u₁₁.gpr, k₁₀.w]
  have hm₁₁ : (⟨W, workLen⟩ : Region) ∈ t₁₁.wr := by rw [u₁₁.wr, k₁₀.wr]; exact hm
  have hcov : ∀ r ∈ [(⟨W + BitVec.ofNat 64 oKey, 64 * 1⟩ : Region)] ++ [(⟨W + BitVec.ofNat 64 oMid, 32⟩ : Region),
      ⟨W + BitVec.ofNat 64 oScr, 80⟩], ∃ r' ∈ t₁₁.wr, ∃ off, r.base = r'.base + BitVec.ofNat 64 off ∧
      off + r.len ≤ r'.len := by
    intro r hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, hm₁₁, oKey, rfl, by simp only [workLen]; omega⟩
    · exact ⟨_, hm₁₁, oMid, rfl, by simp only [workLen]; omega⟩
    · exact ⟨_, hm₁₁, oScr, rfl, by simp only [workLen]; omega⟩
  refine compress_call ha0 ha1 ha2 ha3 (by decide)
    (Offset.disjoint _ (by omega) (by omega) (by omega)) (Offset.disjoint _ (by omega) (by omega) (by omega))
    (Offset.disjoint _ (by omega) (by omega) (by omega))
    (Covers.of_sub fun r hr => by
      obtain ⟨r', hr', off, e, h⟩ := hcov r hr; exact ⟨r', List.mem_append_right _ hr', off, e, h⟩)
    (Covers.of_sub fun r hr => hcov r (List.mem_append_right _ hr))
    fun t hrd hwr hsp hf hcs hpost => hQ t (by rw [hrd, u₁₁.rd, k₁₀.rd]) (by rw [hwr, u₁₁.wr, k₁₀.wr])
      (by rw [hsp, u₁₁.sp, k₁₀.sp])
      (fun r hr => by rw [hcs r hr, u₁₁.other r (by rintro rfl; revert hr; decide), k₁₀.pres r hr]) ?_ ?_
  · have f₁ : Frame [⟨W + BitVec.ofNat 64 oKey, 64⟩, ⟨W + BitVec.ofNat 64 oMid, 32⟩,
        ⟨W + BitVec.ofNat 64 oScr, 80⟩] s.mem t₁₁.mem := by
      rw [u₁₁.mem]
      exact k₁₀.frame.sub fun r hr => ⟨r, by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp, fun _ h => h⟩
    exact f₁.trans (hf.sub fun r hr => ⟨r, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp, fun _ h => h⟩)
  · have hm₁₁' : t₁₁.mem = t₇.mem := by rw [u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem]
    show Spec.Sha256.stateAt t.mem (W + BitVec.ofNat 64 oMid) = midOf _
    rw [hpost, hm₁₁', stateAt_of_cont c₇]
    exact md.compressBlocks_eq (n := 1) (xs := keyB s.mem K) fun j hj => by
      rw [add_ofNat, f₇ _ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact not_contains_off W (by omega) (by omega) (by omega) (by omega), ← add_ofNat]
      exact c₆ j (by omega)
end Prep

end VG.Proof.SlhDsa.RISCV64.Thash4Sha2
