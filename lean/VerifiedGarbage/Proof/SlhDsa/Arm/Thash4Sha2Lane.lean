module

public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Sha2Build
public import VerifiedGarbage.Proof.Sha256.Md
public import VerifiedGarbage.Proof.Sha256.Arm.Contract
public import VerifiedGarbage.Proof.Framework.Arm.Call
public import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Arm.Reduce
import VerifiedGarbage.Proof.Framework.Arm.Bytes
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Sha256.Arm.Compress
import VerifiedGarbage.Proof.Sha256.Arm.Stream.Md

/-!
# SLH-DSA on ARMv7: SHA2's `thash4`, a call of the compression function and a lane

A call of the compression function (`call_ok`, from its contract, with its
arguments `CallArgs`), and the pieces of a lane: its hash value and blocks
(`head_ok`, `msgCopy_ok`), after which the blocks hold the bytes of `tail X`
(`tb X`, `Proof/SlhDsa/Thash4Sha2Spec.lean`), the call, and its output
(`out_ok`). Each piece goes from a predicate on its state to the next
(`LInv`, `L1`, …), which `Thash4Sha2Correct` chains and the constant-time
proof relates in two runs.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Thash4Sha2

open VG VG.Arm VG.Arm.Steps VG.Arm.RegUpd
open VG.Impl.SlhDsa.Arm.Thash4Sha2 (oBuf oSt oMid oScr oSave saved compressAt laneHead msgCopy out)
open VG.Impl.SlhDsa.Arm (copyWords lea)
open VG.Proof.SlhDsa.Thash4Sha2 (nbOf tb tail tail_getD sha2Th_blocks)
open VG.Proof.SlhDsa.Arm (sha2Fam Thash4Pre thash4Changes workLen workUsed key msg)
open VG.Proof.Sha256 (md)

variable {σ : State}

/-! ## A call of the compression function -/

theorem toNat_W (hp : Thash4Pre sha2Fam 16 σ) {d : Nat} (h : d < 1024) :
    (W σ + BitVec.ofNat 32 d).toNat = (W σ).toNat + d := by
  have := (dims hp).work_fit
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := d) (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The arguments of a call of the compression function on the hash value at
`work[st]` and the `n` blocks at `work[buf]`, with its scratch space at
`work[SCR]`. -/
structure CallArgs (σ : State) (st buf n : Nat) (s : State) : Prop where
  base : Base σ s
  r0 : s.gpr .r0 = W σ + BitVec.ofNat 32 st
  r1 : s.gpr .r1 = W σ + BitVec.ofNat 32 buf
  r2 : s.gpr .r2 = BitVec.ofNat 32 n
  r3 : s.gpr .r3 = W σ + BitVec.ofNat 32 oScr

/-- What the compression function reads. -/
abbrev callRd (σ : State) (buf n : Nat) : List Region := [⟨WA σ + BitVec.ofNat 64 buf, 64 * n⟩]
/-- What it writes. -/
abbrev callWr (σ : State) (st : Nat) : List Region :=
  [⟨WA σ + BitVec.ofNat 64 st, 32⟩, ⟨WA σ + BitVec.ofNat 64 oScr, 112⟩]

theorem oScr_eq : oScr = 768 := rfl

theorem callArgs_pre (hp : Thash4Pre sha2Fam 16 σ) {st buf n : Nat} {s : State} (h : CallArgs σ st buf n s)
    (hst : st + 32 ≤ 768) (hbuf : buf + 64 * n ≤ 768) (hsep : st + 32 ≤ buf ∨ buf + 64 * n ≤ st) :
    Proof.Sha256.compressArm.pre (s.callEntry.withRegions (callRd σ buf n) (callWr σ st)) ∧
      Covers (callRd σ buf n ++ callWr σ st) (s.rd ++ s.wr) ∧ Covers (callWr σ st) s.wr := by
  have hW := (dims hp).work_fit
  have hl : (BitVec.ofNat 32 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  have hw : (⟨WA σ, workLen⟩ : Region) ∈ s.wr := by rw [h.base.wr, hp.wr]; simp
  have ce : ∀ r : Reg, r ∉ linkRegs → (s.callEntry.withRegions (callRd σ buf n) (callWr σ st)).gpr r = s.gpr r :=
    fun r hr => by rw [State.withRegions_gpr]; exact State.callEntry_gpr _ hr
  have hcov : ∀ r ∈ callRd σ buf n ++ callWr σ st, ∃ r' ∈ s.wr, ∃ off,
      r.base = r'.base + BitVec.ofNat 64 off ∧ off + r.len ≤ r'.len := by
    intro r hr
    simp only [callRd, callWr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, hw, buf, rfl, by simp only [workLen]; omega⟩
    · exact ⟨_, hw, st, rfl, by simp only [workLen]; omega⟩
    · exact ⟨_, hw, oScr, rfl, by simp only [workLen, oScr_eq]; omega⟩
  refine ⟨?_, Covers.of_sub fun r hr => (by
      obtain ⟨r', hr', off, e, h⟩ := hcov r hr; exact ⟨r', List.mem_append_right _ hr', off, e, h⟩),
    Covers.of_sub fun r hr => hcov r (List.mem_append_right _ hr)⟩
  simp only [Proof.Sha256.compressArm, ce .r0 (by decide), ce .r1 (by decide), ce .r2 (by decide), ce .r3 (by decide),
    h.r0, h.r1, h.r2, h.r3, hl, State.withRegions_rd, State.withRegions_wr, addrW hp (show st < 1024 by omega),
    addrW hp (show buf < 1024 by omega), addrW hp (show oScr < 1024 by decide), toNat_W hp (show st < 1024 by omega),
    toNat_W hp (show buf < 1024 by omega), toNat_W hp (show oScr < 1024 by decide)]
  refine ⟨trivial, trivial, Offset.disjoint _ (by rw [oScr_eq]; omega) (by omega) (by rw [oScr_eq]; omega),
    Offset.disjoint _ (by omega) (by omega) (by omega), Offset.disjoint _ (by rw [oScr_eq]; omega) (by omega)
      (by rw [oScr_eq]; omega), by omega, by omega, by rw [oScr_eq]; omega⟩
/-- A call of the compression function, from its contract. -/
theorem call_ok (hp : Thash4Pre sha2Fam 16 σ) {st buf n : Nat} {s : State} (h : CallArgs σ st buf n s)
    (hst : st + 32 ≤ 768) (hbuf : buf + 64 * n ≤ 768) (hsep : st + 32 ≤ buf ∨ buf + 64 * n ≤ st) :
    WP isa (.call "vg_sha256_compress" Impl.Sha256.Arm.compress) s fun t => Base σ t ∧
      (∀ r ∈ preserved, r ≠ .lr → t.gpr r = s.gpr r) ∧
      Spec.Sha256.stateAt t.mem (WA σ + BitVec.ofNat 64 st) =
        Spec.Sha256.compressBlocks (Spec.Sha256.stateAt s.mem (WA σ + BitVec.ofNat 64 st)) s.mem
          (WA σ + BitVec.ofNat 64 buf) n ∧
      Frame (callWr σ st) s.mem t.mem := by
  have hW := (dims hp).work_fit
  have hb := h.base
  have hl : (BitVec.ofNat 32 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨hpre, hc, hw⟩ := callArgs_pre hp h hst hbuf hsep
  refine WP.call Proof.Sha256.Arm.compress_verified.1 hpre hc hw (fun t hrd hwr hsp hf hcs _ hpost => ?_)
    Proof.Sha256.Arm.Stream.callee.noCalls
  have ce : ∀ r : Reg, r ∉ linkRegs → (s.callEntry.withRegions (callRd σ buf n) (callWr σ st)).gpr r = s.gpr r :=
    fun r hr => by rw [State.withRegions_gpr]; exact State.callEntry_gpr _ hr
  simp only [Proof.Sha256.compressArm, ce .r0 (by decide), ce .r1 (by decide), ce .r2 (by decide), h.r0, h.r1, h.r2, hl,
    State.withRegions_mem, State.callEntry_mem, addrW hp (show st < 1024 by omega),
    addrW hp (show buf < 1024 by omega)] at hpost
  have hx : ∀ g ∈ preserved, g ≠ .lr → t.gpr g = s.gpr g := hcs
  have o : oSave = 880 := rfl
  refine ⟨⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.sp], by rw [hx _ (by decide) (by decide), hb.r4],
    by rw [hx _ (by decide) (by decide), hb.r6], by rw [hx _ (by decide) (by decide), hb.r7],
    by rw [hx _ (by decide) (by decide), hb.r8], by rw [hx _ (by decide) (by decide), hb.r10],
    by rw [hx _ (by decide) (by decide), hb.r11], fun i hi => ?_, ?_⟩, hx, hpost, hf⟩
  · rw [← hb.saved i hi]
    refine Mem.readW_congr fun j hj => hf _ fun r hr hc => ?_
    simp only [callWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [add_ofNat] at hc
    rcases hr with rfl | rfl
    · exact not_contains_off (WA σ) (a := st) (n := 32) (q := oSave + 4 * i + j) (by omega) (by omega) (by omega)
        (by omega) hc
    · exact not_contains_off (WA σ) (a := oScr) (n := 112) (q := oSave + 4 * i + j) (by rw [oScr_eq]; omega)
        (by rw [oScr_eq]; omega) (by omega) (by rw [oScr_eq]; omega) hc
  · refine hb.frame.trans (frame_changes (hf.sub fun r hr => ⟨⟨WA σ, workUsed⟩, List.mem_singleton_self _, ?_⟩))
    simp only [callWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.sub_base _ (by simp only [workUsed]; omega)
    · exact Offset.sub_base _ (by simp only [workUsed, oScr_eq]; omega)

/-! ## What holds before a lane -/

variable (σ) in
/-- The hash value at `work[MID]` on entry: after the key's block, if the
caller has put it there (`sha2Fam.Mid`). -/
abbrev midHV : Spec.Sha256.HashValue := Spec.Sha256.stateAt σ.mem (WA σ + BitVec.ofNat 64 oMid)

variable (σ) in
/-- Output `k`, from the hash value at `work[MID]`. -/
abbrev thOut (k : Nat) : List Byte := (md.digest (md.compressList (midHV σ) (tail (msg σ k)) (nb σ))).take 16

theorem mid_cont : Cont σ.mem (WA σ + BitVec.ofNat 64 oMid) (hvB (midHV σ)) 32 := cont_of_stateAt rfl

/-- What holds before lane `k`: `Base`, the lane's address and the lanes
left, the hash value at `work[MID]` as on entry, the padding, the lanes from `k`
on as they were, and the outputs of the lanes before `k`. -/
structure LInv (σ : State) (k : Nat) (s : State) : Prop where
  base : Base σ s
  r5 : s.gpr .r5 = laneR σ k
  r9 : s.gpr .r9 = BitVec.ofNat 32 (cnt σ - k)
  k_le : k ≤ cnt σ
  mid : Cont s.mem (WA σ + BitVec.ofNat 64 oMid) (hvB (midHV σ)) 32
  pad : PadOk σ s.mem
  lanes : ∀ k', k ≤ k' → k' < 4 → ∀ j < str σ,
    s.mem (laneP σ k' + BitVec.ofNat 64 j) = σ.mem (laneP σ k' + BitVec.ofNat 64 j)
  done : ∀ k' < k, Spec.Sha3.bytesAt s.mem (Proof.SlhDsa.Arm.outAt σ 16 k') 16 = thOut σ k'

/-- The parts of `work` a lane may change: the blocks before the padding,
the lane's hash value and the compression function's scratch space. -/
def LOk (σ : State) (a n : Nat) : Prop :=
  a + n ≤ len σ - 26 ∨ (oSt ≤ a ∧ a + n ≤ oSt + 32) ∨ (oScr ≤ a ∧ a + n ≤ oScr + 112)

theorem LInv.of_frame (hp : Thash4Pre sha2Fam 16 σ) {k : Nat} {t u : State} (h : LInv σ k t) (hb : Base σ u)
    (h5 : u.gpr .r5 = t.gpr .r5) (h9 : u.gpr .r9 = t.gpr .r9) {rs : List Region} (hf : Frame rs t.mem u.mem)
    (hrs : ∀ r ∈ rs, ∃ a n, r = ⟨WA σ + BitVec.ofNat 64 a, n⟩ ∧ LOk σ a n) : LInv σ k u := by
  have hd := dims hp
  have hn := hd.nb_hi
  have hl := hd.len_hi
  have o₁ : oSt = 704 := rfl
  have o₂ : oMid = 928 := rfl
  have o₃ : oScr = 768 := rfl
  have o₄ : oBuf = 0 := rfl
  have key : ∀ x, (∀ a n, LOk σ a n → ¬ (⟨WA σ + BitVec.ofNat 64 a, n⟩ : Region).Contains x 1) → u.mem x = t.mem x :=
    fun x hx => hf x fun r hr => by obtain ⟨a, n, rfl, ho⟩ := hrs r hr; exact hx a n ho
  have lane : ∀ k' j, k' < 4 → j < str σ → u.mem (laneP σ k' + BitVec.ofNat 64 j) = t.mem (laneP σ k' + BitVec.ofNat 64 j) :=
    fun k' j hk hj => key _ fun a n ho => nc_lane_work hp hk hj (by simp only [LOk] at ho; omega)
  refine ⟨hb, by rw [h5, h.r5], by rw [h9, h.r9], h.k_le, fun j hj => ?_, fun j h₁ h₂ => ?_,
    fun k' hk hk4 j hj => by rw [lane k' j hk4 hj, h.lanes k' hk hk4 j hj], fun k' hk => ?_⟩
  · rw [add_ofNat, key _ fun a n ho => not_contains_off _ (by simp only [LOk] at ho; omega) (by simp only [LOk] at ho; omega)
      (by omega) (by simp only [LOk] at ho; omega), ← add_ofNat]
    exact h.mid j hj
  · rw [key _ fun a n ho => not_contains_off _ (by simp only [LOk] at ho; omega) (by simp only [LOk] at ho; omega)
      (by omega) (by simp only [LOk] at ho; omega)]
    exact h.pad j h₁ h₂
  · have hk4 : k' < 4 := by have := hd.cnt_le; have := h.k_le; omega
    rw [← h.done k' hk]
    simp only [Spec.Sha3.bytesAt, outAt_eq]
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.mp hj
    rw [add_ofNat, lane k' (48 + j) hk4 (by have := hd.str_lo; omega)]

theorem LInv.upd {k : Nat} {t u : State} (h : LInv σ k t) {d : Reg} {v : BitVec 32} (hu : Upd t u d v)
    (hd : d ∉ baseRegs) (h5 : d ≠ .r5) (h9 : d ≠ .r9) : LInv σ k u := by
  exact ⟨h.base.upd hu hd, by rw [hu.other _ (Ne.symm h5), h.r5], by rw [hu.other _ (Ne.symm h9), h.r9], h.k_le,
    by rw [hu.mem]; exact h.mid, by rw [hu.mem]; exact h.pad, by rw [hu.mem]; exact h.lanes,
    by rw [hu.mem]; exact h.done⟩

theorem LInv.store (hp : Thash4Pre sha2Fam 16 σ) {k : Nat} {t u : State} (h : LInv σ k t) {d w : Nat}
    {v : BitVec w} (hd : LOk σ d (w / 8)) (u' : Mupd t u (t.mem.writeW (WA σ + BitVec.ofNat 64 d) v)) :
    LInv σ k u := by
  have hl := (dims hp).len_hi
  have b := h.base.store hp (d := d) (w := w) (by simp only [LOk, oSt, oScr] at hd; omega) u'
  refine h.of_frame hp b (by rw [u'.gpr]) (by rw [u'.gpr]) (rs := [⟨WA σ + BitVec.ofNat 64 d, w / 8⟩])
    (by rw [u'.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _))
    fun r hr => ⟨d, w / 8, List.mem_singleton.mp hr, hd⟩

/-! ## A lane's hash value and blocks -/

/-- After the lane's head: its hash value at `work[ST]`, and `ADRSᶜ` at `work[BUF]`. -/
def L1 (σ : State) (k : Nat) (t : State) : Prop :=
  LInv σ k t ∧ Cont t.mem (WA σ + BitVec.ofNat 64 oSt) (hvB (midHV σ)) 32 ∧
    Cont t.mem (WA σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) 22

/-- After the message: the blocks hold `tail X` but the padding. -/
def L2 (σ : State) (k : Nat) (t : State) : Prop :=
  LInv σ k t ∧ Cont t.mem (WA σ + BitVec.ofNat 64 oSt) (hvB (midHV σ)) 32 ∧
    Cont t.mem (WA σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) (len σ - 26)

/-- Before the call: its arguments. -/
def L3 (σ : State) (k : Nat) (t : State) : Prop := L2 σ k t ∧ CallArgs σ oSt oBuf (nb σ) t

/-- After the call: the lane's hash value. -/
def L4 (σ : State) (k : Nat) (t : State) : Prop :=
  LInv σ k t ∧ Spec.Sha256.stateAt t.mem (WA σ + BitVec.ofNat 64 oSt) =
    md.compressList (midHV σ) (tail (msg σ k)) (nb σ)

theorem cont_keep {m m' : Mem} {B : Addr} {f : Nat → Byte} {n : Nat} (hc : Cont m B f n)
    (h : ∀ j < n, m' (B + BitVec.ofNat 64 j) = m (B + BitVec.ofNat 64 j)) : Cont m' B f n :=
  fun j hj => (h j hj).trans (hc j hj)

/-- A byte at an offset of `p` through a store at another offset. -/
theorem writeW_off_other (m : Mem) (p : Addr) {o j w : Nat} (v : BitVec w) (h : j < o ∨ o + w / 8 ≤ j)
    (ho : o + w / 8 ≤ 2 ^ 64) (hj : j < 2 ^ 64) :
    m.writeW (p + BitVec.ofNat 64 o) v (p + BitVec.ofNat 64 j) = m (p + BitVec.ofNat 64 j) := by
  simp only [Mem.writeW]
  rw [write_off _ _ _ ho hj, ite_eq_right (by omega)]

/-- The hash value after the key's block to `work[ST]`. -/
theorem midCopy_ok (hp : Thash4Pre sha2Fam 16 σ) {k : Nat} {s : State} (h : LInv σ k s) : ∀ i ≤ 8,
    WP isa (.block (copyWords .r4 oSt .r4 oMid i)) s
      (fun t => LInv σ k t ∧ (∀ r, r ≠ .r12 → t.gpr r = s.gpr r) ∧
        Cont t.mem (WA σ + BitVec.ofNat 64 oSt) (hvB (midHV σ)) (4 * i)) := by
  have hW := (dims hp).work_fit
  have o₁ : oSt = 704 := rfl
  have o₂ : oMid = 928 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨h, fun _ _ => rfl, cont_zero _ _ _⟩
  | succ i ih =>
    intro hi
    simp only [copyWords] at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun t ⟨hk, g, c⟩ => ?_)
    refine wp_ldr (a := WA σ + BitVec.ofNat 64 (oMid + 4 * i)) (by omega) (by rw [hk.base.r4]; exact addrW hp (by omega))
      (by rw [hk.base.rd, hk.base.wr]; exact rw_work hp rfl (by omega)) fun t₁ u₁ => ?_
    refine wp_str (a := WA σ + BitVec.ofNat 64 oSt + BitVec.ofNat 64 (4 * i)) (by omega)
      (by rw [u₁.other _ (by decide), hk.base.r4, add_ofNat]; exact addrW hp (by omega))
      (by rw [u₁.wr, hk.base.wr, add_ofNat]; exact wr_work hp rfl (by omega)) fun t₂ u₂ => WP.block_nil ?_
    refine ⟨(hk.upd u₁ (by decide) (by decide) (by decide)).store hp (d := oSt + 4 * i) (w := 32)
      (.inr (.inl ⟨by omega, by omega⟩)) (by rw [← add_ofNat]; exact u₂),
      fun r hr => by rw [u₂.gpr, u₁.other r hr, g r hr], ?_⟩
    rw [u₂.mem, u₁.gpr, u₁.mem, show 4 * (i + 1) = 4 * i + 4 by omega]
    refine cont_writeW32 c (by omega) (by omega) (by omega) fun j hj _ => ?_
    rw [byte_readW32 _ _ hj, add_ofNat, ← hk.mid (4 * i + j) (by omega), add_ofNat, Nat.add_assoc]

/-- The ADRS bytes' indices are the specification's. -/
theorem adrsIdx_eq : Impl.SlhDsa.Arm.Thash4Sha2.adrsIdx = Proof.SlhDsa.Thash4Sha2.adrsIdx := rfl

theorem adrsIdx_lt {j : Nat} (hj : j < 22) : Impl.SlhDsa.Arm.Thash4Sha2.adrsIdx j < 48 := by
  simp only [Impl.SlhDsa.Arm.Thash4Sha2.adrsIdx]; split <;> (try split) <;> (try split) <;> omega

theorem tb_adrs (X : List Byte) {j : Nat} (hj : j < 22) :
    tb X j = X.getD (Impl.SlhDsa.Arm.Thash4Sha2.adrsIdx j) 0 := by
  simp only [tb, hj, ↓reduceIte, adrsIdx_eq]

theorem setWidth8 (x : Byte) : ((x.setWidth 32).setWidth 8) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]

/-- `ADRSᶜ` of lane `k`, a byte at a time, to `work[BUF]`. -/
theorem adrsC_ok (hp : Thash4Pre sha2Fam 16 σ) {k : Nat} (hk4 : k < 4) {s : State} (h : LInv σ k s)
    (hc : Cont s.mem (WA σ + BitVec.ofNat 64 oSt) (hvB (midHV σ)) 32) : ∀ i ≤ 22,
    WP isa (.block ((List.range i).flatMap fun j =>
        [.ldrb .r12 .r5 (Impl.SlhDsa.Arm.Thash4Sha2.adrsIdx j), .strb .r12 .r4 (oBuf + j)])) s
      (fun t => LInv σ k t ∧ (∀ r, r ≠ .r12 → t.gpr r = s.gpr r) ∧
        Cont t.mem (WA σ + BitVec.ofNat 64 oSt) (hvB (midHV σ)) 32 ∧
        Cont t.mem (WA σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) i) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hs := hd.str_lo
  have hl0 := hd.len_lo
  have o₁ : oSt = 704 := rfl
  have o₂ : oBuf = 0 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨h, fun _ _ => rfl, hc, cont_zero _ _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun t ⟨hk, g, c₁, c⟩ => ?_)
    have hai := adrsIdx_lt (j := i) (by omega)
    refine wp_ldrb (a := laneP σ k + BitVec.ofNat 64 (Impl.SlhDsa.Arm.Thash4Sha2.adrsIdx i)) (by omega)
      (by rw [g _ (by decide), h.r5]; exact addrL hp hk4 (by omega))
      (by rw [hk.base.rd, hk.base.wr]; exact rd_lane hp rfl hk4 (by omega)) fun t₁ u₁ => ?_
    refine wp_strb (a := WA σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 i) (by omega)
      (by rw [u₁.other _ (by decide), hk.base.r4, add_ofNat]; exact addrW hp (by omega))
      (by rw [u₁.wr, hk.base.wr, add_ofNat]; exact wr_work hp rfl (by omega)) fun t₂ u₂ => WP.block_nil ?_
    refine ⟨(hk.upd u₁ (by decide) (by decide) (by decide)).store hp (d := oBuf + i) (w := 8)
      (.inl (by omega)) (by rw [← add_ofNat]; exact u₂),
      fun r hr => by rw [u₂.gpr, u₁.other r hr, g r hr], ?_, ?_⟩
    · refine cont_keep c₁ fun j hj => ?_
      rw [u₂.mem, u₁.mem, add_ofNat, add_ofNat]
      exact writeW_off_other (o := oBuf + i) (j := oSt + j) t.mem (WA σ) _ (by omega) (by omega) (by omega)
    rw [u₂.mem, u₁.gpr, u₁.mem, setWidth8]
    refine cont_writeW8 c (by omega) ?_
    rw [tb_adrs _ (by omega), msg_getD k (by omega), hk.lanes k (Nat.le_refl _) hk4 _ (by omega)]

theorem head_ok (hp : Thash4Pre sha2Fam 16 σ) {k : Nat} (hk4 : k < 4) {s : State} (h : LInv σ k s) :
    WP isa (.block laneHead) s (L1 σ k) := by
  unfold laneHead
  refine WP.block_append (WP.mono (midCopy_ok hp h 8 (Nat.le_refl _)) fun t ⟨ht, _, c⟩ => ?_)
  exact WP.mono (adrsC_ok hp hk4 ht c 22 (Nat.le_refl _)) fun u ⟨hu, _, c₁, c₂⟩ => ⟨hu, c₁, c₂⟩

theorem tb_msg (X : List Byte) {j : Nat} (h₁ : 22 ≤ j) (h₂ : j < X.length - 26) : tb X j = X.getD (26 + j) 0 := by
  simp only [tb]; rw [ite_eq_right (by omega), ite_eq_left h₂]

/-- `M`, a word at a time, to `work[BUF + 22]`. -/
theorem msgCopy_ok (hp : Thash4Pre sha2Fam 16 σ) {k : Nat} (hk4 : k < 4) {s : State} (h : L1 σ k s) :
    WP isa msgCopy s (L2 σ k) := by
  obtain ⟨hl, hc₁, hc⟩ := h
  have hd := dims hp
  have hW := hd.work_fit
  have hs := hd.len_str
  have hl0 := hd.len_lo
  have hl1 := hd.len_hi
  have h8 := hd.len8
  have hlf := hd.lanes_fit
  have h2 := kstr_le (σ := σ) hk4
  have o₁ : oSt = 704 := rfl
  have o₂ : oBuf = 0 := rfl
  have hX := length_msg (σ := σ) k
  have hlen : len σ < 2 ^ 32 := (σ.gpr .r2).isLt
  unfold msgCopy
  have hA : WP isa (.block [.dp .sub .r0 .r7 (.imm 48), .mov .r0 (.shifted .r0 .lsr 2), .dp .add .r1 .r5 (.imm 48),
      .dp .add .r2 .r4 (.imm (BitVec.ofNat 32 (oBuf + 22)))]) s (fun t => LInv σ k t ∧ t.mem = s.mem ∧
      t.gpr .r0 = BitVec.ofNat 32 ((len σ - 48) / 4) ∧
      t.gpr .r1 = laneR σ k + BitVec.ofNat 32 48 ∧ t.gpr .r2 = W σ + BitVec.ofNat 32 (oBuf + 22)) :=
    wp_subi (by decide) fun t₁ u₁ => wp_lsr (by decide) fun t₂ u₂ => wp_addi (by decide) fun t₃ u₃ =>
      wp_addi (by decide) fun t₄ u₄ => WP.block_nil (by
        refine ⟨((((hl.upd u₁ (by decide) (by decide) (by decide)).upd u₂ (by decide) (by decide) (by decide)).upd u₃
          (by decide) (by decide) (by decide)).upd u₄ (by decide) (by decide) (by decide)),
          by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem], ?_, ?_, ?_⟩
        · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.gpr, hl.base.r7, r2_eq,
            show (48 : BitVec 32) = BitVec.ofNat 32 48 from rfl]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.shiftRight_eq_div_pow]
          omega
        · rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), hl.r5]; rfl
        · rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hl.base.r4])
  refine WP.seq (WP.mono hA fun t ⟨ht, hm, r0, r1, r2⟩ => ?_)
  have hN : 1 ≤ (len σ - 48) / 4 := by omega
  refine WP.mono (count_loop (N := (len σ - 48) / 4) hN
    (P := fun i u => LInv σ k u ∧ u.gpr .r1 = laneR σ k + BitVec.ofNat 32 (48 + 4 * i) ∧
      u.gpr .r2 = W σ + BitVec.ofNat 32 (oBuf + 22 + 4 * i) ∧ u.gpr .r0 = BitVec.ofNat 32 ((len σ - 48) / 4 - i) ∧
      Cont u.mem (WA σ + BitVec.ofNat 64 oSt) (hvB (midHV σ)) 32 ∧
      Cont u.mem (WA σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) (22 + 4 * i)) ?_
    ⟨ht, by rw [r1], by rw [r2], by rw [r0, Nat.sub_zero], by rw [hm]; exact hc₁, by rw [hm]; exact hc⟩)
    fun u ⟨hu, _, _, _, cu₁, cu⟩ => ⟨hu, cu₁, by rw [show len σ - 26 = 22 + 4 * ((len σ - 48) / 4) by omega]; exact cu⟩
  intro i hi u ⟨hu, r1u, r2u, r0u, cu₁, cu⟩
  refine wp_ldr (a := laneP σ k + BitVec.ofNat 64 (48 + 4 * i)) (by decide)
    (by rw [r1u, add32]; exact addrL hp hk4 (by omega))
    (by rw [hu.base.rd, hu.base.wr]; exact rd_lane hp rfl hk4 (by omega)) fun u₁ v₁ => ?_
  refine wp_str (a := WA σ + BitVec.ofNat 64 oBuf + BitVec.ofNat 64 (22 + 4 * i)) (by decide)
    (by rw [v₁.other _ (by decide), r2u, add32, add_ofNat, show oBuf + 22 + 4 * i + 0 = oBuf + (22 + 4 * i) by omega]
        exact addrW hp (by omega))
    (by rw [v₁.wr, hu.base.wr, add_ofNat]; exact wr_work hp rfl (by omega)) fun u₂ v₂ => ?_
  refine wp_addi (by decide) fun u₃ v₃ => wp_addi (by decide) fun u₄ v₄ => wp_subsi (by decide) fun u₅ v₅ =>
    WP.block_nil ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have := (hu.upd v₁ (by decide) (by decide) (by decide)).store hp (d := oBuf + (22 + 4 * i)) (w := 32)
      (.inl (by omega)) (by rw [← add_ofNat]; exact v₂)
    exact ⟨((this.upd v₃ (by decide) (by decide) (by decide)).upd v₄ (by decide) (by decide) (by decide)).base.updF v₅
      (by decide), by rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr,
        v₁.other _ (by decide), hu.r5],
      by rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr, v₁.other _ (by decide),
        hu.r9], this.k_le,
      by rw [v₅.fl.mem, v₄.mem, v₃.mem]; exact this.mid, by rw [v₅.fl.mem, v₄.mem, v₃.mem]; exact this.pad,
      by rw [v₅.fl.mem, v₄.mem, v₃.mem]; exact this.lanes, by rw [v₅.fl.mem, v₄.mem, v₃.mem]; exact this.done⟩
  · rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.gpr, v₂.gpr, v₁.other _ (by decide), r1u,
      show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, add32, show 48 + 4 * (i + 1) = 48 + 4 * i + 4 by omega]
  · rw [v₅.other _ (by decide), v₄.gpr, v₃.other _ (by decide), v₂.gpr, v₁.other _ (by decide), r2u,
      show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, add32, show oBuf + 22 + 4 * (i + 1) = oBuf + 22 + 4 * i + 4 by omega]
  · rw [v₅.gpr, v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr, v₁.other _ (by decide), r0u,
      sub1_ofNat (by omega)]; congr 1
  · refine cont_keep cu₁ fun j hj => ?_
    rw [v₅.fl.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem, add_ofNat, add_ofNat]
    exact writeW_off_other (o := oBuf + (22 + 4 * i)) (j := oSt + j) _ (WA σ) _ (by omega) (by omega) (by omega)
  · rw [v₅.fl.mem, v₄.mem, v₃.mem, v₂.mem, v₁.gpr, v₁.mem, show 22 + 4 * (i + 1) = 22 + 4 * i + 4 by omega]
    refine cont_writeW32 cu (by omega) (by omega) (by omega) fun j hj _ => ?_
    rw [byte_readW32 _ _ hj, add_ofNat, hu.lanes k (Nat.le_refl _) hk4 _ (by omega), ← msg_getD k (by omega),
      tb_msg _ (by omega) (by rw [hX]; omega)]
    congr 1; omega
  · rw [v₅.fl.z, v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr, v₁.other _ (by decide), r0u,
      z_sub1 (by omega) (by omega)]
    simp only [decide_eq_decide]; omega

/-! ## The call of a lane -/

theorem lea_buf : lea .r1 .r4 oBuf = [Impl.SlhDsa.Arm.mov .r1 .r4] := rfl

theorem setup_ok {k : Nat} {s : State} (h : L2 σ k s) :
    WP isa (.block (([.dp .add .r0 .r4 (.imm (BitVec.ofNat 32 oSt))] : List Instr) ++ lea .r1 .r4 oBuf ++
      ([Impl.SlhDsa.Arm.mov .r2 .r8, .dp .add .r3 .r4 (.imm (BitVec.ofNat 32 oScr))] : List Instr))) s (L3 σ k) := by
  obtain ⟨hl, c₁, c₂⟩ := h
  rw [lea_buf]
  simp only [List.cons_append, List.nil_append]
  refine wp_addi (by decide) fun t₁ u₁ => wp_mov' fun t₂ u₂ => wp_mov' fun t₃ u₃ => wp_addi (by decide) fun t₄ u₄ =>
    WP.block_nil ?_
  have l₄ := (((hl.upd u₁ (by decide) (by decide) (by decide)).upd u₂ (by decide) (by decide) (by decide)).upd u₃
    (by decide) (by decide) (by decide)).upd u₄ (by decide) (by decide) (by decide)
  have hm : t₄.mem = s.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  refine ⟨⟨l₄, by rw [hm]; exact c₁, by rw [hm]; exact c₂⟩, l₄.base, ?_, ?_, ?_, ?_⟩
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, hl.base.r4]
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), hl.base.r4]
    simp [oBuf]
  · rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), hl.base.r8]
  · rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hl.base.r4]

/-- The blocks hold `tail X` of message `k`, from the bytes the lane stored
and the padding. -/
theorem blocks_tail (hp : Thash4Pre sha2Fam 16 σ) {m : Mem} {k : Nat}
    (hc : Cont m (WA σ + BitVec.ofNat 64 oBuf) (tb (msg σ k)) (len σ - 26)) (hpad : PadOk σ m) :
    md.compressBlocks (midHV σ) m (WA σ + BitVec.ofNat 64 oBuf) (nb σ) =
      md.compressList (midHV σ) (tail (msg σ k)) (nb σ) := by
  have hd := dims hp
  have hX := length_msg (σ := σ) k
  have hl0 := hd.len_lo
  refine md.compressBlocks_eq fun j hj => ?_
  rw [tail_getD (by rw [hX]; omega) (by rw [hX]; exact hj)]
  by_cases c : j < len σ - 26
  · exact hc j c
  · rw [tb_padB hX (by omega) (by omega), ← hpad j (by omega) hj, add_ofNat]

theorem laneCall_ok (hp : Thash4Pre sha2Fam 16 σ) {k : Nat} {s : State} (h : L3 σ k s) :
    WP isa (.call "vg_sha256_compress" Impl.Sha256.Arm.compress) s (L4 σ k) := by
  obtain ⟨⟨hl, c₁, c₂⟩, ha⟩ := h
  have hd := dims hp
  have hn := hd.nb_hi
  have o₁ : oSt = 704 := rfl
  have o₂ : oBuf = 0 := rfl
  have o₃ : oScr = 768 := rfl
  refine WP.mono (call_ok hp ha (by omega) (by omega) (by omega)) fun t ⟨b, g, e, f⟩ => ⟨?_, ?_⟩
  · refine hl.of_frame hp b (g _ (by decide) (by decide)) (g _ (by decide) (by decide)) f fun r hr => ?_
    simp only [callWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨oSt, 32, rfl, .inr (.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)⟩
    · exact ⟨oScr, 112, rfl, .inr (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)⟩
  · rw [e, stateAt_of_cont c₁]
    exact blocks_tail hp c₂ hl.pad

/-! ## The output -/

/-- The first 16 bytes of the digest of the hash value at `p`. -/
theorem digest_take16 (m : Mem) (p : Addr) :
    (md.digest (md.stateAt m p)).take 16 =
      (List.range 16).map fun j => (m.readW (p + BitVec.ofNat 64 (4 * (j / 4))) 32).extractLsb' (8 * (3 - j % 4)) 8 := by
  rw [Proof.Sha256.digest_eq]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, VG.Proof.MdStream.bytes32, List.append_nil,
    ite_true, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceSub, List.cons_append, List.take_succ_cons,
    List.take_zero]

/-- Byte `j` of the output, from the hash value at `p`. -/
abbrev outByte (m : Mem) (p : Addr) (j : Nat) : Byte :=
  (m.readW (p + BitVec.ofNat 64 (4 * (j / 4))) 32).extractLsb' (8 * (3 - j % 4)) 8

/-- The first four words of `work[ST]`, big-endian, to lane `k`'s output. -/
theorem outWords_ok (hp : Thash4Pre sha2Fam 16 σ) {k : Nat} (hk4 : k < 4) {t : State} (h5 : t.gpr .r5 = laneR σ k)
    (h4 : t.gpr .r4 = W σ) (hw : t.wr = σ.wr) (hr : t.rd = σ.rd) : ∀ i ≤ 4, WP isa (.block ((List.range i).flatMap
        fun i => [.ldr .r12 .r4 (oSt + 4 * i), .rev .r12 .r12, .str .r12 .r5 (48 + 4 * i)])) t
      (fun u => (∀ r, r ≠ .r12 → u.gpr r = t.gpr r) ∧ u.rd = t.rd ∧ u.wr = t.wr ∧ u.sp = t.sp ∧
        Cont u.mem (laneP σ k + BitVec.ofNat 64 48) (outByte t.mem (WA σ + BitVec.ofNat 64 oSt)) (4 * i) ∧
        Frame [⟨laneP σ k + BitVec.ofNat 64 48, 16⟩] t.mem u.mem) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hl := hd.lanes_fit
  have hs := hd.str_lo
  have h2 := kstr_le (σ := σ) hk4
  have o₁ : oSt = 704 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨fun _ _ => rfl, rfl, rfl, rfl, cont_zero _ _ _, Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun u ⟨g, r, w, sp, c, f⟩ => ?_)
    refine wp_ldr (a := WA σ + BitVec.ofNat 64 (oSt + 4 * i)) (by omega) (by rw [g _ (by decide), h4]; exact addrW hp (by omega))
      (by rw [r, w, hr, hw]; exact rw_work hp rfl (by omega)) fun u₁ v₁ => ?_
    refine wp_rev fun u₂ v₂ => ?_
    refine wp_str (a := laneP σ k + BitVec.ofNat 64 48 + BitVec.ofNat 64 (4 * i)) (by omega)
      (by rw [v₂.other _ (by decide), v₁.other _ (by decide), g _ (by decide), h5, add_ofNat]
          exact addrL hp hk4 (by omega))
      (by rw [v₂.wr, v₁.wr, w, hw, add_ofNat]; exact wr_lane hp rfl hk4 (by omega)) fun u₃ v₃ => ?_
    refine WP.block_nil ⟨fun r' hr' => by rw [v₃.gpr, v₂.other _ hr', v₁.other _ hr', g _ hr'],
      by rw [v₃.rd, v₂.rd, v₁.rd, r], by rw [v₃.wr, v₂.wr, v₁.wr, w], by rw [v₃.sp, v₂.sp, v₁.sp, sp], ?_, ?_⟩
    · rw [v₃.mem, v₂.gpr, v₁.gpr, v₂.mem, v₁.mem]
      refine cont_writeW32 c (by omega) (by omega) (by omega) fun j hj _ => ?_
      rw [rev_byte _ hj, outByte, show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega,
        add_ofNat (WA σ) oSt (4 * i)]
      congr 1
      refine Mem.readW_congr fun q hq => f _ fun r hr => ?_
      simp only [List.mem_singleton] at hr
      subst hr
      rw [add_ofNat (WA σ) (oSt + 4 * i) q]
      exact nc_work_out hp hk4 (by omega)
    · rw [v₃.mem, v₂.mem, v₁.mem]
      refine f.writeW (List.mem_singleton_self _) _ ?_
      rw [add_ofNat (laneP σ k) 48 (4 * i)]
      exact Offset.contains (laneP σ k) (d := 48 + 4 * i) (e := 48) (by omega) (by omega) (by omega)

theorem out_eq : out = (List.range 4).flatMap (fun i => ([.ldr .r12 .r4 (oSt + 4 * i), .rev .r12 .r12,
    .str .r12 .r5 (48 + 4 * i)] : List Instr)) ++ ([.dp .add .r5 .r5 (.reg .r6), .subs .r9 .r9 (.imm 1)] : List Instr) :=
  rfl

/-- The output of lane `k`, and the next lane's address and count. -/
theorem out_ok (hp : Thash4Pre sha2Fam 16 σ) {k : Nat} (hk : k < cnt σ) {s : State} (h : L4 σ k s) :
    WP isa (.block out) s (fun t => LInv σ (k + 1) t ∧ t.z = decide (k + 1 = cnt σ)) := by
  obtain ⟨hl, hst⟩ := h
  have hd := dims hp
  have hk4 : k < 4 := by have := hd.cnt_le; omega
  have hX := length_msg (σ := σ) k
  have hs := hd.str_lo
  have hl0 := hd.len_lo
  have hls := hd.len_str
  have hn := hd.nb_hi
  have hc4 := hd.cnt_le
  have hb := hl.base
  rw [out_eq]
  refine WP.block_append (WP.mono (outWords_ok hp hk4 hl.r5 hb.r4 hb.wr hb.rd 4 (Nat.le_refl _))
    fun t ⟨g, r, w, sp, c, f⟩ => wp_addr fun t₁ u₁ => wp_subsi (by decide) fun t₂ u₂ => WP.block_nil ?_)
  have wk : ∀ q, q < 1024 → t.mem (WA σ + BitVec.ofNat 64 q) = s.mem (WA σ + BitVec.ofNat 64 q) := fun q hq =>
    f _ fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact nc_work_out hp hk4 hq
  have ln : ∀ k', k' < 4 → k' ≠ k → ∀ j < str σ,
      t.mem (laneP σ k' + BitVec.ofNat 64 j) = s.mem (laneP σ k' + BitVec.ofNat 64 j) := fun k' hk' hne j hj =>
    f _ fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact nc_lane_out hp hk' hk4 (Ne.symm hne) hj
  have b : Base σ t := by
    refine ⟨by rw [r, hb.rd], by rw [w, hb.wr], by rw [sp, hb.sp], by rw [g _ (by decide), hb.r4],
      by rw [g _ (by decide), hb.r6], by rw [g _ (by decide), hb.r7], by rw [g _ (by decide), hb.r8],
      by rw [g _ (by decide), hb.r10], by rw [g _ (by decide), hb.r11], fun i hi => ?_,
      hb.frame.trans (f.mono fun r hr => ?_)⟩
    · rw [← hb.saved i hi]
      refine Mem.readW_congr fun j hj => ?_
      rw [add_ofNat]; exact wk _ (by simp only [oSave]; omega)
    · simp only [List.mem_singleton] at hr; subst hr
      simp only [thash4Changes, List.mem_append, List.mem_map, List.mem_range]
      exact .inl ⟨k, hk4, rfl⟩
  have m₂ : t₂.mem = t.mem := by rw [u₂.fl.mem, u₁.mem]
  refine ⟨⟨(b.upd u₁ (by decide)).updF u₂ (by decide), ?_, ?_, by omega, fun j hj => ?_, fun j h₁ h₂ => ?_,
    fun k' hk' hk'4 j hj => ?_, fun k' hk' => ?_⟩, ?_⟩
  · rw [u₂.other _ (by decide), u₁.gpr, g _ (by decide), g _ (by decide), hl.r5, hb.r6, laneR_succ]
  · rw [u₂.gpr, u₁.other _ (by decide), g _ (by decide), hl.r9, sub1_ofNat (by omega)]; congr 1
  · rw [m₂, add_ofNat, wk _ (by rw [show oMid = 928 from rfl]; omega), ← add_ofNat]; exact hl.mid j hj
  · rw [m₂, wk _ (by simp only [oBuf]; omega)]; exact hl.pad j h₁ h₂
  · rw [m₂, ln k' hk'4 (by omega) j hj]; exact hl.lanes k' (by omega) hk'4 j hj
  · rw [m₂]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
    · rw [← hl.done k' hk']
      simp only [Spec.Sha3.bytesAt, outAt_eq]
      refine List.map_congr_left fun j hj => ?_
      have hj := List.mem_range.mp hj
      rw [add_ofNat (laneP σ k') 48 j]
      exact ln k' (by omega) (by omega) (48 + j) (by omega)
    · have e : Spec.Sha3.bytesAt t.mem (Proof.SlhDsa.Arm.outAt σ 16 k') 16 =
          (List.range 16).map (outByte s.mem (WA σ + BitVec.ofNat 64 oSt)) := by
        simp only [Spec.Sha3.bytesAt, outAt_eq]
        exact List.map_congr_left fun j hj => c j (List.mem_range.mp hj)
      rw [e, ← digest_take16, show md.stateAt s.mem (WA σ + BitVec.ofNat 64 oSt) = _ from hst]
  · rw [u₂.fl.z, u₁.other _ (by decide), g _ (by decide), hl.r9, z_sub1 (by omega) (by omega)]
    simp only [decide_eq_decide]; omega

/-- A lane. -/
theorem lane_ok (hp : Thash4Pre sha2Fam 16 σ) {k : Nat} (hk : k < cnt σ) {s : State} (h : LInv σ k s) :
    WP isa Impl.SlhDsa.Arm.Thash4Sha2.lane s (fun t => LInv σ (k + 1) t ∧ t.z = decide (k + 1 = cnt σ)) := by
  have hk4 : k < 4 := by have := (dims hp).cnt_le; omega
  unfold Impl.SlhDsa.Arm.Thash4Sha2.lane compressAt
  exact WP.seq (WP.mono (head_ok hp hk4 h) fun _ h₁ => WP.seq (WP.mono (msgCopy_ok hp hk4 h₁) fun _ h₂ =>
    WP.seq (WP.seq (WP.mono (setup_ok h₂) fun _ h₃ => WP.mono (laneCall_ok hp h₃) fun _ h₄ => out_ok hp hk h₄))))

end VG.Proof.SlhDsa.Arm.Thash4Sha2
