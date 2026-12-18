module

public import VerifiedGarbage.Proof.SlhDsa.Arm.TopLanes
public import VerifiedGarbage.Impl.SlhDsa.Arm.Thash4Sha2
public import VerifiedGarbage.Proof.Framework.Arm.RelCT
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Sha2Build
import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Sha2Lit
public import VerifiedGarbage.Proof.Sha256.Arm.Contract
import VerifiedGarbage.Proof.Sha256.Arm.Compress
import VerifiedGarbage.Proof.Sha256.Arm.Stream.Md
import VerifiedGarbage.Proof.Sha256.Md
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Bytes
public import VerifiedGarbage.Proof.Framework.Arm.Taint
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Arm.Lit
import VerifiedGarbage.Proof.SlhDsa.Lemmas
meta import VerifiedGarbage.Impl.SlhDsa.Arm.Thash4Sha2
meta import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Sha2Lit
meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.Lit

/-!
# SLH-DSA on ARMv7: the hash value after `PK.seed`'s block, once

`Thash4Sha2.midInit`, which the SHA2 parameter sets' functions the Rust code
call run once `PK.seed` is at `oPkSeed`, from any state with `scratch` in
`r4` (`Top.Scr`): it stores the block `PK.seed ‖ toByte(0, 48)` at
`work[KEY]` and SHA-256's initial hash value at `work[MID]`, then compresses
the one into the other. It leaves the hash value after the block at `oMid`
(`sha2Mid`, what SHA2's `thash4` needs there), keeps the callee-saved
registers, the regions and the stack pointer, and changes only `work`
(`MidPost`, `midInit_ok`). It runs in constant time from `scratch` alone
(`midInit_ct`), and has no frame (`midInit_codeOk`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Sha2Mid

open VG VG.Arm VG.Arm.Steps
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout copyWords zeroWords movI lea)
open VG.Impl.SlhDsa.Arm.Thash4Sha2 (oKey oMid oScr midBlock midInit compressAt)
open VG.Proof.SlhDsa.Arm (at' sha2Mid workLen)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.Top
open VG.Proof.SlhDsa.Arm.Thash4Sha2 (Cont hvB cont_of_stateAt stateAt_of_cont)
open VG.Proof.Sha256 (md)

/-- What `midInit` leaves, from the state `s` with `scratch` at `S`. -/
structure MidPost (s : State) (S : BitVec 32) (t : State) : Prop where
  gpr : ∀ r ∈ preserved, r ≠ .lr → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  frame : Frame [⟨State.addr S, workLen⟩] s.mem t.mem
  mid : bytesAt t.mem (at' S Layout.oMid) 32 = sha2Mid (bytesAt s.mem (at' S Layout.oPkSeed) 16)

theorem oKey_eq : oKey = 640 := rfl
theorem oMid_eq : oMid = 928 := rfl
theorem oScr_eq : oScr = 768 := rfl

/-- SHA-256's initial hash value, as the code stores it. -/
theorem h0_word : ∀ i < 8, ∀ b < 4,
    (BitVec.ofNat 32 Spec.Sha256.H0[i]!.toNat).extractLsb' (8 * b) 8 = hvB Spec.Sha256.H0 (4 * i + b) := by
  decide

/-! ## The block -/

/-- After the block: the key's block at `work[KEY]`, SHA-256's initial hash
value at `work[MID]`. -/
structure BPost (s : State) (S : BitVec 32) (t : State) : Prop where
  gpr : ∀ r, r ≠ .r12 → t.gpr r = s.gpr r
  keep : Keep s t
  key : ∀ j < 64, t.mem (at' S oKey + BitVec.ofNat 64 j) =
    if j < 16 then s.mem (at' S Layout.oPkSeed + BitVec.ofNat 64 j) else 0
  h0 : ∀ j < 32, t.mem (at' S oMid + BitVec.ofNat 64 j) = hvB Spec.Sha256.H0 j
  frame : Frame [⟨at' S oKey, 64⟩, ⟨at' S oMid, 32⟩] s.mem t.mem

theorem disjS (S : BitVec 32) {o l o' l' : Nat} (h : o + l ≤ o' ∨ o' + l' ≤ o) (h₁ : o + l ≤ 65536)
    (h₂ : o' + l' ≤ 65536) : Region.Disjoint ⟨at' S o, l⟩ ⟨at' S o', l'⟩ :=
  Offset.disjoint _ h (by omega) (by omega)

theorem block_ok {s : State} {S : BitVec 32} (hs : Scr s S) : WP isa (.block midBlock) s (BPost s S) := by
  have hf : S.toNat + 65536 ≤ 2 ^ 32 := hs.fit
  unfold midBlock
  rw [List.append_assoc]
  refine wp_app (copyWords_ok (t := .r4) (sr := .r4) (d₁ := Layout.oPkSeed) (d₂ := oKey) (w := 4) (by decide) (by decide)
    (by decide) (by decide) (by rw [hs.r4, oPkSeed_eq]; omega) (by rw [hs.r4, oKey_eq]; omega)
    (by rw [hs.r4]; exact hs.rdIn (by decide)) (by rw [hs.r4]; exact hs.wrIn (by decide))
    (by rw [hs.r4]; exact disjS S (.inl (by decide)) (by decide) (by decide))) fun s₁ c₁ => ?_
  rw [hs.r4] at c₁
  have h4₁ : s₁.gpr .r4 = S := by rw [c₁.gpr _ (by decide) (by decide), hs.r4]
  have hs₁ : Scr s₁ S := hs.keep (by rw [h4₁, hs.r4]) c₁.keep
  refine wp_app (zeroWords_ok (t := .r4) (d := oKey + 16) (w := 12) (by decide) (by decide) (by rw [h4₁, oKey_eq]; omega)
    (by rw [h4₁]; exact hs₁.wrIn (by decide))) fun s₂ c₂ => ?_
  rw [h4₁] at c₂
  have h4₂ : s₂.gpr .r4 = S := by rw [c₂.gpr _ (by decide) (by decide), h4₁]
  have hs₂ : Scr s₂ S := hs₁.keep (by rw [h4₂, h4₁]) c₂.keep
  refine WP.mono (words_ok (t := .r12) (D := at' S oMid) (F := hvB Spec.Sha256.H0) (I := fun u => Scr u S) 8
    (by decide) hs₂ fun j hj u cu hu => ?_) fun s₃ ⟨c₃, _⟩ => ?_
  · refine movI_ok fun u₁ v₁ => ?_
    have h4 : u₁.gpr .r4 = S := by rw [v₁.other _ (by decide), hu.r4]
    refine wp_str' (by rw [oMid_eq]; omega) (by rw [h4]; rw [oMid_eq]; omega)
      (by rw [h4, v₁.wr]; exact hu.wrIn (by rw [oMid_eq]; omega)) fun u₂ m₂ => WP.block_nil ⟨?_, ?_⟩
    · refine ⟨fun r h _ => by rw [m₂.gpr, v₁.other _ h], (upd_keep v₁).trans (mupd_keep m₂), fun q hq => ?_, ?_⟩
      · rw [m₂.mem, h4, v₁.mem, ← at'_add, at'_add S oMid (4 * j), st_byte _ _ _ hq, v₁.gpr,
          h0_word j hj q hq]
      · rw [m₂.mem, h4, v₁.mem, ← at'_add]; exact frame_writeW32 _ _ _
    · exact hu.keep (by rw [m₂.gpr, h4, hu.r4]) ((upd_keep v₁).trans (mupd_keep m₂))
  -- the pieces together
  have fK : ∀ j, 16 ≤ j → j < 64 → s₃.mem (at' S oKey + BitVec.ofNat 64 j) = s₂.mem (at' S oKey + BitVec.ofNat 64 j) :=
    fun j h₁ h₂ => c₃.frame.bytes (R := ⟨at' S oKey, 64⟩) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact disjS S (.inl (by decide)) (by decide) (by decide))
      (show 64 ≤ 2 ^ 64 by decide) (by omega)
  refine ⟨fun r hr => by rw [c₃.gpr r hr hr, c₂.gpr r hr hr, c₁.gpr r hr hr], c₁.keep.trans (c₂.keep.trans c₃.keep),
    fun j hj => ?_, c₃.bytes, ?_⟩
  · by_cases h16 : j < 16
    · rw [ite_eq_left h16, c₃.frame.bytes (R := ⟨at' S oKey, 64⟩) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact disjS S (.inl (by decide)) (by decide) (by decide))
        (show 64 ≤ 2 ^ 64 by decide) hj]
      rw [c₂.frame.bytes (R := ⟨at' S oKey, 16⟩) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact disjS S (.inl (by decide)) (by decide) (by decide))
        (show 16 ≤ 2 ^ 64 by decide) h16, c₁.bytes j h16]
    · rw [ite_eq_right h16, fK j (by omega) hj]
      have := c₂.bytes (j - 16) (by omega)
      rw [← at'_add] at this ⊢; rwa [show oKey + 16 + (j - 16) = oKey + j by omega] at this
  · refine ((c₁.frame.sub fun r hr => ?_).trans (c₂.frame.sub fun r hr => ?_)).trans (c₃.frame.mono fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self .., Region.sub_prefix (by decide)⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self .., Offset.sub _ (by decide) (by decide)⟩
    · simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

/-! ## The call -/

/-- What the compression function reads, and what it writes. -/
abbrev callRd (S : BitVec 32) : List Region := [⟨at' S oKey, 64 * 1⟩]
abbrev callWr (S : BitVec 32) : List Region := [⟨at' S oMid, 32⟩, ⟨at' S oScr, 112⟩]

/-- The arguments of the call, after the block (`u`). -/
structure Args (S : BitVec 32) (u t : State) : Prop where
  r0 : t.gpr .r0 = S + BitVec.ofNat 32 oMid
  r1 : t.gpr .r1 = S + BitVec.ofNat 32 oKey
  r2 : t.gpr .r2 = BitVec.ofNat 32 1
  r3 : t.gpr .r3 = S + BitVec.ofNat 32 oScr
  rest : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → t.gpr r = u.gpr r
  mem : t.mem = u.mem
  keep : Keep u t

theorem args_ok {u : State} {S : BitVec 32} (h4 : u.gpr .r4 = S) :
    WP isa (.block (([.dp .add .r0 .r4 (.imm (BitVec.ofNat 32 oMid))] : List Instr) ++ lea .r1 .r4 oKey ++
      ([.mov .r2 (.imm 1), .dp .add .r3 .r4 (.imm (BitVec.ofNat 32 oScr))] : List Instr))) u (Args S u) := by
  rw [List.append_assoc, List.singleton_append]
  refine wp_dp (op := .add) (eval_imm (by decide)) fun t₁ u₁ => lea_ok (.inl (by decide)) fun t₂ u₂ => ?_
  refine wp_mov (eval_imm (by decide)) fun t₃ u₃ => wp_dp (op := .add) (eval_imm (by decide)) fun t₄ u₄ =>
    WP.block_nil ?_
  refine ⟨?_, ?_, ?_, ?_, fun r h0 h1 h2 h3 => ?_, by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem],
    (upd_keep u₁).trans ((upd_keep u₂).trans ((upd_keep u₃).trans (upd_keep u₄)))⟩
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]; simp only [dpAp, h4]
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), h4]
  · rw [u₄.other _ (by decide), u₃.gpr]; rfl
  · rw [u₄.gpr]; simp only [dpAp]; rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h4]
  · rw [u₄.other _ h3, u₃.other _ h2, u₂.other _ h1, u₁.other _ h0]

theorem call_pre {u t : State} {S : BitVec 32} (hs : Scr t S) (ha : Args S u t) :
    Proof.Sha256.compressArm.pre (t.callEntry.withRegions (callRd S) (callWr S)) ∧
      Covers (callRd S ++ callWr S) (t.rd ++ t.wr) ∧ Covers (callWr S) t.wr := by
  have hf : S.toNat + 65536 ≤ 2 ^ 32 := hs.fit
  have ce : ∀ r : Reg, r ∉ linkRegs → (t.callEntry.withRegions (callRd S) (callWr S)).gpr r = t.gpr r :=
    fun r hr => by rw [State.withRegions_gpr]; exact State.callEntry_gpr _ hr
  have hcov : ∀ r ∈ callRd S ++ callWr S, ∃ r' ∈ t.wr, ∃ off,
      r.base = r'.base + BitVec.ofNat 64 off ∧ off + r.len ≤ r'.len := by
    intro r hr
    simp only [callRd, callWr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, hs.wr, oKey, rfl, by show oKey + 64 * 1 ≤ scratchLen; decide⟩
    · exact ⟨_, hs.wr, oMid, rfl, by show oMid + 32 ≤ scratchLen; decide⟩
    · exact ⟨_, hs.wr, oScr, rfl, by show oScr + 112 ≤ scratchLen; decide⟩
  refine ⟨?_, Covers.of_sub fun r hr => (by
      obtain ⟨r', hr', off, e, h⟩ := hcov r hr; exact ⟨r', List.mem_append_right _ hr', off, e, h⟩),
    Covers.of_sub fun r hr => hcov r (List.mem_append_right _ hr)⟩
  simp only [Proof.Sha256.compressArm, ce .r0 (by decide), ce .r1 (by decide), ce .r2 (by decide), ce .r3 (by decide),
    ha.r0, ha.r1, ha.r2, ha.r3, State.withRegions_rd, State.withRegions_wr,
    addr_at' (show S.toNat + oMid < 2 ^ 32 by rw [oMid_eq]; omega),
    addr_at' (show S.toNat + oKey < 2 ^ 32 by rw [oKey_eq]; omega),
    addr_at' (show S.toNat + oScr < 2 ^ 32 by rw [oScr_eq]; omega),
    toNat_lea (show S.toNat + oMid < 2 ^ 32 by rw [oMid_eq]; omega),
    toNat_lea (show S.toNat + oKey < 2 ^ 32 by rw [oKey_eq]; omega),
    toNat_lea (show S.toNat + oScr < 2 ^ 32 by rw [oScr_eq]; omega), show (BitVec.ofNat 32 1).toNat = 1 from rfl]
  refine ⟨by first | trivial | rfl, by first | trivial | rfl, disjS S (.inr (by decide)) (by decide) (by decide),
    disjS S (.inl (by decide)) (by decide) (by decide), disjS S (.inl (by decide)) (by decide) (by decide),
    by rw [oMid_eq]; omega, by rw [oKey_eq]; omega, by rw [oScr_eq]; omega⟩

/-- The key's block, as `BPost` has it. -/
theorem keyBlk_getD (m : Mem) (S : BitVec 32) {j : Nat} (hj : j < 64) :
    (if j < 16 then m (at' S Layout.oPkSeed + BitVec.ofNat 64 j) else 0) =
      (bytesAt m (at' S Layout.oPkSeed) 16 ++
        Spec.SlhDsa.toByte 0 (64 - (bytesAt m (at' S Layout.oPkSeed) 16).length)).getD j 0 := by
  have hk : (bytesAt m (at' S Layout.oPkSeed) 16).length = 16 := by simp [bytesAt]
  by_cases c : j < 16
  · rw [ite_eq_left c, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    simp [bytesAt, c]
  · rw [ite_eq_right c, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      ← List.getD_eq_getElem?_getD, Proof.SlhDsa.getD_toByte_zero]

theorem pres_args : ∀ r ∈ preserved, r ≠ .lr → r ≠ .r0 ∧ r ≠ .r1 ∧ r ≠ .r2 ∧ r ≠ .r3 ∧ r ≠ .r12 := by decide

theorem call_ok {s u t : State} {S : BitVec 32} (hs : Scr s S) (hb : BPost s S u) (ha : Args S u t) :
    WP isa (.call "vg_sha256_compress" Impl.Sha256.Arm.compress) t (MidPost s S) := by
  have hf : S.toNat + 65536 ≤ 2 ^ 32 := hs.fit
  have k := hb.keep.trans ha.keep
  have hst : Scr t S := hs.keep (by rw [ha.rest _ (by decide) (by decide) (by decide) (by decide), hb.gpr _ (by decide)]) k
  obtain ⟨hpre, hc, hw⟩ := call_pre hst ha
  refine WP.call Proof.Sha256.Arm.compress_verified.1 hpre hc hw (fun t' hrd hwr hsp hfr hcs _ hpost => ?_)
    Proof.Sha256.Arm.Stream.callee.noCalls
  have ce : ∀ r : Reg, r ∉ linkRegs → (t.callEntry.withRegions (callRd S) (callWr S)).gpr r = t.gpr r :=
    fun r hr => by rw [State.withRegions_gpr]; exact State.callEntry_gpr _ hr
  simp only [Proof.Sha256.compressArm, ce .r0 (by decide), ce .r1 (by decide), ce .r2 (by decide), ha.r0, ha.r1,
    ha.r2, State.withRegions_mem, State.callEntry_mem,
    addr_at' (show S.toNat + oMid < 2 ^ 32 by rw [oMid_eq]; omega),
    addr_at' (show S.toNat + oKey < 2 ^ 32 by rw [oKey_eq]; omega)] at hpost
  have hx : ∀ g ∈ preserved, g ≠ .lr → t'.gpr g = t.gpr g := hcs
  have h0 : Spec.Sha256.stateAt t.mem (at' S oMid) = Spec.Sha256.H0 :=
    stateAt_of_cont fun j hj => by rw [ha.mem]; exact hb.h0 j hj
  rw [show (BitVec.ofNat 32 1).toNat = 1 from rfl] at hpost
  have hblk : Spec.Sha256.compressBlocks Spec.Sha256.H0 t.mem (at' S oKey) 1 =
      md.compressList Spec.Sha256.H0 (bytesAt s.mem (at' S Layout.oPkSeed) 16 ++
        Spec.SlhDsa.toByte 0 (64 - (bytesAt s.mem (at' S Layout.oPkSeed) 16).length)) 1 :=
    md.compressBlocks_eq fun j hj => by rw [ha.mem, hb.key j (by omega), keyBlk_getD _ _ (by omega)]
  rw [h0, hblk] at hpost
  refine ⟨fun r hr hlr => ?_, by rw [hrd, k.rd], by rw [hwr, k.wr], by rw [hsp, k.sp], ?_, ?_⟩
  · obtain ⟨n0, n1, n2, n3, n12⟩ := pres_args r hr hlr
    rw [hx r hr hlr, ha.rest r n0 n1 n2 n3, hb.gpr r n12]
  · have hw : ∀ o l, o + l ≤ 1024 → Region.Sub ⟨at' S o, l⟩ ⟨State.addr S, workLen⟩ := fun o l h =>
      Offset.sub_base _ (by simp only [workLen]; omega)
    refine (hb.frame.sub fun r hr => ?_).trans ((by rw [← ha.mem]; exact hfr : Frame (callWr S) u.mem t'.mem).sub
      fun r hr => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, List.mem_singleton_self _, hw _ _ (by decide)⟩
      · exact ⟨_, List.mem_singleton_self _, hw _ _ (by decide)⟩
    · simp only [callWr, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, List.mem_singleton_self _, hw _ _ (by decide)⟩
      · exact ⟨_, List.mem_singleton_self _, hw _ _ (by decide)⟩
  · have c := cont_of_stateAt hpost
    refine List.ext_getElem (by simp [bytesAt, sha2Mid]) fun i h₁ _ => ?_
    simp only [bytesAt, List.length_map, List.length_range] at h₁
    simp only [bytesAt, sha2Mid, List.getElem_map, List.getElem_range]
    exact c i h₁

/-! ## `midInit` -/

theorem midInit_ok {s : State} {S : BitVec 32} (hs : Scr s S) : WP isa midInit s (MidPost s S) := by
  unfold midInit compressAt
  exact WP.seq (WP.mono (block_ok hs) fun u hb =>
    WP.seq (WP.mono (args_ok (by rw [hb.gpr _ (by decide), hs.r4])) fun t ha => call_ok hs hb ha))

/-- Code the taint analysis proves constant time from `r4`. -/
theorem taint4 {P : State → State → Prop} {c : Prog isa} (hr₄ : ∀ x y, P x y → x.gpr .r4 = y.gpr .r4)
    (h : ∃ hc, (taint.check (Taint.ofRegs [.r4]) c hc).isSome = true) : RelCT isa P c fun _ _ => True := by
  obtain ⟨_, h⟩ := h
  exact RelCT.taint (A := taint) (Taint.ofRegs [.r4]) (fun x y hp => Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hr₄ x y hp) h

theorem relSeq {A₁ A₂ B₁ B₂ : State → Prop} {c₁ c₂ : Prog isa} {Q : State → State → Prop}
    (hct : RelCT isa (fun a b => A₁ a ∧ A₂ b) c₁ fun _ _ => True)
    (h₁ : ∀ a, A₁ a → WP isa c₁ a B₁) (h₂ : ∀ b, A₂ b → WP isa c₁ b B₂)
    (hr : RelCT isa (fun a b => B₁ a ∧ B₂ b) c₂ Q) : RelCT isa (fun a b => A₁ a ∧ A₂ b) (.seq c₁ c₂) Q :=
  RelCT.seq (RelCT.mono (RelCT.wp hct fun a b h => ⟨h₁ a h.1, h₂ b h.2⟩) (fun _ _ h => h) fun _ _ h => h.2) hr

theorem ck_block : ∃ hc, (taint.check (Taint.ofRegs [.r4]) (.block midBlock) hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem ck_args : ∃ hc, (taint.check (Taint.ofRegs [.r4])
    (.block (([.dp .add .r0 .r4 (.imm (BitVec.ofNat 32 oMid))] : List Instr) ++ lea .r1 .r4 oKey ++
      ([.mov .r2 (.imm 1), .dp .add .r3 .r4 (.imm (BitVec.ofNat 32 oScr))] : List Instr))) hc).isSome = true :=
  ⟨_, by taint_decide⟩

/-- `midInit` in two runs with `scratch` at `S` in each. -/
theorem midInit_ct {A₁ A₂ : State → Prop} {S : BitVec 32} (h₁ : ∀ a, A₁ a → Scr a S) (h₂ : ∀ b, A₂ b → Scr b S) :
    RelCT isa (fun a b => A₁ a ∧ A₂ b) midInit fun _ _ => True := by
  unfold midInit compressAt
  refine relSeq (B₁ := fun u => ∃ a, A₁ a ∧ BPost a S u) (B₂ := fun u => ∃ b, A₂ b ∧ BPost b S u)
    (taint4 (fun x y ⟨hx, hy⟩ => by rw [(h₁ x hx).r4, (h₂ y hy).r4]) ck_block)
    (fun a ha => WP.mono (block_ok (h₁ a ha)) fun u hu => ⟨a, ha, hu⟩)
    (fun b hb => WP.mono (block_ok (h₂ b hb)) fun u hu => ⟨b, hb, hu⟩) ?_
  refine relSeq (B₁ := fun t => ∃ a u, A₁ a ∧ BPost a S u ∧ Args S u t)
    (B₂ := fun t => ∃ b u, A₂ b ∧ BPost b S u ∧ Args S u t)
    (taint4 (fun x y ⟨⟨a, ha, hx⟩, ⟨b, hb, hy⟩⟩ => by
      rw [hx.gpr _ (by decide), hy.gpr _ (by decide), (h₁ a ha).r4, (h₂ b hb).r4]) ck_args)
    (fun x ⟨a, ha, hx⟩ => WP.mono (args_ok (by rw [hx.gpr _ (by decide), (h₁ a ha).r4])) fun t ht => ⟨a, x, ha, hx, ht⟩)
    (fun y ⟨b, hb, hy⟩ => WP.mono (args_ok (by rw [hy.gpr _ (by decide), (h₂ b hb).r4])) fun t ht => ⟨b, y, hb, hy, ht⟩) ?_
  refine RelCT.call Proof.Sha256.Arm.compress_verified.1 Proof.Sha256.Arm.compress_verified.2.1 (callRd S) (callWr S)
    fun x y ⟨⟨a, u, ha, hu, hx⟩, ⟨b, v, hb, hv, hy⟩⟩ => ?_
  have sx : Scr x S := (h₁ a ha).keep (by rw [hx.rest _ (by decide) (by decide) (by decide) (by decide),
    hu.gpr _ (by decide)]) (hu.keep.trans hx.keep)
  have sy : Scr y S := (h₂ b hb).keep (by rw [hy.rest _ (by decide) (by decide) (by decide) (by decide),
    hv.gpr _ (by decide)]) (hv.keep.trans hy.keep)
  obtain ⟨p₁, c₁, w₁⟩ := call_pre sx hx
  obtain ⟨p₂, c₂, w₂⟩ := call_pre sy hy
  have ce : ∀ (w : State) (r : Reg), r ∉ linkRegs → (w.callEntry.withRegions (callRd S) (callWr S)).gpr r = w.gpr r :=
    fun w r hr => by rw [State.withRegions_gpr]; exact State.callEntry_gpr _ hr
  refine ⟨p₁, p₂, ⟨?_, ?_, ?_, ?_⟩, c₁, w₁, c₂, w₂⟩
  · rw [ce _ _ (by decide), ce _ _ (by decide), hx.r0, hy.r0]
  · rw [ce _ _ (by decide), ce _ _ (by decide), hx.r1, hy.r1]
  · rw [ce _ _ (by decide), ce _ _ (by decide), hx.r2, hy.r2]
  · rw [ce _ _ (by decide), ce _ _ (by decide), hx.r3, hy.r3]

/-! ## Frames -/

theorem midInit_noFrames : midInit.noFrames = true := by lit_decide

/-- What the cleanup of its callers needs of `midInit`: no frame and no
indirect call. -/
theorem midInit_codeOk : Arm.Scrub.CodeOk midInit 0 := by lit_decide

end VG.Proof.SlhDsa.Arm.Sha2Mid
