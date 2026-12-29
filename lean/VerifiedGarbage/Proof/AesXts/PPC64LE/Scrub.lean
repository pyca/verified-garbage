module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.AesXts.PPC64LE
public import VerifiedGarbage.Impl.AesXts.PPC64LE.Fn
public import VerifiedGarbage.Impl.AesXts.PPC64LEUnit
public import VerifiedGarbage.Proof.AesCbc.PPC64LE.CT
public import VerifiedGarbage.Proof.AesCbc.PPC64LE.Call
public import VerifiedGarbage.Proof.AesCbc.PPC64LE.Group
public import VerifiedGarbage.Proof.AesCbc.PPC64LE.Vec
public import VerifiedGarbage.Proof.AesXts.PPC64LE.Rounds
public import VerifiedGarbage.Proof.AesXts.PPC64LE.Unit.Dec
public import VerifiedGarbage.Proof.AesXts.Spec
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Spec.Aes
public import VerifiedGarbage.Spec.Xts.Contract
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Aes.PPC64LE.Crypto.Groups
import VerifiedGarbage.Proof.Aes.ScrubLocal
import VerifiedGarbage.Proof.AesXts.Alpha
import VerifiedGarbage.Proof.AesXts.PPC64LE.Steps
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Impl.AesXts.PPC64LE
meta import VerifiedGarbage.Proof.Aes.PPC64LE.Crypto.Groups
meta import VerifiedGarbage.Proof.AesCbc.PPC64LE.CT
meta import VerifiedGarbage.Proof.AesCbc.PPC64LE.Call
meta import VerifiedGarbage.Proof.AesCbc.PPC64LE.Group
meta import VerifiedGarbage.Proof.AesCbc.PPC64LE.Vec
meta import VerifiedGarbage.Proof.AesXts.Alpha
meta import VerifiedGarbage.Proof.AesXts.PPC64LE.Rounds
meta import VerifiedGarbage.Proof.AesXts.PPC64LE.Steps
meta import VerifiedGarbage.Proof.AesXts.PPC64LE.Unit.Dec
meta import VerifiedGarbage.Proof.AesXts.Spec
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Step
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Spec.Xts.Contract
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub

/-!
# XTS-AES on PPC64LE: one block

`body_ok`: one block takes AES-CBC's loop invariant (`Proof/AesCbc/PPC64LE/Loop.lean`)
from `k` to `k + 1` blocks, for `xtsMode enc`, by the block function in that
direction: the tweak XORed into the block (`preA_wp`), the call, the tweak
XORed in again, and the tweak times `α` (`mulA_wp`). `body_ct`: it is
constant time, by AES-CBC's `body_ct`.
-/

@[expose] public section

namespace VG.Proof.AesXts.PPC64LE

open VG VG.PPC64LE VG.Impl.AesXts.PPC64LE
open VG.Impl.AesCbc.PPC64LE (xorInto callArgs advance encCall decCall)
open VG.Proof.AesCbc (xorMem xorMem_frame xorMem_bytes aesWith_state aesInvWith_state set_prefix Mode ciphOf)
open VG.Proof.AesCbc.PPC64LE
open VG.Spec.Aes (bytesAt)

theorem one {r : Region} {P : Addr} (hd : (⟨P, 16⟩ : Region).Disjoint r) :
    ∀ r' ∈ [r], (⟨P, 16⟩ : Region).Disjoint r' := fun r' hr' => by
  simp only [List.mem_singleton] at hr'; subst hr'; exact hd

theorem preserved_ne' {r : Reg} (hr : r ∈ preserved) : r ≠ .r9 ∧ r ≠ .r10 ∧ r ≠ .r11 ∧ r ≠ .r12 := by
  revert hr; cases r <;> decide

/-- The tweak XORed into block `k`, and the arguments of the call. -/
theorem preA_wp {M : Mode} {s₀ : State} (hp : UPre s₀) {k : Nat} (hk : k < N s₀)
    {s : State} (h : LInv M s₀ k s) :
    WP isa (.block pre) s (Pre s₀ (blk s₀ k) (xorMem s.mem (blk s₀ k) (Iv s₀)) s) := by
  obtain hR := h.regs hp
  obtain hW := h.wrs hp
  refine xorInto_wp (P := blk s₀ k) (Q := Iv s₀) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) h.r17 h.r16
    (by rw [hR]; exact in_rw (by simp) (hp.cBlk0 hk)) (by rw [hR]; exact in_rw (by simp) (hp.cBlk8 hk))
    (by rw [hR]; exact in_rw (by simp) cIv0) (by rw [hR]; exact in_rw (by simp) cIv8)
    (by rw [hW]; exact in_rw (by simp) (hp.cBlk0 hk)) (by rw [hW]; exact in_rw (by simp) (hp.cBlk8 hk))
    fun s₁ g₁ mem₁ rd₁ wr₁ => callArgs_pre hp hk h (fun r hr => by
      obtain ⟨-, -, -, -, -, h9, h10⟩ := preserved_ne hr
      exact g₁ r h9 h10) mem₁ rd₁ wr₁

/-- One block in the direction `enc`, by the block function `f`, which
computes `ciphOf enc` on bytes. -/
theorem body_ok (enc : Bool) {f : Nat → List Byte → Spec.Aes.State → Spec.Aes.State} {name : String}
    {c : Prog isa}
    (ok : ∀ s, (Proof.Aes.blocksPPC64LE f).pre s →
      ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ (Proof.Aes.blocksPPC64LE f).post s s')
    (nf : c.noFrames = true)
    (hf : ∀ R w m p, (f R w (Spec.Aes.stateAt m p)).toList = ciphOf enc R w (bytesAt m p 16)) :
    BodyOk (AesXts.xtsMode enc) (.seq (.block pre) (.seq (.call name c) (.block post))) := by
  intro s₀ hp k hk s h
  refine WP.seq (WP.mono (preA_wp hp hk h) fun s₁ a => ?_)
  refine WP.seq (WP.mono (blk_call (name := name) ok nf a.pre) fun s₂ c => ?_)
  have g₂ (r : Reg) (hr : r ∈ preserved) : s₂.gpr r = s.gpr r := by rw [c.saved r hr, a.saved r hr]
  obtain hW₂ : s₂.wr = [ivR s₀, dataR s₀, scrR s₀] := by rw [c.wr, a.wr, h.wrs hp]
  obtain hR₂ : s₂.rd ++ s₂.wr = [schR s₀, ivR s₀, dataR s₀, scrR s₀] := by
    rw [c.rd, c.wr, a.rd, a.wr, h.regs hp]
  rw [post, List.append_assoc]
  refine xorInto_wp (P := blk s₀ k) (Q := Iv s₀) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by rw [g₂ .r17 (by decide), h.r17]) (by rw [g₂ .r16 (by decide), h.r16])
    (by rw [hR₂]; exact in_rw (by simp) (hp.cBlk0 hk)) (by rw [hR₂]; exact in_rw (by simp) (hp.cBlk8 hk))
    (by rw [hR₂]; exact in_rw (by simp) cIv0) (by rw [hR₂]; exact in_rw (by simp) cIv8)
    (by rw [hW₂]; exact in_rw (by simp) (hp.cBlk0 hk)) (by rw [hW₂]; exact in_rw (by simp) (hp.cBlk8 hk))
    fun s₃ g₃ mem₃ rd₃ wr₃ => ?_
  have g₃' (r : Reg) (hr : r ∈ preserved) : s₃.gpr r = s.gpr r := by
    obtain ⟨-, -, -, -, -, h9, h10⟩ := preserved_ne hr
    rw [g₃ r h9 h10, g₂ r hr]
  obtain hR₃ : s₃.rd ++ s₃.wr = [schR s₀, ivR s₀, dataR s₀, scrR s₀] := by rw [rd₃, wr₃, hR₂]
  obtain hW₃ : s₃.wr = [ivR s₀, dataR s₀, scrR s₀] := by rw [wr₃, hW₂]
  refine mulA_wp (Q := Iv s₀) (by rw [g₃' .r16 (by decide), h.r16])
    (by rw [hR₃]; exact in_rw (by simp) cIv0) (by rw [hR₃]; exact in_rw (by simp) cIv8)
    (by rw [hW₃]; exact in_rw (by simp) cIv0) (by rw [hW₃]; exact in_rw (by simp) cIv8)
    fun s₄ g₄ mem₄ rd₄ wr₄ => advance_regs (s := s₄) hk
      (by rw [g₄ _ (by decide) (by decide) (by decide) (by decide), g₃' .r17 (by decide), h.r17])
      (by rw [g₄ _ (by decide) (by decide) (by decide) (by decide), g₃' .r18 (by decide), h.r18])
      fun s₅ r17₅ r18₅ keep₅ mem₅ rd₅ wr₅ => ?_
  have g (r : Reg) (hr : r ∈ preserved) (h17 : r ≠ .r17) (h18 : r ≠ .r18) : s₅.gpr r = s.gpr r := by
    obtain ⟨h9, h10, h11, h12⟩ := preserved_ne' hr
    rw [keep₅ r h17 h18, g₄ r h9 h10 h11 h12, g₃' r hr]
  -- Memory.
  obtain f₁ : Frame [⟨blk s₀ k, 16⟩] s.mem s₁.mem := by rw [a.mem]; exact xorMem_frame _ _ _
  obtain f₃ : Frame [⟨blk s₀ k, 16⟩] s₂.mem s₃.mem := by rw [mem₃]; exact xorMem_frame _ _ _
  obtain f₄ : Frame [ivR s₀] s₃.mem s₄.mem := by rw [mem₄]; exact alphaMem_frame _ _
  obtain fStep : Frame [⟨blk s₀ k, 16⟩, ivR s₀, ⟨S s₀, 2064⟩] s.mem s₅.mem := by
    rw [mem₅]
    refine (f₁.sub fun r hr => ?_).trans ((c.frame.sub fun r hr => ?_).trans
      ((f₃.sub fun r hr => ?_).trans (f₄.sub fun r hr => ?_)))
    · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, by simp, fun _ h => h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, by simp, fun _ h => h⟩
      · exact ⟨⟨S s₀, 2064⟩, by simp, Region.sub_prefix (by decide)⟩
    · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, by simp, fun _ h => h⟩
    · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, by simp, fun _ h => h⟩
  obtain big₁ : Frame (Big s₀) s₀.mem s₁.mem :=
    (UPre.big_of h.frame).trans ((stepFrame hk (f₁.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, by simp, fun _ h => h⟩)).sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨ivR s₀, by simp, fun _ h => h⟩
      · exact ⟨dataR s₀, by simp, fun _ h => h⟩
      · exact ⟨scrR s₀, by simp, Region.sub_prefix (by decide)⟩)
  obtain callIv : ∀ r ∈ [⟨blk s₀ k, 16⟩, ⟨S s₀, 2048⟩], (ivR s₀).Disjoint r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hp.blk_iv hk).symm
    · exact hp.iv_scr.sub_right (Region.sub_prefix (by decide))
  obtain hlt : ((blks s₀).take k).length = k := by simp [Spec.Cbc.blocksAt]; omega_using [hk]
  -- The tweak on entry to the block, the new block, and the new tweak.
  obtain ivIn : bytesAt s₂.mem (Iv s₀) 16 = chainK (AesXts.xtsMode enc) s₀ k := by
    rw [bytesAt_frame c.frame callIv (by decide), a.mem,
      bytesAt_frame (xorMem_frame _ _ _) (one (hp.blk_iv hk).symm) (by decide), h.iv]
  obtain newBlk : bytesAt s₅.mem (blk s₀ k) 16 =
      Spec.Xts.block (ciphOf enc (R s₀) (wK s₀)) (Spec.Xts.next (iv0 s₀) k)
        ((blks s₀)[k]'(by simp [Spec.Cbc.blocksAt]; exact hk)) := by
    rw [mem₅, mem₄, bytesAt_frame (alphaMem_frame _ _) (one (hp.blk_iv hk)) (by decide), mem₃,
      xorMem_bytes _ (hp.blk_iv hk), ivIn, c.out, hf, UPre.sched_bytes hp big₁, a.mem,
      xorMem_bytes _ (hp.blk_iv hk), h.block hk, h.iv]
    simp only [chainK, AesXts.xtsMode_chain, hlt]
    rfl
  obtain newIv : bytesAt s₅.mem (Iv s₀) 16 = Spec.Xts.mulAlpha (chainK (AesXts.xtsMode enc) s₀ k) := by
    rw [mem₅, mem₄, alphaMem_bytes, mem₃,
      bytesAt_frame (xorMem_frame _ _ _) (one (hp.blk_iv hk).symm) (by decide), ivIn]
  obtain hl : (outK (AesXts.xtsMode enc) s₀ k).length = k := by
    rw [outK, Mode.length_out]; simp [Spec.Cbc.blocksAt]; omega_using [hk]
  obtain outSucc :
      outK (AesXts.xtsMode enc) s₀ (k + 1) = outK (AesXts.xtsMode enc) s₀ k ++ [bytesAt s₅.mem (blk s₀ k) 16] := by
    rw [newBlk]
    simp only [outK, AesXts.xtsMode_out, take_succ_blks s₀ hk, AesXts.crypt_snoc, hlt]
  refine ⟨?_, ?_, ?_, r17₅, r18₅, ?_, fun r hr hv => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g .r14 (by decide) (by decide) (by decide), h.r14]
  · rw [g .r15 (by decide) (by decide) (by decide), h.r15]
  · rw [g .r16 (by decide) (by decide) (by decide), h.r16]
  · rw [g .r19 (by decide) (by decide) (by decide), h.r19]
  · rw [g r hr (fun e => hv (by simp [e])) (fun e => hv (by simp [e])), h.keep r hr hv]
  · rw [rd₅, rd₄, rd₃, c.rd, a.rd, h.rd]
  · rw [wr₅, wr₄, wr₃, c.wr, a.wr, h.wr]
  · exact h.frame.trans (stepFrame hk fStep)
  · rw [hp.blocksAt_step hk fStep, h.data, outSucc,
      set_prefix _ _ _ hl (by simp [Spec.Cbc.blocksAt]; exact hk)]
  · rw [newIv]
    simp only [chainK, AesXts.xtsMode_chain, take_succ_blks s₀ hk, List.length_append, List.length_singleton,
      hlt, AesXts.next_succ]

theorem encBody_ok : BodyOk (AesXts.xtsMode true) encBody :=
  body_ok true Proof.Aes.PPC64LE.encryptBlocks_correct encryptBlocks_noFrames
    fun _ _ _ _ => (aesWith_state _ _ _ _).symm

theorem decBody_ok : BodyOk (AesXts.xtsMode false) decBody :=
  body_ok false Proof.Aes.PPC64LE.decryptBlocks_correct decryptBlocks_noFrames
    fun _ _ _ _ => (aesInvWith_state _ _ _ _).symm

/-! ## Constant time -/

theorem pre_taint : ∃ h, (taint.check (Taint.ofRegs vars) (.block pre) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem post_taint : ∃ h, (taint.check (Taint.ofRegs [.r16, .r17, .r18, .r19]) (.block post) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem encBody_ct : BodyCt (AesXts.xtsMode true) encBody :=
  fun hp hp' hq k => body_ct (m := fun s₀ k s => xorMem s.mem (blk s₀ k) (Iv s₀)) (fun hq k => pub_blk hq k)
    Proof.Aes.PPC64LE.encryptBlocks_correct Proof.Aes.PPC64LE.encryptBlocks_ct encryptBlocks_noFrames
    pre_taint post_taint (@fun _ hp _ hk _ h => preA_wp hp hk h) hp hp' hq k

theorem decBody_ct : BodyCt (AesXts.xtsMode false) decBody :=
  fun hp hp' hq k => body_ct (m := fun s₀ k s => xorMem s.mem (blk s₀ k) (Iv s₀)) (fun hq k => pub_blk hq k)
    Proof.Aes.PPC64LE.decryptBlocks_correct Proof.Aes.PPC64LE.decryptBlocks_ct decryptBlocks_noFrames
    pre_taint post_taint (@fun _ hp _ hk _ h => preA_wp hp hk h) hp hp' hq k

end VG.Proof.AesXts.PPC64LE

end

/-!
# XTS-AES on PPC64LE: the contracts

`Verified` for `vg_aes_xts_encrypt` and `vg_aes_xts_decrypt`: AES-CBC's
`batched_wp` and `batched_ct` (`Proof/AesCbc/PPC64LE/`) with the bodies of
`Body.lean` and the groups of eight blocks proven here (`vgroup_ok`: the
tweaks doubled in two words and saved in the slots, then the blocks in
vector registers through `Proof/Aes/PPC64LE/Crypto/`'s rounds), and the
contracts of `Spec/Xts/Contract.lean` from `modePPC64LE (xtsMode enc)`.

The groups keep round keys 1–9 in `kreg 1` … `kreg 9` (`KeysIn`), which
`preload` loads once before the first group (`preload_ok`): AES-CBC's
`batchedX_wp` and `batchedX_ct` carry them from group to group, and the
rounds with them are `Rounds.lean`'s `aesRes_ok`.
-/

@[expose] public section

namespace VG.Proof.AesXts.PPC64LE

open VG VG.PPC64LE VG.Impl.AesXts.PPC64LE
open VG.Proof.AesCbc (ciphOf)
open VG.Proof.AesCbc.PPC64LE
open VG.Proof.AesCbc (xorMem xorMem_frame xorMem_bytes copyMem copyMem_frame copyMem_bytes aesWith_state
  aesInvWith_state)
open VG.Impl.AesCbc.PPC64LE (slot advance8 vsetup xorSlots)
open VG.Spec.Aes (bytesAt)

/-! ## Eight blocks at a time -/

/-- XTS extends its output one block at a time. -/
theorem xts_steps (enc : Bool) :
    Steps (AesXts.xtsMode enc) fun R w x c => Spec.Xts.block (ciphOf enc R w) c x := by
  intro R w t xs x
  simp only [AesXts.xtsMode_out, AesXts.xtsMode_chain, AesXts.crypt_snoc]

/-- The tweak after block `i` is the one before it times `α`. -/
theorem xts_chain (enc : Bool) (s₀ : State) {i : Nat} (hi : i < N s₀) :
    chainK (AesXts.xtsMode enc) s₀ (i + 1) = Spec.Xts.mulAlpha (chainK (AesXts.xtsMode enc) s₀ i) := by
  obtain hlt : ((blks s₀).take i).length = i := by simp [Spec.Cbc.blocksAt]; omega_using [hi]
  simp only [chainK, AesXts.xtsMode_chain, take_succ_blkOf s₀ hi, List.length_append, List.length_singleton,
    hlt, AesXts.next_succ]

/-! ## The tweak in two words -/

/-- The 16 bytes of the words `a` (bytes 0–7) and `b` (8–15), little-endian. -/
def wb (a b : BitVec 64) : List Byte :=
  (List.range 8).map (fun j => a.extractLsb' (8 * j) 8) ++ (List.range 8).map (fun j => b.extractLsb' (8 * j) 8)

theorem bytes_pair (m : Mem) (P : Addr) (a b : BitVec 64) :
    bytesAt ((m.writeW P a).writeW (P + BitVec.ofNat 64 8) b) P 16 = wb a b := by
  rw [show (16 : Nat) = 8 + 8 from rfl, AesXts.bytesAt_append,
    AesXts.bytesAt_writeW_below _ _ _ (a := 8) (n := 8) (by decide) (by decide),
    AesXts.bytesAt_writeW (k := 8) _ _ _ (by decide), AesXts.bytesAt_writeW (k := 8) _ _ _ (by decide)]
  rfl

theorem bytes_read (m : Mem) (P : Addr) :
    bytesAt m P 16 = wb (m.readW P 64) (m.readW (P + BitVec.ofNat 64 8) 64) := by
  rw [show (16 : Nat) = 8 + 8 from rfl, AesXts.bytesAt_append, AesXts.bytesAt_readW (k := 8),
    AesXts.bytesAt_readW (k := 8)]
  rfl

/-- The low word of the tweak times `α`. -/
abbrev aLo (a b : BitVec 64) : BitVec 64 := (a <<< 1) ^^^ (if b.msb then (0x87 : BitVec 64) else 0)
/-- The high word of the tweak times `α`. -/
abbrev aHi (a b : BitVec 64) : BitVec 64 := (b <<< 1) ||| (if a.msb then (1 : BitVec 64) else 0)

theorem wb_alpha (a b : BitVec 64) : wb (aLo a b) (aHi a b) = Spec.Xts.mulAlpha (wb a b) := by
  let P : Addr := 0
  let m : Mem := (Mem.writeW (fun _ => 0) P a).writeW (P + BitVec.ofNat 64 8) b
  obtain ha : m.readW P 64 = a := by
    simp only [m]
    rw [Mem.readW_writeW_sep (Offset.sep_base P (n := 8) (e := 8) (k := 8) (by decide) (by decide))
      (by decide), Mem.readW_writeW_self64]
  obtain hb : m.readW (P + BitVec.ofNat 64 8) 64 = b := Mem.readW_writeW_self64 _ _ _
  obtain e := AesXts.mulAlpha_words64 m P
  rw [ha, hb, bytes_pair, bytes_pair] at e
  exact e

/-! ## Steps that leave the vector registers as they were -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wpV_li {d : Reg} {imm : Nat} (h : imm < 2 ^ 15)
    (k : ∀ s', Upd s s' d (BitVec.ofNat 64 imm) → s'.vpr = s.vpr → WP isa (.block is) s' Q) :
    WP isa (.block (.li d imm :: is)) s Q :=
  WP.cons (exec_li h) (k _ (Upd.write _ _ _) rfl)

theorem wpV_sub {d n m : Reg}
    (k : ∀ s', Upd s s' d (s.gpr n - s.gpr m) → s'.vpr = s.vpr → WP isa (.block is) s' Q) :
    WP isa (.block (.sub d n m :: is)) s Q :=
  WP.cons exec_sub (k _ (Upd.write _ _ _) rfl)

theorem wpV_and {d n m : Reg}
    (k : ∀ s', Upd s s' d (s.gpr n &&& s.gpr m) → s'.vpr = s.vpr → WP isa (.block is) s' Q) :
    WP isa (.block (.logic .and d n m :: is)) s Q :=
  WP.cons exec_logic (k _ (Upd.write _ _ _) rfl)

theorem wpV_xor {d n m : Reg}
    (k : ∀ s', Upd s s' d (s.gpr n ^^^ s.gpr m) → s'.vpr = s.vpr → WP isa (.block is) s' Q) :
    WP isa (.block (.logic .xor d n m :: is)) s Q :=
  WP.cons exec_logic (k _ (Upd.write _ _ _) rfl)

theorem wpV_or {d n m : Reg}
    (k : ∀ s', Upd s s' d (s.gpr n ||| s.gpr m) → s'.vpr = s.vpr → WP isa (.block is) s' Q) :
    WP isa (.block (.logic .or d n m :: is)) s Q :=
  WP.cons exec_logic (k _ (Upd.write _ _ _) rfl)

theorem wpV_lsr {d n : Reg} {sh : Nat} (h : sh < 64)
    (k : ∀ s', Upd s s' d (s.gpr n >>> sh) → s'.vpr = s.vpr → WP isa (.block is) s' Q) :
    WP isa (.block (.lsr .d d n sh :: is)) s Q :=
  WP.cons (exec_lsr_d h) (k _ (Upd.write _ _ _) rfl)

theorem wpV_lsl {d n : Reg} {sh : Nat} (h : sh < 64)
    (k : ∀ s', Upd s s' d (s.gpr n <<< sh) → s'.vpr = s.vpr → WP isa (.block is) s' Q) :
    WP isa (.block (.lsl d n sh :: is)) s Q :=
  WP.cons (exec_lsl h) (k _ (Upd.write _ _ _) rfl)

theorem wpV_addi {d n : Reg} {imm : Nat} (hn : n ≠ .r0) (h : imm < 2 ^ 15)
    (k : ∀ s', Upd s s' d (s.gpr n + BitVec.ofNat 64 imm) → s'.vpr = s.vpr → WP isa (.block is) s' Q) :
    WP isa (.block (.addi d n imm :: is)) s Q :=
  WP.cons (exec_addi hn h) (k _ (Upd.write _ _ _) rfl)

theorem wpV_subi {d n : Reg} {imm : Nat} (hn : n ≠ .r0) (h : imm ≤ 2 ^ 15)
    (k : ∀ s', Upd s s' d (s.gpr n - BitVec.ofNat 64 imm) → s'.vpr = s.vpr → WP isa (.block is) s' Q) :
    WP isa (.block (.subi d n imm :: is)) s Q :=
  WP.cons (exec_subi hn h) (k _ (Upd.write _ _ _) rfl)

theorem wpV_ld {t n : Reg} {off : Nat} {a : Addr} (hn : n ≠ .r0) (ho : off < 2 ^ 15 ∧ off % 4 = 0)
    (ha : s.gpr n + BitVec.ofNat 64 off = a) (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : ∀ s', Upd s s' t (s.mem.readW a 64) → s'.vpr = s.vpr → WP isa (.block is) s' Q) :
    WP isa (.block (.load .d t n off :: is)) s Q := by
  refine WP.cons (s' := s.write t (s.mem.readW a 64)) ?_ (k _ (Upd.write _ _ _) rfl)
  rw [exec_load_d hn ho (by rw [ha]; exact hin), ha]

theorem wpV_std {t n : Reg} {off : Nat} {a : Addr} (hn : n ≠ .r0) (ho : off < 2 ^ 15 ∧ off % 4 = 0)
    (ha : s.gpr n + BitVec.ofNat 64 off = a) (hout : InRegions s.wr a 8)
    (k : ∀ s', Mupd s s' (s.mem.writeW a (s.gpr t)) → s'.vpr = s.vpr → WP isa (.block is) s' Q) :
    WP isa (.block (.store .d t n off :: is)) s Q := by
  refine WP.cons (s' := { s with mem := s.mem.writeW a (s.gpr t) }) ?_ (k _ ⟨rfl, rfl, rfl, rfl⟩ rfl)
  rw [exec_store_d hn ho (by rw [ha]; exact hout), ha]

end

/-- `dbl`: the tweak in `r9` and `r10` times `α`. -/
theorem dbl_wp {s : State} {rest : List Instr} {Φ : State → Prop}
    (k : ∀ s', s'.gpr .r9 = aLo (s.gpr .r9) (s.gpr .r10) → s'.gpr .r10 = aHi (s.gpr .r9) (s.gpr .r10) →
      (∀ r, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .r12 → s'.gpr r = s.gpr r) →
      s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr → s'.vpr = s.vpr → WP isa (.block rest) s' Φ) :
    WP isa (.block (dbl ++ rest)) s Φ := by
  simp only [dbl, List.cons_append, List.nil_append]
  refine wpV_lsr (by decide) fun s₃ u₃ v₃ => wpV_li (by decide) fun s₄ u₄ v₄ => wpV_sub fun s₅ u₅ v₅ => ?_
  refine wpV_li (by decide) fun s₆ u₆ v₆ => wpV_and fun s₇ u₇ v₇ => ?_
  refine wpV_lsr (by decide) fun s₈ u₈ v₈ => wpV_lsl (by decide) fun s₉ u₉ v₉ => wpV_xor fun s₁₀ u₁₀ v₁₀ => ?_
  refine wpV_lsl (by decide) fun s₁₁ u₁₁ v₁₁ => wpV_or fun s₁₂ u₁₂ v₁₂ => ?_
  refine k s₁₂ ?_ ?_ (fun r h9 h10 h11 h12 => ?_) ?_ ?_ ?_ ?_
  · rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.gpr, u₉.gpr, u₉.other .r11 (by decide),
      u₈.other .r9 (by decide), u₈.other .r11 (by decide), u₇.gpr, u₇.other .r9 (by decide), u₆.gpr,
      u₆.other .r11 (by decide), u₆.other .r9 (by decide), u₅.gpr, u₅.other .r9 (by decide), u₄.gpr,
      u₄.other .r11 (by decide), u₄.other .r9 (by decide), u₃.gpr, u₃.other .r9 (by decide), mask_87]
  · rw [u₁₂.gpr, u₁₁.gpr, u₁₁.other .r12 (by decide), u₁₀.other .r10 (by decide), u₁₀.other .r12 (by decide),
      u₉.other .r10 (by decide), u₉.other .r12 (by decide), u₈.gpr, u₈.other .r10 (by decide),
      u₇.other .r10 (by decide), u₇.other .r9 (by decide), u₆.other .r10 (by decide),
      u₆.other .r9 (by decide), u₅.other .r10 (by decide), u₅.other .r9 (by decide), u₄.other .r10 (by decide),
      u₄.other .r9 (by decide), u₃.other .r10 (by decide), u₃.other .r9 (by decide), ushr63]
  · rw [u₁₂.other _ h10, u₁₁.other _ h10, u₁₀.other _ h9, u₉.other _ h9, u₈.other _ h12,
      u₇.other _ h11, u₆.other _ h12, u₅.other _ h11, u₄.other _ h12, u₃.other _ h11]
  · rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem]
  · rw [u₁₂.rd, u₁₁.rd, u₁₀.rd, u₉.rd, u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd]
  · rw [u₁₂.wr, u₁₁.wr, u₁₀.wr, u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr]
  · rw [v₁₂, v₁₁, v₁₀, v₉, v₈, v₇, v₆, v₅, v₄, v₃]

/-! ## The tweaks of a group, in registers -/

/-- The two stores of a tweak at `P` change only its 16 bytes. -/
theorem pair_frame (m : Mem) (P : Addr) (a b : BitVec 64) :
    Frame [⟨P, 16⟩] m ((m.writeW P a).writeW (P + BitVec.ofNat 64 8) b) :=
  ((Frame.refl _ _).writeW (List.mem_singleton_self _) _
    (by simpa using Offset.contains_base P (d := 0) (n := 8) (k := 16) (by decide) (by decide))).writeW
    (List.mem_singleton_self _) _ (Offset.contains_base P (d := 8) (n := 8) (k := 16) (by decide) (by decide))

/-- After the tweaks of the first `m` blocks of a group, computed in `r9`
and `r10`. -/
structure TJ (enc : Bool) (s₀ : State) (k m : Nat) (s t : State) : Prop where
  g : ∀ r, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .r12 → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  frame : Frame [⟨S s₀, 144⟩] s.mem t.mem
  slot : ∀ j < m, bytesAt t.mem (sl s₀ j) 16 = chainK (AesXts.xtsMode enc) s₀ (k + j)
  w : wb (t.gpr .r9) (t.gpr .r10) = chainK (AesXts.xtsMode enc) s₀ (k + m)
  v : t.vpr = s.vpr

theorem tweakRegs_wp (enc : Bool) {s₀ : State} {k : Nat} (hk : k + 8 ≤ N s₀) {s : State}
    (hW₀ : s.wr = [ivR s₀, dataR s₀, scrR s₀]) (hS : s.gpr .r19 = S s₀)
    (h0 : wb (s.gpr .r9) (s.gpr .r10) = chainK (AesXts.xtsMode enc) s₀ k)
    (m : Nat) (hm : m ≤ 8) {rest : List Instr} {Φ : State → Prop}
    (cont : ∀ t, TJ enc s₀ k m s t → WP isa (.block rest) t Φ) :
    WP isa (.block ((List.range m).flatMap tweakReg ++ rest)) s Φ := by
  induction m generalizing rest Φ with
  | zero =>
    exact cont s ⟨fun _ _ _ _ _ => rfl, rfl, rfl, Frame.refl _ _, fun j hj => absurd hj (Nat.not_lt_zero _),
      by simpa using h0, rfl⟩
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
    refine ih (by omega_using [hm]) fun t ht => ?_
    obtain hW : t.wr = [ivR s₀, dataR s₀, scrR s₀] := by rw [ht.wr, hW₀]
    obtain r19 : t.gpr .r19 = S s₀ := by rw [ht.g _ (by decide) (by decide) (by decide) (by decide), hS]
    simp only [tweakReg, List.cons_append, List.nil_append]
    refine wpV_std (a := sl s₀ m) (by decide) ⟨by simp only [slot]; omega_using [hm], by simp only [slot]; omega_using []⟩
      (by rw [r19]) (by rw [hW]; exact in_rw (by simp) (cSl s₀ (by omega_using [hm]))) fun t₁ u₁ v₁ => ?_
    refine wpV_std (a := sl s₀ m + BitVec.ofNat 64 8) (by decide)
      ⟨by simp only [slot]; omega_using [hm], by simp only [slot]; omega_using []⟩
      (by rw [u₁.gpr, r19, sl8]) (by rw [u₁.wr, hW]; exact in_rw (by simp) (cSl8 s₀ (by omega_using [hm])))
      fun t₂ u₂ v₂ => ?_
    obtain hm₂ : t₂.mem = (t.mem.writeW (sl s₀ m) (t.gpr .r9)).writeW (sl s₀ m + BitVec.ofNat 64 8)
        (t.gpr .r10) := by rw [u₂.mem, u₁.mem, u₁.gpr]
    refine dbl_wp fun t₃ g9 g10 g₃ mem₃ rd₃ wr₃ v₃ => cont t₃ ?_
    refine ⟨fun r h9 h10 h11 h12 => ?_, by rw [rd₃, u₂.rd, u₁.rd, ht.rd], by rw [wr₃, u₂.wr, u₁.wr, ht.wr],
      ?_, fun j hj => ?_, ?_, by rw [v₃, v₂, v₁, ht.v]⟩
    · rw [g₃ r h9 h10 h11 h12, u₂.gpr, u₁.gpr, ht.g r h9 h10 h11 h12]
    · rw [mem₃, hm₂]
      exact ht.frame.trans ((pair_frame _ _ _ _).sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, by simp, sl_sub s₀ (by omega_using [hm])⟩)
    · rw [mem₃, hm₂]
      by_cases hjm : j < m
      · rw [bytesAt_frame (pair_frame _ _ _ _) (one_disj (dSS s₀ (by omega_using [hm, hj]) (by omega_using [hm]) (by omega_using [hjm])))
          (by decide), ht.slot j hjm]
      · have : j = m := by omega_using [hj, hjm]
        subst this
        rw [bytes_pair, ht.w]
    · rw [g9, g10, u₂.gpr, u₁.gpr, wb_alpha, ht.w, ← Nat.add_assoc, xts_chain enc s₀ (by omega_using [hk, hm])]

/-- The tweaks of the eight blocks of a group in slots 0–7, and the next one
at `Iv`. -/
structure TW (enc : Bool) (s₀ : State) (k : Nat) (s t : State) : Prop where
  g : ∀ r, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .r12 → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  frame : Frame [ivR s₀, ⟨S s₀, 144⟩] s.mem t.mem
  slot : ∀ j < 8, bytesAt t.mem (sl s₀ j) 16 = chainK (AesXts.xtsMode enc) s₀ (k + j)
  iv : bytesAt t.mem (Iv s₀) 16 = chainK (AesXts.xtsMode enc) s₀ (k + 8)
  v : t.vpr = s.vpr

theorem tweaks8_wp (enc : Bool) {s₀ : State} (hp : UPre s₀) {k : Nat} (hk : k + 8 ≤ N s₀) {s : State}
    (h : LInv (AesXts.xtsMode enc) s₀ k s) {rest : List Instr} {Φ : State → Prop}
    (cont : ∀ t, TW enc s₀ k s t → WP isa (.block rest) t Φ) :
    WP isa (.block (tweaks8 ++ rest)) s Φ := by
  obtain hR : s.rd ++ s.wr = [schR s₀, ivR s₀, dataR s₀, scrR s₀] := h.regs hp
  obtain hW : s.wr = [ivR s₀, dataR s₀, scrR s₀] := h.wrs hp
  simp only [tweaks8, List.cons_append, List.nil_append, List.append_assoc]
  refine wpV_ld (a := Iv s₀) (by decide) (by decide) (by rw [h.r16, ofNat_zero_add])
    (by rw [hR]; exact in_rw (by simp) cIv0) fun t₁ u₁ v₁ => ?_
  refine wpV_ld (a := Iv s₀ + BitVec.ofNat 64 8) (by decide) (by decide) (by rw [u₁.other _ (by decide), h.r16])
    (by rw [u₁.rd, u₁.wr, hR]; exact in_rw (by simp) cIv8) fun t₂ u₂ v₂ => ?_
  obtain w₂ : wb (t₂.gpr .r9) (t₂.gpr .r10) = chainK (AesXts.xtsMode enc) s₀ k := by
    rw [u₂.other _ (by decide), u₁.gpr, u₂.gpr, u₁.mem, ← bytes_read, h.iv]
  refine tweakRegs_wp enc hk (by rw [u₂.wr, u₁.wr, hW]) (by rw [u₂.other _ (by decide),
    u₁.other _ (by decide), h.r19]) w₂ 8 (by decide) fun t₃ ht => ?_
  obtain r16 : t₃.gpr .r16 = Iv s₀ := by
    rw [ht.g _ (by decide) (by decide) (by decide) (by decide), u₂.other _ (by decide), u₁.other _ (by decide),
      h.r16]
  obtain hW₃ : t₃.wr = [ivR s₀, dataR s₀, scrR s₀] := by rw [ht.wr, u₂.wr, u₁.wr, hW]
  refine wpV_std (a := Iv s₀) (by decide) (by decide) (by rw [r16, ofNat_zero_add])
    (by rw [hW₃]; exact in_rw (by simp) cIv0) fun t₄ u₄ v₄ => ?_
  refine wpV_std (a := Iv s₀ + BitVec.ofNat 64 8) (by decide) (by decide) (by rw [u₄.gpr, r16])
    (by rw [u₄.wr, hW₃]; exact in_rw (by simp) cIv8) fun t₅ u₅ v₅ => cont t₅ ?_
  obtain hm₅ : t₅.mem = (t₃.mem.writeW (Iv s₀) (t₃.gpr .r9)).writeW (Iv s₀ + BitVec.ofNat 64 8)
      (t₃.gpr .r10) := by rw [u₅.mem, u₄.mem, u₄.gpr]
  obtain hm₂ : t₂.mem = s.mem := by rw [u₂.mem, u₁.mem]
  refine ⟨fun r h9 h10 h11 h12 => ?_, by rw [u₅.rd, u₄.rd, ht.rd, u₂.rd, u₁.rd],
    by rw [u₅.wr, u₄.wr, ht.wr, u₂.wr, u₁.wr], ?_, fun j hj => ?_, ?_, by rw [v₅, v₄, ht.v, v₂, v₁]⟩
  · rw [u₅.gpr, u₄.gpr, ht.g r h9 h10 h11 h12, u₂.other _ h10, u₁.other _ h9]
  · rw [hm₅, ← hm₂]
    refine (ht.frame.sub fun r hr => ?_).trans ((pair_frame _ _ _ _).sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, by simp, fun _ h => h⟩
    · simp only [List.mem_singleton] at hr; subst hr; exact ⟨ivR s₀, by simp, fun _ h => h⟩
  · rw [hm₅, bytesAt_frame (pair_frame _ _ _ _) (one_disj (hp.dIS (by omega_using [hj])).symm) (by decide), ht.slot j hj]
  · rw [hm₅, bytes_pair, ht.w]

/-! ## The eight blocks in vector registers -/

section Vec
open VG.Proof.Aes.PPC64LE.Crypto (Local Inputs aesState result schedule BatchRead readValue Stored
  batchFacts breg_mem breg_ne load_state aesState_byte)
open VG.Impl.Aes.PPC64LE.Crypto (breg batchRegs key mask byteMask)
open VG.Proof.Aes.PPC64LE.Crypto (IsKey Local)

/-- Round keys 1–9 of the schedule in `kreg 1` … `kreg 9`, as `preload`
leaves them and the groups keep them. -/
def KeysIn (s₀ : State) (v : VReg → BitVec 128) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 9 → IsKey (v (kreg i)) (Spec.Aes.roundKey (wK s₀) i)

/-- The registers of the round keys are none of the others the groups use. -/
theorem kreg_out (i : Nat) {l : List VReg}
    (hl : ∀ r ∈ l, r ∈ ([.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v19] : List VReg)) :
    kreg i ∉ l := fun h => by
  obtain h1 := kreg_mem i
  obtain h2 := hl _ h
  revert h1 h2
  generalize kreg i = r
  cases r <;> decide

theorem kreg_inj {i j : Nat} (hi : 1 ≤ i ∧ i ≤ 9) (hj : 1 ≤ j ∧ j ≤ 9) (h : kreg i = kreg j) : i = j := by
  have : ∀ i < 10, ∀ j < 10, 1 ≤ i → 1 ≤ j → kreg i = kreg j → i = j := by decide
  exact this i (by omega_using [hi]) j (by omega_using [hj]) hi.1 hj.1 h

/-- `advance8_regs`, which leaves the vector registers as they were. -/
theorem advance8_regsV {s₀ : State} {k : Nat} (hk : k + 8 ≤ N s₀) {s : State} {Φ : State → Prop}
    (h17 : s.gpr .r17 = blk s₀ k) (h18 : s.gpr .r18 = BitVec.ofNat 64 (N s₀ - k))
    (h : ∀ s', s'.gpr .r17 = blk s₀ (k + 8) → s'.gpr .r18 = BitVec.ofNat 64 (N s₀ - (k + 8)) →
      (∀ r, r ≠ .r17 → r ≠ .r18 → s'.gpr r = s.gpr r) → s'.mem = s.mem → s'.rd = s.rd →
      s'.wr = s.wr → s'.vpr = s.vpr → Φ s') :
    WP isa (.block advance8) s Φ := by
  obtain hN : N s₀ < 2 ^ 64 := (s₀.gpr .r7).isLt
  unfold advance8
  refine wpV_addi (by decide) (by decide) fun s₁ u₁ v₁ => wpV_subi (by decide) (by decide) fun s₂ u₂ v₂ =>
    wp_nil ?_
  refine h s₂ ?_ ?_ (fun r h₁ h₂ => ?_) ?_ ?_ ?_ ?_
  · rw [u₂.other _ (by decide), u₁.gpr, h17, Offset.add_add_eq _ (c := 16 * (k + 8)) (by omega_using [])]
  · rw [u₂.gpr, u₁.other _ (by decide), h18, Offset.ofNat_sub_ofNat (by omega_using [hk])]; rfl
  · rw [u₂.other _ h₂, u₁.other _ h₁]
  · rw [u₂.mem, u₁.mem]
  · rw [u₂.rd, u₁.rd]
  · rw [u₂.wr, u₁.wr]
  · rw [v₂, v₁]

/-- The invariant holds after code that writes only `r0`, `r9`, `r11`, `r12`
and vector registers. -/
theorem linv_ofLocal {M : AesCbc.Mode} {s₀ : State} {k : Nat} {s t : State} {vs : List VReg}
    (h : LInv M s₀ k s) (hl : Local [.r0, .r9, .r11, .r12] vs s t) : LInv M s₀ k t where
  r14 := (hl.keep.gpr (by decide)).trans h.r14
  r15 := (hl.keep.gpr (by decide)).trans h.r15
  r16 := (hl.keep.gpr (by decide)).trans h.r16
  r17 := (hl.keep.gpr (by decide)).trans h.r17
  r18 := (hl.keep.gpr (by decide)).trans h.r18
  r19 := (hl.keep.gpr (by decide)).trans h.r19
  keep r hr hv := by
    obtain ⟨h0, -, -, -, -, -, h9, -, h11, h12⟩ := pres_ne hr
    exact (hl.keep.gpr (by simp [h0, h9, h11, h12])).trans (h.keep r hr hv)
  rd := hl.keep.2.1.trans h.rd
  wr := hl.keep.2.2.trans h.wr
  frame := by rw [hl.mem]; exact h.frame
  data := by rw [hl.mem]; exact h.data
  iv := by rw [hl.mem]; exact h.iv

/-- After the mask and the first `c` round keys of `preload`. -/
structure PInv (s₀ s : State) (c : Nat) (u : State) : Prop where
  loc : Local [.r0, .r9, .r11, .r12] [.v0, .v1, .v19, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18] s u
  r0 : u.gpr .r0 = 0
  mask : u.vpr mask = byteMask
  keys : ∀ i, 1 ≤ i → i ≤ c → IsKey (u.vpr (kreg i)) (Spec.Aes.roundKey (wK s₀) i)

theorem preload_ok (M : AesCbc.Mode) : PreOk M KeysIn preload := by
  intro s₀ hp k s h
  obtain hR := h.regs hp
  obtain hw : bytesAt s.mem (W s₀) (16 * (R s₀ + 1)) = wK s₀ := UPre.sched_bytes hp (UPre.big_of h.frame)
  have hR₀ := hp.rounds
  rw [preload, WP.block_append_iff]
  refine WP.mono (Proof.Aes.PPC64LE.Crypto.setup_ok s) fun t ⟨h0, hm, _, hl⟩ => ?_
  refine WP.mono (wp_range_flatMap (M := isa) (PInv s₀ s) (fun c u hc hu => ?_) 9 (Nat.le_refl _) t
    ⟨hl.weaken (by simp) (by simp), h0, hm, fun i h1 h2 => absurd h2 (by omega_using [h1])⟩) fun u hu =>
      ⟨linv_ofLocal h hu.loc, hu.keys⟩
  refine wpV_addi (by decide) (by omega_using [hc]) fun u₁ up₁ uv₁ => ?_
  obtain l₁ : Local [.r9] [] u u₁ :=
    ⟨⟨fun r hr => up₁.other r (by simpa using hr), up₁.rd, up₁.wr⟩, fun r _ => congrFun uv₁ r, up₁.mem⟩
  obtain r9 : u₁.gpr .r9 = W s₀ + BitVec.ofNat 64 (16 * (c + 1)) := by
    rw [up₁.gpr, hu.loc.keep.gpr (by decide), h.r14]
  refine WP.mono (Proof.Aes.PPC64LE.Crypto.load_ok (kreg (c + 1)) .r9 u₁ (by decide) (kreg_ne_mask _)
    ((l₁.keep.gpr (by decide)).trans hu.r0) ((l₁.v _ (by simp)).trans hu.mask) (by
      rw [l₁.keep.2.1, l₁.keep.2.2, hu.loc.keep.2.1, hu.loc.keep.2.2, hR, r9]
      have : c + 1 ≤ 14 := by omega_using [hc]
      exact in_rw (r := schR s₀) (by simp) (Offset.contains_base (d := 16 * (c + 1)) (n := 16) (k := 240) _
        (by omega_using [hc]) (by omega_using [hc])))) fun u₂ ⟨hv, ho⟩ => ?_
  obtain l₂ := Local.of_vector ho
  refine ⟨(hu.loc.trans (l₁.trans l₂)).weaken (by simp) fun r hr => ?_, (l₂.keep.gpr (by decide)).trans
    ((l₁.keep.gpr (by decide)).trans hu.r0), (l₂.v _ (by simpa using (kreg_ne_mask (c + 1)).symm)).trans
    ((l₁.v _ (by simp)).trans hu.mask), fun i h1 h2 => ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h
    · simpa using h
    · simp at h
    · subst h
      have := kreg_mem (c + 1)
      revert this
      generalize kreg (c + 1) = r
      cases r <;> decide
  · by_cases hi : i = c + 1
    · subst hi
      rw [hv, r9, l₁.mem, hu.loc.mem, ← hw]
      exact Proof.Aes.PPC64LE.Crypto.key_read s.mem (W s₀) (by rcases hR₀ with e | e | e <;> omega_using [hc, e])
    · rw [l₂.v _ (by simpa using fun e => hi (kreg_inj ⟨h1, by omega_using [hc, h2]⟩ ⟨by omega_using [], by omega_using [hc]⟩ e)),
        l₁.v _ (by simp)]
      exact hu.keys i h1 (by omega_using [h2, hi])

theorem preload_taint :
    ∃ h, (vectorTaint.check (Taint.ofRegs vars) (.block preload) h).isSome = true := ⟨_, by taint_decide⟩

theorem preload_ct (M : AesCbc.Mode) : PreCt M preload := fun {_} {_} _ _ hq _ => by
  obtain ⟨_, ht⟩ := preload_taint
  exact RelCT.taint (A := vectorTaint) (Taint.ofRegs vars)
    (fun _ _ h => ⟨by rw [h.1.2, h.2.2, pub_sp hq],
      fun r h' => LInv.agree hq h.1.1 h.2.1 r (Taint.mem_ofRegs.mp h')⟩) ht

/-- A block of XTS from the vectors: `x` the block, `c` its tweak. -/
theorem xts_vec (enc : Bool) (R : Nat) (w : List Byte) (m : Mem) (P Q : Addr) (res : BitVec 128)
    (hres : aesState res = result (!enc) R w
      (aesState (rev128 (m.read P 16) ^^^ rev128 (m.read Q 16)))) :
    (aesState (res ^^^ rev128 (m.read Q 16))).toList =
      Spec.Xts.block (ciphOf enc R w) (bytesAt m Q 16) (bytesAt m P 16) := by
  rw [st_xor, hres, Spec.Xts.block, AesCbc.bytesAt_toList m P, AesCbc.bytesAt_toList m Q, ← load_state m P,
    ← load_state m Q, ← st_xor]
  cases enc <;> simp only [ciphOf, result, Bool.not_false, Bool.not_true, ite_true, ite_false,
    Bool.false_eq_true, Spec.Cbc.aesWith, Spec.Cbc.aesInvWith, ofFn_toList]

/-- After the code before the rounds: the tweaks in their slots and XORed
into the eight blocks in `v0` … `v7`, and the registers of the rounds. -/
structure Front (enc : Bool) (s₀ : State) (k : Nat) (s u : State) : Prop where
  g : ∀ r ∈ preserved, u.gpr r = s.gpr r
  r6 : u.gpr .r6 = blk s₀ k
  r3 : u.gpr .r3 = W s₀
  inp : Inputs (R s₀) u
  rd : u.rd = s.rd
  wr : u.wr = s.wr
  frame : Frame [ivR s₀, ⟨S s₀, 144⟩] s.mem u.mem
  slot : ∀ j < 8, bytesAt u.mem (sl s₀ j) 16 = chainK (AesXts.xtsMode enc) s₀ (k + j)
  iv : bytesAt u.mem (Iv s₀) 16 = chainK (AesXts.xtsMode enc) s₀ (k + 8)
  val : ∀ j < 8, u.vpr (breg j) =
    rev128 (u.mem.read (blk s₀ (k + j)) 16) ^^^ rev128 (u.mem.read (sl s₀ j) 16)
  kv : ∀ i, u.vpr (kreg i) = s.vpr (kreg i)

theorem front_wp (enc : Bool) {s₀ : State} (hp : UPre s₀) {k : Nat} (hk : k + 8 ≤ N s₀) {s : State}
    (h : LInv (AesXts.xtsMode enc) s₀ k s) :
    WP isa (.block (tweaks8 ++ vsetup ++ (batchRegs 8).flatMap (Impl.Aes.PPC64LE.Crypto.readBlock false) ++
      ([.subi .r6 .r6 128] : List Instr) ++ xorSlots)) s (Front enc s₀ k s) := by
  obtain hR := h.regs hp
  simp only [List.append_assoc, List.singleton_append]
  refine tweaks8_wp enc hp hk h fun t ht => ?_
  have gt (r : Reg) (hr : r ∈ preserved) : t.gpr r = s.gpr r := by
    obtain ⟨-, -, -, -, -, -, h9, h10, h11, h12⟩ := pres_ne hr
    exact ht.g r h9 h10 h11 h12
  obtain rwt : t.rd ++ t.wr = s.rd ++ s.wr := by rw [ht.rd, ht.wr]
  refine read8_wp hp hk (by rw [gt _ (by decide), h.r14]) (by rw [gt _ (by decide), h.r15])
    (by rw [gt _ (by decide), h.r17]) (by rw [rwt, hR]) fun u hu => ?_
  have h0 := hu.inp.zero
  have hm := hu.inp.mask
  refine WP.mono (xorSlots_ok s₀ u (by rw [hu.g _ (by decide), gt _ (by decide), h.r19]) h0 hm fun j hj => by
    rw [hu.rd, hu.wr, rwt, hR]; exact in_rw (by simp) (cSl16 s₀ hj)) fun x hx => ?_
  obtain mx : x.mem = t.mem := by rw [hx.loc.mem, hu.mem]
  refine ⟨fun r hr => ?_, by rw [hx.loc.keep.gpr (by decide), hu.r6], by rw [hx.loc.keep.gpr (by decide), hu.r3],
    inputs_of_local hu.inp hx.loc (by decide) (by decide) (by decide) (by simp [(batchFacts ⟨8, by decide⟩).2.2.1]),
    by rw [hx.loc.keep.2.1, hu.rd, ht.rd], by rw [hx.loc.keep.2.2, hu.wr, ht.wr],
    by rw [mx]; exact ht.frame, by rw [mx]; exact ht.slot, by rw [mx]; exact ht.iv, fun j hj => ?_,
    fun i => by rw [hx.loc.v _ (kreg_out i (by decide)), hu.vs _ (kreg_out i (by decide)), ht.v]⟩
  · obtain ⟨-, -, -, -, h7, -⟩ := pres_ne hr
    rw [hx.loc.keep.gpr (by simpa using h7), hu.g r hr, gt r hr]
  · rw [hx.val j hj, ite_eq_left hj, hu.val j hj, mx, hu.mem]

theorem back_wp (enc : Bool) {s₀ : State} (hp : UPre s₀) {k : Nat} (hk : k + 8 ≤ N s₀) {s u v : State}
    (h : LInv (AesXts.xtsMode enc) s₀ k s) (hu : Front enc s₀ k s u)
    (hv : ∀ b ∈ batchRegs 8, aesState (v.vpr b) =
      result (!enc) (R s₀) (schedule (R s₀) u) (aesState (u.vpr b)))
    (hl : Local [.r9, .r10, .r12] (key :: batchRegs 8) u v) (hx₀ : KeysIn s₀ v.vpr) :
    WP isa (.block (xorSlots ++ (batchRegs 8).flatMap (fun b => Impl.Aes.PPC64LE.Crypto.storeAdvance b) ++
      advance8)) v fun t => LInv (AesXts.xtsMode enc) s₀ (k + 8) t ∧ KeysIn s₀ t.vpr := by
  obtain hR := h.regs hp
  obtain hW := h.wrs hp
  obtain facts := batchFacts ⟨8, by decide⟩
  have gv (r : Reg) (hr : r ∈ preserved) : v.gpr r = s.gpr r := by
    obtain ⟨-, -, -, -, -, -, h9, h10, -, h12⟩ := pres_ne hr
    rw [hl.keep.gpr (by simp [h9, h10, h12]), hu.g r hr]
  obtain h0 : v.gpr .r0 = 0 := (hl.keep.gpr (by decide)).trans hu.inp.zero
  obtain hm : v.vpr mask = byteMask := (hl.v _ (by simp [facts.2.2.1])).trans hu.inp.mask
  obtain rwv : v.rd ++ v.wr = s.rd ++ s.wr := by rw [hl.keep.2.1, hl.keep.2.2, hu.rd, hu.wr]
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (xorSlots_ok s₀ v (by rw [gv _ (by decide), h.r19]) h0 hm fun j hj => by
    rw [rwv, hR]; exact in_rw (by simp) (cSl16 s₀ hj)) fun x hx => ?_
  obtain r6x : x.gpr .r6 = blk s₀ k := by
    rw [hx.loc.keep.gpr (by decide), hl.keep.gpr (by decide), hu.r6]
  refine WP.mono (stores_ok x r6x ((hx.loc.keep.gpr (by decide)).trans h0)
    ((hx.loc.v _ (by simp [facts.2.2.1])).trans hm) fun j hj => ?_) fun y hy => ?_
  · rw [hx.loc.keep.2.2, hl.keep.2.2, hu.wr, hW, blk_add]
    exact in_rw (by simp) (cBlk16 hp (by omega_using [hk, hj]))
  have gy (r : Reg) (hr : r ∈ preserved) : y.gpr r = s.gpr r := by
    obtain ⟨-, -, -, h6, h7, -⟩ := pres_ne hr
    rw [hy.keep.gpr (by simpa using h6), hx.loc.keep.gpr (by simpa using h7), gv r hr]
  refine advance8_regsV hk (by rw [gy _ (by decide), h.r17]) (by rw [gy _ (by decide), h.r18])
    fun z r17 r18 keep mz rdz wrz vz => ⟨?_, fun i h1 h9 => ?_⟩
  swap
  · rw [vz, hy.vs _ (kreg_out i (by decide)), hx.loc.v _ (kreg_out i (by decide))]
    exact hx₀ i h1 h9
  have gz (r : Reg) (hr : r ∈ preserved) (h17 : r ≠ .r17) (h18 : r ≠ .r18) : z.gpr r = s.gpr r := by
    rw [keep r h17 h18, gy r hr]
  obtain mu : x.mem = u.mem := by rw [hx.loc.mem, hl.mem]
  obtain big : Frame (Big s₀) s₀.mem u.mem :=
    (UPre.big_of h.frame).trans (hu.frame.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨ivR s₀, by simp, fun _ h => h⟩
      · exact ⟨scrR s₀, by simp, Region.sub_prefix (by decide)⟩)
  obtain hw : schedule (R s₀) u = wK s₀ := by
    rw [Proof.Aes.PPC64LE.Crypto.schedule, hu.r3, UPre.sched_bytes hp big]
  refine group_step (xts_steps enc) hp hk h ?_ ?_ ?_ r17 r18 ?_ (fun r hr hv => ?_) ?_ ?_ ?_
    (fun j hj => ?_) ?_
  · rw [gz .r14 (by decide) (by decide) (by decide), h.r14]
  · rw [gz .r15 (by decide) (by decide) (by decide), h.r15]
  · rw [gz .r16 (by decide) (by decide) (by decide), h.r16]
  · rw [gz .r19 (by decide) (by decide) (by decide), h.r19]
  · exact gz r hr (fun e => hv (by simp [e])) (fun e => hv (by simp [e]))
  · rw [rdz, hy.keep.2.1, hx.loc.keep.2.1, hl.keep.2.1, hu.rd]
  · rw [wrz, hy.keep.2.2, hx.loc.keep.2.2, hl.keep.2.2, hu.wr]
  · rw [mz]
    refine (hu.frame.sub fun r hr => ?_).trans (mu ▸ hy.frame.sub fun r hr => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨ivR s₀, by simp, fun _ h => h⟩
      · exact ⟨⟨S s₀, 2064⟩, by simp, slR_sub s₀⟩
    · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, by simp, fun _ h => h⟩
  · have hi : k + j < N s₀ := by omega_using [hk, hj]
    obtain hst := hy.processed.stateAt (j := j) hj (Nat.le_refl _)
    rw [mz, ← blk_add, AesCbc.bytesAt_toList, hst, hx.val j hj, ite_eq_left hj, hl.mem,
      xts_vec enc (R s₀) (wK s₀) u.mem (blk s₀ (k + j)) (sl s₀ j) (v.vpr (breg j))
        (by rw [hv _ (breg_mem hj), hu.val j hj, hw]),
      hu.slot j hj, bytesAt_frame hu.frame (fun r hr => ?_) (by decide), h.blockAt (by omega_using []) hi]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.blk_iv hi
    · exact hp.dBG hi
  · rw [mz, bytesAt_frame hy.frame (one_disj (hp.dIB hk)) (by decide), mu, hu.iv]

theorem vgroup_ok (enc : Bool) : GroupOkX (AesXts.xtsMode enc) KeysIn (vgroup (!enc)) := by
  intro s₀ hp k hk s h hx
  obtain facts := batchFacts ⟨8, by decide⟩
  rw [vgroup]
  refine WP.seq (WP.mono (front_wp enc hp hk h) fun u hu => ?_)
  obtain big : Frame (Big s₀) s₀.mem u.mem :=
    (UPre.big_of h.frame).trans (hu.frame.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨ivR s₀, by simp, fun _ h => h⟩
      · exact ⟨scrR s₀, by simp, Region.sub_prefix (by decide)⟩)
  obtain hw : schedule (R s₀) u = wK s₀ := by
    rw [Proof.Aes.PPC64LE.Crypto.schedule, hu.r3, UPre.sched_bytes hp big]
  have hkr (i : Nat) : kreg i ∉ batchRegs 8 := kreg_out i (by decide)
  exact WP.seq (WP.mono (aesRes_ok (!enc) (batchRegs 8) facts.1 facts.2.1 facts.2.2.1 hkr hu.inp hp.rounds
    fun i h1 h9 => by rw [hw, hu.kv]; exact hx i h1 h9) fun v ⟨hv, hl⟩ =>
      back_wp enc hp hk h hu hv hl fun i h1 h9 => by
        rw [hl.v _ (kreg_out i (by decide)), hu.kv]; exact hx i h1 h9)

end Vec

theorem vgroup_ct (inverse : Bool) {M : AesCbc.Mode}
    (ht : ∃ h, (vectorTaint.check (Taint.ofRegs vars) (vgroup inverse) h).isSome = true) :
    GroupCt M (vgroup inverse) := by
  intro s₀ s₀' _ _ hq k
  obtain ⟨_, ht⟩ := ht
  exact RelCT.taint (A := vectorTaint) (Taint.ofRegs vars)
    (fun _ _ h => ⟨by rw [h.2.1.2, h.2.2.2, pub_sp hq],
      fun r h' => LInv.agree hq h.2.1.1 h.2.2.1 r (Taint.mem_ofRegs.mp h')⟩) ht

theorem encGroup_taint :
    ∃ h, (vectorTaint.check (Taint.ofRegs vars) (vgroup false) h).isSome = true := ⟨_, by taint_decide⟩

theorem decGroup_taint :
    ∃ h, (vectorTaint.check (Taint.ofRegs vars) (vgroup true) h).isSome = true := ⟨_, by taint_decide⟩

theorem encGroup_ok : GroupOkX (AesXts.xtsMode true) KeysIn (vgroup false) := vgroup_ok true

theorem decGroup_ok : GroupOkX (AesXts.xtsMode false) KeysIn (vgroup true) := vgroup_ok false

theorem encGroup_ct : GroupCt (AesXts.xtsMode true) (vgroup false) :=
  vgroup_ct false encGroup_taint

theorem decGroup_ct : GroupCt (AesXts.xtsMode false) (vgroup true) :=
  vgroup_ct true decGroup_taint

theorem encrypt_correct (s : State) (hs : (modePPC64LE (AesXts.xtsMode true)).pre s) :
    ∃ t s', Exec isa encrypt s t s' ∧ abiPreserved s s' ∧ (modePPC64LE (AesXts.xtsMode true)).post s s' := by
  obtain ⟨t, s', he, hg, hlr, hp⟩ := batchedX_wp encGroup_ok (preload_ok _) encBody_ok hs
  exact ⟨t, s', he, ⟨hg, Exec.sp he, hlr⟩, hp⟩

theorem decrypt_correct (s : State) (hs : (modePPC64LE (AesXts.xtsMode false)).pre s) :
    ∃ t s', Exec isa decrypt s t s' ∧ abiPreserved s s' ∧ (modePPC64LE (AesXts.xtsMode false)).post s s' := by
  obtain ⟨t, s', he, hg, hlr, hp⟩ := batchedX_wp decGroup_ok (preload_ok _) decBody_ok hs
  exact ⟨t, s', he, ⟨hg, Exec.sp he, hlr⟩, hp⟩

theorem encrypt_ct : ConstantTime isa (modePPC64LE (AesXts.xtsMode true)).pre
    (modePPC64LE (AesXts.xtsMode true)).pub encrypt :=
  batchedX_ct encGroup_ok encGroup_ct (preload_ok _) (preload_ct _) encBody_ok encBody_ct

theorem decrypt_ct : ConstantTime isa (modePPC64LE (AesXts.xtsMode false)).pre
    (modePPC64LE (AesXts.xtsMode false)).pub decrypt :=
  batchedX_ct decGroup_ok decGroup_ct (preload_ok _) (preload_ct _) decBody_ok decBody_ct

theorem encrypt_noFrames : encrypt.noFrames = true := by decide +kernel

theorem decrypt_noFrames : decrypt.noFrames = true := by decide +kernel

end VG.Proof.AesXts.PPC64LE

end

/-!
# XTS-AES of data units on PPC64LE: constant time

As on AArch64 (`Proof/AesXts/AArch64/Unit/CT.lean`): two runs from states
that agree on the public arguments are related piece by piece (`RelCT`),
from the correctness proof's states between the pieces: the taint analysis
covers the code between the calls (the swap's loop with them), from the
registers the states pin to public values (`Inv.agree`), each call is
constant time by its callee's proof (`xcall_rel`), and the one branch, on
whether there is a partial block, agrees in both runs.
-/

@[expose] public section

namespace VG.Proof.AesXts.PPC64LE.Unit

open VG VG.PPC64LE VG.Impl.AesXts.PPC64LEUnit
open VG.Proof.AesCbc.PPC64LE (modePPC64LE)

/-- A piece of code the taint analysis checks from the registers `rs`, which
agree in two runs (as do the stack pointers), with what each run reaches. -/
theorem taint_rel {P : State → State → Prop} {c : Prog isa} {F₁ F₂ : State → Prop} (rs : List Reg)
    (ht : ∃ h, (taint.check (Taint.ofRegs rs) c h).isSome = true)
    (hsp : ∀ s₁ s₂, P s₁ s₂ → s₁.sp = s₂.sp) (ha : ∀ s₁ s₂, P s₁ s₂ → ∀ r ∈ rs, s₁.gpr r = s₂.gpr r)
    (hw : ∀ s₁ s₂, P s₁ s₂ → WP isa c s₁ F₁ ∧ WP isa c s₂ F₂) :
    RelCT isa P c fun s₁ s₂ => F₁ s₁ ∧ F₂ s₂ := by
  obtain ⟨_, ht⟩ := ht
  exact ((RelCT.taint (A := taint) (Taint.ofRegs rs)
    (fun x y hp => ⟨hsp x y hp, fun r h' => ha x y hp r (Taint.mem_ofRegs.mp h')⟩) ht).wp hw).mono
    (fun _ _ h => h) fun _ _ h => h.2

/-- A whole-block function, constant time. -/
abbrev XtsCt (enc : Bool) (c : Prog isa) : Prop :=
  ConstantTime isa (modePPC64LE (AesXts.xtsMode enc)).pre (modePPC64LE (AesXts.xtsMode enc)).pub c

/-- A call of a whole-block function, with the same arguments in both runs,
and what each run leaves. -/
theorem xcall_rel (enc : Bool) {n : String} {c : Prog isa} (ok : XtsOk enc c) (ct : XtsCt enc c)
    {P : State → State → Prop} {F₁ F₂ : State → Prop}
    (hx : ∀ s₁ s₂, P s₁ s₂ → ∃ W T D S : Addr, ∃ N R : Nat,
      XPre s₁ W T D S N R ∧ XPre s₂ W T D S N R ∧ s₁.sp = s₂.sp)
    (hw : ∀ s₁ s₂, P s₁ s₂ → WP isa (.call n c) s₁ F₁ ∧ WP isa (.call n c) s₂ F₂) :
    RelCT isa P (.call n c) fun s₁ s₂ => F₁ s₁ ∧ F₂ s₂ :=
  ((xts_rel enc ok ct hx).wp hw).mono (fun _ _ h => h) fun _ _ h => h.2

/-- The registers the states pin to public values. -/
abbrev pubRegs : List Reg := [.r14, .r15, .r17, .r18, .r19]

section
variable {s₀ s₀' : State} (hq : unitPub s₀ s₀')
include hq

theorem pub_W : W s₀ = W s₀' := hq.1
theorem pub_K : K s₀ = K s₀' := hq.2.1
theorem pub_r5 : s₀.gpr .r5 = s₀'.gpr .r5 := hq.2.2.1
theorem pub_R : R s₀ = R s₀' := by rw [R, R, pub_r5 hq]
theorem pub_D : D s₀ = D s₀' := hq.2.2.2.2.1
theorem pub_r8 : s₀.gpr .r8 = s₀'.gpr .r8 := hq.2.2.2.2.2.1
theorem pub_S : S s₀ = S s₀' := hq.2.2.2.2.2.2.1
theorem pub_sp : s₀.sp = s₀'.sp := hq.2.2.2.2.2.2.2
theorem pub_M : M s₀ = M s₀' := by rw [M, M, Len, Len, pub_r8 hq]
theorem pub_B : B s₀ = B s₀' := by rw [B, B, Len, Len, pub_r8 hq]
theorem pub_L : L s₀ = L s₀' := by rw [L, L, pub_D hq, pub_M hq]
theorem pub_Tp : Tp s₀ = Tp s₀' := by simp only [Tp, pub_S hq]
theorem pub_Zp : Zp s₀ = Zp s₀' := by simp only [Zp, pub_S hq]

theorem Inv.agree {s₁ s₂ : State} (h₁ : Inv s₀ s₁) (h₂ : Inv s₀' s₂) : ∀ r ∈ pubRegs, s₁.gpr r = s₂.gpr r := by
  intro r hr
  simp only [pubRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [h₁.r14, h₂.r14, pub_W hq]
  · rw [h₁.r15, h₂.r15, pub_r5 hq]
  · rw [h₁.r17, h₂.r17, pub_D hq]
  · rw [h₁.r18, h₂.r18, pub_r8 hq]
  · rw [h₁.r19, h₂.r19, pub_S hq]

theorem Inv.sp_eq {s₁ s₂ : State} (h₁ : Inv s₀ s₁) (h₂ : Inv s₀' s₂) : s₁.sp = s₂.sp := by
  rw [h₁.sp, h₂.sp, pub_sp hq]

omit hq in
/-- Agreement on the public registers and more. -/
theorem agree_cons {s₁ s₂ : State} {rs : List Reg} (h : ∀ r ∈ pubRegs, s₁.gpr r = s₂.gpr r)
    (h' : ∀ r ∈ rs, s₁.gpr r = s₂.gpr r) : ∀ r ∈ rs ++ pubRegs, s₁.gpr r = s₂.gpr r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact h' r hr
  · exact h r hr

end

/-! ## Taint checks -/

theorem pro_taint : ∃ h, (taint.check (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7, .r8, .r9])
    (.block pro) h).isSome = true := ⟨_, by taint_decide⟩

theorem argsAll_taint : ∃ h, (taint.check (Taint.ofRegs pubRegs) (.block argsAll) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem argsHead_taint : ∃ h, (taint.check (Taint.ofRegs pubRegs) (.block argsHead) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem split_taint : ∃ h, (taint.check (Taint.ofRegs pubRegs) (.block split) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem encLast_taint : ∃ h, (taint.check (Taint.ofRegs (([.r10, .r11] : List Reg) ++ pubRegs))
    (.seq (.seq (.block lastAddr) swap) (.block (argsL tO))) h).isSome = true := ⟨_, by taint_decide⟩

theorem decL1_taint : ∃ h, (taint.check (Taint.ofRegs pubRegs)
    (.block (nextT ++ split ++ argsL zO)) h).isSome = true := ⟨_, by taint_decide⟩

theorem decL3_taint : ∃ h, (taint.check (Taint.ofRegs pubRegs)
    (.seq (.seq (.block (split ++ lastAddr)) swap) (.block (argsL tO))) h).isSome = true := ⟨_, by taint_decide⟩

theorem restore_taint : ∃ h, (taint.check (Taint.ofRegs [.r19]) (.block restore) h).isSome = true :=
  ⟨_, by taint_decide⟩

/-! ## The two runs -/

section
variable {s₀ s₀' : State} (hp : UPre s₀) (hp' : UPre s₀') (hq : unitPub s₀ s₀')
include hp hp' hq

theorem tweak_rel (ok : XtsOk true Impl.AesXts.PPC64LE.encrypt)
    (nf : Impl.AesXts.PPC64LE.encrypt.noFrames = true) (ct : XtsCt true Impl.AesXts.PPC64LE.encrypt) :
    RelCT isa (fun a b => a = s₀ ∧ b = s₀') tweak fun a b => TwPost s₀ a ∧ TwPost s₀' b := by
  have p := taint_rel [.r3, .r4, .r5, .r6, .r7, .r8, .r9] pro_taint (P := fun a b => a = s₀ ∧ b = s₀')
    (fun a b h => by obtain ⟨rfl, rfl⟩ := h; exact pub_sp hq)
    (fun a b h r hr => by
      obtain ⟨rfl, rfl⟩ := h
      have hq' := hq
      obtain ⟨h3, h4, h5, h6, h7, h8, h9, _⟩ := hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
      · exact h8
      · exact h9)
    (F₁ := ProPost s₀) (F₂ := ProPost s₀') fun a b h => by
      obtain ⟨rfl, rfl⟩ := h; exact ⟨pro_wp hp, pro_wp hp'⟩
  have c := xcall_rel true ok ct (n := "vg_aes_xts_encrypt") (P := fun a b => ProPost s₀ a ∧ ProPost s₀' b)
    (fun a b h => ⟨_, _, _, _, _, _, h.1.pre, by
      rw [pub_K hq, pub_Zp hq, pub_Tp hq, pub_S hq, pub_R hq]; exact h.2.pre, Inv.sp_eq hq h.1.inv h.2.inv⟩)
    (F₁ := TwPost s₀) (F₂ := TwPost s₀')
    (fun a b h => ⟨tcall_wp hp ok nf h.1, tcall_wp hp' ok nf h.2⟩)
  exact p.seq c

theorem blocks_rel (enc : Bool) {n : String} {c : Prog isa} (ok : XtsOk enc c) (ct : XtsCt enc c)
    (nf : c.noFrames = true) {N N' : Nat} (hN : 16 * N ≤ Len s₀) (hN' : 16 * N' ≤ Len s₀')
    (hNN : N = N') :
    RelCT isa (fun a b => BlocksReady s₀ N a ∧ BlocksReady s₀' N' b) (.call n c)
      fun a b => AllPost enc s₀ N a ∧ AllPost enc s₀' N' b :=
  xcall_rel enc ok ct
    (fun a b h => ⟨_, _, _, _, _, _, h.1.pre, by
      rw [pub_W hq, pub_Tp hq, pub_D hq, pub_S hq, hNN, pub_R hq]; exact h.2.pre,
      Inv.sp_eq hq h.1.tw.inv h.2.tw.inv⟩)
    fun a b h => ⟨blocks_call hp enc ok nf hN h.1.tw h.1.pre, blocks_call hp' enc ok nf hN' h.2.tw h.2.pre⟩

theorem restore_rel {enc : Bool} :
    RelCT isa (fun a b => Fin enc s₀ a ∧ Fin enc s₀' b) (.block restore) fun _ _ => True :=
  (taint_rel [.r19] restore_taint (P := fun a b => Fin enc s₀ a ∧ Fin enc s₀' b)
    (fun a b h => Inv.sp_eq hq h.1.inv h.2.inv)
    (fun a b h r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [h.1.inv.r19, h.2.inv.r19, pub_S hq])
    (F₁ := fun _ => True) (F₂ := fun _ => True)
    fun a b h => ⟨WP.mono (fin_wp hp h.1.inv) fun _ _ => trivial, WP.mono (fin_wp hp' h.2.inv) fun _ _ => trivial⟩).mono
    (fun _ _ h => h) fun _ _ _ => trivial

omit hp hp' in
theorem eval_eq {s₁ s₂ : State} (h₁ : s₁.gpr .r11 = BitVec.ofNat 64 (B s₀))
    (h₂ : s₂.gpr .r11 = BitVec.ofNat 64 (B s₀')) : isa.eval (.zero .d .r11) s₁ = isa.eval (.zero .d .r11) s₂ := by
  rw [eval_b h₁, eval_b h₂, pub_B hq]

theorem encrypt_rel (ok : XtsOk true Impl.AesXts.PPC64LE.encrypt)
    (nf : Impl.AesXts.PPC64LE.encrypt.noFrames = true) (ct : XtsCt true Impl.AesXts.PPC64LE.encrypt) :
    RelCT isa (fun a b => a = s₀ ∧ b = s₀') Impl.AesXts.PPC64LEUnit.encrypt fun _ _ => True := by
  have hM := pub_M hq
  have t := tweak_rel hp hp' hq ok nf ct
  have a := taint_rel pubRegs argsAll_taint (P := fun a b => TwPost s₀ a ∧ TwPost s₀' b)
    (fun a b h => Inv.sp_eq hq h.1.inv h.2.inv)
    (fun a b h => Inv.agree hq h.1.inv h.2.inv) (F₁ := BlocksReady s₀ (M s₀)) (F₂ := BlocksReady s₀' (M s₀'))
    fun a b h => ⟨argsAll_wp hp h.1, argsAll_wp hp' h.2⟩
  have c := blocks_rel hp hp' hq true ok ct nf (by rw [len_eq s₀]; omega_using []) (by rw [len_eq s₀']; omega_using []) hM
    (n := "vg_aes_xts_encrypt")
  have sp := taint_rel pubRegs split_taint (P := fun a b => AllPost true s₀ (M s₀) a ∧ AllPost true s₀' (M s₀') b)
    (fun a b h => Inv.sp_eq hq h.1.inv h.2.inv)
    (fun a b h => Inv.agree hq h.1.inv h.2.inv) (F₁ := SplitPost true s₀ (M s₀))
    (F₂ := SplitPost true s₀' (M s₀')) fun a b h => ⟨splitAll_wp hp h.1, splitAll_wp hp' h.2⟩
  have br : RelCT isa (fun a b => SplitPost true s₀ (M s₀) a ∧ SplitPost true s₀' (M s₀') b)
      (.ite (.zero .d .r11) (.block []) encSteal) fun a b => Fin true s₀ a ∧ Fin true s₀' b := by
    refine RelCT.ite (fun a b h => eval_eq hq h.1.r11 h.2.r11) ?_ ?_
    · refine RelCT.block_nil fun a b h => ?_
      have hb : B s₀ = 0 := by
        have := h.2; rw [eval_b h.1.1.r11] at this; simpa using this
      exact ⟨whole_fin h.1.1.all hb, whole_fin h.1.2.all (by rw [← pub_B hq]; exact hb)⟩
    · refine (RelCT.exists_ (P := fun (_ : B s₀ ≠ 0) a b =>
          SplitPost true s₀ (M s₀) a ∧ SplitPost true s₀' (M s₀') b) fun hB => ?_).mono
        (fun a b h => ⟨by have := h.2; rw [eval_b h.1.1.r11] at this; simpa using this, h.1⟩)
        fun _ _ h => h
      have hB' : B s₀' ≠ 0 := by rw [← pub_B hq]; exact hB
      refine RelCT.assoc (RelCT.assoc ?_)
      have l := taint_rel ([.r10, .r11] ++ pubRegs) encLast_taint
        (P := fun a b => SplitPost true s₀ (M s₀) a ∧ SplitPost true s₀' (M s₀') b)
        (fun a b h => Inv.sp_eq hq h.1.all.inv h.2.all.inv)
        (fun a b h => agree_cons (Inv.agree hq h.1.all.inv h.2.all.inv) fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · rw [h.1.r10, h.2.r10, hM]
          · rw [h.1.r11, h.2.r11, pub_B hq])
        (F₁ := EncLast s₀) (F₂ := EncLast s₀') fun a b h => ⟨encLast_wp hp h.1 hB, encLast_wp hp' h.2 hB'⟩
      have c := xcall_rel true ok ct (n := "vg_aes_xts_encrypt") (P := fun a b => EncLast s₀ a ∧ EncLast s₀' b)
        (fun a b h => ⟨_, _, _, _, _, _, h.1.choose_spec.2.pre, by
          rw [pub_W hq, pub_L hq, pub_S hq, pub_R hq]; exact h.2.choose_spec.2.pre,
          Inv.sp_eq hq h.1.choose_spec.2.inv h.2.choose_spec.2.inv⟩)
        (F₁ := Fin true s₀) (F₂ := Fin true s₀')
        fun a b h => ⟨encLastCall_wp hp ok nf h.1.choose_spec.2 h.1.choose_spec.1 hB,
          encLastCall_wp hp' ok nf h.2.choose_spec.2 h.2.choose_spec.1 hB'⟩
      exact l.seq c
  exact t.seq (a.seq (c.seq (sp.seq (br.seq (restore_rel hp hp' hq)))))

theorem decrypt_rel (okE : XtsOk true Impl.AesXts.PPC64LE.encrypt)
    (nfE : Impl.AesXts.PPC64LE.encrypt.noFrames = true) (ctE : XtsCt true Impl.AesXts.PPC64LE.encrypt)
    (okD : XtsOk false Impl.AesXts.PPC64LE.decrypt) (nfD : Impl.AesXts.PPC64LE.decrypt.noFrames = true)
    (ctD : XtsCt false Impl.AesXts.PPC64LE.decrypt) :
    RelCT isa (fun a b => a = s₀ ∧ b = s₀') Impl.AesXts.PPC64LEUnit.decrypt fun _ _ => True := by
  have hM := pub_M hq
  have t := tweak_rel hp hp' hq okE nfE ctE
  have sp := taint_rel pubRegs split_taint (P := fun a b => TwPost s₀ a ∧ TwPost s₀' b)
    (fun a b h => Inv.sp_eq hq h.1.inv h.2.inv)
    (fun a b h => Inv.agree hq h.1.inv h.2.inv)
    (F₁ := fun s => TwPost s₀ s ∧ s.gpr .r11 = BitVec.ofNat 64 (B s₀))
    (F₂ := fun s => TwPost s₀' s ∧ s.gpr .r11 = BitVec.ofNat 64 (B s₀'))
    fun a b h => ⟨split_tw_wp hp h.1, split_tw_wp hp' h.2⟩
  have br : RelCT isa (fun a b => (TwPost s₀ a ∧ a.gpr .r11 = BitVec.ofNat 64 (B s₀)) ∧
      (TwPost s₀' b ∧ b.gpr .r11 = BitVec.ofNat 64 (B s₀')))
      (.ite (.zero .d .r11) (.seq (.block argsAll) decCall) decSteal)
      fun a b => Fin false s₀ a ∧ Fin false s₀' b := by
    refine RelCT.ite (fun a b h => eval_eq hq h.1.2 h.2.2) ?_ ?_
    · refine (RelCT.exists_ (P := fun (_ : B s₀ = 0) a b => TwPost s₀ a ∧ TwPost s₀' b) fun hb => ?_).mono
        (fun a b h => ⟨by have := h.2; rw [eval_b h.1.1.2] at this; simpa using this,
          h.1.1.1, h.1.2.1⟩) fun _ _ h => h
      have hb' : B s₀' = 0 := by rw [← pub_B hq]; exact hb
      have a := taint_rel pubRegs argsAll_taint (P := fun a b => TwPost s₀ a ∧ TwPost s₀' b)
        (fun a b h => Inv.sp_eq hq h.1.inv h.2.inv)
        (fun a b h => Inv.agree hq h.1.inv h.2.inv) (F₁ := BlocksReady s₀ (M s₀))
        (F₂ := BlocksReady s₀' (M s₀')) fun a b h => ⟨argsAll_wp hp h.1, argsAll_wp hp' h.2⟩
      have c := blocks_rel hp hp' hq false okD ctD nfD (by rw [len_eq s₀]; omega_using [])
        (by rw [len_eq s₀']; omega_using []) hM (n := "vg_aes_xts_decrypt")
      exact a.seq (c.mono (fun _ _ h => h) fun _ _ h => ⟨whole_fin h.1 hb, whole_fin h.2 hb'⟩)
    · refine (RelCT.exists_ (P := fun (_ : B s₀ ≠ 0) a b => TwPost s₀ a ∧ TwPost s₀' b) fun hB => ?_).mono
        (fun a b h => ⟨by have := h.2; rw [eval_b h.1.1.2] at this; simpa using this,
          h.1.1.1, h.1.2.1⟩) fun _ _ h => h
      have hB' : B s₀' ≠ 0 := by rw [← pub_B hq]; exact hB
      have a := taint_rel pubRegs argsHead_taint (P := fun a b => TwPost s₀ a ∧ TwPost s₀' b)
        (fun a b h => Inv.sp_eq hq h.1.inv h.2.inv)
        (fun a b h => Inv.agree hq h.1.inv h.2.inv) (F₁ := BlocksReady s₀ (M s₀ - 1))
        (F₂ := BlocksReady s₀' (M s₀' - 1)) fun a b h => ⟨argsHead_wp hp h.1, argsHead_wp hp' h.2⟩
      have c₁ := blocks_rel hp hp' hq false okD ctD nfD (N := M s₀ - 1)
        (N' := M s₀' - 1) (by rw [len_eq s₀]; omega_using []) (by rw [len_eq s₀']; omega_using []) (by rw [hM])
        (n := "vg_aes_xts_decrypt")
      have l₁ := taint_rel pubRegs decL1_taint
        (P := fun a b => AllPost false s₀ (M s₀ - 1) a ∧ AllPost false s₀' (M s₀' - 1) b)
        (fun a b h => Inv.sp_eq hq h.1.inv h.2.inv)
        (fun a b h => Inv.agree hq h.1.inv h.2.inv) (F₁ := DecL1 s₀) (F₂ := DecL1 s₀')
        fun a b h => ⟨decL1_wp hp h.1, decL1_wp hp' h.2⟩
      have c₂ := xcall_rel false okD ctD (n := "vg_aes_xts_decrypt") (P := fun a b => DecL1 s₀ a ∧ DecL1 s₀' b)
        (fun a b h => ⟨_, _, _, _, _, _, h.1.pre, by
          rw [pub_W hq, pub_Zp hq, pub_L hq, pub_S hq, pub_R hq]; exact h.2.pre,
          Inv.sp_eq hq h.1.inv h.2.inv⟩)
        (F₁ := DecL2 s₀) (F₂ := DecL2 s₀') fun a b h => ⟨decL2_wp hp okD nfD h.1, decL2_wp hp' okD nfD h.2⟩
      have l₃ := taint_rel pubRegs decL3_taint (P := fun a b => DecL2 s₀ a ∧ DecL2 s₀' b)
        (fun a b h => Inv.sp_eq hq h.1.inv h.2.inv)
        (fun a b h => Inv.agree hq h.1.inv h.2.inv) (F₁ := DecL3 s₀) (F₂ := DecL3 s₀')
        fun a b h => ⟨decL3_wp hp h.1 hB, decL3_wp hp' h.2 hB'⟩
      have c₃ := xcall_rel false okD ctD (n := "vg_aes_xts_decrypt") (P := fun a b => DecL3 s₀ a ∧ DecL3 s₀' b)
        (fun a b h => ⟨_, _, _, _, _, _, h.1.choose_spec.2.pre, by
          rw [pub_W hq, pub_L hq, pub_S hq, pub_R hq]; exact h.2.choose_spec.2.pre,
          Inv.sp_eq hq h.1.choose_spec.2.inv h.2.choose_spec.2.inv⟩)
        (F₁ := Fin false s₀) (F₂ := Fin false s₀')
        fun a b h => ⟨decLast_wp hp okD nfD h.1.choose_spec.2 h.1.choose_spec.1 hB,
          decLast_wp hp' okD nfD h.2.choose_spec.2 h.2.choose_spec.1 hB'⟩
      exact a.seq (c₁.seq (l₁.seq (c₂.seq (RelCT.assoc (RelCT.assoc (l₃.seq c₃))))))
  exact t.seq (sp.seq (br.seq (restore_rel hp hp' hq)))

end

theorem encrypt_ct (ok : XtsOk true Impl.AesXts.PPC64LE.encrypt)
    (nf : Impl.AesXts.PPC64LE.encrypt.noFrames = true) (ct : XtsCt true Impl.AesXts.PPC64LE.encrypt) :
    ConstantTime isa (unitPPC64LE true).pre (unitPPC64LE true).pub Impl.AesXts.PPC64LEUnit.encrypt :=
  fun _ _ _ _ _ _ h₁ h₂ hq e₁ e₂ =>
    (encrypt_rel (UPre.of h₁) (UPre.of h₂) hq ok nf ct _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

theorem decrypt_ct (okE : XtsOk true Impl.AesXts.PPC64LE.encrypt)
    (nfE : Impl.AesXts.PPC64LE.encrypt.noFrames = true) (ctE : XtsCt true Impl.AesXts.PPC64LE.encrypt)
    (okD : XtsOk false Impl.AesXts.PPC64LE.decrypt) (nfD : Impl.AesXts.PPC64LE.decrypt.noFrames = true)
    (ctD : XtsCt false Impl.AesXts.PPC64LE.decrypt) :
    ConstantTime isa (unitPPC64LE false).pre (unitPPC64LE false).pub Impl.AesXts.PPC64LEUnit.decrypt :=
  fun _ _ _ _ _ _ h₁ h₂ hq e₁ e₂ =>
    (decrypt_rel (UPre.of h₁) (UPre.of h₂) hq okE nfE ctE okD nfD ctD _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

end VG.Proof.AesXts.PPC64LE.Unit

end

/-!
# XTS-AES of data units on PPC64LE: `Verified`

`vg_aes_xts_encrypt_unit` and `vg_aes_xts_decrypt_unit` meet `unitPPC64LE`
(`encrypt_wp`, `decrypt_wp`, `encrypt_ct`, `decrypt_ct`), from the
whole-block functions' proofs (`Proof/AesXts/PPC64LE/Verified.lean`), and
so the shared contracts of `Spec/Xts/Contract.lean`.
-/

@[expose] public section

namespace VG.Proof.AesXts.PPC64LE.Unit

open VG VG.PPC64LE VG.Impl.AesXts.PPC64LEUnit

theorem encrypt_correct (s : State) (hs : (unitPPC64LE true).pre s) :
    ∃ t s', Exec isa encrypt s t s' ∧ abiPreserved s s' ∧ (unitPPC64LE true).post s s' := by
  obtain ⟨t, s', he, ⟨hg, hlr⟩, hp⟩ := encrypt_wp (UPre.of hs) Proof.AesXts.PPC64LE.encrypt_correct
    Proof.AesXts.PPC64LE.encrypt_noFrames
  exact ⟨t, s', he, ⟨hg, Exec.sp he, hlr⟩, hp⟩

theorem decrypt_correct (s : State) (hs : (unitPPC64LE false).pre s) :
    ∃ t s', Exec isa decrypt s t s' ∧ abiPreserved s s' ∧ (unitPPC64LE false).post s s' := by
  obtain ⟨t, s', he, ⟨hg, hlr⟩, hp⟩ := decrypt_wp (UPre.of hs) Proof.AesXts.PPC64LE.encrypt_correct
    Proof.AesXts.PPC64LE.encrypt_noFrames Proof.AesXts.PPC64LE.decrypt_correct
    Proof.AesXts.PPC64LE.decrypt_noFrames
  exact ⟨t, s', he, ⟨hg, Exec.sp he, hlr⟩, hp⟩

/-- A state satisfying the precondition: AES-128, a data unit of one block
at `0x4000`, and the scratch buffer at `0x5000`. -/
def unitSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | .r5 => 10 | .r6 => 0x3000 | .r7 => 0x4000 | .r8 => 16 | .r9 => 0x5000
    | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 240⟩, ⟨0x2000, 240⟩, ⟨0x3000, 16⟩]
  wr := [⟨0x4000, 16⟩, ⟨0x5000, 2432⟩]

theorem encrypt_verified : Verified PPC64LE.target encrypt (Spec.Xts.aesEncryptUnitContract PPC64LE.abi) :=
  Verified.of_correct encrypt_correct
    (encrypt_ct Proof.AesXts.PPC64LE.encrypt_correct Proof.AesXts.PPC64LE.encrypt_noFrames
      Proof.AesXts.PPC64LE.encrypt_ct) (by
    sig_implies [Spec.Xts.aesEncryptUnitContract, Spec.Xts.aesUnitSig, Spec.Xts.aesUnitPre,
      Spec.Xts.aesEncryptUnitPost, unitPPC64LE, unitPre, unitPub, xtsOf, W, K, R, I, D, Len, S, schR, tschR, iR,
      dataR, scrR, PPC64LE.abi, PPC64LE.argRegs] [unitSat] using unitSat)

theorem decrypt_verified : Verified PPC64LE.target decrypt (Spec.Xts.aesDecryptUnitContract PPC64LE.abi) :=
  Verified.of_correct decrypt_correct
    (decrypt_ct Proof.AesXts.PPC64LE.encrypt_correct Proof.AesXts.PPC64LE.encrypt_noFrames
      Proof.AesXts.PPC64LE.encrypt_ct Proof.AesXts.PPC64LE.decrypt_correct Proof.AesXts.PPC64LE.decrypt_noFrames
      Proof.AesXts.PPC64LE.decrypt_ct) (by
    sig_implies [Spec.Xts.aesDecryptUnitContract, Spec.Xts.aesUnitSig, Spec.Xts.aesUnitPre,
      Spec.Xts.aesDecryptUnitPost, unitPPC64LE, unitPre, unitPub, xtsOf, W, K, R, I, D, Len, S, schR, tschR, iR,
      dataR, scrR, PPC64LE.abi, PPC64LE.argRegs] [unitSat] using unitSat)

end VG.Proof.AesXts.PPC64LE.Unit

end

/-!
# XTS-AES on PPC64LE, without secret residue

`vg_aes_xts_encrypt_unit` and `vg_aes_xts_decrypt_unit`, each followed by
`Impl.Scrub.PPC64LE.scrubTail` (`PPC64LE.Scrub.verifiedScrubbedAll`), which clears the
volatile registers they may write: they have no frames (their working space
is the caller's scratch buffer, and their calls keep the return address in
the link register), so there is no stack to wipe. Their postconditions read
the memory on return only within the data, by RISC-V's proofs
(`Proof/AesXts/RISCV64/Scrub.lean`).
-/

@[expose] public section

namespace VG.Proof.AesXts.PPC64LE.Scrub

open VG.PPC64LE VG.PPC64LE.Scrub VG.Proof.Aes.ScrubLocal

/-! ## Postconditions -/

theorem len_le1 (x : BitVec 64) : ((ArgWord.int abi.ptrBits).ofRaw x).toNat ≤ x.toNat * Elem.u8.size :=
  Nat.le_of_eq (Nat.mul_one _).symm

theorem encryptUnitOut (stack : Nat) :
    PostOut (Spec.Xts.aesEncryptUnitContract PPC64LE.abi stack) (Spec.Xts.aesUnitSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, tsch, rd, iv, dt, ln, sc], _ =>
      simp only [Spec.Xts.aesUnitSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, Spec.Xts.KeySchedules m sch tsch _ key → _ = some (Spec.Aes.bytesAt m₂ dt _)
      intro key hk
      rw [bytesAt_of0 hb.2.2.2.1 (len_le1 ln)]
      exact h key hk

theorem decryptUnitOut (stack : Nat) :
    PostOut (Spec.Xts.aesDecryptUnitContract PPC64LE.abi stack) (Spec.Xts.aesUnitSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, tsch, rd, iv, dt, ln, sc], _ =>
      simp only [Spec.Xts.aesUnitSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, Spec.Xts.KeySchedules m sch tsch _ key → _ = some (Spec.Aes.bytesAt m₂ dt _)
      intro key hk
      rw [bytesAt_of0 hb.2.2.2.1 (len_le1 ln)]
      exact h key hk

/-! ## The functions as emitted -/

/-- `vg_aes_xts_encrypt_unit` as emitted (`Impl.AesXts.PPC64LE.Fn.encryptUnit`)
meets its contract in constant time and returns without secret residue. -/
theorem encryptUnit_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.AesXts.PPC64LE.Fn.encryptUnit
      (Spec.Xts.aesEncryptUnitContract PPC64LE.abi 56) 0 :=
  framedScrubbedAll (api := Spec.Xts.aesEncryptUnitApi) {
      code := Impl.AesXts.PPC64LEUnit.encrypt
      verified := Proof.AesXts.PPC64LE.Unit.encrypt_verified }
    0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17,
        .v18, .v19], []⟩
    (encryptUnitOut _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat [0, 0, 10, 0, 0, 16])

/-- `vg_aes_xts_decrypt_unit` as emitted (`Impl.AesXts.PPC64LE.Fn.decryptUnit`)
meets its contract in constant time and returns without secret residue. -/
theorem decryptUnit_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.AesXts.PPC64LE.Fn.decryptUnit
      (Spec.Xts.aesDecryptUnitContract PPC64LE.abi 56) 0 :=
  framedScrubbedAll (api := Spec.Xts.aesDecryptUnitApi) {
      code := Impl.AesXts.PPC64LEUnit.decrypt
      verified := Proof.AesXts.PPC64LE.Unit.decrypt_verified }
    0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17,
        .v18, .v19], []⟩
    (decryptUnitOut _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat [0, 0, 10, 0, 0, 16])

end VG.Proof.AesXts.PPC64LE.Scrub
