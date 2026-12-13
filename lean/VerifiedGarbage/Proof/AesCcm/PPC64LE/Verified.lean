module

public import VerifiedGarbage.Impl.Aes.Circuit
public import VerifiedGarbage.Impl.AesCcm.PPC64LE
public import VerifiedGarbage.Impl.StackScratch.PPC64LE.Args
public import VerifiedGarbage.Proof.Aes.SboxSpec
public import VerifiedGarbage.Proof.AesCcm.Ctr
public import VerifiedGarbage.Proof.AesCcm.PPC64LE.CallArgs
public import VerifiedGarbage.Proof.AesCcm.PPC64LE.Crypt
public import VerifiedGarbage.Proof.AesCcm.PPC64LE.Entry
public import VerifiedGarbage.Proof.AesCcm.PPC64LE.Env
public import VerifiedGarbage.Proof.AesCcm.Scratch
public import VerifiedGarbage.Proof.Framework.Bitslice.Atoms
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.Inline
public import VerifiedGarbage.Proof.Framework.PPC64LE.Call
public import VerifiedGarbage.Proof.Framework.PPC64LE.Spill
public import VerifiedGarbage.Proof.Framework.PPC64LE.StraightK
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Gather.PPC64LE.LoopCT
public import VerifiedGarbage.Spec.Ccm
public import VerifiedGarbage.Spec.Cmac
public import VerifiedGarbage.Spec.TripleDes
import VerifiedGarbage.Proof.AesCcm.BytesAt
import VerifiedGarbage.Proof.AesCcm.Compare
import VerifiedGarbage.Proof.AesCcm.Mac
import VerifiedGarbage.Proof.AesCcm.PPC64LE.Ctrs
import VerifiedGarbage.Proof.AesCcm.PPC64LE.Header
import VerifiedGarbage.Proof.AesCcm.PPC64LE.Mac
import VerifiedGarbage.Proof.AesCcm.PPC64LE.Seal
import VerifiedGarbage.Proof.AesCcm.PPC64LE.Wp
import VerifiedGarbage.Proof.ChaCha20Poly1305.PPC64LE.Gather.Fn
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Cmac.Stream
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratchArgs
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Impl.AesCcm.PPC64LE
meta import VerifiedGarbage.Proof.AesCcm.BytesAt
meta import VerifiedGarbage.Proof.AesCcm.PPC64LE.CallArgs
meta import VerifiedGarbage.Proof.AesCcm.PPC64LE.Crypt
meta import VerifiedGarbage.Proof.AesCcm.PPC64LE.Ctrs
meta import VerifiedGarbage.Proof.AesCcm.PPC64LE.Env
meta import VerifiedGarbage.Proof.AesCcm.PPC64LE.Header
meta import VerifiedGarbage.Proof.AesCcm.PPC64LE.Mac
meta import VerifiedGarbage.Proof.AesCcm.PPC64LE.Seal
meta import VerifiedGarbage.Proof.AesCcm.PPC64LE.Wp
meta import VerifiedGarbage.Proof.ChaCha20Poly1305.PPC64LE.Gather.Fn
meta import VerifiedGarbage.Proof.Cmac.Frame
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Step
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Gather.PPC64LE.LoopCT
meta import VerifiedGarbage.Spec.Ccm
public meta import VerifiedGarbage.TCB.PPC64LE.Isa

/-!
# AES-CCM on PPC64LE: checking the received tag (`cmp`, `mask`)

Untrusted: everything here is checked by Lean. `cmp` copies the first
`tag_len` bytes of the received tag (at `r18`) and of the computed one (at
`W + 96`) over zeros at `W + 272` and `W + 256`, and leaves 1 in `r21` iff
the two padded blocks are equal, without a branch (`cmp_wp`,
`Proof.AesCcm.words_eq`, `Proof.AesCcm.pad_eq`). `mask` ANDs every byte of
the data with `0 − r21` (`mask_wp`): the data if the tags are equal, zeros
if not.
-/

@[expose] public section

namespace VG.Proof.AesCcm.PPC64LE

open VG VG.Impl.AesCcm.PPC64LE VG.WriteBytes
open VG.PPC64LE hiding wp_add wp_addi wp_and wp_ld wp_li wp_lsl wp_lsr wp_lwz wp_std wp_stw wp_sub wp_subi
  wp_xor
open VG.Proof.ChaCha20Poly1305.PPC64LE (wp_addi wp_subi wp_li wp_sub wp_ld wp_std wp_xor wp_or wp_lsr wp_and
  wp_lbz wp_stb)
open VG.Proof.Gather.PPC64LE (copyBytes_wp eval_zero eval_nonzero)
open VG.Spec.Aes (bytesAt)
open VG.Proof.AesCcm (length_bytesAt)

/-- `1 − ((d ||| −d) >>> 63)`: 1 if `d` is 0, else 0. -/
theorem zero_test (d : BitVec 64) :
    BitVec.ofNat 64 1 - ((d ||| (BitVec.ofNat 64 0 - d)) >>> 63) = BitVec.ofNat 64 (if d = 0 then 1 else 0) := by
  obtain h := Proof.AesCcm.neg_or_msb d
  rw [show BitVec.ofNat 64 0 = (0 : BitVec 64) from rfl, h]
  by_cases hd : d = 0 <;> simp only [hd, ite_true, ite_false] <;> decide

/-- The comparison's last block: `r21` is 1 iff the 16 bytes at `W + 256` and
at `W + 272` are equal. -/
theorem cmpTail_wp {c : Cx} {s : State} (E : Env c s) :
    WP isa (.block [.load .d .r5 .r14 vO, .load .d .r6 .r14 rO, .logic .xor .r5 .r5 .r6,
      .load .d .r6 .r14 (vO + 8), .load .d .r7 .r14 (rO + 8), .logic .xor .r6 .r6 .r7,
      .logic .or .r5 .r5 .r6, .li .r6 0, .sub .r6 .r6 .r5, .logic .or .r5 .r5 .r6, .lsr .d .r5 .r5 63,
      .li .r21 1, .sub .r21 .r21 .r5]) s fun s' => PK s s' ∧ s'.mem = s.mem ∧
      s'.gpr .r21 = BitVec.ofNat 64 (if bytesAt s.mem (c.W + BitVec.ofNat 64 256) 16 =
        bytesAt s.mem (c.W + BitVec.ofNat 64 272) 16 then 1 else 0) := by
  refine wp_ld (a := c.W + BitVec.ofNat 64 256) (by decide) (by decide) (by rw [E.r14]; rfl)
    (E.perm.wR (by decide)) fun s₁ u₁ => ?_
  refine wp_ld (a := c.W + BitVec.ofNat 64 272) (by decide) (by decide)
    (by rw [u₁.other _ (by decide), E.r14]; rfl) (by rw [u₁.rd, u₁.wr]; exact E.perm.wR (by decide))
    fun s₂ u₂ => wp_xor fun s₃ u₃ => ?_
  refine wp_ld (a := c.W + BitVec.ofNat 64 264) (by decide) (by decide)
    (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), E.r14]; rfl)
    (by rw [u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact E.perm.wR (by decide)) fun s₄ u₄ => ?_
  refine wp_ld (a := c.W + BitVec.ofNat 64 280) (by decide) (by decide)
    (by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide),
      E.r14]; rfl)
    (by rw [u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact E.perm.wR (by decide))
    fun s₅ u₅ => ?_
  refine wp_xor fun s₆ u₆ => wp_or fun s₇ u₇ => wp_li (by decide) fun s₈ u₈ => wp_sub fun s₉ u₉ =>
    wp_or fun s₁₀ u₁₀ => wp_lsr (by decide) fun s₁₁ u₁₁ => wp_li (by decide) fun s₁₂ u₁₂ =>
    wp_sub fun s₁₃ u₁₃ => WP.block_nil ?_
  refine ⟨(PK.ofUpd u₁).trans ((PK.ofUpd u₂).trans ((PK.ofUpd u₃).trans ((PK.ofUpd u₄).trans
    ((PK.ofUpd u₅).trans ((PK.ofUpd u₆).trans ((PK.ofUpd u₇).trans ((PK.ofUpd u₈).trans
    ((PK.ofUpd u₉).trans ((PK.ofUpd u₁₀).trans ((PK.ofUpd u₁₁).trans ((PK.ofUpd u₁₂).trans
    (PK.ofUpd u₁₃)))))))))))),
    by rw [u₁₃.mem, u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem,
      u₂.mem, u₁.mem], ?_⟩
  obtain hd : s₇.gpr .r5 =
      (s.mem.readW (c.W + BitVec.ofNat 64 256) 64 ^^^ s.mem.readW (c.W + BitVec.ofNat 64 272) 64) |||
      (s.mem.readW (c.W + BitVec.ofNat 64 264) 64 ^^^ s.mem.readW (c.W + BitVec.ofNat 64 280) 64) := by
    rw [u₇.gpr, u₆.gpr, u₆.other .r5 (by decide), u₅.gpr, u₅.other .r6 (by decide), u₄.gpr,
      u₅.other .r5 (by decide), u₄.other .r5 (by decide), u₃.gpr, u₂.gpr, u₂.other .r5 (by decide), u₁.gpr,
      u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  rw [u₁₃.gpr, u₁₂.gpr, u₁₂.other .r5 (by decide), u₁₁.gpr, u₁₀.gpr, u₉.gpr, u₉.other .r5 (by decide),
    u₈.gpr, u₈.other .r5 (by decide), hd, zero_test]
  obtain hw := Proof.AesCcm.words_eq s.mem (c.W + BitVec.ofNat 64 256) (c.W + BitVec.ofNat 64 272)
  rw [Offset.add_add, Offset.add_add] at hw
  congr 2
  exact propext hw

/-- `cmp`: 1 in `r21` iff the `tag_len` bytes at `T` (`r18`) are the first
`tag_len` of the computed tag at `W + 96`. -/
theorem cmp_wp {c : Cx} (L : Lay c) {s : State} (E : Env c s) (h18 : s.gpr .r18 = c.T) :
    WP isa cmp s fun s' => PK s s' ∧ Frame [⟨c.W + BitVec.ofNat 64 256, 32⟩] s.mem s'.mem ∧
      s'.gpr .r21 = BitVec.ofNat 64
        (if bytesAt s.mem (c.W + BitVec.ofNat 64 96) c.tl = bytesAt s.mem c.T c.tl then 1 else 0) := by
  have ht4 := L.t4
  have ht16 := L.t16
  unfold cmp zero16
  simp only [List.cons_append, List.nil_append]
  refine WP.seq (wp_li (by decide) fun s₁ u₁ => ?_)
  refine wp_std (a := c.W + BitVec.ofNat 64 256) (by decide) (by decide)
    (by rw [u₁.other _ (by decide), E.r14]; rfl) (by rw [u₁.wr]; exact E.perm.wW (by decide)) fun s₂ u₂ => ?_
  refine wp_std (a := c.W + BitVec.ofNat 64 256 + BitVec.ofNat 64 8) (by decide) (by decide)
    (by rw [u₂.gpr, u₁.other _ (by decide), E.r14, Offset.add_add]; rfl)
    (by rw [u₂.wr, u₁.wr, Offset.add_add]; exact E.perm.wW (by decide)) fun s₃ u₃ => ?_
  refine wp_li (by decide) fun s₄ u₄ => ?_
  refine wp_std (a := c.W + BitVec.ofNat 64 272) (by decide) (by decide)
    (by rw [u₄.other _ (by decide), u₃.gpr, u₂.gpr, u₁.other _ (by decide), E.r14]; rfl)
    (by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact E.perm.wW (by decide)) fun s₅ u₅ => ?_
  refine wp_std (a := c.W + BitVec.ofNat 64 272 + BitVec.ofNat 64 8) (by decide) (by decide)
    (by rw [u₅.gpr, u₄.other _ (by decide), u₃.gpr, u₂.gpr, u₁.other _ (by decide), E.r14, Offset.add_add]; rfl)
    (by rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, Offset.add_add]; exact E.perm.wW (by decide)) fun s₆ u₆ => ?_
  refine wp_mv fun s₇ u₇ => wp_addi (by decide) (by decide) fun s₈ u₈ => wp_mv fun s₉ u₉ => WP.block_nil ?_
  obtain pk₉ : PK s s₉ := (PK.ofUpd u₁).trans ((PK.ofMupd u₂).trans ((PK.ofMupd u₃).trans ((PK.ofUpd u₄).trans
    ((PK.ofMupd u₅).trans ((PK.ofMupd u₆).trans ((PK.ofUpd u₇).trans ((PK.ofUpd u₈).trans (PK.ofUpd u₉))))))))
  obtain E₉ := E.of_pk pk₉
  obtain m₉ : s₉.mem = (((s.mem.writeW (c.W + BitVec.ofNat 64 256) (0 : BitVec 64)).writeW
      (c.W + BitVec.ofNat 64 256 + BitVec.ofNat 64 8) (0 : BitVec 64)).writeW (c.W + BitVec.ofNat 64 272)
      (0 : BitVec 64)).writeW (c.W + BitVec.ofNat 64 272 + BitVec.ofNat 64 8) (0 : BitVec 64) := by
    rw [u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.gpr, u₅.mem, u₄.gpr, u₄.mem, u₃.mem, u₂.gpr, u₂.mem, u₁.mem, u₁.gpr]
    rfl
  obtain g₉ : ∀ r, r ≠ .r0 → r ≠ .r3 → r ≠ .r9 → r ≠ .r4 → s₉.gpr r = s.gpr r := fun r h0 h3 h9 h4 => by
    rw [u₉.other _ h4, u₈.other _ h9, u₇.other _ h3, u₆.gpr, u₅.gpr, u₄.other _ h0, u₃.gpr, u₂.gpr, u₁.other _ h0]
  obtain f256 : Frame [⟨c.W + BitVec.ofNat 64 256, 16⟩] s.mem
      ((s.mem.writeW (c.W + BitVec.ofNat 64 256) (0 : BitVec 64)).writeW
        (c.W + BitVec.ofNat 64 256 + BitVec.ofNat 64 8) (0 : BitVec 64)) := Proof.Cmac.frame_store2 _ _ _
  obtain f272 : Frame [⟨c.W + BitVec.ofNat 64 272, 16⟩]
      ((s.mem.writeW (c.W + BitVec.ofNat 64 256) (0 : BitVec 64)).writeW
        (c.W + BitVec.ofNat 64 256 + BitVec.ofNat 64 8) (0 : BitVec 64)) s₉.mem := by
    rw [m₉]; exact Proof.Cmac.frame_store2 _ _ _
  obtain z272 : bytesAt s₉.mem (c.W + BitVec.ofNat 64 272) 16 = Spec.Ccm.zeros 16 := by
    rw [m₉]; exact zeros16_bytes _ _
  obtain z256 : bytesAt s₉.mem (c.W + BitVec.ofNat 64 256) 16 = Spec.Ccm.zeros 16 := by
    rw [Proof.Cmac.bytesAt_frame f272 (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact L.w_w (.inl (by decide)) (by decide) (by decide))
      (by decide)]
    exact zeros16_bytes _ _
  obtain hdT : (⟨c.T, c.tl⟩ : Region).Disjoint ⟨c.W + BitVec.ofNat 64 272, c.tl⟩ :=
    L.t_w.sub_right (Lay.wSub (by omega_arith))
  obtain hb₁ : VG.Proof.Gather.PPC64LE.BytesPre s₉ c.T (c.W + BitVec.ofNat 64 272) c.tl :=
    { r3 := by rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.gpr, u₆.gpr, u₅.gpr, u₄.other _ (by decide),
        u₃.gpr, u₂.gpr, u₁.other _ (by decide), h18]
      r9 := by rw [u₉.other _ (by decide), u₈.gpr, u₇.other _ (by decide), u₆.gpr, u₅.gpr, u₄.other _ (by decide),
        u₃.gpr, u₂.gpr, u₁.other _ (by decide), E.r14]; rfl
      r4 := by rw [u₉.gpr, u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, u₅.gpr, u₄.other _ (by decide),
        u₃.gpr, u₂.gpr, u₁.other _ (by decide), E.r15]
      pos := by omega_arith
      lt := by omega_arith
      rd := by rw [pk₉.rd, pk₉.wr]; exact E.perm.t
      wr := E₉.perm.wC (by omega_arith)
      disj := hdT }
  refine WP.seq (WP.mono (copyBytes_wp s₉ hb₁) fun s₁₀ ⟨hm₁₀, _, k₁₀⟩ => ?_)
  refine WP.seq (wp_addi (by decide) (by decide) fun s₁₁ u₁₁ => wp_addi (by decide) (by decide) fun s₁₂ u₁₂ =>
    wp_mv fun s₁₃ u₁₃ => WP.block_nil ?_)
  obtain pk₁₃ : PK s s₁₃ := pk₉.trans ((PK.ofKeeps k₁₀).trans ((PK.ofUpd u₁₁).trans ((PK.ofUpd u₁₂).trans
    (PK.ofUpd u₁₃))))
  obtain E₁₃ := E.of_pk pk₁₃
  obtain m₁₃ : s₁₃.mem = s₁₀.mem := by rw [u₁₃.mem, u₁₂.mem, u₁₁.mem]
  obtain hb₂ : VG.Proof.Gather.PPC64LE.BytesPre s₁₃ (c.W + BitVec.ofNat 64 96) (c.W + BitVec.ofNat 64 256) c.tl :=
    { r3 := by rw [u₁₃.other _ (by decide), u₁₂.other _ (by decide), u₁₁.gpr, k₁₀.gpr _ (by decide),
        E₉.r14]; rfl
      r9 := by rw [u₁₃.other _ (by decide), u₁₂.gpr, u₁₁.other _ (by decide), k₁₀.gpr _ (by decide), E₉.r14]; rfl
      r4 := by rw [u₁₃.gpr, u₁₂.other _ (by decide), u₁₁.other _ (by decide), k₁₀.gpr _ (by decide), E₉.r15]
      pos := by omega_arith
      lt := by omega_arith
      rd := E₁₃.perm.wCR (by omega_arith)
      wr := E₁₃.perm.wC (by omega_arith)
      disj := L.w_w (.inl (by omega_arith)) (by omega_arith) (by omega_arith) }
  refine WP.seq (WP.mono (copyBytes_wp s₁₃ hb₂) fun s₁₄ ⟨hm₁₄, _, k₁₄⟩ => ?_)
  obtain E₁₄ := E₁₃.of_pk (PK.ofKeeps k₁₄)
  refine WP.mono (cmpTail_wp E₁₄) fun s₁₅ ⟨pk₁₅, m₁₅, r21₁₅⟩ => ?_
  -- What `cmp` writes: the two padded blocks at `W + 256`.
  obtain s256 : Region.Sub ⟨c.W + BitVec.ofNat 64 256, 16⟩ ⟨c.W + BitVec.ofNat 64 256, 32⟩ :=
    Region.sub_prefix (by decide)
  obtain s272 : Region.Sub ⟨c.W + BitVec.ofNat 64 272, 16⟩ ⟨c.W + BitVec.ofNat 64 256, 32⟩ :=
    Offset.sub c.W (by decide) (by decide)
  obtain one : ∀ {r : Region}, Region.Sub r ⟨c.W + BitVec.ofNat 64 256, 32⟩ →
      ∀ x ∈ [r], ∃ r' ∈ [(⟨c.W + BitVec.ofNat 64 256, 32⟩ : Region)], Region.Sub x r' := fun h x hx => by
    simp only [List.mem_singleton] at hx; subst hx; exact ⟨_, List.mem_singleton_self _, h⟩
  obtain f₉ : Frame [⟨c.W + BitVec.ofNat 64 256, 32⟩] s.mem s₉.mem := (f256.sub (one s256)).trans (f272.sub (one s272))
  obtain w₁₀ : Frame [⟨c.W + BitVec.ofNat 64 272, 16⟩] s₉.mem s₁₃.mem := by
    rw [m₁₃, hm₁₀]
    exact writeBytes_frame _ _ _ (by rw [length_bytesAt]; exact Offset.contains c.W (Nat.le_refl _) (by omega_arith) (by decide))
  obtain w₁₄ : Frame [⟨c.W + BitVec.ofNat 64 256, 16⟩] s₁₃.mem s₁₄.mem := by
    rw [hm₁₄]
    exact writeBytes_frame _ _ _ (by rw [length_bytesAt]; exact Offset.contains c.W (Nat.le_refl _) (by omega_arith) (by decide))
  obtain f₁₃ : Frame [⟨c.W + BitVec.ofNat 64 256, 32⟩] s.mem s₁₃.mem := f₉.trans (w₁₀.sub (one s272))
  refine ⟨pk₁₃.trans ((PK.ofKeeps k₁₄).trans pk₁₅), ?_, ?_⟩
  · rw [m₁₅]; exact f₁₃.trans (w₁₄.sub (one s256))
  · have hA : bytesAt s₁₃.mem (c.W + BitVec.ofNat 64 96) c.tl = bytesAt s.mem (c.W + BitVec.ofNat 64 96) c.tl :=
      Proof.Cmac.bytesAt_frame f₁₃ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact L.w_w (.inl (by omega_arith)) (by omega_arith) (by decide))
        (by omega_arith)
    obtain hB : bytesAt s₉.mem c.T c.tl = bytesAt s.mem c.T c.tl :=
      Proof.Cmac.bytesAt_frame f₉ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact L.t_w.sub_right (Lay.wSub (by decide)))
        (by omega_arith)
    obtain z256' : bytesAt s₁₃.mem (c.W + BitVec.ofNat 64 256) 16 = Spec.Ccm.zeros 16 := by
      rw [Proof.Cmac.bytesAt_frame w₁₀ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact L.w_w (.inl (by decide)) (by decide) (by decide))
        (by decide)]
      exact z256
    obtain h256 : bytesAt s₁₄.mem (c.W + BitVec.ofNat 64 256) 16 =
        bytesAt s.mem (c.W + BitVec.ofNat 64 96) c.tl ++ Spec.Ccm.zeros (16 - c.tl) := by
      rw [hm₁₄, Proof.AesCcm.pad_bytes z256' _ (by rw [length_bytesAt]; omega_arith), length_bytesAt, hA]
    obtain h272 : bytesAt s₁₄.mem (c.W + BitVec.ofNat 64 272) 16 = bytesAt s.mem c.T c.tl ++ Spec.Ccm.zeros (16 - c.tl) := by
      rw [Proof.Cmac.bytesAt_frame w₁₄ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact L.w_w (.inr (by decide)) (by decide) (by decide))
        (by decide), m₁₃, hm₁₀, Proof.AesCcm.pad_bytes z272 _ (by rw [length_bytesAt]; omega_arith), length_bytesAt, hB]
    rw [r21₁₅, h256, h272]
    congr 2
    exact propext (Proof.AesCcm.pad_eq (by rw [length_bytesAt, length_bytesAt]))

/-- One byte ANDed with `0 − r21`: the byte if `P`, else 0. -/
theorem mask_byte (b : Byte) (P : Prop) [Decidable P] :
    ((b.setWidth 64 &&& (BitVec.ofNat 64 0 - BitVec.ofNat 64 (if P then 1 else 0))).setWidth 8 : Byte) =
      if P then b else 0 := by
  rw [BitVec.setWidth_and, VG.Proof.Gather.PPC64LE.byte_rt]
  by_cases hP : P <;> simp only [hP, ite_true, ite_false]
  · rw [show ((BitVec.ofNat 64 0 - BitVec.ofNat 64 1).setWidth 8 : Byte) = BitVec.allOnes 8 by decide,
      BitVec.and_allOnes]
  · rw [show ((BitVec.ofNat 64 0 - BitVec.ofNat 64 0).setWidth 8 : Byte) = 0 by decide]
    simp

/-- The byte just past what `writeBytes` writes is unchanged. -/
theorem writeBytes_end (m : Mem) (q : Addr) (xs : List Byte) (h : xs.length < 2 ^ 64) :
    writeBytes m q xs (q + BitVec.ofNat 64 xs.length) = m (q + BitVec.ofNat 64 xs.length) := by
  simp only [writeBytes]
  rw [Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  simp

/-- `mask`: every byte of the data kept if `P`, zeroed if not, for `r21` the
indicator of `P`. -/
theorem mask_wp {c : Cx} (L : Lay c) {s : State} (E : Env c s) {P : Prop} [Decidable P]
    (h21 : s.gpr .r21 = BitVec.ofNat 64 (if P then 1 else 0)) :
    WP isa mask s fun s' => PK s s' ∧ s'.gpr .r21 = s.gpr .r21 ∧
      s'.mem = writeBytes s.mem c.D ((bytesAt s.mem c.D c.n).map fun b => if P then b else 0) := by
  have hn := L.n_lt
  unfold mask
  refine WP.seq (wp_li (by decide) fun s₁ u₁ => wp_sub fun s₂ u₂ => wp_mv fun s₃ u₃ => wp_mv fun s₄ u₄ =>
    WP.block_nil ?_)
  obtain pk₄ : PK s s₄ := (PK.ofUpd u₁).trans ((PK.ofUpd u₂).trans ((PK.ofUpd u₃).trans (PK.ofUpd u₄)))
  obtain m₄ : s₄.mem = s.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  obtain r21₄ : s₄.gpr .r21 = s.gpr .r21 := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]
  obtain r9₄ : s₄.gpr .r9 = BitVec.ofNat 64 0 - BitVec.ofNat 64 (if P then 1 else 0) := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.gpr, u₁.other _ (by decide), h21]
  obtain r3₄ : s₄.gpr .r3 = c.D := by
    rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), E.r22]
  obtain r4₄ : s₄.gpr .r4 = BitVec.ofNat 64 c.n := by
    rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), E.r23]
  obtain E₄ := E.of_pk pk₄
  let f : Byte → Byte := fun b => if P then b else 0
  refine WP.ite (decide (c.n = 0)) (eval_zero r4₄ hn) (fun ht => ?_) (fun hf => ?_)
  · have h0 : c.n = 0 := of_decide_eq_true ht
    refine WP.block_nil ⟨pk₄, r21₄, ?_⟩
    rw [m₄, h0]
    simp [bytesAt, writeBytes_nil]
  · have h0 : c.n ≠ 0 := by simpa using hf
    refine WP.loop (M := isa)
      (fun (w : Nat) (t : State) => ∃ i, w = c.n - i ∧ i < c.n ∧ t.gpr .r3 = c.D + BitVec.ofNat 64 i ∧
        t.gpr .r4 = BitVec.ofNat 64 (c.n - i) ∧ t.gpr .r9 = s₄.gpr .r9 ∧ t.gpr .r21 = s.gpr .r21 ∧
        t.mem = writeBytes s.mem c.D ((bytesAt s.mem c.D i).map f) ∧ PK s t) ?_ (c.n - 0) _
      ⟨0, rfl, by omega_arith, by rw [r3₄]; exact (BitVec.add_zero _).symm, by rw [r4₄, Nat.sub_zero], rfl, r21₄,
        by rw [m₄]; simp [bytesAt, writeBytes_nil], pk₄⟩
    rintro w t ⟨i, rfl, hi, r3, r4, r9, r21, mem, pk⟩
    obtain Et := E.of_pk pk
    obtain hin : i + 1 ≤ c.n := by omega_arith
    have hD : Covers [⟨c.D, c.n⟩] t.wr := Et.perm.d
    unfold maskBody
    refine wp_lbz (a := c.D + BitVec.ofNat 64 i) (by decide) (by decide)
      (by rw [r3]; exact BitVec.add_zero _)
      (VG.Proof.Gather.PPC64LE.in_off (Covers.right hD) hin hn) fun t₁ u₁ => ?_
    refine wp_and fun t₂ u₂ => ?_
    refine wp_stb (a := c.D + BitVec.ofNat 64 i) (by decide) (by decide)
      (by rw [u₂.other _ (by decide), u₁.other _ (by decide), r3]; exact BitVec.add_zero _)
      (by rw [u₂.wr, u₁.wr]; exact VG.Proof.Gather.PPC64LE.in_off hD hin hn) fun t₃ u₃ => ?_
    refine wp_addi (by decide) (by decide) fun t₄ u₄ => wp_subi (by decide) (by decide) fun t₅ u₅ =>
      WP.block_nil ?_
    obtain pk₅ : PK s t₅ := pk.trans ((PK.ofUpd u₁).trans ((PK.ofUpd u₂).trans ((PK.ofMupd u₃).trans
      ((PK.ofUpd u₄).trans (PK.ofUpd u₅)))))
    obtain hlen : ((bytesAt s.mem c.D i).map f).length = i := by rw [List.length_map, length_bytesAt]
    obtain hb : t.mem (c.D + BitVec.ofNat 64 i) = s.mem (c.D + BitVec.ofNat 64 i) := by
      rw [mem]
      have := writeBytes_end s.mem c.D ((bytesAt s.mem c.D i).map f) (by rw [hlen]; omega_arith)
      rwa [hlen] at this
    obtain hmem : t₅.mem = writeBytes s.mem c.D ((bytesAt s.mem c.D (i + 1)).map f) := by
      rw [u₅.mem, u₄.mem, u₃.mem, u₂.gpr, u₁.gpr, u₁.other .r9 (by decide), r9, r9₄, u₂.mem,
        u₁.mem, mask_byte, hb, mem, Proof.Cmac.Stream.bytesAt_append, VG.Proof.Gather.PPC64LE.bytesAt_one,
        List.map_append, List.map_singleton]
      rw [writeBytes_snoc _ _ _ _ (by rw [hlen]; omega_arith), hlen]
    obtain hstep : c.D + BitVec.ofNat 64 i + BitVec.ofNat 64 1 = c.D + BitVec.ofNat 64 (i + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain r3' : t₅.gpr .r3 = c.D + BitVec.ofNat 64 (i + 1) := by
      rw [u₅.other _ (by decide), u₄.gpr, u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), r3, hstep]
    obtain r4' : t₅.gpr .r4 = BitVec.ofNat 64 (c.n - (i + 1)) := by
      rw [u₅.gpr, u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), r4,
        VG.Proof.Gather.PPC64LE.ofNat_sub_one (by omega_arith), Nat.sub_sub]
    obtain r9' : t₅.gpr .r9 = s₄.gpr .r9 := by
      rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), r9]
    obtain r21' : t₅.gpr .r21 = s.gpr .r21 := by
      rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide),
        r21]
    obtain ev := eval_nonzero (r := .r4) (a := c.n - (i + 1)) r4' (by omega_arith)
    by_cases he : i + 1 = c.n
    · left
      exact ⟨by rw [ev]; simp [he], pk₅, r21', by rw [hmem, he]⟩
    · right
      exact ⟨by rw [ev]; simp; omega_arith, c.n - (i + 1), by omega_arith, i + 1, rfl, by omega_arith, r3', r4', r9', r21', hmem, pk₅⟩

end VG.Proof.AesCcm.PPC64LE

end

/-!
# AES-CCM on PPC64LE: `vg_aes_ccm_open`

Untrusted: everything here is checked by Lean. `open` is `entry`, `Ctr₀`
(`ctrs`), counter mode over the data (`ctr`), which decrypts it, the MAC of
the plaintext (`mac uO`), encrypted at `W + 96` (`tag uO`), the comparison
with the received tag, whose address the entry keeps in `W` (`cmp`), the
plaintext zeroed unless they are equal (`mask`), the result in `r3` and
`restore` (`open_wp`).
-/

@[expose] public section

namespace VG.Proof.AesCcm.PPC64LE

open VG VG.Impl.AesCcm.PPC64LE VG.WriteBytes
open VG.PPC64LE hiding wp_ld
open VG.Spec.Aes (bytesAt)
open VG.PPC64LE.Spill (Saved)
open VG.Proof.ChaCha20Poly1305.PPC64LE (wp_ld)
open VG.Proof.AesCcm (xorFrom length_bytesAt crypt_eq take_xorFrom_zero mac_eq length_xorFrom BlockCipher
  cryptTag_eq_iff)

theorem cmpR_mut (c : Cx) : ∀ r ∈ [(⟨c.W + BitVec.ofNat 64 256, 32⟩ : Region)], ∃ r' ∈ mutR c, Region.Sub r r' := by
  intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact sub_hi (by decide) (by decide)

theorem maskR_mut (c : Cx) : ∀ r ∈ [(⟨c.D, c.n⟩ : Region)], ∃ r' ∈ mutR c, Region.Sub r r' := by
  intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact sub_data

theorem cmpR_list (W : Addr) : [(⟨W + BitVec.ofNat 64 256, 32⟩ : Region)] =
    [(256, 32)].map (fun q => (⟨W + BitVec.ofNat 64 q.1, q.2⟩ : Region)) := rfl

theorem length_chain {ciph : Spec.Ccm.Cipher} (hc : BlockCipher ciph) :
    ∀ (ms : List (List Byte)) (c : List Byte), c.length = 16 → (Spec.Cmac.chain ciph c ms).length = 16
  | [], _, h => h
  | _ :: ms, _, _ => length_chain hc ms _ (hc _)

/-- The data masked: itself if `P`, zeros if not. -/
theorem masked {m : Mem} {D : Addr} {n : Nat} (hn : n < 2 ^ 64) (P : Prop) [Decidable P] :
    bytesAt (writeBytes m D ((bytesAt m D n).map fun b => if P then b else 0)) D n =
      if P then bytesAt m D n else Spec.Ccm.zeros n := by
  rw [Proof.AesCcm.bytesAt_writeBytes_base _ _ _ (by rw [List.length_map, length_bytesAt]) hn,
    List.length_map, length_bytesAt, List.drop_eq_nil_of_le (by rw [length_bytesAt]), List.append_nil]
  by_cases hP : P
  · simp [hP]
  · simp only [hP, ite_false, Spec.Ccm.zeros]
    rw [List.map_const', length_bytesAt]

/-- `vg_aes_ccm_open`, for its arguments. -/
theorem open_wp' {c : Cx} {N : Addr} {s : State} (Ar : Args c N s) :
    WP isa «open» s fun s' => abiPreserved s s' ∧
      openOut (Spec.Ccm.decryptWith (Spec.Ccm.ctxCiph s.mem c.K c.R) c.tl (bytesAt s.mem N c.nl)
          (bytesAt s.mem c.D c.n) (bytesAt s.mem c.A c.al) (bytesAt s.mem c.T c.tl)) (s'.gpr .r3)
        (bytesAt s'.mem c.D c.n) c.n := by
  have L := Ar.lay
  have ht16 := L.t16
  have hn := L.n_lt
  unfold «open»
  refine WP.seq (WP.mono (entry_wp Ar) fun s₁ En => ?_)
  obtain hN₁ : Buf c s₁ N c.nl := Ar.nonce.of_eq En.rd En.wr
  refine WP.seq (WP.mono (ctrs_wp L En.env hN₁ En.r5 En.r6) fun s₂ ⟨pk₂, f₂, c₂⟩ => ?_)
  rw [entry_buf En.frame Ar.nonce] at c₂
  obtain hnl : (bytesAt s.mem N c.nl).length = c.nl := length_bytesAt _ _ _
  obtain f₂' : Frame (mutR c) s₁.mem s₂.mem := f₂.sub (c0_mut c)
  obtain E₂ := En.env.of_pk pk₂
  refine WP.seq (WP.mono (ctr_wp L E₂ hnl c₂) fun s₃ ⟨pk₃, f₃, h₃⟩ => ?_)
  obtain E₃ := E₂.of_pk pk₃
  obtain f₁₃ : Frame (mutR c) s₁.mem s₃.mem := f₂'.trans (f₃.sub (crR_mut c))
  obtain c₃ : bytesAt s₃.mem (c.W + BitVec.ofNat 64 48) 16 = Spec.Ccm.ctrBlock (bytesAt s.mem N c.nl) 0 := by
    rw [Proof.Cmac.bytesAt_frame f₃ (crR_disj L (.inl (by decide))) (by decide), c₂]
  refine WP.seq (WP.mono (mac_wp L E₃ (En.slots.mut L f₁₃) hnl c₃ (.inr rfl)) fun s₄ M => ?_)
  have fM := M.frame
  rw [macR_list] at fM
  obtain c₄ : bytesAt s₄.mem (c.W + BitVec.ofNat 64 48) 16 = Spec.Ccm.ctrBlock (bytesAt s.mem N c.nl) 0 := by
    rw [Proof.Cmac.bytesAt_frame fM (w_keep L (by decide) (by decide)) (by decide), c₃]
  obtain E₄ := E₃.of_pk M.pk
  refine WP.seq (WP.mono (tag_wp L E₄ hnl c₄ (.inr rfl)) fun s₅ ⟨pk₅, _, f₅, h₅⟩ => ?_)
  obtain E₅ := E₄.of_pk pk₅
  obtain f₁₄ : Frame (mutR c) s₁.mem s₄.mem := f₁₃.trans (M.frame.sub (macR_mut (.inr rfl)))
  obtain f₁₅ : Frame (mutR c) s₁.mem s₅.mem := f₁₄.trans (f₅.sub (ctrR_mut c (.inr rfl)))
  -- The address of the received tag, from its slot.
  refine WP.seq (wp_ld (a := c.W + BitVec.ofNat 64 240) (by decide) (by decide) (by rw [E₅.r14]; rfl)
    (E₅.perm.wR (by decide)) fun s₆ u₆ => WP.block_nil ?_)
  obtain pk₆ : PK s₅ s₆ := PK.ofUpd u₆
  have m₆ : s₆.mem = s₅.mem := u₆.mem
  obtain r18₆ : s₆.gpr .r18 = c.T := by rw [u₆.gpr]; exact (En.slots.mut L f₁₅).tag
  refine WP.seq (WP.mono (cmp_wp L (E₅.of_pk pk₆) r18₆) fun s₇ ⟨pk₇, f₇, r21₇⟩ => ?_)
  rw [m₆] at r21₇ f₇
  -- What the comparison compares.
  obtain hBC : ∀ m : Mem, BlockCipher (Spec.Ccm.ctxCiph m c.K c.R) := fun _ x => Proof.Cmac.aesWith_length _ _ x
  obtain k₁ := entry_ciph L En.frame
  obtain k₂ : Spec.Ccm.ctxCiph s₂.mem c.K c.R = Spec.Ccm.ctxCiph s.mem c.K c.R := by rw [ciph_mut L f₂', k₁]
  obtain k₃ : Spec.Ccm.ctxCiph s₃.mem c.K c.R = Spec.Ccm.ctxCiph s.mem c.K c.R := by rw [ciph_mut L f₁₃, k₁]
  obtain k₄ : Spec.Ccm.ctxCiph s₄.mem c.K c.R = Spec.Ccm.ctxCiph s.mem c.K c.R := by rw [ciph_mut L f₁₄, k₁]
  obtain bD := L.bufD Ar.perm
  obtain bD₁ : Buf c s₁ c.D c.n := bD.of_eq En.rd En.wr
  obtain hd₂ : bytesAt s₂.mem c.D c.n = bytesAt s.mem c.D c.n := by
    rw [c0_list] at f₂
    rw [Proof.Cmac.bytesAt_frame f₂ (bufW_keep bD₁ (by decide)) (by omega_using [hn]), entry_buf En.frame bD]
  obtain ha₃ : bytesAt s₃.mem c.A c.al = bytesAt s.mem c.A c.al := by
    rw [aad_mut L f₁₃, entry_buf En.frame (L.bufA Ar.perm)]
  obtain hpt : bytesAt s₃.mem c.D c.n =
      Spec.Ccm.crypt (Spec.Ccm.ctxCiph s.mem c.K c.R) (bytesAt s.mem N c.nl) (bytesAt s.mem c.D c.n) := by
    rw [h₃, k₂, hd₂, crypt_eq (hBC _)]
  obtain hd₇ : bytesAt s₇.mem c.D c.n = bytesAt s₃.mem c.D c.n := by
    rw [cmpR_list] at f₇
    rw [ctrR_list] at f₅
    rw [Proof.Cmac.bytesAt_frame f₇ (bufW_keep bD₁ (by decide)) (by omega_using [hn]),
      Proof.Cmac.bytesAt_frame f₅ (bufW_keep bD₁ (by decide)) (by omega_using [hn]),
      Proof.Cmac.bytesAt_frame fM (bufW_keep bD₁ (by decide)) (by omega_using [hn])]
  obtain hrecv : bytesAt s₅.mem c.T c.tl = bytesAt s.mem c.T c.tl := by
    rw [tag_mut L f₁₅, Proof.Cmac.bytesAt_frame En.frame (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact L.t_w.sub_right (Lay.wSub (by decide))) (by omega_using [ht16])]
  obtain hcomp : bytesAt s₅.mem (c.W + BitVec.ofNat 64 96) c.tl =
      Spec.Ccm.cryptTag (Spec.Ccm.ctxCiph s.mem c.K c.R) c.tl (bytesAt s.mem N c.nl)
        (Spec.Ccm.mac (Spec.Ccm.ctxCiph s.mem c.K c.R) c.tl (bytesAt s.mem N c.nl) (bytesAt s.mem c.A c.al)
          (Spec.Ccm.crypt (Spec.Ccm.ctxCiph s.mem c.K c.R) (bytesAt s.mem N c.nl) (bytesAt s.mem c.D c.n))) := by
    rw [show c.W + BitVec.ofNat 64 96 = c.W + BitVec.ofNat 64 uO from rfl, Proof.AesCcm.bytesAt_prefix s₅.mem _ L.t16,
      h₅, k₄, take_xorFrom_zero (hBC _) _ (length_bytesAt _ _ _) L.t16, M.out, k₃,
      ha₃, hpt, mac_eq _ _ (by rw [hnl]; have := L.h13; omega_using [this])]
    rfl
  rw [hcomp, hrecv] at r21₇
  refine WP.seq (WP.mono (mask_wp L (E₅.of_pk (pk₆.trans pk₇)) r21₇) fun s₈ ⟨pk₈, r21₈, m₈⟩ => ?_)
  simp only [List.cons_append, List.nil_append]
  refine wp_mv fun s₉ u₉ => ?_
  obtain f₈ : Frame [⟨c.D, c.n⟩] s₇.mem s₈.mem := by
    rw [m₈]; exact writeBytes_frame _ _ _ (by rw [List.length_map, length_bytesAt]; exact Region.contains_self _ _)
  obtain f₁₈ : Frame (mutR c) s₁.mem s₈.mem :=
    (f₁₅.trans ((m₆ ▸ (show Frame [(⟨c.W + BitVec.ofNat 64 256, 32⟩ : Region)] s₆.mem s₇.mem by
      rw [m₆]; exact f₇)).sub (cmpR_mut c))).trans (f₈.sub (maskR_mut c))
  obtain pk₁₉ : PK s₁ s₉ := pk₂.trans (pk₃.trans (M.pk.trans (pk₅.trans (pk₆.trans (pk₇.trans (pk₈.trans
    (PK.ofUpd u₉)))))))
  obtain sv₉ : Saved c.W (saveG s) savedL s₉.mem := by rw [u₉.mem]; exact saved_mut L f₁₈ En.saved
  refine WP.mono (exit_wp (En.env.of_pk pk₁₉) sv₉ (by rw [pk₁₉.sp, En.sp])
    (fun r hr => by rw [pk₁₉.gpr r (other_keep r hr), En.others r hr])) fun s' ⟨abi, hm, r3'⟩ => ⟨abi, ?_⟩
  -- The result.
  obtain hmlen : (Spec.Ccm.mac (Spec.Ccm.ctxCiph s.mem c.K c.R) c.tl (bytesAt s.mem N c.nl) (bytesAt s.mem c.A c.al)
      (Spec.Ccm.crypt (Spec.Ccm.ctxCiph s.mem c.K c.R) (bytesAt s.mem N c.nl) (bytesAt s.mem c.D c.n))).length =
      c.tl := by
    rw [mac_eq _ _ (by rw [hnl]; have := L.h13; omega_using [this]), List.length_take,
      length_chain (hBC _) _ _ (by simp [Spec.Cmac.zeros])]
    omega_using [ht16]
  obtain hiff := cryptTag_eq_iff (hBC s.mem) L.t16 (bytesAt s.mem N c.nl) hmlen (length_bytesAt s.mem c.T c.tl)
  obtain hr3 : s'.gpr .r3 = s₇.gpr .r21 := by rw [r3', u₉.gpr, r21₈]
  simp only [openOut, Spec.Ccm.decryptWith]
  rw [hr3, r21₇, hm, u₉.mem, m₈, masked hn, hd₇, hpt]
  by_cases he : Spec.Ccm.cryptTag (Spec.Ccm.ctxCiph s.mem c.K c.R) c.tl (bytesAt s.mem N c.nl)
      (bytesAt s.mem c.T c.tl) = Spec.Ccm.mac (Spec.Ccm.ctxCiph s.mem c.K c.R) c.tl (bytesAt s.mem N c.nl)
        (bytesAt s.mem c.A c.al) (Spec.Ccm.crypt (Spec.Ccm.ctxCiph s.mem c.K c.R) (bytesAt s.mem N c.nl)
          (bytesAt s.mem c.D c.n))
  · have hq := hiff.mpr he.symm
    simp only [he, hq, ite_true]
    exact ⟨by decide, trivial⟩
  · have hq : ¬ _ := fun h => he (hiff.mp h).symm
    simp only [he, hq, ite_false]
    exact ⟨by decide, trivial⟩

/-- `vg_aes_ccm_open`. -/
theorem open_wp {s : State} (h : openPPC64LE.pre s) :
    WP isa «open» s fun s' => abiPreserved s s' ∧ openPPC64LE.post s s' :=
  WP.mono (open_wp' (args_of_open h)) fun _ hp => hp

end VG.Proof.AesCcm.PPC64LE

end

/-! ### `AesCcm.PPC64LE.TopCT`, which only this module used -/

section

/-! ### `AesCcm.PPC64LE.CtrCT`, which only this module used -/

section

/-!
# AES-CCM on PPC64LE: the tag and counter mode in two runs

Untrusted: everything here is checked by Lean. `tag y`, `ctrChunk`,
`ctrTail` and `ctr`, run from two states in the same environment, leak the
same: the code between calls by the taint analysis (`rel_env`), and each
call of `vg_aes_ctr32` by its proof (`rel_ctr`). The loop over the chunks
relates two runs after the same number of blocks, which the correctness
proofs describe (`CtrInv`): the registers it branches on and the arguments
of the calls are functions of the public values.
-/

@[expose] public section

namespace VG.Proof.AesCcm.PPC64LE

open VG VG.Impl.AesCcm.PPC64LE
open VG.PPC64LE hiding wp_add wp_addi wp_and wp_ld wp_li wp_lsl wp_lsr wp_lwz wp_std wp_stw wp_sub wp_subi
  wp_xor
open VG.Proof.ChaCha20Poly1305.PPC64LE (wp_li wp_and wp_lsr)
open VG.Proof.Gather.PPC64LE (Eq2 TT rel_ite eval_zero eval_nonzero)
open VG.Impl.AesCbc.PPC64LE (mov)
open VG.Spec.Aes (bytesAt)

/-- Before the chunks: `r18`, `r19` and `r20` at the start of the data. -/
theorem ctrHeadBlk_wp {c : Cx} (L : Lay c) {nonce : List Byte} {s : State} (E : Env c s) :
    WP isa (.block [mov .r18 .r22, .lsr .d .r19 .r23 4, .li .r20 1]) s (CtrInv c nonce s 0) := by
  have hn64 := L.n_lt
  refine wp_mv fun s₁ u₁ => wp_lsr (by decide) fun s₂ u₂ => wp_li (by decide) fun s₃ u₃ => WP.block_nil ?_
  exact
    { pk := (PK.ofUpd u₁).trans ((PK.ofUpd u₂).trans (PK.ofUpd u₃))
      r18 := by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, E.r22]; exact (BitVec.add_zero _).symm
      r19 := by
        rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), E.r23,
          VG.Proof.CmacAes.Stream.PPC64LE.shr_ofNat hn64]; rfl
      r20 := u₃.gpr
      le := Nat.zero_le _
      frame := by rw [u₃.mem, u₂.mem, u₁.mem]; exact Frame.refl _ _
      done := rfl
      rest := by rw [u₃.mem, u₂.mem, u₁.mem] }

/-- The length of the data's last bytes. -/
theorem lastLen_wp {c : Cx} {s : State} (E : Env c s) :
    WP isa (.block [.li .r9 15, .logic .and .r21 .r23 .r9]) s fun s' =>
      s'.gpr .r21 = s.gpr .r23 &&& BitVec.ofNat 64 15 ∧ Env c s' ∧ s'.sp = s.sp ∧
        ∀ r ∈ [Reg.r18, .r20], s'.gpr r = s.gpr r := by
  refine wp_li (by decide) fun s₁ u₁ => wp_and fun s₂ u₂ => WP.block_nil ?_
  have pk₂ : PK s s₂ := (PK.ofUpd u₁).trans (PK.ofUpd u₂)
  refine ⟨by rw [u₂.gpr, u₁.gpr, u₁.other _ (by decide)], E.of_pk pk₂, pk₂.sp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> rw [u₂.other _ (by decide), u₁.other _ (by decide)]

section
variable {c : Cx} (L : Lay c) {σ₁ σ₂ : State} (E₁ : Env c σ₁) (E₂ : Env c σ₂) (hsp : σ₁.sp = σ₂.sp)
include L E₁ E₂ hsp

/-- `tag y`. -/
theorem tag_rel {y : Nat} (hy : y = 0 ∨ y = 96) : RelCT isa (Eq2 σ₁ σ₂) (tag y) TT := by
  have t : ∃ h, (taint.check (Taint.ofRegs (envRegs ++ []))
      (.block ([.li .r9 0] ++ ctrAt ++ ctrArgs ++ [.addi .r6 .r14 y, .li .r7 1])) h).isSome = true := by
    rcases hy with rfl | rfl <;> exact ⟨_, by taint_decide⟩
  have run : ∀ {σ : State}, Env c σ →
      Runs (.block ([.li .r9 0] ++ ctrAt ++ ctrArgs ++ [.addi .r6 .r14 y, .li .r7 1])) σ fun s' =>
        Proof.AesCtr.PPC64LE.CtrCallF s' c.K (c.W + BitVec.ofNat 64 64) (c.W + BitVec.ofNat 64 y)
          c.R 1 ∧ Kept c σ s' := fun E => by
    rw [List.append_assoc]
    exact Runs.block_append (Runs.kept E [.r9, .r10, .r11, .r12] (by decide +kernel)) fun s' K =>
      (Runs.of_wp (ctrArgsW_wp L K.1 (d := y) (by omega_using [hy]) (by omega_using [hy]))).mono fun _ ⟨C, K'⟩ => ⟨C, K.trans K'⟩
  unfold tag
  exact rel_seqR (rel_env [] E₁ E₂ hsp (by simp) t) (run E₁) (run E₂)
    fun τ₁ τ₂ ⟨C₁, K₁⟩ ⟨C₂, K₂⟩ => rel_ctr C₁ C₂ (by rw [K₁.2.1, K₂.2.1, hsp])

/-- `ctrTail`, from two states that agree on where the last bytes are, how
many there are, and the counter. -/
theorem ctrTail_rel (hr : ∀ r ∈ [Reg.r18, .r20, .r21], σ₁.gpr r = σ₂.gpr r) :
    RelCT isa (Eq2 σ₁ σ₂) ctrTail TT := by
  have run : ∀ {σ : State}, Env c σ →
      Runs (.block ([mov .r9 .r20] ++ ctrAt ++ zero16 ksO ++ ctrArgs ++ [.addi .r6 .r14 ksO, .li .r7 1])) σ
        fun s' => Proof.AesCtr.PPC64LE.CtrCallF s' c.K (c.W + BitVec.ofNat 64 64) (c.W + BitVec.ofNat 64 80)
          c.R 1 ∧ Kept c σ s' := fun E => by
    rw [List.append_assoc]
    exact Runs.block_append (Runs.kept E [.r0, .r9, .r10, .r11, .r12] (by decide +kernel)) fun s' K =>
      (Runs.of_wp (ctrArgsW_wp L K.1 (d := 80) (by decide) (by decide))).mono fun _ ⟨C, K'⟩ => ⟨C, K.trans K'⟩
  unfold ctrTail
  refine rel_seqR (rel_env [.r20] E₁ E₂ hsp (by simpa using hr .r20 (by simp)) ⟨_, by taint_decide⟩)
    (run E₁) (run E₂) fun τ₁ τ₂ ⟨C₁, K₁⟩ ⟨C₂, K₂⟩ => ?_
  refine rel_seqR (rel_ctr C₁ C₂ (by rw [K₁.2.1, K₂.2.1, hsp])) (ctr_runs K₁.1 C₁) (ctr_runs K₂.1 C₂)
    fun ρ₁ ρ₂ G₁ G₂ => ?_
  have a₁ := K₁.trans G₁
  have a₂ := K₂.trans G₂
  refine rel_env [.r18, .r21] G₁.1 G₂.1 (by rw [a₁.2.1, a₂.2.1, hsp]) (fun r hr' => ?_) ⟨_, by taint_decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl
  · rw [a₁.2.2 .r18 (by simp), a₂.2.2 .r18 (by simp), hr .r18 (by simp)]
  · rw [a₁.2.2 .r21 (by simp), a₂.2.2 .r21 (by simp), hr .r21 (by simp)]

/-- One chunk, from two states after the same number `b` of blocks. -/
theorem chunk_rel {b : Nat} (hb : b < c.n / 16)
    (h18₁ : σ₁.gpr .r18 = c.D + BitVec.ofNat 64 (16 * b)) (h18₂ : σ₂.gpr .r18 = c.D + BitVec.ofNat 64 (16 * b))
    (h19₁ : σ₁.gpr .r19 = BitVec.ofNat 64 (c.n / 16 - b)) (h19₂ : σ₂.gpr .r19 = BitVec.ofNat 64 (c.n / 16 - b))
    (h20₁ : σ₁.gpr .r20 = BitVec.ofNat 64 (1 + b)) (h20₂ : σ₂.gpr .r20 = BitVec.ofNat 64 (1 + b)) :
    RelCT isa (Eq2 σ₁ σ₂) ctrChunk TT := by
  have hn64 : c.n < 2 ^ 64 := L.n_lt
  unfold ctrChunk
  refine RelCT.assoc (rel_seqR (rel_env [.r19, .r20] E₁ E₂ hsp (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [h19₁, h19₂]
      · rw [h20₁, h20₂]) ⟨_, by taint_decide⟩)
    (Runs.of_wp (kSel_wp (b := b) h19₁ h20₁ (by omega_using [hn64]) (by omega_using [hb, hn64])))
    (Runs.of_wp (kSel_wp (b := b) h19₂ h20₂ (by omega_using [hn64]) (by omega_using [hb, hn64])))
    fun τ₁ τ₂ ⟨r21₁, pk₁, _, k₁⟩ ⟨r21₂, pk₂, _, k₂⟩ => ?_)
  obtain ⟨k, hk⟩ : ∃ k, k = min (c.n / 16 - b) (2 ^ 32 - (1 + b) % 2 ^ 32) := ⟨_, rfl⟩
  rw [← hk] at r21₁ r21₂
  have hk1 : 1 ≤ k := by rw [hk]; have := Nat.mod_lt (1 + b) (show 0 < 2 ^ 32 by decide); omega_using [hb]
  have hkb : b + k ≤ c.n / 16 := by rw [hk]; omega_using [hb]
  have F₁ := E₁.of_pk pk₁
  have F₂ := E₂.of_pk pk₂
  have hsp₁ : τ₁.sp = τ₂.sp := by rw [pk₁.sp, pk₂.sp, hsp]
  have run : ∀ {σ τ : State}, Env c τ → σ.gpr .r18 = c.D + BitVec.ofNat 64 (16 * b) →
      (∀ r ∈ [Reg.r18, .r19, .r20], τ.gpr r = σ.gpr r) → τ.gpr .r21 = BitVec.ofNat 64 k →
      Runs (.block ([mov .r9 .r20] ++ ctrAt ++ ctrArgs ++ [mov .r6 .r18, mov .r7 .r21])) τ fun s' =>
        Proof.AesCtr.PPC64LE.CtrCallF s' c.K (c.W + BitVec.ofNat 64 64) (c.D + BitVec.ofNat 64 (16 * b))
          c.R k ∧ Kept c τ s' := fun F h18 kk h21 => by
    rw [List.append_assoc]
    exact Runs.block_append (Runs.kept F [.r9, .r10, .r11, .r12] (by decide +kernel)) fun s' K =>
      (Runs.of_wp (ctrArgsD_wp L K.1 hk1 hkb (by rw [K.2.2 .r18 (by simp), kk .r18 (by simp), h18])
        (by rw [K.2.2 .r21 (by simp), h21]))).mono fun _ ⟨C, K'⟩ => ⟨C, K.trans K'⟩
  refine rel_seqR (rel_env [] F₁ F₂ hsp₁ (by simp) ⟨_, by taint_decide⟩) (run F₁ h18₁ k₁ r21₁)
    (run F₂ h18₂ k₂ r21₂) fun ρ₁ ρ₂ ⟨C₁, K₁⟩ ⟨C₂, K₂⟩ => ?_
  refine rel_seqR (rel_ctr C₁ C₂ (by rw [K₁.2.1, K₂.2.1, hsp₁])) (ctr_runs K₁.1 C₁) (ctr_runs K₂.1 C₂)
    fun ω₁ ω₂ G₁ G₂ => ?_
  exact rel_env [] G₁.1 G₂.1 (by rw [G₁.2.1, G₂.2.1, K₁.2.1, K₂.2.1, hsp₁]) (by simp) ⟨_, by taint_decide⟩

end

/-- `ctr`. -/
theorem ctr_rel {c : Cx} (L : Lay c) {σ₁ σ₂ : State} (E₁ : Env c σ₁) (E₂ : Env c σ₂) (hsp : σ₁.sp = σ₂.sp)
    {n₁ n₂ : List Byte} (hn₁ : n₁.length = c.nl) (hn₂ : n₂.length = c.nl)
    (hc₁ : bytesAt σ₁.mem (c.W + BitVec.ofNat 64 48) 16 = Spec.Ccm.ctrBlock n₁ 0)
    (hc₂ : bytesAt σ₂.mem (c.W + BitVec.ofNat 64 48) 16 = Spec.Ccm.ctrBlock n₂ 0) :
    RelCT isa (Eq2 σ₁ σ₂) ctr TT := by
  have hn64 := L.n_lt
  unfold ctr
  refine RelCT.assoc (rel_seqR ?_ (Runs.of_wp (ctrHead_wp L hn₁ E₁ hc₁)) (Runs.of_wp (ctrHead_wp L hn₂ E₂ hc₂))
    fun τ₁ τ₂ I₁ I₂ => ?_)
  · refine rel_seqR (rel_env [] E₁ E₂ hsp (by simp) ⟨_, by taint_decide⟩)
      (Runs.of_wp (ctrHeadBlk_wp L (nonce := n₁) E₁)) (Runs.of_wp (ctrHeadBlk_wp L (nonce := n₂) E₂))
      fun τ₁ τ₂ I₁ I₂ => ?_
    have e₁ := eval_zero (a := c.n / 16) (by rw [I₁.r19, Nat.sub_zero]) (by omega_using [hn64])
    have e₂ := eval_zero (a := c.n / 16) (by rw [I₂.r19, Nat.sub_zero]) (by omega_using [hn64])
    refine rel_ite e₁ e₂ (fun _ => ?_) (fun hf => ?_)
    · exact rel_env [] (E₁.of_pk I₁.pk) (E₂.of_pk I₂.pk) (by rw [I₁.pk.sp, I₂.pk.sp, hsp]) (by simp)
        ⟨_, by taint_decide⟩
    have h0 : c.n / 16 ≠ 0 := by simpa using hf
    refine (RelCT.loop (Q := TT) (fun m a b => ∃ j, m = c.n / 16 - j ∧ j < c.n / 16 ∧
        CtrInv c n₁ σ₁ j a ∧ CtrInv c n₂ σ₂ j b) (fun m => ?_) (c.n / 16 - 0)).mono
      (fun a b hab => by obtain ⟨rfl, rfl⟩ := hab; exact ⟨0, rfl, by omega_using [h0], I₁, I₂⟩) fun _ _ h => h
    refine rel_of_eq2 fun a b ⟨j, hm, hj, J₁, J₂⟩ => ?_
    refine (rel_post (chunk_rel L (E₁.of_pk J₁.pk) (E₂.of_pk J₂.pk) (by rw [J₁.pk.sp, J₂.pk.sp, hsp]) hj
        J₁.r18 J₂.r18 J₁.r19 J₂.r19 J₁.r20 J₂.r20)
      (Runs.of_wp (chunk_wp L hn₁ E₁ hc₁ J₁ hj)) (Runs.of_wp (chunk_wp L hn₂ E₂ hc₂ J₂ hj))).mono
      (fun _ _ h => h) fun a' b' ⟨⟨k, hk, hk1, hkb, K₁⟩, ⟨k', hk', _, _, K₂⟩⟩ => ?_
    have e : k = k' := by rw [hk, hk']
    subst e
    have ev₁ := eval_nonzero (r := .r19) (a := c.n / 16 - (j + k)) K₁.r19 (by omega_using [hn64])
    have ev₂ := eval_nonzero (r := .r19) (a := c.n / 16 - (j + k)) K₂.r19 (by omega_using [hn64])
    refine ⟨by rw [ev₁, ev₂], fun _ => trivial, fun ht => ⟨c.n / 16 - (j + k), ?_, j + k, rfl, ?_, K₁, K₂⟩⟩
    · rw [ev₁] at ht; simp at ht; omega_using [hm, hj, hk]
    · rw [ev₁] at ht; simp at ht; omega_using [ht]
  · have F₁ := E₁.of_pk I₁.pk
    have F₂ := E₂.of_pk I₂.pk
    have hsp₁ : τ₁.sp = τ₂.sp := by rw [I₁.pk.sp, I₂.pk.sp, hsp]
    refine rel_seqR (rel_env [] F₁ F₂ hsp₁ (by simp) ⟨_, by taint_decide⟩) (Runs.of_wp (lastLen_wp F₁))
      (Runs.of_wp (lastLen_wp F₂)) fun ρ₁ ρ₂ ⟨r21₁, G₁, sp₁, k₁⟩ ⟨r21₂, G₂, sp₂, k₂⟩ => ?_
    have hsp₂ : ρ₁.sp = ρ₂.sp := by rw [sp₁, sp₂, hsp₁]
    have q21 : ρ₁.gpr .r21 = ρ₂.gpr .r21 := by rw [r21₁, r21₂, F₁.r23, F₂.r23]
    refine rel_iteZ q21 (rel_env [] G₁ G₂ hsp₂ (by simp) ⟨_, by taint_decide⟩) ?_
    refine ctrTail_rel L G₁ G₂ hsp₂ fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [k₁ .r18 (by simp), k₂ .r18 (by simp), I₁.r18, I₂.r18]
    · rw [k₁ .r20 (by simp), k₂ .r20 (by simp), I₁.r20, I₂.r20]
    · exact q21

end VG.Proof.AesCcm.PPC64LE

end

end

/-! ### `AesCcm.PPC64LE.MacCT`, which only this module used -/

section

/-!
# AES-CCM on PPC64LE: the CBC-MAC in two runs

Untrusted: everything here is checked by Lean. Each piece of `mac y`, run
from two states in the same environment, leaks the same: the code between
calls by the taint analysis (`rel_env`), from the environment's registers
and those on which the two runs agree (the pointer and the length of the
string being absorbed, in `r18` and `r19`, which the correctness proofs pin),
and each call of `vg_cmac_aes_update` by its proof (`rel_upd`), from the
arguments `CallArgs.lean` gives it.
-/

@[expose] public section

namespace VG.Proof.AesCcm.PPC64LE

open VG VG.Impl.AesCcm.PPC64LE
open VG.PPC64LE hiding wp_add wp_addi wp_and wp_ld wp_li wp_lsl wp_lsr wp_lwz wp_std wp_stw wp_sub wp_subi
  wp_xor
open VG.Proof.ChaCha20Poly1305.PPC64LE (wp_ld wp_li wp_and)
open VG.Proof.Gather.PPC64LE (Eq2 TT rel_ite eval_zero)
open VG.Impl.AesCbc.PPC64LE (mov)

/-- Code without calls that writes none of the environment's registers. -/
theorem Runs.env {c : Cx} {code : Prog isa} {s : State} (E : Env c s) (rs : List Reg)
    (hc : writesOnly rs code = true) (hd : ∀ r ∈ keepRegs, r ∉ rs := by decide)
    (hn : code.noCalls = true := by decide +kernel) : Runs code s fun s' => Env c s' ∧ s'.sp = s.sp :=
  (Runs.keep rs hc hn).mono fun _ ⟨k, sp⟩ => ⟨E.of_pk (PK.ofKeep k sp hd), sp⟩

/-! ## What the pieces set -/

/-- The pointer to and the length of the associated data, from their slots. -/
theorem aadLd_wp {c : Cx} {s : State} (E : Env c s) (S : Slots c s.mem) :
    WP isa (.block [.load .d .r18 .r14 aadO, .load .d .r19 .r14 alenO]) s fun s' =>
      s'.gpr .r18 = c.A ∧ s'.gpr .r19 = BitVec.ofNat 64 c.al ∧ Env c s' ∧ s'.sp = s.sp := by
  refine wp_ld (a := c.W + BitVec.ofNat 64 216) (by decide) (by decide) (by rw [E.r14]; rfl)
    (E.perm.wR (by decide)) fun s₁ u₁ => ?_
  refine wp_ld (a := c.W + BitVec.ofNat 64 224) (by decide) (by decide) (by rw [u₁.other _ (by decide), E.r14]; rfl)
    (by rw [u₁.rd, u₁.wr]; exact E.perm.wR (by decide)) fun s₂ u₂ => WP.block_nil ?_
  have pk₂ : PK s s₂ := (PK.ofUpd u₁).trans (PK.ofUpd u₂)
  exact ⟨by rw [u₂.other _ (by decide), u₁.gpr, S.aad], by rw [u₂.gpr, u₁.mem, S.alen], E.of_pk pk₂, pk₂.sp⟩

/-- The pointer to and the length of the data. -/
theorem dataArgs_wp {c : Cx} {s : State} (E : Env c s) :
    WP isa (.block [mov .r18 .r22, mov .r19 .r23]) s fun s' =>
      s'.gpr .r18 = c.D ∧ s'.gpr .r19 = BitVec.ofNat 64 c.n ∧ Env c s' ∧ s'.sp = s.sp := by
  refine wp_mv fun s₁ u₁ => wp_mv fun s₂ u₂ => WP.block_nil ?_
  have pk₂ : PK s s₂ := (PK.ofUpd u₁).trans (PK.ofUpd u₂)
  exact ⟨by rw [u₂.other _ (by decide), u₁.gpr, E.r22], by rw [u₂.gpr, u₁.other _ (by decide), E.r23],
    E.of_pk pk₂, pk₂.sp⟩

/-- The length's last 4 bits. -/
theorem mask15_wp {c : Cx} {s : State} (E : Env c s) :
    WP isa (.block [.li .r9 15, .logic .and .r21 .r19 .r9]) s fun s' =>
      s'.gpr .r21 = s.gpr .r19 &&& BitVec.ofNat 64 15 ∧ Env c s' ∧ s'.sp = s.sp ∧
        ∀ r ∈ [Reg.r18, .r19], s'.gpr r = s.gpr r := by
  refine wp_li (by decide) fun s₁ u₁ => wp_and fun s₂ u₂ => WP.block_nil ?_
  have pk₂ : PK s s₂ := (PK.ofUpd u₁).trans (PK.ofUpd u₂)
  refine ⟨by rw [u₂.gpr, u₁.gpr, u₁.other _ (by decide)], E.of_pk pk₂, pk₂.sp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> rw [u₂.other _ (by decide), u₁.other _ (by decide)]

/-! ## What every run of a piece keeps -/

theorem updBlock_runs {c : Cx} (L : Lay c) {s : State} (E : Env c s) {y : Nat} (hy : y = 0 ∨ y = 96) :
    Runs (updBlock y) s (Kept c s) := by
  unfold updBlock
  exact Runs.seq (Runs.of_wp (updArgs1_wp L E hy)) fun _ ⟨U, K⟩ => (upd_runs K.1 U).mono fun _ K' => K.trans K'

theorem b0_runs {c : Cx} (L : Lay c) {s : State} (E : Env c s) {y : Nat} (hy : y = 0 ∨ y = 96) :
    Runs (b0 y) s (Kept c s) := by
  unfold b0
  refine Runs.seq (Runs.kept E [.r9, .r10, .r11] (by decide +kernel)) fun _ K => ?_
  refine Runs.seq (Runs.kept K.1 [.r0, .r9, .r10, .r11, .r12] (by rcases hy with rfl | rfl <;> decide +kernel)
    (hn := by rcases hy with rfl | rfl <;> decide +kernel)) fun _ K' => ?_
  exact (updBlock_runs L K'.1 hy).mono fun _ K'' => K.trans (K'.trans K'')

/-! ## Two runs -/

section
variable {c : Cx} (L : Lay c) {σ₁ σ₂ : State} (E₁ : Env c σ₁) (E₂ : Env c σ₂) (hsp : σ₁.sp = σ₂.sp)
  {y : Nat} (hy : y = 0 ∨ y = 96)
include L E₁ E₂ hsp hy

/-- `updBlock y`. -/
theorem updBlock_rel : RelCT isa (Eq2 σ₁ σ₂) (updBlock y) TT := by
  have t : ∃ h, (taint.check (Taint.ofRegs (envRegs ++ []))
      (.block (updArgs y ++ [.addi .r6 .r14 bO, .li .r7 1])) h).isSome = true := by
    rcases hy with rfl | rfl <;> exact ⟨_, by taint_decide⟩
  exact rel_seqR (rel_env [] E₁ E₂ hsp (by simp) t) (Runs.of_wp (updArgs1_wp L E₁ hy))
    (Runs.of_wp (updArgs1_wp L E₂ hy)) fun τ₁ τ₂ ⟨U₁, K₁⟩ ⟨U₂, K₂⟩ => rel_upd U₁ U₂ (by rw [K₁.2.1, K₂.2.1, hsp])

/-- `absTail y`, from two states that agree on the string and the length of
its tail. -/
theorem absTail_rel (hr : ∀ r ∈ [Reg.r18, .r19, .r21], σ₁.gpr r = σ₂.gpr r) :
    RelCT isa (Eq2 σ₁ σ₂) (absTail y) TT := by
  unfold absTail
  exact RelCT.assoc (rel_seqR (rel_env [.r18, .r19, .r21] E₁ E₂ hsp hr ⟨_, by taint_decide⟩)
    (Runs.env E₁ [.r0, .r3, .r4, .r5, .r6, .r9, .r10] (by decide +kernel))
    (Runs.env E₂ [.r0, .r3, .r4, .r5, .r6, .r9, .r10] (by decide +kernel))
    fun τ₁ τ₂ F₁ F₂ => updBlock_rel L F₁.1 F₂.1 (by rw [F₁.2, F₂.2, hsp]) hy)

/-- `absorbPad y`, for the `len` bytes at `P`. -/
theorem absorbPad_rel {P : Addr} {len : Nat} (hP₁ : Buf c σ₁ P len) (hP₂ : Buf c σ₂ P len)
    (h18₁ : σ₁.gpr .r18 = P) (h18₂ : σ₂.gpr .r18 = P) (h19₁ : σ₁.gpr .r19 = BitVec.ofNat 64 len)
    (h19₂ : σ₂.gpr .r19 = BitVec.ofNat 64 len) :
    RelCT isa (Eq2 σ₁ σ₂) (absorbPad y) TT := by
  have t : ∃ h, (taint.check (Taint.ofRegs (envRegs ++ [.r18, .r19]))
      (.block (updArgs y ++ [mov .r6 .r18, .lsr .d .r7 .r19 4])) h).isSome = true := by
    rcases hy with rfl | rfl <;> exact ⟨_, by taint_decide⟩
  unfold absorbPad
  refine rel_seqR (rel_env [.r18, .r19] E₁ E₂ hsp (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [h18₁, h18₂]
      · rw [h19₁, h19₂]) t)
    (Runs.of_wp (absArgs_wp L E₁ hy hP₁ h18₁ h19₁)) (Runs.of_wp (absArgs_wp L E₂ hy hP₂ h18₂ h19₂))
    fun τ₁ τ₂ ⟨U₁, K₁⟩ ⟨U₂, K₂⟩ => ?_
  refine rel_seqR (rel_upd U₁ U₂ (by rw [K₁.2.1, K₂.2.1, hsp])) (upd_runs K₁.1 U₁) (upd_runs K₂.1 U₂)
    fun ρ₁ ρ₂ G₁ G₂ => ?_
  have a₁ := K₁.trans G₁
  have a₂ := K₂.trans G₂
  have q : ∀ r ∈ [Reg.r18, .r19], ρ₁.gpr r = ρ₂.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [a₁.2.2 .r18 (by simp), a₂.2.2 .r18 (by simp), h18₁, h18₂]
    · rw [a₁.2.2 .r19 (by simp), a₂.2.2 .r19 (by simp), h19₁, h19₂]
  refine rel_seqR (rel_env [.r18, .r19] G₁.1 G₂.1 (by rw [a₁.2.1, a₂.2.1, hsp]) q ⟨_, by taint_decide⟩)
    (Runs.of_wp (mask15_wp G₁.1)) (Runs.of_wp (mask15_wp G₂.1)) fun κ₁ κ₂ ⟨r21₁, F₁, sp₁, k₁⟩ ⟨r21₂, F₂, sp₂, k₂⟩ => ?_
  have hsp' : κ₁.sp = κ₂.sp := by rw [sp₁, sp₂, a₁.2.1, a₂.2.1, hsp]
  have q21 : κ₁.gpr .r21 = κ₂.gpr .r21 := by rw [r21₁, r21₂, q .r19 (by simp)]
  refine rel_iteZ q21 (rel_env [] F₁ F₂ hsp' (by simp) ⟨_, by taint_decide⟩) ?_
  refine absTail_rel L F₁ F₂ hsp' hy fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [k₁ .r18 (by simp), k₂ .r18 (by simp), q .r18 (by simp)]
  · rw [k₁ .r19 (by simp), k₂ .r19 (by simp), q .r19 (by simp)]
  · exact q21

/-- `aadHead y`, from two states that agree on the associated data. -/
theorem aadHead_rel (hr : ∀ r ∈ [Reg.r18, .r19], σ₁.gpr r = σ₂.gpr r) :
    RelCT isa (Eq2 σ₁ σ₂) (aadHead y) TT := by
  unfold aadHead
  exact RelCT.assoc (RelCT.assoc (RelCT.assoc (RelCT.assoc (rel_seqR
    (rel_env [.r18, .r19] E₁ E₂ hsp hr ⟨_, by taint_decide⟩)
    (Runs.env E₁ [.r0, .r3, .r4, .r5, .r6, .r9, .r10, .r11, .r18, .r19, .r20, .r21] (by decide +kernel))
    (Runs.env E₂ [.r0, .r3, .r4, .r5, .r6, .r9, .r10, .r11, .r18, .r19, .r20, .r21] (by decide +kernel))
    fun τ₁ τ₂ F₁ F₂ => updBlock_rel L F₁.1 F₂.1 (by rw [F₁.2, F₂.2, hsp]) hy))))

/-- The associated data, if there is any. -/
theorem aadPart_rel (h18₁ : σ₁.gpr .r18 = c.A) (h18₂ : σ₂.gpr .r18 = c.A)
    (h19₁ : σ₁.gpr .r19 = BitVec.ofNat 64 c.al) (h19₂ : σ₂.gpr .r19 = BitVec.ofNat 64 c.al) :
    RelCT isa (Eq2 σ₁ σ₂) (.ite (.zero .d .r19) (.block []) (.seq (aadHead y) (absorbPad y))) TT := by
  have ha := L.al_lt
  refine rel_ite (eval_zero h19₁ ha) (eval_zero h19₂ ha) (fun _ => ?_) (fun hf => ?_)
  · exact rel_env [] E₁ E₂ hsp (by simp) ⟨_, by taint_decide⟩
  have h0 : c.al ≠ 0 := by simpa using hf
  have hA₁ := L.bufA E₁.perm
  have hA₂ := L.bufA E₂.perm
  refine rel_seqR (aadHead_rel L E₁ E₂ hsp hy fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [h18₁, h18₂]
      · rw [h19₁, h19₂])
    (Runs.of_wp (aadHead_wp L E₁ hy hA₁ h18₁ h19₁ (by omega_using [h0])))
    (Runs.of_wp (aadHead_wp L E₂ hy hA₂ h18₂ h19₂ (by omega_using [h0]))) fun τ₁ τ₂ A₁ A₂ => ?_
  have hn1 : Proof.AesCcm.headLen c.al ≤ c.al := by unfold Proof.AesCcm.headLen; omega_using []
  exact absorbPad_rel L (E₁.of_pk A₁.abs.pk) (E₂.of_pk A₂.abs.pk) (by rw [A₁.abs.pk.sp, A₂.abs.pk.sp, hsp]) hy
    ((hA₁.drop hn1).of_eq A₁.abs.pk.rd A₁.abs.pk.wr) ((hA₂.drop hn1).of_eq A₂.abs.pk.rd A₂.abs.pk.wr)
    A₁.r18 A₂.r18 A₁.r19 A₂.r19

/-- `b0 y`, from two states that agree on the length of the associated data. -/
theorem b0_rel (h19 : σ₁.gpr .r19 = σ₂.gpr .r19) : RelCT isa (Eq2 σ₁ σ₂) (b0 y) TT := by
  have t : ∃ h, (taint.check (Taint.ofRegs (envRegs ++ [.r19])) (.seq flagsSeg (.block (b0Seg y))) h).isSome =
      true := by
    rcases hy with rfl | rfl <;> exact ⟨_, by taint_decide⟩
  unfold b0
  exact RelCT.assoc (rel_seqR (rel_env [.r19] E₁ E₂ hsp (by simpa using h19) t)
    (Runs.env E₁ [.r0, .r9, .r10, .r11, .r12] (by rcases hy with rfl | rfl <;> decide +kernel)
      (hn := by rcases hy with rfl | rfl <;> decide +kernel))
    (Runs.env E₂ [.r0, .r9, .r10, .r11, .r12] (by rcases hy with rfl | rfl <;> decide +kernel)
      (hn := by rcases hy with rfl | rfl <;> decide +kernel))
    fun τ₁ τ₂ F₁ F₂ => updBlock_rel L F₁.1 F₂.1 (by rw [F₁.2, F₂.2, hsp]) hy)

/-- `mac y`. -/
theorem mac_rel (S₁ : Slots c σ₁.mem) (S₂ : Slots c σ₂.mem) : RelCT isa (Eq2 σ₁ σ₂) (mac y) TT := by
  unfold mac
  refine rel_seqR (rel_env [] E₁ E₂ hsp (by simp) ⟨_, by taint_decide⟩) (Runs.of_wp (aadLd_wp E₁ S₁))
    (Runs.of_wp (aadLd_wp E₂ S₂)) fun τ₁ τ₂ ⟨x18₁, x19₁, F₁, sp₁⟩ ⟨x18₂, x19₂, F₂, sp₂⟩ => ?_
  have hsp₁ : τ₁.sp = τ₂.sp := by rw [sp₁, sp₂, hsp]
  refine rel_seqR (b0_rel L F₁ F₂ hsp₁ hy (by rw [x19₁, x19₂])) (b0_runs L F₁ hy) (b0_runs L F₂ hy)
    fun κ₁ κ₂ B₁ B₂ => ?_
  have hsp₂ : κ₁.sp = κ₂.sp := by rw [B₁.2.1, B₂.2.1, hsp₁]
  have y18₁ : κ₁.gpr .r18 = c.A := by rw [B₁.2.2 .r18 (by simp), x18₁]
  have y18₂ : κ₂.gpr .r18 = c.A := by rw [B₂.2.2 .r18 (by simp), x18₂]
  have y19₁ : κ₁.gpr .r19 = BitVec.ofNat 64 c.al := by rw [B₁.2.2 .r19 (by simp), x19₁]
  have y19₂ : κ₂.gpr .r19 = BitVec.ofNat 64 c.al := by rw [B₂.2.2 .r19 (by simp), x19₂]
  refine rel_seqR (aadPart_rel L B₁.1 B₂.1 hsp₂ hy y18₁ y18₂ y19₁ y19₂)
    (Runs.of_wp (aad_wp L B₁.1 hy y18₁ y19₁)) (Runs.of_wp (aad_wp L B₂.1 hy y18₂ y19₂)) fun ρ₁ ρ₂ P₁ P₂ => ?_
  have G₁ := B₁.1.of_pk P₁.pk
  have G₂ := B₂.1.of_pk P₂.pk
  have hsp₃ : ρ₁.sp = ρ₂.sp := by rw [P₁.pk.sp, P₂.pk.sp, hsp₂]
  refine rel_seqR (rel_env [] G₁ G₂ hsp₃ (by simp) ⟨_, by taint_decide⟩) (Runs.of_wp (dataArgs_wp G₁))
    (Runs.of_wp (dataArgs_wp G₂)) fun ω₁ ω₂ ⟨z18₁, z19₁, H₁, sp₁'⟩ ⟨z18₂, z19₂, H₂, sp₂'⟩ => ?_
  exact absorbPad_rel L H₁ H₂ (by rw [sp₁', sp₂', hsp₃]) hy (L.bufD H₁.perm) (L.bufD H₂.perm) z18₁ z18₂ z19₁ z19₂

end

end VG.Proof.AesCcm.PPC64LE

end

end

/-!
# AES-CCM on PPC64LE: constant time

Untrusted: everything here is checked by Lean. Two runs with the same public
arguments have the same public values (`args_two`). The entry loads `work`
from the stack, which the taint analysis takes as secret (it reads memory):
the block is split after the load, and the rest runs from `r11` and `r12`,
which hold `work` and the stack pointer in both runs (`entry_rel`). So do the
loads of the tag's address from its slot in `W`, before `tagOut` and `cmp`.
The other pieces are related by `MacCT.lean` and `CtrCT.lean` (`seal_rel`,
`open_rel`). `open` compares the tags and masks the plaintext without a
branch: whether it succeeds is not leaked.
-/

@[expose] public section

namespace VG.Proof.AesCcm.PPC64LE

open VG VG.Impl.AesCcm.PPC64LE
open VG.PPC64LE hiding wp_add wp_addi wp_and wp_ld wp_li wp_lsl wp_lsr wp_lwz wp_std wp_stw wp_sub wp_subi
  wp_xor
open VG.Proof.ChaCha20Poly1305.PPC64LE (wp_ld)
open VG.Proof.ChaCha20Poly1305.PPC64LE.Gather (wp_addSp)
open VG.Proof.Gather.PPC64LE (Eq2 TT rel_taint ct_of in_off)
open VG.Spec.Aes (bytesAt)
open VG.Proof.AesCcm (length_bytesAt)

/-- Two runs with the same public arguments: both from the public values of
the first. -/
theorem args_two {σ₁ σ₂ : State} (A₂ : Args (cxOf σ₂) (σ₂.gpr .r5) σ₂)
    (hq : onePub σ₁ σ₂) : Args (cxOf σ₁) (σ₁.gpr .r5) σ₂ := by
  obtain ⟨q3, q4, q5, q6, q7, q8, q9, q10, qsp, qa⟩ := hq
  obtain hcx : cxOf σ₂ = cxOf σ₁ := by
    simp only [cxOf, q3, q4, q6, q7, q8, q9, q10, qa 0 (by decide), qa 1 (by decide), qa 2 (by decide)]
  rw [hcx, ← q5] at A₂
  exact A₂

/-- `work` and the stack pointer. -/
theorem entryLd_wp {c : Cx} {N : Addr} {s : State} (Ar : Args c N s) :
    WP isa (.block [.addSp .r12 0, .load .d .r11 .r12 112]) s fun s' =>
      s'.gpr .r11 = c.W ∧ s'.gpr .r12 = s.sp ∧ s'.sp = s.sp := by
  refine wp_addSp (by decide) fun s₁ u₁ => ?_
  obtain r12₁ : s₁.gpr .r12 = s.sp := by rw [u₁.gpr, BitVec.add_zero]
  refine wp_ld (a := stackArgAddr s 2) (by decide) (by decide) (by rw [r12₁]; rfl)
    (by rw [u₁.rd, u₁.wr, stackArgAddr_succ]; exact in_off Ar.argsC (by omega_using []) (by decide))
    fun s₂ u₂ => WP.block_nil ⟨by rw [u₂.gpr, u₁.mem, ← Ar.w]; rfl, by rw [u₂.other _ (by decide), r12₁],
      by rw [u₂.sp, u₁.sp]⟩

/-- The entry in two runs. -/
theorem entry_rel {c : Cx} {N : Addr} {σ₁ σ₂ : State} (A₁ : Args c N σ₁) (A₂ : Args c N σ₂)
    (hsp : σ₁.sp = σ₂.sp) : RelCT isa (Eq2 σ₁ σ₂) (.block entry) TT := by
  have e : entry = [.addSp .r12 0, .load .d .r11 .r12 112] ++ entry.drop 2 := rfl
  rw [e]
  refine RelCT.block_append (rel_seqR (rel_taint [] hsp (by simp) (by taint_decide))
    (Runs.of_wp (entryLd_wp A₁)) (Runs.of_wp (entryLd_wp A₂)) fun τ₁ τ₂ ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ => ?_)
  refine rel_taint [.r11, .r12] (by rw [c₁, c₂, hsp]) (fun r hr => ?_) (by taint_decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [a₁, a₂]
  · rw [b₁, b₂, hsp]

/-- The tag's address, from its slot. -/
theorem ld18_wp {c : Cx} {s : State} (E : Env c s) (S : Slots c s.mem) :
    WP isa (.block [.load .d .r18 .r14 tagO]) s fun s' => s'.gpr .r18 = c.T ∧ Env c s' ∧ s'.sp = s.sp :=
  wp_ld (a := c.W + BitVec.ofNat 64 240) (by decide) (by decide) (by rw [E.r14]; rfl) (E.perm.wR (by decide))
    fun s₁ u₁ => WP.block_nil ⟨by rw [u₁.gpr, S.tag], E.of_pk (PK.ofUpd u₁), u₁.sp⟩

/-- `tagOut`'s arguments. -/
theorem tagOutBlk_wp {c : Cx} {s : State} (E : Env c s) (S : Slots c s.mem) :
    WP isa (.block [.load .d .r9 .r14 tagO, Impl.AesCbc.PPC64LE.mov .r3 .r14, Impl.AesCbc.PPC64LE.mov .r4 .r15]) s
      fun s' => s'.gpr .r9 = c.T ∧ s'.gpr .r3 = c.W ∧ s'.gpr .r4 = BitVec.ofNat 64 c.tl ∧ Env c s' ∧
        s'.sp = s.sp := by
  refine wp_ld (a := c.W + BitVec.ofNat 64 240) (by decide) (by decide) (by rw [E.r14]; rfl)
    (E.perm.wR (by decide)) fun s₁ u₁ => wp_mv fun s₂ u₂ => wp_mv fun s₃ u₃ => WP.block_nil ?_
  obtain pk₃ : PK s s₃ := (PK.ofUpd u₁).trans ((PK.ofUpd u₂).trans (PK.ofUpd u₃))
  exact ⟨by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, S.tag],
    by rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), E.r14],
    by rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), E.r15], E.of_pk pk₃, pk₃.sp⟩

/-- `vg_aes_ccm_seal` in two runs. -/
theorem seal_rel {c : Cx} {N : Addr} {σ₁ σ₂ : State} (A₁ : Args c N σ₁) (A₂ : Args c N σ₂) (hsp : σ₁.sp = σ₂.sp)
    (hT₁ : Covers [⟨c.T, c.tl⟩] σ₁.wr) (hT₂ : Covers [⟨c.T, c.tl⟩] σ₂.wr) :
    RelCT isa (Eq2 σ₁ σ₂) «seal» TT := by
  have L := A₁.lay
  unfold «seal»
  refine rel_seqR (entry_rel A₁ A₂ hsp) (Runs.of_wp (entry_wp A₁)) (Runs.of_wp (entry_wp A₂))
    fun s₁ t₁ En En' => ?_
  obtain h₁ : s₁.sp = t₁.sp := by rw [En.sp, En'.sp, hsp]
  refine rel_seqR (rel_env [.r5, .r6] En.env En'.env h₁ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [En.r5, En'.r5]
      · rw [En.r6, En'.r6]) ⟨_, by taint_decide⟩)
    (Runs.of_wp (ctrs_wp L En.env (A₁.nonce.of_eq En.rd En.wr) En.r5 En.r6))
    (Runs.of_wp (ctrs_wp L En'.env (A₂.nonce.of_eq En'.rd En'.wr) En'.r5 En'.r6))
    fun s₂ t₂ ⟨pk₂, f₂, c₂⟩ ⟨pk₂', f₂', c₂'⟩ => ?_
  obtain E₂ := En.env.of_pk pk₂
  obtain E₂' := En'.env.of_pk pk₂'
  obtain h₂ : s₂.sp = t₂.sp := by rw [pk₂.sp, pk₂'.sp, h₁]
  obtain hnl : ∀ m, (bytesAt m N c.nl).length = c.nl := fun m => length_bytesAt _ _ _
  refine rel_seqR (mac_rel L E₂ E₂' h₂ (.inl rfl) (En.slots.mut L (f₂.sub (c0_mut c)))
      (En'.slots.mut L (f₂'.sub (c0_mut c))))
    (Runs.of_wp (mac_wp L E₂ (En.slots.mut L (f₂.sub (c0_mut c))) (hnl _) c₂ (.inl rfl)))
    (Runs.of_wp (mac_wp L E₂' (En'.slots.mut L (f₂'.sub (c0_mut c))) (hnl _) c₂' (.inl rfl)))
    fun s₃ t₃ M M' => ?_
  obtain E₃ := E₂.of_pk M.pk
  obtain E₃' := E₂'.of_pk M'.pk
  obtain h₃ : s₃.sp = t₃.sp := by rw [M.pk.sp, M'.pk.sp, h₂]
  have fM := M.frame
  have fM' := M'.frame
  rw [macR_list] at fM fM'
  obtain c₃ := (Proof.Cmac.bytesAt_frame fM (w_keep L (by decide) (by decide)) (by decide)).trans c₂
  obtain c₃' := (Proof.Cmac.bytesAt_frame fM' (w_keep L (by decide) (by decide)) (by decide)).trans c₂'
  refine rel_seqR (tag_rel L E₃ E₃' h₃ (.inl rfl)) (Runs.of_wp (tag_wp L E₃ (hnl _) c₃ (.inl rfl)))
    (Runs.of_wp (tag_wp L E₃' (hnl _) c₃' (.inl rfl))) fun s₄ t₄ ⟨pk₄, _, f₄, _⟩ ⟨pk₄', _, f₄', _⟩ => ?_
  obtain E₄ := E₃.of_pk pk₄
  obtain E₄' := E₃'.of_pk pk₄'
  obtain h₄ : s₄.sp = t₄.sp := by rw [pk₄.sp, pk₄'.sp, h₃]
  have f₄l := f₄
  have f₄l' := f₄'
  rw [ctrR_list] at f₄l f₄l'
  obtain c₄ := (Proof.Cmac.bytesAt_frame f₄l (w_keep L (by decide) (by decide)) (by decide)).trans c₃
  obtain c₄' := (Proof.Cmac.bytesAt_frame f₄l' (w_keep L (by decide) (by decide)) (by decide)).trans c₃'
  refine rel_seqR (ctr_rel L E₄ E₄' h₄ (hnl _) (hnl _) c₄ c₄') (Runs.of_wp (ctr_wp L E₄ (hnl _) c₄))
    (Runs.of_wp (ctr_wp L E₄' (hnl _) c₄')) fun s₅ t₅ ⟨pk₅, f₅, _⟩ ⟨pk₅', f₅', _⟩ => ?_
  obtain E₅ := E₄.of_pk pk₅
  obtain E₅' := E₄'.of_pk pk₅'
  obtain h₅ : s₅.sp = t₅.sp := by rw [pk₅.sp, pk₅'.sp, h₄]
  obtain S₅ := En.slots.mut L ((((f₂.sub (c0_mut c)).trans (M.frame.sub (macR_mut (.inl rfl)))).trans
    (f₄.sub (ctrR_mut c (.inl rfl)))).trans (f₅.sub (crR_mut c)))
  obtain S₅' := En'.slots.mut L ((((f₂'.sub (c0_mut c)).trans (M'.frame.sub (macR_mut (.inl rfl)))).trans
    (f₄'.sub (ctrR_mut c (.inl rfl)))).trans (f₅'.sub (crR_mut c)))
  obtain wr₅ : s₅.wr = σ₁.wr := by rw [pk₅.wr, pk₄.wr, M.pk.wr, pk₂.wr, En.wr]
  obtain wr₅' : t₅.wr = σ₂.wr := by rw [pk₅'.wr, pk₄'.wr, M'.pk.wr, pk₂'.wr, En'.wr]
  refine rel_seqR ?_ (Runs.of_wp (tagOut_wp L E₅ S₅ (by rw [wr₅]; exact hT₁)))
    (Runs.of_wp (tagOut_wp L E₅' S₅' (by rw [wr₅']; exact hT₂))) fun s₆ t₆ ⟨pk₆, _⟩ ⟨pk₆', _⟩ => ?_
  · unfold tagOut
    refine rel_seqR (rel_env [] E₅ E₅' h₅ (by simp) ⟨_, by taint_decide⟩) (Runs.of_wp (tagOutBlk_wp E₅ S₅))
      (Runs.of_wp (tagOutBlk_wp E₅' S₅')) fun τ₁ τ₂ ⟨a₁, b₁, c₁', F₁, sp₁⟩ ⟨a₂, b₂, c₂', F₂, sp₂⟩ => ?_
    refine rel_env [.r3, .r4, .r9] F₁ F₂ (by rw [sp₁, sp₂, h₅]) (fun r hr => ?_) ⟨_, by taint_decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [b₁, b₂]
    · rw [c₁', c₂']
    · rw [a₁, a₂]
  · exact rel_env [] (E₅.of_pk pk₆) (E₅'.of_pk pk₆') (by rw [pk₆.sp, pk₆'.sp, h₅]) (by simp) ⟨_, by taint_decide⟩

/-- `vg_aes_ccm_open` in two runs. -/
theorem open_rel {c : Cx} {N : Addr} {σ₁ σ₂ : State} (A₁ : Args c N σ₁) (A₂ : Args c N σ₂) (hsp : σ₁.sp = σ₂.sp) :
    RelCT isa (Eq2 σ₁ σ₂) «open» TT := by
  have L := A₁.lay
  unfold «open»
  refine rel_seqR (entry_rel A₁ A₂ hsp) (Runs.of_wp (entry_wp A₁)) (Runs.of_wp (entry_wp A₂))
    fun s₁ t₁ En En' => ?_
  obtain h₁ : s₁.sp = t₁.sp := by rw [En.sp, En'.sp, hsp]
  refine rel_seqR (rel_env [.r5, .r6] En.env En'.env h₁ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [En.r5, En'.r5]
      · rw [En.r6, En'.r6]) ⟨_, by taint_decide⟩)
    (Runs.of_wp (ctrs_wp L En.env (A₁.nonce.of_eq En.rd En.wr) En.r5 En.r6))
    (Runs.of_wp (ctrs_wp L En'.env (A₂.nonce.of_eq En'.rd En'.wr) En'.r5 En'.r6))
    fun s₂ t₂ ⟨pk₂, f₂, c₂⟩ ⟨pk₂', f₂', c₂'⟩ => ?_
  obtain E₂ := En.env.of_pk pk₂
  obtain E₂' := En'.env.of_pk pk₂'
  obtain h₂ : s₂.sp = t₂.sp := by rw [pk₂.sp, pk₂'.sp, h₁]
  obtain hnl : ∀ m, (bytesAt m N c.nl).length = c.nl := fun m => length_bytesAt _ _ _
  refine rel_seqR (ctr_rel L E₂ E₂' h₂ (hnl _) (hnl _) c₂ c₂') (Runs.of_wp (ctr_wp L E₂ (hnl _) c₂))
    (Runs.of_wp (ctr_wp L E₂' (hnl _) c₂')) fun s₃ t₃ ⟨pk₃, f₃, _⟩ ⟨pk₃', f₃', _⟩ => ?_
  obtain E₃ := E₂.of_pk pk₃
  obtain E₃' := E₂'.of_pk pk₃'
  obtain h₃ : s₃.sp = t₃.sp := by rw [pk₃.sp, pk₃'.sp, h₂]
  obtain g₁₃ := (f₂.sub (c0_mut c)).trans (f₃.sub (crR_mut c))
  obtain g₁₃' := (f₂'.sub (c0_mut c)).trans (f₃'.sub (crR_mut c))
  obtain c₃ := (Proof.Cmac.bytesAt_frame f₃ (crR_disj L (.inl (by decide))) (by decide)).trans c₂
  obtain c₃' := (Proof.Cmac.bytesAt_frame f₃' (crR_disj L (.inl (by decide))) (by decide)).trans c₂'
  refine rel_seqR (mac_rel L E₃ E₃' h₃ (.inr rfl) (En.slots.mut L g₁₃) (En'.slots.mut L g₁₃'))
    (Runs.of_wp (mac_wp L E₃ (En.slots.mut L g₁₃) (hnl _) c₃ (.inr rfl)))
    (Runs.of_wp (mac_wp L E₃' (En'.slots.mut L g₁₃') (hnl _) c₃' (.inr rfl))) fun s₄ t₄ M M' => ?_
  obtain E₄ := E₃.of_pk M.pk
  obtain E₄' := E₃'.of_pk M'.pk
  obtain h₄ : s₄.sp = t₄.sp := by rw [M.pk.sp, M'.pk.sp, h₃]
  have fM := M.frame
  have fM' := M'.frame
  rw [macR_list] at fM fM'
  obtain c₄ := (Proof.Cmac.bytesAt_frame fM (w_keep L (by decide) (by decide)) (by decide)).trans c₃
  obtain c₄' := (Proof.Cmac.bytesAt_frame fM' (w_keep L (by decide) (by decide)) (by decide)).trans c₃'
  refine rel_seqR (tag_rel L E₄ E₄' h₄ (.inr rfl)) (Runs.of_wp (tag_wp L E₄ (hnl _) c₄ (.inr rfl)))
    (Runs.of_wp (tag_wp L E₄' (hnl _) c₄' (.inr rfl))) fun s₅ t₅ ⟨pk₅, _, f₅, _⟩ ⟨pk₅', _, f₅', _⟩ => ?_
  obtain E₅ := E₄.of_pk pk₅
  obtain E₅' := E₄'.of_pk pk₅'
  obtain h₅ : s₅.sp = t₅.sp := by rw [pk₅.sp, pk₅'.sp, h₄]
  obtain S₅ := En.slots.mut L ((g₁₃.trans (M.frame.sub (macR_mut (.inr rfl)))).trans (f₅.sub (ctrR_mut c (.inr rfl))))
  obtain S₅' := En'.slots.mut L ((g₁₃'.trans (M'.frame.sub (macR_mut (.inr rfl)))).trans
    (f₅'.sub (ctrR_mut c (.inr rfl))))
  refine rel_seqR (rel_env [] E₅ E₅' h₅ (by simp) ⟨_, by taint_decide⟩) (Runs.of_wp (ld18_wp E₅ S₅))
    (Runs.of_wp (ld18_wp E₅' S₅')) fun s₆ t₆ ⟨a₁, F₁, sp₁⟩ ⟨a₂, F₂, sp₂⟩ => ?_
  exact rel_env [.r18] F₁ F₂ (by rw [sp₁, sp₂, h₅]) (by simp [a₁, a₂]) ⟨_, by taint_decide⟩

theorem seal_ct : ConstantTime isa sealPPC64LE.pre sealPPC64LE.pub «seal» :=
  ct_of fun σ₁ σ₂ h₁ h₂ hq => by
    obtain B₁ := args_of_seal h₁
    obtain B₂ := args_of_seal h₂
    obtain A₂ := args_two B₂.1 hq
    obtain ⟨-, -, -, -, -, -, -, -, qsp, qa⟩ := hq
    exact seal_rel B₁.1 A₂ qsp B₁.2 (by
      simpa only [cxOf, qa 0 (by decide), qa 1 (by decide)] using B₂.2)

theorem open_ct : ConstantTime isa openPPC64LE.pre openPPC64LE.pub «open» :=
  ct_of fun _ _ h₁ h₂ hq => open_rel (args_of_open h₁) (args_two (args_of_open h₂) hq.1)
    hq.1.2.2.2.2.2.2.2.2.1

end VG.Proof.AesCcm.PPC64LE

end

end

/-!
# AES-CCM on PPC64LE: `Verified`

Untrusted: everything here is checked by Lean. Correctness and constant
time, states satisfying the preconditions, and the shared contracts of
`Spec/Ccm/Contract.lean` with the working space as a last argument
(`Proof/AesCcm/Scratch.lean`), with no stack: a call (`bl`) stores nothing
in memory, and each function saves the return address in the working
space. Then the code in a frame that allocates the working space
(`Verified.stackScratchArgs`): it is the third stack argument, after `tag`
and `tag_len`, so the frame of 576 bytes holds the frame's own header and
Parameter Save Area, a copy of those two, the address of the working space
and the working space.
-/

@[expose] public section

namespace VG.Proof.AesCcm.PPC64LE

open VG VG.PPC64LE VG.Impl.AesCcm.PPC64LE

/-! ## Correctness and constant time -/

theorem seal_correct (s : State) (hs : sealPPC64LE.pre s) :
    ∃ t s', Exec isa «seal» s t s' ∧ abiPreserved s s' ∧ sealPPC64LE.post s s' := by
  obtain ⟨t, s', he, ha, hp⟩ := seal_wp hs
  exact ⟨t, s', he, ha, hp⟩

theorem open_correct (s : State) (hs : openPPC64LE.pre s) :
    ∃ t s', Exec isa «open» s t s' ∧ abiPreserved s s' ∧ openPPC64LE.post s s' := by
  obtain ⟨t, s', he, ha, hp⟩ := open_wp hs
  exact ⟨t, s', he, ha, hp⟩

/-- A state satisfying the precondition of `vg_aes_ccm_seal`: a 7-byte nonce,
no associated data, no data, a 4-byte tag at `0x5000` and `work` at 0, the
three at `sp + 96`. -/
def sealSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 10 | .r5 => 0x2000 | .r6 => 7 | .r7 => 0x3000 | .r9 => 0x4000 | _ => 0
  lr := 0
  sp := 0x8000
  mem a := bif Nat.beq a.toNat 0x8061 then 0x50 else bif Nat.beq a.toNat 0x8068 then 4 else 0
  rd := [⟨0x1000, 240⟩, ⟨0x2000, 7⟩, ⟨0x3000, 0⟩, ⟨0x8060, 24⟩]
  wr := [⟨0x4000, 0⟩, ⟨0x5000, 4⟩, ⟨0, 448⟩]

/-- A state satisfying the precondition of `vg_aes_ccm_open`: as `sealSat`,
with the tag read only. -/
def openSat : State :=
  { sealSat with rd := [⟨0x1000, 240⟩, ⟨0x2000, 7⟩, ⟨0x3000, 0⟩, ⟨0x5000, 4⟩, ⟨0x8060, 24⟩],
                 wr := [⟨0x4000, 0⟩, ⟨0, 448⟩] }

/-! ## The shared contracts -/

theorem seal_verified :
    Verified PPC64LE.target «seal» (Proof.AesCcm.sealScratchContract PPC64LE.abi (n := 56)) :=
  Verified.of_correct seal_correct seal_ct
      { pre := by
          intro s h
          sig_pre [Proof.AesCcm.sealScratchContract, Proof.AesCcm.sealScratchSig, Spec.Ccm.sealPre,
            Proof.AesCcm.sealRoundsPost, sealPPC64LE, sealPre, oneLay, onePub, args, rounds, PPC64LE.abi, PPC64LE.argRegs,
            PPC64LE.stackArg, PPC64LE.stackArgAddr, List.getD, List.range, List.range.loop] at h
          sig_split h
          sig_reduce [Proof.AesCcm.sealScratchContract, Proof.AesCcm.sealScratchSig, Spec.Ccm.sealPre,
            Proof.AesCcm.sealRoundsPost, sealPPC64LE, sealPre, oneLay, onePub, args, rounds, PPC64LE.abi, PPC64LE.argRegs,
            PPC64LE.stackArg, PPC64LE.stackArgAddr, List.getD, List.range, List.range.loop]
          sig_and_intros
          sig_close
          all_goals first
            | with_reducible assumption
            | sig_disjoint_symm
            | omega
            | bv_omega_arith
        post := by
          sig_implies_post [Proof.AesCcm.sealScratchContract, Proof.AesCcm.sealScratchSig, Spec.Ccm.sealPre,
            Proof.AesCcm.sealRoundsPost, sealPPC64LE, sealPre, oneLay, onePub, args, rounds, PPC64LE.abi, PPC64LE.argRegs,
            PPC64LE.stackArg, PPC64LE.stackArgAddr, List.getD, List.range, List.range.loop]
        pub := by
          sig_implies_pub [Proof.AesCcm.sealScratchContract, Proof.AesCcm.sealScratchSig, Spec.Ccm.sealPre,
            Proof.AesCcm.sealRoundsPost, sealPPC64LE, sealPre, oneLay, onePub, args, rounds, PPC64LE.abi, PPC64LE.argRegs,
            PPC64LE.stackArg, PPC64LE.stackArgAddr, List.getD, List.range, List.range.loop]
        sat := by
          sig_implies_sat [Proof.AesCcm.sealScratchContract, Proof.AesCcm.sealScratchSig, Spec.Ccm.sealPre,
            Proof.AesCcm.sealRoundsPost, sealPPC64LE, sealPre, oneLay, onePub, args, rounds, PPC64LE.abi, PPC64LE.argRegs,
            PPC64LE.stackArg, PPC64LE.stackArgAddr, List.getD, List.range, List.range.loop]
            [sealSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using sealSat }

theorem open_verified :
    Verified PPC64LE.target «open» (Proof.AesCcm.openScratchContract PPC64LE.abi (n := 56)) :=
  Verified.of_correct open_correct open_ct
      { pre := by
          intro s h
          sig_pre [Proof.AesCcm.openScratchContract, Proof.AesCcm.openScratchSig, Spec.Ccm.openPre,
            Proof.AesCcm.openRoundsPost, Spec.Ccm.openLeak, openPPC64LE, openPre, oneLay, onePub, openRes, openLeak, args,
            rounds, PPC64LE.abi, PPC64LE.argRegs, PPC64LE.stackArg, PPC64LE.stackArgAddr, List.getD, List.range,
            List.range.loop] at h
          sig_split h
          sig_reduce [Proof.AesCcm.openScratchContract, Proof.AesCcm.openScratchSig, Spec.Ccm.openPre,
            Proof.AesCcm.openRoundsPost, Spec.Ccm.openLeak, openPPC64LE, openPre, oneLay, onePub, openRes, openLeak, args,
            rounds, PPC64LE.abi, PPC64LE.argRegs, PPC64LE.stackArg, PPC64LE.stackArgAddr, List.getD, List.range,
            List.range.loop]
          sig_and_intros
          sig_close
          all_goals first
            | with_reducible assumption
            | sig_disjoint_symm
            | omega
            | bv_omega_arith
        post := by
          sig_implies_post [Proof.AesCcm.openScratchContract, Proof.AesCcm.openScratchSig, Spec.Ccm.openPre,
            Proof.AesCcm.openRoundsPost, Spec.Ccm.openLeak, openPPC64LE, openPre, oneLay, onePub, openRes, openLeak, args,
            rounds, PPC64LE.abi, PPC64LE.argRegs, PPC64LE.stackArg, PPC64LE.stackArgAddr, List.getD, List.range,
            List.range.loop]
        pub := by
          sig_implies_pub [Proof.AesCcm.openScratchContract, Proof.AesCcm.openScratchSig, Spec.Ccm.openPre,
            Proof.AesCcm.openRoundsPost, Spec.Ccm.openLeak, openPPC64LE, openPre, oneLay, onePub, openRes, openLeak, args,
            rounds, PPC64LE.abi, PPC64LE.argRegs, PPC64LE.stackArg, PPC64LE.stackArgAddr, List.getD, List.range,
            List.range.loop]
        sat := by
          sig_implies_sat [Proof.AesCcm.openScratchContract, Proof.AesCcm.openScratchSig, Spec.Ccm.openPre,
            Proof.AesCcm.openRoundsPost, Spec.Ccm.openLeak, openPPC64LE, openPre, oneLay, onePub, openRes, openLeak, args,
            rounds, PPC64LE.abi, PPC64LE.argRegs, PPC64LE.stackArg, PPC64LE.stackArgAddr, List.getD, List.range,
            List.range.loop]
            [openSat, sealSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using openSat }

/-! ## The working space on the stack -/

/-- A state satisfying `vg_aes_ccm_seal`'s precondition, without the working
space: `tag` and `tag_len`, its two stack arguments. -/
def sealFrameSat : State :=
  { sealSat with rd := [⟨0x1000, 240⟩, ⟨0x2000, 7⟩, ⟨0x3000, 0⟩, ⟨0x8060, 16⟩],
                 wr := [⟨0x4000, 0⟩, ⟨0x5000, 4⟩] }

theorem sealFrameSat_pre : ∃ s, (Proof.AesCcm.sealRoundsContract PPC64LE.abi 576).pre s := by
  implies_sat [Proof.AesCcm.sealRoundsContract, Spec.Ccm.sealSig, Spec.Ccm.sealPre, Proof.AesCcm.sealRoundsPost,
    PPC64LE.abi, PPC64LE.argRegs, PPC64LE.stackArg, PPC64LE.stackArgAddr, List.getD, List.range,
    List.range.loop] [sealFrameSat, sealSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
    using sealFrameSat

theorem seal_framed :
    Verified PPC64LE.target (Impl.StackScratch.PPC64LE.withStackScratchArgs 576 2 «seal»)
      (Proof.AesCcm.sealRoundsContract PPC64LE.abi 576) :=
  Verified.stackScratchArgs (sig := Spec.Ccm.sealSig) (nm := "work") (e := .u64)
    (n := 56) (pre := Spec.Ccm.sealPre PPC64LE.abi.ptrBits)
    (post := Proof.AesCcm.sealRoundsPost PPC64LE.abi.ptrBits) (wa := true) (stack := 0) (bytes := 576) (m := 2)
    seal_verified (by decide) (by decide) (Proof.AesCcm.sealPre_local _) (Proof.AesCcm.sealPost_local _)
    (Proof.AesCcm.sealPostOut_local _)
    sealFrameSat_pre

/-- A state satisfying `vg_aes_ccm_open`'s precondition, without the working
space: `tag` and `tag_len`, its two stack arguments. -/
def openFrameSat : State :=
  { openSat with rd := [⟨0x1000, 240⟩, ⟨0x2000, 7⟩, ⟨0x3000, 0⟩, ⟨0x5000, 4⟩, ⟨0x8060, 16⟩],
                 wr := [⟨0x4000, 0⟩] }

theorem openFrameSat_pre : ∃ s, (Proof.AesCcm.openRoundsContract PPC64LE.abi 576).pre s := by
  implies_sat [Proof.AesCcm.openRoundsContract, Spec.Ccm.openSig, Spec.Ccm.openPre, Proof.AesCcm.openRoundsPost,
    Spec.Ccm.openLeak, PPC64LE.abi, PPC64LE.argRegs, PPC64LE.stackArg, PPC64LE.stackArgAddr,
    List.getD, List.range, List.range.loop] [openFrameSat, openSat, sealSat, stackArg, stackArgAddr,
    Mem.readW, Mem.read] using openFrameSat

theorem open_framed :
    Verified PPC64LE.target (Impl.StackScratch.PPC64LE.withStackScratchArgs 576 2 «open»)
      (Proof.AesCcm.openRoundsContract PPC64LE.abi 576) :=
  Verified.stackScratchArgs (sig := Spec.Ccm.openSig) (nm := "work") (e := .u64)
    (n := 56) (pre := Spec.Ccm.openPre PPC64LE.abi.ptrBits)
    (post := Proof.AesCcm.openRoundsPost PPC64LE.abi.ptrBits) (wa := true) (stack := 0) (bytes := 576) (m := 2)
    (leak := some (Spec.Ccm.openLeak PPC64LE.abi.ptrBits))
    open_verified (by decide) (by decide) (Proof.AesCcm.openPre_local _) (Proof.AesCcm.openPost_local _)
    (Proof.AesCcm.openPostOut_local _)
    openFrameSat_pre (hleak := Proof.AesCcm.openLeak_local _)

end VG.Proof.AesCcm.PPC64LE
