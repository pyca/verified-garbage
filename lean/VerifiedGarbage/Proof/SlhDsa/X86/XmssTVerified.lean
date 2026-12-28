module

import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.Mem
public import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Proof.SlhDsa.X86.XmssTHeights
public import VerifiedGarbage.Proof.SlhDsa.X86.XmssTDigits
public import VerifiedGarbage.Proof.SlhDsa.X86.TabWitness
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.XmssTHeights
meta import VerifiedGarbage.Proof.SlhDsa.X86.XmssTDigits
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.Copy
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA on x86 (32-bit), `xmssTree`: `Verified`

`xmssTree` (`Shake.xmssCode`) meets `xmssContract` with the stack
`max (stkW + 32) (stkL + 36)`, for SHAKE-128s, SHAKE-128f, SHAKE-256s and
SHA2-128s (`PS`) and any `wotsLeaves4` and `levels` verified against `wots4Contract` and
`levelsContract` with the stacks `stkW` and `stkL` (`xmss_verified`); it
writes `esp` only by frames and calls (`xmss_nosp`), and its frames and
calls use at most that stack (`xmss_stackUse`). The leaf's frame around the
body (`xmss_piece`, `Piece.leaf`) gives the postcondition (`post_of`); the
state `xsat` satisfies the precondition.

The body: the digits (`digits_piece`), the leaves (`leaves_piece`), the
heights (`heights_piece`) and the root copied to `oMsg` (`tail_piece`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.XmssT

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR LeafEnd LeafPost)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.SlhDsa (wotsAdrs treeAdrs)

/-! ## The digits -/

theorem digits_taint {p : Params} (hps : PS p) :
    (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.Xmss.digits (Impl.SlhDsa.X86.Shake.layout p)))
      (.block [] 1024)).isSome = true := by
  rcases hps.cases with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;>
    simp only [Impl.SlhDsa.X86.Shake.layout, h1, h2]
  exacts [digits_taint16, digits_taint16, digits_taint32]

theorem digits_lwp {p : Params} {stack : Nat} {s₀ : State} (he : Ent p stack s₀) :
    WP isa (.block (Impl.SlhDsa.X86.Xmss.digits (Impl.SlhDsa.X86.Shake.layout p))) (P0 s₀)
      (LInv p stack 0 0 s₀) := by
  have hc := Ctx.init (p := p) (stack := stack) s₀
  have hn32 := he.n32
  have hwS : (⟨(s₀.gpr .ebx).setWidth 64, 65536⟩ : Region) ∈ (P0 s₀).wr := by
    rw [hc.wr, he.R.wr_eq]; simp [scratchLen]
  refine digits_wp he.fit (Impl.SlhDsa.X86.Shake.layout p) hn32 hc.bx hwS fun s' hm hesi hg hrd hwr => ?_
  have eL : (Impl.SlhDsa.X86.Shake.layout p).n = p.n := rfl
  rw [eL] at hm
  have hf := digits_frame (P0 s₀).mem (scrA s₀) (n := p.n) hn32 (30 * p.n - dsum (P0 s₀).mem (scrA s₀) p.n)
  rw [← hm] at hf
  have hc' : Ctx p stack s₀ s' := hc.step (hg _ (by decide) (by decide) (by decide) (by decide))
    (hg _ (by decide) (by decide) (by decide) (by decide)) hrd hwr hf fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, by simp [W, changes], fun _ h => h⟩
  refine ⟨hc', by rw [hesi]; rfl, fun i hi => ?_, fun k hk => absurd hk (by omega_arith),
    fun hk => absurd hk (by omega_arith)⟩
  have e := digits_val he.ps (P0 s₀).mem (scrA s₀) i hi
  simp only [digitAt]
  rw [hm]
  refine e.trans ?_
  congr 2
  simp only [msgOf]
  refine Proof.MlKem.bytesAt_frame (pushed_frame (by decide) (by
    rw [Proof.MlKem.X86.saveRegs_len]; have := he.sp; have := he.st; omega_arith)) (fun r hr => ?_) (by omega_arith)
  simp only [List.mem_singleton] at hr; subst hr
  rw [Proof.MlKem.X86.saveRegs_len]
  exact ((he.stkS he.frameSub).sub_right (Offset.sub_base _ (by simp only [scratchLen]; rw [eMsg]; omega_arith))).symm

theorem digits_piece {p : Params} {stack : Nat} (hps : PS p) :
    Piece (Ent p stack) (xmssContract p stack).pub (fun s₀ s => s = P0 s₀) (LInv p stack 0 0)
      (.block (Impl.SlhDsa.X86.Xmss.digits (Impl.SlhDsa.X86.Shake.layout p))) :=
  pieceSse [.esp, .ebx] (fun s₀ s he e => by rw [e]; exact digits_lwp he)
    (fun s₀ s₀' s s' _ _ hp e e' r hr => by
      subst e e'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [Proof.MlKem.X86.P0_esp, Proof.MlKem.X86.P0_esp, E0, E0, hp.2.1]
      · rw [pushed_gpr _ _ (by decide), pushed_gpr _ _ (by decide), hp.1]) (digits_taint hps)

/-! ## The root to `oMsg` -/

/-- At the end of the body. -/
structure Fin (p : Params) (stack : Nat) (s₀ s : State) : Prop where
  ctx : Ctx p stack s₀ s
  root : bytesAt s.mem (at' (scrA s₀) Layout.oMsg) p.n =
    xmssNode p (skOf p s₀) 0 p.hp (pkOf p s₀) (treeAdrs (aOf p s₀))
  xsig : (arg s₀ 1).toNat < 2 ^ p.hp → bytesAt s.mem (sigA s₀) p.xmssSigLen =
    xmssSign p (msgOf p s₀) (skOf p s₀) (arg s₀ 1).toNat (pkOf p s₀) (treeAdrs (aOf p s₀))

section Copy
variable {S32 : BitVec 32} (hfit : S32.toNat + 65536 ≤ 2 ^ 32) {g : Reg → BitVec 32} {rd wr : List Region}
  {m₀ : Mem} (hbx : g .ebx = S32) (hw : (⟨S32.setWidth 64, 65536⟩ : Region) ∈ wr) {W : Nat} (hW : 4 * W ≤ 64)
include hfit hbx hw hW

/-- The words `b` to `b + c - 1` of the node at `oN` to `oMsg`. -/
theorem copy_wp : ∀ c b, b + c = W → ∀ {s : State} {is : List Instr} {Q : State → Prop},
    (∀ r, r ≠ .eax → s.gpr r = g r) → s.rd = rd → s.wr = wr →
    (∀ i < b, s.mem.readW (at' (S32.setWidth 64) (Layout.oMsg + 4 * i)) 32 =
      m₀.readW (at' (S32.setWidth 64) (Layout.oN + 4 * i)) 32) →
    Frame [⟨at' (S32.setWidth 64) Layout.oMsg, 4 * W⟩] m₀ s.mem →
    (∀ s', (∀ r, r ≠ .eax → s'.gpr r = g r) → s'.rd = rd → s'.wr = wr →
      (∀ i < W, s'.mem.readW (at' (S32.setWidth 64) (Layout.oMsg + 4 * i)) 32 =
        m₀.readW (at' (S32.setWidth 64) (Layout.oN + 4 * i)) 32) →
      Frame [⟨at' (S32.setWidth 64) Layout.oMsg, 4 * W⟩] m₀ s'.mem → WP isa (.block is) s' Q) →
    WP isa (.block ((List.range' b c).flatMap (fun i => [.mov .eax (.mem (Impl.SlhDsa.X86.at_ .ebx (Layout.oN + 4 * i))),
      .store (Impl.SlhDsa.X86.at_ .ebx (Layout.oMsg + 4 * i)) .eax]) ++ is)) s Q
  | 0, b, hbc, s, is, Q, hg, hrd, hwr, hz, hf, k => by
    obtain rfl : b = W := by omega_arith
    exact k s hg hrd hwr hz hf
  | c + 1, b, hbc, s, is, Q, hg, hrd, hwr, hz, hf, k => by
    simp only [List.range'_succ, List.flatMap_cons, List.append_assoc, List.cons_append]
    have hb : s.gpr .ebx = S32 := by rw [hg _ (by decide), hbx]
    have aN : addr S32 (Layout.oN + 4 * b) = at' (S32.setWidth 64) (Layout.oN + 4 * b) :=
      addr_scr hfit (by rw [eN]; omega_arith)
    have aM : addr S32 (Layout.oMsg + 4 * b) = at' (S32.setWidth 64) (Layout.oMsg + 4 * b) :=
      addr_scr hfit (by rw [eMsg]; omega_arith)
    simp only [Impl.SlhDsa.X86.at_]
    refine wp_ldm' hb aN (by rw [hrd, hwr]; exact in_scr' hw (by rw [eN]; omega_arith)) fun s₁ u₁ => ?_
    refine wp_stm (B := S32) (by rw [u₁.other _ (by decide), hb])
      (by rw [aM, u₁.wr, hwr]; exact in_scr hw (by rw [eMsg]; omega_arith)) fun s₂ u₂ => ?_
    have hv : s₁.gpr .eax = m₀.readW (at' (S32.setWidth 64) (Layout.oN + 4 * b)) 32 := by
      rw [u₁.gpr]
      refine hf.readW (r := ⟨at' (S32.setWidth 64) (Layout.oN + 4 * b), 4⟩) (Region.contains_self _ _)
        (fun r hr => ?_) (by decide)
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint _ (.inl (by rw [eN, eMsg]; omega_arith)) (by rw [eN]; omega_arith)
        (by rw [eMsg]; omega_arith)
    refine copy_wp c (b + 1) (by omega_arith) (fun r h => by rw [u₂.gpr, u₁.other _ h, hg r h])
      (by rw [u₂.rd, u₁.rd, hrd]) (by rw [u₂.wr, u₁.wr, hwr]) (fun i hi => ?_) ?_ k
    · rw [u₂.mem, aM, u₁.mem]
      by_cases e : i = b
      · subst e; rw [Mem.readW_writeW_self32, hv]
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by rw [eMsg]; omega_arith) (by rw [eMsg]; omega_arith)
          (by rw [eMsg]; omega_arith)) (by decide)]
        exact hz i (by omega_arith)
    · rw [u₂.mem, aM, u₁.mem]
      exact hf.writeW (List.mem_singleton_self _) _ (Offset.contains _ (by omega_arith) (by omega_arith)
        (by rw [eMsg]; omega_arith))

end Copy

/-- Bytes of words that agree. -/
theorem copy_bytes {m m' : Mem} {A B : Addr} {W : Nat}
    (h : ∀ w < W, m'.readW (A + BitVec.ofNat 64 (4 * w)) 32 = m.readW (B + BitVec.ofNat 64 (4 * w)) 32)
    {i : Nat} (hi : i < 4 * W) : m' (A + BitVec.ofNat 64 i) = m (B + BitVec.ofNat 64 i) := by
  have e₁ := Mem.readW_byte m' (A + BitVec.ofNat 64 (4 * (i / 4))) (i := i % 4) (Nat.mod_lt _ (by decide))
  have e₂ := Mem.readW_byte m (B + BitVec.ofNat 64 (4 * (i / 4))) (i := i % 4) (Nat.mod_lt _ (by decide))
  rw [h _ (by omega_arith)] at e₁
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 4 * (i / 4) + i % 4 = i by omega_arith] at e₁ e₂
  exact e₁.trans e₂.symm

theorem tail_wp {p : Params} {stack : Nat} {s₀ s : State} (he : Ent p stack s₀) (h : HP p stack s₀ s) :
    WP isa (.block (Impl.SlhDsa.X86.copyWords .ebx Layout.oMsg .ebx Layout.oN ((Impl.SlhDsa.X86.Shake.layout p).n / 4)))
      s (Fin p stack s₀) := by
  have hc := h.ctx
  have hn32 := he.n32
  have hn4 := he.ps.n4
  have eL : (Impl.SlhDsa.X86.Shake.layout p).n = p.n := rfl
  have hwS : (⟨(s₀.gpr .ebx).setWidth 64, 65536⟩ : Region) ∈ s.wr := by
    rw [hc.wr, he.R.wr_eq]; simp [scratchLen]
  have aAt : ∀ o, o < 65536 → addr (s.gpr .ebx) o = at' (scrA s₀) o := fun o ho => by
    rw [hc.bx]; exact addr_scr he.fit ho
  have e4 : 4 * (p.n / 4) = p.n := by omega_arith
  refine (Copy.copyWords_wp (D := at' (scrA s₀) Layout.oMsg) (S := at' (scrA s₀) Layout.oN) (by decide) (by decide)
    (fun j hj => by
      rw [aAt _ (by rw [eMsg]; rw [eL] at hj; omega_arith)]; simp only [at']; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat])
    (fun j hj => by
      rw [aAt _ (by rw [eN]; rw [eL] at hj; omega_arith)]; simp only [at']; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat])
    (in_scr hwS (by rw [eMsg, eL]; omega_arith)) (in_scr' hwS (by rw [eN, eL]; omega_arith))
    (Offset.disjoint _ (.inr (by rw [eN, eMsg, eL]; omega_arith)) (by rw [eMsg, eL]; omega_arith)
      (by rw [eN, eL]; omega_arith)) (by rw [eL]; omega_arith)).mono fun s' c => ?_
  have hf := c.frame
  rw [eL, e4] at hf
  refine ⟨hc.step (c.gpr _ (by decide)) (c.gpr _ (by decide)) c.rd c.wr hf fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨⟨at' (scrA s₀) Layout.oMsg, 64⟩, by simp [W, changes], Region.sub_prefix (by omega_arith)⟩, ?_,
    fun hi => ?_⟩
  · refine Eq.trans ?_ h.root
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.mp hi
    exact c.bytes i (by rw [eL]; omega_arith)
  · rw [Proof.MlKem.bytesAt_frame hf (fun r hr => ?_) (by have := he.ps.sigLe; omega_arith)]
    · exact h.xsig hi
    simp only [List.mem_singleton] at hr; subst hr
    exact (sig_scr he.R.out_scr (by rw [eMsg, eT]; omega_arith)).symm

theorem tail_taint {p : Params} (hps : PS p) :
    (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.copyWords .ebx Layout.oMsg .ebx Layout.oN
      ((Impl.SlhDsa.X86.Shake.layout p).n / 4))) (.block [] 1024)).isSome = true := by
  rcases hps.cases with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ <;>
    simp only [Impl.SlhDsa.X86.Shake.layout, h1] <;> taint_decide

/-! ## The body, and the leaf -/

section Whole
variable {p : Params} {stack stkW stkL : Nat} {t4name wn ln : String} {t4 : Prog isa}
  (hps : PS p)
  (hvW : Verified X86.target (wotsC p t4name t4) (wots4Contract p stkW)) (hspW : NoSp (wotsC p t4name t4))
  (hsuW : stackUse (wotsC p t4name t4) ≤ stkW) (hW : 32 + stkW ≤ stack)
  (hvL : Verified X86.target (levelsC p t4name t4) (levelsContract p stkL)) (hspL : NoSp (levelsC p t4name t4))
  (hsuL : stackUse (levelsC p t4name t4) ≤ stkL) (hL : 36 + stkL ≤ stack)

/-- The body of the leaf. -/
abbrev body (p : Params) (t4name wn ln : String) (t4 : Prog isa) : Prog isa :=
  .seq (.block (Impl.SlhDsa.X86.Xmss.digits (Impl.SlhDsa.X86.Shake.layout p)))
    (.seq (.loop (Impl.SlhDsa.X86.Xmss.leafBody (Impl.SlhDsa.X86.Shake.layout p) p.hp t4name wn t4) .ne)
      (.seq (Impl.SlhDsa.X86.Xmss.heights (Impl.SlhDsa.X86.Shake.layout p) p.hp t4name ln t4)
        (.block (Impl.SlhDsa.X86.copyWords .ebx Layout.oMsg .ebx Layout.oN ((Impl.SlhDsa.X86.Shake.layout p).n / 4)))))

theorem xmss_eq (p : Params) (t4name wn ln : String) (t4 : Prog isa) :
    Impl.SlhDsa.X86.Xmss.xmssTree (Impl.SlhDsa.X86.Shake.layout p) p.hp t4name wn ln t4 =
      Impl.MlKem.X86.leaf (body p t4name wn ln t4) := rfl

theorem Ctx.leafEnd {s₀ s : State} (hc : Ctx p stack s₀ s) : LeafEnd s₀ (W p stack s₀) s :=
  ⟨hc.fr, by rw [hc.sp, Proof.MlKem.X86.P0_esp], by rw [hc.rd, pushed_rd], by rw [hc.wr, Proof.MlKem.X86.P0_wr]⟩

include hps in
theorem tail_piece :
    Piece (Ent p stack) (xmssContract p stack).pub (HP p stack)
      (fun s₀ s => LeafEnd s₀ (W p stack s₀) s ∧ Fin p stack s₀ s)
      (.block (Impl.SlhDsa.X86.copyWords .ebx Layout.oMsg .ebx Layout.oN ((Impl.SlhDsa.X86.Shake.layout p).n / 4))) :=
  pieceSse [.esp, .ebx] (fun _ _ he h => (tail_wp he h).mono fun _ hf => ⟨hf.ctx.leafEnd, hf⟩)
    (fun _ _ _ _ _ _ hp h h' r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [h.ctx.sp, h'.ctx.sp, hp.2.1]
      · rw [h.ctx.bx, h'.ctx.bx, hp.1]) (tail_taint hps)

include hps hvW hspW hsuW hW hvL hspL hsuL hL

theorem xbody_piece :
    Piece (Ent p stack) (xmssContract p stack).pub (fun s₀ s => s = P0 s₀)
      (fun s₀ s => LeafEnd s₀ (W p stack s₀) s ∧ Fin p stack s₀ s) (body p t4name wn ln t4) :=
  Piece.seq (digits_piece hps) (Piece.seq (leaves_piece hvW hspW hsuW hW hps)
    (Piece.seq ((heights_piece hvL hspL hsuL hL hps).mono (fun _ _ _ h => Lv.of hps h) fun _ _ _ h => h)
      (tail_piece hps)))

end Whole

/-! ## `NoSp` and the stack -/

theorem nosp_digits (L : Layout) : NoSp (.block (Impl.SlhDsa.X86.Xmss.digits L)) := by
  intro i hi
  simp only [VG.instrs, Impl.SlhDsa.X86.Xmss.digits, Impl.SlhDsa.X86.Xmss.digitByte, List.mem_cons, List.mem_append,
    List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | ⟨b, -, hb⟩) | hi
  · rfl
  · rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem nosp_copy (w : Nat) :
    NoSp (.block (Impl.SlhDsa.X86.copyWords .ebx Layout.oMsg .ebx Layout.oN w)) := by
  intro i hi
  simp only [VG.instrs, Copy.copyWords_split, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hi
  rcases hi with ⟨b, -, rfl | rfl⟩ | ⟨b, -, rfl | rfl⟩ <;> rfl

theorem nosp_hb (p : Params) : NoSp (.block (hb1 p ++ hb2 p)) := by
  show ∀ i ∈ hb1 p ++ hb2 p, Taint.clobbers i .esp = false
  simp only [hb1, hb2, Copy.zeroWords_split, Impl.SlhDsa.X86.Tree.setParams, Impl.SlhDsa.X86.scr,
    List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
  repeat' (first | (intro _ h; exact absurd h List.not_mem_nil) | (intro _ _) | constructor)

theorem nosp_leafBody {p : Params} {t4name wn : String} {t4 : Prog isa} (h : NoSp (wotsC p t4name t4)) :
    NoSp (Impl.SlhDsa.X86.Xmss.leafBody (Impl.SlhDsa.X86.Shake.layout p) p.hp t4name wn t4) :=
  NoSp.seq (fun i hi => by
      simp only [VG.instrs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> rfl)
    (NoSp.seq (NoSp.callWith h) fun i hi => by
      simp only [VG.instrs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl)

theorem nosp_body {p : Params} {t4name wn ln : String} {t4 : Prog isa} (hW : NoSp (wotsC p t4name t4))
    (hL : NoSp (levelsC p t4name t4)) : NoSp (body p t4name wn ln t4) :=
  NoSp.seq (nosp_digits _) (NoSp.seq (NoSp.loop (nosp_leafBody hW))
    (NoSp.seq (by rw [hb_eq]; exact NoSp.seq (nosp_hb p) (NoSp.callWith hL)) (nosp_copy _)))

/-- `xmssTree` writes `esp` only by frames and calls. -/
theorem xmss_nosp {p : Params} {t4name wn ln : String} {t4 : Prog isa} (hW : NoSp (wotsC p t4name t4))
    (hL : NoSp (levelsC p t4name t4)) :
    NoSp (Impl.SlhDsa.X86.Xmss.xmssTree (Impl.SlhDsa.X86.Shake.layout p) p.hp t4name wn ln t4) := by
  rw [xmss_eq]; exact NoSp.leaf (nosp_body hW hL)

theorem fp_digits (L : Layout) : noFp (.block (Impl.SlhDsa.X86.Xmss.digits L)) = true := by
  refine noFp_of_instrs fun i hi => ?_
  simp only [VG.instrs, Impl.SlhDsa.X86.Xmss.digits, Impl.SlhDsa.X86.Xmss.digitByte, List.mem_cons, List.mem_append,
    List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | ⟨b, -, hb⟩) | hi
  · rfl
  · rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem fp_copy (w : Nat) :
    noFp (.block (Impl.SlhDsa.X86.copyWords .ebx Layout.oMsg .ebx Layout.oN w)) = true := by
  refine noFp_of_instrs fun i hi => ?_
  simp only [VG.instrs, Copy.copyWords_split, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hi
  rcases hi with ⟨b, -, rfl | rfl⟩ | ⟨b, -, rfl | rfl⟩ <;> rfl

theorem fp_hb (p : Params) : noFp (.block (hb1 p ++ hb2 p)) = true := by
  refine noFp_of_instrs ?_
  show ∀ i ∈ hb1 p ++ hb2 p, Taint.clobbers i .ebp = false
  simp only [hb1, hb2, Copy.zeroWords_split, Impl.SlhDsa.X86.Tree.setParams, Impl.SlhDsa.X86.scr,
    List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
  repeat' (first | (intro _ h; exact absurd h List.not_mem_nil) | (intro _ _) | constructor)

theorem fp_leafBody {p : Params} {t4name wn : String} {t4 : Prog isa} (h : noFp (wotsC p t4name t4) = true) :
    noFp (Impl.SlhDsa.X86.Xmss.leafBody (Impl.SlhDsa.X86.Shake.layout p) p.hp t4name wn t4) = true :=
  noFp_seq (noFp_of_instrs fun i hi => by
      simp only [VG.instrs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> rfl)
    (noFp_seq (Fp.callWith h) <| noFp_of_instrs fun i hi => by
      simp only [VG.instrs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl)

theorem fp_body {p : Params} {t4name wn ln : String} {t4 : Prog isa} (hW : noFp (wotsC p t4name t4) = true)
    (hL : noFp (levelsC p t4name t4) = true) : noFp (body p t4name wn ln t4) = true :=
  noFp_seq (fp_digits _) (noFp_seq (noFp_loop (fp_leafBody hW))
    (noFp_seq (by rw [hb_eq]; exact noFp_seq (fp_hb p) (Fp.callWith hL)) (fp_copy _)))

/-- `xmssTree` writes `ebp` only if its callees do. -/
theorem xmss_fp {p : Params} {t4name wn ln : String} {t4 : Prog isa} (hW : noFp (wotsC p t4name t4) = true)
    (hL : noFp (levelsC p t4name t4) = true) :
    noFp (Impl.SlhDsa.X86.Xmss.xmssTree (Impl.SlhDsa.X86.Shake.layout p) p.hp t4name wn ln t4) = true := by
  rw [xmss_eq]; exact Fp.leaf (fp_body hW hL)

/-- The stack `xmssTree`'s frames and calls use. -/
theorem xmss_stackUse {p : Params} {t4name wn ln : String} {t4 : Prog isa} {stkW stkL : Nat}
    (hW : stackUse (wotsC p t4name t4) ≤ stkW) (hL : stackUse (levelsC p t4name t4) ≤ stkL) :
    stackUse (Impl.SlhDsa.X86.Xmss.xmssTree (Impl.SlhDsa.X86.Shake.layout p) p.hp t4name wn ln t4) ≤
      max (stkW + 32) (stkL + 36) := by
  have hW' : stackUse (Impl.SlhDsa.X86.Wots.wotsLeaves4 (Impl.SlhDsa.X86.Shake.layout p) t4name t4) ≤ stkW := hW
  have hL' : stackUse (Impl.SlhDsa.X86.Tree.levels (Impl.SlhDsa.X86.Shake.layout p) t4name t4) ≤ stkL := hL
  rw [xmss_eq, Impl.MlKem.X86.leaf, body, Impl.SlhDsa.X86.Xmss.leafBody, hb_eq]
  simp only [Impl.MlKem.X86.callWith, Impl.MlKem.X86.saveRegs, stackUse, frameBytes, List.length_cons,
    List.length_nil, ← Nat.le_sub_iff_add_le (show 16 ≤ max (stkW + 32) (stkL + 36) by omega_arith), Nat.max_le,
    Nat.zero_le, and_true, true_and]
  constructor <;> omega_arith

/-! ## The leaf, and the postcondition -/

/-- The regions the body changes are apart from the leaf's frame and the
return address. -/
theorem w_apart {p : Params} {stack : Nat} {s₀ : State} (he : Ent p stack s₀) :
    ∀ r ∈ W p stack s₀, (frameR s₀).Disjoint r ∧ (Proof.MlKem.X86.retR s₀).Disjoint r := by
  have hsp := he.sp
  have hst := he.st
  have hE := (s₀.gpr .esp).isLt
  have hret : (Proof.MlKem.X86.retR s₀).Disjoint (below (s₀.gpr .esp) stack) := by
    show Region.Disjoint ⟨(s₀.gpr .esp).setWidth 64, 4⟩ ⟨(s₀.gpr .esp - BitVec.ofNat 32 stack).setWidth 64, stack⟩
    rw [Taint.sub_setWidth hsp]
    exact Offset.base_disjoint_below _ (by omega_arith)
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · have hs : Region.Sub r ⟨scrA s₀, scratchLen⟩ := fun x h =>
      Region.sub_prefix (base := scrA s₀) (by rw [eT]; decide) x (changes_low he.n32 _ r hr x h)
    exact ⟨(he.stkS he.frameSub).sub_right hs, he.R.ret_scr.sub_right hs⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨he.stkO he.frameSub, he.R.ret_out⟩
    · refine ⟨?_, hret.sub_right he.wstkSub⟩
      show Region.Disjoint ⟨(s₀.gpr .esp - BitVec.ofNat 32 16).setWidth 64, 16⟩
        ⟨(s₀.gpr .esp - 16 - BitVec.ofNat 32 (stack - 16)).setWidth 64, stack - 16⟩
      rw [sub16]
      exact bdisj (by omega_arith) (by omega_arith) (.inr (by omega_arith)) (by omega_arith) (by omega_arith)

/-- The postcondition, from the end of the body. -/
theorem post_of {p : Params} {stack : Nat} {s₀ s' : State} (he : Ent p stack s₀)
    (h : LeafPost (Fin p stack s₀) s₀ s') : abiPreserved s₀ s' ∧ (xmssContract p stack).post s₀ s' := by
  obtain ⟨abi, -, -, s, hf, fl, -⟩ := h
  refine ⟨abi, fun pk a sk hE hSk => ?_⟩
  obtain ⟨e₁, e₂⟩ := env_unique hE
  have e₃ : sk = skOf p s₀ := hSk.symm
  change pk = pkOf p s₀ at e₁
  change a = aOf p s₀ at e₂
  subst e₁ e₂ e₃
  have hfS : (frameR s₀).Disjoint ⟨scrA s₀, scratchLen⟩ := he.stkS he.frameSub
  have hfO : (frameR s₀).Disjoint ⟨sigA s₀, p.xmssSigLen⟩ := he.stkO he.frameSub
  refine ⟨?_, ?_, fun hi => ?_, ?_⟩
  · refine env_keep he.n32 (hf.ctx.env he) (rs := [frameR s₀]) (fl.mono fun r hr => List.mem_append_right _ hr)
      fun r hr => ?_
    simp only [List.mem_singleton] at hr; subst hr
    exact hfS.symm.sub_left (Region.sub_prefix (by rw [eT]; decide))
  · rw [Proof.MlKem.bytesAt_frame fl (fun r hr => ?_) (by have := he.n32; omega_arith)]
    · exact hf.root
    simp only [List.mem_singleton] at hr; subst hr
    exact (hfS.sub_right (Offset.sub_base _ (by have := he.n32; simp only [scratchLen]; rw [eMsg]; omega_arith))).symm
  · rw [Proof.MlKem.bytesAt_frame fl (fun r hr => ?_) (by have := he.ps.sigLe; omega_arith)]
    · exact hf.xsig hi
    simp only [List.mem_singleton] at hr; subst hr
    exact hfO.symm
  · refine (hf.ctx.frame0 he).trans (fl.mono (fun r hr => by simp at hr; subst hr; simp)) |>.sub fun r hr => ?_
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨_, by simp, fun _ h => h⟩
      · exact ⟨_, by simp, he.wstkSub⟩
      · exact ⟨_, by simp, he.frameSub⟩

/-! ## The whole function -/

section Whole
variable {p : Params} {stack stkW stkL : Nat} {t4name wn ln : String} {t4 : Prog isa}
  (hps : PS p)
  (hvW : Verified X86.target (wotsC p t4name t4) (wots4Contract p stkW)) (hspW : NoSp (wotsC p t4name t4))
  (hsuW : stackUse (wotsC p t4name t4) ≤ stkW) (hW : 32 + stkW ≤ stack)
  (hvL : Verified X86.target (levelsC p t4name t4) (levelsContract p stkL)) (hspL : NoSp (levelsC p t4name t4))
  (hsuL : stackUse (levelsC p t4name t4) ≤ stkL) (hL : 36 + stkL ≤ stack)
include hps hvW hspW hsuW hW hvL hspL hsuL hL

theorem xmss_piece (hfpW : noFp (wotsC p t4name t4) = true) (hfpL : noFp (levelsC p t4name t4) = true) :
    Piece (Ent p stack) (xmssContract p stack).pub (fun s₀ s => s = s₀)
      (fun s₀ s' => abiPreserved s₀ s' ∧ (xmssContract p stack).post s₀ s')
      (Impl.SlhDsa.X86.Xmss.xmssTree (Impl.SlhDsa.X86.Shake.layout p) p.hp t4name wn ln t4) := by
  rw [xmss_eq]
  exact (Piece.leaf (W p stack) (nosp_body hspW hspL) (fp_body hfpW hfpL)
    (fun s₀ he => by
      show 16 ≤ (s₀.gpr .esp).toNat ∧ (s₀.gpr .esp).toNat + 4 ≤ 2 ^ 32
      have := he.sp; have := he.st; have := he.sp'; omega_arith)
    (fun s₀ he => w_apart he) (fun s₀ s₀' _ _ hp => hp.2.1)
    (xbody_piece hps hvW hspW hsuW hW hvL hspL hsuL hL)).mono (fun _ _ _ h => h) fun s₀ s' he h => post_of he h

end Whole

/-! ## A state satisfying the precondition -/

/-- The witness's memory: zero but for the first argument, `0x20000`. -/
def xmem : Mem := fun a => bif Nat.beq a.toNat 0x80000006 then 0x02 else 0

theorem xarg0 : (withTab (BitVec.ofNat 64 0x10000) xmem).readW (BitVec.setWidth 64 ((0x80000000 : BitVec 32) + BitVec.ofNat 32 (4 + 4 * 0))) 32 = 0x20000 := by
  decide
theorem xarg1 : (withTab (BitVec.ofNat 64 0x10000) xmem).readW (BitVec.setWidth 64 ((0x80000000 : BitVec 32) + BitVec.ofNat 32 (4 + 4 * 1))) 32 = 0 := by
  decide
theorem xaddr0 : BitVec.setWidth 64 ((0x80000000 : BitVec 32) + BitVec.ofNat 32 (4 + 4 * 0)) = 0x80000004 := by
  decide

/-- `xmssTree(0x20000, 0)` with `scratch` at `0x10000` and `esp` at `2^31`, and the table of `thash4`
over `xmem`. -/
def xsat (p : Params) : State where
  gpr r := match r with
    | .esp => 0x80000000 | .ebx => 0x10000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := withTab (BitVec.ofNat 64 0x10000) xmem
  rd := [⟨0x80000004, 8⟩]
  wr := [⟨0x10000, 65536⟩, ⟨0x20000, p.xmssSigLen⟩]

theorem xsat_zero (p : Params) {o l : Nat} (h₀ : 1632 ≤ o) (h : o + l ≤ 65536) :
    bytesAt (xsat p).mem (at' (BitVec.ofNat 64 0x10000) o) l = List.replicate l 0 :=
  (bytesAt_withTab _ xmem (.inr h₀) (by omega_arith)).trans <| Proof.MlKem.bytesAt_eq (by simp) fun i hi => by
    rw [List.getElem_replicate]
    show (bif Nat.beq _ 0x80000006 then 0x02 else 0 : Byte) = 0
    rw [show (BitVec.ofNat 64 0x10000 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = 0x10000 + o + i by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat]; omega_arith]
    rw [show Nat.beq (0x10000 + o + i) 0x80000006 = false from
      Bool.eq_false_iff.mpr fun e => by have := Nat.eq_of_beq_eq_true e; omega_arith]
    rfl

set_option linter.unusedSimpArgs false in
theorem xsat_pre {p : Params} (hps : PS p) {stack : Nat} (hs : stack ≤ 2 ^ 30) :
    (xmssContract p stack).pre (xsat p) := by
  obtain a0 : arg (xsat p) 0 = 0x20000 := xarg0
  obtain a1 : arg (xsat p) 1 = 0 := xarg1
  obtain e0 : argAddr (xsat p) 0 = 0x80000004 := xaddr0
  obtain esp : (xsat p).gpr .esp = 0x80000000 := rfl
  obtain ebx : (xsat p).gpr .ebx = 0x10000 := rfl
  have hsl := hps.sigLe
  have hS : (BitVec.setWidth 64 (0x10000 : BitVec 32)) = BitVec.ofNat 64 0x10000 := by decide
  have hG : (BitVec.setWidth 64 (0x20000 : BitVec 32)) = BitVec.ofNat 64 0x20000 := by decide
  have hB : ((0x80000000 : BitVec 32) - BitVec.ofNat 32 stack).setWidth 64 = BitVec.ofNat 64 (0x80000000 - stack) := by
    rw [Taint.sub_setWidth (by rw [show (0x80000000 : BitVec 32).toNat = 0x80000000 from rfl]; omega_arith)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (BitVec.setWidth 64 (0x80000000 : BitVec 32)).toNat = 0x80000000 from rfl]
    omega_arith
  have dj : ∀ {a b la lb : Nat}, a + la ≤ b → b + lb < 2 ^ 64 →
      Region.Disjoint ⟨BitVec.ofNat 64 a, la⟩ ⟨BitVec.ofNat 64 b, lb⟩ := fun {a b la lb} h₁ h₂ =>
    Offset.disjoint_of_le (by
        show (BitVec.ofNat 64 a).toNat + la ≤ (BitVec.ofNat 64 b).toNat
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega_arith)
      (by show (BitVec.ofNat 64 b).toNat + lb ≤ 2 ^ 64; rw [BitVec.toNat_ofNat]; omega_arith)
  have tn : ∀ a : Nat, a < 2 ^ 64 → (BitVec.ofNat 64 a).toNat = a := fun a h => by rw [BitVec.toNat_ofNat]; omega_arith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    ?_, ?_, ?_, ?_, fun _ h => absurd h List.not_mem_nil, ?_, ?_, fun _ h => absurd h List.not_mem_nil, ?_⟩,
    ⟨List.replicate p.n 0, List.replicate 16 0, ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩,
    by rw [a1]; decide⟩
  all_goals simp only [scrR, scrA, argsR, Proof.SlhDsa.X86.retR, sigA, below, a0, e0, esp, ebx, hS, hG, hB, scratchLen]
  · rfl
  · rfl
  · rw [show (2147483648 : BitVec 32).toNat = 2147483648 from rfl]; omega_arith
  · decide
  · decide
  · rw [tn _ (by decide)]; omega_arith
  · exact (dj (a := 0x10000) (b := 0x20000) (by rw [eT]; decide) (by omega_arith)).symm
  · exact (dj (a := 0x10000) (b := 0x80000004) (by decide) (by decide)).symm
  · exact (dj (a := 0x20000) (b := 0x80000004) (by omega_arith) (by decide)).symm
  · rw [show BitVec.setWidth 64 (2147483648 : BitVec 32) = BitVec.ofNat 64 2147483648 by decide]
    exact (dj (a := 0x10000) (b := 0x80000000) (by decide) (by decide)).symm
  · rw [show BitVec.setWidth 64 (2147483648 : BitVec 32) = BitVec.ofNat 64 2147483648 by decide]
    exact (dj (a := 0x20000) (b := 0x80000000) (by omega_arith) (by decide)).symm
  · exact (dj (a := 0x10000) (b := 0x80000000 - stack) (by omega_arith) (by omega_arith)).symm
  · exact (dj (a := 0x20000) (b := 0x80000000 - stack) (by omega_arith) (by omega_arith)).symm
  · exact dj (a := 0x80000000 - stack) (b := 0x80000004) (by omega_arith) (by decide)
  · exact withTab_tab hps.fam _ _
  · have := hps.n32
    exact xsat_zero p (o := Layout.laneA k) (l := p.n) (by rw [eLA]; omega_arith) (by rw [eLA]; omega_arith)
  · have := hps.n32
    exact xsat_zero p (o := Layout.laneB k) (l := p.n) (by rw [eLB]; omega_arith) (by rw [eLB]; omega_arith)
  · have := hps.n32
    exact xsat_zero p (o := Layout.laneA k + p.n) (l := 16) (by rw [eLA]; omega_arith) (by rw [eLA]; omega_arith)
  · have := hps.n32
    exact xsat_zero p (o := Layout.laneB k + p.n) (l := 16) (by rw [eLB]; omega_arith) (by rw [eLB]; omega_arith)

/-! ## `Verified` -/

section Final
variable {p : Params} (hps : PS p) (f : Impl.SlhDsa.X86.Shake.Fns)
  {stkW stkL : Nat}

include hps in
/-- `xmssTree` of SHAKE-128s, SHAKE-128f, SHAKE-256s or SHA2-128s meets `xmssContract`
with the stack `max (stkW + 32) (stkL + 36)`, for any `wotsLeaves4` and
`levels` (over `f`'s `thash4`) verified against `wots4Contract` and
`levelsContract` with the stacks `stkW` and `stkL`. -/
theorem xmss_verified
    (hvW : Verified X86.target (Impl.SlhDsa.X86.Wots.wotsLeaves4 (Impl.SlhDsa.X86.Shake.layout p) f.t4name f.t4)
      (wots4Contract p stkW))
    (hspW : NoSp (Impl.SlhDsa.X86.Wots.wotsLeaves4 (Impl.SlhDsa.X86.Shake.layout p) f.t4name f.t4))
    (hsuW : stackUse (Impl.SlhDsa.X86.Wots.wotsLeaves4 (Impl.SlhDsa.X86.Shake.layout p) f.t4name f.t4) ≤ stkW)
    (hvL : Verified X86.target (Impl.SlhDsa.X86.Shake.levelsCode p f) (levelsContract p stkL))
    (hspL : NoSp (Impl.SlhDsa.X86.Shake.levelsCode p f))
    (hsuL : stackUse (Impl.SlhDsa.X86.Shake.levelsCode p f) ≤ stkL)
    (hfpW : noFp (Impl.SlhDsa.X86.Wots.wotsLeaves4 (Impl.SlhDsa.X86.Shake.layout p) f.t4name f.t4) = true)
    (hfpL : noFp (Impl.SlhDsa.X86.Shake.levelsCode p f) = true)
    (hW20 : stkW ≤ 2 ^ 20) (hL20 : stkL ≤ 2 ^ 20) :
    Verified X86.target (Impl.SlhDsa.X86.Shake.xmssCode p f) (xmssContract p (max (stkW + 32) (stkL + 36))) :=
  Piece.verified ((xmss_piece hps hvW hspW hsuW (by omega_arith) hvL hspL hsuL (by omega_arith) hfpW hfpL).pre_mono
    (fun _ h => Ent.of hps (by omega_arith) h) fun _ _ _ _ h => h)
    ⟨xsat p, xsat_pre hps (by omega_arith)⟩

/-- `xmssTree` writes `esp` only by frames and calls. -/
theorem xmssCode_nosp
    (hspW : NoSp (Impl.SlhDsa.X86.Wots.wotsLeaves4 (Impl.SlhDsa.X86.Shake.layout p) f.t4name f.t4))
    (hspL : NoSp (Impl.SlhDsa.X86.Shake.levelsCode p f)) : NoSp (Impl.SlhDsa.X86.Shake.xmssCode p f) :=
  xmss_nosp hspW hspL

/-- `xmssTree` writes `ebp` only if its callees do. -/
theorem xmssCode_fp
    (hspW : noFp (Impl.SlhDsa.X86.Wots.wotsLeaves4 (Impl.SlhDsa.X86.Shake.layout p) f.t4name f.t4) = true)
    (hspL : noFp (Impl.SlhDsa.X86.Shake.levelsCode p f) = true) : noFp (Impl.SlhDsa.X86.Shake.xmssCode p f) = true :=
  xmss_fp hspW hspL

/-- The stack `xmssTree`'s frames and calls use. -/
theorem xmssCode_stackUse
    (hsuW : stackUse (Impl.SlhDsa.X86.Wots.wotsLeaves4 (Impl.SlhDsa.X86.Shake.layout p) f.t4name f.t4) ≤ stkW)
    (hsuL : stackUse (Impl.SlhDsa.X86.Shake.levelsCode p f) ≤ stkL) :
    stackUse (Impl.SlhDsa.X86.Shake.xmssCode p f) ≤ max (stkW + 32) (stkL + 36) :=
  xmss_stackUse hsuW hsuL

end Final

end VG.Proof.SlhDsa.X86.XmssT
