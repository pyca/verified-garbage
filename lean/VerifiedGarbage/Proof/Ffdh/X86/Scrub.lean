module

public import VerifiedGarbage.Proof.Framework.X86.StackRoom
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.Ffdh.Local
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Impl.Ffdh.X86.Cached
public import VerifiedGarbage.Impl.Ffdh.X86.Candidate
public import VerifiedGarbage.Impl.Ffdh.X86.Derive
public import VerifiedGarbage.Impl.Ffdh.X86.Domain
public import VerifiedGarbage.Impl.Ffdh.X86.Fn
public import VerifiedGarbage.Impl.Ffdh.X86.ParamSearch
public import VerifiedGarbage.Impl.Ffdh.X86.VettedValidation
public import VerifiedGarbage.Proof.Bignum.X86.CrtRt.Ctx
public import VerifiedGarbage.Proof.Bignum.X86.CrtRt.TimeWindow
public import VerifiedGarbage.Proof.Bignum.X86.CrtValue
public import VerifiedGarbage.Proof.Ffdh.ParameterPublic
public import VerifiedGarbage.Proof.Ffdh.X86.Cached.PreVerified
public import VerifiedGarbage.Proof.Ffdh.X86.Cached.Search.Verified
public import VerifiedGarbage.Proof.Ffdh.X86.CheckPrivate
public import VerifiedGarbage.Proof.Ffdh.X86.DeriveVerified
public import VerifiedGarbage.Proof.Ffdh.X86.Entry
public import VerifiedGarbage.Proof.Ffdh.X86.EntryCT
public import VerifiedGarbage.Proof.Ffdh.X86.KeyInit
public import VerifiedGarbage.Proof.Ffdh.X86.Ops
public import VerifiedGarbage.Proof.Ffdh.X86.PSearch.Verified
public import VerifiedGarbage.Proof.Ffdh.X86.ParamInit
public import VerifiedGarbage.Proof.Ffdh.X86.Stages
public import VerifiedGarbage.Proof.Ffdh.X86.VettedValidation.Verified
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.RelCTChain
public import VerifiedGarbage.Proof.Framework.X86.AllocFrame
public import VerifiedGarbage.Proof.Framework.X86.Call
public import VerifiedGarbage.Proof.Framework.X86.Scrub
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Proof.Framework.X86.Spill
public import VerifiedGarbage.Proof.Mont.X86.StaticSquare.Shape
public import VerifiedGarbage.Proof.Weierstrass.PointContract
public import VerifiedGarbage.Spec.Ffdh.CachedKeyGenerationContract
public import VerifiedGarbage.Spec.Ffdh.Contract
public import VerifiedGarbage.Spec.Ffdh.DerivePublicContract
public import VerifiedGarbage.TCB.Artifact
public import VerifiedGarbage.TCB.X86.Isa
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Bignum.X86.CrtRt.Export
import VerifiedGarbage.Proof.Bignum.X86.CrtRt.Import
import VerifiedGarbage.Proof.Bignum.X86.CrtRt.Stage
import VerifiedGarbage.Proof.Ffdh.Domain
import VerifiedGarbage.Proof.Ffdh.X86.CheckPrivateCT
import VerifiedGarbage.Proof.Ffdh.X86.CheckPublicCT
import VerifiedGarbage.Proof.Ffdh.X86.Checks
import VerifiedGarbage.Proof.Ffdh.X86.StagesCT
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Mont.X86.Sse2.Shape
import VerifiedGarbage.Proof.Rsa.BytesFrame
import VerifiedGarbage.Proof.Rsa.X86.RtShape
import VerifiedGarbage.Proof.Rsa.X86.StackTactic
meta import VerifiedGarbage.Impl.Ffdh.X86.Fn
meta import VerifiedGarbage.Proof.Bignum.Octets
meta import VerifiedGarbage.Proof.Bignum.X86.CrtRt.Ctx
meta import VerifiedGarbage.Proof.Bignum.X86.CrtRt.Export
meta import VerifiedGarbage.Proof.Bignum.X86.CrtRt.Import
meta import VerifiedGarbage.Proof.Bignum.X86.CrtRt.Stage
meta import VerifiedGarbage.Proof.Ffdh.Domain
meta import VerifiedGarbage.Proof.Ffdh.X86.Cached.PreVerified
meta import VerifiedGarbage.Proof.Ffdh.X86.Cached.Search.Verified
meta import VerifiedGarbage.Proof.Ffdh.X86.CheckPrivate
meta import VerifiedGarbage.Proof.Ffdh.X86.CheckPrivateCT
meta import VerifiedGarbage.Proof.Ffdh.X86.Checks
meta import VerifiedGarbage.Proof.Ffdh.X86.DeriveVerified
meta import VerifiedGarbage.Proof.Ffdh.X86.Entry
meta import VerifiedGarbage.Proof.Ffdh.X86.KeyInit
meta import VerifiedGarbage.Proof.Ffdh.X86.Ops
meta import VerifiedGarbage.Proof.Ffdh.X86.PSearch.Verified
meta import VerifiedGarbage.Proof.Ffdh.X86.ParamInit
meta import VerifiedGarbage.Proof.Ffdh.X86.Stages
meta import VerifiedGarbage.Proof.Ffdh.X86.StagesCT
meta import VerifiedGarbage.Proof.Ffdh.X86.VettedValidation.Verified
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.CallLay
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.RelCTChain
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Scrub
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Proof.Mont.X86.StaticSquare.Shape
meta import VerifiedGarbage.Proof.Rsa.BytesFrame
meta import VerifiedGarbage.Proof.Rsa.X86.StackTactic

/-! ### `Ffdh.X86.ExchangeCT`, which only this module used -/

section

/-! ### `Ffdh.X86.ExchangeTop`, which only this module used -/

section

/-! ### `Ffdh.X86.Exchange`, which only this module used -/

section

/-!
# `vg_ffdh_exchange` on i686: the shared value

`body_ok`: `z = y^x mod p` (modulo `safeM p` for any domain), its range
`1 < z < p − 1` as the acceptance mask, and z, or zeros unless accepted,
written to the output; the status is the mask's.
-/

@[expose] public section

namespace VG.Proof.Ffdh.X86.Exchange

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.CrtRt VG.Proof.Mont
open VG.Proof.Mont.X86 VG.Proof.Bignum.X86 VG.Proof.Bignum.X86.CrtRt VG.Proof.Ffdh.X86
open VG.Proof.Ffdh.X86.CheckDomain (domBytes argNum_comp)
open VG.Proof.Ffdh.X86.CheckPublic (YGeo yv bytes_keep)
open VG.Proof.Ffdh.X86.CheckPrivate (XGeo xv)

variable {Ex : List Region → List Region → Prop} {s : State} {base : Addr} {bytes len dlen xl : Nat}
  {args : Nat → BitVec 32}

/-- The output, of `len` bytes at synthetic argument 0. -/
structure OutGeo (args : Nat → BitVec 32) (base : Addr) (bytes len : Nat) (wr : List Region) : Prop where
  fit : (args 0).toNat + len ≤ 2 ^ 32
  wr : InRegions wr (byteAddr (args 0)) len
  apart : Region.Disjoint ⟨base, bytes⟩ ⟨byteAddr (args 0), len⟩

/-- A number of `len` bytes into the wide context's slot `d`, kept by its context. -/
theorem loadCtx_ok {M : Nat} (C : CtxOk Ex base bytes len args .wide M s) {d p l L : Nat} (hd1 : 1 ≤ d)
    (hd : d ≤ 8) (hp : p < 18) (hl : l < 18) (hlen : args l = BitVec.ofNat 32 L) (hL : 0 < L) (hLl : L ≤ len)
    (fit : (args p).toNat + L ≤ 2 ^ 32) (rd : InRegions (s.rd ++ s.wr) (byteAddr (args p)) L)
    (apart : Region.Disjoint ⟨byteAddr (args p), L⟩ ⟨base, bytes⟩) :
    WP isa (load (.slot .wide d) (one .wide) p l) s fun u =>
      CtxOk Ex base bytes len args .wide M u ∧
      sv u.mem base len .wide d = Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args p)) L) ∧
      Outside base (lo len (.slot .wide d)) (bc len .wide) s.mem u.mem ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s u := by
  have h := C.inp
  have bl := h.bytes_lt
  obtain lb := len_le_bc len
  obtain f8 := h.slot_fit .wide (j := 8) (by decide)
  have est : st len .wide = 2 * bc len .wide + 32 := rfl
  have ed : lo len (.slot .wide d) = numBase + d * st len .wide := rfl
  have e8 : lo len (.slot .wide 8) = numBase + 8 * st len .wide := rfl
  obtain d8 := Nat.mul_le_mul_right (st len .wide) hd
  obtain d1 := Nat.mul_le_mul_right (st len .wide) hd1
  refine WP.mono (load_ok h (one_ok .wide) (slot_fit1 h (j := d) (by omega_arith)) (p := p) (l := l) (L := L) hp hl hlen hL
    (by rw [cb1]; omega_arith) fit rd apart) fun u ⟨V, O, K⟩ => ?_
  rw [cb1] at O
  rw [cw1] at V
  exact ⟨C.keepF K (by decide) (by decide) (ws := [(lo len (.slot .wide d), bc len .wide)])
      (frameR_of_outside O (by omega_arith) (by simp))
      (by intro q hq; simp only [List.mem_singleton] at hq; subst hq; dsimp only; omega_arith)
      (by intro q hq; simp only [List.mem_singleton] at hq; subst hq; dsimp only; omega_arith), V, O, K⟩

/-- The body up to the power. -/
abbrev exFront : List (Prog isa) :=
  [Impl.Ffdh.X86.pSetup, Impl.Ffdh.X86.ctxP, load (.slot .wide 5) (one .wide) 8 9,
    loadTop (.slot .wide 8) (one .wide) 10 11]

/-- The body after the power. -/
abbrev exTail : Prog isa :=
  Prog.chain [Impl.Ffdh.X86.rangeMask 6, .block [.store (sc accOff) .ecx],
    copy (.slot .wide 6) (.slot .wide 19) (one .wide)] exportResult

theorem body_eq : Impl.Ffdh.X86.Exchange.body =
    Prog.chain exFront (.seq Impl.Ffdh.X86.winTopCall exTail) := rfl

/-- p's context, with y in slot 5 and x in 8. -/
theorem front_ok (h : In Ex base bytes len args s) (G : DomGeo args base bytes len dlen s.rd s.wr)
    (Y : YGeo args base bytes len s.rd s.wr) (X : XGeo args base bytes len xl s.rd s.wr)
    (RF : RoomF (s.gpr .esp) base bytes) (hy40 : Region.Disjoint ⟨byteAddr (args 8), len⟩ (below (s.gpr .esp) 176))
    (hx40 : Region.Disjoint ⟨byteAddr (args 10), xl⟩ (below (s.gpr .esp) 176)) :
    WP isa (Prog.chain exFront (.block [])) s fun u => Step Ex base bytes len args s u ∧
      CtxOk Ex base bytes len args .wide (safeM (comp s.mem args len 0)) u ∧ sv u.mem base len .wide 3 = 1 ∧
      sv u.mem base len .wide 4 = 2 ^ (16 * bc len .wide) % safeM (comp s.mem args len 0) ∧
      sv u.mem base len .wide 5 = yv s.mem args len ∧
      sv u.mem base len .wide 8 = 2 ^ (8 * (bc len .wide - xl)) * xv s.mem args xl ∧
      sv u.mem base len .wide 14 = 1 ∧ sv u.mem base len .wide 15 = pm1 len (comp s.mem args len 0) := by
  have dl := G.dl
  have fit := G.fit
  have lw := G.lower
  have yf := Y.fit
  have xf := X.fit
  have xle := X.le
  generalize hP : comp s.mem args len 0 = p
  -- p, one and `p − 1`.
  refine WP.seq (WP.mono (pSetup_ok h G.e3 (by omega_arith)
    (by have := VG.CallLay.inRegions_sub G.rd (off := 0) (l := len) (by omega_arith) (by omega_arith)
        rwa [BitVec.add_zero] at this)
    (G.apart.sub_left (Region.sub_prefix (by omega_arith))))
    fun u₁ ⟨I₁, F₁, k₁, V9, V14, V15, K₁⟩ => ?_)
  rw [argNum_comp, hP] at V9 V15
  obtain S₁ : Step Ex base bytes len args s u₁ := ⟨I₁, F₁, K₁⟩
  -- p's context.
  obtain RF₁ := S₁.room RF
  refine WP.seq (WP.mono (ctxP_ok I₁ RF₁ (P := safeM p) (by rw [V9])) fun u₂ ⟨C₂, one₂, R₂, F₂, k₂, K₂⟩ => ?_)
  obtain S₂ : Step Ex base bytes len args u₁ u₂ := Step.opsF I₁ RF₁ F₂ K₂
  obtain S₁₂ := S₁.trans S₂
  -- y and x.
  obtain Y₂ := Y.keep ⟨rfl, rfl⟩ S₁₂.keeps
  refine WP.seq (WP.mono (loadCtx_ok C₂ (d := 5) (p := 8) (l := 9) (L := len) (by decide) (by decide) (by decide)
    (by decide) Y₂.e9 (by omega_arith) (Nat.le_refl _) Y₂.fit Y₂.rd Y₂.apart) fun u₃ ⟨C₃, V₃, O₃, K₃⟩ => ?_)
  rw [bytes_keep h Y.apart (by omega_arith) RF hy40 S₁₂.frame] at V₃
  obtain S₃ : Step Ex base bytes len args u₂ u₃ := Step.slot C₂.inp (by decide) O₃ K₃
  obtain S₁₃ := S₁₂.trans S₃
  obtain X₃ := X.keep ⟨rfl, rfl⟩ S₁₃.keeps
  refine WP.seq (WP.mono (loadTopCtx_ok C₃ (d := 8) (p := 10) (l := 11) (L := xl) (by decide) (by decide) (by decide)
    (by decide) X₃.e11 X₃.pos X₃.le X₃.fit X₃.rd X₃.apart) fun u₄ ⟨C₄, V₄, O₄, K₄⟩ => WP.block_nil ?_)
  rw [bytes_keep h X.apart (by omega_arith) RF hx40 S₁₃.frame] at V₄
  obtain S₄ : Step Ex base bytes len args u₃ u₄ := Step.slot C₃.inp (by decide) O₄ K₄
  obtain k₃ := kept_slot C₂.inp (a := 5) O₃
  obtain k₄ := kept_slot C₃.inp (a := 8) O₄
  refine ⟨S₁₃.trans S₄, C₄, ?_, ?_, ?_, V₄, ?_, ?_⟩
  · rw [slotKeep C₃.inp (by decide) (by decide) O₄, slotKeep C₂.inp (by decide) (by decide) O₃, one₂]
  · rw [slotKeep C₃.inp (by decide) (by decide) O₄, slotKeep C₂.inp (by decide) (by decide) O₃, R₂]
  · rw [slotKeep C₃.inp (by decide) (by decide) O₄, V₃]
  · rw [k₄.slot_eq, k₃.slot_eq, k₂.slot_eq, V14]
  · rw [k₄.slot_eq, k₃.slot_eq, k₂.slot_eq, V15]

theorem OutGeo.keep {wr : List Region} (O : OutGeo args base bytes len wr) {s t : State} {rs : List Reg}
    (e : s.wr = wr) (K : Keeps rs s t) : OutGeo args base bytes len t.wr := by
  rw [K.2.2, e]; exact O

/-- The shared value, modulo `safeM p`. -/
abbrev zv (m : Mem) (args : Nat → BitVec 32) (len xl : Nat) : Nat :=
  yv m args len ^ xv m args xl % safeM (comp m args len 0)

/-- Its acceptance: `1 < z < pm1 p`. -/
abbrev acc (m : Mem) (args : Nat → BitVec 32) (len xl : Nat) : Bool :=
  decide (zv m args len xl < pm1 len (comp m args len 0)) && decide (1 < zv m args len xl)

/-- `vg_ffdh_exchange`'s body: z, or zeros unless accepted, written to the output, and the acceptance. -/
theorem body_ok (h : In Ex base bytes len args s) (G : DomGeo args base bytes len dlen s.rd s.wr)
    (Y : YGeo args base bytes len s.rd s.wr) (X : XGeo args base bytes len xl s.rd s.wr)
    (O : OutGeo args base bytes len s.wr)
    (RF : RoomF (s.gpr .esp) base bytes) (hy40 : Region.Disjoint ⟨byteAddr (args 8), len⟩ (below (s.gpr .esp) 176))
    (hx40 : Region.Disjoint ⟨byteAddr (args 10), xl⟩ (below (s.gpr .esp) 176)) :
    WP isa Impl.Ffdh.X86.Exchange.body s fun t =>
      t.gpr .eax = BitVec.ofNat 32 (acc s.mem args len xl).toNat ∧
      Spec.Rsa.bytesAt t.mem (byteAddr (args 0)) len =
        Spec.Rsa.i2osp (if acc s.mem args len xl then zv s.mem args len xl else 0) len ∧
      Frame (⟨byteAddr (args 0), len⟩ :: frameF base (s.gpr .esp) (fR len)) s.mem t.mem ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  have lw := G.lower
  have bl := h.bytes_lt
  have ao : accOff = 8 := rfl
  have mo : maskOff = 12 := rfl
  have nb : numBase = 3336 := rfl
  have est : st len .wide = 2 * bc len .wide + 32 := rfl
  obtain e6 := lo_wide len 6
  obtain e19 := lo_wide len 19
  obtain f19 := h.slot_fit .wide (j := 19) (by decide)
  /- z fits in `len` bytes. -/
  obtain plt : comp s.mem args len 0 < 2 ^ (8 * len) := by
    have := VG.Proof.Bignum.os2ip_lt (Spec.Rsa.bytesAt s.mem (byteAddr (args 2) + BitVec.ofNat 64 (0 * len)) len)
    simp only [Spec.Rsa.bytesAt, List.length_map, List.length_range] at this
    rw [Nat.pow_mul] at *
    exact this
  obtain zlt : zv s.mem args len xl < 2 ^ (8 * len) := by
    obtain zm := Nat.mod_lt (yv s.mem args len ^ xv s.mem args xl)
      (Nat.lt_trans Nat.zero_lt_one (safeM_gt (comp s.mem args len 0)))
    obtain mlt : safeM (comp s.mem args len 0) < 2 ^ (8 * len) := by
      unfold safeM
      split
      · exact plt
      · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 8 ≤ 8 * len by omega_arith)
        have : (2 : Nat) ^ 8 = 256 := rfl
        omega_arith
    exact Nat.lt_trans zm mlt
  generalize hz : zv s.mem args len xl = z at zlt
  generalize hc : acc s.mem args len xl = c
  rw [body_eq]
  refine WP.chain_split (front_ok h G Y X RF hy40 hx40) fun u ⟨S, C, one, R2, V5, V8, V14, V15⟩ => ?_
  -- z.
  have xp := X.pos
  have xle := X.le
  obtain lb := len_le_bc len
  obtain bw := bc_eq_cwc len .wide
  obtain RFu := S.room RF
  refine WP.seq (WP.mono (winTopCall_ok C RFu one R2 X.e11 xp (by omega_arith)) fun u₅ ⟨C₅, F₅, K₅, Y₅⟩ => ?_)
  rw [V8, show 32 * cwc len .wide = 8 * bc len .wide by omega_arith, top_windows (by omega_arith)] at Y₅
  rw [V5, show yv s.mem args len ^ xv s.mem args xl % safeM (comp s.mem args len 0) = z from hz] at Y₅
  obtain G₅ := frameF_widen F₅ (pwR_in C.inp .wide 0)
  obtain S₅ : Step Ex base bytes len args u u₅ := Step.opsF C.inp RFu G₅ K₅
  obtain k₅ := keptF_ops C.inp G₅ RFu
  -- Its range as the acceptance mask.
  refine WP.seq (WP.mono (rangeMask_ok C₅.inp (a := 6) (by decide)) fun u₆ ⟨I₆, e₆, O₆, K₆⟩ => ?_)
  rw [Y₅, k₅.slot_eq, V15, k₅.slot_eq, V14] at e₆
  obtain e₆ : u₆.gpr .ecx = cmask c := by
    rw [e₆, ← hc, acc, hz]
  obtain S₆ : Step Ex base bytes len args u₅ u₆ := Step.word C₅.inp (by decide) O₆ K₆
  obtain k₆ := kept_word C₅.inp (d := maskOff) (by decide) (by decide) O₆
  refine WP.seq (WP.mono (storeMask_ok I₆ (d := accOff) (by omega_arith) e₆) fun u₇ ⟨I₇, O₇, W₇, _, K₇⟩ => ?_)
  obtain S₇ : Step Ex base bytes len args u₆ u₇ := Step.word I₆ (by omega_arith) O₇ K₇
  obtain k₇ := kept_word I₆ (d := accOff) (by omega_arith) (by decide) O₇
  -- z into slot 19.
  refine WP.seq (WP.mono (copy_ok I₇ (x := .slot .wide 6) (d := .slot .wide 19) (one_ok .wide)
    (slot_fit1 I₇ (by decide)) (slot_fit1 I₇ (by decide)) (by rw [cb1]; exact .inr (by omega_arith)))
    fun u₈ ⟨O₈, V₈, K₈⟩ => ?_)
  rw [cb1] at O₈
  rw [cw1] at V₈
  obtain S₈ : Step Ex base bytes len args u₇ u₈ := Step.slot I₇ (by decide) O₈ K₈
  obtain k₈ := kept_slot I₇ (a := 19) O₈
  obtain bw := bc_eq_cwc len .wide
  obtain f6 := slot_fit1 I₇ (j := 6) (by decide)
  rw [cb1] at f6
  obtain z₈ : val32 u₈.mem base (lo len (.slot .wide 19)) (cwc len .wide) = z := by
    rw [V₈, Outside.val32 O₇ (.inr (by omega_arith)) (by omega_arith), Outside.val32 O₆ (.inr (by omega_arith)) (by omega_arith)]
    exact Y₅
  obtain hm : u₈.mem.readW (off base accOff) 32 = cmask c :=
    BitVec.eq_of_toNat_eq ((k₈.word_eq (d := accOff)).trans W₇)
  -- The result cleared unless accepted, and written out.
  unfold exportResult
  refine maskResult_ok S₈.inp (c := c) hm fun u₉ O₉ V₉ K₉ => ?_
  obtain S₉ : Step Ex base bytes len args u₈ u₉ := Step.slot S₈.inp (by decide) O₉ K₉
  obtain Sall := ((((((S.trans S₅).trans S₆).trans S₇).trans S₈).trans S₉))
  refine WP.mono (writeResult_ok S₉.inp O.fit ((O.keep rfl Sall.keeps).wr) O.apart) fun t ⟨B, A, Ft, Kt⟩ =>
    ⟨?_, ?_, ?_, Sall.keeps.trans (Kt.mono (by decide))⟩
  · have a₉ : u₉.mem.readW (off base accOff) 32 = cmask c := by
      rw [show u₉.mem.readW (off base accOff) 32 = u₈.mem.readW (off base accOff) 32 from
        BitVec.eq_of_toNat_eq (O₉.w32 (d := accOff) (.inl (by omega_arith)) (by omega_arith)), hm]
    rw [A, a₉, cmask_and_one]
  · rw [V₉, z₈] at B
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte] at B ⊢
      exact B (Nat.two_pow_pos _)
    · simp only [↓reduceIte] at B ⊢
      exact B zlt
  · refine (Sall.frame.mono fun r hr => List.mem_cons_of_mem _ hr).trans (Ft.mono fun r hr => ?_)
    rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..

end VG.Proof.Ffdh.X86.Exchange

end

end

/-! # `vg_ffdh_exchange` on i686 against its contract: the result -/

@[expose] public section

namespace VG.Proof.Ffdh.X86.Exchange

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Bignum.X86
open VG.Proof.Bignum.X86.CrtRt (In safeM safeM_of)
open VG.Proof.Ffdh.X86
open VG.Proof.Ffdh.X86.CheckDomain (domBytes)
open VG.Proof.Ffdh.X86.CheckPublic (YGeo yv)
open VG.Proof.Ffdh.X86.CheckPrivate (XGeo xv)
open VG.Proof.Dsa.X86 (argumentPointer)
open VG.Impl.Ffdh.X86 (argsFrame)

theorem wrapABI {s : State} (A : ExchangeABI s) : WrapABI Impl.Ffdh.X86.Exchange.args 11 s where
  below := ⟨(fun _ h => by cases h; decide), by decide, by decide, by decide, (fun _ h => by cases h; decide),
    (fun _ h => by cases h; decide), by decide, (fun _ h => by cases h)⟩
  stackLow := A.stackLow
  stackBound := by have := A.stackBound; omega_using [this]
  argsIn := by rw [A.wr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  wsIn := by rw [A.wr]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  scratchArgs := A.scratchArgs
  retScratch := A.retScratch
  belowScratch := A.belowScratch
  scratchBound := A.scratchBound
  lower := A.pLen.1
  upper := A.pLen.2
  scratchLength := A.scratchLength

/-- The domain's, x's and y's bytes at entry. -/
abbrev entryDom (s : State) : List Byte := Spec.Rsa.bytesAt s.mem (argumentPointer s 2) (arg s 3).toNat
abbrev entryX (s : State) : List Byte := Spec.Rsa.bytesAt s.mem (argumentPointer s 5) (arg s 6).toNat
abbrev entryY (s : State) : List Byte := Spec.Rsa.bytesAt s.mem (argumentPointer s 7) (arg s 8).toNat

/-- The output. -/
abbrev outR (s : State) : Region := ⟨argumentPointer s 0, (arg s 1).toNat⟩

theorem frameBody_all :
    (Code.seq (.block (Impl.Ffdh.X86.fill Impl.Ffdh.X86.Exchange.args)) Impl.Ffdh.X86.Exchange.body :
      Prog isa).allInstrs VG.Proof.Mont.X86.StaticSquare.noSp = true := by
  rsa_stack_shape

/-- What the body may read: the domain, x and y; and write: the output. -/
abbrev Rd (s : State) : List Region → List Region → Prop :=
  fun rd wr => InRegions (rd ++ wr) (argumentPointer s 2) (arg s 3).toNat ∧
    InRegions (rd ++ wr) (argumentPointer s 7) (arg s 8).toNat ∧
    InRegions (rd ++ wr) (argumentPointer s 5) (arg s 6).toNat ∧ InRegions wr (argumentPointer s 0) (arg s 1).toNat

/-- The inputs and the output, as the synthetic arguments give them, apart from the 176 bytes below
the frame. -/
theorem frame_geo {s : State} (A : ExchangeABI s) {sp : BitVec 32}
    (espf : sp = s.gpr .esp - BitVec.ofNat 32 argsFrame) {rd wr : List Region} (hrd : Rd s rd wr) :
    DomGeo (synth Impl.Ffdh.X86.Exchange.args (arg s)) (wsBase Impl.Ffdh.X86.Exchange.args s)
      (wsSize Impl.Ffdh.X86.Exchange.args s) (pLenOf Impl.Ffdh.X86.Exchange.args s) (arg s 3).toNat rd wr ∧
    YGeo (synth Impl.Ffdh.X86.Exchange.args (arg s)) (wsBase Impl.Ffdh.X86.Exchange.args s)
      (wsSize Impl.Ffdh.X86.Exchange.args s) (pLenOf Impl.Ffdh.X86.Exchange.args s) rd wr ∧
    XGeo (synth Impl.Ffdh.X86.Exchange.args (arg s)) (wsBase Impl.Ffdh.X86.Exchange.args s)
      (wsSize Impl.Ffdh.X86.Exchange.args s) (pLenOf Impl.Ffdh.X86.Exchange.args s) (arg s 6).toNat rd wr ∧
    OutGeo (synth Impl.Ffdh.X86.Exchange.args (arg s)) (wsBase Impl.Ffdh.X86.Exchange.args s)
      (wsSize Impl.Ffdh.X86.Exchange.args s) (pLenOf Impl.Ffdh.X86.Exchange.args s) wr ∧
    Region.Disjoint ⟨byteAddr (synth Impl.Ffdh.X86.Exchange.args (arg s) 8),
      pLenOf Impl.Ffdh.X86.Exchange.args s⟩ (below sp 176) ∧
    Region.Disjoint ⟨byteAddr (synth Impl.Ffdh.X86.Exchange.args (arg s) 10), (arg s 6).toNat⟩
      (below sp 176) := by
  have fb : argsFrame = 76 := rfl
  obtain hE := (s.gpr .esp).isLt
  have low := A.stackLow
  have st' : stack = 252 := rfl
  have yR : (arg s 8).toNat = pLenOf Impl.Ffdh.X86.Exchange.args s := A.yLen
  have oR : (arg s 1).toNat = pLenOf Impl.Ffdh.X86.Exchange.args s := A.outLen
  obtain FA : frameAt s = (s.gpr .esp).setWidth 64 - BitVec.ofNat 64 argsFrame :=
    VG.X86.Taint.sub_setWidth (by omega_using [fb, low, st'])
  obtain espN : sp.toNat = (s.gpr .esp).toNat - 76 := by rw [espf]; exact VG.X86.sub_toNat (by omega_using [fb, low, st'])
  obtain ofn : ∀ x : BitVec 32, BitVec.ofNat 32 x.toNat = x := fun x => by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain sub40 : Region.Sub (below sp 176) ⟨(s.gpr .esp).setWidth 64 - 252#64, 252⟩ := by
    simp only [below]
    rw [VG.X86.Taint.sub_setWidth (by rw [espN]; omega_using [low, st']), espf,
      show (s.gpr .esp - BitVec.ofNat 32 argsFrame).setWidth 64 = frameAt s from rfl, FA,
      ← VG.Offset.sub_add_eq, show BitVec.ofNat 64 argsFrame + 176#64 = BitVec.ofNat 64 252 from rfl]
    exact Region.sub_prefix (by decide)
  refine ⟨⟨(ofn _).symm, (ofn _).symm, (ofn _).symm, rfl, rfl, (ofn _).symm, A.dLen, A.domBound, hrd.1,
    A.domScratch, A.pLen.1, A.pLen.2⟩, ⟨(ofn _).symm, ?_, ?_, ?_⟩,
    ⟨(ofn _).symm, A.xPos, A.xLen, A.xBound, hrd.2.2.1, A.xScratch⟩, ⟨?_, ?_, ?_⟩, ?_,
    (A.belowX.sub_left sub40).symm⟩
  · show (arg s 7).toNat + _ ≤ _
    rw [← yR]; exact A.yBound
  · show InRegions _ (argumentPointer s 7) _
    rw [← yR]; exact hrd.2.1
  · show Region.Disjoint ⟨argumentPointer s 7, _⟩ _
    rw [← yR]; exact A.yScratch
  · show (arg s 0).toNat + _ ≤ _
    rw [← oR]; exact A.outBound
  · show InRegions _ (argumentPointer s 0) _
    rw [← oR]; exact hrd.2.2.2
  · show Region.Disjoint _ ⟨argumentPointer s 0, _⟩
    rw [← oR]; exact A.outScratch.symm
  · show Region.Disjoint ⟨argumentPointer s 7, _⟩ _
    rw [← yR]; exact (A.belowY.sub_left sub40).symm

/-- The bytes apart from the frame and the working space, kept by the entry and the frame's filling. -/
theorem frame_keep {s : State} (A : ExchangeABI s) {m : Mem}
    (Ft : Frame [⟨wsBase Impl.Ffdh.X86.Exchange.args s, wsSize Impl.Ffdh.X86.Exchange.args s⟩,
      ⟨frameAt s, argsFrame⟩] s.mem m) {p : Addr} {n : Nat}
    (hws : Region.Disjoint ⟨p, n⟩ ⟨wsBase Impl.Ffdh.X86.Exchange.args s, wsSize Impl.Ffdh.X86.Exchange.args s⟩)
    (hb : Region.Disjoint ⟨(s.gpr .esp).setWidth 64 - 252#64, 252⟩ ⟨p, n⟩) (hn : n ≤ 2 ^ 64) :
    Spec.Rsa.bytesAt m p n = Spec.Rsa.bytesAt s.mem p n := by
  obtain hE := (s.gpr .esp).isLt
  have low := A.stackLow
  have st' : stack = 252 := rfl
  obtain FA : frameAt s = (s.gpr .esp).setWidth 64 - BitVec.ofNat 64 argsFrame :=
    VG.X86.Taint.sub_setWidth (by simp only [argsFrame]; omega_using [low, st'])
  exact frame_bytes Ft (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hws
    · exact (hb.sub_left (by rw [FA]; exact Offset.sub_below _ (by decide) (by decide))).symm) hn

/-- What the contract asks of the result. -/
abbrev spec (s : State) (m : Mem) (r : BitVec 32) : Prop :=
  Spec.Ffdh.domainValid (arg s 4).toNat (entryDom s) = true →
    Spec.Ffdh.publicValid ⟨Spec.Ffdh.domainOf (arg s 4).toNat (entryDom s), Spec.Rsa.os2ip (entryY s)⟩ = true →
      Spec.Rsa.written m (argumentPointer s 0) (arg s 1).toNat r
        (Spec.Ffdh.exchangeOp (Spec.Ffdh.domainOf (arg s 4).toNat (entryDom s)) (Spec.Rsa.os2ip (entryX s))
          (Spec.Rsa.os2ip (entryY s)))

/-- The result for valid inputs: `exchangeOp`. -/
theorem result_eq {len : Nat} {D : List Byte} {x y : Nat} {c : Bool} {m : Mem} {out : Addr} {r : BitVec 32}
    (hl : 0 < len) (hD : D.length = 2 * len ∨ D.length = 3 * len)
    (hc : c = (decide (y ^ x % safeM (Spec.Ffdh.domainOf len D).p < pm1 len (Spec.Ffdh.domainOf len D).p) &&
      decide (1 < y ^ x % safeM (Spec.Ffdh.domainOf len D).p)))
    (hr : r = BitVec.ofNat 32 c.toNat)
    (hb : Spec.Rsa.bytesAt m out len =
      Spec.Rsa.i2osp (if c then y ^ x % safeM (Spec.Ffdh.domainOf len D).p else 0) len)
    (v : Spec.Ffdh.domainValid len D = true) (pv : Spec.Ffdh.publicValid ⟨Spec.Ffdh.domainOf len D, y⟩ = true) :
    Spec.Rsa.written m out len r (Spec.Ffdh.exchangeOp (Spec.Ffdh.domainOf len D) x y) := by
  obtain mv := VG.Proof.Ffdh.domainValid_mod v
  unfold Spec.Rsa.modulusValid at mv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at mv
  obtain gt : 1 < (Spec.Ffdh.domainOf len D).p := by have := Nat.two_pow_pos 511; have := mv.1.1.2; omega_using [mv]
  obtain lo : 256 ^ (len - 1) ≤ (Spec.Ffdh.domainOf len D).p := by
    have := v; unfold Spec.Ffdh.domainValid at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  obtain hi : (Spec.Ffdh.domainOf len D).p < 256 ^ len := by
    have := VG.Proof.Bignum.os2ip_lt (D.take len)
    rw [List.length_take, Nat.min_eq_left (by omega_using [hD])] at this
    exact this
  rw [VG.Proof.Ffdh.exchangeOp_eq pv (by omega_using [mv]) (VG.Proof.Ffdh.octets_bitLength hl lo hi)]
  rw [safeM_of gt mv.1.1.1, pm1_of (by omega_using [mv])] at hc
  rw [safeM_of gt mv.1.1.1] at hb
  generalize y ^ x % (Spec.Ffdh.domainOf len D).p = z at hc hb ⊢
  by_cases e : 1 < z ∧ z < (Spec.Ffdh.domainOf len D).p - 1
  · have : c = true := by rw [hc]; simp [e.1, e.2]
    subst this
    simp only [e, and_self, ↓reduceIte] at hb ⊢
    exact ⟨hr, hb⟩
  · have : c = false := by
      rw [hc]
      by_cases a : z < (Spec.Ffdh.domainOf len D).p - 1
      · have b : ¬ 1 < z := fun b => e ⟨b, a⟩
        simp only [a, b, decide_true, decide_false, Bool.and_false]
      · simp only [a, decide_false, Bool.false_and]
    subst this
    simp only [e, ↓reduceIte, Bool.false_eq_true] at hb ⊢
    exact ⟨hr, by rw [hb, VG.Proof.Bignum.i2osp_zero']⟩

/-- The body, from the frame's state. -/
theorem frame_ok {s : State} (A : ExchangeABI s) (f : State)
    (I : In (Rd s) (wsBase Impl.Ffdh.X86.Exchange.args s) (wsSize Impl.Ffdh.X86.Exchange.args s)
      (pLenOf Impl.Ffdh.X86.Exchange.args s) (synth Impl.Ffdh.X86.Exchange.args (arg s)) f)
    (espf : f.gpr .esp = s.gpr .esp - BitVec.ofNat 32 argsFrame)
    (Ft : Frame [⟨wsBase Impl.Ffdh.X86.Exchange.args s, wsSize Impl.Ffdh.X86.Exchange.args s⟩,
      ⟨frameAt s, argsFrame⟩] s.mem f.mem) :
    WP isa Impl.Ffdh.X86.Exchange.body f fun t => spec s t.mem (t.gpr .eax) ∧
      Frame ([outR s] ++ frameF (wsBase Impl.Ffdh.X86.Exchange.args s) (f.gpr .esp)
        (fR (pLenOf Impl.Ffdh.X86.Exchange.args s))) f.mem t.mem ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] f t := by
  obtain ⟨G, Y, X, O, hy40, hx40⟩ := frame_geo A espf I.extra
  obtain RF := (wrapABI A).roomF espf
  have yR : (arg s 8).toNat = pLenOf Impl.Ffdh.X86.Exchange.args s := A.yLen
  have oR : (arg s 1).toNat = pLenOf Impl.Ffdh.X86.Exchange.args s := A.outLen
  obtain D : domBytes f.mem (synth Impl.Ffdh.X86.Exchange.args (arg s)) (arg s 3).toNat = entryDom s :=
    frame_keep A Ft A.domScratch A.belowDom (by have := A.domBound; omega_using [])
  obtain Yv : yv f.mem (synth Impl.Ffdh.X86.Exchange.args (arg s)) (pLenOf Impl.Ffdh.X86.Exchange.args s) =
      Spec.Rsa.os2ip (entryY s) := by
    show Spec.Rsa.os2ip (Spec.Rsa.bytesAt f.mem (argumentPointer s 7) _) = _
    rw [← yR]
    exact congrArg _ (frame_keep A Ft A.yScratch A.belowY (by have := A.yBound; omega_using []))
  obtain Xv : xv f.mem (synth Impl.Ffdh.X86.Exchange.args (arg s)) (arg s 6).toNat = Spec.Rsa.os2ip (entryX s) :=
    congrArg _ (frame_keep A Ft A.xScratch A.belowX (by have := A.xBound; omega_using []))
  obtain Pv : comp f.mem (synth Impl.Ffdh.X86.Exchange.args (arg s)) (pLenOf Impl.Ffdh.X86.Exchange.args s) 0 =
      (Spec.Ffdh.domainOf (pLenOf Impl.Ffdh.X86.Exchange.args s) (entryDom s)).p := by
    rw [comp_p f.mem _ (dlen := (arg s 3).toNat) (by have := G.dl; omega_using [this])]
    exact congrArg (fun d => (Spec.Ffdh.domainOf _ d).p) D
  refine WP.mono (body_ok I G Y X O RF hy40 hx40) fun t ⟨E, B, F, K⟩ =>
    ⟨fun v pv => ?_, by rw [List.singleton_append, outR, oR]; exact F, K⟩
  obtain Z : zv f.mem (synth Impl.Ffdh.X86.Exchange.args (arg s)) (pLenOf Impl.Ffdh.X86.Exchange.args s)
      (arg s 6).toNat = Spec.Rsa.os2ip (entryY s) ^ Spec.Rsa.os2ip (entryX s) %
        safeM (Spec.Ffdh.domainOf (pLenOf Impl.Ffdh.X86.Exchange.args s) (entryDom s)).p := by
    rw [zv, Yv, Xv, Pv]
  show Spec.Rsa.written _ _ (arg s 1).toNat _ _
  rw [oR]
  refine result_eq (len := (arg s 4).toNat) (D := entryDom s) (x := Spec.Rsa.os2ip (entryX s))
    (y := Spec.Rsa.os2ip (entryY s))
    (c := acc f.mem (synth Impl.Ffdh.X86.Exchange.args (arg s)) (pLenOf Impl.Ffdh.X86.Exchange.args s)
      (arg s 6).toNat) (by have := A.pLen.1; omega_using [this])
    (by have := A.dLen; simpa [Spec.Rsa.bytesAt, Spec.Ffdh.domainLenValid] using this) ?_ E ?_ v pv
  · rw [acc, Z, Pv]
    rfl
  · refine B.trans ?_
    rw [Z]
    rfl

theorem operation_ok {s : State} (A : ExchangeABI s) :
    WP isa Impl.Ffdh.X86.Exchange.code s fun u => spec s u.mem (u.gpr .eax) ∧ abiPreserved s u := by
  obtain hx : Rd s s.rd (⟨frameAt s, argsFrame⟩ :: s.wr) := by
    show InRegions (s.rd ++ _) _ _ ∧ InRegions (s.rd ++ _) _ _ ∧ InRegions (s.rd ++ _) _ _ ∧ InRegions _ _ _
    rw [A.rd, A.wr]
    exact ⟨⟨_, List.mem_cons_self .., Region.contains_self _ _⟩,
      ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), Region.contains_self _ _⟩,
      ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Region.contains_self _ _⟩,
      ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Region.contains_self _ _⟩⟩
  exact wrap_ok (wrapABI A) (NoSp.of_all frameBody_all) (by lit_decide) hx (Out := [outR s])
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact A.retOut)
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact A.outScratch.symm)
    (P := fun m e => spec s m e) (hP := fun m m' e F h dv pv =>
      VG.Proof.Rsa.written_frame F (by have := (arg s 1).isLt; omega_arith) (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact A.belowOut.symm) (h dv pv))
    fun f I espf _ Ft => frame_ok A f I espf Ft

end VG.Proof.Ffdh.X86.Exchange

end

end

/-!
# `vg_ffdh_exchange` on i686 in constant time

The body has no branch: its runs from the same arguments leak the same
traces, whatever the domain, x and y (`body_relCT`): the setup and the
loads, and the mask and the output after the power, are checked by the
taint analysis, the power by private CRT's windowed power.
-/

@[expose] public section

namespace VG.Proof.Ffdh.X86.Exchange

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.CrtRt VG.Proof.Mont
open VG.Proof.Mont.X86 VG.Proof.Bignum.X86 VG.Proof.Bignum.X86.CrtRt VG.Proof.Ffdh.X86
open VG.Proof.Bignum.X86.PublicRt (Both)
open VG.Proof.Dsa.X86 (argumentPointer)
open VG.Proof.Ffdh.X86.CheckPublic (YGeo yv)
open VG.Proof.Ffdh.X86.CheckPrivate (XGeo xv)
open VG.Impl.Ffdh.X86 (argsFrame)

/-! ## The taint checks -/

theorem pSetup_check : ACheck Impl.Ffdh.X86.pSetup := by dsimp only [ACheck]; taint_decide
theorem loads_check : ACheck (Prog.chain [load (.slot .wide 5) (one .wide) 8 9,
    loadTop (.slot .wide 8) (one .wide) 10 11] (.block [])) := by dsimp only [ACheck]; taint_decide
theorem tail_check : ACheck exTail := by dsimp only [ACheck]; taint_decide
theorem fill_check :
    (VG.Taint.check taint (τr [.esp]) (.block (Impl.Ffdh.X86.fill Impl.Ffdh.X86.Exchange.args)) (.block [])).isSome =
      true := by
  taint_decide

/-! ## The runs of the body -/

section
variable {Ex : List Region → List Region → Prop} {base : Addr} {bytes len dlen xl : Nat} {args : Nat → BitVec 32}
  {sp : BitVec 32}

/-- A run of the body. -/
structure ExAt (Ex : List Region → List Region → Prop) (base : Addr) (bytes len dlen xl : Nat)
    (args : Nat → BitVec 32) (sp : BitVec 32) (u : State) : Prop where
  run : Run Ex base bytes len args sp u
  dom : DomGeo args base bytes len dlen u.rd u.wr
  y : YGeo args base bytes len u.rd u.wr
  x : XGeo args base bytes len xl u.rd u.wr
  out : OutGeo args base bytes len u.wr
  room : RoomF sp base bytes
  hy40 : Region.Disjoint ⟨byteAddr (args 8), len⟩ (below sp 176)
  hx40 : Region.Disjoint ⟨byteAddr (args 10), xl⟩ (below sp 176)

/-- The body up to the power leaks the same traces: p and its copies by the taint analysis, p's
context by `ctxP_relCT`. -/
theorem front_trace :
    RelCT isa (Both (ExAt Ex base bytes len dlen xl args sp)) (Prog.chain exFront (.block [])) fun _ _ => True := by
  show RelCT isa _ (.seq Impl.Ffdh.X86.pSetup (.seq Impl.Ffdh.X86.ctxP
    (Prog.chain [load (.slot .wide 5) (one .wide) 8 9, loadTop (.slot .wide 8) (one .wide) 10 11] (.block [])))) _
  refine VG.RelCT.seq (aRel (F := fun u => Run Ex base bytes len args sp u ∧ RoomF sp base bytes) (fun _ A => A.run)
    pSetup_check fun x A => ?_) ?_
  · have G := A.dom
    have dl := G.dl
    have fit := G.fit
    refine WP.mono (pSetup_ok A.run.1 G.e3 (by omega_using [dl, fit])
      (by have := VG.CallLay.inRegions_sub G.rd (off := 0) (l := len) (by omega_using [dl]) (by omega_using [fit])
          rwa [BitVec.add_zero] at this)
      (G.apart.sub_left (Region.sub_prefix (by omega_using [dl]))))
      fun u ⟨I, F, _, _, _, _, K⟩ => ⟨run_step A.run ⟨I, F, K⟩, A.room⟩
  · refine VG.RelCT.seq ctxP_relCT ?_
    exact RelCT.taint (A := taint) τA (fun _ _ h => h.1.agree h.2) loads_check

theorem body_relCT :
    RelCT isa (Both (ExAt Ex base bytes len dlen xl args sp)) Impl.Ffdh.X86.Exchange.body fun _ _ => True := by
  by_cases hx : args 11 = BitVec.ofNat 32 xl ∧ 0 < xl ∧ xl ≤ 1024
  swap
  · refine VG.RelCT.of_false fun s₁ _ h => hx ⟨h.1.x.e11, h.1.x.pos, ?_⟩
    have := h.1.x.le; have := h.1.run.1.upper'; omega_arith
  suffices key : xl ≤ len → RelCT isa (Both (ExAt Ex base bytes len dlen xl args sp)) Impl.Ffdh.X86.Exchange.body
      fun _ _ => True from fun _ _ _ _ _ _ hp e₁ e₂ => key hp.1.x.le _ _ _ _ _ _ hp e₁ e₂
  intro hl
  rw [body_eq]
  apply VG.RelCT.chain
  refine VG.RelCT.seq (VG.Proof.Bignum.X86.PublicRt.relCT_both (F := WinPre Ex base bytes len args sp)
    front_trace fun x A => ?_) ?_
  · refine WP.mono (front_ok A.run.1 A.dom A.y A.x (by rw [A.run.2.2]; exact A.room) (by rw [A.run.2.2]; exact A.hy40)
      (by rw [A.run.2.2]; exact A.hx40)) fun u ⟨S, C, one, R2, _⟩ =>
      ⟨⟨⟨_, C, fun j hj => ?_, fun j hj => absurd hj (Nat.not_lt_zero _), A.run.2.1.keep S.keeps,
        S.esp.trans A.run.2.2⟩, A.room⟩, one, by rw [R2, C.mod]⟩
    have hM := safeM_gt (comp x.mem args len 0)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · rw [one]; exact hM
    · rw [R2]; exact Nat.mod_lt _ (by omega_using [hM])
  · exact VG.RelCT.seq (winTopCall_relCT hx.1 hx.2.1 hl hx.2.2)
      (RelCT.taint (A := taint) τA (fun _ _ h => h.1.agree h.2) tail_check)

end

/-! ## Against the contract -/

theorem pub_facts {s t : State} (H : (Spec.Ffdh.exchangeContract abi stack).pub s t) :
    s.gpr .esp = t.gpr .esp ∧ ∀ i < 11, arg s i = arg t i := by
  sig_pub [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argSlots, argVal, argBytes] at H
  obtain ⟨SP, _, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := H
  refine ⟨SP, fun i hi => ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega_using [hi])
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a5
  · exact a6
  · exact a7
  · exact a8
  · exact a9
  · exact a10

theorem narrowRd {s : State} {rd wr : List Region} (h : Rd s rd wr) (x : Region) :
    Rd s (rd ++ wr) [x, outR s] :=
  let ⟨⟨r, hr, hc⟩, ⟨r', hr', hc'⟩, ⟨r'', hr'', hc''⟩, _⟩ := h
  ⟨⟨r, List.mem_append_left _ hr, hc⟩, ⟨r', List.mem_append_left _ hr', hc'⟩, ⟨r'', List.mem_append_left _ hr'', hc''⟩,
    ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), Region.contains_self _ _⟩⟩

/-- The narrowed state the body runs from, the output writable. -/
theorem exAt_of {s f : State} (A : ExchangeABI s) (Bf : BodyAt (Rd s) Impl.Ffdh.X86.Exchange.args s f) :
    ExAt (Rd s) (wsBase Impl.Ffdh.X86.Exchange.args s) (wsSize Impl.Ffdh.X86.Exchange.args s)
      (pLenOf Impl.Ffdh.X86.Exchange.args s) (arg s 3).toNat (arg s 6).toNat
      (synth Impl.Ffdh.X86.Exchange.args (arg s)) (s.gpr .esp - BitVec.ofNat 32 argsFrame)
      (narrowed (wsBase Impl.Ffdh.X86.Exchange.args s) (wsSize Impl.Ffdh.X86.Exchange.args s) f [outR s]) := by
  have hx := narrowRd Bf.1.extra ⟨wsBase Impl.Ffdh.X86.Exchange.args s, wsSize Impl.Ffdh.X86.Exchange.args s⟩
  obtain ⟨G, Y, X, O, hy, hxx⟩ := frame_geo A (sp := s.gpr .esp - BitVec.ofNat 32 argsFrame) rfl hx
  have low := A.stackLow
  have st' : stack = 252 := rfl
  have FA : frameAt s = (s.gpr .esp).setWidth 64 - BitVec.ofNat 64 argsFrame :=
    VG.X86.Taint.sub_setWidth (by simp only [argsFrame]; omega_using [low, st'])
  exact ⟨⟨VG.Proof.Ffdh.X86.In.narrow Bf.1 hx, Bf.argsOk (wrapABI A) (Out := [outR s]) fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact A.belowOut.sub_left (Offset.sub_below _ (by decide) (by decide)), Bf.2.1⟩,
    G, Y, X, O, (wrapABI A).room, hy, hxx⟩

theorem constantTime : ConstantTime isa (Spec.Ffdh.exchangeContract abi stack).pre
    (Spec.Ffdh.exchangeContract abi stack).pub Impl.Ffdh.X86.Exchange.code := by
  intro s t tr ur sf tf S T H E F
  have A := exchangeABI_of S
  have B := exchangeABI_of T
  obtain ⟨SP, args⟩ := pub_facts H
  have hws : wsBase Impl.Ffdh.X86.Exchange.args s = wsBase Impl.Ffdh.X86.Exchange.args t := by
    show (arg s 9).setWidth 64 = (arg t 9).setWidth 64
    rw [args 9 (by decide)]
  have hwz : wsSize Impl.Ffdh.X86.Exchange.args s = wsSize Impl.Ffdh.X86.Exchange.args t := by
    show (arg s 10).toNat * 8 = (arg t 10).toNat * 8
    rw [args 10 (by decide)]
  have hpl : pLenOf Impl.Ffdh.X86.Exchange.args s = pLenOf Impl.Ffdh.X86.Exchange.args t := by
    show (arg s 4).toNat = (arg t 4).toNat
    rw [args 4 (by decide)]
  have hsy : synth Impl.Ffdh.X86.Exchange.args (arg t) = synth Impl.Ffdh.X86.Exchange.args (arg s) :=
    synth_congr (wrapABI A).below fun i hi => (args i hi).symm
  have hout : outR t = outR s := by
    show (⟨(arg t 0).setWidth 64, (arg t 1).toNat⟩ : Region) = ⟨(arg s 0).setWidth 64, (arg s 1).toNat⟩
    rw [args 0 (by decide), args 1 (by decide)]
  have hRd : Rd t = Rd s := by
    show (fun rd wr => InRegions (rd ++ wr) ((arg t 2).setWidth 64) (arg t 3).toNat ∧
        InRegions (rd ++ wr) ((arg t 7).setWidth 64) (arg t 8).toNat ∧
        InRegions (rd ++ wr) ((arg t 5).setWidth 64) (arg t 6).toNat ∧
        InRegions wr ((arg t 0).setWidth 64) (arg t 1).toNat) =
      fun rd wr => InRegions (rd ++ wr) ((arg s 2).setWidth 64) (arg s 3).toNat ∧
        InRegions (rd ++ wr) ((arg s 7).setWidth 64) (arg s 8).toNat ∧
        InRegions (rd ++ wr) ((arg s 5).setWidth 64) (arg s 6).toNat ∧
        InRegions wr ((arg s 0).setWidth 64) (arg s 1).toNat
    rw [args 0 (by decide), args 1 (by decide), args 2 (by decide), args 3 (by decide), args 5 (by decide),
      args 6 (by decide), args 7 (by decide), args 8 (by decide)]
  have hl3 : (arg t 3).toNat = (arg s 3).toNat := by rw [args 3 (by decide)]
  have hl6 : (arg t 6).toNat = (arg s 6).toNat := by rw [args 6 (by decide)]
  have hx : ∀ {x : State}, ExchangeABI x → Rd x x.rd (⟨frameAt x, argsFrame⟩ :: x.wr) := fun {x} X => by
    show InRegions (x.rd ++ _) _ _ ∧ InRegions (x.rd ++ _) _ _ ∧ InRegions (x.rd ++ _) _ _ ∧ InRegions _ _ _
    rw [X.rd, X.wr]
    exact ⟨⟨_, List.mem_cons_self .., Region.contains_self _ _⟩,
      ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), Region.contains_self _ _⟩,
      ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Region.contains_self _ _⟩,
      ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Region.contains_self _ _⟩⟩
  have hw : ∀ {x f : State} (X : ExchangeABI x) (Bf : BodyAt (Rd x) Impl.Ffdh.X86.Exchange.args x f),
      ∃ F, WP isa Impl.Ffdh.X86.Exchange.body
        (narrowed (wsBase Impl.Ffdh.X86.Exchange.args x) (wsSize Impl.Ffdh.X86.Exchange.args x) f [outR x]) F :=
    fun X Bf => ⟨_, body_ok (exAt_of X Bf).run.1 (exAt_of X Bf).dom (exAt_of X Bf).y (exAt_of X Bf).x
      (exAt_of X Bf).out (by rw [(exAt_of X Bf).run.2.2]; exact (exAt_of X Bf).room)
      (by rw [(exAt_of X Bf).run.2.2]; exact (exAt_of X Bf).hy40)
      (by rw [(exAt_of X Bf).run.2.2]; exact (exAt_of X Bf).hx40)⟩
  have ho : ∀ {x f : State}, ExchangeABI x → BodyAt (Rd x) Impl.Ffdh.X86.Exchange.args x f → outR x ∈ f.wr :=
    fun X Bf => by rw [Bf.2.2.2.1, X.wr]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  refine wrap_trace (wrapABI A) (wrapABI B) args SP (hx A) (hx B) fill_check
    (fun f Bf => WP.mono (frame_ok A f Bf.1 Bf.2.1 Bf.2.2.2.2) fun _ h => h.2.2)
    (fun f Bf => WP.mono (frame_ok B f Bf.1 Bf.2.1 Bf.2.2.2.2) fun _ h => h.2.2)
    (narrow_body (Out := [outR s]) hws hwz (fun f Bf => hw A Bf) (fun g Bg => by rw [← hout]; exact hw B Bg)
      (fun f g Bf Bg => ⟨exAt_of A Bf, ?_⟩) body_relCT
      (fun f Bf r hr => by rw [List.mem_singleton.mp hr]; exact ho A Bf)
      (fun g Bg r hr => by rw [List.mem_singleton.mp hr, ← hout]; exact ho B Bg)) E F
  have D₂ := exAt_of B Bg
  rw [hRd, ← hws, ← hwz, ← hpl, hsy, hl3, hl6, ← SP, hout] at D₂
  rw [← hws, ← hwz]
  exact D₂

end VG.Proof.Ffdh.X86.Exchange

end

end

/-! # `vg_ffdh_exchange` on i686 against its contract -/

@[expose] public section

namespace VG.Proof.Ffdh.X86.Exchange

open VG VG.X86

theorem correct (s : State) (h : (Spec.Ffdh.exchangeContract abi stack).pre s) :
    ∃ trace t, Exec isa Impl.Ffdh.X86.Exchange.code s trace t ∧ abiPreserved s t ∧
      (Spec.Ffdh.exchangeContract abi stack).post s t := by
  obtain ⟨trace, t, E, V, P⟩ := operation_ok (exchangeABI_of h)
  refine ⟨trace, t, E, P, ?_⟩
  sig_post [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argSlots, argVal, argBytes]
  rw [BitVec.setWidth_append_eq_right]
  exact V

/-- An output of 64 bytes, a domain of 128, `p_len` 64, x of one byte, y of 64 and a working space of
1056 words, apart. -/
def satState : State where
  gpr r := if r = .esp then 0x20000 else 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 0x20005 then 0x10
    else if a = 0x20008 then 64
    else if a = 0x2000d then 0x20
    else if a = 0x20010 then 128
    else if a = 0x20014 then 64
    else if a = 0x20019 then 0x40
    else if a = 0x2001c then 1
    else if a = 0x20021 then 0x30
    else if a = 0x20024 then 64
    else if a = 0x20029 then 0x90
    else if a = 0x2002c then 0x20
    else if a = 0x2002d then 4 else 0
  rd := [⟨8192, 128⟩, ⟨16384, 1⟩, ⟨12288, 64⟩]
  wr := [⟨4096, 64⟩, ⟨36864, 8448⟩, ⟨0x20004, 44⟩]

theorem satisfiable : ∃ s, (Spec.Ffdh.exchangeContract abi stack).pre s ∧ Room 8192 s := by
  refine Exists.imp (p := fun s => (Spec.Ffdh.exchangeContract abi stack).pre s ∧ s = satState)
    (fun _ ⟨h, e⟩ => ⟨h, e ▸ by decide⟩) ?_
  have a0 : arg satState 0 = 4096 := by decide
  have a1 : arg satState 1 = 64 := by decide
  have a2 : arg satState 2 = 8192 := by decide
  have a3 : arg satState 3 = 128 := by decide
  have a4 : arg satState 4 = 64 := by decide
  have a5 : arg satState 5 = 16384 := by decide
  have a6 : arg satState 6 = 1 := by decide
  have a7 : arg satState 7 = 12288 := by decide
  have a8 : arg satState 8 = 64 := by decide
  have a9 : arg satState 9 = 36864 := by decide
  have a10 : arg satState 10 = 1056 := by decide
  have e : argAddr satState 0 = 0x20004 := by decide
  have esp : satState.gpr .esp = 0x20000 := rfl
  sig_implies_sat [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argSlots, argVal, argBytes,
    stackBelow, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, e, esp, satState, Spec.Rsa.scratchWords] using satState

theorem verified : Verified target Impl.Ffdh.X86.Exchange.code (Spec.Ffdh.exchangeContract abi stack) :=
  ⟨correct, constantTime, satisfiable.imp fun _ h => h.1⟩

end VG.Proof.Ffdh.X86.Exchange

end

/-! # FFDH on i686: no instruction writes `esp` -/

@[expose] public section

namespace VG.Proof.Ffdh.X86.Shape

open VG VG.X86 VG.Proof.Mont.X86.StaticSquare

/-! Code that several functions run, checked once. -/

private theorem prepare_all : (Impl.Bignum.X86.CrtRt.prepare .wide).allInstrs noSp = true := by
  rsa_stack_shape

private theorem windowStep_all : (Impl.Bignum.X86.CrtRt.windowStep .wide).allInstrs noSp = true := by
  rsa_stack_shape

private theorem candidate_all : (Impl.Ffdh.X86.Candidate.code).allInstrs noSp = true := by
  rsa_stack_shape [prepare_all, windowStep_all]

theorem checkDomain_spSafe : (Impl.Ffdh.X86.CheckDomain.code).all (fun i => !isa.writesSp i) = true :=
  VG.Proof.Rsa.X86.RtShape.all_spSafe (by rsa_stack_shape [prepare_all, windowStep_all])

theorem checkPublic_spSafe : (Impl.Ffdh.X86.CheckPublic.code).all (fun i => !isa.writesSp i) = true :=
  VG.Proof.Rsa.X86.RtShape.all_spSafe (by rsa_stack_shape [prepare_all, windowStep_all])

theorem checkPrivate_spSafe : (Impl.Ffdh.X86.CheckPrivate.code).all (fun i => !isa.writesSp i) = true :=
  VG.Proof.Rsa.X86.RtShape.all_spSafe (by rsa_stack_shape [prepare_all, windowStep_all])

theorem exchange_spSafe : (Impl.Ffdh.X86.Exchange.code).all (fun i => !isa.writesSp i) = true :=
  VG.Proof.Rsa.X86.RtShape.all_spSafe (by rsa_stack_shape [prepare_all, windowStep_all])

theorem derivePublic_spSafe :
    (Impl.Ffdh.X86.DerivePublic.code).all (fun i => !isa.writesSp i) = true :=
  VG.Proof.Rsa.X86.RtShape.all_spSafe (by rsa_stack_shape [prepare_all, windowStep_all])

theorem paramSearch_spSafe :
    (Impl.Ffdh.X86.ParamSearch.code).all (fun i => !isa.writesSp i) = true :=
  VG.Proof.Rsa.X86.RtShape.all_spSafe (by rsa_stack_shape [prepare_all, windowStep_all, candidate_all])

private theorem cachedGenerate_all : (Impl.Ffdh.X86.Cached.Generate.code).allInstrs noSp = true := by
  rsa_stack_shape [prepare_all, windowStep_all]

theorem cachedPrecompute_spSafe :
    (Impl.Ffdh.X86.Cached.Precompute.code).all (fun i => !isa.writesSp i) = true :=
  VG.Proof.Rsa.X86.RtShape.all_spSafe (by rsa_stack_shape [prepare_all, windowStep_all])

theorem cachedSearch_spSafe :
    (Impl.Ffdh.X86.Cached.Search.code).all (fun i => !isa.writesSp i) = true :=
  VG.Proof.Rsa.X86.RtShape.all_spSafe (by rsa_stack_shape [prepare_all, windowStep_all, cachedGenerate_all])

end VG.Proof.Ffdh.X86.Shape

end

/-! # `vg_ffdh_check_private` on i686 against its contract -/

@[expose] public section

namespace VG.Proof.Ffdh.X86.CheckPrivate

open VG VG.X86

theorem correct (s : State) (h : (Spec.Ffdh.checkPrivateContract abi stack).pre s) :
    ∃ trace t, Exec isa Impl.Ffdh.X86.CheckPrivate.code s trace t ∧ abiPreserved s t ∧
      (Spec.Ffdh.checkPrivateContract abi stack).post s t := by
  obtain ⟨trace, t, E, V, P⟩ := operation_ok (checkPrivateABI_of h)
  refine ⟨trace, t, E, P, ?_⟩
  sig_post [Spec.Ffdh.checkPrivateContract, Spec.Ffdh.checkPrivateSig, abi, argSlots, argVal, argBytes]
  rw [BitVec.setWidth_append_eq_right]
  exact V

/-- A domain of 128 bytes, `p_len` 64, y of 64 bytes, x of one and a working space of 1056 words, apart. -/
def satState : State where
  gpr r := if r = .esp then 0x20000 else 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 0x20005 then 0x20
    else if a = 0x20008 then 128
    else if a = 0x2000c then 64
    else if a = 0x20011 then 0x30
    else if a = 0x20014 then 64
    else if a = 0x20019 then 0x40
    else if a = 0x2001c then 1
    else if a = 0x20021 then 0x90
    else if a = 0x20024 then 0x20
    else if a = 0x20025 then 4 else 0
  rd := [⟨8192, 128⟩, ⟨12288, 64⟩, ⟨16384, 1⟩]
  wr := [⟨36864, 8448⟩, ⟨0x20004, 36⟩]

theorem satisfiable : ∃ s, (Spec.Ffdh.checkPrivateContract abi stack).pre s ∧ Room 8192 s := by
  refine Exists.imp (p := fun s => (Spec.Ffdh.checkPrivateContract abi stack).pre s ∧ s = satState)
    (fun _ ⟨h, e⟩ => ⟨h, e ▸ by decide⟩) ?_
  have a0 : arg satState 0 = 8192 := by decide
  have a1 : arg satState 1 = 128 := by decide
  have a2 : arg satState 2 = 64 := by decide
  have a3 : arg satState 3 = 12288 := by decide
  have a4 : arg satState 4 = 64 := by decide
  have a5 : arg satState 5 = 16384 := by decide
  have a6 : arg satState 6 = 1 := by decide
  have a7 : arg satState 7 = 36864 := by decide
  have a8 : arg satState 8 = 1056 := by decide
  have e : argAddr satState 0 = 0x20004 := by decide
  have esp : satState.gpr .esp = 0x20000 := rfl
  sig_implies_sat [Spec.Ffdh.checkPrivateContract, Spec.Ffdh.checkPrivateSig, abi, argSlots, argVal, argBytes,
    stackBelow, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, e, esp, satState, Spec.Rsa.scratchWords] using satState

theorem verified : Verified target Impl.Ffdh.X86.CheckPrivate.code (Spec.Ffdh.checkPrivateContract abi stack) :=
  ⟨correct, constantTime, satisfiable.imp fun _ h => h.1⟩

end VG.Proof.Ffdh.X86.CheckPrivate

end

/-! # `vg_ffdh_check_public` on i686 against its contract -/

@[expose] public section

namespace VG.Proof.Ffdh.X86.CheckPublic

open VG VG.X86

theorem correct (s : State) (h : (Spec.Ffdh.checkPublicContract abi stack).pre s) :
    ∃ trace t, Exec isa Impl.Ffdh.X86.CheckPublic.code s trace t ∧ abiPreserved s t ∧
      (Spec.Ffdh.checkPublicContract abi stack).post s t := by
  obtain ⟨trace, t, E, V, P⟩ := operation_ok (checkPublicABI_of h)
  refine ⟨trace, t, E, P, ?_⟩
  sig_post [Spec.Ffdh.checkPublicContract, Spec.Ffdh.checkPublicSig, abi, argSlots, argVal, argBytes]
  rw [BitVec.setWidth_append_eq_right]
  exact V

/-- A domain of 128 bytes, `p_len` 64, y of 64 bytes and a working space of 1056 words, apart. -/
def satState : State where
  gpr r := if r = .esp then 0x20000 else 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 0x20005 then 0x20
    else if a = 0x20008 then 128
    else if a = 0x2000c then 64
    else if a = 0x20011 then 0x30
    else if a = 0x20014 then 64
    else if a = 0x20019 then 0x90
    else if a = 0x2001c then 0x20
    else if a = 0x2001d then 4 else 0
  rd := [⟨8192, 128⟩, ⟨12288, 64⟩]
  wr := [⟨36864, 8448⟩, ⟨0x20004, 28⟩]

theorem satisfiable : ∃ s, (Spec.Ffdh.checkPublicContract abi stack).pre s ∧ Room 8192 s := by
  refine Exists.imp (p := fun s => (Spec.Ffdh.checkPublicContract abi stack).pre s ∧ s = satState)
    (fun _ ⟨h, e⟩ => ⟨h, e ▸ by decide⟩) ?_
  have a0 : arg satState 0 = 8192 := by decide
  have a1 : arg satState 1 = 128 := by decide
  have a2 : arg satState 2 = 64 := by decide
  have a3 : arg satState 3 = 12288 := by decide
  have a4 : arg satState 4 = 64 := by decide
  have a5 : arg satState 5 = 36864 := by decide
  have a6 : arg satState 6 = 1056 := by decide
  have e : argAddr satState 0 = 0x20004 := by decide
  have esp : satState.gpr .esp = 0x20000 := rfl
  sig_implies_sat [Spec.Ffdh.checkPublicContract, Spec.Ffdh.checkPublicSig, abi, argSlots, argVal, argBytes,
    stackBelow, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
    [a0, a1, a2, a3, a4, a5, a6, e, esp, satState, Spec.Rsa.scratchWords] using satState

theorem verified : Verified target Impl.Ffdh.X86.CheckPublic.code (Spec.Ffdh.checkPublicContract abi stack) :=
  ⟨correct, constantTime, satisfiable.imp fun _ h => h.1⟩

end VG.Proof.Ffdh.X86.CheckPublic

end

/-! Ordinary instructions preserve ESP; the existing balanced symbol frame is explicit. -/

@[expose] public section
namespace VG.Proof.Ffdh.X86.VettedValidation
open VG VG.X86
open VG.Impl.Ffdh.X86.VettedValidation

theorem spSafe : code.all (fun i => !isa.writesSp i) = true := by
  have before : recognize.all (fun i => !isa.writesSp i) = true := by decide +kernel
  change (recognize.all (fun i => !isa.writesSp i) &&
    (true && (true && VG.Impl.Ffdh.X86.CheckDomain.code.all (fun i => !isa.writesSp i)))) = true
  rw [before, VG.Proof.Ffdh.X86.Shape.checkDomain_spSafe]
  rfl

end VG.Proof.Ffdh.X86.VettedValidation

end

/-!
# FFDH on x86 (32-bit), without secret residue

The postconditions of the domain, key and exchange functions read the memory
on return only within their outputs (`X86.Scrub.PostOut`): the checks not at
all, `vg_ffdh_exchange` and `vg_ffdh_derive_public` the octets at `out` and
`y` (`bytesAt_of`, `written_of`), the precomputation the words at `ctx`
(`wordsAt_of`), the searches their outputs and states. The functions with
frames and calls, as emitted (`Impl.Ffdh.X86.Fn`), zero the stack their
contracts reserve and clear the registers (`X86.Scrub.verifiedScrubbedAll`);
the two `init` functions, which call nothing and have no frame, clear the
registers (`X86.Scrub.verifiedScrubbed`).
What the scrub needs of each function's code is one Boolean, which the kernel
evaluates once, on the code's literal (`lit_decide`).
-/

@[expose] public section

namespace VG.Proof.Ffdh.X86.Scrub

open VG.X86 VG.X86.Scrub

/-- The byte `k` of a region of more than `k` bytes at `o`. -/
theorem contains_of {o : Addr} {k N : Nat} (hk : k < N) : Region.Contains ⟨o, N⟩ (o + BitVec.ofNat 64 k) 1 := by
  simp only [Region.Contains]
  rw [BitVec.add_comm o, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  have := Nat.mod_le k (2 ^ 64)
  omega_using [hk]

/-- The `n` octets at `o` read the memory only within `⟨o, N * 1⟩`, `n ≤ N`. -/
theorem bytesAt_of {m₁ m₂ : Mem} {o : Addr} {n N : Nat}
    (h : ∀ a, Region.Contains ⟨o, N * 1⟩ a 1 → m₁ a = m₂ a) (hn : n ≤ N) :
    Spec.Rsa.bytesAt m₂ o n = Spec.Rsa.bytesAt m₁ o n := by
  simp only [Spec.Rsa.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  exact (h _ (contains_of (by omega_using [this, hn]))).symm

/-- An argument word, as the function reads it (its low 32 bits), is at most
the word. -/
theorem toNat_sw_le (cs : List (String × List (BitVec 64))) (x : BitVec 64) :
    (x.setWidth (abi.withConsts cs).ptrBits).toNat ≤ x.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_le _ _

theorem written_of {m₁ m₂ : Mem} {o : Addr} {n : Nat} {r : BitVec 32} {v : Option (List Byte)}
    (e : Spec.Rsa.bytesAt m₂ o n = Spec.Rsa.bytesAt m₁ o n) (h : Spec.Rsa.written m₁ o n r v) :
    Spec.Rsa.written m₂ o n r v := by
  cases v <;> simpa only [Spec.Rsa.written, e] using h

/-- The `n` words at `o` read the memory only within `⟨o, N⟩`, `n * 8 ≤ N`. -/
theorem wordsAt_of {m₁ m₂ : Mem} {o : Addr} {n N : Nat}
    (h : ∀ a, Region.Contains ⟨o, N⟩ a 1 → m₁ a = m₂ a) (hN : n * 8 ≤ N := by omega) :
    Spec.Rsa.wordsAt m₂ o n = Spec.Rsa.wordsAt m₁ o n :=
  List.map_congr_left fun i hi => Mem.readW_congr fun t ht => by
    have := List.mem_range.mp hi
    rw [Offset.add_add]
    exact (h _ (contains_of (by simp only [Nat.reduceDiv] at ht; omega_using [hN, ht, this]))).symm

/-! ### The postconditions read only the buffers -/

theorem checkDomainOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.checkDomainContract (abi.withConsts cs) stack) (Spec.Ffdh.checkDomainSig.retBits 32) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [_, _, _, _, _], _, _, _, _, _, _, h => h

theorem checkPublicOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.checkPublicContract (abi.withConsts cs) stack) (Spec.Ffdh.checkPublicSig.retBits 32) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [_, _, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem checkPrivateOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.checkPrivateContract (abi.withConsts cs) stack) (Spec.Ffdh.checkPrivateSig.retBits 32) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [_, _, _, _, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem exchangeOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.exchangeContract (abi.withConsts cs) stack) (Spec.Ffdh.exchangeSig.retBits 32) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [out, outLen, _, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Ffdh.exchangeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      exact fun hd hp => written_of (bytesAt_of hb.1 (toNat_sw_le cs outLen)) (h hd hp)

theorem derivePublicOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.derivePublicContract (abi.withConsts cs) stack) (Spec.Ffdh.derivePublicSig.retBits 32) :=
  postOut_of_local_pre (leak := some _) (ScrubAbi.consts cs) fun
    | [y, yLen, _, _, pLen, _, _, _, _], m, m₁, m₂, r, _, hp, hb, h => by
      simp only [Spec.Ffdh.derivePublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _] _ _ m at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
      rw [bytesAt_of hb.1 (hp.2.2.1 ▸ toNat_sw_le cs yLen)]
      exact h

theorem generationPrecomputeOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.generationPrecomputeContract (abi.withConsts cs) stack)
      (Spec.Ffdh.generationPrecomputeSig.retBits 32) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [ctx, ctxLen, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Ffdh.generationPrecomputeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have := toNat_sw_le cs ctxLen
      rw [wordsAt_of hb.1]
      exact h

theorem sievedParameterSearchOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Proof.Ffdh.sievedParameterSearchAskedContract (abi.withConsts cs) stack)
      (Spec.Ffdh.parameterSearchSig.retBits 32) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [out, outLen, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Ffdh.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [bytesAt_of hb.1 (toNat_sw_le cs outLen), wordsAt_of hb.2.1, wordsAt_of hb.2.2.2.2]
      exact h

theorem cachedKeySearchOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.cachedKeySearchContract (abi.withConsts cs) stack)
      (Spec.Ffdh.cachedKeySearchSig.retBits 32) :=
  postOut_of_local_pre (leak := some _) (ScrubAbi.consts cs) fun vs m m₁ m₂ r hlen hp hb h => by
    obtain ⟨x, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 14) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨xLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨y, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨yLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨used, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 7
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain ⟨state, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 2
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp only [Spec.Ffdh.cachedKeySearchSig, Spec.Ffdh.keySearchSig, List.cons_append, List.nil_append,
      Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
    change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
    change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
    change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
    rw [bytesAt_of hb.1 (hp.2.2.1 ▸ toNat_sw_le cs xLen), bytesAt_of hb.2.1 (hp.2.2.2.1 ▸ toNat_sw_le cs yLen),
      wordsAt_of hb.2.2.2.2.2.2.1, wordsAt_of hb.2.2.1]
    exact h

/-! ### The registrations -/

-- The code as literals, callees first, so that each function's literal
-- refers to its callees' (`lit_decide` evaluates each scrub's side condition
-- on them).
materialize_code ffdhMontMulAt := Impl.Mont.X86.Sse2.atBody
materialize_code ffdhCandidate := Impl.Ffdh.X86.Candidate.code
materialize_code ffdhCachedGenerate := Impl.Ffdh.X86.Cached.Generate.code
materialize_code ffdhCheckDomain := Impl.Ffdh.X86.VettedValidation.code
materialize_code ffdhCheckPublic := Impl.Ffdh.X86.CheckPublic.code
materialize_code ffdhCheckPrivate := Impl.Ffdh.X86.CheckPrivate.code
materialize_code ffdhExchange := Impl.Ffdh.X86.Exchange.code
materialize_code ffdhDerivePublic := Impl.Ffdh.X86.DerivePublic.code
materialize_code ffdhPrecompute := Impl.Ffdh.X86.Cached.Precompute.code
materialize_code ffdhCachedSearch := Impl.Ffdh.X86.Cached.Search.code
materialize_code ffdhParamSearch := Impl.Ffdh.X86.ParamSearch.code
materialize_code ffdhKeyInit := Impl.Ffdh.X86.KeyInit.code
materialize_code ffdhParamInit := Impl.Ffdh.X86.ParamInit.code

/-- `vg_ffdh_check_domain` as emitted. -/
theorem checkDomain_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.X86.Fn.checkDomain
      (Spec.Ffdh.checkDomainContract (abi.withConsts Impl.Ffdh.X86.VettedValidation.tableConsts) (252 + 32)) 32 :=
  framedWipedOf (Ffdh.checkDomain_local _) (sat_grow (.consts _) Proof.Ffdh.X86.VettedValidation.sat) <|
    verifiedScrubbedAll (api := Spec.Ffdh.checkDomainApi)
      { code := Impl.Ffdh.X86.VettedValidation.code
        verified := Proof.Ffdh.X86.VettedValidation.verified
        spSafe := Proof.Ffdh.X86.VettedValidation.spSafe }
      (checkDomainOut 252 Impl.Ffdh.X86.VettedValidation.tableConsts)

/-- `vg_ffdh_check_public` as emitted. -/
theorem checkPublic_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.X86.Fn.checkPublic
      (Spec.Ffdh.checkPublicContract X86.abi (Proof.Ffdh.X86.stack + 48)) 32 :=
  framedWipedOf (Proof.Ffdh.checkPublic_local _) (sat_grow .plain Proof.Ffdh.X86.CheckPublic.satisfiable)
    (hN := rfl) <|
    verifiedScrubbedAll (api := Spec.Ffdh.checkPublicApi)
      { code := Impl.Ffdh.X86.CheckPublic.code
        verified := Proof.Ffdh.X86.CheckPublic.verified
        spSafe := Proof.Ffdh.X86.Shape.checkPublic_spSafe }
      (checkPublicOut _ [])

/-- `vg_ffdh_check_private` as emitted. -/
theorem checkPrivate_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.X86.Fn.checkPrivate
      (Spec.Ffdh.checkPrivateContract X86.abi (Proof.Ffdh.X86.stack + 48)) 32 :=
  framedWipedOf (Proof.Ffdh.checkPrivate_local _) (sat_grow .plain Proof.Ffdh.X86.CheckPrivate.satisfiable)
    (hN := rfl) <|
    verifiedScrubbedAll (api := Spec.Ffdh.checkPrivateApi)
      { code := Impl.Ffdh.X86.CheckPrivate.code
        verified := Proof.Ffdh.X86.CheckPrivate.verified
        spSafe := Proof.Ffdh.X86.Shape.checkPrivate_spSafe }
      (checkPrivateOut _ [])

/-- `vg_ffdh_exchange` as emitted. -/
theorem exchange_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.X86.Fn.exchange
      (Spec.Ffdh.exchangeContract X86.abi (Proof.Ffdh.X86.stack + 64)) 32 :=
  framedWipedOf (Proof.Ffdh.exchange_local _) (sat_grow .plain Proof.Ffdh.X86.Exchange.satisfiable)
    (hN := rfl) <|
    verifiedScrubbedAll (api := Spec.Ffdh.exchangeApi)
      { code := Impl.Ffdh.X86.Exchange.code
        verified := Proof.Ffdh.X86.Exchange.verified
        spSafe := Proof.Ffdh.X86.Shape.exchange_spSafe }
      (exchangeOut _ [])

/-- `vg_ffdh_derive_public` as emitted. -/
theorem derivePublic_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.X86.Fn.derivePublic
      (Spec.Ffdh.derivePublicContract X86.abi (Proof.Ffdh.X86.stack + 48)) 32 :=
  framedWipedOf (Proof.Ffdh.derivePublic_local _) (sat_grow .plain Proof.Ffdh.X86.Derive.satisfiable)
    (hN := rfl) <|
    verifiedScrubbedAll (api := Spec.Ffdh.derivePublicApi)
      { code := Impl.Ffdh.X86.DerivePublic.code
        verified := Proof.Ffdh.X86.Derive.verified
        spSafe := Proof.Ffdh.X86.Shape.derivePublic_spSafe }
      (derivePublicOut _ [])

/-- `vg_ffdh_key_generation_init` as emitted. -/
theorem keyInit_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.X86.Fn.keyInit
      (Spec.Ffdh.keyInitContract X86.abi) 32 :=
  verifiedScrubbed (api := Spec.Ffdh.keyInitApi)
    { code := Impl.Ffdh.X86.KeyInit.code
      verified := Proof.Ffdh.X86.KeyInit.verified }

/-- `vg_ffdh_generate_key_precompute` as emitted. -/
theorem generationPrecompute_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.X86.Fn.generationPrecompute
      (Spec.Ffdh.generationPrecomputeContract (abi.withConsts Proof.Ffdh.X86.Cached.Pre.pcConsts)
        (Proof.Ffdh.X86.stack + 48)) 32 :=
  framedWipedOf (Ffdh.generationPrecompute_local _) (sat_grow (.consts _) Proof.Ffdh.X86.Cached.Pre.pc_sat)
    (hN := rfl) <|
    verifiedScrubbedAll (api := Spec.Ffdh.generationPrecomputeApi)
      { code := Impl.Ffdh.X86.Cached.Precompute.code
        verified := Proof.Ffdh.X86.Cached.Pre.pc_verified
        spSafe := Proof.Ffdh.X86.Shape.cachedPrecompute_spSafe }
      (generationPrecomputeOut Proof.Ffdh.X86.stack Proof.Ffdh.X86.Cached.Pre.pcConsts)

/-- `vg_ffdh_generate_key_search_cached` as emitted. -/
theorem cachedKeySearch_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.X86.Fn.cachedKeySearch
      (Spec.Ffdh.cachedKeySearchContract X86.abi (Proof.Ffdh.X86.Cached.Search.stack + 80)) 32 :=
  framedWipedOf (Proof.Ffdh.cachedKeySearch_local _) (sat_grow .plain Proof.Ffdh.X86.Cached.Search.satisfiable)
    (hN := rfl) <|
    verifiedScrubbedAll (api := Spec.Ffdh.cachedKeySearchApi)
      { code := Impl.Ffdh.X86.Cached.Search.code
        verified := Proof.Ffdh.X86.Cached.Search.verified
        spSafe := Proof.Ffdh.X86.Shape.cachedSearch_spSafe }
      (cachedKeySearchOut _ [])

/-- `vg_ffdh_parameter_generation_init` as emitted. -/
theorem parameterInit_asked :
    VerifiedScrubbed target Impl.Ffdh.X86.Fn.parameterInit
      (Proof.Ffdh.parameterInitAskedContract X86.abi) 32 :=
  verifiedScrubbed (api := Proof.Ffdh.parameterInitAskedApi)
    { code := Impl.Ffdh.X86.ParamInit.code
      verified := Proof.Ffdh.X86.ParamInit.verified }

theorem parameterInit_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.X86.Fn.parameterInit
      (Spec.Ffdh.parameterInitContract X86.abi) 32 :=
  Proof.Ffdh.parameterInit_imp parameterInit_asked id

theorem parameterInit_public :
    Spec.Ffdh.parameterInitOut.Of X86.abi Impl.Ffdh.X86.Fn.parameterInit
      (Spec.Ffdh.parameterInitContract X86.abi) :=
  Proof.Ffdh.parameterInit_public parameterInit_asked

/-- `vg_ffdh_generate_parameters` as emitted. -/
theorem sievedParameterSearch_asked :
    VerifiedScrubbed target Impl.Ffdh.X86.Fn.sievedParameterSearch
      (Proof.Ffdh.sievedParameterSearchAskedContract (abi.withConsts Impl.RsaKeyGen.TrialTable32.consts)
        (Proof.Ffdh.X86.PSearch.stack + 48)) 32 :=
  framedWipedOf (Ffdh.sievedParameterSearchAsked_local _) (sat_grow (.consts _) Proof.Ffdh.X86.PSearch.satisfiable)
    (hN := rfl) <|
    verifiedScrubbedAll (api := Proof.Ffdh.sievedParameterSearchAskedApi)
      { code := Impl.Ffdh.X86.ParamSearch.code
        verified := Proof.Ffdh.X86.PSearch.verified
        spSafe := Proof.Ffdh.X86.Shape.paramSearch_spSafe }
      (sievedParameterSearchOut Proof.Ffdh.X86.PSearch.stack Impl.RsaKeyGen.TrialTable32.consts)

theorem sievedParameterSearch_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.X86.Fn.sievedParameterSearch
      (Spec.Ffdh.sievedParameterSearchContract (abi.withConsts Impl.RsaKeyGen.TrialTable32.consts)
        (Proof.Ffdh.X86.PSearch.stack + 48)) 32 :=
  Proof.Ffdh.sievedParameterSearch_imp sievedParameterSearch_asked id

theorem sievedParameterSearch_public :
    Spec.Ffdh.sievedParameterSearchOut.Of X86.abi Impl.Ffdh.X86.Fn.sievedParameterSearch
      (Spec.Ffdh.sievedParameterSearchContract (abi.withConsts Impl.RsaKeyGen.TrialTable32.consts)
        (Proof.Ffdh.X86.PSearch.stack + 48)) :=
  Proof.Ffdh.sievedParameterSearch_public sievedParameterSearch_asked

end VG.Proof.Ffdh.X86.Scrub
