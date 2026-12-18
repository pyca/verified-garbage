module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyTopScrub
public import VerifiedGarbage.Proof.SlhDsa.X86.KeyGenSha2
public import VerifiedGarbage.Proof.SlhDsa.X86.Sha2HashD
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.NativeTaint
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common
meta import VerifiedGarbage.Proof.SlhDsa.X86.VerifyTopScrub
meta import VerifiedGarbage.Proof.SlhDsa.X86.KeyGenSha2
meta import VerifiedGarbage.Proof.SlhDsa.X86.Sha2HashD
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Covers
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.MlKem.X86.Common

/-!
# SLH-DSA (SHA2) on x86 (32-bit): verification

`verify` of SLH-DSA-SHA2-128s (`Impl.SlhDsa.X86.FnSha2.verifyCode`) is
SHAKE's frame and checks (`Verify.verifyWith`, `VerifyTop.verifyWith_verified`)
around its body (`FnSha2.verifyBody`): SHAKE's prologue (`VerifyTop.proP_piece`),
the hash value after `PK.seed`'s block (`Sha2Mid.lean`), which gives the table
SHA2's `thash4` reads (`VerifyTop.KC`), the digest `H_msg` of the signature's
`R` (`Sha2HashD.lean`), and SHAKE's FORS and hypertree
(`VerifyTop.tail_piece`), with 100 bytes of stack. `midState` runs in the
environment `menv`, whose context is `VerifyTop.KCP` and whose free regions
are those within what the body may change, apart from the keys, the lanes
and `0 ‖ ctx_len`; `hashD` in `henv`, whose context is `VerifyTop.KC` and
whose free regions are apart from everything `KC` protects.

For any implementation `T` of SHA2's `thash4`, SHA-256's compression
function and streaming functions (`verifySha2_scrubbed_of`; for one of
SHA-256's backends, `verifySha2_scrubbed`), verification as emitted meets its
contract in constant time and returns without secret residue: its code is
its code over the stub `stubV`, with `T`'s, the compression function and the
streaming `update` and `finalize` where it calls them (`Fill`), so the kernel
evaluates what the cleanup needs of the stub once (`sideV`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifySha2

open VG VG.X86 VG.X86.Wp VG.X86.Scrub
open VG.Proof.MlKem.X86 (Piece P0 frameR)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.SlhDsa.X86.VerifyTop

/-- `SLH-DSA-SHA2-128s`. -/
abbrev P : Params := sha2_128s

theorem hP : PSV P := .inr rfl

/-! ## Two regions apart within 32-bit addresses -/

/-- Two disjoint regions within the 32-bit address space have at most
`2 ^ 32` bytes together. -/
theorem len_add {A B : BitVec 32} {m k : Nat} (hA : A.toNat + m ≤ 2 ^ 32) (hB : B.toNat + k ≤ 2 ^ 32)
    (hd : Region.Disjoint ⟨A.setWidth 64, m⟩ ⟨B.setWidth 64, k⟩) : m + k ≤ 2 ^ 32 := by
  refine Classical.byContradiction fun h => ?_
  have hA' := A.isLt
  have hB' := B.isLt
  rcases Nat.le_total A.toNat B.toNat with hle | hle
  · refine hd (B.setWidth 64) ?_ ?_
    · simp only [Region.Contains, BitVec.toNat_sub, BitVec.toNat_setWidth]; omega
    · simp only [Region.Contains, BitVec.toNat_sub, BitVec.toNat_setWidth]; omega
  · refine hd (A.setWidth 64) ?_ ?_
    · simp only [Region.Contains, BitVec.toNat_sub, BitVec.toNat_setWidth]; omega
    · simp only [Region.Contains, BitVec.toNat_sub, BitVec.toNat_setWidth]; omega

/-! ## The environment of `midState` -/

/-- What `midState` may write: regions within what the body may change, apart
from `0 ‖ ctx_len`, the keys and the lanes. -/
abbrev MFree (s₀ : State) (r : Region) : Prop :=
  (∃ R ∈ W P s₀, Region.Sub r R) ∧ Region.Disjoint ⟨at' (SA s₀) 2808, 2⟩ r ∧
    Region.Disjoint ⟨at' (SA s₀) 3168, 9472⟩ r

theorem kcp_keep {s₀ s s' : State} (hk : KCP P s₀ s) (hb : s'.gpr .ebx = s.gpr .ebx)
    (hs : s'.gpr .esp = s.gpr .esp) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) {rs : List Region}
    (hf : Frame rs s.mem s'.mem) (hfr : ∀ r ∈ rs, MFree s₀ r) : KCP P s₀ s' := by
  have keep : ∀ {o l : Nat}, 3168 ≤ o → o + l ≤ 12640 →
      bytesAt s'.mem (at' (SA s₀) o) l = bytesAt s.mem (at' (SA s₀) o) l := fun {o l} h₁ h₂ =>
    Proof.MlKem.bytesAt_frame hf (fun r hr => (hfr r hr).2.2.sub_left (Offset.sub _ h₁ h₂)) (by omega)
  have eLA : ∀ k, Layout.laneA k = 3296 + 128 * k := fun _ => rfl
  have eLB : ∀ k, Layout.laneB k = 3808 + 2208 * k := fun _ => rfl
  refine ⟨hk.ctx.step hs hrd hwr hf fun r hr => (hfr r hr).1, by rw [hb, hk.bx], ?_, ?_, fun k hk' => ?_,
    fun k hk' => ?_, ?_⟩
  · rw [keep (by decide) (by decide)]; exact hk.seed
  · rw [keep (by decide) (by decide)]; exact hk.root
  · rw [keep (by rw [eLA]; omega) (by rw [eLA]; show _ + 16 ≤ _; omega)]; exact hk.lA k hk'
  · rw [keep (by rw [eLB]; omega) (by rw [eLB]; show _ + 16 ≤ _; omega)]; exact hk.lB k hk'
  · rw [show Impl.SlhDsa.X86.Shake.oHdr = 2808 from rfl, Proof.MlKem.bytesAt_frame hf (fun r hr => (hfr r hr).2.1) (by omega)]
    exact hk.hdr

/-- A part of `scratch` apart from `0 ‖ ctx_len`, the keys and the lanes is free. -/
theorem mfree_scr {s₀ : State} {o l : Nat} (h : o + l ≤ 65536) (h₁ : 2810 ≤ o ∧ o + l ≤ 3168 ∨ 12640 ≤ o ∨ o + l ≤ 2808) :
    MFree s₀ ⟨at' (SA s₀) o, l⟩ :=
  ⟨⟨scR s₀, by simp [W], scr_part _ h⟩, Offset.disjoint _ (by omega) (by omega) (by omega),
    Offset.disjoint _ (by omega) (by omega) (by omega)⟩

/-- The 48 bytes below the body's `esp`, apart from `scratch`. -/
theorem kb_free {s₀ : State} (he : Ent P s₀) : MFree s₀ (below (E1 s₀) 48) :=
  ⟨⟨cStk P s₀, by simp [W], b40 he (by decide)⟩,
    (((cStk_scr he).sub_left (b40 he (by decide))).sub_right (scr_part _ (by decide))).symm,
    (((cStk_scr he).sub_left (b40 he (by decide))).sub_right (scr_part _ (by decide))).symm⟩

/-- The environment of `midState` in the body of verification. -/
def menv : Sha2Mid.MEnv where
  Pre := BPre P
  Pub := VPub P
  C := KCP P
  Free := MFree
  S s₀ := arg s₀ 7
  E := E1
  ebx _ h := h.bx
  esp _ h := h.ctx.sp
  keep _ h e₃ e₄ e₂ e₁ fr hs := kcp_keep h e₂ e₁ e₃ e₄ fr hs
  scrW h₀ h := h.ctx.scrW h₀.1
  nS h₀ := h₀.1.fit
  sp h₀ := by rw [E1_nat h₀.1]; have := h₀.1.sp92; omega
  stkFree h₀ := kb_free h₀.1
  stkScr h₀ := (cStk_scr h₀.1).sub_left (b40 h₀.1 (by decide))
  midFree _ := mfree_scr (by decide) (.inr (.inr (by decide)))
  blkFree _ := mfree_scr (by decide) (.inr (.inl (by decide)))
  pub _ _ hq := ⟨hq.args 7 (by decide), by simp only [E1, hq.esp]⟩

/-! ## The environment of `hashD` -/

/-- What `hashD` may write: regions within what the body may change, apart
from everything `KC` protects. -/
abbrev HFree (s₀ : State) (r : Region) : Prop :=
  (∃ R ∈ W P s₀, Region.Sub r R) ∧ ∀ o l, KP P.n o l → Region.Disjoint ⟨at' (SA s₀) o, l⟩ r

theorem hfree_scr {s₀ : State} {o l : Nat} (h : o + l ≤ 65536) (h₁ : 12640 ≤ o) : HFree s₀ ⟨at' (SA s₀) o, l⟩ :=
  ⟨⟨scR s₀, by simp [W], scr_part _ h⟩, fun o' l' hk => by
    have := hk.le (by decide); exact Offset.disjoint _ (by omega) (by omega) (by omega)⟩

/-- The environment of `hashD` in the body of verification. -/
def henv : Sha2Hash.HEnv where
  Pre := BPre P
  Pub := VPub P
  C := KC P
  Free := HFree
  S s₀ := arg s₀ 7
  E := E1
  A := arg
  ebx _ h := h.bx
  esp _ h := h.ctx.sp
  keep _ h e₃ e₄ e₂ e₁ fr hs := h.step (by decide) e₂ e₁ e₃ e₄ fr (fun r hr => (hs r hr).1) fun r hr => (hs r hr).2
  scrW h₀ h := h.ctx.scrW h₀.1
  nS h₀ := h₀.1.fit
  workFree _ h₁ h₂ := hfree_scr (by have : Impl.SlhDsa.X86.Sha2.oHs = 36864 := rfl; simp only [Sha2Hash.hashLen] at h₂; omega)
    (by have : Impl.SlhDsa.X86.Sha2.oHs = 36864 := rfl; omega)
  sp h₀ := by rw [E1_nat h₀.1]; have := h₀.1.sp92; omega
  stkFree {s₀} h₀ := ⟨⟨cStk P s₀, by simp [W], b40 h₀.1 (by decide)⟩, fun o l hk => kp_stk h₀.1 hk (b40 h₀.1 (by decide))⟩
  stkScr h₀ := (cStk_scr h₀.1).sub_left (b40 h₀.1 (by decide))
  argIn h₀ h i hi := by rw [XmssT.addr_arg]; exact h.ctx.argIn h₀.1 hi
  argV h₀ h i hi := by rw [XmssT.addr_arg]; exact h.ctx.arg h₀.1 hi
  pub _ _ hq := ⟨hq.args 7 (by decide), by simp only [E1, hq.esp], hq.args⟩

/-! ## The pieces -/

section Pieces
variable {f : Impl.SlhDsa.X86.Sha2.Fns}

/-- `midState`: the table SHA2's `thash4` reads, from `KCP` to `KC`. -/
theorem mid_piece (hv : Verified X86.target f.cCode Proof.Sha256.compressX86) (hsp : NoSp f.cCode)
    (hst : stackUse f.cCode = 0) :
    Piece (BPre P) (VPub P) (KCP P) (KC P) (Impl.SlhDsa.X86.Sha2.midState P f) :=
  (menv.midState_piece16 (p := P) rfl hv hsp hst (K := fun _ _ => True) (fun _ _ _ _ _ _ _ => trivial)
    (PK := seedB P) (fun s₀ _ => seedB_length P s₀) (fun _ _ _ hc => hc.seed)).mono
    (fun _ _ _ h => ⟨h, trivial⟩) fun _ _ _ h => h.1.kc (by rw [famOf_sha2 rfl]; exact h.2.2)

theorem sig_sub {s₀ : State} (h₀ : BPre P s₀) : Region.Sub ⟨(arg s₀ 5).setWidth 64, 16⟩ (sigRg s₀) :=
  Region.sub_prefix (by rw [h₀.2.2]; decide)

/-- The part of the stack the calls use is apart from an input the contract
gives apart from its stack. -/
theorem kb_in {s₀ : State} (he : Ent P s₀) {r : Region} (hr : (sStk s₀ (vstk P)).Disjoint r) :
    (below (E1 s₀) 48).Disjoint r :=
  he.stkD hr (subT (b40 he (by decide)) he.cStkSub)

/-- `R`, the signature's first 16 bytes. -/
theorem r_ok : henv.PieceOk (.mem (Impl.SlhDsa.X86.argAt 5)) 16 (fun s₀ => arg s₀ 5) (rB P) where
  mv := henv.mv_arg (by decide) (by decide) (i := 5) (by decide)
  tt _ := rfl
  len := by decide
  pubD _ _ _ _ hq := hq.args 5 (by decide)
  fit _ h₀ := by have := h₀.1.pre.nSig; rw [h₀.2.2] at this; have : 16 ≤ P.sigLen := (by decide); omega
  dst _ h₀ := (h₀.1.pre.sigScr.sub_left (sig_sub h₀)).sub_right (scr_part _ (by decide))
  dwk _ h₀ := (h₀.1.pre.sigScr.sub_left (sig_sub h₀)).sub_right (scr_part _ (by decide))
  dkb _ h₀ := (kb_in h₀.1 h₀.1.pre.kSig).sub_right (sig_sub h₀)
  cov s₀ s h₀ hk := Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨sigRg s₀, List.mem_append_left _ (by rw [hk.ctx.rd, h₀.1.pre.rd]; simp), 0, by simp,
      by show 0 + 16 ≤ (arg s₀ 6).toNat; rw [h₀.2.2]; decide⟩
  vlen _ _ := Proof.MlKem.bytesAt_length _ _ _
  val _ _ h₀ hk := rB_eq h₀.1 h₀.2.2 hk.ctx

/-- The context string. -/
theorem ctx_ok : henv.DataOk 3 4 ctxB where
  fit _ h₀ := h₀.1.pre.nCtx
  dst _ h₀ := h₀.1.pre.ctxScr.sub_right (scr_part _ (by decide))
  dwk _ h₀ := h₀.1.pre.ctxScr.sub_right (scr_part _ (by decide))
  dkb _ h₀ := kb_in h₀.1 h₀.1.pre.kCtx
  cov s₀ s h₀ hk := Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨ctxRg s₀, List.mem_append_left _ (by rw [hk.ctx.rd, h₀.1.pre.rd]; simp), 0,
      by show (arg s₀ 3).setWidth 64 = (arg s₀ 3).setWidth 64 + BitVec.ofNat 64 0; simp,
      by show 0 + (arg s₀ 4).toNat ≤ (arg s₀ 4).toNat; omega⟩
  vlen _ _ := Proof.MlKem.bytesAt_length _ _ _
  val _ _ h₀ hk := hk.ctx.ctx h₀.1

/-- The message. -/
theorem msg_ok : henv.DataOk 1 2 msgB where
  fit _ h₀ := h₀.1.pre.nMsg
  dst _ h₀ := h₀.1.pre.msgScr.sub_right (scr_part _ (by decide))
  dwk _ h₀ := h₀.1.pre.msgScr.sub_right (scr_part _ (by decide))
  dkb _ h₀ := kb_in h₀.1 h₀.1.pre.kMsg
  cov s₀ s h₀ hk := Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨msgRg s₀, List.mem_append_left _ (by rw [hk.ctx.rd, h₀.1.pre.rd]; simp), 0,
      by show (arg s₀ 1).setWidth 64 = (arg s₀ 1).setWidth 64 + BitVec.ofNat 64 0; simp,
      by show 0 + (arg s₀ 2).toNat ≤ (arg s₀ 2).toNat; omega⟩
  vlen _ _ := Proof.MlKem.bytesAt_length _ _ _
  val _ _ h₀ hk := hk.ctx.msg h₀.1

/-- The message has room for the formatted message's other bytes: it is apart from `scratch`. -/
theorem len_ok {s₀ : State} (h₀ : BPre P s₀) : 50 + (arg s₀ 4).toNat + (arg s₀ 2).toNat < 2 ^ 32 := by
  have h := len_add h₀.1.pre.nMsg h₀.1.pre.nScr h₀.1.pre.msgScr
  have := h₀.2.1
  simp only [scrLen, scratchWords] at h
  omega

/-- `H_msg` of the signature's `R`, `PK.seed`, `PK.root` and `M′`, from `KC`. -/
theorem hash_piece (hH : Proof.Pbkdf2.Stream.X86.HashOK f.hs) (hS : f.hs.S = 96) (hWb : hH.Wb ≤ 160)
    (hF : f.hs.F = 32) (hD : f.hs.D = 32) (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x) :
    Piece (BPre P) (VPub P) (KC P)
      (fun s₀ s => KC P s₀ s ∧ bytesAt s.mem (at' (SA s₀) Layout.oDigest) P.m = digOf P s₀)
      (Impl.SlhDsa.X86.Sha2.hashD P f Impl.SlhDsa.X86.Verify.vSig) := by
  have eD : Layout.oDigest = 30304 := rfl
  have h := henv.hashD_piece hH hS hWb (p := P) rfl (f := f) rfl hF hD hhash (K := fun _ _ => True)
    (fun _ _ _ _ _ _ _ => trivial) (i := 5) (by decide) (Rv := rB P) (Seed := seedB P) (Root := rootB P)
    (Hdr := hdrB) (Ctx := ctxB) (Msg := msgB) r_ok (by taint_decide)
    (fun _ h₀ => (h₀.1.pre.sigScr.sub_left (sig_sub h₀)).sub_right (scr_part _ (by decide)))
    (fun s₀ _ => seedB_length P s₀) (fun s₀ _ => rootB_length P s₀) (fun _ _ _ hk => hk.seed)
    (fun _ _ _ hk => hk.root)
    (henv.pieceOk_scr (o := Impl.SlhDsa.X86.Shake.oHdr) (l := 2) (.inl (by decide)) (by decide) (fun _ _ => rfl)
      fun _ _ _ hk => hk.hdr)
    ctx_ok msg_ok (fun _ h₀ => len_ok h₀)
    (fun _ _ o l h₁ h₂ => hfree_scr (by have : Impl.SlhDsa.X86.Sha2.oMb = 37216 := rfl; omega)
      (by have : Impl.SlhDsa.X86.Sha2.oKp = 37120 := rfl; omega))
    (fun _ _ => hfree_scr (by rw [eD]; decide) (by rw [eD]; decide))
  refine h.mono (fun _ _ _ h => ⟨h, trivial⟩) fun s₀ s _ h => ⟨h.1, ?_⟩
  have e : bytesAt s.mem (at' (SA s₀) Layout.oDigest) 32 = _ := h.2.2
  rw [← bytesAt_take' _ _ (show P.m ≤ 32 by decide), e, digOf,
    Sha2Hash.hMsg_eq rfl rfl (by decide) (by decide)]

end Pieces

/-! ## The whole function -/

section Whole
variable {f : Impl.SlhDsa.X86.Sha2.Fns} {g : Impl.SlhDsa.X86.Verify.VFns}

/-- The body of verification: the prologue, `midState`, the digest and SHAKE's tail. -/
theorem body_piece (hv : Verified X86.target f.cCode Proof.Sha256.compressX86) (hsp : NoSp f.cCode)
    (hst : stackUse f.cCode = 0)
    (hH : Proof.Pbkdf2.Stream.X86.HashOK f.hs) (hS : f.hs.S = 96) (hWb : hH.Wb ≤ 160)
    (hF : f.hs.F = 32) (hD : f.hs.D = 32) (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
    {stk : Nat} (hstk : stk ≤ 72)
    (hvF : Verified X86.target (Impl.SlhDsa.X86.Verify.forsPk P f.toFns) (forsPkContract P stk))
    (hspF : NoSp (Impl.SlhDsa.X86.Verify.forsPk P f.toFns))
    (hsuF : stackUse (Impl.SlhDsa.X86.Verify.forsPk P f.toFns) ≤ stk)
    (hvX : Verified X86.target (Impl.SlhDsa.X86.Verify.xmssPk P f.toFns) (xmssPkContract P stk))
    (hspX : NoSp (Impl.SlhDsa.X86.Verify.xmssPk P f.toFns))
    (hsuX : stackUse (Impl.SlhDsa.X86.Verify.xmssPk P f.toFns) ≤ stk) :
    Piece (BPre P) (VPub P) (fun s₀ s => Ctx P s₀ s) (Out P) (Impl.SlhDsa.X86.FnSha2.verifyBody P f g) :=
  (Piece.seq (proP_piece hP) (Piece.seq (mid_piece hv hsp hst) (Piece.seq (hash_piece hH hS hWb hF hD hhash)
    (tail_piece hP (by show stk + 28 ≤ 100; omega) hvF hspF hsuF hvX hspX hsuX)))).mono
    (fun _ _ _ h => h) fun _ _ h₀ h => ⟨h.1.ctx, by rw [h.2, res_of h₀.2]⟩

/-- A call in a frame of its arguments, which `pop` drops into `eax`. -/
theorem frame_nosp {rs : List Reg} {nm : String} {c : Prog isa} {k : Nat} (hc : NoSp c) :
    NoSp (.frame (.push rs) (.call nm c) (.pop .eax k)) := fun i hi => by
  simp only [VG.instrs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | hi) | rfl
  · rfl
  · exact hc i hi
  · rfl

theorem sInit_nosp (hI : NoSp f.hs.initC) : NoSp (Impl.SlhDsa.X86.Sha2.sInit f) :=
  NoSp.seq (nosp_list (by kernel_rfl)) (frame_nosp hI)

theorem sUpd_nosp {cnt src len : List Instr} (hb : NoSp (.block (Impl.SlhDsa.X86.Sha2.updBlk cnt src len)))
    (hU : NoSp f.hs.updC) : NoSp (Impl.SlhDsa.X86.Sha2.sUpd f cnt src len) :=
  NoSp.seq hb (frame_nosp hU)

theorem sFin_nosp {cnt dst : List Instr} (hb : NoSp (.block (Impl.SlhDsa.X86.Sha2.finBlk cnt dst)))
    (hF : NoSp f.hs.finC) : NoSp (Impl.SlhDsa.X86.Sha2.sFin f cnt dst) :=
  NoSp.seq hb (frame_nosp hF)

/-- The digest writes `esp` only by frames and calls. -/
theorem hashD_nosp (hI : NoSp f.hs.initC) (hU : NoSp f.hs.updC) (hF : NoSp f.hs.finC) :
    NoSp (Impl.SlhDsa.X86.Sha2.hashD P f Impl.SlhDsa.X86.Verify.vSig) := by
  simp only [Impl.SlhDsa.X86.Sha2.hashD, Impl.SlhDsa.X86.Sha2.hashM, Impl.SlhDsa.X86.Sha2.sPieces]
  refine NoSp.seq (NoSp.seq (sInit_nosp hI) (NoSp.seq (sUpd_nosp ?_ hU) (NoSp.seq (sUpd_nosp ?_ hU)
    (NoSp.seq (sUpd_nosp ?_ hU) (NoSp.seq (sUpd_nosp ?_ hU) (NoSp.seq (sUpd_nosp ?_ hU)
      (NoSp.seq (sUpd_nosp ?_ hU) (sFin_nosp ?_ hF)))))))) (NoSp.seq ?_ (NoSp.seq ?_
        (NoSp.seq (sInit_nosp hI) (NoSp.seq (sUpd_nosp ?_ hU) (sFin_nosp ?_ hF)))))
  all_goals exact nosp_list (by kernel_rfl)

theorem body_nosp (hsp : NoSp f.cCode) (hH : Proof.Pbkdf2.Stream.X86.HashOK f.hs)
    (hspF : NoSp (Impl.SlhDsa.X86.Verify.forsPk P f.toFns)) (hspX : NoSp (Impl.SlhDsa.X86.Verify.xmssPk P f.toFns)) :
    NoSp (Impl.SlhDsa.X86.FnSha2.verifyBody P f g) :=
  NoSp.seq (blocks hP).pro (NoSp.seq (Sha2Mid.midState_nosp rfl hsp)
    (NoSp.seq (hashD_nosp hH.initSp hH.updSp hH.finSp) (tail_nosp hP hspF hspX)))

/-- `vg_slhdsa_sha2_128s_verify` as emitted, from the compression function's,
the streaming functions', `forsPk`'s and `xmssPk`'s `Verified`. -/
theorem verifySha2_scrubbed_of (module name : String)
    (hv : Verified X86.target f.cCode Proof.Sha256.compressX86) (hsp : NoSp f.cCode)
    (hst : stackUse f.cCode = 0)
    (hH : Proof.Pbkdf2.Stream.X86.HashOK f.hs) (hS : f.hs.S = 96) (hWb : hH.Wb ≤ 160)
    (hF : f.hs.F = 32) (hD : f.hs.D = 32) (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
    {stk : Nat} (hstk : stk ≤ 72)
    (hvF : Verified X86.target (Impl.SlhDsa.X86.Verify.forsPk P f.toFns) (forsPkContract P stk))
    (hspF : NoSp (Impl.SlhDsa.X86.Verify.forsPk P f.toFns))
    (hsuF : stackUse (Impl.SlhDsa.X86.Verify.forsPk P f.toFns) ≤ stk)
    (hvX : Verified X86.target (Impl.SlhDsa.X86.Verify.xmssPk P f.toFns) (xmssPkContract P stk))
    (hspX : NoSp (Impl.SlhDsa.X86.Verify.xmssPk P f.toFns))
    (hsuX : stackUse (Impl.SlhDsa.X86.Verify.xmssPk P f.toFns) ≤ stk)
    (hs : scrubFSide (Impl.SlhDsa.X86.FnSha2.verifyCode P f g) [] 100 = true) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.FnSha2.verifySha2 P f g) ((verifyApi P module name).contract X86.abi 100)
      32 :=
  verifiedScrubbedAll (api := verifyApi P module name)
    { code := Impl.SlhDsa.X86.FnSha2.verifyCode P f g
      verified := verifyWith_verified hP (body_nosp hsp hH hspF hspX)
        (body_piece hv hsp hst hH hS hWb hF hD hhash hstk hvF hspF hsuF hvX hspX hsuX)
      spSafe := writesSp_of_noSp (verifyWith_nosp (body_nosp hsp hH hspF hspX)) }
    (by exact verifyOut P _) hs

/-- The code as emitted never writes `esp` itself. -/
theorem verifySha2Fn_spSafe (hsp : NoSp f.cCode) (hH : Proof.Pbkdf2.Stream.X86.HashOK f.hs)
    (hspF : NoSp (Impl.SlhDsa.X86.Verify.forsPk P f.toFns)) (hspX : NoSp (Impl.SlhDsa.X86.Verify.xmssPk P f.toFns)) :
    (Impl.SlhDsa.X86.FnSha2.verifySha2 P f g).all (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (writesSp_of_noSp (verifyWith_nosp (body_nosp hsp hH hspF hspX)))

end Whole

/-! ## Over any `thash4` and SHA-256 backend -/

/-- The functions verification calls with an empty `thash4`, compression
function and streaming `update` and `finalize`, by names of the stub's own. -/
def stubF : Impl.SlhDsa.X86.Sha2.Fns :=
  ⟨KeyGen.stubFns, "c", .block [], Proof.Sha256.X86.Variants.hmacHash "" (.block []) (.block [])⟩

/-- Verification over the stub, whose cleanup's side condition the kernel evaluates. -/
def stubV : Prog isa := Impl.SlhDsa.X86.FnSha2.verifyCode P stubF stubG

theorem sideV : scrubFSide stubV [] 64 = true := by lit_decide

open KeyGenSha2 (fnsOf)

/-- What the cleanup needs of verification's code over `T` and `b`, from the stub's. -/
theorem verify_side (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) (set : String) :
    scrubFSide (Impl.SlhDsa.X86.FnSha2.verifyCode P (fnsOf T b set) (Impl.SlhDsa.X86.FnSha2.vfnsOf set T.sfx)) [] 100 =
      true := by
  have hT : calleeSide T.code 36 = true := T.sideMax
  have hT1 : calleeSide T.code1 36 = true := T.sideMax1
  have hc : calleeSide b.cmpC 36 = true := calleeSide_of_eq b.cmpStack b.cmpScrub
  have hu : calleeSide b.stream.upd 36 = true := calleeSide_of_le b.stream.updSU b.updScrub
  have hf : calleeSide b.stream.fin 36 = true := calleeSide_of_le b.stream.finSU b.finScrub
  exact scrubFSide_of_fill (n := 36) (m := 64) (a := stubV) (by unfold stubV; fill_calls) sideV

/-- `vg_slhdsa_sha2_128s_verify` as emitted, over any implementation `T` of
SHA2's `thash4` and SHA-256's backend `b`, meets its contract in constant time
and returns without secret residue. -/
theorem verifySha2_scrubbed (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    VerifiedScrubbed X86.target
      (Impl.SlhDsa.X86.FnSha2.verifySha2 P (fnsOf T b "128s") (Impl.SlhDsa.X86.FnSha2.vfnsOf "128s" T.sfx))
      (verifySha2_128sApi.contract X86.abi 100) 32 := by
  have := InstSha2.stack_le T
  exact verifySha2_scrubbed_of "slhdsa_sha2_128s" "SLH-DSA-SHA2-128s" b.cmp b.cmpSp b.cmpStack
    (Proof.Pbkdf2.Stream.X86.sha256OK b.stream) rfl (Nat.le_refl _) rfl rfl (fun _ => rfl) (stk := T.stack + 36)
    (by omega) (InstSha2.forsPk_verified T "128s") (InstSha2.forsPk_nosp T "128s") (InstSha2.forsPk_stackUse T "128s")
    (InstSha2.xmssPk_verified T "128s") (InstSha2.xmssPk_nosp T "128s") (InstSha2.xmssPk_stackUse T "128s")
    (verify_side T b "128s")

theorem verifySha2_spSafe (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    (Impl.SlhDsa.X86.FnSha2.verifySha2 P (fnsOf T b "128s") (Impl.SlhDsa.X86.FnSha2.vfnsOf "128s" T.sfx)).all
      (fun i => !isa.writesSp i) = true :=
  verifySha2Fn_spSafe b.cmpSp (Proof.Pbkdf2.Stream.X86.sha256OK b.stream) (InstSha2.forsPk_nosp T "128s")
    (InstSha2.xmssPk_nosp T "128s")

end VG.Proof.SlhDsa.X86.VerifySha2
