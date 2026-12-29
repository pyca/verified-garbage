module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.SignSha2CT
public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyTopCTTop
public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyTopVerified
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsBase
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsCorrect
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.SignSha2CT
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyTopCTTop
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyTopVerified
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsBase
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsCorrect

/-!
# SLH-DSA-SHA2-128s on x86-64, `verify`: the frame's body

Untrusted: everything here is checked by Lean. The prologue, SHAKE's
without the table (`pro_okT`) and the hash value after `PK.seed`'s block
(`pro2Blk_ok`, `pro2Call_ok`); the frame as the hashes of the message see it
(`verifyEnv`); the digest, `H_msg` with `R` the signature's first bytes
(`hashDV_ok`); then what every family shares (`vrest_ok`): the body
(`vbody2_ok`), and the same in two runs (`vbody2_ct`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.VerifyTop

open VG VG.X86_64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout copyWords)
open VG.Impl.SlhDsa.X86_64.Shake (oKgSave seedLanes stk)
open VG.Impl.SlhDsa.X86_64.Sha2 (oMid oBlk oCScr oHs midCall midPrep verifyPro)
open VG.Proof.SlhDsa.X86_64.KeyGenSha2 (h0Byte blkByte midRaw_ok midCall_ok midCall_pre)
open VG.Proof.SlhDsa.X86_64.Sha2Hash (HEnv argW workR)
open VG.Proof.Sha256 (md)
open VG.Proof.MdStream.X86_64 (CalleeOk compressK)
open VG.Proof.Pbkdf2.Md.X86_64.Calls (StreamOK)

/-- Parts of `scratch` past the saved registers. -/
theorem free_top {L : VL} (hL : L.Ok) {o l : Nat} (h₁ : 34128 ≤ o) (h₂ : o + l ≤ 65536) : Free L ⟨at' L.S o, l⟩ := by
  have hn := hL.n32
  refine .inl ⟨hL.scr_sub (by omega), fun q hq => ?_⟩
  simp only [VL.prot, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_range] at hq
  rcases hq with ((rfl | rfl | rfl | rfl) | ⟨k, hk, rfl | rfl⟩)
  · exact Levels.disj_scr L.S (by omega) (by omega) (by omega)
  · exact Levels.disj_scr L.S (by simp only [Layout.oPkSeed, Layout.oKeys]; omega) (by omega)
      (by simp only [Layout.oPkSeed, Layout.oKeys]; omega)
  · exact Levels.disj_scr L.S (by simp only [Layout.oPkRoot, Layout.oKeys]; omega) (by omega)
      (by simp only [Layout.oPkRoot, Layout.oKeys]; omega)
  · exact Levels.disj_scr L.S (by rw [show oKgSave = 34080 from rfl]; omega) (by omega)
      (by rw [show oKgSave = 34080 from rfl]; omega)
  · exact Levels.disj_scr L.S (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega) (by omega)
      (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega)
  · exact Levels.disj_scr L.S (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega) (by omega)
      (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega)

/-! ## The prologue -/

theorem verifyPro_eq (p : Params) : (verifyPro p).straight = proCodeT p [] ++ midPrep p := by
  simp only [verifyPro, proCodeT, Impl.SlhDsa.X86_64.Shake.seedCall, midCall, Code.straight, List.append_assoc, List.nil_append, List.cons_append]

theorem verifyPro_nm (p : Params) :
    (verifyPro p).allInstrs (fun i => !loadsMxcsr i) = true := by
  simp [Code.allInstrs_eq, instrs, verifyPro, midCall, midPrep, Impl.SlhDsa.X86_64.Shake.seedCall,
    Impl.SlhDsa.X86_64.Shake.kgSave, seedLanes, copyWords,
    List.all_flatMap, List.all_map, loadsMxcsr]

variable {L : VL} {g : Reg → BitVec 64} {m₀ : Mem}

/-- After SHA2's prologue: `Ctx0`, the compression function's arguments,
and its block. -/
abbrev Pro2 (L : VL) (g : Reg → BitVec 64) (m₀ : Mem) (t : State) : Prop :=
  Ctx0 L g m₀ t ∧ t.gpr .rdi = at' L.S oMid ∧ t.gpr .rsi = at' L.S oBlk ∧ t.gpr .rdx = 1 ∧
    t.gpr .rcx = at' L.S oCScr ∧ Thash4Sha2.Cont t.mem (at' L.S oMid) h0Byte 32 ∧
    Thash4Sha2.Cont t.mem (at' L.S oBlk) (blkByte (bytesAt m₀ L.pk L.n)) 64

theorem pro2Blk_ok {p : Params} (hL : L.Ok) (hn : L.n = p.n) (h16 : p.n = 16) {u : State}
    (hu : Pushed L g m₀ u) : WP isa (verifyPro p) u (Pro2 L g m₀) := by
  have hn16 : L.n = 16 := hn.trans h16
  have o' : oMid = 1600 := rfl
  have ob : oBlk = 30560 := rfl
  refine wp_flat hL hu.rd hu.wr hu.rsp (Q' := Pro2 L g m₀) rfl (Setup.verifyPro_inl p) ?_
    fun _ hv u' ⟨h0, a, b, c, d, c1, c2⟩ => ⟨h0.patch hL hv u', a, b, c, d,
      KeyGenSha2.cont_patch hL.below8_scr (by omega) c1 hv u', KeyGenSha2.cont_patch hL.below8_scr (by omega) c2 hv u'⟩
  rw [verifyPro_eq]
  refine WP.block_append (WP.mono (pro_okT hL hn (tbl := []) (Tb := fun _ => True)
    (fun _ _ _ => WP.block_nil ⟨fun _ _ => rfl, rfl, rfl, trivial, Frame.refl _ _⟩) (fun _ _ _ _ => trivial) hu)
    fun t ⟨h0, _⟩ => ?_)
  have hkey := h0.kSeed
  rw [hn16] at hkey
  refine WP.mono (midRaw_ok h16 h0.rbx (by rw [h0.wr]; simp) (by simp [bytesAt]) hkey)
    fun u ⟨hr, hwr, gk, F, a1, a2, a3, a4, c1, c2⟩ => ⟨Ctx0.of_frame hL h0 hr hwr
      (gk _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (gk _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (fun r hr' _ _ => gk r (by intro e; subst e; revert hr'; decide) (by intro e; subst e; revert hr'; decide)
        (by intro e; subst e; revert hr'; decide) (by intro e; subst e; revert hr'; decide)
        (by intro e; subst e; revert hr'; decide)) F fun r hr' => ?_, a1, a2, a3, a4, c1, by rw [hn16]; exact c2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl
  · exact .inr (Offset.sub L.S (by omega) (by omega))
  · exact .inl (free_hi hL (by decide) (by omega))

theorem pro2Call_ok (hL : L.Ok) (hn16 : L.n = 16) (hfam : L.fam = .sha2) {so : Nat} (hso : so ≤ 560)
    {name : String} {code : Prog isa} (hc : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md code)
    {t₁ : State} (h₁ : Pro2 L g m₀ t₁) : WP isa (.call name code) t₁ (Ctx L g m₀) := by
  have o' : oMid = 1600 := rfl
  have oc : oCScr = 30624 := rfl
  have hst := hL.st16
  have hpkl : (bytesAt m₀ L.pk L.n).length = 16 := by simp [bytesAt, hn16]
  have dS8 : (below L.SP 8).Disjoint ⟨L.S, 2 ^ 16⟩ := by
    rw [below_SP (by omega)]
    exact hL.cs_scr.sub_left (Offset.sub_base _ (by omega))
  obtain ⟨h0, hdi, hsi, hdx, hcx, c0, cb⟩ := h₁
  refine midCall_ok hso hc (by rw [h0.wr]; simp) (by rw [h0.rsp]; exact dS8)
    hdi hsi hdx hcx hpkl c0 cb fun u' r' w' cs' f' mt' => Ctx.of0 (Ctx0.of_frame hL h0 r' w' (cs' _ (by decide))
      (cs' _ (by decide)) (fun r hr _ _ => cs' r hr) f' fun r hr => ?_) (by rw [hfam]; exact mt')
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .inr (Offset.sub L.S (by omega) (by omega))
  · exact .inl (free_hi hL (by decide) (by omega))
  · rw [h0.rsp]; exact .inl (free_below hL (by omega))

/-! ## The frame, as the hashes see it -/

theorem below16_cs (hL : L.Ok) : Region.Sub (below L.SP 16) L.CS := by
  have := hL.st16
  rw [below_SP (by omega)]; exact Offset.sub_base _ (by omega)

/-- The frame of `verify` in `Ctx L g m₀`, for the `g` and `m₀` of `G`. -/
def verifyEnv (L : VL) (hL : L.Ok) (G : (Reg → BitVec 64) → Mem → Prop) : HEnv where
  S := L.S
  SP := L.SP
  C t := ∃ g m₀, G g m₀ ∧ Ctx L g m₀ t
  Free := Free L
  rsp := fun ⟨_, _, _, hc⟩ => hc.rsp
  rbx := fun ⟨_, _, _, hc⟩ => hc.rbx
  slotIn := fun ⟨_, _, _, hc⟩ _ hf => hc.inFr hf
  regs := fun ⟨g, m₀, hG, hc⟩ hrd hwr hm hcs => ⟨g, m₀, hG, hc.regs hrd hwr hm hcs⟩
  call := fun ⟨g, m₀, hG, hc⟩ hrd hwr hcs hf hrs => ⟨g, m₀, hG, hc.of_frame hL hrd hwr (hcs _ (by decide))
    (hcs _ (by decide)) (fun r hr _ _ => hcs r hr) hf hrs⟩
  wk := fun ⟨_, _, _, hc⟩ => hc.inScr
  workFree h₁ h₂ := free_top hL (by simp only [oHs] at h₁; omega) (by simp only [oHs] at h₂; omega)
  stkFree := free_below hL (by have := hL.st16; omega)
  stkWork := (hL.cs_scr.sub_left (below16_cs hL)).sub_right (hL.scr_sub (by simp only [oHs]; omega))
  stkScr := hL.cs_scr.sub_left (below16_cs hL)
  nS := hL.nS
  slot d := L.vals.getD (d / 8) 0
  slotOk := fun ⟨_, _, _, hc⟩ j h1 h9 => by
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hc.pScr, hc.pSig, hc.pSigL, hc.pCtxLen, hc.pCtx, hc.pLen, hc.pMsg, hc.pKey]

/-- One run's frame. -/
abbrev verifyEnv1 (L : VL) (hL : L.Ok) (g : Reg → BitVec 64) (m₀ : Mem) : HEnv :=
  verifyEnv L hL fun g' m₀' => g' = g ∧ m₀' = m₀

theorem verifyEnv1_of {hL : L.Ok} {t : State} (h : Ctx L g m₀ t) : (verifyEnv1 L hL g m₀).C t :=
  ⟨g, m₀, ⟨rfl, rfl⟩, h⟩

theorem verifyEnv1_ctx {hL : L.Ok} {t : State} (h : (verifyEnv1 L hL g m₀).C t) : Ctx L g m₀ t := by
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h; exact h

section
variable (hL : L.Ok) (G : (Reg → BitVec 64) → Mem → Prop)

include hL in
theorem vk16 {r : Region} (h : L.STK.Disjoint r) : Region.Disjoint (below L.SP 16) r :=
  h.sub_left fun a ha => Region.sub_prefix (base := L.B) (by omega : L.st + 8 ≤ L.st + 80) a (below16_cs hL a ha)

theorem venv_hdr : (verifyEnv L hL G).Piece .sp 2 L.SP :=
  ⟨trivial, fun _ _ => rfl, by decide,
    fun _ ⟨_, _, _, hc'⟩ => Covers.right (Covers.of_sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨L.FR, by rw [hc'.wr]; simp, 0, by simp, by show 0 + 2 ≤ 72; omega⟩),
    by have := (hL.fr_scr (d := 0) (n := 2) (by omega)).sub_right (hL.scr_sub (o := oHs) (l := 1152)
          (by simp only [oHs]; omega))
       simp only [BitVec.add_zero] at this; exact this,
    (Offset.base_disjoint_below L.SP (by omega)).symm⟩

theorem venv_ctx : ∀ t, (verifyEnv L hL G).C t → Covers [⟨L.vals.getD 5 0, (L.vals.getD 4 0).toNat⟩] (t.rd ++ t.wr) :=
  fun _ ⟨_, _, _, hc'⟩ => show Covers [⟨L.ctx, L.ctxLen.toNat⟩] _ from Covers.left (Covers.of_mem fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [hc'.rd]; simp)

theorem venv_msg : ∀ t, (verifyEnv L hL G).C t → Covers [⟨L.vals.getD 7 0, (L.vals.getD 6 0).toNat⟩] (t.rd ++ t.wr) :=
  fun _ ⟨_, _, _, hc'⟩ => show Covers [⟨L.msg, L.len.toNat⟩] _ from Covers.left (Covers.of_mem fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [hc'.rd]; simp)

theorem venv_sig16 (hsl : 16 ≤ L.sigL) :
    (verifyEnv L hL G).Piece (.slot Impl.SlhDsa.X86_64.Verify.fVSig) 16 L.sig := by
  have hsig16 : Region.Sub ⟨L.sig, 16⟩ L.SIG := Region.sub_prefix hsl
  exact ⟨show 16 + 8 ≤ 72 by omega, fun _ ⟨_, _, _, hc'⟩ => hc'.pSig, by decide,
    fun _ ⟨_, _, _, hc'⟩ => Covers.left (Covers.of_sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨L.SIG, by rw [hc'.rd]; simp, 0, by simp, by show 0 + 16 ≤ L.sigL; omega⟩),
    (hL.sSig.symm.sub_left hsig16).sub_right (hL.scr_sub (by simp only [oHs]; omega)),
    (vk16 hL hL.kSig).sub_right hsig16⟩

end

/-! ## The digest -/

section
variable {f : Impl.SlhDsa.X86_64.Sha2.Fns} (hH : StreamOK f.hs) (hS : f.hs.S = 96) (hWb : hH.Wb ≤ 1024)
  (hF : f.hs.F = 32) (hD : f.hs.D = 32) (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)

include hS hWb hF hD hhash in
/-- `H_msg`, to `oDigest`: the digest of the run. -/
theorem hashDV_ok (hL : L.Ok) (hn16 : L.n = 16) (hsl : 16 ≤ L.sigL) {t : State} (hc : Ctx L g m₀ t) :
    WP isa (Impl.SlhDsa.X86_64.Sha2.hashD sha2_128s f Impl.SlhDsa.X86_64.Verify.fVSig) t fun t' =>
      Ctx L g m₀ t' ∧ bytesAt t'.mem (at' L.S Layout.oDigest) sha2_128s.m = vDigest sha2_128s L m₀ := by
  have hsig16 : Region.Sub ⟨L.sig, 16⟩ L.SIG := Region.sub_prefix hsl
  have hcl := hL.ctxLt
  have hlm : L.len.toNat + 65536 ≤ 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos L.len.toNat with h | h
    · omega
    · have := SignTop.len_add_le hL.sMsg.symm hL.nMsg hL.nS (by decide) h; omega
  refine (verifyEnv1 L hL g m₀).hashD_ok hH hS hWb hF (p := sha2_128s) rfl rfl hD hhash
    (fR := Impl.SlhDsa.X86_64.Verify.fVSig) (show 16 + 8 ≤ 72 by omega) (RA := L.sig) (venv_sig16 hL _ hsl)
    (fun _ ⟨_, _, _, hc'⟩ => hc'.pSig) (hL.sSig.symm.sub_left hsig16) (venv_hdr hL _) (venv_ctx hL _)
    hL.sCtx.symm (vk16 hL hL.kCtx) (venv_msg hL _) hL.sMsg.symm (vk16 hL hL.kMsg)
    (by show 50 + L.ctxLen.toNat + L.len.toNat < 2 ^ 64; omega)
    (free_hi hL (by decide) (by decide)) (verifyEnv1_of hc) fun t' hc' hD' _ _ => ⟨verifyEnv1_ctx hc', ?_⟩
  have hD'' : bytesAt t'.mem (at' L.S Layout.oDigest) 32 = Spec.Sha256.hash (bytesAt t.mem L.sig 16 ++
      bytesAt t.mem (at' L.S Layout.oPkSeed) 16 ++ Spec.Sha256.hash (bytesAt t.mem L.sig 16 ++
        bytesAt t.mem (at' L.S Layout.oPkSeed) 16 ++ bytesAt t.mem (at' L.S Layout.oPkRoot) 16 ++
        (bytesAt t.mem L.SP 2 ++ bytesAt t.mem L.ctx L.ctxLen.toNat ++ bytesAt t.mem L.msg L.len.toNat)) ++
        [0, 0, 0, 0]) := by
    have := hD'; simp only [List.append_assoc] at this ⊢; exact this
  have hR : bytesAt t.mem L.sig 16 = bytesAt m₀ L.sig 16 :=
    hc.bytesAt_eq (hL.sSig.sub_right hsig16) (hL.kSig.sub_right hsig16) (by omega)
  have hseed := hc.kSeed
  have hroot := hc.kRoot
  rw [hn16] at hseed hroot
  simp only [vDigest, vMp, hn16]
  rw [SignTop.hMsg_sha2 rfl rfl (by decide), ← bytesAt_take' _ _ (show sha2_128s.m ≤ 32 by decide), hD'', hR, hseed,
    hroot, hc.hdr, hc.bytesAt_eq hL.sCtx hL.kCtx (by omega), hc.bytesAt_eq hL.sMsg hL.kMsg (by omega)]

end

/-! ## The body -/

section
variable {f : Impl.SlhDsa.X86_64.Sha2.Fns} (T : Thash4Impl sha2_128s.family sha2_128s.n) (ht : f.t4 = T.code)
  (hmx : (Impl.SlhDsa.X86_64.Verify.forsPk sha2_128s f.toFns).allInstrs (fun i => !loadsMxcsr i) = true)
  (hsp : NoSp (Impl.SlhDsa.X86_64.Verify.forsPk sha2_128s f.toFns))
  {so : Nat} (hso : so ≤ 560) (hc : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md f.cCode)
  (hH : StreamOK f.hs) (hS : f.hs.S = 96) (hWb : hH.Wb ≤ 1024) (hF : f.hs.F = 32) (hD : f.hs.D = 32)
  (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
  (hst : T.stack + 16 ≤ L.st) (hL : L.Ok) (hn : L.n = sha2_128s.n) (hfam : L.fam = sha2_128s.family)
  (hsl : L.sigL = sha2_128s.sigLen) {gv : Impl.SlhDsa.X86_64.Verify.VFns} (hV : XmssCT.PkFns sha2_128s L.st gv)

include ht hmx hsp hso hc hS hWb hF hD hhash hst hL hn hfam hsl hV in
/-- The body of SHA2's frame: the result of `slh_verify_internal`. -/
theorem vbody2_ok {u : State} (hu : Pushed L g m₀ u) :
    WP isa (Impl.SlhDsa.X86_64.Sha2.verifyBody sha2_128s f gv) u
      (TailPost L g m₀ (if vOk sha2_128s L m₀ then 1 else 0)) := by
  have hn16 : L.n = 16 := hn
  unfold Impl.SlhDsa.X86_64.Sha2.verifyBody
  exact WP.seq (WP.mono (pro2Blk_ok hL hn rfl hu) fun _ h₁ => WP.seq (WP.mono (pro2Call_ok hL hn16 hfam hso hc h₁)
    fun _ hc₂ => WP.seq (WP.mono (hashDV_ok hH hS hWb hF hD hhash hL hn16 (by rw [hsl]; decide) hc₂)
      fun _ ⟨hc₃, hd₃⟩ => vrest_ok T ht SignTop.par_128s hmx hsp hst hL hn hfam hsl hV hc₃ hd₃)))

end

/-! ## The body, in two runs -/

theorem pro2Blk_ct (hL : L.Ok) {g₁ g₂ : Reg → BitVec 64} {m₁ m₂ : Mem} :
    RelCT isa (fun a b => Pushed L g₁ m₁ a ∧ Pushed L g₂ m₂ b) (verifyPro sha2_128s) fun _ _ => True :=
  RelCT.taint (A := taint) proT (fun _ _ ⟨hx, hy⟩ => pushed_agree hL hx hy) (by taint_decide)

theorem pro2Call_ct (hL : L.Ok) {so : Nat} (hso : so ≤ 560) {name : String} {code : Prog isa}
    (hc : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md code)
    {g₁ : Reg → BitVec 64} {m₁ : Mem} {g₂ : Reg → BitVec 64} {m₂ : Mem} :
    RelCT isa (fun a b => Pro2 L g₁ m₁ a ∧ Pro2 L g₂ m₂ b) (.call name code) fun _ _ => True := by
  refine RelCT.call hc.verified hc.ct [⟨at' L.S oBlk, 64 * 1⟩] [⟨at' L.S oMid, 32⟩, ⟨at' L.S oCScr, so⟩]
    fun x y ⟨hx, hy⟩ => ?_
  have hst := hL.st16
  have dS8 : (below L.SP 8).Disjoint ⟨L.S, 2 ^ 16⟩ := by
    rw [below_SP (by omega)]
    exact hL.cs_scr.sub_left (Offset.sub_base _ (by omega))
  obtain ⟨k₁, di₁, si₁, dx₁, cx₁, -, -⟩ := hx
  obtain ⟨k₂, di₂, si₂, dx₂, cx₂, -, -⟩ := hy
  obtain ⟨q₁, c₁, w₁⟩ := midCall_pre hso (by rw [k₁.wr]; simp) (by rw [k₁.rsp]; exact dS8) di₁ si₁ dx₁ cx₁
  obtain ⟨q₂, c₂, w₂⟩ := midCall_pre hso (by rw [k₂.wr]; simp) (by rw [k₂.rsp]; exact dS8) di₂ si₂ dx₂ cx₂
  refine ⟨q₁, q₂, ?_, c₁, w₁, c₂, w₂, by rw [k₁.rsp, k₂.rsp]⟩
  simp only [compressK, State.withRegions_gpr]
  rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide),
    State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide),
    State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), di₁, di₂, si₁, si₂, dx₁, dx₂, cx₁, cx₂]
  exact ⟨rfl, rfl, rfl, rfl⟩

section
variable {f : Impl.SlhDsa.X86_64.Sha2.Fns} (T : Thash4Impl sha2_128s.family sha2_128s.n) (ht : f.t4 = T.code)
  (hmx : (Impl.SlhDsa.X86_64.Verify.forsPk sha2_128s f.toFns).allInstrs (fun i => !loadsMxcsr i) = true)
  (hsp : NoSp (Impl.SlhDsa.X86_64.Verify.forsPk sha2_128s f.toFns))
  {so : Nat} (hso : so ≤ 560) (hc : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md f.cCode)
  (hH : StreamOK f.hs) (hS : f.hs.S = 96) (hWb : hH.Wb ≤ 1024) (hF : f.hs.F = 32) (hD : f.hs.D = 32)
  (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
  (hst : T.stack + 16 ≤ L.st) (hL : L.Ok) (hn : L.n = sha2_128s.n) (hfam : L.fam = sha2_128s.family)
  (hsl : L.sigL = sha2_128s.sigLen) {gv : Impl.SlhDsa.X86_64.Verify.VFns} (hV : XmssCT.PkFns sha2_128s L.st gv)

include ht hmx hsp hso hc hS hWb hF hD hhash hst hL hn hfam hsl hV in
/-- Two runs of SHA2's frame's body, from the push, with the same layout
and the same inputs, leak the same. -/
theorem vbody2_ct {g₁ g₂ : Reg → BitVec 64} {m₁ m₂ : Mem} (hI : Inp L m₁ m₂) :
    RelCT isa (fun a b => Pushed L g₁ m₁ a ∧ Pushed L g₂ m₂ b) (Impl.SlhDsa.X86_64.Sha2.verifyBody sha2_128s f gv)
      fun _ _ => True := by
  have hn16 : L.n = 16 := hn
  have hsl16 : 16 ≤ L.sigL := by rw [hsl]; decide
  have hsig16 : Region.Sub ⟨L.sig, 16⟩ L.SIG := Region.sub_prefix hsl16
  have hcl := hL.ctxLt
  have hlm : L.len.toNat + 65536 ≤ 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos L.len.toNat with h | h
    · omega
    · have := SignTop.len_add_le hL.sMsg.symm hL.nMsg hL.nS (by decide) h; omega
  have up : ∀ {g m₀ t}, Ctx L g m₀ t → (verifyEnv L hL fun _ _ => True).C t := fun h => ⟨_, _, trivial, h⟩
  unfold Impl.SlhDsa.X86_64.Sha2.verifyBody
  refine Levels.relSeq (B₁ := Pro2 L g₁ m₁) (B₂ := Pro2 L g₂ m₂) (pro2Blk_ct hL)
    (fun a ha => pro2Blk_ok hL hn rfl ha) (fun b hb => pro2Blk_ok hL hn rfl hb) ?_
  refine Levels.relSeq (B₁ := Ctx L g₁ m₁) (B₂ := Ctx L g₂ m₂) (pro2Call_ct hL hso hc)
    (fun a ha => pro2Call_ok hL hn16 hfam hso hc ha) (fun b hb => pro2Call_ok hL hn16 hfam hso hc hb) ?_
  refine Levels.relSeq
    (B₁ := fun t => Ctx L g₁ m₁ t ∧ bytesAt t.mem (at' L.S Layout.oDigest) sha2_128s.m = vDigest sha2_128s L m₁)
    (B₂ := fun t => Ctx L g₂ m₂ t ∧ bytesAt t.mem (at' L.S Layout.oDigest) sha2_128s.m = vDigest sha2_128s L m₂)
    (RelCT.mono ((verifyEnv L hL fun _ _ => True).hashD_ct hH hS hWb hF rfl hD hhash
      (fR := Impl.SlhDsa.X86_64.Verify.fVSig) (show 16 + 8 ≤ 72 by omega) (RA := L.sig) (venv_sig16 hL _ hsl16)
      (fun _ ⟨_, _, _, hc'⟩ => hc'.pSig) (hL.sSig.symm.sub_left hsig16) (venv_hdr hL _) (venv_ctx hL _)
      hL.sCtx.symm (vk16 hL hL.kCtx) (venv_msg hL _) hL.sMsg.symm (vk16 hL hL.kMsg)
      (by show 50 + L.ctxLen.toNat + L.len.toNat < 2 ^ 64; omega) (free_hi hL (by decide) (by decide)))
      (fun _ _ ⟨ha, hb⟩ => ⟨up ha, up hb⟩) fun _ _ h => h)
    (fun _ ha => hashDV_ok hH hS hWb hF hD hhash hL hn16 hsl16 ha)
    (fun _ hb => hashDV_ok hH hS hWb hF hD hhash hL hn16 hsl16 hb) ?_
  exact vrest_ct (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) SignTop.par_128s T ht hmx hsp hst hL hn hfam hsl hV hI

end

/-! ## The function -/

/-- SHA2's functions with every implementation's code empty. -/
abbrev stub2 (f : Impl.SlhDsa.X86_64.Sha2.Fns) : Impl.SlhDsa.X86_64.Sha2.Fns :=
  { f with t4 := .block [], cCode := .block [], hs := { f.hs with initC := .block [], updC := .block [], finC := .block [] } }

/-- A property of every instruction of SHA2's `verify`, from those of the
code it calls and of its own code. -/
theorem verify2_all {p : Params} {f : Impl.SlhDsa.X86_64.Sha2.Fns} {gv : Impl.SlhDsa.X86_64.Verify.VFns}
    (P : Instr → Bool) (hT : ∀ i ∈ instrs f.t4, P i = true)
    (hT1 : ∀ i ∈ instrs gv.t1, P i = true) (hV : ∀ i ∈ instrs gv.chains, P i = true) (hC : ∀ i ∈ instrs f.cCode, P i = true)
    (hI : ∀ i ∈ instrs f.hs.initC, P i = true) (hU : ∀ i ∈ instrs f.hs.updC, P i = true)
    (hF : ∀ i ∈ instrs f.hs.finC, P i = true)
    (hB : ∀ i ∈ instrs (Impl.SlhDsa.X86_64.Sha2.verify p (stub2 f) { gv with t1 := .block [], chains := .block [] }), P i = true) :
    ∀ i ∈ instrs (Impl.SlhDsa.X86_64.Sha2.verify p f gv), P i = true := by
  rw [← List.all_eq_true] at hT hT1 hV hC hI hU hF hB ⊢
  simp only [Impl.SlhDsa.X86_64.Sha2.verify, Impl.SlhDsa.X86_64.Verify.verifyWith,
    Impl.SlhDsa.X86_64.Sha2.verifyBody, Impl.SlhDsa.X86_64.Verify.verifyTail, Impl.SlhDsa.X86_64.Sha2.hashD,
    Impl.SlhDsa.X86_64.Sha2.hashM, Impl.SlhDsa.X86_64.Sha2.sPieces, Impl.SlhDsa.X86_64.Sha2.sInit,
    Impl.SlhDsa.X86_64.Sha2.sUpd, Impl.SlhDsa.X86_64.Sha2.sFin,
    Impl.SlhDsa.X86_64.Verify.layerBody, Impl.SlhDsa.X86_64.Verify.forsPk, Impl.SlhDsa.X86_64.Verify.forsGroup,
    Impl.SlhDsa.X86_64.Verify.forsLeaves, Impl.SlhDsa.X86_64.Verify.forsUp, Impl.SlhDsa.X86_64.Verify.forsUpLane, Impl.SlhDsa.X86_64.Verify.overLanes,
    Impl.SlhDsa.X86_64.Fors.pkFors, Impl.SlhDsa.X86_64.Verify.xmssPk, Impl.SlhDsa.X86_64.Verify.wotsPk, Impl.SlhDsa.X86_64.Verify.pathBody,
    Impl.SlhDsa.X86_64.thashCall, instrs, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and,
    Bool.and_eq_true] at hB ⊢
  simp only [hT, hT1, hV, hC, hI, hU, hF, true_and, and_true]
  exact hB

theorem verify2_own_nm {f : Impl.SlhDsa.X86_64.Sha2.Fns} {gv : Impl.SlhDsa.X86_64.Verify.VFns} :
    ∀ i ∈ instrs (Impl.SlhDsa.X86_64.Sha2.verify sha2_128s (stub2 f) { gv with t1 := .block [], chains := .block [] }), (!loadsMxcsr i) = true := by
  apply List.all_eq_true.mp
  kernel_rfl

section
variable {f : Impl.SlhDsa.X86_64.Sha2.Fns} (T : Thash4Impl sha2_128s.family sha2_128s.n) (ht : f.t4 = T.code)
  {so : Nat} (hso : so ≤ 560) (hc : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md f.cCode)
  (hcm : f.cCode.allInstrs (fun i => !loadsMxcsr i) = true)
  (hH : StreamOK f.hs) (hS : f.hs.S = 96) (hWb : hH.Wb ≤ 1024) (hF : f.hs.F = 32) (hD : f.hs.D = 32)
  (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
  (hIm : f.hs.initC.allInstrs (fun i => !loadsMxcsr i) = true)
  (hUm : f.hs.updC.allInstrs (fun i => !loadsMxcsr i) = true)
  (hFm : f.hs.finC.allInstrs (fun i => !loadsMxcsr i) = true)
  {gv : Impl.SlhDsa.X86_64.Verify.VFns} {st : Nat} (hV : XmssCT.PkFns sha2_128s st gv) (hst : T.stack + 16 ≤ st) (hst62 : st < 2 ^ 62)

include ht hV in
theorem verify2_nm (hcm : f.cCode.allInstrs (fun i => !loadsMxcsr i) = true)
    (hIm : f.hs.initC.allInstrs (fun i => !loadsMxcsr i) = true)
    (hUm : f.hs.updC.allInstrs (fun i => !loadsMxcsr i) = true)
    (hFm : f.hs.finC.allInstrs (fun i => !loadsMxcsr i) = true) :
    (Impl.SlhDsa.X86_64.Sha2.verify sha2_128s f gv).allInstrs (fun i => !loadsMxcsr i) = true := by
  have h := T.nomx
  have h₁ := hV.T.nomx
  have h₂ := hV.chains.nomx
  rw [Code.allInstrs_eq, List.all_eq_true] at h h₁ h₂ hcm hIm hUm hFm ⊢
  exact verify2_all _ (by rw [ht]; exact h) (by rw [hV.ht]; exact h₁) h₂ hcm hIm hUm hFm verify2_own_nm

include ht hso hc hS hWb hF hD hhash hV hst hst62 in
theorem verify2_wp {s : State} (h : VPre sha2_128s st s) :
    WP isa (Impl.SlhDsa.X86_64.Sha2.verify sha2_128s f gv) s (VPost sha2_128s s) :=
  verifyWith_wp SignTop.par_128s (by omega) hst62 h fun _ hL hsg _ _ hu =>
    vbody2_ok T ht (forsPk_nm_of T ht (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
      (forsPk_sp_of T ht (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) hso hc hH hS hWb hF hD hhash hst hL rfl rfl
      hsg hV hu

include ht hso hc hS hWb hF hD hhash hV hst hst62 in
theorem verify2_ct :
    ConstantTime isa (verifyContract sha2_128s X86_64.abi (st + 80)).pre
      (verifyContract sha2_128s X86_64.abi (st + 80)).pub (Impl.SlhDsa.X86_64.Sha2.verify sha2_128s f gv) :=
  verifyWith_ct (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) SignTop.par_128s (by omega) hst62
    fun _ hI hsg hL _ _ =>
      vbody2_ct T ht (forsPk_nm_of T ht (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
        (forsPk_sp_of T ht (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) hso hc hH hS hWb hF hD hhash hst hL rfl rfl
        hsg hV hI

include ht hso hc hcm hS hWb hF hD hhash hIm hUm hFm hV hst hst62 in
/-- `vg_slhdsa_sha2_128s_verify`, for any implementation `T` of `thash4`,
compression function and streaming SHA-256, meets `verifyContract` in
constant time. -/
theorem verify2_verified :
    Verified X86_64.target (Impl.SlhDsa.X86_64.Sha2.verify sha2_128s f gv)
      (verifyContract sha2_128s X86_64.abi (st + 80)) := by
  refine ⟨fun s h => ?_, verify2_ct T ht hso hc hH hS hWb hF hD hhash hV hst hst62,
    ⟨vSat sha2_128s, vSat_pre (by decide) hst62⟩⟩
  obtain ⟨t, s', e, gp, hr⟩ := verify2_wp T ht hso hc hH hS hWb hF hD hhash hV hst hst62 (vPre_of h)
  refine ⟨t, s', e, abiPreserved_of_exec (verify2_nm T ht hV hcm hIm hUm hFm) e gp, ?_⟩
  rw [show st + 80 = (st + 79) + 1 from rfl]
  sig_post [verifyContract, verifySig, X86_64.abi, X86_64.argRegs, List.range, List.range.loop]
  exact hr

end

end VG.Proof.SlhDsa.X86_64.VerifyTop
