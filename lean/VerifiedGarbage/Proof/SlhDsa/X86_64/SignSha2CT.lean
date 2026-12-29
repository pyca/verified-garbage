module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.SignSha2
public import VerifiedGarbage.Proof.SlhDsa.X86_64.Sha2HashCT
public import VerifiedGarbage.Proof.SlhDsa.X86_64.SignTopCT
public import VerifiedGarbage.Proof.SlhDsa.X86_64.KeyGenSha2CT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsBase
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.SignSha2
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.Sha2HashCT
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.SignTopCT
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.KeyGenSha2CT
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsBase

/-!
# SLH-DSA-SHA2-128s on x86-64, `sign`: constant time

Untrusted: everything here is checked by Lean. Two runs of the frame's
body (`body2_ct`), whose frames are the same (`SL`): the prologue by the
taint analysis, from the pointers each of its three pieces loads; the call
of the compression function by its contract, whose arguments are the
frame's; the hashes of the message in `signEnv` with every run's
`g` and `m₀` (`hashR_ct`, `hashD_ct`); then what every family shares
(`rest_ct`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.SignTop

open VG VG.X86_64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout copyWords)
open VG.Impl.SlhDsa.X86_64.Shake (seedLanes)
open VG.Impl.SlhDsa.X86_64.Sha2 (oMid oBlk oCScr midPrep signPro)
open VG.Proof.SlhDsa.X86_64.KeyGenSha2 (midCall_pre)
open VG.Proof.Sha256 (md)
open VG.Proof.MdStream.X86_64 (CalleeOk compressK)
open VG.Proof.Pbkdf2.Md.X86_64.Calls (StreamOK)

/-- SHA2's prologue in the pieces its constant-time proof takes apart. -/
theorem signPro_split : signPro sha2_128s = proA ++ (proB ++
    ((List.range 4).flatMap (fun c => copyWords .rbx (Layout.oKeys + 32 * c) .rsi (sha2_128s.n * c) (sha2_128s.n / 8)) ++
      seedLanes sha2_128s ++ midPrep sha2_128s)) := by
  simp only [signPro, proA, proB, List.append_assoc, List.cons_append, List.nil_append]

variable {L : SL}

theorem pro2Blk_ct (hL : L.Ok) {g₁ : Reg → BitVec 64} {m₁ : Mem} {g₂ : Reg → BitVec 64} {m₂ : Mem} :
    RelCT isa (fun a b => Pushed L g₁ m₁ a ∧ Pushed L g₂ m₂ b) (.block (signPro sha2_128s)) fun _ _ => True := by
  rw [signPro_split]
  have pa : ∀ {g m₀ u}, Pushed L g m₀ u → WP isa (.block proA) u fun v => v.gpr .rdi = L.S ∧ v.gpr .rsp = L.SP ∧
      v.rd = L.rd ∧ v.wr = L.FR :: [L.SIG, L.SCR] ∧ v.mem.readW (L.SP + BitVec.ofNat 64 64) 64 = L.sk :=
    fun hu => WP.mono (proA_ok hL hu) fun v ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3.trans hu.rd, h4.trans hu.wr, h5⟩
  have pb : ∀ {v : State}, (v.gpr .rdi = L.S ∧ v.gpr .rsp = L.SP ∧ v.rd = L.rd ∧ v.wr = L.FR :: [L.SIG, L.SCR] ∧
      v.mem.readW (L.SP + BitVec.ofNat 64 64) 64 = L.sk) →
      WP isa (.block proB) v fun w => w.gpr .rbx = L.S ∧ w.gpr .rsi = L.sk := fun ⟨h1, h2, h3, h4, h5⟩ =>
    proB_ok hL (by rw [h4]; simp) h1 h2 h5 ⟨L.FR, by rw [h3, h4]; simp, Offset.contains_base _ (by omega) (by omega)⟩
  refine RelCT.block_append (Levels.relSeq (Levels.taintR [.rsp] (fun x y ⟨hx, hy⟩ r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hx.rsp, hy.rsp]) (by taint_decide))
    (fun a ha => pa ha) (fun b hb => pa hb) (RelCT.block_append (Levels.relSeq (Levels.taintR [.rsp, .rdi]
      (fun x y ⟨hx, hy⟩ r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hx.2.1, hy.2.1]
        · rw [hx.1, hy.1]) (by taint_decide)) (fun a ha => pb ha) (fun b hb => pb hb) ?_)))
  refine Levels.taintR [.rbx, .rsi] (fun x y ⟨hx, hy⟩ r hr => ?_) (by taint_decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [hx.1, hy.1]
  · rw [hx.2, hy.2]

theorem pro2Call_ct (hL : L.Ok) {so : Nat} (hso : so ≤ 560) {name : String} {code : Prog isa}
    (hc : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md code)
    {g₁ : Reg → BitVec 64} {m₁ : Mem} {g₂ : Reg → BitVec 64} {m₂ : Mem} :
    RelCT isa (fun a b => Pro2 L g₁ m₁ a ∧ Pro2 L g₂ m₂ b) (.call name code) fun _ _ => True := by
  refine RelCT.call hc.verified hc.ct [⟨at' L.S oBlk, 64 * 1⟩] [⟨at' L.S oMid, 32⟩, ⟨at' L.S oCScr, so⟩]
    fun x y ⟨hx, hy⟩ => ?_
  have dS8 : (below L.SP 8).Disjoint ⟨L.S, 2 ^ 16⟩ := hL.cs_scr.sub_left (SL.Ok.below_cs L (by omega) hL)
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

/-- The body of SHA2's frame, in two runs of the same frame. -/
theorem body2_ct {f : Impl.SlhDsa.X86_64.Sha2.Fns} (T : Thash4Impl sha2_128s.family sha2_128s.n)
    (ht : f.t4 = T.code) (W : Wots4.WotsFn sha2_128s T f.wots) (F : ForsFn sha2_128s (Impl.SlhDsa.X86_64.Shake.forsCode sha2_128s f.toFns))
    (hB : BP sha2_128s L T F.stack) {so : Nat} (hso : so ≤ 560)
    (hc : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md f.cCode)
    (hH : StreamOK f.hs) (hS : f.hs.S = 96) (hWb : hH.Wb ≤ 1024) (hF : f.hs.F = 32) (hD : f.hs.D = 32)
    (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
    {g₁ : Reg → BitVec 64} {m₁ : Mem} {g₂ : Reg → BitVec 64} {m₂ : Mem} :
    RelCT isa (fun a b => Pushed L g₁ m₁ a ∧ Pushed L g₂ m₂ b) (Impl.SlhDsa.X86_64.Sha2.signBody sha2_128s f)
      fun _ _ => True := by
  have hP := hB.lp
  have hL := hB.ok
  have hn : L.n = sha2_128s.n := hP.n
  have hn16 : L.n = 16 := hn
  have hst8 : 8 ≤ L.st := by have := hB.st; omega
  have hfam : L.fam = .sha2 := hP.fam
  have hlm := len_msg hL
  have hcl := hL.ctxLt
  have hsl : 32 ≤ sha2_128s.sigLen := by decide
  have hsig : Region.Sub ⟨L.sig, 32⟩ L.SIG := Region.sub_prefix (by rw [hP.sigL]; exact hsl)
  have hsig16 : Region.Sub ⟨L.sig, 16⟩ L.SIG := Region.sub_prefix (by rw [hP.sigL]; omega)
  have shdr : Region.Disjoint ⟨L.SP, 2⟩ ⟨L.S, 65536⟩ := by
    have := hL.fr_scr (d := 0) (n := 2) (by omega); simpa only [BitVec.add_zero] using this
  have srnd : Region.Disjoint ⟨L.rnd, 16⟩ ⟨L.S, 65536⟩ := by
    have := hL.sRnd.symm; simp only [SL.RND, hn16] at this; exact this
  have hDf : Free L ⟨at' L.S Layout.oDigest, 32⟩ := free_hi hL (by decide) (by decide) (.inl (by decide))
  -- the hashes of the message, in one run
  have wR : ∀ {g m₀ t}, Ctx L g m₀ t →
      WP isa (Impl.SlhDsa.X86_64.Sha2.hashR sha2_128s f) t (Ctx L g m₀) := fun {g} {m₀} {t} hc' => by
    have hK := hc'.keys 1 (by decide)
    rw [show Layout.oKeys + 32 * 1 = Layout.oSkPrf from rfl, hn16] at hK
    exact (signEnv1 L hL hst8 g m₀).hashR_ok hH hS hWb hF (p := sha2_128s) rfl rfl hD hhash
      (env_rnd hL hst8 _ hn16) srnd (env_hdr hL hst8 _) shdr (env_ctx hL hst8 _) hL.sCtx.symm (k16 hL hst8 hL.kCtx)
      (env_msg hL hst8 _) hL.sMsg.symm (k16 hL hst8 hL.kMsg)
      (by show 82 + L.ctxLen.toNat + L.len.toNat < 2 ^ 64; omega) (R := L.sig) (fun _ ⟨_, _, _, hc'⟩ => hc'.pSig)
      (env_sigW hL hst8 _ hP hsl) (hL.sSig.symm.sub_left hsig) ((k16 hL hst8 hL.kSig).sub_right hsig)
      (.inr (.inr hsig)) (signEnv1_of hc') hK fun _ h _ _ _ => signEnv1_ctx h
  have wD : ∀ {g m₀ t}, Ctx L g m₀ t →
      WP isa (Impl.SlhDsa.X86_64.Sha2.hashD sha2_128s f Impl.SlhDsa.X86_64.Shake.fSig) t (Ctx L g m₀) :=
    fun {g} {m₀} {_} hc' =>
      (signEnv1 L hL hst8 g m₀).hashD_ok hH hS hWb hF (p := sha2_128s) rfl rfl hD hhash
        (fR := Impl.SlhDsa.X86_64.Shake.fSig) (show 24 + 8 ≤ 72 by omega) (RA := L.sig) (env_sig16 hL hst8 _ hP hsl)
        (fun _ ⟨_, _, _, hc'⟩ => hc'.pSig) (hL.sSig.symm.sub_left hsig16) (env_hdr hL hst8 _) (env_ctx hL hst8 _)
        hL.sCtx.symm (k16 hL hst8 hL.kCtx) (env_msg hL hst8 _) hL.sMsg.symm (k16 hL hst8 hL.kMsg)
        (by show 50 + L.ctxLen.toNat + L.len.toNat < 2 ^ 64; omega) hDf (signEnv1_of hc')
        fun _ h _ _ _ => signEnv1_ctx h
  -- every run's frame
  have up : ∀ {g m₀ t}, Ctx L g m₀ t → (signEnv L hL hst8 fun _ _ => True).C t := fun h => ⟨_, _, trivial, h⟩
  unfold Impl.SlhDsa.X86_64.Sha2.signBody
  refine Levels.relSeq (B₁ := Pro2 L g₁ m₁) (B₂ := Pro2 L g₂ m₂) (pro2Blk_ct hL)
    (fun a ha => pro2Blk_ok hL hn rfl ha) (fun b hb => pro2Blk_ok hL hn rfl hb) ?_
  refine Levels.relSeq (B₁ := Ctx L g₁ m₁) (B₂ := Ctx L g₂ m₂) (pro2Call_ct hL hso hc)
    (fun a ha => pro2Call_ok hL hn16 hfam hso hc ha) (fun b hb => pro2Call_ok hL hn16 hfam hso hc hb) ?_
  refine Levels.relSeq (B₁ := Ctx L g₁ m₁) (B₂ := Ctx L g₂ m₂) (RelCT.mono
    ((signEnv L hL hst8 fun _ _ => True).hashR_ct hH hS hWb hF rfl hD hhash (env_rnd hL hst8 _ hn16)
      (env_hdr hL hst8 _) (env_ctx hL hst8 _) hL.sCtx.symm (k16 hL hst8 hL.kCtx)
      (env_msg hL hst8 _) hL.sMsg.symm (k16 hL hst8 hL.kMsg)
      (by show 82 + L.ctxLen.toNat + L.len.toNat < 2 ^ 64; omega) (R := L.sig) (fun _ ⟨_, _, _, hc'⟩ => hc'.pSig)
      (env_sigW hL hst8 _ hP hsl) (hL.sSig.symm.sub_left hsig) ((k16 hL hst8 hL.kSig).sub_right hsig))
    (fun _ _ ⟨ha, hb⟩ => ⟨up ha, up hb⟩) fun _ _ h => h) (fun _ ha => wR ha) (fun _ hb => wR hb) ?_
  refine Levels.relSeq (B₁ := Ctx L g₁ m₁) (B₂ := Ctx L g₂ m₂) (RelCT.mono
    ((signEnv L hL hst8 fun _ _ => True).hashD_ct hH hS hWb hF rfl hD hhash
      (fR := Impl.SlhDsa.X86_64.Shake.fSig) (show 24 + 8 ≤ 72 by omega) (RA := L.sig) (env_sig16 hL hst8 _ hP hsl)
      (fun _ ⟨_, _, _, hc'⟩ => hc'.pSig) (hL.sSig.symm.sub_left hsig16) (env_hdr hL hst8 _) (env_ctx hL hst8 _)
      hL.sCtx.symm (k16 hL hst8 hL.kCtx) (env_msg hL hst8 _) hL.sMsg.symm (k16 hL hst8 hL.kMsg)
      (by show 50 + L.ctxLen.toNat + L.len.toNat < 2 ^ 64; omega) hDf)
    (fun _ _ ⟨ha, hb⟩ => ⟨up ha, up hb⟩) fun _ _ h => h) (fun _ ha => wD ha) (fun _ hb => wD hb) ?_
  exact rest_ct (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) T ht W F hB

/-! ## The function -/

theorem par_128s : VerifyTop.VPar sha2_128s :=
  ⟨by decide, .inr rfl, rfl, by unfold ForsCT.P6; decide, ⟨by decide, .inr rfl, by decide,
    by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

section
variable {f : Impl.SlhDsa.X86_64.Sha2.Fns} (T : Thash4Impl sha2_128s.family sha2_128s.n)
  (ht : f.t4 = T.code) (W : Wots4.WotsFn sha2_128s T f.wots) (F : ForsFn sha2_128s (Impl.SlhDsa.X86_64.Shake.forsCode sha2_128s f.toFns))
  {so : Nat} (hso : so ≤ 560) (hc : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md f.cCode)
  (hcm : f.cCode.allInstrs (fun i => !loadsMxcsr i) = true)
  (hH : StreamOK f.hs) (hS : f.hs.S = 96) (hWb : hH.Wb ≤ 1024) (hF : f.hs.F = 32) (hD : f.hs.D = 32)
  (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
  {stack : Nat} (hst : T.stack + 104 ≤ stack) (hFs : F.stack + 80 ≤ stack) (h62 : stack < 2 ^ 62)

include ht W hso hc hcm hS hWb hF hD hhash hst hFs h62 in
theorem sign2_wp {σ : State} (hK : SG sha2_128s stack σ) :
    WP isa (Impl.SlhDsa.X86_64.Sha2.sign sha2_128s f) σ fun s' => abiPreserved σ s' ∧ (sgK sha2_128s stack).post σ s' :=
  signWith_wp par_128s (by omega) h62 hK fun _ hL _ hpush =>
    body2_ok rfl rfl rfl (by decide) (by decide) T ht W F ⟨⟨par_128s, KeyGenSha2.sz_128s, KeyGenSha2.hps_128s, rfl, rfl, rfl⟩,
      by simp only [SL.of]; omega, by simp only [SL.of]; omega, hL⟩ hso hc hcm hH hS hWb hF hD hhash hpush

include ht W hso hc hS hWb hF hD hhash hst hFs h62 in
theorem sign2_ct :
    ConstantTime isa (sgK sha2_128s stack).pre (sgK sha2_128s stack).pub (Impl.SlhDsa.X86_64.Sha2.sign sha2_128s f) :=
  signWith_ct par_128s (by omega) h62 fun _ _ _ _ hL =>
    body2_ct T ht W F ⟨⟨par_128s, KeyGenSha2.sz_128s, KeyGenSha2.hps_128s, rfl, rfl, rfl⟩, by simp only [SL.of]; omega,
      by simp only [SL.of]; omega, hL⟩ hso hc hH hS hWb hF hD hhash

include ht W hso hc hcm hS hWb hF hD hhash hst hFs h62 in
/-- `vg_slhdsa_sha2_128s_sign`, for any implementation `T` of `thash4`, any
FORS signing function `F`, compression function and streaming SHA-256,
meets `signContract` in constant time. -/
theorem sign2_verified :
    Verified X86_64.target (Impl.SlhDsa.X86_64.Sha2.sign sha2_128s f) (Spec.SlhDsa.signContract sha2_128s X86_64.abi stack) := by
  obtain ⟨n, rfl⟩ : ∃ n, stack = n + 1 := ⟨stack - 1, by omega⟩
  exact Verified.of_correct (fun s h => sign2_wp T ht W F hso hc hcm hH hS hWb hF hD hhash hst hFs h62 h)
    (sign2_ct T ht W F hso hc hH hS hWb hF hD hhash hst hFs h62) (sg_implies par_128s n (by omega))

end

end VG.Proof.SlhDsa.X86_64.SignTop
